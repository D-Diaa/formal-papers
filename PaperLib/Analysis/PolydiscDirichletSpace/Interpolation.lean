/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolydiscDirichletSpace.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Hölder Interpolation for Polydisc Dirichlet-Type Spaces

This module develops multi-term Hölder interpolation and parameter-shift inequalities for the
polydisc Dirichlet-type spaces `Complex.PolydiscDirichletSpace α`
($\mathcal{D}_{\overline{\alpha}}(\mathbb{D}^n)$):

1. **Weighted Taylor-summability predicate and weight calculus**:
   `SatisfiesPolydiscDirichletBound`, monotonicity `satisfiesPolydiscDirichletBound_of_le`,
   negative holomorphic witness `exists_not_satisfiesPolydiscDirichletBound`, and exponential
   identities for `Complex.polydiscDirichletWeight`.
2. **Multi-term weighted Hölder interpolation**:
   for convex weights `θ : Fin m → ℝ` (`0 ≤ θ j`, `∑ j, θ j = 1`) and `α = ∑ j, θ j • β j`,
   `satisfiesPolydiscDirichletBound_sum_smul` and `norm_sq_sum_smul_le_prod_rpow` prove
   $\|f\|_{\overline{\alpha}}^2 \le \prod_{j} \|f\|_{\overline{\beta}_j}^{2 \theta_j}$, with
   exact equality on monomials (`norm_sq_monomial_sum_smul_eq_prod_rpow`).
3. **Single-coordinate decomposition and conjugate-exponent bijection**:
   `sum_inv_smul_single`, `holderChainExponent`, `norm_sq_le_prod_single_of_holderChain`, the
   general converse `norm_sq_le_prod_single_of_sum_inv_eq_one` with explicit inverse bijection
   `holderChainInverse` / `holderChainEquiv`, and the isotropic specialization
   `norm_sq_le_prod_single_isotropic` ($c_i = n$, $p_j = n - j$).
4. **Two-parameter shift interpolation and iterated parameter shifting**:
   `norm_sq_add_le_of_holder`, the `m`-step iterated shift sequences `iteratedShiftStep`,
   `iteratedShiftFinal`, `iteratedShiftWeight`, and `iteratedShiftCoeff` (for arbitrary chain
   length `m` decoupled from the polydisc dimension `n`), `norm_sq_add_le_prod_iteratedShift`,
   and the uniform complement-coordinate shift bound
   `norm_sq_add_const_le_prod_complCoordIndicator` via `complCoordIndicator`.

## Main declarations

* `PaperLib.Analysis.PolydiscDirichletSpace.SatisfiesPolydiscDirichletBound`,
  `PaperLib.Analysis.PolydiscDirichletSpace.exists_not_satisfiesPolydiscDirichletBound`
* `PaperLib.Analysis.PolydiscDirichletSpace.satisfiesPolydiscDirichletBound_sum_smul`,
  `PaperLib.Analysis.PolydiscDirichletSpace.norm_sq_sum_smul_le_prod_rpow`,
  `PaperLib.Analysis.PolydiscDirichletSpace.norm_sq_monomial_sum_smul_eq_prod_rpow`
* `PaperLib.Analysis.PolydiscDirichletSpace.sum_inv_smul_single`,
  `PaperLib.Analysis.PolydiscDirichletSpace.holderChainExponent`,
  `PaperLib.Analysis.PolydiscDirichletSpace.holderChainInverse`,
  `PaperLib.Analysis.PolydiscDirichletSpace.holderChainEquiv`,
  `PaperLib.Analysis.PolydiscDirichletSpace.norm_sq_le_prod_single_of_holderChain`,
  `PaperLib.Analysis.PolydiscDirichletSpace.norm_sq_le_prod_single_of_sum_inv_eq_one`,
  `PaperLib.Analysis.PolydiscDirichletSpace.norm_sq_le_prod_single_isotropic`
* `PaperLib.Analysis.PolydiscDirichletSpace.norm_sq_add_le_of_holder`,
  `PaperLib.Analysis.PolydiscDirichletSpace.iteratedShiftStep`,
  `PaperLib.Analysis.PolydiscDirichletSpace.iteratedShiftFinal`,
  `PaperLib.Analysis.PolydiscDirichletSpace.iteratedShiftWeight`,
  `PaperLib.Analysis.PolydiscDirichletSpace.iteratedShiftCoeff`,
  `PaperLib.Analysis.PolydiscDirichletSpace.norm_sq_add_le_prod_iteratedShift`,
  `PaperLib.Analysis.PolydiscDirichletSpace.complCoordIndicator`,
  `PaperLib.Analysis.PolydiscDirichletSpace.norm_sq_add_const_le_prod_complCoordIndicator`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open Complex
open Complex.PolydiscDirichletSpace
open scoped ENNReal NNReal Real

namespace PaperLib.Analysis.PolydiscDirichletSpace

/-! ### Section 1: Weighted Taylor-Summability Predicate and Weight Calculus -/

section WeightCalculus

/-- Predicate asserting that `f : (Fin n → ℂ) → ℂ` satisfies the
$\mathcal{D}_{\overline{\alpha}}(\mathbb{D}^n)$ weighted $\ell^2$ summability condition on its
origin Taylor coefficients. -/
abbrev SatisfiesPolydiscDirichletBound {n : ℕ} (α : Fin n → ℝ) (f : (Fin n → ℂ) → ℂ) : Prop :=
  Summable fun k : Fin n → ℕ ↦
    polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2

/-- Coordinatewise monotonicity of `SatisfiesPolydiscDirichletBound`. -/
theorem satisfiesPolydiscDirichletBound_of_le {n : ℕ} {α β : Fin n → ℝ} (h : ∀ i, α i ≤ β i)
    {f : (Fin n → ℂ) → ℂ} (hβ : SatisfiesPolydiscDirichletBound β f) :
    SatisfiesPolydiscDirichletBound α f :=
  summable_weight_mul_sq_of_le h hβ

/-- Squared-norm series formula for `mkOfDifferentiableOn α f hf hs`. -/
theorem norm_sq_mkOfDifferentiableOn {n : ℕ} (α : Fin n → ℝ) (f : (Fin n → ℂ) → ℂ)
    (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (hs : SatisfiesPolydiscDirichletBound α f) :
    ‖mkOfDifferentiableOn α f hf hs‖ ^ 2 =
      ∑' k : Fin n → ℕ, polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2 := by
  rw [norm_sq_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [taylorCoeff_mkOfDifferentiableOn]

private lemma norm_mkOfDifferentiableOn_congr {n : ℕ} {α β : Fin n → ℝ} (h : α = β)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (hα : SatisfiesPolydiscDirichletBound α f)
    (hβ : SatisfiesPolydiscDirichletBound β f) :
    ‖mkOfDifferentiableOn α f hf hα‖ = ‖mkOfDifferentiableOn β f hf hβ‖ := by
  subst h; rfl

private lemma exists_bound_pow_mul_rpow_interp {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (a : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, ρ ^ m * ((m : ℝ) + 1) ^ a ≤ B := by
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · refine ⟨1, zero_lt_one, fun m ↦ ?_⟩
    cases m <;> simp
  · have hb : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ_pos hρ1)
    have hlim0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a (-Real.log ρ) hb
    have hnat : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)) atTop atTop :=
      Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
    have hlim : Tendsto (fun m : ℕ ↦ ρ ^ m * ((m : ℝ) + 1) ^ a) atTop (𝓝 0) := by
      have h0 := (hlim0.comp hnat).const_mul ρ⁻¹
      rw [mul_zero] at h0
      refine h0.congr' (Eventually.of_forall fun m ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [neg_neg, show Real.log ρ * ((m : ℝ) + 1) = (m : ℝ) * Real.log ρ + Real.log ρ by ring,
        Real.exp_add, Real.exp_nat_mul, Real.exp_log hρ_pos]
      have hne : ρ ≠ 0 := hρ_pos.ne'
      field_simp [hne]
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim 1 zero_lt_one)
    let g : ℕ → ℝ := fun m ↦ ρ ^ m * ((m : ℝ) + 1) ^ a
    let B : ℝ := max 1 ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one g)
    refine ⟨B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun m ↦ ?_⟩
    by_cases hm : m ≤ N
    · exact (Finset.le_sup' g (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans
        (le_max_right _ _)
    · have h1 := hN m (not_le.mp hm).le
      rw [Real.dist_eq, sub_zero, abs_lt] at h1
      exact h1.2.le.trans (le_max_left _ _)

/-- Non-tautology witness: for every positive dimension `n ≥ 1` and every parameter `α : Fin n → ℝ`,
there exists a holomorphic function on `unitPolydisc n` failing `SatisfiesPolydiscDirichletBound α`.
-/
theorem exists_not_satisfiesPolydiscDirichletBound {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℝ) :
    ∃ f : (Fin n → ℂ) → ℂ,
      DifferentiableOn ℂ f (unitPolydisc n) ∧ ¬ SatisfiesPolydiscDirichletBound α f := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  let c : (Fin n → ℕ) → ℂ := fun k ↦
    if k = Pi.single i₀ (k i₀) then ((((k i₀ : ℝ) + 1) ^ (-(α i₀) / 2) : ℝ) : ℂ) else 0
  let f : (Fin n → ℂ) → ℂ := fun z ↦ ∑' k : Fin n → ℕ, (∏ i, z i ^ k i) * c k
  have hc_bound : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ k : Fin n → ℕ, ‖(∏ i, (r : ℂ) ^ k i) • c k‖ ≤ M := by
    intro r hr0 hr1
    obtain ⟨B, hB0, hB⟩ := exists_bound_pow_mul_rpow_interp hr0 hr1 (-(α i₀) / 2)
    refine ⟨B, hB0.le, fun k ↦ ?_⟩
    rw [smul_eq_mul, norm_mul, norm_prod]
    by_cases hk : k = Pi.single i₀ (k i₀)
    · have hprod : (∏ i : Fin n, ‖(r : ℂ) ^ k i‖) = r ^ k i₀ := by
        calc
          (∏ i : Fin n, ‖(r : ℂ) ^ k i‖)
              = ∏ i : Fin n, r ^ k i := Finset.prod_congr rfl fun i _ ↦ by
                  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
          _ = r ^ k i₀ := Finset.prod_eq_single i₀ (fun j _ hj ↦ by
                  rw [show k j = 0 by rw [hk, Pi.single_apply, ite_eq_right hj], pow_zero])
                (fun hi ↦ (hi (Finset.mem_univ _)).elim)
      have hck : ‖c k‖ = ((k i₀ : ℝ) + 1) ^ (-(α i₀) / 2) := by
        rw [show c k = ((((k i₀ : ℝ) + 1) ^ (-(α i₀) / 2) : ℝ) : ℂ) from ite_eq_left hk,
          Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      rw [hprod, hck]
      exact hB (k i₀)
    · rw [show c k = 0 from ite_eq_right hk, norm_zero, mul_zero]
      exact hB0.le
  have hz_rad : ∀ {z : Fin n → ℂ}, z ∈ unitPolydisc n →
      ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ i, ‖z i‖ < r := fun {z} hz ↦ by
    rw [mem_unitPolydisc_iff] at hz
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
    let m : ℝ := Finset.univ.sup' hne fun i ↦ ‖z i‖
    have hm0 : 0 ≤ m :=
      (norm_nonneg (z i₀)).trans (Finset.le_sup' (fun i ↦ ‖z i‖) (Finset.mem_univ _))
    have hm1 : m < 1 := (Finset.sup'_lt_iff hne).mpr fun i _ ↦ hz i
    exact ⟨(m + 1) / 2, by linarith, by linarith,
      fun i ↦ (Finset.le_sup' (fun j ↦ ‖z j‖) (Finset.mem_univ i)).trans_lt (by linarith)⟩
  have hdiff : DifferentiableOn ℂ f (unitPolydisc n) := fun z hz ↦ by
    obtain ⟨r, hr0, hr1, hzr⟩ := hz_rad hz
    obtain ⟨M, _, hM⟩ := hc_bound hr0 hr1
    have hdiff_sub : DifferentiableOn ℂ f (univ.pi fun _ ↦ ball (0 : ℂ) ‖(r : ℂ)‖) :=
      (differentiableOn_monomial_tsum_of_norm_smul_le hM).congr fun w _ ↦ by
        simp [f, smul_eq_mul]
    have hmem : z ∈ univ.pi fun _ ↦ ball (0 : ℂ) ‖(r : ℂ)‖ := fun i _ ↦ by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hzr i
    exact (hdiff_sub.differentiableAt
      ((isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball).mem_nhds hmem)).differentiableWithinAt
  have hhasSum : ∀ z ∈ unitPolydisc n,
      HasSum (fun k : Fin n → ℕ ↦ (∏ i, z i ^ k i) * c k) (f z) := fun z hz ↦ by
    obtain ⟨r, hr0, hr1, hzr⟩ := hz_rad hz
    obtain ⟨M, _, hM⟩ := hc_bound hr0 hr1
    have hsum := summable_norm_monomial_of_norm_smul_le (w := fun _ ↦ (r : ℂ)) (z := z) hM
      fun i ↦ by rw [Complex.norm_real, Real.norm_of_nonneg hr0]; exact hzr i
    simpa only [f, smul_eq_mul] using hsum.of_norm.hasSum
  have hcoeff : holomorphicTaylorCoeff f 0 = c :=
    (existsUnique_hasSum_monomial_of_isCompleteReinhardt ⟨0, zero_mem_unitPolydisc n⟩
      (isOpen_unitPolydisc n) (isCompleteReinhardt_unitPolydisc n) hdiff).unique
      (fun _ hz ↦ hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
        (isOpen_unitPolydisc n) (isCompleteReinhardt_unitPolydisc n) hdiff hz)
      (fun z hz ↦ by simpa only [smul_eq_mul] using hhasSum z hz)
  refine ⟨f, hdiff, fun hsat ↦ ?_⟩
  dsimp only [SatisfiesPolydiscDirichletBound] at hsat
  rw [hcoeff] at hsat
  have hcomp : Summable fun m : ℕ ↦
      polydiscDirichletWeight α (Pi.single i₀ m) * ‖c (Pi.single i₀ m)‖ ^ 2 :=
    hsat.comp_injective fun m₁ m₂ h ↦ by simpa using congrArg (fun g ↦ g i₀) h
  have hconst : (fun m : ℕ ↦
      polydiscDirichletWeight α (Pi.single i₀ m) * ‖c (Pi.single i₀ m)‖ ^ 2) =
      fun _ : ℕ ↦ (1 : ℝ) := by
    ext m
    have hw : polydiscDirichletWeight α (Pi.single i₀ m) = ((m : ℝ) + 1) ^ (α i₀) := by
      rw [polydiscDirichletWeight_def]
      refine (Finset.prod_eq_single i₀
        (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, Nat.cast_zero, zero_add, Real.one_rpow])
        (fun hi ↦ (hi (Finset.mem_univ _)).elim)).trans ?_
      rw [Pi.single_eq_same]
    have hcm : ‖c (Pi.single i₀ m)‖ ^ 2 = ((m : ℝ) + 1) ^ (-(α i₀)) := by
      have hcond : (Pi.single i₀ m : Fin n → ℕ) =
          Pi.single i₀ ((Pi.single i₀ m : Fin n → ℕ) i₀) := by rw [Pi.single_eq_same]
      have h0 : 0 ≤ ((m : ℝ) + 1) ^ (-(α i₀) / 2) := Real.rpow_nonneg (by positivity) _
      rw [show c (Pi.single i₀ m) = ((((m : ℝ) + 1) ^ (-(α i₀) / 2) : ℝ) : ℂ) by
            dsimp [c]; rw [ite_eq_left hcond, Pi.single_eq_same],
          Complex.norm_real, Real.norm_of_nonneg h0, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [hw, hcm, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
  rw [hconst, summable_const_iff] at hcomp
  exact one_ne_zero hcomp

/-- Subtraction identity for `polydiscDirichletWeight`. -/
theorem polydiscDirichletWeight_sub {n : ℕ} (α β : Fin n → ℝ) (k : Fin n → ℕ) :
    polydiscDirichletWeight (α - β) k =
      polydiscDirichletWeight α k / polydiscDirichletWeight β k := by
  rw [sub_eq_add_neg, polydiscDirichletWeight_add, polydiscDirichletWeight_neg, div_eq_mul_inv]

/-- Scalar multiplication identity for `polydiscDirichletWeight`. -/
theorem polydiscDirichletWeight_smul {n : ℕ} (r : ℝ) (α : Fin n → ℝ) (k : Fin n → ℕ) :
    polydiscDirichletWeight (r • α) k = polydiscDirichletWeight α k ^ r := by
  rw [polydiscDirichletWeight_def, polydiscDirichletWeight_def,
    ← Real.finsetProd_rpow _ _ fun i _ ↦ Real.rpow_nonneg (by positivity) _]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm r (α i), Real.rpow_mul (by positivity)]

/-- Finite-sum multiplicativity for `polydiscDirichletWeight`. -/
theorem polydiscDirichletWeight_sum {m n : ℕ} (β : Fin m → Fin n → ℝ) (k : Fin n → ℕ) :
    polydiscDirichletWeight (∑ j : Fin m, β j) k =
      ∏ j : Fin m, polydiscDirichletWeight (β j) k := by
  classical
  have hgen : ∀ s : Finset (Fin m),
      polydiscDirichletWeight (∑ j ∈ s, β j) k =
        ∏ j ∈ s, polydiscDirichletWeight (β j) k := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, polydiscDirichletWeight_add, ih]
  exact hgen Finset.univ

/-- Weighted convex-combination multiplicativity for `polydiscDirichletWeight`. -/
theorem polydiscDirichletWeight_sum_smul {m n : ℕ} (θ : Fin m → ℝ)
    (β : Fin m → Fin n → ℝ) (k : Fin n → ℕ) :
    polydiscDirichletWeight (∑ j : Fin m, θ j • β j) k =
      ∏ j : Fin m, polydiscDirichletWeight (β j) k ^ θ j := by
  rw [polydiscDirichletWeight_sum]
  exact Finset.prod_congr rfl fun j _ ↦ polydiscDirichletWeight_smul (θ j) (β j) k

end WeightCalculus

/-! ### Section 2: Multi-Term Weighted Hölder Interpolation -/

section MultiTermHolder

private lemma weight_mul_sq_sum_smul_eq_prod {m n : ℕ}
    {θ : Fin m → ℝ} (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∑ j, θ j = 1)
    {β : Fin m → Fin n → ℝ} {α : Fin n → ℝ} (hα : α = ∑ j, θ j • β j)
    (f : (Fin n → ℂ) → ℂ) (k : Fin n → ℕ) :
    polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2 =
      ∏ j : Fin m,
        (polydiscDirichletWeight (β j) k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2) ^ θ j := by
  have hwt : polydiscDirichletWeight α k =
      ∏ j : Fin m, polydiscDirichletWeight (β j) k ^ θ j := by
    rw [hα, polydiscDirichletWeight_sum_smul]
  have hcoeff : ‖holomorphicTaylorCoeff f 0 k‖ ^ 2 =
      ∏ j : Fin m, (‖holomorphicTaylorCoeff f 0 k‖ ^ 2) ^ θ j := by
    rw [← Real.rpow_sum_of_nonneg (sq_nonneg _) fun j _ ↦ hθ0 j, hθ1, Real.rpow_one]
  conv_lhs => rw [hwt, hcoeff, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Real.mul_rpow (polydiscDirichletWeight_nonneg _ _) (sq_nonneg _)]

private lemma summable_and_tsum_le_of_sum_smul {m n : ℕ}
    {θ : Fin m → ℝ} (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∑ j, θ j = 1)
    {β : Fin m → Fin n → ℝ} {α : Fin n → ℝ} (hα : α = ∑ j, θ j • β j)
    {f : (Fin n → ℂ) → ℂ} (hβ : ∀ j, SatisfiesPolydiscDirichletBound (β j) f) :
    SatisfiesPolydiscDirichletBound α f ∧
      (∑' k : Fin n → ℕ, polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2) ≤
        ∏ j : Fin m,
          (∑' k : Fin n → ℕ,
            polydiscDirichletWeight (β j) k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2) ^ θ j := by
  let a : Fin m → (Fin n → ℕ) → ℝ :=
    fun j k ↦ polydiscDirichletWeight (β j) k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2
  let A : Fin m → ℝ := fun j ↦ ∑' k : Fin n → ℕ, a j k
  have ha_nonneg : ∀ j k, 0 ≤ a j k :=
    fun j k ↦ mul_nonneg (polydiscDirichletWeight_nonneg (β j) k) (sq_nonneg _)
  have hA_nonneg : ∀ j, 0 ≤ A j := fun j ↦ tsum_nonneg (ha_nonneg j)
  by_cases hzero : ∃ j : Fin m, θ j ≠ 0 ∧ A j = 0
  · rcases hzero with ⟨j₀, hj₀_ne, hAj₀⟩
    have ha_zero : ∀ k, a j₀ k = 0 := fun k ↦
      le_antisymm (((hβ j₀).le_tsum k fun i _ ↦ ha_nonneg j₀ i).trans hAj₀.le) (ha_nonneg j₀ k)
    have hc_zero : ∀ k, ‖holomorphicTaylorCoeff f 0 k‖ ^ 2 = 0 := fun k ↦
      (mul_eq_zero.mp (ha_zero k)).resolve_left (polydiscDirichletWeight_ne_zero (β j₀) k)
    have hterm_zero : (fun k : Fin n → ℕ ↦
        polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2) = 0 := by
      ext k; simp [hc_zero k]
    have hprod_zero : (∏ j : Fin m, A j ^ θ j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hAj₀, Real.zero_rpow hj₀_ne])
    refine ⟨?_, ?_⟩
    · dsimp only [SatisfiesPolydiscDirichletBound]
      rw [hterm_zero]; exact summable_zero
    · rw [hterm_zero, show tsum (0 : (Fin n → ℕ) → ℝ) = ∑' _ : Fin n → ℕ, (0 : ℝ) from rfl,
        tsum_zero, hprod_zero]
  · push Not at hzero
    let S : Fin m → ℝ := fun j ↦ if θ j = 0 then 1 else A j
    have hS_pos : ∀ j, 0 < S j := fun j ↦ by
      dsimp [S]; split_ifs with hj
      · exact zero_lt_one
      · exact lt_of_le_of_ne (hA_nonneg j) (Ne.symm (hzero j hj))
    let P : ℝ := ∏ j : Fin m, S j ^ θ j
    have hP_nonneg : 0 ≤ P :=
      Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hS_pos j).le _
    let maj : (Fin n → ℕ) → ℝ := fun k ↦ P * ∑ j : Fin m, (θ j / S j) * a j k
    have hmaj_sum : Summable maj :=
      Summable.mul_left P (summable_sum fun j _ ↦ (hβ j).mul_left (θ j / S j))
    have hle_maj :
        ∀ k, polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2 ≤ maj k := by
      intro k
      rw [weight_mul_sq_sum_smul_eq_prod hθ0 hθ1 hα f k]
      have hfactor : ∀ j : Fin m, a j k ^ θ j = S j ^ θ j * (a j k / S j) ^ θ j := fun j ↦ by
        dsimp [S]; split_ifs with hj
        · simp [hj]
        · have hAj_pos : 0 < A j := lt_of_le_of_ne (hA_nonneg j) (Ne.symm (hzero j hj))
          rw [← Real.mul_rpow hAj_pos.le (div_nonneg (ha_nonneg j k) hAj_pos.le),
            mul_div_cancel₀ _ (hzero j hj)]
      have hprod_eq : (∏ j : Fin m, a j k ^ θ j) = P * ∏ j : Fin m, (a j k / S j) ^ θ j :=
        (Finset.prod_congr rfl fun j _ ↦ hfactor j).trans Finset.prod_mul_distrib
      have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ θ (fun j ↦ a j k / S j)
        (fun j _ ↦ hθ0 j) hθ1 (fun j _ ↦ div_nonneg (ha_nonneg j k) (hS_pos j).le)
      rw [hprod_eq]
      exact mul_le_mul_of_nonneg_left
        (hamgm.trans_eq (Finset.sum_congr rfl fun j _ ↦ by ring)) hP_nonneg
    have hα_sat : SatisfiesPolydiscDirichletBound α f :=
      hmaj_sum.of_nonneg_of_le
        (fun k ↦ mul_nonneg (polydiscDirichletWeight_nonneg α k) (sq_nonneg _)) hle_maj
    have htsum_maj : (∑' k : Fin n → ℕ, maj k) = P := by
      have hswap : (∑' k : Fin n → ℕ, ∑ j : Fin m, (θ j / S j) * a j k) =
          ∑ j : Fin m, ∑' k : Fin n → ℕ, (θ j / S j) * a j k :=
        Summable.tsum_finsetSum fun j _ ↦ (hβ j).mul_left (θ j / S j)
      have hsum1 : (∑ j : Fin m, (θ j / S j) * A j) = 1 :=
        (Finset.sum_congr rfl fun j _ ↦ by
          dsimp [S]; split_ifs with hj
          · simp [hj]
          · rw [div_mul_cancel₀ _ (hzero j hj)]).trans hθ1
      dsimp [maj]
      rw [tsum_mul_left, hswap]
      simp_rw [tsum_mul_left]
      rw [hsum1, mul_one]
    have hP_eq : P = ∏ j : Fin m, A j ^ θ j :=
      Finset.prod_congr rfl fun j _ ↦ by dsimp [S]; split_ifs with hj <;> simp [hj]
    exact ⟨hα_sat, (hα_sat.tsum_le_tsum hle_maj hmaj_sum).trans_eq (htsum_maj.trans hP_eq)⟩

/-- Multi-term weighted Hölder summability for `SatisfiesPolydiscDirichletBound`. -/
theorem satisfiesPolydiscDirichletBound_sum_smul {m n : ℕ}
    {θ : Fin m → ℝ} (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∑ j, θ j = 1)
    {β : Fin m → Fin n → ℝ} {α : Fin n → ℝ} (hα : α = ∑ j, θ j • β j)
    {f : (Fin n → ℂ) → ℂ} (hβ : ∀ j, SatisfiesPolydiscDirichletBound (β j) f) :
    SatisfiesPolydiscDirichletBound α f :=
  (summable_and_tsum_le_of_sum_smul hθ0 hθ1 hα hβ).1

/-- Multi-term weighted Hölder norm inequality for `Complex.PolydiscDirichletSpace`:
if `α = ∑ j, θ j • β j` with `0 ≤ θ j` and `∑ j, θ j = 1`, then
$\|f\|_{\overline{\alpha}}^2 \le \prod_{j} \|f\|_{\overline{\beta}_j}^{2 \theta_j}$. -/
theorem norm_sq_sum_smul_le_prod_rpow {m n : ℕ}
    {θ : Fin m → ℝ} (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∑ j, θ j = 1)
    {β : Fin m → Fin n → ℝ} {α : Fin n → ℝ} (hα_eq : α = ∑ j, θ j • β j)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (hβ : ∀ j, SatisfiesPolydiscDirichletBound (β j) f)
    (hα : SatisfiesPolydiscDirichletBound α f :=
      satisfiesPolydiscDirichletBound_sum_smul hθ0 hθ1 hα_eq hβ) :
    ‖mkOfDifferentiableOn α f hf hα‖ ^ 2 ≤
      ∏ j : Fin m, ‖mkOfDifferentiableOn (β j) f hf (hβ j)‖ ^ (2 * θ j) := by
  have hle := (summable_and_tsum_le_of_sum_smul hθ0 hθ1 hα_eq hβ).2
  rw [norm_sq_mkOfDifferentiableOn α f hf hα]
  refine hle.trans_eq (Finset.prod_congr rfl fun j _ ↦ ?_)
  rw [← norm_sq_mkOfDifferentiableOn (β j) f hf (hβ j),
    ← Real.rpow_natCast ‖mkOfDifferentiableOn (β j) f hf (hβ j)‖ 2,
    ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]

/-- Exact equality on monomials: multi-term weighted Hölder interpolation holds with equality
on every monomial `z ↦ ∏ i, z i ^ k i`. -/
theorem norm_sq_monomial_sum_smul_eq_prod_rpow {m n : ℕ}
    (θ : Fin m → ℝ) {β : Fin m → Fin n → ℝ} {α : Fin n → ℝ} (hα : α = ∑ j, θ j • β j)
    (k : Fin n → ℕ) :
    ‖monomial α k‖ ^ 2 = ∏ j : Fin m, ‖monomial (β j) k‖ ^ (2 * θ j) := by
  rw [norm_monomial_sq, hα, polydiscDirichletWeight_sum_smul]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  conv_rhs =>
    rw [Real.rpow_mul (norm_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, norm_monomial_sq]

end MultiTermHolder

/-! ### Section 3: Single-Coordinate Decomposition, Conjugate Chains, and Isotropic Corollary -/

section CoordinateDecomposition

private lemma prod_fin_lt_succ {m : ℕ} (g : Fin m → ℝ) {r : ℕ} (hr : r < m) :
    (∏ j : Fin m, if j.1 < r + 1 then g j else 1) =
      (∏ j : Fin m, if j.1 < r then g j else 1) * g ⟨r, hr⟩ := by
  have hpt : ∀ j : Fin m,
      (if j.1 < r + 1 then g j else 1) =
        (if j.1 < r then g j else 1) * (if j = ⟨r, hr⟩ then g j else 1) := fun j ↦ by
    by_cases h1 : j.1 < r
    · have hne : j ≠ ⟨r, hr⟩ := fun h ↦ absurd (congrArg Fin.val h) h1.ne
      rw [ite_eq_left (Nat.lt_succ_of_lt h1), ite_eq_left h1, ite_eq_right hne, mul_one]
    · by_cases h2 : j = ⟨r, hr⟩
      · subst h2; simp
      · have hnot : ¬ j.1 < r + 1 := fun hlt ↦ h2 (Fin.ext (by
          have : j.1 ≠ r := fun heq ↦ h2 (Fin.ext heq)
          omega))
        rw [ite_eq_right hnot, ite_eq_right h1, ite_eq_right h2, mul_one]
  simp_rw [hpt, Finset.prod_mul_distrib]; simp

private lemma sum_fin_lt_succ {m : ℕ} (g : Fin m → ℝ) {r : ℕ} (hr : r < m) :
    (∑ j : Fin m, if j.1 < r + 1 then g j else 0) =
      (∑ j : Fin m, if j.1 < r then g j else 0) + g ⟨r, hr⟩ := by
  have hpt : ∀ j : Fin m,
      (if j.1 < r + 1 then g j else 0) =
        (if j.1 < r then g j else 0) + (if j = ⟨r, hr⟩ then g j else 0) := fun j ↦ by
    by_cases h1 : j.1 < r
    · have hne : j ≠ ⟨r, hr⟩ := fun h ↦ absurd (congrArg Fin.val h) h1.ne
      rw [ite_eq_left (Nat.lt_succ_of_lt h1), ite_eq_left h1, ite_eq_right hne, add_zero]
    · by_cases h2 : j = ⟨r, hr⟩
      · subst h2; simp
      · have hnot : ¬ j.1 < r + 1 := fun hlt ↦ h2 (Fin.ext (by
          have : j.1 ≠ r := fun heq ↦ h2 (Fin.ext heq)
          omega))
        rw [ite_eq_right hnot, ite_eq_right h1, ite_eq_right h2, add_zero]
  simp_rw [hpt, Finset.sum_add_distrib]; simp

private lemma sum_fin_telescoping {E : Type*} [AddCommGroup E] {n : ℕ} (hn : 1 ≤ n)
    (g : Fin n → E) (T : ℕ → E)
    (hstep : ∀ {r : ℕ} (hr : r < n - 1),
      g ⟨r, lt_of_lt_of_le hr (Nat.sub_le n 1)⟩ = T r - T (r + 1))
    (hlast : g ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = T (n - 1)) :
    ∑ i : Fin n, g i = T 0 := by
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel hn)
  rw [← Equiv.sum_comp e g, Fin.sum_univ_castSucc]
  have hcast : (∑ j : Fin (n - 1), g (e j.castSucc)) =
      ∑ r ∈ Finset.range (n - 1), (T r - T (r + 1)) := by
    calc
      (∑ j : Fin (n - 1), g (e j.castSucc))
          = ∑ j : Fin (n - 1), (T j.1 - T (j.1 + 1)) :=
            Finset.sum_congr rfl fun j _ ↦ hstep j.isLt
      _ = ∑ r ∈ Finset.range (n - 1), (T r - T (r + 1)) :=
            Fin.sum_univ_eq_sum_range (fun r ↦ T r - T (r + 1)) (n - 1)
  have hlast' : g (e (Fin.last (n - 1))) = T (n - 1) := hlast
  rw [hcast, hlast', Finset.sum_range_sub' T (n - 1), sub_add_cancel]

/-- Reconstructing `α` as a weighted sum of single-coordinate vectors
`Pi.single i (c i * α i)` whenever `∀ i, c i ≠ 0`. -/
theorem sum_inv_smul_single {n : ℕ} (c α : Fin n → ℝ) (hc : ∀ i, c i ≠ 0) :
    ∑ i : Fin n, (c i)⁻¹ • Pi.single i (c i * α i) = α := by
  ext j
  rw [Finset.sum_apply]
  calc
    (∑ i : Fin n, ((c i)⁻¹ • (Pi.single i (c i * α i) : Fin n → ℝ)) j)
        = (c j)⁻¹ * (Pi.single j (c j * α j) : Fin n → ℝ) j :=
          Finset.sum_eq_single j (fun i _ hij ↦ by
            rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hij.symm, mul_zero])
            (fun h ↦ (h (Finset.mem_univ _)).elim)
    _ = (c j)⁻¹ * (c j * α j) := by rw [Pi.single_eq_same]
    _ = α j := inv_mul_cancel_left₀ (hc j) (α j)

/-- Conjugate-exponent chain `c : Fin n → ℝ` associated with `p : Fin (n - 1) → ℝ`:
`c l = p l * ∏_{j < l} p j / (p j - 1)` for `l < n - 1` and
`c (n - 1) = ∏_{j < n - 1} p j / (p j - 1)`. -/
@[expose] def holderChainExponent {n : ℕ} (p : Fin (n - 1) → ℝ) (l : Fin n) : ℝ :=
  (if h : l.1 < n - 1 then p ⟨l.1, h⟩ else 1) *
    ∏ j : Fin (n - 1), if j.1 < l.1 then p j / (p j - 1) else 1

/-- Formula for `holderChainExponent p l` when `l.1 < n - 1`. -/
theorem holderChainExponent_lt {n : ℕ} (p : Fin (n - 1) → ℝ) {l : Fin n} (hl : l.1 < n - 1) :
    holderChainExponent p l =
      p ⟨l.1, hl⟩ * ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < l.1),
        p j / (p j - 1) := by
  rw [holderChainExponent, dite_eq_left hl, Finset.prod_filter]

/-- Formula for `holderChainExponent p` at the final index `n - 1`. -/
theorem holderChainExponent_last {n : ℕ} (hn : 1 ≤ n) (p : Fin (n - 1) → ℝ) :
    holderChainExponent p ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
      ∏ j : Fin (n - 1), p j / (p j - 1) := by
  rw [holderChainExponent, dite_eq_right (lt_irrefl _), one_mul]
  exact Finset.prod_congr rfl fun j _ ↦ ite_eq_left j.isLt

/-- Positivity of every term in `holderChainExponent p` when `∀ j, 1 < p j`. -/
theorem holderChainExponent_pos {n : ℕ} {p : Fin (n - 1) → ℝ} (hp : ∀ j, 1 < p j)
    (l : Fin n) : 0 < holderChainExponent p l := by
  rw [holderChainExponent]
  refine mul_pos ?_ (Finset.prod_pos fun j _ ↦ ?_)
  · split_ifs with hl
    · exact zero_lt_one.trans (hp ⟨l.1, hl⟩)
    · exact zero_lt_one
  · split_ifs
    · exact div_pos (zero_lt_one.trans (hp j)) (sub_pos.mpr (hp j))
    · exact zero_lt_one

private def holderChainTail {n : ℕ} (p : Fin (n - 1) → ℝ) (r : ℕ) : ℝ :=
  ∏ j : Fin (n - 1), if j.1 < r then (p j - 1) / p j else 1

private lemma holderChainTail_zero {n : ℕ} (p : Fin (n - 1) → ℝ) :
    holderChainTail p 0 = 1 := by simp [holderChainTail]

private lemma holderChainTail_succ {n : ℕ} (p : Fin (n - 1) → ℝ) {r : ℕ} (hr : r < n - 1) :
    holderChainTail p (r + 1) = holderChainTail p r * ((p ⟨r, hr⟩ - 1) / p ⟨r, hr⟩) :=
  prod_fin_lt_succ (fun j ↦ (p j - 1) / p j) hr

private lemma holderChainTail_eq_inv_prod {n : ℕ} (p : Fin (n - 1) → ℝ) (r : ℕ) :
    holderChainTail p r =
      (∏ j : Fin (n - 1), if j.1 < r then p j / (p j - 1) else 1)⁻¹ := by
  dsimp [holderChainTail]
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> simp

private lemma inv_holderChainExponent_lt {n : ℕ} {p : Fin (n - 1) → ℝ}
    (hp : ∀ j, 1 < p j) {r : ℕ} (hr : r < n - 1) (hrn : r < n) :
    (holderChainExponent p ⟨r, hrn⟩)⁻¹ =
      holderChainTail p r - holderChainTail p (r + 1) := by
  have hp_pos : 0 < p ⟨r, hr⟩ := zero_lt_one.trans (hp ⟨r, hr⟩)
  rw [holderChainExponent, dite_eq_left hr, mul_inv, ← holderChainTail_eq_inv_prod p r,
    holderChainTail_succ p hr]
  field_simp [hp_pos.ne']
  ring

/-- Reciprocal sum identity for `holderChainExponent`: $\sum_{i=0}^{n-1} c_i^{-1} = 1$. -/
theorem sum_inv_holderChainExponent {n : ℕ} (hn : 1 ≤ n) {p : Fin (n - 1) → ℝ}
    (hp : ∀ j, 1 < p j) :
    ∑ l : Fin n, (holderChainExponent p l)⁻¹ = 1 := by
  rw [← holderChainTail_zero p]
  refine sum_fin_telescoping hn (fun l ↦ (holderChainExponent p l)⁻¹) (holderChainTail p)
    (fun hr ↦ inv_holderChainExponent_lt hp hr _) ?_
  rw [holderChainExponent_last hn p, holderChainTail_eq_inv_prod p]
  exact congrArg Inv.inv (Finset.prod_congr rfl fun j _ ↦ (ite_eq_left j.isLt).symm)

/-- Coordinatewise Dirichlet summability lifts across `holderChainExponent` (`n ≥ 1`). -/
theorem satisfiesPolydiscDirichletBound_of_holderChain {n : ℕ} (hn : 1 ≤ n)
    {p : Fin (n - 1) → ℝ} (hp : ∀ j, 1 < p j) (α : Fin n → ℝ)
    {f : (Fin n → ℂ) → ℂ}
    (hcoord : ∀ i : Fin n,
      SatisfiesPolydiscDirichletBound (Pi.single i (holderChainExponent p i * α i)) f) :
    SatisfiesPolydiscDirichletBound α f := by
  have hc_pos := holderChainExponent_pos hp
  exact satisfiesPolydiscDirichletBound_sum_smul
    (fun i ↦ (inv_pos.mpr (hc_pos i)).le) (sum_inv_holderChainExponent hn hp)
    (sum_inv_smul_single (holderChainExponent p) α fun i ↦ (hc_pos i).ne').symm hcoord

/-- Single-coordinate Hölder chain inequality for `Complex.PolydiscDirichletSpace`:
$\|f\|_{\overline{\alpha}}^2 \le \prod_{i=0}^{n-1} \|f\|_{c_i \alpha_i; i}^{2 / c_i}$. -/
theorem norm_sq_le_prod_single_of_holderChain {n : ℕ} (hn : 1 ≤ n)
    {p : Fin (n - 1) → ℝ} (hp : ∀ j, 1 < p j) (α : Fin n → ℝ)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (hcoord : ∀ i : Fin n,
      SatisfiesPolydiscDirichletBound (Pi.single i (holderChainExponent p i * α i)) f)
    (hα : SatisfiesPolydiscDirichletBound α f :=
      satisfiesPolydiscDirichletBound_of_holderChain hn hp α hcoord) :
    ‖mkOfDifferentiableOn α f hf hα‖ ^ 2 ≤
      ∏ i : Fin n,
        ‖mkOfDifferentiableOn (Pi.single i (holderChainExponent p i * α i)) f hf
          (hcoord i)‖ ^ (2 / holderChainExponent p i) := by
  have hc_pos := holderChainExponent_pos hp
  have hle := norm_sq_sum_smul_le_prod_rpow
    (fun i ↦ (inv_pos.mpr (hc_pos i)).le) (sum_inv_holderChainExponent hn hp)
    (sum_inv_smul_single (holderChainExponent p) α fun i ↦ (hc_pos i).ne').symm
    hf hcoord hα
  exact hle.trans_eq (Finset.prod_congr rfl fun i _ ↦ by rw [div_eq_mul_inv])

/-- General single-coordinate summability lift for any positive `c : Fin n → ℝ` satisfying
$\sum_i c_i^{-1} = 1$. -/
theorem satisfiesPolydiscDirichletBound_of_sum_inv_eq_one {n : ℕ} {c : Fin n → ℝ}
    (hc0 : ∀ i, 0 < c i) (hc1 : ∑ i, (c i)⁻¹ = 1) (α : Fin n → ℝ)
    {f : (Fin n → ℂ) → ℂ}
    (hcoord : ∀ i : Fin n, SatisfiesPolydiscDirichletBound (Pi.single i (c i * α i)) f) :
    SatisfiesPolydiscDirichletBound α f :=
  satisfiesPolydiscDirichletBound_sum_smul (fun i ↦ (inv_pos.mpr (hc0 i)).le) hc1
    (sum_inv_smul_single c α fun i ↦ (hc0 i).ne').symm hcoord

/-- General single-coordinate Hölder inequality for any positive `c : Fin n → ℝ` satisfying
$\sum_i c_i^{-1} = 1$:
$\|f\|_{\overline{\alpha}}^2 \le \prod_{i=0}^{n-1} \|f\|_{c_i \alpha_i; i}^{2 / c_i}$. -/
theorem norm_sq_le_prod_single_of_sum_inv_eq_one {n : ℕ} {c : Fin n → ℝ}
    (hc0 : ∀ i, 0 < c i) (hc1 : ∑ i, (c i)⁻¹ = 1) (α : Fin n → ℝ)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (hcoord : ∀ i : Fin n, SatisfiesPolydiscDirichletBound (Pi.single i (c i * α i)) f)
    (hα : SatisfiesPolydiscDirichletBound α f :=
      satisfiesPolydiscDirichletBound_of_sum_inv_eq_one hc0 hc1 α hcoord) :
    ‖mkOfDifferentiableOn α f hf hα‖ ^ 2 ≤
      ∏ i : Fin n,
        ‖mkOfDifferentiableOn (Pi.single i (c i * α i)) f hf (hcoord i)‖ ^ (2 / c i) := by
  have hle := norm_sq_sum_smul_le_prod_rpow (fun i ↦ (inv_pos.mpr (hc0 i)).le) hc1
    (sum_inv_smul_single c α fun i ↦ (hc0 i).ne').symm hf hcoord hα
  exact hle.trans_eq (Finset.prod_congr rfl fun i _ ↦ by rw [div_eq_mul_inv])

/-- Inverse map to `holderChainExponent`:
$p_l = c_l \left(1 - \sum_{j < l} c_j^{-1}\right)$ for `l : Fin (n - 1)`. -/
@[expose] def holderChainInverse {n : ℕ} (c : Fin n → ℝ) (l : Fin (n - 1)) : ℝ :=
  c ⟨l.1, lt_of_lt_of_le l.isLt (Nat.sub_le n 1)⟩ *
    (1 - ∑ j : Fin n, if j.1 < l.1 then (c j)⁻¹ else 0)

private def tailInvSum {n : ℕ} (c : Fin n → ℝ) (r : ℕ) : ℝ :=
  1 - ∑ j : Fin n, if j.1 < r then (c j)⁻¹ else 0

private lemma tailInvSum_zero {n : ℕ} (c : Fin n → ℝ) : tailInvSum c 0 = 1 := by
  simp [tailInvSum]

private lemma tailInvSum_succ {n : ℕ} (c : Fin n → ℝ) {r : ℕ} (hr : r < n) :
    tailInvSum c (r + 1) = tailInvSum c r - (c ⟨r, hr⟩)⁻¹ := by
  dsimp [tailInvSum]; rw [sum_fin_lt_succ (fun j ↦ (c j)⁻¹) hr]; ring

private lemma tailInvSum_eq_sum_ge {n : ℕ} {c : Fin n → ℝ} (hc1 : ∑ i, (c i)⁻¹ = 1) (r : ℕ) :
    tailInvSum c r = ∑ j : Fin n, if r ≤ j.1 then (c j)⁻¹ else 0 := by
  dsimp [tailInvSum]
  rw [← hc1, sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.1 < r
  · rw [ite_eq_left hj, ite_eq_right (not_le.mpr hj), zero_add]
  · rw [ite_eq_right hj, ite_eq_left (not_lt.mp hj), add_zero]

private lemma tailInvSum_pos {n : ℕ} {c : Fin n → ℝ} (hc0 : ∀ i, 0 < c i)
    (hc1 : ∑ i, (c i)⁻¹ = 1) {r : ℕ} (hr : r < n) :
    0 < tailInvSum c r := by
  rw [tailInvSum_eq_sum_ge hc1 r]
  have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ if r ≤ j.1 then (c j)⁻¹ else 0 := fun j _ ↦ by
    split_ifs <;> [exact (inv_pos.mpr (hc0 j)).le; exact le_rfl]
  have hterm : 0 < if r ≤ (⟨r, hr⟩ : Fin n).1 then (c ⟨r, hr⟩)⁻¹ else 0 := by
    simp [inv_pos.mpr (hc0 ⟨r, hr⟩)]
  exact lt_of_lt_of_le hterm (Finset.single_le_sum hnonneg (Finset.mem_univ _))

/-- Every coordinate of `holderChainInverse c` exceeds `1` when `∀ i, 0 < c i` and
$\sum_i c_i^{-1} = 1$. -/
theorem one_lt_holderChainInverse {n : ℕ} {c : Fin n → ℝ} (hc0 : ∀ i, 0 < c i)
    (hc1 : ∑ i, (c i)⁻¹ = 1) (l : Fin (n - 1)) :
    1 < holderChainInverse c l := by
  have hl_n : l.1 < n := lt_of_lt_of_le l.isLt (Nat.sub_le n 1)
  have hl_last : l.1 < n - 1 := l.isLt
  have hn1 : 1 ≤ n := by omega
  let i_l : Fin n := ⟨l.1, hl_n⟩
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn1 zero_lt_one⟩
  have hne : i_l ≠ i_last := fun h ↦ absurd (congrArg Fin.val h) hl_last.ne
  rw [holderChainInverse]
  change 1 < c i_l * tailInvSum c l.1
  rw [tailInvSum_eq_sum_ge hc1 l.1]
  have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ if l.1 ≤ j.1 then (c j)⁻¹ else 0 := fun j _ ↦ by
    split_ifs <;> [exact (inv_pos.mpr (hc0 j)).le; exact le_rfl]
  have hge_last : (c i_l)⁻¹ + (c i_last)⁻¹ ≤
      ∑ j : Fin n, if l.1 ≤ j.1 then (c j)⁻¹ else 0 := by
    simpa [i_l, i_last, hl_last.le] using
      Finset.add_le_sum hnonneg (Finset.mem_univ i_l) (Finset.mem_univ i_last) hne
  have hstrict : (c i_l)⁻¹ < ∑ j : Fin n, if l.1 ≤ j.1 then (c j)⁻¹ else 0 :=
    (lt_add_of_pos_right _ (inv_pos.mpr (hc0 i_last))).trans_le hge_last
  calc
    1 = c i_l * (c i_l)⁻¹ := (mul_inv_cancel₀ (hc0 i_l).ne').symm
    _ < c i_l * ∑ j : Fin n, if l.1 ≤ j.1 then (c j)⁻¹ else 0 :=
        mul_lt_mul_of_pos_left hstrict (hc0 i_l)

/-- Right-inverse identity: `holderChainExponent (holderChainInverse c) = c`. -/
theorem holderChainExponent_holderChainInverse {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℝ}
    (hc0 : ∀ i, 0 < c i) (hc1 : ∑ i, (c i)⁻¹ = 1) :
    holderChainExponent (holderChainInverse c) = c := by
  have htail_ratio : ∀ r ≤ n - 1,
      holderChainTail (holderChainInverse c) r = tailInvSum c r := fun r hr ↦ by
    induction r with
    | zero => rw [holderChainTail_zero, tailInvSum_zero]
    | succ r ih =>
      have hr_lt : r < n - 1 := Nat.lt_of_succ_le hr
      have hr_n : r < n := lt_of_lt_of_le hr_lt (Nat.sub_le n 1)
      rw [holderChainTail_succ _ hr_lt, ih hr_lt.le, tailInvSum_succ c hr_n]
      have hts_pos := tailInvSum_pos hc0 hc1 hr_n
      have hc_ne : c ⟨r, hr_n⟩ ≠ 0 := (hc0 ⟨r, hr_n⟩).ne'
      change (tailInvSum c r) * ((c ⟨r, hr_n⟩ * tailInvSum c r - 1) /
        (c ⟨r, hr_n⟩ * tailInvSum c r)) = tailInvSum c r - (c ⟨r, hr_n⟩)⁻¹
      field_simp [hts_pos.ne', hc_ne]
  ext l
  by_cases hl : l.1 < n - 1
  · have hlt := holderChainTail_eq_inv_prod (holderChainInverse c) l.1
    rw [htail_ratio l.1 hl.le] at hlt
    rw [holderChainExponent, dite_eq_left hl, ← inv_inv (∏ j : Fin (n - 1), _), ← hlt]
    have hts_pos := tailInvSum_pos hc0 hc1 l.isLt
    change (c ⟨l.1, l.isLt⟩ * tailInvSum c l.1) * (tailInvSum c l.1)⁻¹ = c l
    rw [mul_inv_cancel_right₀ hts_pos.ne']
  · have hl_eq : l = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
      Fin.ext (by have := l.isLt; dsimp; omega)
    subst hl_eq
    have hlt := holderChainTail_eq_inv_prod (holderChainInverse c) (n - 1)
    rw [htail_ratio (n - 1) le_rfl] at hlt
    rw [holderChainExponent_last hn, ← inv_inv (∏ j : Fin (n - 1), _)]
    have hprod_eq : (∏ j : Fin (n - 1), holderChainInverse c j / (holderChainInverse c j - 1)) =
        ∏ j : Fin (n - 1), if j.1 < n - 1 then
          holderChainInverse c j / (holderChainInverse c j - 1) else 1 :=
      Finset.prod_congr rfl fun j _ ↦ (ite_eq_left j.isLt).symm
    rw [hprod_eq, ← hlt, tailInvSum_eq_sum_ge hc1 (n - 1)]
    have hsum_last : (∑ j : Fin n, if n - 1 ≤ j.1 then (c j)⁻¹ else 0) =
        (c ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)⁻¹ := by
      refine (Finset.sum_eq_single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
        (fun j _ hj ↦ ite_eq_right fun hle ↦ hj (Fin.ext (by have := j.isLt; dsimp at *; omega)))
        (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
      simp
    rw [hsum_last, inv_inv]

/-- Left-inverse identity: `holderChainInverse (holderChainExponent p) = p`. -/
theorem holderChainInverse_holderChainExponent {n : ℕ} (hn : 1 ≤ n) {p : Fin (n - 1) → ℝ}
    (hp : ∀ j, 1 < p j) :
    holderChainInverse (holderChainExponent p) = p := by
  ext l
  rw [holderChainInverse]
  have hsum : (∑ j : Fin n, if j.1 < l.1 then (holderChainExponent p j)⁻¹ else 0) =
      1 - holderChainTail p l.1 := by
    let g : ℕ → ℝ := fun r ↦
      if hr : r < n then (if r < l.1 then (holderChainExponent p ⟨r, hr⟩)⁻¹ else 0) else 0
    have hsum_r : (∑ j : Fin n, if j.1 < l.1 then (holderChainExponent p j)⁻¹ else 0) =
        ∑ r ∈ Finset.range l.1, (holderChainTail p r - holderChainTail p (r + 1)) := by
      calc
        (∑ j : Fin n, if j.1 < l.1 then (holderChainExponent p j)⁻¹ else 0)
            = ∑ j : Fin n, g j.1 := Finset.sum_congr rfl fun j _ ↦ by
                dsimp [g]; split_ifs <;> first | rfl | exact absurd j.isLt (by assumption)
        _ = ∑ r ∈ Finset.range n, g r := Fin.sum_univ_eq_sum_range g n
        _ = ∑ r ∈ Finset.range n, if r < l.1 then g r else 0 :=
              Finset.sum_congr rfl fun r _ ↦ by dsimp [g]; split_ifs <;> rfl
        _ = ∑ r ∈ Finset.filter (fun r ↦ r < l.1) (Finset.range n), g r :=
              (Finset.sum_filter (fun r ↦ r < l.1) g).symm
        _ = ∑ r ∈ Finset.range l.1, g r := by
              congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_range]
              have := l.isLt; omega
        _ = ∑ r ∈ Finset.range l.1, (holderChainTail p r - holderChainTail p (r + 1)) :=
              Finset.sum_congr rfl fun r hr ↦ by
                have hrl : r < l.1 := Finset.mem_range.mp hr
                have hr1 : r < n - 1 := hrl.trans l.isLt
                have hrn : r < n := lt_of_lt_of_le hr1 (Nat.sub_le n 1)
                dsimp [g]
                rw [dite_eq_left hrn, ite_eq_left hrl, inv_holderChainExponent_lt hp hr1 hrn]
    rw [hsum_r, Finset.sum_range_sub' (holderChainTail p) l.1, holderChainTail_zero]
  rw [hsum, show 1 - (1 - holderChainTail p l.1) = holderChainTail p l.1 by ring,
    holderChainExponent, dite_eq_left l.isLt, holderChainTail_eq_inv_prod p l.1, mul_assoc]
  have hprod_ne : (∏ j : Fin (n - 1), if j.1 < l.1 then p j / (p j - 1) else 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      split_ifs
      · exact div_ne_zero (zero_lt_one.trans (hp j)).ne' (sub_pos.mpr (hp j)).ne'
      · exact one_ne_zero
  rw [mul_inv_cancel₀ hprod_ne, mul_one]

/-- Explicit bijection between `p : Fin (n - 1) → ℝ` with `∀ j, 1 < p j` and positive chains
`c : Fin n → ℝ` with $\sum_i c_i^{-1} = 1$, for `n ≥ 1`. -/
@[expose] def holderChainEquiv {n : ℕ} (hn : 1 ≤ n) :
    {p : Fin (n - 1) → ℝ // ∀ j, 1 < p j} ≃
      {c : Fin n → ℝ // (∀ i, 0 < c i) ∧ ∑ i, (c i)⁻¹ = 1} where
  toFun p := ⟨holderChainExponent p.1,
    ⟨holderChainExponent_pos p.2, sum_inv_holderChainExponent hn p.2⟩⟩
  invFun c := ⟨holderChainInverse c.1, one_lt_holderChainInverse c.2.1 c.2.2⟩
  left_inv p := Subtype.ext (holderChainInverse_holderChainExponent hn p.2)
  right_inv c := Subtype.ext (holderChainExponent_holderChainInverse hn c.2.1 c.2.2)

private lemma isotropic_p_gt_one {n : ℕ} (hn : 1 ≤ n) (j : Fin (n - 1)) :
    1 < (n : ℝ) - (j : ℝ) := by
  have hj : (j.1 : ℝ) + 1 ≤ (n - 1 : ℕ) := by exact_mod_cast j.isLt
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  linarith

private lemma prod_isotropic_q_lt {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (hr : r ≤ n - 1) :
    (∏ j : Fin (n - 1),
        if j.1 < r then ((n : ℝ) - (j : ℝ)) / ((n : ℝ) - (j : ℝ) - 1) else 1) =
      (n : ℝ) / ((n : ℝ) - (r : ℝ)) := by
  induction r with
  | zero =>
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    simp [div_self hn0]
  | succ r ih =>
    have hr_lt : r < n - 1 := Nat.lt_of_succ_le hr
    rw [prod_fin_lt_succ (fun j ↦ ((n : ℝ) - (j : ℝ)) / ((n : ℝ) - (j : ℝ) - 1)) hr_lt,
      ih hr_lt.le]
    have hnr_ne : (n : ℝ) - (r : ℝ) ≠ 0 := by
      have hlt : (r : ℝ) < (n : ℝ) := by exact_mod_cast (show r < n by omega)
      linarith
    have hnr1_ne : (n : ℝ) - ((r + 1 : ℕ) : ℝ) ≠ 0 := by
      have hlt : ((r + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (show r + 1 < n by omega)
      linarith
    have hsub : (n : ℝ) - (r : ℝ) - 1 = (n : ℝ) - ((r + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; ring
    change ((n : ℝ) / ((n : ℝ) - (r : ℝ))) *
        (((n : ℝ) - (r : ℝ)) / ((n : ℝ) - (r : ℝ) - 1)) = _
    rw [hsub]
    field_simp [hnr_ne, hnr1_ne]

/-- Telescoping identity for the isotropic descending chain $p_j = n - j$ (`n ≥ 1`):
`holderChainExponent (fun j ↦ (n : ℝ) - (j : ℝ)) = fun _ ↦ (n : ℝ)`. -/
theorem holderChainExponent_isotropic (n : ℕ) (hn : 1 ≤ n) :
    holderChainExponent (fun j : Fin (n - 1) ↦ (n : ℝ) - (j : ℝ)) = fun _ ↦ (n : ℝ) := by
  ext l
  by_cases hl : l.1 < n - 1
  · rw [holderChainExponent, dite_eq_left hl, prod_isotropic_q_lt hn hl.le]
    have hnl_ne : (n : ℝ) - (l.1 : ℝ) ≠ 0 := by
      have hlt : (l.1 : ℝ) < (n : ℝ) := by exact_mod_cast l.isLt
      linarith
    exact mul_div_cancel₀ _ hnl_ne
  · have hl_eq : l = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
      Fin.ext (by have := l.isLt; dsimp; omega)
    subst hl_eq
    rw [holderChainExponent_last hn]
    have hprod_all :
        (∏ j : Fin (n - 1), ((n : ℝ) - (j : ℝ)) / ((n : ℝ) - (j : ℝ) - 1)) =
          ∏ j : Fin (n - 1),
            if j.1 < n - 1 then ((n : ℝ) - (j : ℝ)) / ((n : ℝ) - (j : ℝ) - 1) else 1 :=
      Finset.prod_congr rfl fun j _ ↦ (ite_eq_left j.isLt).symm
    rw [hprod_all, prod_isotropic_q_lt hn le_rfl,
      show (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 by rw [Nat.cast_sub hn, Nat.cast_one]; ring, div_one]

/-- Isotropic coordinatewise summability lift for `n ≥ 1`. -/
theorem satisfiesPolydiscDirichletBound_of_isotropic_single {n : ℕ} (hn : 1 ≤ n)
    (α : Fin n → ℝ) {f : (Fin n → ℂ) → ℂ}
    (hcoord : ∀ i : Fin n, SatisfiesPolydiscDirichletBound (Pi.single i ((n : ℝ) * α i)) f) :
    SatisfiesPolydiscDirichletBound α f := by
  have hchain := holderChainExponent_isotropic n hn
  have hcoord' : ∀ i : Fin n,
      SatisfiesPolydiscDirichletBound
        (Pi.single i (holderChainExponent (fun j : Fin (n - 1) ↦ (n : ℝ) - (j : ℝ)) i * α i))
        f := fun i ↦ by rw [hchain]; exact hcoord i
  exact satisfiesPolydiscDirichletBound_of_holderChain hn (isotropic_p_gt_one hn) α hcoord'

/-- Isotropic single-coordinate interpolation inequality (`n ≥ 1`):
$\|f\|_{\overline{\alpha}}^2 \le \prod_{i=0}^{n-1} \|f\|_{n \alpha_i; i}^{2 / n}$. -/
theorem norm_sq_le_prod_single_isotropic {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℝ)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (hcoord : ∀ i : Fin n, SatisfiesPolydiscDirichletBound (Pi.single i ((n : ℝ) * α i)) f)
    (hα : SatisfiesPolydiscDirichletBound α f :=
      satisfiesPolydiscDirichletBound_of_isotropic_single hn α hcoord) :
    ‖mkOfDifferentiableOn α f hf hα‖ ^ 2 ≤
      ∏ i : Fin n,
        ‖mkOfDifferentiableOn (Pi.single i ((n : ℝ) * α i)) f hf (hcoord i)‖ ^ (2 / (n : ℝ)) := by
  let p : Fin (n - 1) → ℝ := fun j ↦ (n : ℝ) - (j : ℝ)
  have hchain := holderChainExponent_isotropic n hn
  have hcoord' : ∀ i : Fin n,
      SatisfiesPolydiscDirichletBound (Pi.single i (holderChainExponent p i * α i)) f :=
    fun i ↦ by rw [hchain]; exact hcoord i
  have hle := norm_sq_le_prod_single_of_holderChain hn
    (isotropic_p_gt_one hn) α hf hcoord' hα
  refine hle.trans_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
  have hi : holderChainExponent p i = (n : ℝ) := congrFun hchain i
  rw [norm_mkOfDifferentiableOn_congr (by rw [hi]) hf (hcoord' i) (hcoord i), hi]

end CoordinateDecomposition

/-! ### Section 4: Two-Parameter Shift Interpolation and Iterated Shift Chains -/

section ShiftInterpolation

private lemma one_lt_of_inv_add_inv_eq_one {p q : ℝ} (hp : 1 < p) (hpq : p⁻¹ + q⁻¹ = 1) :
    1 < q := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpinv : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have hqinv : q⁻¹ = 1 - p⁻¹ := by linarith
  have hqinv_pos : 0 < q⁻¹ := by linarith
  have hqinv_lt : q⁻¹ < 1 := by have : 0 < p⁻¹ := inv_pos.mpr hp0; linarith
  exact (one_lt_inv₀ hqinv_pos).mpr hqinv_lt |>.trans_eq (inv_inv q)

private lemma convex_two_shift_eq {n : ℕ} (α V U : Fin n → ℝ) {p q : ℝ}
    (hp : 1 < p) (hpq : p⁻¹ + q⁻¹ = 1) :
    α + V = p⁻¹ • (α - U + p • V) + q⁻¹ • (α + (q - 1) • U) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans (one_lt_of_inv_add_inv_eq_one hp hpq)).ne'
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : p⁻¹ * (p * V i) = V i := by field_simp [hp0]
  have h2 : q⁻¹ * (q - 1) = 1 - q⁻¹ := by field_simp [hq0]
  have h3 : -p⁻¹ + (1 - q⁻¹) = 0 := by linarith
  calc
    α i + V i
        = (p⁻¹ + q⁻¹) * α i + (-p⁻¹ + (1 - q⁻¹)) * U i + p⁻¹ * (p * V i) := by
          rw [hpq, h3, h1]; ring
    _ = p⁻¹ * (α i - U i + p * V i) + q⁻¹ * (α i + (q - 1) * U i) := by
          rw [mul_add (q⁻¹), ← mul_assoc (q⁻¹), h2]; ring

/-- Two-parameter Hölder summability lift for `α + V`. -/
theorem satisfiesPolydiscDirichletBound_add_of_holder {n : ℕ} {α V U : Fin n → ℝ}
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : p⁻¹ + q⁻¹ = 1)
    {f : (Fin n → ℂ) → ℂ}
    (h1 : SatisfiesPolydiscDirichletBound (α - U + p • V) f)
    (h2 : SatisfiesPolydiscDirichletBound (α + (q - 1) • U) f) :
    SatisfiesPolydiscDirichletBound (α + V) f := by
  have hθ0 : ∀ j : Fin 2, 0 ≤ ![p⁻¹, q⁻¹] j := fun j ↦ by
    fin_cases j <;> exact (inv_pos.mpr (zero_lt_one.trans (by assumption))).le
  have hθ1 : ∑ j : Fin 2, ![p⁻¹, q⁻¹] j = 1 := by simpa [Fin.sum_univ_two] using hpq
  have hα_eq : α + V = ∑ j : Fin 2, ![p⁻¹, q⁻¹] j • ![α - U + p • V, α + (q - 1) • U] j := by
    rw [Fin.sum_univ_two]; exact convex_two_shift_eq α V U hp hpq
  exact satisfiesPolydiscDirichletBound_sum_smul hθ0 hθ1 hα_eq fun j ↦ by
    fin_cases j <;> assumption

/-- Two-parameter shift interpolation inequality:
$\|f\|_{\overline{\alpha} + V}^2 \le \|f\|_{\overline{\alpha} - U + p V}^{2/p}
\|f\|_{\overline{\alpha} + (q - 1) U}^{2/q}$. -/
theorem norm_sq_add_le_of_holder {n : ℕ} {α V U : Fin n → ℝ}
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : p⁻¹ + q⁻¹ = 1)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (h1 : SatisfiesPolydiscDirichletBound (α - U + p • V) f)
    (h2 : SatisfiesPolydiscDirichletBound (α + (q - 1) • U) f)
    (hα : SatisfiesPolydiscDirichletBound (α + V) f :=
      satisfiesPolydiscDirichletBound_add_of_holder hp hq hpq h1 h2) :
    ‖mkOfDifferentiableOn (α + V) f hf hα‖ ^ 2 ≤
      ‖mkOfDifferentiableOn (α - U + p • V) f hf h1‖ ^ (2 / p) *
        ‖mkOfDifferentiableOn (α + (q - 1) • U) f hf h2‖ ^ (2 / q) := by
  have hθ0 : ∀ j : Fin 2, 0 ≤ ![p⁻¹, q⁻¹] j := fun j ↦ by
    fin_cases j <;> exact (inv_pos.mpr (zero_lt_one.trans (by assumption))).le
  have hθ1 : ∑ j : Fin 2, ![p⁻¹, q⁻¹] j = 1 := by simpa [Fin.sum_univ_two] using hpq
  have hα_eq : α + V = ∑ j : Fin 2, ![p⁻¹, q⁻¹] j • ![α - U + p • V, α + (q - 1) • U] j := by
    rw [Fin.sum_univ_two]; exact convex_two_shift_eq α V U hp hpq
  have hβ : ∀ j : Fin 2,
      SatisfiesPolydiscDirichletBound (![α - U + p • V, α + (q - 1) • U] j) f :=
    fun j ↦ by fin_cases j <;> assumption
  have hle := norm_sq_sum_smul_le_prod_rpow hθ0 hθ1 hα_eq hf hβ hα
  rw [Fin.prod_univ_two] at hle
  refine hle.trans_eq ?_
  have h0 : ![α - U + p • V, α + (q - 1) • U] 0 = α - U + p • V := rfl
  have h0' : ![α - U + p • V, α + (q - 1) • U] 1 = α + (q - 1) • U := rfl
  rw [norm_mkOfDifferentiableOn_congr h0 hf _ h1, norm_mkOfDifferentiableOn_congr h0' hf _ h2,
    show ![p⁻¹, q⁻¹] 0 = p⁻¹ from rfl, show ![p⁻¹, q⁻¹] 1 = q⁻¹ from rfl,
    div_eq_mul_inv, div_eq_mul_inv]

/-- Inductive shift step `V'_k` for an `m`-step iterated two-parameter Hölder shift chain in
dimension `n`: `V'_0 = -U_0 + p_0 • V` and `V'_{k+1} = -U_{k+1} + (p_{k+1} * (q_k - 1)) • U_k`. -/
@[expose] def iteratedShiftStep {m n : ℕ} (V : Fin n → ℝ) (U : Fin m → Fin n → ℝ)
    (p q : Fin m → ℝ) (k : Fin m) : Fin n → ℝ :=
  if hk : k.1 = 0 then
    -U k + p k • V
  else
    let j : Fin m := ⟨k.1 - 1, by have := k.isLt; omega⟩;
    -U k + (p k * (q j - 1)) • U j

/-- Evaluation of `iteratedShiftStep` at index `0` (`0 < m`). -/
theorem iteratedShiftStep_zero {m n : ℕ} (hm : 0 < m) (V : Fin n → ℝ) (U : Fin m → Fin n → ℝ)
    (p q : Fin m → ℝ) :
    iteratedShiftStep V U p q ⟨0, hm⟩ = -U ⟨0, hm⟩ + p ⟨0, hm⟩ • V := by
  rw [iteratedShiftStep, dite_eq_left rfl]

/-- Evaluation of `iteratedShiftStep` at successor indices `k + 1 < m`. -/
theorem iteratedShiftStep_succ {m n : ℕ} (V : Fin n → ℝ) (U : Fin m → Fin n → ℝ)
    (p q : Fin m → ℝ) {k : ℕ} (hk : k + 1 < m) :
    iteratedShiftStep V U p q ⟨k + 1, hk⟩ =
      -U ⟨k + 1, hk⟩ +
        (p ⟨k + 1, hk⟩ * (q ⟨k, Nat.lt_of_succ_lt hk⟩ - 1)) • U ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  rw [iteratedShiftStep, dite_eq_right (Nat.succ_ne_zero k)]
  rfl

/-- Final shift vector for an `m`-step iterated two-parameter Hölder shift chain:
`(q_{m-1} - 1) • U_{m-1}` when `0 < m`, and `V` when `m = 0`. -/
@[expose] def iteratedShiftFinal {m n : ℕ} (V : Fin n → ℝ) (U : Fin m → Fin n → ℝ)
    (q : Fin m → ℝ) : Fin n → ℝ :=
  if h : 0 < m then
    let last : Fin m := ⟨m - 1, Nat.sub_lt h zero_lt_one⟩;
    (q last - 1) • U last
  else
    V

/-- For zero shift steps (`m = 0`), `iteratedShiftFinal` is `V`. -/
@[simp]
theorem iteratedShiftFinal_zero {n : ℕ} (V : Fin n → ℝ) (U : Fin 0 → Fin n → ℝ)
    (q : Fin 0 → ℝ) :
    iteratedShiftFinal V U q = V := by
  rw [iteratedShiftFinal, dite_eq_right (lt_irrefl 0)]

/-- Explicit formula for `iteratedShiftFinal` when `0 < m`. -/
theorem iteratedShiftFinal_of_pos {m n : ℕ} (hm : 0 < m) (V : Fin n → ℝ)
    (U : Fin m → Fin n → ℝ) (q : Fin m → ℝ) :
    iteratedShiftFinal V U q =
      (q ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ - 1) • U ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
  rw [iteratedShiftFinal, dite_eq_left hm]

/-- Combined `Fin (m + 1)`-indexed family of shifted Dirichlet parameters `α + V'_k` (`k < m`)
and `α + V_{\mathrm{fin}}` (`k = m`). -/
@[expose] def iteratedShiftWeight {m n : ℕ} (α V : Fin n → ℝ) (U : Fin m → Fin n → ℝ)
    (p q : Fin m → ℝ) (i : Fin (m + 1)) : Fin n → ℝ :=
  if hi : i.1 < m then
    α + iteratedShiftStep V U p q ⟨i.1, hi⟩
  else
    α + iteratedShiftFinal V U q

/-- `Fin (m + 1)`-indexed Hölder convex weights for an `m`-step iterated shift chain:
`(p_k * ∏_{j < k} q_j)⁻¹` for `k < m` and `(∏_j q_j)⁻¹` for `k = m`. -/
@[expose] def iteratedShiftCoeff {m : ℕ} (p q : Fin m → ℝ) (i : Fin (m + 1)) : ℝ :=
  if hi : i.1 < m then
    (p ⟨i.1, hi⟩ * ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1), q j)⁻¹
  else
    (∏ j : Fin m, q j)⁻¹

private def shiftPrefixInvQ {m : ℕ} (q : Fin m → ℝ) (r : ℕ) : ℝ :=
  (∏ j : Fin m, if j.1 < r then q j else 1)⁻¹

private lemma shiftPrefixInvQ_zero {m : ℕ} (q : Fin m → ℝ) :
    shiftPrefixInvQ q 0 = 1 := by simp [shiftPrefixInvQ]

private lemma shiftPrefixInvQ_succ {m : ℕ} (q : Fin m → ℝ) {r : ℕ} (hr : r < m) :
    shiftPrefixInvQ q (r + 1) = shiftPrefixInvQ q r * (q ⟨r, hr⟩)⁻¹ := by
  dsimp [shiftPrefixInvQ]; rw [prod_fin_lt_succ q hr, mul_inv]

private lemma sum_fin_succ_telescoping {E : Type*} [AddCommGroup E] {m : ℕ}
    (g : Fin (m + 1) → E) (T : ℕ → E)
    (hstep : ∀ k : Fin m, g k.castSucc = T k.1 - T (k.1 + 1))
    (hlast : g (Fin.last m) = T m) :
    ∑ i : Fin (m + 1), g i = T 0 := by
  rw [Fin.sum_univ_castSucc, hlast]
  have hcast : (∑ k : Fin m, g k.castSucc) = ∑ r ∈ Finset.range m, (T r - T (r + 1)) := by
    calc
      (∑ k : Fin m, g k.castSucc)
          = ∑ k : Fin m, (T k.1 - T (k.1 + 1)) := Finset.sum_congr rfl fun k _ ↦ hstep k
      _ = ∑ r ∈ Finset.range m, (T r - T (r + 1)) :=
            Fin.sum_univ_eq_sum_range (fun r ↦ T r - T (r + 1)) m
  rw [hcast, Finset.sum_range_sub' T m, sub_add_cancel]

/-- Positivity of `iteratedShiftCoeff p q i` when `1 < p j` and `(p j)⁻¹ + (q j)⁻¹ = 1`. -/
theorem iteratedShiftCoeff_pos {m : ℕ} {p q : Fin m → ℝ} (hp : ∀ j, 1 < p j)
    (hpq : ∀ j, (p j)⁻¹ + (q j)⁻¹ = 1) (i : Fin (m + 1)) :
    0 < iteratedShiftCoeff p q i := by
  have hq : ∀ j, 1 < q j := fun j ↦ one_lt_of_inv_add_inv_eq_one (hp j) (hpq j)
  rw [iteratedShiftCoeff]
  split_ifs
  · exact inv_pos.mpr (mul_pos (zero_lt_one.trans (hp _))
      (Finset.prod_pos fun j _ ↦ zero_lt_one.trans (hq j)))
  · exact inv_pos.mpr (Finset.prod_pos fun j _ ↦ zero_lt_one.trans (hq j))

/-- Convex-weight normalization: `∑ i : Fin (m + 1), iteratedShiftCoeff p q i = 1`. -/
theorem sum_iteratedShiftCoeff {m : ℕ} {p q : Fin m → ℝ}
    (hpq : ∀ j, (p j)⁻¹ + (q j)⁻¹ = 1) :
    ∑ i : Fin (m + 1), iteratedShiftCoeff p q i = 1 := by
  rw [← shiftPrefixInvQ_zero q]
  refine sum_fin_succ_telescoping (iteratedShiftCoeff p q) (shiftPrefixInvQ q) ?_ ?_
  · intro k
    have hk : k.castSucc.1 < m := k.isLt
    rw [iteratedShiftCoeff, dite_eq_left hk, Finset.prod_filter, mul_inv,
      shiftPrefixInvQ_succ q k.isLt]
    change (p k)⁻¹ * shiftPrefixInvQ q k.1 =
      shiftPrefixInvQ q k.1 - shiftPrefixInvQ q k.1 * (q k)⁻¹
    rw [show (p k)⁻¹ = 1 - (q k)⁻¹ by linarith [hpq k]]; ring
  · have hlast_nlt : ¬ (Fin.last m).1 < m := lt_irrefl m
    rw [iteratedShiftCoeff, dite_eq_right hlast_nlt]
    exact congrArg Inv.inv (Finset.prod_congr rfl fun j _ ↦ (ite_eq_left j.isLt).symm)

private def iteratedShiftTailVec {m n : ℕ} (V : Fin n → ℝ) (U : Fin m → Fin n → ℝ)
    (q : Fin m → ℝ) (r : ℕ) : Fin n → ℝ :=
  if r = 0 then
    V
  else if hrm : r - 1 < m then
    let j : Fin m := ⟨r - 1, hrm⟩;
    shiftPrefixInvQ q r • ((q j - 1) • U j)
  else
    0

/-- Convex-combination reconstruction of `α + V` from `iteratedShiftWeight` and
`iteratedShiftCoeff` for arbitrary chain length `m` and polydisc dimension `n`. -/
theorem sum_smul_iteratedShiftWeight {m n : ℕ} (α V : Fin n → ℝ)
    (U : Fin m → Fin n → ℝ) {p q : Fin m → ℝ}
    (hp : ∀ j, 1 < p j) (hpq : ∀ j, (p j)⁻¹ + (q j)⁻¹ = 1) :
    ∑ i : Fin (m + 1), iteratedShiftCoeff p q i • iteratedShiftWeight α V U p q i = α + V := by
  have hq : ∀ j, 1 < q j := fun j ↦ one_lt_of_inv_add_inv_eq_one (hp j) (hpq j)
  have hstep : ∀ k : Fin m,
      iteratedShiftCoeff p q k.castSucc • iteratedShiftStep V U p q k =
        iteratedShiftTailVec V U q k.1 - iteratedShiftTailVec V U q (k.1 + 1) := by
    intro k
    have hk : k.castSucc.1 < m := k.isLt
    have hcoeff : iteratedShiftCoeff p q k.castSucc =
        (p k)⁻¹ * shiftPrefixInvQ q k.1 := by
      rw [iteratedShiftCoeff, dite_eq_left hk, Finset.prod_filter, mul_inv]; rfl
    have hp_ne : p k ≠ 0 := (zero_lt_one.trans (hp k)).ne'
    have hq_ne : q k ≠ 0 := (zero_lt_one.trans (hq k)).ne'
    have hinv_p : (p k)⁻¹ = (q k)⁻¹ * (q k - 1) := by
      rw [show (p k)⁻¹ = 1 - (q k)⁻¹ by linarith [hpq k]]; field_simp [hq_ne]
    have htail_succ : iteratedShiftTailVec V U q (k.1 + 1) =
        ((p k)⁻¹ * shiftPrefixInvQ q k.1) • U k := by
      have hk_sub : k.1 + 1 - 1 < m := by omega
      rw [iteratedShiftTailVec, ite_eq_right (Nat.succ_ne_zero k.1),
        dite_eq_left hk_sub, shiftPrefixInvQ_succ q k.isLt, smul_smul]
      have hidx : (⟨k.1 + 1 - 1, hk_sub⟩ : Fin m) = k :=
        Fin.ext (Nat.add_sub_cancel k.1 1)
      rw [hidx, hinv_p]
      congr 1; ring
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_pos
    · have hk_eq : k = ⟨0, hk0 ▸ k.isLt⟩ := Fin.ext hk0
      rw [hk0, hk_eq, iteratedShiftStep_zero (hk0 ▸ k.isLt)]
      have hcoeff0 : iteratedShiftCoeff p q (⟨0, hk0 ▸ k.isLt⟩ : Fin m).castSucc =
          (p ⟨0, hk0 ▸ k.isLt⟩)⁻¹ := by
        simpa [hk_eq, hk0, shiftPrefixInvQ_zero] using hcoeff
      have htail1 : iteratedShiftTailVec V U q 1 =
          (p ⟨0, hk0 ▸ k.isLt⟩)⁻¹ • U ⟨0, hk0 ▸ k.isLt⟩ := by
        simpa [hk_eq, hk0, shiftPrefixInvQ_zero] using htail_succ
      have hp0_ne : p ⟨0, hk0 ▸ k.isLt⟩ ≠ 0 := by simpa [hk_eq] using hp_ne
      have htail0 : iteratedShiftTailVec V U q 0 = V := by
        rw [iteratedShiftTailVec, ite_eq_left rfl]
      rw [hcoeff0, htail0, htail1, smul_add, smul_neg, smul_smul, inv_mul_cancel₀ hp0_ne, one_smul]
      abel
    · have hk1 : k.1 - 1 < m := by omega
      have htail_r : iteratedShiftTailVec V U q k.1 =
          (shiftPrefixInvQ q k.1 * (q ⟨k.1 - 1, hk1⟩ - 1)) • U ⟨k.1 - 1, hk1⟩ := by
        rw [iteratedShiftTailVec, ite_eq_right hk_pos.ne', dite_eq_left hk1, smul_smul]
      have hV' : iteratedShiftStep V U p q k =
          -U k + (p k * (q ⟨k.1 - 1, hk1⟩ - 1)) • U ⟨k.1 - 1, hk1⟩ := by
        rw [iteratedShiftStep, dite_eq_right hk_pos.ne']
      have hscalar : ((p k)⁻¹ * shiftPrefixInvQ q k.1) *
          (p k * (q ⟨k.1 - 1, hk1⟩ - 1)) =
          shiftPrefixInvQ q k.1 * (q ⟨k.1 - 1, hk1⟩ - 1) := by field_simp [hp_ne]
      rw [hV', hcoeff, htail_r, htail_succ, smul_add, smul_neg, smul_smul, hscalar]
      abel
  have hlast_vec :
      iteratedShiftCoeff p q (Fin.last m) • iteratedShiftFinal V U q =
        iteratedShiftTailVec V U q m := by
    have hlast_nlt : ¬ (Fin.last m).1 < m := lt_irrefl m
    have hcoeff : iteratedShiftCoeff p q (Fin.last m) = shiftPrefixInvQ q m := by
      rw [iteratedShiftCoeff, dite_eq_right hlast_nlt]
      exact congrArg Inv.inv (Finset.prod_congr rfl fun j _ ↦ (ite_eq_left j.isLt).symm)
    rw [hcoeff]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [iteratedShiftFinal_zero, iteratedShiftTailVec, ite_eq_left rfl, shiftPrefixInvQ_zero,
        one_smul]
    · have hm1 : m - 1 < m := Nat.sub_lt hm_pos zero_lt_one
      rw [iteratedShiftFinal_of_pos hm_pos, iteratedShiftTailVec, ite_eq_right hm_pos.ne',
        dite_eq_left hm1]
  let fV : Fin (m + 1) → Fin n → ℝ := fun i ↦
    if hi : i.1 < m then iteratedShiftStep V U p q ⟨i.1, hi⟩ else iteratedShiftFinal V U q
  have hsum_V : ∑ i : Fin (m + 1), iteratedShiftCoeff p q i • fV i = V := by
    rw [← show iteratedShiftTailVec V U q 0 = V by rw [iteratedShiftTailVec, ite_eq_left rfl]]
    refine sum_fin_succ_telescoping (fun i ↦ iteratedShiftCoeff p q i • fV i)
      (iteratedShiftTailVec V U q) (fun k ↦ ?_) ?_
    · dsimp [fV]; rw [ite_eq_left k.isLt]; exact hstep k
    · dsimp [fV]; rw [dite_eq_right (lt_irrefl m)]; exact hlast_vec
  have hwt_eq : ∀ i : Fin (m + 1), iteratedShiftWeight α V U p q i = α + fV i := fun i ↦ by
    dsimp [iteratedShiftWeight, fV]; split_ifs <;> rfl
  simp_rw [hwt_eq, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
    sum_iteratedShiftCoeff hpq, one_smul, hsum_V]

/-- Iterated `m`-step two-parameter summability lift for `α + V` in arbitrary dimension `n`. -/
theorem satisfiesPolydiscDirichletBound_add_of_iteratedShift {m n : ℕ} {α V : Fin n → ℝ}
    {U : Fin m → Fin n → ℝ} {p q : Fin m → ℝ}
    (hp : ∀ j, 1 < p j) (hpq : ∀ j, (p j)⁻¹ + (q j)⁻¹ = 1)
    {f : (Fin n → ℂ) → ℂ}
    (hstep : ∀ k : Fin m, SatisfiesPolydiscDirichletBound (α + iteratedShiftStep V U p q k) f)
    (hfin : SatisfiesPolydiscDirichletBound (α + iteratedShiftFinal V U q) f) :
    SatisfiesPolydiscDirichletBound (α + V) f := by
  have hmem : ∀ i : Fin (m + 1),
      SatisfiesPolydiscDirichletBound (iteratedShiftWeight α V U p q i) f := fun i ↦ by
    rw [iteratedShiftWeight]; split_ifs with hi <;> [exact hstep ⟨i.1, hi⟩; exact hfin]
  exact satisfiesPolydiscDirichletBound_sum_smul
    (fun i ↦ (iteratedShiftCoeff_pos hp hpq i).le) (sum_iteratedShiftCoeff hpq)
    (sum_smul_iteratedShiftWeight α V U hp hpq).symm hmem

/-- General `m`-step iterated two-parameter shift interpolation inequality in dimension `n`:
$\|f\|_{\overline{\alpha} + V}^2 \le
\left(\prod_{k=0}^{m-1} \|f\|_{\overline{\alpha} + V'_k}^{2 / (p_k \prod_{j < k} q_j)}\right)
\|f\|_{\overline{\alpha} + V_{\mathrm{fin}}}^{2 / \prod_j q_j}$. -/
theorem norm_sq_add_le_prod_iteratedShift {m n : ℕ} {α V : Fin n → ℝ}
    {U : Fin m → Fin n → ℝ} {p q : Fin m → ℝ}
    (hp : ∀ j, 1 < p j) (hpq : ∀ j, (p j)⁻¹ + (q j)⁻¹ = 1)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (hstep : ∀ k : Fin m, SatisfiesPolydiscDirichletBound (α + iteratedShiftStep V U p q k) f)
    (hfin : SatisfiesPolydiscDirichletBound (α + iteratedShiftFinal V U q) f)
    (hα : SatisfiesPolydiscDirichletBound (α + V) f :=
      satisfiesPolydiscDirichletBound_add_of_iteratedShift hp hpq hstep hfin) :
    ‖mkOfDifferentiableOn (α + V) f hf hα‖ ^ 2 ≤
      (∏ k : Fin m,
        ‖mkOfDifferentiableOn (α + iteratedShiftStep V U p q k) f hf (hstep k)‖ ^
          (2 / (p k * ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k.1), q j))) *
        ‖mkOfDifferentiableOn (α + iteratedShiftFinal V U q) f hf hfin‖ ^
          (2 / ∏ j : Fin m, q j) := by
  have hmem : ∀ i : Fin (m + 1),
      SatisfiesPolydiscDirichletBound (iteratedShiftWeight α V U p q i) f := fun i ↦ by
    rw [iteratedShiftWeight]; split_ifs with hi <;> [exact hstep ⟨i.1, hi⟩; exact hfin]
  have hle := norm_sq_sum_smul_le_prod_rpow
    (fun i ↦ (iteratedShiftCoeff_pos hp hpq i).le) (sum_iteratedShiftCoeff hpq)
    (sum_smul_iteratedShiftWeight α V U hp hpq).symm hf hmem hα
  refine hle.trans_eq ?_
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk : k.castSucc.1 < m := k.isLt
    have hwt_k : iteratedShiftWeight α V U p q k.castSucc =
        α + iteratedShiftStep V U p q k := by rw [iteratedShiftWeight, dite_eq_left hk]; rfl
    rw [norm_mkOfDifferentiableOn_congr hwt_k hf _ (hstep k), iteratedShiftCoeff,
      dite_eq_left hk, div_eq_mul_inv]
    rfl
  · have hlast_nlt : ¬ (Fin.last m).1 < m := lt_irrefl m
    have hwt_last : iteratedShiftWeight α V U p q (Fin.last m) =
        α + iteratedShiftFinal V U q := by rw [iteratedShiftWeight, dite_eq_right hlast_nlt]
    rw [norm_mkOfDifferentiableOn_congr hwt_last hf _ hfin, iteratedShiftCoeff,
      dite_eq_right hlast_nlt, div_eq_mul_inv]

/-- Complement coordinate indicator vector with `0` at coordinate `k` and `1` at all other
coordinates ($1 - e_k$). -/
@[expose] def complCoordIndicator {n : ℕ} (k : Fin n) : Fin n → ℝ :=
  fun i ↦ if i = k then 0 else 1

/-- Diagonal value `complCoordIndicator k k = 0`. -/
@[simp, grind =]
theorem complCoordIndicator_apply_self {n : ℕ} (k : Fin n) :
    complCoordIndicator k k = 0 := by
  simp [complCoordIndicator]

/-- Off-diagonal value `complCoordIndicator k i = 1` for `i ≠ k`. -/
@[simp, grind =]
theorem complCoordIndicator_apply_ne {n : ℕ} {k i : Fin n} (h : i ≠ k) :
    complCoordIndicator k i = 1 := by
  simp [complCoordIndicator, h]

/-- Coordinate sum of `complCoordIndicator`: for `n ≥ 1`,
$\sum_{k=0}^{n-1} (1 - e_k) = (n - 1, \dots, n - 1)$. -/
theorem sum_complCoordIndicator {n : ℕ} (hn : 1 ≤ n) :
    ∑ k : Fin n, complCoordIndicator k = fun _ ↦ (n : ℝ) - 1 := by
  ext i
  rw [Finset.sum_apply,
    (Finset.add_sum_erase Finset.univ (fun k ↦ complCoordIndicator k i)
      (Finset.mem_univ i)).symm.trans (add_comm _ _),
    complCoordIndicator_apply_self, add_zero]
  have hones : (∑ k ∈ Finset.univ.erase i, complCoordIndicator k i) =
      ∑ _k ∈ Finset.univ.erase i, (1 : ℝ) :=
    Finset.sum_congr rfl fun k hk ↦ complCoordIndicator_apply_ne (Finset.ne_of_mem_erase hk).symm
  rw [hones, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.cast_sub hn, Nat.cast_one]

private lemma add_const_eq_sum_smul_complCoordIndicator {n : ℕ} (hn : 1 ≤ n)
    (α : Fin n → ℝ) (s : ℝ) :
    α + (fun _ ↦ s * (1 - (n : ℝ)⁻¹)) =
      ∑ k : Fin n, (n : ℝ)⁻¹ • (α + s • complCoordIndicator k) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  ext i
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ hn0, one_mul, ← Finset.mul_sum]
  have hsum_s : (∑ k : Fin n, s * complCoordIndicator k i) = s * ((n : ℝ) - 1) := by
    rw [← Finset.mul_sum, ← Finset.sum_apply, sum_complCoordIndicator hn]
  rw [hsum_s]
  field_simp [hn0]

/-- Uniform complement-coordinate summability lift: for `n ≥ 1` and any scalar shift `s : ℝ`,
if `∀ k : Fin n, SatisfiesPolydiscDirichletBound (α + s • complCoordIndicator k) f`, then
`SatisfiesPolydiscDirichletBound (α + fun _ ↦ s * (1 - (n : ℝ)⁻¹)) f`. -/
theorem satisfiesPolydiscDirichletBound_add_const_of_forall_complCoordIndicator
    {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℝ) (s : ℝ) {f : (Fin n → ℂ) → ℂ}
    (hf_compl : ∀ k : Fin n, SatisfiesPolydiscDirichletBound (α + s • complCoordIndicator k) f) :
    SatisfiesPolydiscDirichletBound (α + fun _ ↦ s * (1 - (n : ℝ)⁻¹)) f := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  exact satisfiesPolydiscDirichletBound_sum_smul (fun _ ↦ by positivity)
    (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn0])
    (add_const_eq_sum_smul_complCoordIndicator hn α s) hf_compl

/-- Uniform complement-coordinate shift norm inequality (`n ≥ 1`, arbitrary scalar shift `s : ℝ`):
$\|f\|_{\overline{\alpha} + s(1 - 1/n)\vec{1}}^2 \le
\prod_{k=0}^{n-1} \|f\|_{\overline{\alpha} + s (1 - e_k)}^{2/n}$. -/
theorem norm_sq_add_const_le_prod_complCoordIndicator
    {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℝ) (s : ℝ) {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (hf_compl : ∀ k : Fin n, SatisfiesPolydiscDirichletBound (α + s • complCoordIndicator k) f)
    (hα : SatisfiesPolydiscDirichletBound (α + fun _ ↦ s * (1 - (n : ℝ)⁻¹)) f :=
      satisfiesPolydiscDirichletBound_add_const_of_forall_complCoordIndicator hn α s hf_compl) :
    ‖mkOfDifferentiableOn (α + fun _ ↦ s * (1 - (n : ℝ)⁻¹)) f hf hα‖ ^ 2 ≤
      ∏ k : Fin n,
        ‖mkOfDifferentiableOn (α + s • complCoordIndicator k) f hf (hf_compl k)‖ ^
          (2 / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hle := norm_sq_sum_smul_le_prod_rpow (fun _ ↦ by positivity)
    (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn0])
    (add_const_eq_sum_smul_complCoordIndicator hn α s) hf hf_compl hα
  exact hle.trans_eq (Finset.prod_congr rfl fun k _ ↦ by rw [div_eq_mul_inv])

end ShiftInterpolation

end PaperLib.Analysis.PolydiscDirichletSpace

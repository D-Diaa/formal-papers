module

public import PaperLib.InformationTheory.FisherInformation.Multivariate.LinearTilt
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Sample Multivariate Van Trees Inequality for Product Linear Density Tilts

This module proves the Gill–Levit (1995) finite-sample multivariate Van Trees (Bayesian
Cramér–Rao) inequality on product linear-tilt experiments:

- `van_trees_product_linearTilt`: finite-sample multivariate Van Trees inequality for bounded
  zero-mean score tilts under a `d`-fold cosine-squared product prior on `[-r, r] ^ d`.
- `van_trees_product_linearTilt_zero_score`: pure-prior Bayesian Cramér–Rao specialization at
  zero score `Δ = 0`.
- `exists_vanTrees_prior_fisher_fin2`: concrete non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)` with a non-degenerate Rademacher linear-tilt experiment and strictly
  positive finite-sample Van Trees lower bound.

## Main declarations

- `InformationTheory.van_trees_product_linearTilt`
- `InformationTheory.van_trees_product_linearTilt_zero_score`
- `InformationTheory.exists_vanTrees_prior_fisher_fin2`
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace

namespace InformationTheory

/-! ### Finite-Sample Multivariate Van Trees Inequality -/

section VanTreesHelpers

private lemma continuous_finset_prod_van {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x ↦ ∏ i ∈ s, f i x)
      (∑ i ∈ s, f' i * ∏ k ∈ s.erase i, f k t) t := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℝ)
  | insert a s ha ih =>
      have ha_d := hf a (Finset.mem_insert_self a s)
      have hs_d := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hmul := ha_d.mul hs_d
      have hfn : (f a * fun x ↦ ∏ i ∈ s, f i x) = fun x ↦ ∏ i ∈ insert a s, f i x :=
        funext fun x ↦ (Finset.prod_insert (f := fun i ↦ f i x) ha).symm
      rw [hfn] at hmul
      refine hmul.congr_deriv ?_
      rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hia.symm,
        Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
      ring

private lemma sq_sum_integral_mul_le {α : Type*} [MeasurableSpace α] (ν : Measure α) {d : ℕ}
    {U V : Fin d → α → ℝ} (hU : ∀ m, Integrable (fun x ↦ U m x ^ 2) ν)
    (hV : ∀ m, Integrable (fun x ↦ V m x ^ 2) ν)
    (hUV : ∀ m, Integrable (fun x ↦ U m x * V m x) ν) :
    (∑ m : Fin d, ∫ x, U m x * V m x ∂ν) ^ 2 ≤
      (∑ m : Fin d, ∫ x, U m x ^ 2 ∂ν) * (∑ m : Fin d, ∫ x, V m x ^ 2 ∂ν) := by
  set A := ∑ m : Fin d, ∫ x, U m x ^ 2 ∂ν
  set B := ∑ m : Fin d, ∫ x, V m x ^ 2 ∂ν
  set C := ∑ m : Fin d, ∫ x, U m x * V m x ∂ν
  have hV_nn : ∀ m : Fin d, 0 ≤ ∫ x, V m x ^ 2 ∂ν := fun m ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rcases (Finset.sum_nonneg fun m _ ↦ hV_nn m).eq_or_lt with hB0 | hB_pos
  · have hm0 : ∀ m : Fin d, ∫ x, V m x ^ 2 ∂ν = 0 := fun m ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hV_nn k).mp hB0.symm m (Finset.mem_univ m)
    have hC0 : C = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hae : (fun x ↦ V m x ^ 2) =ᵐ[ν] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) (hV m)).mp (hm0 m)
      have huv0 : (fun x ↦ U m x * V m x) =ᵐ[ν] fun _ ↦ 0 :=
        hae.mono fun x hx ↦ by simp [sq_eq_zero_iff.mp hx]
      rw [integral_congr_ae huv0, integral_zero]
    have hB0' : B = 0 := hB0.symm
    rw [hC0, hB0']
    norm_num
  · have hquad_m : ∀ m : Fin d,
        0 ≤ B ^ 2 * (∫ x, U m x ^ 2 ∂ν) - 2 * B * C * (∫ x, U m x * V m x ∂ν) +
          C ^ 2 * (∫ x, V m x ^ 2 ∂ν) := by
      intro m
      let f1 : α → ℝ := fun x ↦ B ^ 2 * U m x ^ 2
      let f2 : α → ℝ := fun x ↦ 2 * B * C * (U m x * V m x)
      let f3 : α → ℝ := fun x ↦ C ^ 2 * V m x ^ 2
      have hf1 : Integrable f1 ν := (hU m).const_mul _
      have hf2 : Integrable f2 ν := (hUV m).const_mul _
      have hf3 : Integrable f3 ν := (hV m).const_mul _
      have heq : (fun x ↦ (B * U m x - C * V m x) ^ 2) = fun x ↦ (f1 - f2) x + f3 x := by
        ext x; dsimp [f1, f2, f3]; ring
      calc 0 ≤ ∫ x, (B * U m x - C * V m x) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
        _ = ∫ x, ((f1 - f2) x + f3 x) ∂ν := by rw [heq]
        _ = (∫ x, f1 x ∂ν - ∫ x, f2 x ∂ν) + ∫ x, f3 x ∂ν := by
            rw [integral_add (hf1.sub hf2) hf3]
            change (∫ x, (f1 x - f2 x) ∂ν) + ∫ x, f3 x ∂ν = _
            rw [integral_sub hf1 hf2]
        _ = _ := by
            dsimp [f1, f2, f3]
            rw [integral_const_mul, integral_const_mul, integral_const_mul]
    have hsum : 0 ≤ B ^ 2 * A - 2 * B * C * C + C ^ 2 * B := by
      have h0 := Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) ↦ hquad_m m
      simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] using h0
    have hsub : 0 ≤ A * B - C ^ 2 := nonneg_of_mul_nonneg_right (by nlinarith) hB_pos
    linarith

private noncomputable def cubeTiltVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (N : ℕ) (s : Fin d → ℝ) : E :=
  (√(N : ℝ))⁻¹ • ∑ j : Fin d, s j • b j

private lemma norm_sum_cube_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) {r : ℝ} (hr : 0 < r)
    {s : Fin d → ℝ} (hs : ∀ j : Fin d, s j ∈ Set.Icc (-r) r) :
    ‖∑ j : Fin d, s j • b j‖ ≤ √(d : ℝ) * r := by
  have hsum_norm : ‖∑ j : Fin d, s j • b j‖ ^ 2 ≤ (d : ℝ) * r ^ 2 := by
    have hparseval : ‖∑ j : Fin d, s j • b j‖ ^ 2 = ∑ j : Fin d, s j ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [inner_sum, real_inner_smul_left, real_inner_smul_right,
        orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
    rw [hparseval]
    calc ∑ j : Fin d, s j ^ 2
        ≤ ∑ _ : Fin d, r ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have habs : |s j| ≤ r := abs_le.mpr (hs j)
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (d : ℝ) * r ^ 2 := by simp
  have hsq_rhs : (√(d : ℝ) * r) ^ 2 = (d : ℝ) * r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity)
    (by simpa only [sq] using hsum_norm.trans_eq hsq_rhs.symm)

private lemma norm_cubeTiltVec_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (N : ℕ) {r : ℝ} (hr : 0 < r)
    {s : Fin d → ℝ} (hs : ∀ j : Fin d, s j ∈ Set.Icc (-r) r) :
    ‖cubeTiltVec b N s‖ ≤ √(d : ℝ) * r / √(N : ℝ) := by
  rw [cubeTiltVec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_sum_cube_le b hr hs) (inv_nonneg.mpr (Real.sqrt_nonneg _))

private lemma b_mul_norm_cubeTiltVec_le {Ω E : Type*} [Nonempty Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) {Δ : Ω → E} {B : ℝ} (hB : ∀ ω, ‖Δ ω‖ ≤ B)
    (N : ℕ) {r : ℝ} (hr : 0 < r) (hε : B * (√(d : ℝ) * r / √(N : ℝ)) ≤ 1 / 2)
    {s : Fin d → ℝ} (hs : ∀ j : Fin d, s j ∈ Set.Icc (-r) r) :
    B * ‖cubeTiltVec b N s‖ ≤ B * (√(d : ℝ) * r / √(N : ℝ)) ∧
      B * ‖cubeTiltVec b N s‖ ≤ 1 / 2 := by
  have h0B : 0 ≤ B := by
    obtain ⟨ω₀⟩ := ‹Nonempty Ω›
    exact le_trans (norm_nonneg (Δ ω₀)) (hB ω₀)
  have h1 : B * ‖cubeTiltVec b N s‖ ≤ B * (√(d : ℝ) * r / √(N : ℝ)) :=
    mul_le_mul_of_nonneg_left (norm_cubeTiltVec_le b N hr hs) h0B
  exact ⟨h1, h1.trans hε⟩

end VanTreesHelpers

section VanTreesMain

private lemma van_trees_product_linearTilt_stronglyMeasurable {Ω E : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    {Δ : Ω → E} (hΔ_meas : StronglyMeasurable Δ)
    {B : ℝ} (hB : ∀ ω, ‖Δ ω‖ ≤ B) (hΔ_zero : ∫ ω, Δ ω ∂P₀ = 0)
    {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r)
    (hε : B * (√(d : ℝ) * r / √(N : ℝ)) ≤ 1 / 2)
    {T : (Fin N → Ω) → E} (hT_meas : StronglyMeasurable T)
    {R_T : ℝ} (hT_bdd : ∀ z, ‖T z‖ ≤ R_T)
    (θ₀ : E) (A : E →L[ℝ] E) (g : Fin d → E) :
    (∑ m : Fin d, ⟪b m, A (g m)⟫_ℝ) ^ 2 ≤
      (∫ s, (∫ z, ‖T z - (θ₀ + A (∑ j : Fin d, s j • b j))‖ ^ 2
          ∂Measure.pi (fun _ : Fin N ↦
            linearTiltMeasure P₀ Δ ((√(N : ℝ))⁻¹ • ∑ j : Fin d, s j • b j)))
        ∂Measure.pi (fun _ : Fin d ↦ cosSqPriorMeasure r)) *
      ((1 / (1 - B * (√(d : ℝ) * r / √(N : ℝ)))) *
          ∑ m : Fin d, ∫ ω, ⟪g m, Δ ω⟫_ℝ ^ 2 ∂P₀ +
        (Real.pi ^ 2 / r ^ 2) * ∑ m : Fin d, ‖g m‖ ^ 2) := by
  have : Fact (volume (Set.Icc (-r) r) < ∞) := ⟨measure_Icc_lt_top⟩
  have : Nonempty Ω := P₀.nonempty_of_neZero
  set ε_N : ℝ := B * (√(d : ℝ) * r / √(N : ℝ))
  set Λ_r : Measure (Fin d → ℝ) := cubeLebesgue d r
  set P₀_N : Measure (Fin N → Ω) := Measure.pi fun _ : Fin N ↦ P₀
  set ν : Measure ((Fin d → ℝ) × (Fin N → Ω)) := Λ_r.prod P₀_N
  let θ : (Fin d → ℝ) → E := fun s ↦ θ₀ + A (∑ ℓ : Fin d, s ℓ • b ℓ)
  let Em : Fin d → (Fin d → ℝ) → (Fin N → Ω) → ℝ := fun m s z ↦ ⟪T z - θ s, b m⟫_ℝ
  let W : (Fin d → ℝ) → (Fin N → Ω) → ℝ := fun s z ↦
    ∏ i : Fin N, linearTiltWeight Δ (cubeTiltVec b N s) (z i)
  let Ψ : (Fin d → ℝ) → ℝ := fun s ↦ ∏ k : Fin d, cosPriorRoot r (s k)
  let Φ : (Fin d → ℝ) → ℝ := fun s ↦ ∏ k : Fin d, cosSqPriorDensity r (s k)
  have hΨ_sq : ∀ s, Ψ s ^ 2 = Φ s := fun s ↦ by
    dsimp [Ψ, Φ]; rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun k _ ↦ cosPriorRoot_sq hr.le (s k)
  let S_part : Fin d → (Fin d → ℝ) → (Fin N → Ω) → ℝ := fun j s z ↦
    ∑ i : Fin N, ((√(N : ℝ))⁻¹ * ⟪b j, Δ (z i)⟫_ℝ) *
      ∏ k ∈ Finset.univ.erase i, linearTiltWeight Δ (cubeTiltVec b N s) (z k)
  let G_ibp : Fin d → Fin d → (Fin d → ℝ) → (Fin N → Ω) → ℝ := fun m j s z ↦
    -⟪A (b j), b m⟫_ℝ * W s z * Φ s + Em m s z * S_part j s z * Φ s +
      2 * Em m s z * W s z * Ψ s * priorRootPartial r j s
  have hibp_z : ∀ (m j : Fin d) (z : Fin N → Ω), ∫ s, G_ibp m j s z ∂Λ_r = 0 := by
    intro m j z
    let F : (Fin d → ℝ) → ℝ := fun s ↦ Em m s z * W s z * Φ s
    have hcont_G : Continuous fun s ↦ G_ibp m j s z := by
      dsimp [G_ibp, Em, θ, W, Φ, Ψ, S_part, cubeTiltVec]
      have hpr := continuous_priorRootPartial r j
      fun_prop
    refine integral_cubeLebesgue_eq_zero_of_hasDerivAt_update hr j F hcont_G
      (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_)
    · dsimp [F, Φ]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp), mul_zero]
    · dsimp [F, Φ]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp), mul_zero]
    · have hE_d : HasDerivAt (fun t ↦ Em m (Function.update s j t) z)
          (-⟪A (b j), b m⟫_ℝ) (s j) := by
        have hsum_upd : ∀ t : ℝ, (∑ ℓ : Fin d, Function.update s j t ℓ • b ℓ) =
            (∑ ℓ ∈ Finset.univ.erase j, s ℓ • b ℓ) + t • b j := fun t ↦ by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_comm]
          simp only [Function.update_self]
          congr 1
          exact Finset.sum_congr rfl fun ℓ hℓ ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hℓ)]
        have hfn : (fun t ↦ Em m (Function.update s j t) z) = fun t ↦
            ⟪T z - (θ₀ + A (∑ ℓ ∈ Finset.univ.erase j, s ℓ • b ℓ)), b m⟫_ℝ -
              t * ⟪A (b j), b m⟫_ℝ := by
          ext t; dsimp [Em, θ]
          rw [hsum_upd t, map_add, map_smul, ← add_assoc, sub_add_eq_sub_sub, inner_sub_left,
            real_inner_smul_left]
        rw [hfn]
        exact (((hasDerivAt_id (s j)).mul_const ⟪A (b j), b m⟫_ℝ).const_sub _).congr_deriv (by ring)
      have hW_d : HasDerivAt (fun t ↦ W (Function.update s j t) z) (S_part j s z) (s j) := by
        have hw_i : ∀ i ∈ (Finset.univ : Finset (Fin N)),
            HasDerivAt
              (fun t ↦ linearTiltWeight Δ (cubeTiltVec b N (Function.update s j t)) (z i))
              ((√(N : ℝ))⁻¹ * ⟪b j, Δ (z i)⟫_ℝ) (s j) := by
          intro i _
          have hfn : (fun t ↦
              linearTiltWeight Δ (cubeTiltVec b N (Function.update s j t)) (z i)) =
              fun t ↦ (1 + (√(N : ℝ))⁻¹ * ∑ ℓ ∈ Finset.univ.erase j, s ℓ * ⟪b ℓ, Δ (z i)⟫_ℝ) +
                t * ((√(N : ℝ))⁻¹ * ⟪b j, Δ (z i)⟫_ℝ) := by
            ext t
            rw [linearTiltWeight_def, cubeTiltVec, real_inner_smul_left, sum_inner,
              ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            simp only [Function.update_self, real_inner_smul_left]
            have hrest : ∑ ℓ ∈ Finset.univ.erase j,
                Function.update s j t ℓ * ⟪b ℓ, Δ (z i)⟫_ℝ =
                  ∑ ℓ ∈ Finset.univ.erase j, s ℓ * ⟪b ℓ, Δ (z i)⟫_ℝ :=
              Finset.sum_congr rfl fun ℓ hℓ ↦ by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hℓ)]
            rw [hrest]; ring
          rw [hfn]
          exact (((hasDerivAt_id (s j)).mul_const
            ((√(N : ℝ))⁻¹ * ⟪b j, Δ (z i)⟫_ℝ)).const_add _).congr_deriv (by ring)
        have hprod := hasDerivAt_finset_prod Finset.univ hw_i
        simpa only [Function.update_eq_self] using hprod
      have hΦ_d : HasDerivAt (fun t ↦ Φ (Function.update s j t))
          (2 * Ψ s * priorRootPartial r j s) (s j) := by
        have hfn : (fun t ↦ Φ (Function.update s j t)) = fun t ↦
            cosSqPriorDensity r t * ∏ k ∈ Finset.univ.erase j, cosSqPriorDensity r (s k) := by
          ext t; dsimp [Φ]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
          congr 1
          exact Finset.prod_congr rfl fun k hk ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [hfn]
        refine ((hasDerivAt_cosSqPriorDensity_eq_mul_deriv_cosPriorRoot hr.le (s j)).mul_const
          _).congr_deriv ?_
        have hΨ_split : Ψ s = cosPriorRoot r (s j) *
            ∏ k ∈ Finset.univ.erase j, cosPriorRoot r (s k) :=
          (Finset.mul_prod_erase Finset.univ (fun k ↦ cosPriorRoot r (s k))
            (Finset.mem_univ j)).symm
        have hpr_split : priorRootPartial r j s = deriv (cosPriorRoot r) (s j) *
            ∏ k ∈ Finset.univ.erase j, cosPriorRoot r (s k) := by
          rw [priorRootPartial_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
            ite_eq_left rfl]
          congr 1
          exact Finset.prod_congr rfl fun k hk ↦ by
            simp [Finset.ne_of_mem_erase hk]
        have hsq_erase : (∏ k ∈ Finset.univ.erase j, cosSqPriorDensity r (s k)) =
            (∏ k ∈ Finset.univ.erase j, cosPriorRoot r (s k)) ^ 2 := by
          rw [← Finset.prod_pow]
          exact Finset.prod_congr rfl fun k _ ↦ (cosPriorRoot_sq hr.le (s k)).symm
        rw [hΨ_split, hpr_split, hsq_erase]; ring
      have hEW := hE_d.mul hW_d
      have hEWF := hEW.mul hΦ_d
      simp only [Pi.mul_apply, Function.update_eq_self] at hEWF
      exact hEWF.congr_deriv (by dsimp [G_ibp]; ring)
  let w_clip : (Fin d → ℝ) → Ω → ℝ := fun s ω ↦
    max (1 / 2) (min (3 / 2) (linearTiltWeight Δ (cubeTiltVec b N s) ω))
  let W_clip : (Fin d → ℝ) → (Fin N → Ω) → ℝ := fun s z ↦ ∏ i : Fin N, w_clip s (z i)
  let S_clip : Fin d → (Fin d → ℝ) → (Fin N → Ω) → ℝ := fun j s z ↦
    (√(N : ℝ))⁻¹ * ∑ i : Fin N, ⟪b j, Δ (z i)⟫_ℝ / w_clip s (z i)
  let U : Fin d → (Fin d → ℝ) × (Fin N → Ω) → ℝ := fun m p ↦
    (if ∀ k, p.1 k ∈ Set.Icc (-r) r then 1 else 0) *
      (Em m p.1 p.2 * √(W_clip p.1 p.2) * Ψ p.1)
  let V : Fin d → (Fin d → ℝ) × (Fin N → Ω) → ℝ := fun m p ↦
    (if ∀ k, p.1 k ∈ Set.Icc (-r) r then 1 else 0) *
      ∑ j : Fin d, ⟪g m, b j⟫_ℝ *
        (S_clip j p.1 p.2 * √(W_clip p.1 p.2) * Ψ p.1 +
          2 * √(W_clip p.1 p.2) * priorRootPartial r j p.1)
  have hw_eq_on_cube : ∀ {s : Fin d → ℝ}, (∀ k, s k ∈ Set.Icc (-r) r) → ∀ ω : Ω,
      w_clip s ω = linearTiltWeight Δ (cubeTiltVec b N s) ω ∧
      1 / 2 ≤ linearTiltWeight Δ (cubeTiltVec b N s) ω ∧
      linearTiltWeight Δ (cubeTiltVec b N s) ω ≤ 3 / 2 ∧
      1 - ε_N ≤ linearTiltWeight Δ (cubeTiltVec b N s) ω := by
    intro s hs ω
    obtain ⟨h1, h2⟩ := b_mul_norm_cubeTiltVec_le b hB N hr hε hs
    have hlo := half_le_linearTiltWeight hB h2 ω
    have hhi := linearTiltWeight_le_three_halves hB h2 ω
    have hge :=
      (sub_le_sub_left h1 1).trans (one_sub_le_linearTiltWeight hB (cubeTiltVec b N s) ω)
    refine ⟨?_, hlo, hhi, hge⟩
    dsimp [w_clip]
    rw [min_eq_right hhi, max_eq_right hlo]
  have hcube_meas : MeasurableSet {s : Fin d → ℝ | ∀ k : Fin d, s k ∈ Set.Icc (-r) r} := by
    have heq : {s : Fin d → ℝ | ∀ k : Fin d, s k ∈ Set.Icc (-r) r} =
        ⋂ k : Fin d, (fun s : Fin d → ℝ ↦ s k) ⁻¹' Set.Icc (-r) r := by ext s; simp
    rw [heq]
    exact MeasurableSet.iInter fun k ↦ measurableSet_Icc.preimage (measurable_pi_apply k)
  have hw_clip_meas : ∀ i : Fin N, Measurable fun p : (Fin d → ℝ) × (Fin N → Ω) ↦
      w_clip p.1 (p.2 i) := by
    intro i
    have hlin : Measurable fun p : (Fin d → ℝ) × (Fin N → Ω) ↦
        linearTiltWeight Δ (cubeTiltVec b N p.1) (p.2 i) := by
      have hexp : (fun p : (Fin d → ℝ) × (Fin N → Ω) ↦
          linearTiltWeight Δ (cubeTiltVec b N p.1) (p.2 i)) =
          fun p ↦ 1 + (√(N : ℝ))⁻¹ * ∑ j : Fin d, p.1 j * ⟪b j, Δ (p.2 i)⟫_ℝ := by
        ext p; simp [linearTiltWeight_def, cubeTiltVec, real_inner_smul_left, sum_inner]
      rw [hexp]
      refine measurable_const.add (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_))
      exact ((measurable_pi_apply j).comp measurable_fst).mul
        (((innerSL ℝ (b j)).continuous.comp_stronglyMeasurable hΔ_meas).measurable.comp
          ((measurable_pi_apply i).comp measurable_snd))
    exact measurable_const.max (measurable_const.min hlin)
  have hΨ_cont : Continuous Ψ :=
    continuous_finset_prod_van Finset.univ fun k _ ↦
      (continuous_cosPriorRoot r).comp (continuous_apply k)
  have hΦ_cont : Continuous Φ :=
    continuous_finset_prod_van Finset.univ fun k _ ↦
      (continuous_cosSqPriorDensity r).comp (continuous_apply k)
  have hU_meas : ∀ m, Measurable (U m) := by
    intro m
    have hind : Measurable fun p : (Fin d → ℝ) × (Fin N → Ω) ↦
        if ∀ k, p.1 k ∈ Set.Icc (-r) r then (1 : ℝ) else 0 :=
      Measurable.ite (hcube_meas.preimage measurable_fst) measurable_const measurable_const
    have hEm : Measurable fun p : (Fin d → ℝ) × (Fin N → Ω) ↦ Em m p.1 p.2 := by
      have hexp : (fun p : (Fin d → ℝ) × (Fin N → Ω) ↦ Em m p.1 p.2) =
          fun p ↦ ⟪b m, T p.2⟫_ℝ - ⟪b m, θ₀⟫_ℝ -
            ∑ ℓ : Fin d, p.1 ℓ * ⟪b m, A (b ℓ)⟫_ℝ := by
        ext p
        dsimp [Em, θ]
        rw [real_inner_comm, inner_sub_right, inner_add_right, map_sum, inner_sum]
        simp only [map_smul, real_inner_smul_right]
        ring
      rw [hexp]
      have hT1 : Measurable fun p : (Fin d → ℝ) × (Fin N → Ω) ↦ ⟪b m, T p.2⟫_ℝ :=
        (((innerSL ℝ (b m)).continuous.comp_stronglyMeasurable hT_meas).measurable).comp
          measurable_snd
      have hS1 : Measurable fun p : (Fin d → ℝ) × (Fin N → Ω) ↦
          ∑ ℓ : Fin d, p.1 ℓ * ⟪b m, A (b ℓ)⟫_ℝ :=
        Finset.measurable_sum _ fun ℓ _ ↦
          ((measurable_pi_apply ℓ).comp measurable_fst).mul measurable_const
      exact (hT1.sub measurable_const).sub hS1
    have hW : Measurable fun p : (Fin d → ℝ) × (Fin N → Ω) ↦ √(W_clip p.1 p.2) :=
      Real.continuous_sqrt.measurable.comp (Finset.measurable_prod _ fun i _ ↦ hw_clip_meas i)
    have hΨm : Measurable fun p : (Fin d → ℝ) × (Fin N → Ω) ↦ Ψ p.1 :=
      hΨ_cont.measurable.comp measurable_fst
    exact hind.mul ((hEm.mul hW).mul hΨm)
  have hV_meas : ∀ m, Measurable (V m) := by
    intro m
    have hind : Measurable fun p : (Fin d → ℝ) × (Fin N → Ω) ↦
        if ∀ k, p.1 k ∈ Set.Icc (-r) r then (1 : ℝ) else 0 :=
      Measurable.ite (hcube_meas.preimage measurable_fst) measurable_const measurable_const
    have hW : Measurable fun p : (Fin d → ℝ) × (Fin N → Ω) ↦ √(W_clip p.1 p.2) :=
      Real.continuous_sqrt.measurable.comp (Finset.measurable_prod _ fun i _ ↦ hw_clip_meas i)
    have hΨm : Measurable fun p : (Fin d → ℝ) × (Fin N → Ω) ↦ Ψ p.1 :=
      hΨ_cont.measurable.comp measurable_fst
    refine hind.mul (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ?_)
    have hSj : Measurable fun p : (Fin d → ℝ) × (Fin N → Ω) ↦ S_clip j p.1 p.2 :=
      measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        ((((innerSL ℝ (b j)).continuous.comp_stronglyMeasurable hΔ_meas).measurable.comp
          ((measurable_pi_apply i).comp measurable_snd)).div (hw_clip_meas i)))
    have hpr : Measurable fun p : (Fin d → ℝ) × (Fin N → Ω) ↦ priorRootPartial r j p.1 :=
      (continuous_priorRootPartial r j).measurable.comp measurable_fst
    exact ((hSj.mul hW).mul hΨm).add ((measurable_const.mul hW).mul hpr)
  have h0B : 0 ≤ B := by
    obtain ⟨ω₀⟩ := P₀.nonempty_of_neZero
    exact le_trans (norm_nonneg (Δ ω₀)) (hB ω₀)
  have hWc_le : ∀ p : (Fin d → ℝ) × (Fin N → Ω), W_clip p.1 p.2 ≤ (3 / 2 : ℝ) ^ N := fun p ↦ by
    have hprod : ∏ i : Fin N, w_clip p.1 (p.2 i) ≤ ∏ _i : Fin N, (3 / 2 : ℝ) :=
      Finset.prod_le_prod₀
        (fun i _ ↦ le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_max_left _ _))
        (fun i _ ↦ max_le (by norm_num) (min_le_left _ _))
    exact hprod.trans_eq (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  have hΨ_le : ∀ s : Fin d → ℝ, |Ψ s| ≤ (√r⁻¹) ^ d := fun s ↦ by
    dsimp [Ψ]; rw [Finset.abs_prod]
    have hprod : ∏ k : Fin d, |cosPriorRoot r (s k)| ≤ ∏ _k : Fin d, √r⁻¹ :=
      Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ by
        rw [cosPriorRoot_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
    exact hprod.trans_eq (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  let M_U : ℝ := (max 0 R_T + ‖θ₀‖ + ‖A‖ * (√(d : ℝ) * r)) * √((3 / 2 : ℝ) ^ N) * (√r⁻¹) ^ d
  have hU_bdd : ∀ m p, ‖U m p‖ ≤ M_U := by
    intro m p
    by_cases hp : ∀ k, p.1 k ∈ Set.Icc (-r) r
    · have hU_eq : U m p = Em m p.1 p.2 * √(W_clip p.1 p.2) * Ψ p.1 := by
        dsimp [U]
        rw [show (if ∀ k, p.1 k ∈ Set.Icc (-r) r then (1 : ℝ) else 0) = 1 from
          ite_eq_left_iff.mpr fun h ↦ absurd hp h, one_mul]
      rw [hU_eq, Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |Em m p.1 p.2| ≤ max 0 R_T + ‖θ₀‖ + ‖A‖ * (√(d : ℝ) * r) := by
        have hT_le : ‖T p.2‖ ≤ max 0 R_T := (hT_bdd p.2).trans (le_max_right 0 R_T)
        have hsum_le : ‖∑ ℓ : Fin d, p.1 ℓ • b ℓ‖ ≤ √(d : ℝ) * r := norm_sum_cube_le b hr hp
        have hA_le : ‖A (∑ ℓ : Fin d, p.1 ℓ • b ℓ)‖ ≤ ‖A‖ * (√(d : ℝ) * r) :=
          (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg A))
        have hθ_le : ‖θ p.1‖ ≤ ‖θ₀‖ + ‖A‖ * (√(d : ℝ) * r) :=
          (norm_add_le _ _).trans (by linarith)
        calc |Em m p.1 p.2|
            ≤ ‖T p.2 - θ p.1‖ * ‖b m‖ := abs_real_inner_le_norm _ _
          _ = ‖T p.2 - θ p.1‖ := by rw [b.norm_eq_one m, mul_one]
          _ ≤ ‖T p.2‖ + ‖θ p.1‖ := norm_sub_le _ _
          _ ≤ max 0 R_T + ‖θ₀‖ + ‖A‖ * (√(d : ℝ) * r) := by linarith
      have h2 : |√(W_clip p.1 p.2)| ≤ √((3 / 2 : ℝ) ^ N) := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (hWc_le p)
      have h12 : |Em m p.1 p.2| * |√(W_clip p.1 p.2)| ≤
          (max 0 R_T + ‖θ₀‖ + ‖A‖ * (√(d : ℝ) * r)) * √((3 / 2 : ℝ) ^ N) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      exact mul_le_mul h12 (hΨ_le p.1) (abs_nonneg _) (by positivity)
    · have hU_eq : U m p = 0 := by
        dsimp [U]
        rw [show (if ∀ k, p.1 k ∈ Set.Icc (-r) r then (1 : ℝ) else 0) = 0 from
          ite_eq_right_iff.mpr fun h ↦ absurd h hp, zero_mul]
      rw [hU_eq, norm_zero]
      dsimp [M_U]; positivity
  let M_V : ℝ := ∑ _j : Fin d, (∑ m' : Fin d, ‖g m'‖) *
      (((√(N : ℝ))⁻¹ * (N : ℝ) * (2 * B)) * √((3 / 2 : ℝ) ^ N) * (√r⁻¹) ^ d +
        2 * √((3 / 2 : ℝ) ^ N) * (√r⁻¹ * (Real.pi / (2 * r) + 1)) ^ d)
  have hV_bdd : ∀ m p, ‖V m p‖ ≤ M_V := by
    intro m p
    by_cases hp : ∀ k, p.1 k ∈ Set.Icc (-r) r
    · have hV_eq : V m p = ∑ j : Fin d, ⟪g m, b j⟫_ℝ *
          (S_clip j p.1 p.2 * √(W_clip p.1 p.2) * Ψ p.1 +
            2 * √(W_clip p.1 p.2) * priorRootPartial r j p.1) := by
        dsimp [V]
        rw [show (if ∀ k, p.1 k ∈ Set.Icc (-r) r then (1 : ℝ) else 0) = 1 from
          ite_eq_left_iff.mpr fun h ↦ absurd hp h, one_mul]
      rw [hV_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul]
      have hgm : ‖⟪g m, b j⟫_ℝ‖ ≤ ∑ m' : Fin d, ‖g m'‖ := by
        calc ‖⟪g m, b j⟫_ℝ‖ ≤ ‖g m‖ * ‖b j‖ := by
              rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
          _ = ‖g m‖ := by rw [b.norm_eq_one j, mul_one]
          _ ≤ ∑ m' : Fin d, ‖g m'‖ :=
              Finset.single_le_sum (f := fun m' : Fin d ↦ ‖g m'‖)
                (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ m)
      have hW : √(W_clip p.1 p.2) ≤ √((3 / 2 : ℝ) ^ N) := Real.sqrt_le_sqrt (hWc_le p)
      have hSb : |S_clip j p.1 p.2| ≤ (√(N : ℝ))⁻¹ * (N : ℝ) * (2 * B) := by
        dsimp [S_clip]
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i : Fin N, |⟪b j, Δ (p.2 i)⟫_ℝ / w_clip p.1 (p.2 i)|
            ≤ ∑ _ : Fin N, (2 * B) := Finset.sum_le_sum fun i _ ↦ by
              have hwlo : 1 / 2 ≤ w_clip p.1 (p.2 i) := le_max_left _ _
              have hwpos : 0 < w_clip p.1 (p.2 i) := by linarith
              rw [abs_div, abs_of_pos hwpos, div_le_iff₀ hwpos]
              have hcs : |⟪b j, Δ (p.2 i)⟫_ℝ| ≤ B := by
                calc |⟪b j, Δ (p.2 i)⟫_ℝ| ≤ ‖b j‖ * ‖Δ (p.2 i)‖ := abs_real_inner_le_norm _ _
                  _ = ‖Δ (p.2 i)‖ := by rw [b.norm_eq_one j, one_mul]
                  _ ≤ B := hB (p.2 i)
              have hmul : B ≤ 2 * B * w_clip p.1 (p.2 i) := by
                have h2w : 1 ≤ 2 * w_clip p.1 (p.2 i) := by linarith
                calc B = B * 1 := (mul_one B).symm
                  _ ≤ B * (2 * w_clip p.1 (p.2 i)) := mul_le_mul_of_nonneg_left h2w h0B
                  _ = 2 * B * w_clip p.1 (p.2 i) := by ring
              exact hcs.trans hmul
          _ = (N : ℝ) * (2 * B) := by simp
      have hprb : |priorRootPartial r j p.1| ≤ (√r⁻¹ * (Real.pi / (2 * r) + 1)) ^ d := by
        rw [priorRootPartial_def, Finset.abs_prod]
        have hprod : ∏ ℓ : Fin d, |if ℓ = j then deriv (cosPriorRoot r) (p.1 ℓ)
              else cosPriorRoot r (p.1 ℓ)| ≤
            ∏ _ℓ : Fin d, (√r⁻¹ * (Real.pi / (2 * r) + 1)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun ℓ _ ↦ by
            split_ifs
            · rw [(hasDerivAt_cosPriorRoot r (p.1 ℓ)).deriv, abs_neg, abs_mul, abs_mul,
                abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by positivity)]
              calc √r⁻¹ * (Real.pi / (2 * r)) * |Real.sin (Real.pi * p.1 ℓ / (2 * r))|
                  ≤ √r⁻¹ * (Real.pi / (2 * r)) * 1 :=
                    mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
                _ ≤ √r⁻¹ * (Real.pi / (2 * r) + 1) := by nlinarith [Real.sqrt_nonneg r⁻¹]
            · rw [cosPriorRoot_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
              calc √r⁻¹ * |Real.cos (Real.pi * p.1 ℓ / (2 * r))|
                  ≤ √r⁻¹ * 1 :=
                    mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.sqrt_nonneg _)
                _ ≤ √r⁻¹ * (Real.pi / (2 * r) + 1) := by
                    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
                    linarith [div_pos Real.pi_pos (mul_pos (zero_lt_two' ℝ) hr)])
        exact hprod.trans_eq (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
      refine mul_le_mul hgm ?_ (norm_nonneg _)
        (Finset.sum_nonneg fun (m' : Fin d) _ ↦ norm_nonneg (g m'))
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul (mul_le_mul hSb hW (Real.sqrt_nonneg _) (by positivity)) (hΨ_le p.1)
          (abs_nonneg _) (by positivity)
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos zero_lt_two,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hW zero_le_two) hprb
          (abs_nonneg _) (by positivity)
    · have hV_eq : V m p = 0 := by
        dsimp [V]
        rw [show (if ∀ k, p.1 k ∈ Set.Icc (-r) r then (1 : ℝ) else 0) = 0 from
          ite_eq_right_iff.mpr fun h ↦ absurd h hp, zero_mul]
      rw [hV_eq, norm_zero]
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg
        (Finset.sum_nonneg fun (m' : Fin d) _ ↦ norm_nonneg (g m')) (by positivity)
  have hU2_int : ∀ m, Integrable (fun p ↦ U m p ^ 2) ν := fun m ↦
    Integrable.of_bound ((hU_meas m).pow_const 2).aestronglyMeasurable (M_U ^ 2)
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (hU_bdd m p) 2)
  have hV2_int : ∀ m, Integrable (fun p ↦ V m p ^ 2) ν := fun m ↦
    Integrable.of_bound ((hV_meas m).pow_const 2).aestronglyMeasurable (M_V ^ 2)
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (hV_bdd m p) 2)
  have hUV_int : ∀ m, Integrable (fun p ↦ U m p * V m p) ν := fun m ↦
    Integrable.of_bound ((hU_meas m).mul (hV_meas m)).aestronglyMeasurable (M_U * M_V)
      (ae_of_all _ fun p ↦ by
        rw [norm_mul]
        exact mul_le_mul (hU_bdd m p) (hV_bdd m p) (norm_nonneg _)
          (le_trans (norm_nonneg (U m p)) (hU_bdd m p)))
  have hLHS : ∑ m : Fin d, ∫ p, U m p * V m p ∂ν = ∑ m : Fin d, ⟪b m, A (g m)⟫_ℝ := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hprod_eq : ∀ᵐ p ∂ν, U m p * V m p =
        ∑ j : Fin d, ⟪g m, b j⟫_ℝ *
          (G_ibp m j p.1 p.2 + ⟪A (b j), b m⟫_ℝ * W_clip p.1 p.2 * Φ p.1) := by
      have hae_s : ∀ᵐ p ∂ν, ∀ k : Fin d, p.1 k ∈ Set.Icc (-r) r :=
        Measure.quasiMeasurePreserving_fst.ae (ae_mem_cube_cubeLebesgue d r)
      filter_upwards [hae_s] with p hp
      have hw_all : ∀ i : Fin N, w_clip p.1 (p.2 i) =
          linearTiltWeight Δ (cubeTiltVec b N p.1) (p.2 i) ∧
          0 < linearTiltWeight Δ (cubeTiltVec b N p.1) (p.2 i) := fun i ↦ by
        obtain ⟨heq, hlo, -, -⟩ := hw_eq_on_cube hp (p.2 i)
        exact ⟨heq, by linarith⟩
      have hWc : W_clip p.1 p.2 = W p.1 p.2 :=
        Finset.prod_congr rfl fun i _ ↦ (hw_all i).1
      have hW_pos : 0 < W p.1 p.2 := Finset.prod_pos fun i _ ↦ (hw_all i).2
      have hSc : ∀ j : Fin d, S_clip j p.1 p.2 * W p.1 p.2 = S_part j p.1 p.2 := by
        intro j; dsimp [S_clip, S_part]
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(hw_all i).1]
        have hW_erase : W p.1 p.2 = linearTiltWeight Δ (cubeTiltVec b N p.1) (p.2 i) *
            ∏ k ∈ Finset.univ.erase i, linearTiltWeight Δ (cubeTiltVec b N p.1) (p.2 k) :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
        rw [hW_erase]
        have hpos_i := (hw_all i).2.ne'
        field_simp [hpos_i]
      have hU_p : U m p = Em m p.1 p.2 * √(W p.1 p.2) * Ψ p.1 := by
        dsimp [U]
        rw [show (if ∀ k, p.1 k ∈ Set.Icc (-r) r then (1 : ℝ) else 0) = 1 from
          ite_eq_left_iff.mpr fun h ↦ absurd hp h, one_mul, hWc]
      have hV_p : V m p = ∑ j : Fin d, ⟪g m, b j⟫_ℝ *
          (S_clip j p.1 p.2 * √(W p.1 p.2) * Ψ p.1 +
            2 * √(W p.1 p.2) * priorRootPartial r j p.1) := by
        dsimp [V]
        rw [show (if ∀ k, p.1 k ∈ Set.Icc (-r) r then (1 : ℝ) else 0) = 1 from
          ite_eq_left_iff.mpr fun h ↦ absurd hp h, one_mul, hWc]
      rw [hU_p, hV_p, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsqW : √(W p.1 p.2) * √(W p.1 p.2) = W p.1 p.2 := Real.mul_self_sqrt hW_pos.le
      have hsqΨ : Ψ p.1 * Ψ p.1 = Φ p.1 := by rw [← sq, hΨ_sq]
      dsimp [G_ibp]
      calc (Em m p.1 p.2 * √(W p.1 p.2) * Ψ p.1) *
            (⟪g m, b j⟫_ℝ * (S_clip j p.1 p.2 * √(W p.1 p.2) * Ψ p.1 +
              2 * √(W p.1 p.2) * priorRootPartial r j p.1))
          = ⟪g m, b j⟫_ℝ * (Em m p.1 p.2 * (S_clip j p.1 p.2 * (√(W p.1 p.2) * √(W p.1 p.2))) *
              (Ψ p.1 * Ψ p.1) +
            2 * Em m p.1 p.2 * (√(W p.1 p.2) * √(W p.1 p.2)) * Ψ p.1 *
              priorRootPartial r j p.1) := by ring
        _ = ⟪g m, b j⟫_ℝ * (Em m p.1 p.2 * S_part j p.1 p.2 * Φ p.1 +
            2 * Em m p.1 p.2 * W p.1 p.2 * Ψ p.1 * priorRootPartial r j p.1) := by
              rw [hsqW, hsqΨ, hSc j]
        _ = _ := by rw [hWc]; ring
    rw [integral_congr_ae hprod_eq]
    have hsum_int_fub := (hUV_int m).congr hprod_eq
    rw [integral_prod_symm _ hsum_int_fub]
    have hz_eval : ∀ z : Fin N → Ω,
        ∫ s, (∑ j : Fin d, ⟪g m, b j⟫_ℝ *
          (G_ibp m j s z + ⟪A (b j), b m⟫_ℝ * W_clip s z * Φ s)) ∂Λ_r =
        (∑ j : Fin d, ⟪g m, b j⟫_ℝ * ⟪A (b j), b m⟫_ℝ) *
          ∫ s, W_clip s z * Φ s ∂Λ_r := by
      intro z
      have hcont_term : ∀ j : Fin d,
          Integrable (fun s ↦ ⟪g m, b j⟫_ℝ *
            (G_ibp m j s z + ⟪A (b j), b m⟫_ℝ * W_clip s z * Φ s)) Λ_r := by
        intro j
        refine integrable_cubeLebesgue_of_continuous ?_
        dsimp [G_ibp, Em, θ, W, W_clip, w_clip, Φ, Ψ, S_part, cubeTiltVec]
        have hpr := continuous_priorRootPartial r j
        fun_prop
      rw [integral_finsetSum _ fun j _ ↦ hcont_term j]
      have hj_eval : ∀ j : Fin d,
          ∫ s, ⟪g m, b j⟫_ℝ * (G_ibp m j s z + ⟪A (b j), b m⟫_ℝ * W_clip s z * Φ s) ∂Λ_r =
            ⟪g m, b j⟫_ℝ * ⟪A (b j), b m⟫_ℝ * ∫ s, W_clip s z * Φ s ∂Λ_r := by
        intro j
        have hg_int : Integrable (fun s ↦ G_ibp m j s z) Λ_r := by
          refine integrable_cubeLebesgue_of_continuous ?_
          dsimp [G_ibp, Em, θ, W, Φ, Ψ, S_part, cubeTiltVec]
          have hpr := continuous_priorRootPartial r j
          fun_prop
        have hw_int : Integrable (fun s ↦ ⟪A (b j), b m⟫_ℝ * W_clip s z * Φ s) Λ_r := by
          refine integrable_cubeLebesgue_of_continuous ?_
          dsimp [W_clip, w_clip, Φ, cubeTiltVec]
          fun_prop
        rw [integral_const_mul, integral_add hg_int hw_int, hibp_z m j z, zero_add]
        simp_rw [mul_assoc (⟪A (b j), b m⟫_ℝ)]
        rw [integral_const_mul]; ring
      simp_rw [hj_eval, ← Finset.sum_mul]
    simp_rw [hz_eval]
    rw [integral_const_mul]
    have hWF_int : Integrable (fun p : (Fin d → ℝ) × (Fin N → Ω) ↦ W_clip p.1 p.2 * Φ p.1) ν := by
      refine Integrable.of_bound ?_ (((3 / 2 : ℝ) ^ N) * (r⁻¹) ^ d) (ae_of_all _ fun p ↦ ?_)
      · exact ((Finset.measurable_prod _ fun i _ ↦ hw_clip_meas i).mul
          (hΦ_cont.measurable.comp measurable_fst)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul]
        have h1 : |W_clip p.1 p.2| ≤ (3 / 2 : ℝ) ^ N := by
          rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦
            le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_max_left _ _))]
          exact hWc_le p
        have h2 : |Φ p.1| ≤ (r⁻¹) ^ d := by
          dsimp [Φ]; rw [Finset.abs_prod]
          have hprod : ∏ k : Fin d, |cosSqPriorDensity r (p.1 k)| ≤ ∏ _k : Fin d, r⁻¹ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun k _ ↦ by
              rw [abs_of_nonneg (cosSqPriorDensity_nonneg hr (p.1 k)), cosSqPriorDensity_def]
              refine mul_le_of_le_one_right (inv_nonneg.mpr hr.le) ?_
              simpa only [sq_abs, one_pow] using
                pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one _) 2)
          exact hprod.trans_eq (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
        exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    rw [← integral_prod_symm _ hWF_int, integral_prod _ hWF_int]
    have hW_one : ∀ᵐ s ∂Λ_r, (∫ z, W_clip s z * Φ s ∂P₀_N) = Φ s := by
      filter_upwards [ae_mem_cube_cubeLebesgue d r] with s hs
      simp_rw [mul_comm (W_clip s _) (Φ s)]
      rw [integral_const_mul]
      obtain ⟨_, hu_s⟩ := b_mul_norm_cubeTiltVec_le b hB N hr hε hs
      have hprob_u : IsProbabilityMeasure (linearTiltMeasure P₀ Δ (cubeTiltVec b N s)) :=
        isProbabilityMeasure_linearTiltMeasure hΔ_meas.aestronglyMeasurable hB hΔ_zero hu_s
      have hpi_eq := pi_linearTiltMeasure (P₀ := P₀) hΔ_meas.aestronglyMeasurable hB hu_s N
      have hWc_eq : ∀ z : Fin N → Ω,
          W_clip s z = ∏ i : Fin N, linearTiltWeight Δ (cubeTiltVec b N s) (z i) :=
        fun z ↦ Finset.prod_congr rfl fun i _ ↦ (hw_eq_on_cube hs (z i)).1
      simp_rw [hWc_eq]
      have hW_nn : ∀ z : Fin N → Ω,
          0 ≤ ∏ i : Fin N, linearTiltWeight Δ (cubeTiltVec b N s) (z i) :=
        fun z ↦ Finset.prod_nonneg fun i _ ↦ by linarith [(hw_eq_on_cube hs (z i)).2.1]
      have hW_int_z : Integrable (fun z ↦ ∏ i : Fin N,
          linearTiltWeight Δ (cubeTiltVec b N s) (z i)) P₀_N := by
        refine Integrable.of_bound ?_ ((3 / 2 : ℝ) ^ N) (ae_of_all _ fun z ↦ ?_)
        · exact (Finset.measurable_prod _ fun i _ ↦
            (measurable_const.add (((innerSL ℝ _).continuous.comp_stronglyMeasurable
              hΔ_meas).measurable)).comp (measurable_pi_apply i)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (hW_nn z)]
          calc ∏ i : Fin N, linearTiltWeight Δ (cubeTiltVec b N s) (z i)
              ≤ ∏ _ : Fin N, (3 / 2 : ℝ) := Finset.prod_le_prod₀
                  (fun i _ ↦ by linarith [(hw_eq_on_cube hs (z i)).2.1])
                  (fun i _ ↦ (hw_eq_on_cube hs (z i)).2.2.1)
            _ = (3 / 2 : ℝ) ^ N := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h1 : ∫ z, (∏ i : Fin N, linearTiltWeight Δ (cubeTiltVec b N s) (z i)) ∂P₀_N = 1 := by
        have hl : ENNReal.ofReal
            (∫ z, (∏ i : Fin N, linearTiltWeight Δ (cubeTiltVec b N s) (z i)) ∂P₀_N) = 1 := by
          rw [ofReal_integral_eq_lintegral_ofReal hW_int_z (ae_of_all _ hW_nn)]
          have huniv := congr_arg (fun μ ↦ μ Set.univ) hpi_eq.symm
          rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ]
            at huniv
        have hint_nn : 0 ≤ ∫ z, (∏ i : Fin N, linearTiltWeight Δ (cubeTiltVec b N s) (z i)) ∂P₀_N :=
          integral_nonneg hW_nn
        simpa [ENNReal.toReal_ofReal hint_nn] using congr_arg ENNReal.toReal hl
      rw [h1, mul_one]
    rw [integral_congr_ae hW_one, integral_cubeLebesgue_prod_cosSqPriorDensity d hr, mul_one]
    have hbasis_gm : g m = ∑ j : Fin d, ⟪b j, g m⟫_ℝ • b j := (b.sum_repr' (g m)).symm
    conv_rhs => rw [hbasis_gm, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, real_inner_smul_right, real_inner_comm (g m) (b j),
      real_inner_comm (A (b j)) (b m)]
  have hFactor1 : ∑ m : Fin d, ∫ p, U m p ^ 2 ∂ν =
      ∫ s, (∫ z, ‖T z - (θ₀ + A (∑ j : Fin d, s j • b j))‖ ^ 2
          ∂Measure.pi (fun _ : Fin N ↦
            linearTiltMeasure P₀ Δ ((√(N : ℝ))⁻¹ • ∑ j : Fin d, s j • b j)))
        ∂Measure.pi (fun _ : Fin d ↦ cosSqPriorMeasure r) := by
    rw [← integral_finsetSum _ fun m _ ↦ hU2_int m,
      integral_prod _ (integrable_finsetSum _ fun m _ ↦ hU2_int m)]
    rw [pi_cosSqPriorMeasure_eq_withDensity d hr]
    have hΦ_meas : Measurable fun s : Fin d → ℝ ↦ ENNReal.ofReal (Φ s) :=
      ENNReal.measurable_ofReal.comp hΦ_cont.measurable
    rw [integral_withDensity_eq_integral_toReal_smul hΦ_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_cube_cubeLebesgue d r] with s hs
    obtain ⟨_, hu_s⟩ := b_mul_norm_cubeTiltVec_le b hB N hr hε hs
    have hpi_eq := pi_linearTiltMeasure (P₀ := P₀) hΔ_meas.aestronglyMeasurable hB hu_s N
    change _ = (ENNReal.ofReal (Φ s)).toReal •
      ∫ z, ‖T z - θ s‖ ^ 2 ∂Measure.pi (fun _ : Fin N ↦ linearTiltMeasure P₀ Δ (cubeTiltVec b N s))
    rw [hpi_eq]
    have hW_meas_z : Measurable fun z : Fin N → Ω ↦ ENNReal.ofReal (W s z) :=
      ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ ↦
        (measurable_const.add (((innerSL ℝ _).continuous.comp_stronglyMeasurable
          hΔ_meas).measurable)).comp (measurable_pi_apply i))
    rw [integral_withDensity_eq_integral_toReal_smul hW_meas_z
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hΦ_nn : 0 ≤ Φ s := Finset.prod_nonneg fun k _ ↦ cosSqPriorDensity_nonneg hr (s k)
    rw [ENNReal.toReal_ofReal hΦ_nn, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    have hWc : W_clip s z = W s z := Finset.prod_congr rfl fun i _ ↦ (hw_eq_on_cube hs (z i)).1
    have hW_nn : 0 ≤ W s z := Finset.prod_nonneg fun i _ ↦ by
      linarith [(hw_eq_on_cube hs (z i)).2.1]
    rw [ENNReal.toReal_ofReal hW_nn, smul_eq_mul]
    have hparseval : ∑ m : Fin d, Em m s z ^ 2 = ‖T z - θ s‖ ^ 2 :=
      b.sum_sq_inner_left (T z - θ s)
    have hU_z : ∀ m : Fin d, U m (s, z) = Em m s z * √(W s z) * Ψ s := fun m ↦ by
      dsimp [U]; rw [ite_eq_left hs, one_mul, hWc]
    simp_rw [hU_z]
    calc ∑ m : Fin d, (Em m s z * √(W s z) * Ψ s) ^ 2
        = (∑ m : Fin d, Em m s z ^ 2) * √(W s z) ^ 2 * Ψ s ^ 2 := by
            simp_rw [mul_pow]; rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ = ‖T z - θ s‖ ^ 2 * W s z * Φ s := by rw [hparseval, Real.sq_sqrt hW_nn, hΨ_sq]
      _ = Φ s * (W s z * ‖T z - θ s‖ ^ 2) := by ring
  have hFactor2 : ∑ m : Fin d, ∫ p, V m p ^ 2 ∂ν ≤
      (1 / (1 - ε_N)) * (∑ m : Fin d, ∫ ω, ⟪g m, Δ ω⟫_ℝ ^ 2 ∂P₀) +
        (Real.pi ^ 2 / r ^ 2) * ∑ m : Fin d, ‖g m‖ ^ 2 := by
    have hm_le : ∀ m : Fin d, ∫ p, V m p ^ 2 ∂ν ≤
        (1 / (1 - ε_N)) * (∫ ω, ⟪g m, Δ ω⟫_ℝ ^ 2 ∂P₀) +
          (Real.pi ^ 2 / r ^ 2) * ‖g m‖ ^ 2 := by
      intro m
      rw [integral_prod _ (hV2_int m)]
      have hs_le : ∀ᵐ s ∂Λ_r,
          (∫ z, V m (s, z) ^ 2 ∂P₀_N) ≤
            (1 / (1 - ε_N)) * (∫ ω, ⟪g m, Δ ω⟫_ℝ ^ 2 ∂P₀) * Φ s +
              4 * (∑ j : Fin d, ⟪g m, b j⟫_ℝ * priorRootPartial r j s) ^ 2 := by
        filter_upwards [ae_mem_cube_cubeLebesgue d r] with s hs
        obtain ⟨_, hu_s⟩ := b_mul_norm_cubeTiltVec_le b hB N hr hε hs
        set u := cubeTiltVec b N s
        have hprob_u : IsProbabilityMeasure (linearTiltMeasure P₀ Δ u) :=
          isProbabilityMeasure_linearTiltMeasure hΔ_meas.aestronglyMeasurable hB hΔ_zero hu_s
        have hpi_eq := pi_linearTiltMeasure (P₀ := P₀) hΔ_meas.aestronglyMeasurable hB hu_s N
        set Q_s := Measure.pi fun _ : Fin N ↦ linearTiltMeasure P₀ Δ u
        let σ_gm : (Fin N → Ω) → ℝ := fun z ↦
          (√(N : ℝ))⁻¹ * ∑ i : Fin N, ⟪g m, Δ (z i)⟫_ℝ / linearTiltWeight Δ u (z i)
        let pr_m : ℝ := ∑ j : Fin d, ⟪g m, b j⟫_ℝ * priorRootPartial r j s
        have hV_eq : ∀ z : Fin N → Ω,
            V m (s, z) ^ 2 = W s z * (σ_gm z * Ψ s + 2 * pr_m) ^ 2 := by
          intro z
          have hWc : W_clip s z = W s z :=
            Finset.prod_congr rfl fun i _ ↦ (hw_eq_on_cube hs (z i)).1
          have hW_nn : 0 ≤ W s z := Finset.prod_nonneg fun i _ ↦ by
            linarith [(hw_eq_on_cube hs (z i)).2.1]
          have hsum_S : ∑ j : Fin d, ⟪g m, b j⟫_ℝ * S_clip j s z = σ_gm z := by
            dsimp [S_clip, σ_gm]
            simp_rw [← mul_assoc]
            have hw_i : ∀ i : Fin N, w_clip s (z i) = linearTiltWeight Δ u (z i) :=
              fun i ↦ (hw_eq_on_cube hs (z i)).1
            simp_rw [hw_i]
            have hbasis_gm : g m = ∑ j : Fin d, ⟪g m, b j⟫_ℝ • b j := by
              simpa [real_inner_comm] using (b.sum_repr' (g m)).symm
            conv_rhs => rw [hbasis_gm]
            simp_rw [sum_inner, real_inner_smul_left, Finset.sum_div]
            rw [Finset.mul_sum]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
          have hV_sz : V m (s, z) = ∑ j : Fin d, ⟪g m, b j⟫_ℝ *
              (S_clip j s z * √(W s z) * Ψ s + 2 * √(W s z) * priorRootPartial r j s) := by
            dsimp [V]; rw [ite_eq_left hs, one_mul, hWc]
          rw [hV_sz]
          have hlin : (∑ j : Fin d, ⟪g m, b j⟫_ℝ *
              (S_clip j s z * √(W s z) * Ψ s + 2 * √(W s z) * priorRootPartial r j s)) =
              √(W s z) * (σ_gm z * Ψ s + 2 * pr_m) := by
            calc _ = (∑ j : Fin d, ⟪g m, b j⟫_ℝ * S_clip j s z) * √(W s z) * Ψ s +
                    2 * √(W s z) * pr_m := by
                    dsimp [pr_m]; simp_rw [mul_add, Finset.sum_add_distrib]
                    congr 1
                    · rw [Finset.sum_mul, Finset.sum_mul]
                      exact Finset.sum_congr rfl fun j _ ↦ by ring
                    · rw [Finset.mul_sum]
                      exact Finset.sum_congr rfl fun j _ ↦ by ring
              _ = √(W s z) * (σ_gm z * Ψ s + 2 * pr_m) := by rw [hsum_S]; ring
          rw [hlin, mul_pow, Real.sq_sqrt hW_nn]
        simp_rw [hV_eq]
        have hW_meas_z : Measurable fun z : Fin N → Ω ↦ ENNReal.ofReal (W s z) :=
          ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ ↦
            (measurable_const.add (((innerSL ℝ _).continuous.comp_stronglyMeasurable
              hΔ_meas).measurable)).comp (measurable_pi_apply i))
        have hQ_int : ∫ z, W s z * (σ_gm z * Ψ s + 2 * pr_m) ^ 2 ∂P₀_N =
            ∫ z, (σ_gm z * Ψ s + 2 * pr_m) ^ 2 ∂Q_s := by
          rw [show Q_s = P₀_N.withDensity (fun z ↦ ENNReal.ofReal (W s z)) from hpi_eq,
            integral_withDensity_eq_integral_toReal_smul hW_meas_z
              (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only
          have hW_nn : 0 ≤ W s z := Finset.prod_nonneg fun i _ ↦ by
            linarith [(hw_eq_on_cube hs (z i)).2.1]
          rw [ENNReal.toReal_ofReal hW_nn, smul_eq_mul]
        rw [hQ_int]
        have hσ_meas : Measurable σ_gm :=
          measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
            ((((innerSL ℝ (g m)).continuous.comp_stronglyMeasurable hΔ_meas).measurable.comp
              (measurable_pi_apply i)).div
              ((measurable_const.add (((innerSL ℝ u).continuous.comp_stronglyMeasurable
                hΔ_meas).measurable)).comp (measurable_pi_apply i))))
        have hσ_bdd : ∃ K : ℝ, ∀ z, ‖σ_gm z‖ ≤ K := by
          refine ⟨|(√(N : ℝ))⁻¹| * (N : ℝ) * (2 * (‖g m‖ * B)), fun z ↦ ?_⟩
          rw [Real.norm_eq_abs]
          dsimp [σ_gm]; rw [abs_mul, mul_assoc]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
            (abs_nonneg _)
          calc ∑ i : Fin N, |⟪g m, Δ (z i)⟫_ℝ / linearTiltWeight Δ u (z i)|
              ≤ ∑ _ : Fin N, (2 * (‖g m‖ * B)) := Finset.sum_le_sum fun i _ ↦ by
                have hwlo := (hw_eq_on_cube hs (z i)).2.1
                have hwpos : 0 < linearTiltWeight Δ u (z i) := by linarith
                rw [abs_div, abs_of_pos hwpos, div_le_iff₀ hwpos]
                have hcs : |⟪g m, Δ (z i)⟫_ℝ| ≤ ‖g m‖ * B :=
                  (abs_real_inner_le_norm (g m) (Δ (z i))).trans
                    (mul_le_mul_of_nonneg_left (hB (z i)) (norm_nonneg (g m)))
                nlinarith [mul_nonneg (norm_nonneg (g m)) h0B]
            _ = (N : ℝ) * (2 * (‖g m‖ * B)) := by simp
        obtain ⟨K_σ, hK_σ⟩ := hσ_bdd
        have hσ1_int : Integrable σ_gm Q_s :=
          Integrable.of_bound hσ_meas.aestronglyMeasurable K_σ (ae_of_all _ hK_σ)
        have hσ2_int : Integrable (fun z ↦ σ_gm z ^ 2) Q_s :=
          Integrable.of_bound (hσ_meas.pow_const 2).aestronglyMeasurable (K_σ ^ 2)
            (ae_of_all _ fun z ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.norm_eq_abs]
              exact pow_le_pow_left₀ (norm_nonneg _) (hK_σ z) 2)
        let q1 : (Fin N → Ω) → ℝ := fun z ↦ Ψ s ^ 2 * σ_gm z ^ 2
        let q2 : (Fin N → Ω) → ℝ := fun z ↦ (4 * pr_m * Ψ s) * σ_gm z
        let q3 : (Fin N → Ω) → ℝ := fun _ ↦ 4 * pr_m ^ 2
        have hq1 : Integrable q1 Q_s := hσ2_int.const_mul _
        have hq2 : Integrable q2 Q_s := hσ1_int.const_mul _
        have hq3 : Integrable q3 Q_s := integrable_const _
        have hexp_sq : (fun z ↦ (σ_gm z * Ψ s + 2 * pr_m) ^ 2) =
            fun z ↦ (q1 + q2) z + q3 z := by
          ext z; dsimp [q1, q2, q3]; ring
        rw [hexp_sq, integral_add (hq1.add hq2) hq3]
        change (∫ z, q1 z + q2 z ∂Q_s) + ∫ z, q3 z ∂Q_s ≤ _
        rw [integral_add hq1 hq2]
        dsimp [q1, q2, q3]
        rw [integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
          integral_pi_linearTilt_score_sum_eq_zero hΔ_meas hB hΔ_zero hu_s N (g m),
          mul_zero, add_zero, hΨ_sq s, mul_comm (Φ s)]
        have hvar_le := integral_pi_linearTilt_score_sum_sq_le hΔ_meas hB
          hΔ_zero hu_s (by linarith : ε_N < 1) (fun ω ↦ (hw_eq_on_cube hs ω).2.2.2) hN (g m)
        have hΦ_nn : 0 ≤ Φ s := Finset.prod_nonneg fun k _ ↦ cosSqPriorDensity_nonneg hr (s k)
        exact add_le_add (mul_le_mul_of_nonneg_right hvar_le hΦ_nn) le_rfl
      have hrhs1 : Integrable
          (fun s ↦ (1 / (1 - ε_N)) * (∫ ω, ⟪g m, Δ ω⟫_ℝ ^ 2 ∂P₀) * Φ s) Λ_r :=
        integrable_cubeLebesgue_of_continuous (by fun_prop)
      have hrhs2 : Integrable
          (fun s ↦ 4 * (∑ j : Fin d, ⟪g m, b j⟫_ℝ * priorRootPartial r j s) ^ 2) Λ_r := by
        refine integrable_cubeLebesgue_of_continuous ?_
        have hpr : ∀ j : Fin d, Continuous (priorRootPartial r j) := continuous_priorRootPartial r
        fun_prop
      refine (integral_mono_ae (hV2_int m).integral_prod_left (hrhs1.add hrhs2) hs_le).trans_eq ?_
      change ∫ s, ((1 / (1 - ε_N)) * (∫ ω, ⟪g m, Δ ω⟫_ℝ ^ 2 ∂P₀) * Φ s +
          4 * (∑ j : Fin d, ⟪g m, b j⟫_ℝ * priorRootPartial r j s) ^ 2) ∂Λ_r = _
      rw [integral_add hrhs1 hrhs2, integral_const_mul, integral_const_mul,
        integral_cubeLebesgue_prod_cosSqPriorDensity d hr, mul_one,
        four_mul_integral_sq_sum_priorRootPartial hr (fun j ↦ ⟪g m, b j⟫_ℝ)]
      have hparseval_gm : ∑ j : Fin d, ⟪g m, b j⟫_ℝ ^ 2 = ‖g m‖ ^ 2 :=
        b.sum_sq_inner_left (g m)
      rw [hparseval_gm]
    calc ∑ m : Fin d, ∫ p, V m p ^ 2 ∂ν
        ≤ ∑ m : Fin d, ((1 / (1 - ε_N)) * (∫ ω, ⟪g m, Δ ω⟫_ℝ ^ 2 ∂P₀) +
            (Real.pi ^ 2 / r ^ 2) * ‖g m‖ ^ 2) := Finset.sum_le_sum fun m _ ↦ hm_le m
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc (∑ m : Fin d, ⟪b m, A (g m)⟫_ℝ) ^ 2
      = (∑ m : Fin d, ∫ p, U m p * V m p ∂ν) ^ 2 := by rw [hLHS]
    _ ≤ (∑ m : Fin d, ∫ p, U m p ^ 2 ∂ν) * (∑ m : Fin d, ∫ p, V m p ^ 2 ∂ν) :=
        sq_sum_integral_mul_le ν hU2_int hV2_int hUV_int
    _ ≤ _ := by
        rw [← hFactor1]
        exact mul_le_mul_of_nonneg_left hFactor2
          (Finset.sum_nonneg fun m _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Finite-Sample Multivariate Van Trees Inequality for Product Linear Density Tilts**
(Gill–Levit 1995): for any bounded zero-mean score vector `Δ : Ω → E` (`∀ ω, ‖Δ ω‖ ≤ B`,
`∫ ω, Δ ω ∂P₀ = 0`), sample size `N ≥ 1`, prior radius `r > 0` with
`ε_N := B * (√d * r / √N) ≤ 1 / 2`, bounded `(P₀ ^ N)`-a.e. strongly measurable estimator
`T : (Fin N → Ω) → E`, linear target operator `A : E →L[ℝ] E`, and weight vectors `g : Fin d → E`,
the cosine-squared prior Bayes quadratic risk over the product linear-tilt experiment dominates
`(∑ m, ⟪b m, A (g m)⟫_ℝ) ^ 2` divided by the sum of `(1 - ε_N)⁻¹`-inflated score second moments
and the prior Fisher information `(π ^ 2 / r ^ 2) * ∑ m, ‖g m‖ ^ 2`. -/
theorem van_trees_product_linearTilt {Ω E : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    {Δ : Ω → E} (hΔ_meas : AEStronglyMeasurable Δ P₀)
    {B : ℝ} (hB : ∀ ω, ‖Δ ω‖ ≤ B) (hΔ_zero : ∫ ω, Δ ω ∂P₀ = 0)
    {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r)
    (hε : B * (√(d : ℝ) * r / √(N : ℝ)) ≤ 1 / 2)
    {T : (Fin N → Ω) → E}
    (hT_meas : AEStronglyMeasurable T (Measure.pi fun _ : Fin N ↦ P₀))
    {R_T : ℝ} (hT_bdd : ∀ z, ‖T z‖ ≤ R_T)
    (θ₀ : E) (A : E →L[ℝ] E) (g : Fin d → E) :
    (∑ m : Fin d, ⟪b m, A (g m)⟫_ℝ) ^ 2 ≤
      (∫ s, (∫ z, ‖T z - (θ₀ + A (∑ j : Fin d, s j • b j))‖ ^ 2
          ∂Measure.pi (fun _ : Fin N ↦
            linearTiltMeasure P₀ Δ ((√(N : ℝ))⁻¹ • ∑ j : Fin d, s j • b j)))
        ∂Measure.pi (fun _ : Fin d ↦ cosSqPriorMeasure r)) *
      ((1 / (1 - B * (√(d : ℝ) * r / √(N : ℝ)))) *
          ∑ m : Fin d, ∫ ω, ⟪g m, Δ ω⟫_ℝ ^ 2 ∂P₀ +
        (Real.pi ^ 2 / r ^ 2) * ∑ m : Fin d, ‖g m‖ ^ 2) := by
  have : Nonempty Ω := P₀.nonempty_of_neZero
  let g₀ := hΔ_meas.mk Δ
  let Δ' : Ω → E := {ω | ‖g₀ ω‖ ≤ B}.indicator g₀
  have hΔ'_sm : StronglyMeasurable Δ' :=
    hΔ_meas.stronglyMeasurable_mk.indicator
      (measurableSet_le hΔ_meas.stronglyMeasurable_mk.norm.measurable measurable_const)
  have h0B : 0 ≤ B := by
    obtain ⟨ω₀⟩ := P₀.nonempty_of_neZero
    exact le_trans (norm_nonneg (Δ ω₀)) (hB ω₀)
  have hΔ'_bdd : ∀ ω, ‖Δ' ω‖ ≤ B := fun ω ↦ by
    dsimp [Δ']; by_cases h : ‖g₀ ω‖ ≤ B
    · rw [Set.indicator_of_mem h]; exact h
    · rw [Set.indicator_of_notMem h, norm_zero]; exact h0B
  have hΔ_ae : Δ =ᵐ[P₀] Δ' := by
    filter_upwards [hΔ_meas.ae_eq_mk] with ω hω
    dsimp [Δ']
    have hle : ‖g₀ ω‖ ≤ B := by dsimp [g₀]; rw [← hω]; exact hB ω
    rw [Set.indicator_of_mem hle]; exact hω
  have hΔ'_zero : ∫ ω, Δ' ω ∂P₀ = 0 := (integral_congr_ae hΔ_ae.symm).trans hΔ_zero
  let P₀_N := Measure.pi fun _ : Fin N ↦ P₀
  let T₀ := hT_meas.mk T
  let T' : (Fin N → Ω) → E := {z | ‖T₀ z‖ ≤ R_T}.indicator T₀
  have hT'_sm : StronglyMeasurable T' :=
    hT_meas.stronglyMeasurable_mk.indicator
      (measurableSet_le hT_meas.stronglyMeasurable_mk.norm.measurable measurable_const)
  have h0RT : 0 ≤ R_T := by
    obtain ⟨z₀⟩ := P₀_N.nonempty_of_neZero
    exact le_trans (norm_nonneg (T z₀)) (hT_bdd z₀)
  have hT'_bdd : ∀ z, ‖T' z‖ ≤ R_T := fun z ↦ by
    dsimp [T']; by_cases h : ‖T₀ z‖ ≤ R_T
    · rw [Set.indicator_of_mem h]; exact h
    · rw [Set.indicator_of_notMem h, norm_zero]; exact h0RT
  have hT_ae : T =ᵐ[P₀_N] T' := by
    filter_upwards [hT_meas.ae_eq_mk] with z hz
    dsimp [T']
    have hle : ‖T₀ z‖ ≤ R_T := by dsimp [T₀]; rw [← hz]; exact hT_bdd z
    rw [Set.indicator_of_mem hle]; exact hz
  have htilt_eq : ∀ u : E, linearTiltMeasure P₀ Δ u = linearTiltMeasure P₀ Δ' u := fun u ↦ by
    rw [linearTiltMeasure_def, linearTiltMeasure_def]
    refine withDensity_congr_ae ?_
    filter_upwards [hΔ_ae] with ω hω
    simp [linearTiltWeight_def, hω]
  have hscore_eq : ∀ m : Fin d, ∫ ω, ⟪g m, Δ ω⟫_ℝ ^ 2 ∂P₀ = ∫ ω, ⟪g m, Δ' ω⟫_ℝ ^ 2 ∂P₀ :=
    fun m ↦ integral_congr_ae (hΔ_ae.mono fun ω hω ↦ by simp [hω])
  have hrisk_eq : ∫ s, (∫ z, ‖T z - (θ₀ + A (∑ j : Fin d, s j • b j))‖ ^ 2
        ∂Measure.pi (fun _ : Fin N ↦
          linearTiltMeasure P₀ Δ ((√(N : ℝ))⁻¹ • ∑ j : Fin d, s j • b j)))
      ∂Measure.pi (fun _ : Fin d ↦ cosSqPriorMeasure r) =
    ∫ s, (∫ z, ‖T' z - (θ₀ + A (∑ j : Fin d, s j • b j))‖ ^ 2
        ∂Measure.pi (fun _ : Fin N ↦
          linearTiltMeasure P₀ Δ' ((√(N : ℝ))⁻¹ • ∑ j : Fin d, s j • b j)))
      ∂Measure.pi (fun _ : Fin d ↦ cosSqPriorMeasure r) := by
    rw [pi_cosSqPriorMeasure_eq_withDensity d hr]
    refine integral_congr_ae ?_
    have hae_cube : ∀ᵐ s ∂(cubeLebesgue d r).withDensity
        (fun s ↦ ENNReal.ofReal (∏ k : Fin d, cosSqPriorDensity r (s k))),
        ∀ k : Fin d, s k ∈ Set.Icc (-r) r :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_mem_cube_cubeLebesgue d r)
    filter_upwards [hae_cube] with s hs
    simp_rw [htilt_eq]
    obtain ⟨_, hu_s⟩ := b_mul_norm_cubeTiltVec_le b hΔ'_bdd N hr hε hs
    have hac : Measure.pi (fun _ : Fin N ↦
        linearTiltMeasure P₀ Δ' ((√(N : ℝ))⁻¹ • ∑ j : Fin d, s j • b j)) ≪ P₀_N := by
      rw [show (√(N : ℝ))⁻¹ • ∑ j : Fin d, s j • b j = cubeTiltVec b N s from rfl,
        pi_linearTiltMeasure (P₀ := P₀) hΔ'_sm.aestronglyMeasurable hΔ'_bdd hu_s N]
      exact withDensity_absolutelyContinuous _ _
    have hT_ae_s : T =ᵐ[Measure.pi (fun _ : Fin N ↦
        linearTiltMeasure P₀ Δ' ((√(N : ℝ))⁻¹ • ∑ j : Fin d, s j • b j))] T' :=
      hT_ae.filter_mono hac.ae_le
    exact integral_congr_ae (hT_ae_s.mono fun z hz ↦ by dsimp only; rw [hz])
  rw [hrisk_eq]
  simp_rw [hscore_eq]
  exact van_trees_product_linearTilt_stronglyMeasurable b hΔ'_sm hΔ'_bdd hΔ'_zero hN hr hε
    hT'_sm hT'_bdd θ₀ A g

/-- **Pure-Prior Multivariate Bayesian Cramér–Rao Bound**: at zero score `Δ = 0`, the product
linear-tilt experiment collapses to the fixed distribution `P₀ ^ N` and
`van_trees_product_linearTilt` yields the pure cosine-squared prior Fisher bound
`(∑ m, ⟪b m, A (g m)⟫_ℝ) ^ 2 ≤ BayesRisk * ((π ^ 2 / r ^ 2) * ∑ m, ‖g m‖ ^ 2)`. -/
theorem van_trees_product_linearTilt_zero_score {Ω E : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r)
    {T : (Fin N → Ω) → E}
    (hT_meas : AEStronglyMeasurable T (Measure.pi fun _ : Fin N ↦ P₀))
    {R_T : ℝ} (hT_bdd : ∀ z, ‖T z‖ ≤ R_T)
    (θ₀ : E) (A : E →L[ℝ] E) (g : Fin d → E) :
    (∑ m : Fin d, ⟪b m, A (g m)⟫_ℝ) ^ 2 ≤
      (∫ s, (∫ z, ‖T z - (θ₀ + A (∑ j : Fin d, s j • b j))‖ ^ 2
          ∂Measure.pi (fun _ : Fin N ↦ P₀))
        ∂Measure.pi (fun _ : Fin d ↦ cosSqPriorMeasure r)) *
      ((Real.pi ^ 2 / r ^ 2) * ∑ m : Fin d, ‖g m‖ ^ 2) := by
  have hvt := van_trees_product_linearTilt (P₀ := P₀) b
    (Δ := (0 : Ω → E)) aestronglyMeasurable_const
    (B := 0) (fun _ ↦ by simp) (integral_zero Ω E) hN hr (by norm_num) hT_meas hT_bdd θ₀ A g
  simpa using hvt

end VanTreesMain

/-! ### Domain-Authentic Two-Parameter Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for
`van_trees_product_linearTilt`: under a symmetric Rademacher base measure `P₀` on `Bool`, unit-norm
zero-mean score `Δ : Bool → EuclideanSpace ℝ (Fin 2)`, sample size `N = 8`, and prior radius
`r = 1`, every bounded measurable estimator `T : (Fin 8 → Bool) → EuclideanSpace ℝ (Fin 2)` incurs
strictly positive cosine-squared Bayes quadratic risk at least `2 / (1 + π ^ 2) > 0`. -/
theorem exists_vanTrees_prior_fisher_fin2 :
    ∃ (P₀ : Measure Bool) (_ : IsProbabilityMeasure P₀)
      (Δ : Bool → EuclideanSpace ℝ (Fin 2)),
      AEStronglyMeasurable Δ P₀ ∧
      (∀ ω, ‖Δ ω‖ ≤ 1) ∧
      ∫ ω, Δ ω ∂P₀ = 0 ∧
      0 < 2 / (1 + Real.pi ^ 2) ∧
      ∀ (T : (Fin 8 → Bool) → EuclideanSpace ℝ (Fin 2)) (R_T : ℝ),
        AEStronglyMeasurable T (Measure.pi fun _ : Fin 8 ↦ P₀) →
        (∀ z, ‖T z‖ ≤ R_T) →
        2 / (1 + Real.pi ^ 2) ≤
          ∫ s, (∫ z,
              ‖T z - ∑ j : Fin 2, s j • EuclideanSpace.basisFun (Fin 2) ℝ j‖ ^ 2
            ∂Measure.pi (fun _ : Fin 8 ↦
              linearTiltMeasure P₀ Δ
                ((√(8 : ℝ))⁻¹ • ∑ j : Fin 2, s j • EuclideanSpace.basisFun (Fin 2) ℝ j)))
          ∂Measure.pi (fun _ : Fin 2 ↦ cosSqPriorMeasure 1) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let P₀ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hP₀_prob : IsProbabilityMeasure P₀ := by
    refine ⟨?_⟩
    rw [show P₀ = (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false from rfl]
    simp only [add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two
  let Δ : Bool → EuclideanSpace ℝ (Fin 2) := fun ω ↦ if ω then b 0 else -b 0
  have hΔ_meas : AEStronglyMeasurable Δ P₀ :=
    (stronglyMeasurable_const.ite (MeasurableSet.of_discrete)
      stronglyMeasurable_const).aestronglyMeasurable
  have hΔ_bdd : ∀ ω, ‖Δ ω‖ ≤ 1 := by
    intro ω
    cases ω <;> simp [Δ, b.norm_eq_one]
  have hΔ_zero : ∫ ω, Δ ω ∂P₀ = 0 := by
    have hint1 : Integrable Δ ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) :=
      (Integrable.of_finite : Integrable Δ (Measure.dirac true)).smul_measure (by simp)
    have hint2 : Integrable Δ ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
      (Integrable.of_finite : Integrable Δ (Measure.dirac false)).smul_measure (by simp)
    rw [show P₀ = (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false from rfl,
      integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [Δ, ENNReal.toReal_inv]
  have hpos : 0 < 2 / (1 + Real.pi ^ 2) := by positivity
  refine ⟨P₀, hP₀_prob, Δ, hΔ_meas, hΔ_bdd, hΔ_zero, hpos, ?_⟩
  intro T R_T hT_meas hT_bdd
  have hε : 1 * (√(2 : ℝ) * 1 / √(8 : ℝ)) ≤ 1 / 2 := by
    rw [one_mul, mul_one]
    have hsq : (√(2 : ℝ) / √(8 : ℝ)) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    exact nonneg_le_nonneg_of_sq_le_sq (by norm_num) (by linarith)
  have hvt := van_trees_product_linearTilt (P₀ := P₀) b hΔ_meas hΔ_bdd hΔ_zero
    (by decide : 1 ≤ 8) zero_lt_one hε hT_meas hT_bdd 0
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (fun m ↦ b m)
  simp only [zero_add, ContinuousLinearMap.id_apply] at hvt
  have hlhs : (∑ m : Fin 2, ⟪b m, b m⟫_ℝ) ^ 2 = 4 := by
    rw [Fin.sum_univ_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      b.norm_eq_one, b.norm_eq_one]
    norm_num
  have hgnorm : ∑ m : Fin 2, ‖b m‖ ^ 2 = 2 := by
    rw [Fin.sum_univ_two, b.norm_eq_one, b.norm_eq_one]
    norm_num
  have hscore_le : ∑ m : Fin 2, ∫ ω, ⟪b m, Δ ω⟫_ℝ ^ 2 ∂P₀ ≤ 1 := by
    rw [Fin.sum_univ_two]
    have h0 : ∀ ω : Bool, ⟪b 0, Δ ω⟫_ℝ ^ 2 = 1 := by
      intro ω
      cases ω <;> simp [Δ, b.norm_eq_one]
    have h1 : ∀ ω : Bool, ⟪b 1, Δ ω⟫_ℝ ^ 2 = 0 := by
      intro ω
      have horth : ⟪b 1, b 0⟫_ℝ = 0 := b.orthonormal.2 (by decide)
      cases ω <;> simp [Δ, horth]
    simp_rw [h0, h1]
    rw [integral_const, integral_const, probReal_univ]
    norm_num
  have heps_eq : √(2 : ℝ) * 1 / √(8 : ℝ) = 1 / 2 := by
    rw [mul_one]
    have h8 : √(8 : ℝ) = 2 * √(2 : ℝ) := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h8]
    have h2ne : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [h2ne]
  norm_num only [Nat.cast_ofNat] at hvt
  rw [hlhs, hgnorm, heps_eq, one_mul] at hvt
  set Risk := ∫ s, (∫ z, ‖T z - ∑ j : Fin 2, s j • b j‖ ^ 2
      ∂Measure.pi (fun _ : Fin 8 ↦
        linearTiltMeasure P₀ Δ ((√(8 : ℝ))⁻¹ • ∑ j : Fin 2, s j • b j)))
    ∂Measure.pi (fun _ : Fin 2 ↦ cosSqPriorMeasure 1)
  have hRisk_nn : 0 ≤ Risk :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hden_le : (1 / (1 - (1 / 2 : ℝ))) * (∑ m : Fin 2, ∫ ω, ⟪b m, Δ ω⟫_ℝ ^ 2 ∂P₀) +
      (Real.pi ^ 2 / 1) * 2 ≤ 2 * (1 + Real.pi ^ 2) := by
    nlinarith [Real.pi_pos]
  have hprod : 4 ≤ Risk * (2 * (1 + Real.pi ^ 2)) := by
    have hvt' : 4 ≤ Risk * ((1 / (1 - (1 / 2 : ℝ))) *
        (∑ m : Fin 2, ∫ ω, ⟪b m, Δ ω⟫_ℝ ^ 2 ∂P₀) + (Real.pi ^ 2 / 1) * 2) := by
      simpa only [one_pow] using hvt
    exact hvt'.trans (mul_le_mul_of_nonneg_left hden_le hRisk_nn)
  have hden_pos : 0 < 1 + Real.pi ^ 2 := by positivity
  rw [div_le_iff₀ hden_pos]
  linarith

end Witness

end InformationTheory

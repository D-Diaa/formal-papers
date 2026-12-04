module

public import PaperLib.Probability.SingularSPDE.DyadicExtrapolation
public import PaperLib.Probability.SingularSPDE.RegularityStructure

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Proof of Hairer's Distributional Reconstruction Theorem ($\gamma > 0$) (under standard Lean
axioms)

This module proves `ProbabilityTheory.hairer_distributional_reconstruction_aux`, supplying the
complete, sorry-free, pure-proof under standard Lean axioms of Hairer's distributional
reconstruction theorem for
positive regularity exponent $\gamma > 0$ and arbitrary test-function order $r > -\alpha_0$.

The proof follows the Caravenna–Zambotti multiscale mollifier construction with Lagrange
extrapolation of dyadic approximations:
1. Build continuous dyadic germs $u_n(x) = \Pi_x f(x)(\varphi_{0,x}^{2^{-n}})$ from the refinable
   anisotropic mollifier $(\varrho, \varphi_0)$ of `exists_refinable_mollifier`.
2. Correct the one-step defect $e_n$ via a convergent geometric series to obtain continuous
   functions $g_n$ satisfying the exact refinement identity `stepOp s ϱ n m (g m) = g n`.
3. Form Lagrange-extrapolated functionals $L_n(\psi) = \sum_j c_j \int g_{n+j} \psi$, show Cauchy
   convergence in $\mathcal{D}'(\mathbb{R}^d, \mathbb{R})$ using the order-$r$ Taylor bound
   `abs_diffOpTF_le`, and obtain the limit distribution $\mathcal{R}$.
4. Prove the uniform compact reconstruction bound for $\mathcal{R}$ using
   `abs_diffOpTF_anisoScale_le` and prove uniqueness for $\gamma > 0$ via shrinking mollifiers.

## Main declarations

* `ProbabilityTheory.hairer_distributional_reconstruction_aux`: complete existence and uniqueness
  proof of Hairer's distributional reconstruction theorem for $\gamma > 0$.
-/

@[expose] public section

open Finset MeasureTheory TopologicalSpace ContinuousLinearMap Filter
open scoped Distributions Topology Convolution

namespace ProbabilityTheory

section MainProof

/-- Auxiliary (under standard Lean axioms) formulation of Hairer's distributional reconstruction
theorem ($\gamma > 0$),
parameterized by an arbitrary rescaling operator equal to `anisoScale`. -/
theorem hairer_distributional_reconstruction_aux {d : ℕ} {I : Type*} {T : I → Type*}
    [Finite I] [∀ a, SeminormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)]
    {s : Fin d → ℕ} {deg : I → ℝ} {r : ℕ} {α₀ γ : ℝ}
    {P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))}
    {Γ : (Fin d → ℝ) → (Fin d → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))}
    {f : (Fin d → ℝ) → ∀ a, T a}
    {scaleTF : (Fin d → ℝ) → ∀ {lam : ℝ}, 0 < lam →
      𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) → 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hd : 0 < d) (hs : ∀ i, 0 < s i)
    (hα₀ : ∀ a : I, α₀ ≤ deg a) (hr : -α₀ < (r : ℝ)) (hγ : 0 < γ)
    (hmod :
      (∀ x, Γ x x = ContinuousLinearMap.id ℝ (∀ a, T a)) ∧
      (∀ x y z, (Γ x y).comp (Γ y z) = Γ x z) ∧
      (∀ x y, IsStrictlyLowerTriangular deg (Γ x y)) ∧ (∀ x y τ, P x (Γ x y τ) = P y τ) ∧
      (∀ K : Set (Fin d → ℝ), IsCompact K → ∃ C ≥ (0 : ℝ),
        (∀ x ∈ K, ∀ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 →
          ∀ φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ),
            (tsupport (φ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 1 ∧
              ∀ k ≤ r, ∀ z : Fin d → ℝ,
                ‖iteratedFDeriv ℝ k (φ : (Fin d → ℝ) → ℝ) z‖ ≤ 1) →
            ∀ a (τ : ∀ c, T c), (∀ c, c ≠ a → τ c = 0) →
              |P x τ (scaleTF x hlam φ)| ≤ C * ‖τ a‖ * lam ^ deg a) ∧
        (∀ x ∈ K, ∀ y ∈ K, ∀ a b, deg b < deg a → ∀ (τ : ∀ c, T c), (∀ c, c ≠ a → τ c = 0) →
          ‖Γ x y τ b‖ ≤ C * ‖τ a‖ *
            (∑ i : Fin d, |x i - y i| ^ ((s i : ℝ)⁻¹)) ^ (deg a - deg b))))
    (hf : ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ C ≥ (0 : ℝ),
      (∀ x ∈ K, ∀ a : I, deg a < γ → ‖f x a‖ ≤ C) ∧
      (∀ x ∈ K, ∀ y ∈ K, ∀ b : I, deg b < γ →
        ‖f x b - Γ x y (f y) b‖ ≤
          C * (∑ i : Fin d, |x i - y i| ^ ((s i : ℝ)⁻¹)) ^ (γ - deg b)))
    (htrunc : IsTruncatedAtOn deg Set.univ γ f)
    (hscale : ∀ x {lam : ℝ} (hlam : 0 < lam) φ, scaleTF x hlam φ = anisoScale s x hlam φ) :
    ∃! R : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ),
      ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ C ≥ (0 : ℝ),
        ∀ x ∈ K, ∀ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 →
          ∀ φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ),
            (tsupport (φ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 1 ∧
              ∀ k ≤ r, ∀ z : Fin d → ℝ,
                ‖iteratedFDeriv ℝ k (φ : (Fin d → ℝ) → ℝ) z‖ ≤ 1) →
            |(R - P x (f x)) (scaleTF x hlam φ)| ≤ C * lam ^ γ := by
  classical
  cases nonempty_fintype I
  have _ := hd
  rcases hmod with ⟨_hΓ_id, _hΓ_comp, hΓ_tri, hP_compat, hmod_bdd⟩
  let α : ℝ := min α₀ γ
  have hα_le : ∀ a : I, α ≤ deg a := fun a ↦ (min_le_left α₀ γ).trans (hα₀ a)
  have hα_le_γ : α ≤ γ := min_le_right α₀ γ
  let δ : ℝ := α + (r : ℝ)
  have hδ : 0 < δ := by
    dsimp only [δ, α]
    rcases le_total α₀ γ with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]; linarith [Nat.cast_nonneg (α := ℝ) r]
  -- Step 1: Extract refinable mollifier `(ϱ, φ₀)` and Lagrange weights `c`.
  obtain ⟨ϱ, φ₀, hϱ0, hϱe, hϱ1, hϱs, hφ₀0, _hφ₀e, hφ₀1, hφ₀s, href⟩ :=
    exists_refinable_mollifier hs
  have hϱs1 : tsupport (ϱ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 1 :=
    hϱs.trans (Metric.closedBall_subset_closedBall (by norm_num))
  have hφ₀s1 : tsupport (φ₀ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 1 :=
    hφ₀s.trans (Metric.closedBall_subset_closedBall (by norm_num))
  obtain ⟨Cφ₀, hCφ₀_pos, hφ₀_unit⟩ := exists_pos_smul_unitBall r hφ₀s1
  let M : ℕ := r * Finset.univ.sup s
  have hM : ∀ i : Fin d, r * s i ≤ M := fun i ↦
    Nat.mul_le_mul_left r (Finset.le_sup (f := s) (Finset.mem_univ i))
  obtain ⟨c, hc1, hck⟩ := exists_lagrange_weights M
  let C_c : ℝ := 2 * ∑ j : Fin (M + 1), |c j|
  have hCc0 : 0 ≤ C_c := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  -- Step 2: General model and modelled-distribution bounds on any compact set `K`.
  have hP_sum : ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ C ≥ (0 : ℝ),
      ∀ x ∈ K, ∀ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 →
        ∀ φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ),
          (tsupport (φ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 1 ∧
            ∀ k ≤ r, ∀ z : Fin d → ℝ,
              ‖iteratedFDeriv ℝ k (φ : (Fin d → ℝ) → ℝ) z‖ ≤ 1) →
          ∀ τ : ∀ a, T a,
            |P x τ (anisoScale s x hlam φ)| ≤ C * ∑ a : I, ‖τ a‖ * lam ^ deg a := by
    intro K hK
    obtain ⟨C, hC, hP, _⟩ := hmod_bdd K hK
    refine ⟨C, hC, fun x hx lam hlam hlam1 φ hφ τ ↦ ?_⟩
    have hexp : P x τ (anisoScale s x hlam φ) =
        ∑ a : I, P x (gradedSingle a (τ a)) (anisoScale s x hlam φ) := by
      conv_lhs => rw [← sum_gradedSingle_gradedProj τ, map_sum]
      simp only [FunLike.coe_sum, Finset.sum_apply]; rfl
    rw [hexp, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    have hb := hP x hx lam hlam hlam1 φ hφ a (gradedSingle a (τ a))
      (fun b hb ↦ gradedSingle_apply_of_ne (τ a) hb)
    rw [hscale, gradedSingle_apply_same] at hb
    simpa [mul_assoc] using hb
  have hP_φ₀ : ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ C ≥ (0 : ℝ),
      ∀ x ∈ K, ∀ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 → ∀ τ : ∀ a, T a,
        |P x τ (anisoScale s x hlam φ₀)| ≤ C * ∑ a : I, ‖τ a‖ * lam ^ deg a := by
    intro K hK
    obtain ⟨C, hC, hP⟩ := hP_sum K hK
    refine ⟨Cφ₀ * C, mul_nonneg hCφ₀_pos.le hC, fun x hx lam hlam hlam1 τ ↦ ?_⟩
    have hsmul : φ₀ = Cφ₀ • (Cφ₀⁻¹ • φ₀) := by
      rw [smul_smul, mul_inv_cancel₀ hCφ₀_pos.ne', one_smul]
    have hval : P x τ (anisoScale s x hlam φ₀) =
        Cφ₀ * P x τ (anisoScale s x hlam (Cφ₀⁻¹ • φ₀)) := by
      conv_lhs => rw [hsmul, anisoScale_smul, map_smul, smul_eq_mul]
    rw [hval, abs_mul, abs_of_pos hCφ₀_pos, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hP x hx lam hlam hlam1 (Cφ₀⁻¹ • φ₀) hφ₀_unit τ) hCφ₀_pos.le
  have hdiff_trunc : ∀ y x : Fin d → ℝ, ∀ a : I, γ ≤ deg a →
      (f y - Γ y x (f x)) a = 0 := fun y x a ha ↦ by
    have h1 : f y a = 0 := htrunc y (Set.mem_univ y) a ha
    have h2 : Γ y x (f x) a = 0 :=
      (hΓ_tri y x).apply_eq_zero fun b hab ↦ htrunc x (Set.mem_univ x) b (ha.trans hab)
    simp [Pi.sub_apply, h1, h2]
  -- Uniform bound on `|P x (f x) (anisoScale s x lam φ₀)| ≤ C * lam ^ α`.
  have hPf_bdd : ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ C ≥ (0 : ℝ),
      ∀ x ∈ K, ∀ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 →
        |P x (f x) (anisoScale s x hlam φ₀)| ≤ C * lam ^ α := by
    intro K hK
    obtain ⟨C₁, hC₁, hP⟩ := hP_φ₀ K hK
    obtain ⟨C₂, hC₂, hfb, _⟩ := hf K hK
    refine ⟨C₁ * C₂ * (Fintype.card I : ℝ),
      mul_nonneg (mul_nonneg hC₁ hC₂) (Nat.cast_nonneg _), fun x hx lam hlam hlam1 ↦ ?_⟩
    calc |P x (f x) (anisoScale s x hlam φ₀)|
        ≤ C₁ * ∑ a : I, ‖f x a‖ * lam ^ deg a := hP x hx lam hlam hlam1 (f x)
      _ ≤ C₁ * ∑ _a : I, C₂ * lam ^ α := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) hC₁
          by_cases ha : deg a < γ
          · exact mul_le_mul (hfb x hx a ha)
              (Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (hα_le a))
              (Real.rpow_nonneg hlam.le _) hC₂
          · rw [htrunc x (Set.mem_univ x) a (not_lt.mp ha), norm_zero, zero_mul]
            exact mul_nonneg hC₂ (Real.rpow_nonneg hlam.le _)
      _ = C₁ * C₂ * (Fintype.card I : ℝ) * lam ^ α := by simp [Finset.sum_const]; ring
  -- Raw increment bound `|(P y (f y) - P x (f x)) (anisoScale s y mu φ₀)|`.
  have hPdiff_raw : ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ C ≥ (0 : ℝ),
      ∀ y ∈ K, ∀ x ∈ K, ∀ (mu : ℝ) (hmu : 0 < mu), mu ≤ 1 →
        |(P y (f y) - P x (f x)) (anisoScale s y hmu φ₀)| ≤
          C * ∑ b ∈ Finset.univ.filter (fun b : I ↦ deg b < γ),
            anisoDist s y x ^ (γ - deg b) * mu ^ deg b := by
    intro K hK
    obtain ⟨C₁, hC₁, hP⟩ := hP_φ₀ K hK
    obtain ⟨C₂, hC₂, _, hfi⟩ := hf K hK
    refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun y hy x hx mu hmu hmu1 ↦ ?_⟩
    have hsub : P y (f y) - P x (f x) = P y (f y - Γ y x (f x)) := by
      rw [map_sub, hP_compat]
    rw [hsub]
    calc |P y (f y - Γ y x (f x)) (anisoScale s y hmu φ₀)|
        ≤ C₁ * ∑ b : I, ‖(f y - Γ y x (f x)) b‖ * mu ^ deg b :=
          hP y hy mu hmu hmu1 (f y - Γ y x (f x))
      _ = C₁ * ∑ b ∈ Finset.univ.filter (fun b : I ↦ deg b < γ),
            ‖f y b - Γ y x (f x) b‖ * mu ^ deg b := by
          congr 1
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          split_ifs with hb
          · rfl
          · rw [hdiff_trunc y x b (not_lt.mp hb), norm_zero, zero_mul]
      _ ≤ C₁ * ∑ b ∈ Finset.univ.filter (fun b : I ↦ deg b < γ),
            (C₂ * anisoDist s y x ^ (γ - deg b)) * mu ^ deg b := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b hb ↦ ?_) hC₁
          exact mul_le_mul_of_nonneg_right
            (hfi y hy x hx b (Finset.mem_filter.mp hb).2) (Real.rpow_nonneg hmu.le _)
      _ = C₁ * C₂ * ∑ b ∈ Finset.univ.filter (fun b : I ↦ deg b < γ),
            anisoDist s y x ^ (γ - deg b) * mu ^ deg b := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
  -- Two-scale increment bound when `anisoDist s y x ≤ Md * lam` and `0 < mu ≤ lam ≤ 1`.
  have hPdiff_twoscale : ∀ K : Set (Fin d → ℝ), IsCompact K → ∀ Md : ℝ, 0 ≤ Md →
      ∃ C ≥ (0 : ℝ), ∀ y ∈ K, ∀ x ∈ K, ∀ (lam mu : ℝ) (hlam : 0 < lam) (hmu : 0 < mu),
        mu ≤ lam → lam ≤ 1 → anisoDist s y x ≤ Md * lam →
        |(P y (f y) - P x (f x)) (anisoScale s y hmu φ₀)| ≤
          C * lam ^ γ * (mu / lam) ^ α := by
    intro K hK Md hMd
    obtain ⟨C₀, hC₀, hraw⟩ := hPdiff_raw K hK
    let S := Finset.univ.filter (fun b : I ↦ deg b < γ)
    let C₁ : ℝ := C₀ * ∑ b ∈ S, Md ^ (γ - deg b)
    have hC₁ : 0 ≤ C₁ := mul_nonneg hC₀
      (Finset.sum_nonneg fun b _ ↦ Real.rpow_nonneg hMd _)
    refine ⟨C₁, hC₁, fun y hy x hx lam mu hlam hmu hmu_le hlam1 hdist ↦ ?_⟩
    calc |(P y (f y) - P x (f x)) (anisoScale s y hmu φ₀)|
        ≤ C₀ * ∑ b ∈ S, anisoDist s y x ^ (γ - deg b) * mu ^ deg b :=
          hraw y hy x hx mu hmu (hmu_le.trans hlam1)
      _ ≤ C₀ * ∑ b ∈ S, Md ^ (γ - deg b) * (lam ^ γ * (mu / lam) ^ α) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b hb ↦ ?_) hC₀
          have hbg : deg b < γ := (Finset.mem_filter.mp hb).2
          have hD : anisoDist s y x ^ (γ - deg b) ≤
              Md ^ (γ - deg b) * lam ^ (γ - deg b) := by
            rw [← Real.mul_rpow hMd hlam.le]
            exact Real.rpow_le_rpow (anisoDist_nonneg s y x) hdist (sub_nonneg.mpr hbg.le)
          have hsplit : lam ^ (γ - deg b) * mu ^ deg b = lam ^ γ * (mu / lam) ^ deg b := by
            rw [Real.rpow_sub hlam, Real.div_rpow hmu.le hlam.le]; ring
          have hrat : (mu / lam) ^ deg b ≤ (mu / lam) ^ α :=
            Real.rpow_le_rpow_of_exponent_ge (div_pos hmu hlam)
              ((div_le_one hlam).mpr hmu_le) (hα_le b)
          calc anisoDist s y x ^ (γ - deg b) * mu ^ deg b
              ≤ (Md ^ (γ - deg b) * lam ^ (γ - deg b)) * mu ^ deg b :=
                mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hmu.le _)
            _ = Md ^ (γ - deg b) * (lam ^ γ * (mu / lam) ^ deg b) := by
                rw [mul_assoc, hsplit]
            _ ≤ Md ^ (γ - deg b) * (lam ^ γ * (mu / lam) ^ α) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hrat (Real.rpow_nonneg hlam.le _))
                  (Real.rpow_nonneg hMd _)
      _ = C₁ * lam ^ γ * (mu / lam) ^ α := by
          rw [← Finset.sum_mul]; dsimp only [C₁]; ring
  -- Step 3: Continuous dyadic germs `u n`, one-step error `e n`, exact-refinement `g n`.
  let u : ℕ → (Fin d → ℝ) → ℝ := fun n x ↦
    P x (f x) (anisoScale s x (zpow_pos zero_lt_two (-(n : ℤ))) φ₀)
  have hu_cont : ∀ n : ℕ, Continuous (u n) := fun n ↦ by
    rw [continuous_iff_continuousAt]
    intro x₀
    let K : Set (Fin d → ℝ) := Metric.closedBall x₀ 1
    obtain ⟨C, hC, hraw⟩ := hPdiff_raw K (isCompact_closedBall x₀ 1)
    let mu : ℝ := (2 : ℝ) ^ (-(n : ℤ))
    have hmu : 0 < mu := zpow_pos zero_lt_two _
    have hmu1 : mu ≤ 1 := by
      dsimp only [mu]; rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    let S := Finset.univ.filter (fun b : I ↦ deg b < γ)
    have h1 : Tendsto (fun x : Fin d → ℝ ↦
        (P x (f x) - P x₀ (f x₀)) (anisoScale s x hmu φ₀)) (𝓝 x₀) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun x ↦
          C * ∑ b ∈ S, anisoDist s x x₀ ^ (γ - deg b) * mu ^ deg b) ?_ ?_
      · filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
        rw [Real.norm_eq_abs]
        exact hraw x hx x₀ (Metric.mem_closedBall_self zero_le_one) mu hmu hmu1
      · have hlim : Tendsto (fun x : Fin d → ℝ ↦
            C * ∑ b ∈ S, anisoDist s x x₀ ^ (γ - deg b) * mu ^ deg b) (𝓝 x₀)
            (𝓝 (C * ∑ b ∈ S, (0 : ℝ) ^ (γ - deg b) * mu ^ deg b)) := by
          refine tendsto_const_nhds.mul (tendsto_finsetSum S fun b hb ↦ ?_)
          have hbg : 0 < γ - deg b := sub_pos.mpr (Finset.mem_filter.mp hb).2
          have hd0 : Tendsto (fun x : Fin d → ℝ ↦ anisoDist s x x₀) (𝓝 x₀) (𝓝 0) := by
            simpa [anisoDist_self hs x₀] using (continuous_anisoDist_left s x₀).tendsto x₀
          exact (hd0.rpow_const (Or.inr hbg.le)).mul tendsto_const_nhds
        have hzero : C * ∑ b ∈ S, (0 : ℝ) ^ (γ - deg b) * mu ^ deg b = 0 := by
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b hb ↦ ?_)
          have hne : γ - deg b ≠ 0 := (sub_pos.mpr (Finset.mem_filter.mp hb).2).ne'
          rw [Real.zero_rpow hne, zero_mul]
        rwa [hzero] at hlim
    have h2 : Tendsto (fun x : Fin d → ℝ ↦ P x₀ (f x₀) (anisoScale s x hmu φ₀))
        (𝓝 x₀) (𝓝 (u n x₀)) :=
      (continuous_translatePairing_dyadScale (P x₀ (f x₀)) n φ₀).continuousAt
    have hsum : Tendsto (fun x : Fin d → ℝ ↦
        (P x (f x) - P x₀ (f x₀)) (anisoScale s x hmu φ₀) +
          P x₀ (f x₀) (anisoScale s x hmu φ₀)) (𝓝 x₀) (𝓝 (0 + u n x₀)) :=
      h1.add h2
    rw [zero_add] at hsum
    exact hsum.congr fun x ↦ by simp [u, mu]
  let e : ℕ → (Fin d → ℝ) → ℝ := fun n x ↦
    stepOp s ϱ n (n + 1) (u (n + 1)) x - u n x
  have he_cont : ∀ n : ℕ, Continuous (e n) := fun n ↦
    (continuous_stepOp s ϱ n (n + 1) (hu_cont (n + 1))).sub (hu_cont n)
  have he_eq : ∀ n x, e n x =
      ∫ y, (dScale s (n + 1) ϱ : (Fin d → ℝ) → ℝ) (y - x) *
        (P y (f y) - P x (f x)) (anisoScale s y (zpow_pos zero_lt_two (-((n + 1 : ℕ) : ℤ))) φ₀) :=
    fun n x ↦ by
      dsimp only [e]
      have hL : stepOp s ϱ n (n + 1) (u (n + 1)) x =
          ∫ y, (dScale s (n + 1) ϱ : (Fin d → ℝ) → ℝ) (y - x) * u (n + 1) y := by
        rw [stepOp_one_step, convolution_def]
        simp only [lsmul_apply, smul_eq_mul]
        have hsub := integral_sub_left_eq_self
          (fun y : Fin d → ℝ ↦ (dScale s (n + 1) ϱ : (Fin d → ℝ) → ℝ) (y - x) * u (n + 1) y)
          volume x
        rw [← hsub]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only
        have h1 : x - t - x = -t := by abel
        rw [h1, dyadScale_even hϱe]
      have hR : u n x = ∫ y, (dScale s (n + 1) ϱ : (Fin d → ℝ) → ℝ) (y - x) *
          P x (f x) (anisoScale s y (zpow_pos zero_lt_two (-((n + 1 : ℕ) : ℤ))) φ₀) :=
        apply_refinable_eq_stepOp href (P x (f x)) n x
      have hf_cs : HasCompactSupport (fun y : Fin d → ℝ ↦
          (dScale s (n + 1) ϱ : (Fin d → ℝ) → ℝ) (y - x)) :=
        (dScale s (n + 1) ϱ).hasCompactSupport.comp_homeomorph (Homeomorph.subRight x)
      have hf_cont : Continuous (fun y : Fin d → ℝ ↦
          (dScale s (n + 1) ϱ : (Fin d → ℝ) → ℝ) (y - x)) :=
        (dScale s (n + 1) ϱ).continuous.comp (continuous_id.sub continuous_const)
      have hint1 : Integrable (fun y : Fin d → ℝ ↦
          (dScale s (n + 1) ϱ : (Fin d → ℝ) → ℝ) (y - x) * u (n + 1) y) volume :=
        (hf_cont.mul (hu_cont (n + 1))).integrable_of_hasCompactSupport hf_cs.mul_right
      have hint2 : Integrable (fun y : Fin d → ℝ ↦
          (dScale s (n + 1) ϱ : (Fin d → ℝ) → ℝ) (y - x) *
            P x (f x) (anisoScale s y (zpow_pos zero_lt_two (-((n + 1 : ℕ) : ℤ))) φ₀)) volume :=
        (hf_cont.mul (continuous_translatePairing_dyadScale (P x (f x)) (n + 1)
          φ₀)).integrable_of_hasCompactSupport hf_cs.mul_right
      rw [hL, hR, ← integral_sub hint1 hint2]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [u, sub_apply]; ring
  -- Compact uniform bound on `|e n x| ≤ C_e * (2^{-n})^γ`.
  have he_bdd : ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ C ≥ (0 : ℝ),
      ∀ n : ℕ, ∀ x ∈ K, |e n x| ≤ C * ((2 : ℝ) ^ (-(n : ℤ))) ^ γ := by
    intro K hK
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : Fin d → ℝ)
    let K' : Set (Fin d → ℝ) := Metric.closedBall (0 : Fin d → ℝ) (max R 0 + 1)
    obtain ⟨C, hC, hdiff⟩ := hPdiff_twoscale K' (isCompact_closedBall _ _) (d : ℝ)
      (Nat.cast_nonneg d)
    refine ⟨C, hC, fun n x hx ↦ ?_⟩
    have hxK' : x ∈ K' := by
      have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR hx
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [le_max_left R 0]
    let mu : ℝ := (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))
    have hmu : 0 < mu := zpow_pos zero_lt_two _
    have hmu1 : mu ≤ 1 := by
      dsimp only [mu]; rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hmu_le : mu ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    let w : (Fin d → ℝ) → ℝ := fun y ↦ (dScale s (n + 1) ϱ : (Fin d → ℝ) → ℝ) (y - x)
    have hw0 : ∀ y, 0 ≤ w y := fun y ↦ dyadScale_nonneg hϱ0 (n + 1) (y - x)
    have hw_cs : HasCompactSupport w :=
      (dScale s (n + 1) ϱ).hasCompactSupport.comp_homeomorph (Homeomorph.subRight x)
    have hw_cont : Continuous w :=
      (dScale s (n + 1) ϱ).continuous.comp (continuous_id.sub continuous_const)
    have hw_int : Integrable w volume := hw_cont.integrable_of_hasCompactSupport hw_cs
    have hw1 : ∫ y, w y = 1 := by
      rw [integral_sub_right_eq_self (fun y ↦ (dScale s (n + 1) ϱ : (Fin d → ℝ) → ℝ) y) x,
        integral_dyadScale s (n + 1) ϱ, hϱ1]
    have hcont_diff : Continuous (fun y : Fin d → ℝ ↦
        (P y (f y) - P x (f x)) (anisoScale s y hmu φ₀)) :=
      (hu_cont (n + 1)).sub (continuous_translatePairing_dyadScale (P x (f x)) (n + 1) φ₀)
    have hint : Integrable (fun y ↦ w y *
        (P y (f y) - P x (f x)) (anisoScale s y hmu φ₀)) volume :=
      (hw_cont.mul hcont_diff).integrable_of_hasCompactSupport hw_cs.mul_right
    rw [he_eq n x]
    calc |∫ y, w y * (P y (f y) - P x (f x)) (anisoScale s y hmu φ₀)|
        ≤ ∫ y, |w y * (P y (f y) - P x (f x)) (anisoScale s y hmu φ₀)| :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ y, w y * (C * ((2 : ℝ) ^ (-(n : ℤ))) ^ γ) := by
          refine integral_mono hint.norm (hw_int.mul_const _) fun y ↦ ?_
          by_cases hwy : w y = 0
          · simp [hwy]
          · rw [abs_mul, abs_of_nonneg (hw0 y)]
            refine mul_le_mul_of_nonneg_left ?_ (hw0 y)
            have hcoord : ∀ i : Fin d, |y i - x i| ≤ (1 / 2 : ℝ) * mu ^ s i := fun i ↦ by
              have hts := tsupport_anisoScale_coord 0 hmu hϱs
                (subset_tsupport (dScale s (n + 1) ϱ : (Fin d → ℝ) → ℝ) hwy) i
              simpa [Pi.sub_apply] using hts
            have hyK' : y ∈ K' := by
              have hyx : ‖y - x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
                have hpow : mu ^ s i ≤ 1 := pow_le_one₀ hmu.le hmu1
                rw [Real.norm_eq_abs, Pi.sub_apply]
                linarith [hcoord i]
              have hxR : ‖x‖ ≤ R := by
                simpa [Metric.mem_closedBall, dist_zero_right] using hKR hx
              rw [Metric.mem_closedBall, dist_zero_right]
              calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
                _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
                _ ≤ max R 0 + 1 := by linarith [le_max_left R 0]
            have hdist : anisoDist s y x ≤ (d : ℝ) * mu := by
              have h1 := anisoDist_le_of_coord_le hs le_rfl hmu fun i ↦ by
                have := hcoord i
                nlinarith [pow_nonneg hmu.le (s i)]
              simpa [one_mul] using h1
            have hb := hdiff y hyK' x hxK' mu mu hmu hmu le_rfl hmu1 hdist
            rw [div_self hmu.ne', Real.one_rpow, mul_one] at hb
            exact hb.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hmu.le hmu_le hγ.le) hC)
      _ = C * ((2 : ℝ) ^ (-(n : ℤ))) ^ γ := by rw [integral_mul_const, hw1, one_mul]
  -- Define `g n x := u n x + ∑' k, stepOp s ϱ n (n + k) (e (n + k)) x`.
  let g : ℕ → (Fin d → ℝ) → ℝ := fun n x ↦
    u n x + ∑' k : ℕ, stepOp s ϱ n (n + k) (e (n + k)) x
  have hterm_bdd : ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ C ≥ (0 : ℝ),
      ∀ (n k : ℕ), ∀ x ∈ K,
        |stepOp s ϱ n (n + k) (e (n + k)) x| ≤
          C * ((2 : ℝ) ^ (-(n : ℤ))) ^ γ * ((2 : ℝ) ^ (-(k : ℤ))) ^ γ := by
    intro K hK
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : Fin d → ℝ)
    let K' : Set (Fin d → ℝ) := Metric.closedBall (0 : Fin d → ℝ) (max R 0 + 1)
    obtain ⟨C, hC, heC⟩ := he_bdd K' (isCompact_closedBall _ _)
    refine ⟨C, hC, fun n k x hx ↦ ?_⟩
    have hpow : ((2 : ℝ) ^ (-((n + k : ℕ) : ℤ))) ^ γ =
        ((2 : ℝ) ^ (-(n : ℤ))) ^ γ * ((2 : ℝ) ^ (-(k : ℤ))) ^ γ := by
      rw [← Real.mul_rpow (zpow_nonneg (by norm_num) _) (zpow_nonneg (by norm_num) _),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 2; omega
    rw [mul_assoc, ← hpow]
    refine abs_stepOp_le hs hϱ0 hϱ1 hϱs n (n + k) (he_cont (n + k)) fun y hy ↦ ?_
    have hyK' : y ∈ K' := by
      have h2n1 : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have hyx : ‖y - x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
        have hpow1 : ((2 : ℝ) ^ (-(n : ℤ))) ^ s i ≤ 1 :=
          pow_le_one₀ (zpow_nonneg (by norm_num) _) h2n1
        rw [Real.norm_eq_abs, Pi.sub_apply]
        linarith [hy i]
      have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR hx
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ max R 0 + 1 := by linarith [le_max_left R 0]
    exact heC (n + k) y hyK'
  have hg_cont : ∀ n : ℕ, Continuous (g n) := fun n ↦ by
    rw [continuous_iff_continuousAt]
    intro x₀
    let K : Set (Fin d → ℝ) := Metric.closedBall x₀ 1
    obtain ⟨C, hC, htb⟩ := hterm_bdd K (isCompact_closedBall x₀ 1)
    have hsum : ContinuousOn (fun x ↦ ∑' k : ℕ, stepOp s ϱ n (n + k) (e (n + k)) x) K :=
      continuousOn_tsum (fun k ↦ (continuous_stepOp s ϱ n (n + k) (he_cont (n + k))).continuousOn)
        ((summable_dyadic_rpow hγ).mul_left (C * ((2 : ℝ) ^ (-(n : ℤ))) ^ γ))
        (fun k x hx ↦ by rw [Real.norm_eq_abs]; exact htb n k x hx)
    exact ((hu_cont n).continuousOn.add hsum).continuousAt
      (Metric.closedBall_mem_nhds x₀ zero_lt_one)
  have hg_sub_u : ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ C ≥ (0 : ℝ),
      ∀ n : ℕ, ∀ x ∈ K, |g n x - u n x| ≤ C * ((2 : ℝ) ^ (-(n : ℤ))) ^ γ := by
    intro K hK
    obtain ⟨C, hC, htb⟩ := hterm_bdd K hK
    let Sγ : ℝ := (1 - ((2 : ℝ) ^ γ)⁻¹)⁻¹
    have hSγ0 : 0 ≤ Sγ := inv_nonneg.mpr (sub_nonneg.mpr (inv_two_rpow_lt_one hγ).le)
    refine ⟨C * Sγ, mul_nonneg hC hSγ0, fun n x hx ↦ ?_⟩
    have hsub : g n x - u n x = ∑' k : ℕ, stepOp s ϱ n (n + k) (e (n + k)) x := by
      dsimp only [g]; ring
    rw [hsub]
    have hsumm : Summable (fun k : ℕ ↦
        C * ((2 : ℝ) ^ (-(n : ℤ))) ^ γ * ((2 : ℝ) ^ (-(k : ℤ))) ^ γ) :=
      (summable_dyadic_rpow hγ).mul_left _
    calc |∑' k : ℕ, stepOp s ϱ n (n + k) (e (n + k)) x|
        ≤ ∑' k : ℕ, |stepOp s ϱ n (n + k) (e (n + k)) x| := by
          simp_rw [← Real.norm_eq_abs]
          exact norm_tsum_le_tsum_norm
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
              (fun k ↦ by rw [Real.norm_eq_abs]; exact htb n k x hx) hsumm)
      _ ≤ ∑' k : ℕ, C * ((2 : ℝ) ^ (-(n : ℤ))) ^ γ * ((2 : ℝ) ^ (-(k : ℤ))) ^ γ :=
          Summable.tsum_le_tsum (fun k ↦ htb n k x hx)
            (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ htb n k x hx) hsumm) hsumm
      _ = C * Sγ * ((2 : ℝ) ^ (-(n : ℤ))) ^ γ := by
          rw [tsum_mul_left, tsum_dyadic_rpow_eq hγ]; dsimp only [Sγ]; ring
  have hg_bdd : ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ C ≥ (0 : ℝ),
      ∀ n : ℕ, ∀ x ∈ K, |g n x| ≤ C * ((2 : ℝ) ^ (-(n : ℤ))) ^ α := by
    intro K hK
    obtain ⟨C₁, hC₁, hu1⟩ := hPf_bdd K hK
    obtain ⟨C₂, hC₂, hgu⟩ := hg_sub_u K hK
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun n x hx ↦ ?_⟩
    have h2n : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := zpow_pos zero_lt_two _
    have h2n1 : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hpow : ((2 : ℝ) ^ (-(n : ℤ))) ^ γ ≤ ((2 : ℝ) ^ (-(n : ℤ))) ^ α :=
      Real.rpow_le_rpow_of_exponent_ge h2n h2n1 hα_le_γ
    calc |g n x| = |u n x + (g n x - u n x)| := by ring_nf
      _ ≤ |u n x| + |g n x - u n x| := abs_add_le _ _
      _ ≤ C₁ * ((2 : ℝ) ^ (-(n : ℤ))) ^ α + C₂ * ((2 : ℝ) ^ (-(n : ℤ))) ^ γ :=
          add_le_add (hu1 x hx _ h2n h2n1) (hgu n x hx)
      _ ≤ (C₁ + C₂) * ((2 : ℝ) ^ (-(n : ℤ))) ^ α := by
          rw [add_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow hC₂)
  -- Exact refinement `stepOp s ϱ n m (g m) = g n` for `n ≤ m`.
  have hg_ref_one : ∀ n : ℕ, stepOp s ϱ n (n + 1) (g (n + 1)) = g n := fun n ↦ by
    ext x
    let K : Set (Fin d → ℝ) := Metric.closedBall x 1
    obtain ⟨C, hC, htb⟩ := hterm_bdd K (isCompact_closedBall x 1)
    let S_fun : (Fin d → ℝ) → ℝ := fun y ↦
      ∑' k : ℕ, stepOp s ϱ (n + 1) (n + 1 + k) (e (n + 1 + k)) y
    have hS_cont : Continuous S_fun := by
      have heq : S_fun = fun y ↦ g (n + 1) y - u (n + 1) y := funext fun y ↦ by
        dsimp only [S_fun, g]; ring
      rw [heq]; exact (hg_cont (n + 1)).sub (hu_cont (n + 1))
    have hsplit : stepOp s ϱ n (n + 1) (g (n + 1)) x =
        stepOp s ϱ n (n + 1) (u (n + 1)) x + stepOp s ϱ n (n + 1) S_fun x :=
      stepOp_add s ϱ n (n + 1) (hu_cont (n + 1)) hS_cont x
    have hswap : stepOp s ϱ n (n + 1) S_fun x =
        ∑' k : ℕ, stepOp s ϱ n (n + 1 + k) (e (n + 1 + k)) x := by
      rw [stepOp_one_step, convolution_def]
      simp only [lsmul_apply, smul_eq_mul, S_fun]
      let w : (Fin d → ℝ) → ℝ := (dScale s (n + 1) ϱ : (Fin d → ℝ) → ℝ)
      have hw0 : ∀ t, 0 ≤ w t := dyadScale_nonneg hϱ0 (n + 1)
      have hw1 : ∫ t, w t = 1 := by
        rw [integral_dyadScale s (n + 1) ϱ, hϱ1]
      have hw_int : Integrable w volume :=
        (dScale s (n + 1) ϱ).continuous.integrable_of_hasCompactSupport
          (dScale s (n + 1) ϱ).hasCompactSupport
      let F : ℕ → (Fin d → ℝ) → ℝ := fun k t ↦
        w t * stepOp s ϱ (n + 1) (n + 1 + k) (e (n + 1 + k)) (x - t)
      have hF_int : ∀ k : ℕ, Integrable (F k) volume := fun k ↦
        ((dScale s (n + 1) ϱ).continuous.mul
          ((continuous_stepOp s ϱ (n + 1) (n + 1 + k) (he_cont (n + 1 + k))).comp
            (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          (dScale s (n + 1) ϱ).hasCompactSupport.mul_right
      have hF_norm : ∀ k : ℕ, ∫ t, ‖F k t‖ ≤
          C * ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) ^ γ * ((2 : ℝ) ^ (-(k : ℤ))) ^ γ := fun k ↦ by
        calc ∫ t, ‖F k t‖
            ≤ ∫ t, w t * (C * ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) ^ γ *
                ((2 : ℝ) ^ (-(k : ℤ))) ^ γ) := by
              refine integral_mono (hF_int k).norm (hw_int.mul_const _) fun t ↦ ?_
              by_cases hwt : w t = 0
              · simp [F, hwt]
              · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 t)]
                refine mul_le_mul_of_nonneg_left (htb (n + 1) k (x - t) ?_) (hw0 t)
                have h2n1 : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) ≤ 1 := by
                  rw [zpow_neg, zpow_natCast]
                  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
                have ht : t ∈ Metric.closedBall (0 : Fin d → ℝ) 1 :=
                  Metric.closedBall_subset_closedBall h2n1 <| by
                    simpa [one_mul] using tsupport_anisoScale_closedBall hs
                      (zpow_pos zero_lt_two (-((n + 1 : ℕ) : ℤ))) h2n1 zero_le_one hϱs1
                      (subset_tsupport _ hwt)
                simpa [K, Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left] using ht
          _ = C * ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) ^ γ * ((2 : ℝ) ^ (-(k : ℤ))) ^ γ := by
              rw [integral_mul_const, hw1, one_mul]
      have hF_sum : Summable (fun k : ℕ ↦ ∫ t, ‖F k t‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm
          ((summable_dyadic_rpow hγ).mul_left _)
      have htsum_eq : ∫ t, w t * ∑' k : ℕ, stepOp s ϱ (n + 1) (n + 1 + k) (e (n + 1 + k)) (x - t) =
          ∫ t, ∑' k : ℕ, F k t :=
        integral_congr_ae (ae_of_all _ fun t ↦ (tsum_mul_left).symm)
      rw [htsum_eq, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
      refine tsum_congr fun k ↦ ?_
      have hcomp := congrFun (stepOp_comp s ϱ (Nat.le_succ n) (Nat.le_add_right (n + 1) k)
        (he_cont (n + 1 + k))) x
      rw [stepOp_one_step, convolution_def] at hcomp
      simpa [F, w, lsmul_apply, smul_eq_mul] using hcomp
    rw [hsplit, hswap]
    have hsumm_g : Summable (fun k : ℕ ↦ stepOp s ϱ n (n + k) (e (n + k)) x) :=
      Summable.of_abs (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
        (fun k ↦ htb n k x (Metric.mem_closedBall_self zero_le_one))
        ((summable_dyadic_rpow hγ).mul_left _))
    have hshift := hsumm_g.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, Nat.add_zero, stepOp_self] at hshift
    dsimp only [g]
    have htail : ∑' k : ℕ, stepOp s ϱ n (n + 1 + k) (e (n + 1 + k)) x =
        ∑' k : ℕ, stepOp s ϱ n (n + (k + 1)) (e (n + (k + 1))) x :=
      tsum_congr fun k ↦ by rw [show n + 1 + k = n + (k + 1) by omega]
    rw [htail]
    have hu_split : stepOp s ϱ n (n + 1) (u (n + 1)) x = u n x + e n x := by
      dsimp only [e]; ring
    rw [hu_split, add_assoc, hshift]
  have hg_ref : ∀ n m : ℕ, n ≤ m → stepOp s ϱ n m (g m) = g n := fun n m hnm ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    clear hnm
    induction k with
    | zero => simp
    | succ k ih =>
      have hle1 : n + k ≤ n + (k + 1) := by omega
      rw [← stepOp_comp s ϱ (Nat.le_add_right n k) hle1 (hg_cont (n + (k + 1)))]
      have h1 := hg_ref_one (n + k)
      rw [show n + k + 1 = n + (k + 1) from rfl] at h1
      rw [h1, ih]
  -- Step 4: Lagrange-extrapolated functionals `L n`, Cauchy limit, and distribution `R`.
  let L : ℕ → 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) → ℝ := fun n ψ ↦
    ∑ j : Fin (M + 1), c j * ∫ x, g (n + j.1) x * ψ x
  have hL_add : ∀ n ψ₁ ψ₂, L n (ψ₁ + ψ₂) = L n ψ₁ + L n ψ₂ := fun n ψ₁ ψ₂ ↦ by
    dsimp only [L]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hi1 : Integrable (fun x ↦ g (n + j.1) x * ψ₁ x) volume :=
      ((hg_cont _).mul ψ₁.continuous).integrable_of_hasCompactSupport ψ₁.hasCompactSupport.mul_left
    have hi2 : Integrable (fun x ↦ g (n + j.1) x * ψ₂ x) volume :=
      ((hg_cont _).mul ψ₂.continuous).integrable_of_hasCompactSupport ψ₂.hasCompactSupport.mul_left
    rw [← mul_add, ← integral_add hi1 hi2]
    congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [FunLike.coe_add, Pi.add_apply]; ring
  have hL_smul : ∀ n (a : ℝ) ψ, L n (a • ψ) = a * L n ψ := fun n a ψ ↦ by
    dsimp only [L]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfun : (fun x ↦ g (n + j.1) x * ((a • ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) x)) =
        fun x ↦ a * (g (n + j.1) x * ψ x) := funext fun x ↦ by
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
    rw [hfun, integral_const_mul]; ring
  have hL_step_bdd : ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ C ≥ (0 : ℝ),
      ∀ (ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)),
        tsupport (ψ : (Fin d → ℝ) → ℝ) ⊆ K →
        ∀ B : ℝ, 0 ≤ B → (∀ u, ‖iteratedFDeriv ℝ r (ψ : (Fin d → ℝ) → ℝ) u‖ ≤ B) →
        ∀ n : ℕ, |L (n + 1) ψ - L n ψ| ≤ C * B * (((2 : ℝ) ^ δ)⁻¹) ^ n := by
    intro K hK
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : Fin d → ℝ)
    let R' : ℝ := max R 0 + 1
    let K' : Set (Fin d → ℝ) := Metric.closedBall (0 : Fin d → ℝ) R'
    obtain ⟨Cg, hCg, hgK'⟩ := hg_bdd K' (isCompact_closedBall _ _)
    let V : ℝ := (volume K').toReal
    have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
    let Cshift : ℝ := ((2 : ℝ) ^ (-((M + 1 : ℕ) : ℤ))) ^ α
    have hCshift0 : 0 ≤ Cshift := Real.rpow_nonneg (zpow_nonneg (by norm_num) _) _
    refine ⟨Cg * Cshift * C_c * V,
      mul_nonneg (mul_nonneg (mul_nonneg hCg hCshift0) hCc0) hV0,
      fun ψ hψK B hB0 hB n ↦ ?_⟩
    have hdiff_eq : L (n + 1) ψ - L n ψ = ∫ x, g (n + M + 1) x * diffOpTF s ϱ c n ψ x :=
      diff_extrap_pairing hϱe c g hg_cont hg_ref ψ n
    have hψ_coord : tsupport (ψ : (Fin d → ℝ) → ℝ) ⊆
        {y : Fin d → ℝ | ∀ i, |y i - (0 : Fin d → ℝ) i| ≤ max R 0} := fun y hy i ↦ by
      have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR (hψK hy)
      have hi : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
      simpa using hi.trans (hyR.trans (le_max_left R 0))
    have hsupp_diff : tsupport (diffOpTF s ϱ c n ψ : (Fin d → ℝ) → ℝ) ⊆ K' := by
      refine (tsupport_diffOpTF_coord hs hϱs c n hψ_coord).trans fun x hx ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg (by linarith [le_max_right R 0])).mpr fun i ↦ ?_
      have h2n1 : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have hpow1 : ((2 : ℝ) ^ (-(n : ℤ))) ^ s i ≤ 1 :=
        pow_le_one₀ (zpow_nonneg (by norm_num) _) h2n1
      have hi := hx i
      simp only [Pi.zero_apply, sub_zero] at hi
      rw [Real.norm_eq_abs]
      linarith
    have hstep_pow : ((2 : ℝ) ^ (-((n + M + 1 : ℕ) : ℤ))) ^ α * ((2 : ℝ) ^ (-(n : ℤ))) ^ r =
        Cshift * (((2 : ℝ) ^ δ)⁻¹) ^ n := by
      have h1 : (2 : ℝ) ^ (-((n + M + 1 : ℕ) : ℤ)) =
          (2 : ℝ) ^ (-((M + 1 : ℕ) : ℤ)) * (2 : ℝ) ^ (-(n : ℤ)) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
      dsimp only [Cshift, δ]
      rw [h1, Real.mul_rpow (zpow_nonneg (by norm_num) _) (zpow_nonneg (by norm_num) _),
        mul_assoc, ← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℤ))) r,
        ← Real.rpow_add (zpow_pos zero_lt_two _), dyadic_rpow_eq_geom (α + (r : ℝ)) n]
    rw [hdiff_eq]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K') fun x hx ↦ by
      have h0 : diffOpTF s ϱ c n ψ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp_diff h)
      simp [h0]]
    have hbd := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (C := Cg * Cshift * C_c * B * (((2 : ℝ) ^ δ)⁻¹) ^ n)
      (hs := (isCompact_closedBall (0 : Fin d → ℝ) R').measure_lt_top (μ := volume))
      (f := fun x ↦ g (n + M + 1) x * diffOpTF s ϱ c n ψ x) fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hg1 := hgK' (n + M + 1) x hx
      have hd1 := abs_diffOpTF_le hs hϱ0 hϱ1 hϱs hφ₀1 href hc1 hck hM n hB0 hB x
      calc |g (n + M + 1) x| * |diffOpTF s ϱ c n ψ x|
          ≤ (Cg * ((2 : ℝ) ^ (-((n + M + 1 : ℕ) : ℤ))) ^ α) *
              (C_c * B * ((2 : ℝ) ^ (-(n : ℤ))) ^ r) :=
            mul_le_mul hg1 hd1 (abs_nonneg _)
              (mul_nonneg hCg (Real.rpow_nonneg (zpow_nonneg (by norm_num) _) _))
        _ = Cg * C_c * B * (((2 : ℝ) ^ (-((n + M + 1 : ℕ) : ℤ))) ^ α *
              ((2 : ℝ) ^ (-(n : ℤ))) ^ r) := by ring
        _ = Cg * Cshift * C_c * B * (((2 : ℝ) ^ δ)⁻¹) ^ n := by rw [hstep_pow]; ring
    rw [Real.norm_eq_abs, Measure.real] at hbd
    exact hbd.trans_eq (by dsimp only [V]; ring)
  have hL_cauchy : ∀ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ), CauchySeq (fun n ↦ L n ψ) := fun ψ ↦ by
    obtain ⟨C, hC, hstep⟩ := hL_step_bdd (tsupport (ψ : (Fin d → ℝ) → ℝ))
      ψ.hasCompactSupport.isCompact
    obtain ⟨B, hB⟩ :=
      ((ψ.contDiff.continuous_iteratedFDeriv (m := r)
        (by simp)).norm).bounded_above_of_compact_support
        (ψ.hasCompactSupport.iteratedFDeriv r).norm
    let B' : ℝ := max B 0
    have hB' : ∀ u, ‖iteratedFDeriv ℝ r (ψ : (Fin d → ℝ) → ℝ) u‖ ≤ B' := fun u ↦ by
      have hu := hB u
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hu
      exact hu.trans (le_max_left _ _)
    refine cauchySeq_of_le_geometric (((2 : ℝ) ^ δ)⁻¹) (C * B') (inv_two_rpow_lt_one hδ) fun n ↦ ?_
    rw [dist_comm, Real.dist_eq]
    exact hstep ψ subset_rfl B' (le_max_right _ _) hB' n
  let Rval : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) → ℝ := fun ψ ↦ limUnder atTop (fun n ↦ L n ψ)
  have hL_tendsto : ∀ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ),
      Tendsto (fun n ↦ L n ψ) atTop (𝓝 (Rval ψ)) := fun ψ ↦ by
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (hL_cauchy ψ)
    have heq : Rval ψ = a := ha.limUnder_eq
    rwa [heq]
  have hRval_add : ∀ ψ₁ ψ₂, Rval (ψ₁ + ψ₂) = Rval ψ₁ + Rval ψ₂ := fun ψ₁ ψ₂ ↦
    tendsto_nhds_unique ((hL_tendsto (ψ₁ + ψ₂)).congr fun n ↦ hL_add n ψ₁ ψ₂)
      ((hL_tendsto ψ₁).add (hL_tendsto ψ₂))
  have hRval_smul : ∀ (a : ℝ) ψ, Rval (a • ψ) = a * Rval ψ := fun a ψ ↦
    tendsto_nhds_unique ((hL_tendsto (a • ψ)).congr fun n ↦ hL_smul n a ψ)
      ((hL_tendsto ψ).const_mul a)
  let R_on_K : ∀ (K : Compacts (Fin d → ℝ)), (K : Set (Fin d → ℝ)) ⊆ (⊤ : Opens (Fin d → ℝ)) →
      𝓓_{K}(Fin d → ℝ, ℝ) →L[ℝ] ℝ := fun K hKΩ ↦
    ContDiffMapSupportedIn.mkCLMtoNormedSpace (𝕜 := ℝ)
      (fun ψK ↦ Rval (TestFunction.ofSupportedIn hKΩ ψK))
      (fun ψ₁ ψ₂ ↦ by
        rw [show TestFunction.ofSupportedIn hKΩ (ψ₁ + ψ₂) =
            TestFunction.ofSupportedIn hKΩ ψ₁ + TestFunction.ofSupportedIn hKΩ ψ₂ from
          TestFunction.ext fun _ ↦ rfl]
        exact hRval_add _ _)
      (fun a ψ₁ ↦ by
        rw [show TestFunction.ofSupportedIn hKΩ (a • ψ₁) =
            a • TestFunction.ofSupportedIn hKΩ ψ₁ from TestFunction.ext fun _ ↦ rfl]
        exact hRval_smul a _)
      (by
        obtain ⟨C₁, hC₁, hstep⟩ := hL_step_bdd (K : Set (Fin d → ℝ)) K.isCompact
        obtain ⟨Cg, hCg, hgK⟩ := hg_bdd (K : Set (Fin d → ℝ)) K.isCompact
        let V : ℝ := (volume (K : Set (Fin d → ℝ))).toReal
        have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
        let C₀ : ℝ := (∑ j : Fin (M + 1), |c j| * ((2 : ℝ) ^ (-(j.1 : ℤ))) ^ α) * Cg * V
        have hC₀ : 0 ≤ C₀ := mul_nonneg (mul_nonneg
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _)
            (Real.rpow_nonneg (zpow_nonneg (by norm_num) _) _)) hCg) hV0
        let Sδ : ℝ := (1 - ((2 : ℝ) ^ δ)⁻¹)⁻¹
        have hSδ0 : 0 ≤ Sδ := inv_nonneg.mpr (sub_nonneg.mpr (inv_two_rpow_lt_one hδ).le)
        refine ⟨{0, r}, C₀ + C₁ * Sδ, add_nonneg hC₀ (mul_nonneg hC₁ hSδ0), fun ψK ↦ ?_⟩
        let ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) := TestFunction.ofSupportedIn hKΩ ψK
        let Nsup : ℝ := (({0, r} : Finset ℕ).sup fun i ↦
          N[ℝ]_{K, (⊤ : ℕ∞), i}) ψK
        have hNsup0 : 0 ≤ Nsup := apply_nonneg _ _
        have hB0 : ∀ u, |ψ u| ≤ Nsup := fun u ↦ by
          have h1 : ‖ψK u‖ ≤ N[ℝ]_{K, (⊤ : ℕ∞), 0} ψK :=
            ContDiffMapSupportedIn.norm_apply_le_seminorm ℝ
          have h2 : N[ℝ]_{K, (⊤ : ℕ∞), 0} ψK ≤ Nsup :=
            Seminorm.le_def.mp (Finset.le_sup (f := fun i ↦ N[ℝ]_{K, (⊤ : ℕ∞), i})
              (by simp : (0 : ℕ) ∈ ({0, r} : Finset ℕ))) ψK
          simpa [ψ, Real.norm_eq_abs] using h1.trans h2
        have hBr : ∀ u, ‖iteratedFDeriv ℝ r (ψ : (Fin d → ℝ) → ℝ) u‖ ≤ Nsup := fun u ↦ by
          have h1 : ‖iteratedFDeriv ℝ r (ψK : (Fin d → ℝ) → ℝ) u‖ ≤
              N[ℝ]_{K, (⊤ : ℕ∞), r} ψK :=
            ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ
          have h2 : N[ℝ]_{K, (⊤ : ℕ∞), r} ψK ≤ Nsup :=
            Seminorm.le_def.mp (Finset.le_sup (f := fun i ↦ N[ℝ]_{K, (⊤ : ℕ∞), i})
              (by simp : r ∈ ({0, r} : Finset ℕ))) ψK
          exact h1.trans h2
        have hψK_supp : tsupport (ψ : (Fin d → ℝ) → ℝ) ⊆ (K : Set (Fin d → ℝ)) :=
          ψK.tsupport_subset
        have hL0 : |L 0 ψ| ≤ C₀ * Nsup := by
          dsimp only [L]
          calc |∑ j : Fin (M + 1), c j * ∫ x, g (0 + j.1) x * ψ x|
              ≤ ∑ j : Fin (M + 1), |c j * ∫ x, g (0 + j.1) x * ψ x| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Fin (M + 1),
                  (|c j| * ((2 : ℝ) ^ (-(j.1 : ℤ))) ^ α) * (Cg * V * Nsup) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_mul, zero_add]
                have hint_le : |∫ x, g j.1 x * ψ x| ≤
                    ((2 : ℝ) ^ (-(j.1 : ℤ))) ^ α * (Cg * V * Nsup) := by
                  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (K : Set (Fin d → ℝ)))
                    fun x hx ↦ by
                      have h0 : ψ x = 0 :=
                        image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψK_supp h)
                      simp [h0]]
                  have hbd := MeasureTheory.norm_setIntegral_le_of_norm_le_const
                    (C := Cg * ((2 : ℝ) ^ (-(j.1 : ℤ))) ^ α * Nsup)
                    (hs := K.isCompact.measure_lt_top (μ := volume))
                    (f := fun x ↦ g j.1 x * ψ x) fun x hx ↦ by
                    rw [Real.norm_eq_abs, abs_mul]
                    exact mul_le_mul (hgK j.1 x hx) (hB0 x) (abs_nonneg _)
                      (mul_nonneg hCg (Real.rpow_nonneg (zpow_nonneg (by norm_num) _) _))
                  rw [Real.norm_eq_abs, Measure.real] at hbd
                  exact hbd.trans_eq (by dsimp only [V]; ring)
                exact (mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)).trans_eq (by ring)
            _ = C₀ * Nsup := by rw [← Finset.sum_mul]; dsimp only [C₀]; ring
        have hLn : ∀ N : ℕ, |L N ψ| ≤ (C₀ + C₁ * Sδ) * Nsup := fun N ↦ by
          have htel := telescoping_abs_le (a := fun n ↦ L n ψ) (C := C₁ * Nsup)
            (q := ((2 : ℝ) ^ δ)⁻¹) (mul_nonneg hC₁ hNsup0)
            (inv_nonneg.mpr (Real.rpow_nonneg (by norm_num) _))
            (inv_two_rpow_lt_one hδ) (fun k ↦ hstep ψ hψK_supp Nsup hNsup0 hBr k) N
          calc |L N ψ| = |L 0 ψ + (L N ψ - L 0 ψ)| := by ring_nf
            _ ≤ |L 0 ψ| + |L N ψ - L 0 ψ| := abs_add_le _ _
            _ ≤ C₀ * Nsup + C₁ * Nsup * Sδ := add_le_add hL0 htel
            _ = (C₀ + C₁ * Sδ) * Nsup := by ring
        rw [Real.norm_eq_abs]
        exact le_of_tendsto (hL_tendsto ψ).abs (Eventually.of_forall hLn))
  let R : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ) :=
    TestFunction.limitCLM ℝ Rval R_on_K fun _ _ _ ↦ rfl
  have hR_apply : ∀ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ), R ψ = Rval ψ := fun _ ↦ rfl
  -- Step 5: Reconstruction bound for `R` and uniqueness for `γ > 0`.
  have hR_bdd : ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ C ≥ (0 : ℝ),
      ∀ x ∈ K, ∀ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 →
        ∀ φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ),
          (tsupport (φ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 1 ∧
            ∀ k ≤ r, ∀ z : Fin d → ℝ,
              ‖iteratedFDeriv ℝ k (φ : (Fin d → ℝ) → ℝ) z‖ ≤ 1) →
          |(R - P x (f x)) (scaleTF x hlam φ)| ≤ C * lam ^ γ := by
    intro K hK
    obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall (0 : Fin d → ℝ)
    let K_big : Set (Fin d → ℝ) := Metric.closedBall (0 : Fin d → ℝ) (max R₀ 0 + 3)
    obtain ⟨Cgu, hCgu, hgu_big⟩ := hg_sub_u K_big (isCompact_closedBall _ _)
    obtain ⟨Cdiff, hCdiff, hdiff_big⟩ := hPdiff_twoscale K_big (isCompact_closedBall _ _)
      (2 * (d : ℝ)) (by positivity)
    let Ch : ℝ := Cgu + Cdiff
    have hCh0 : 0 ≤ Ch := add_nonneg hCgu hCdiff
    let V₁ : ℝ := (volume (Metric.closedBall (0 : Fin d → ℝ) 1)).toReal
    have hV₁0 : 0 ≤ V₁ := ENNReal.toReal_nonneg
    let Cmax : ℝ := max 1 (((2 : ℝ) ^ (-((M + 1 : ℕ) : ℤ))) ^ α)
    have hCmax0 : 0 ≤ Cmax := le_trans zero_le_one (le_max_left _ _)
    let Cinit : ℝ := (∑ j : Fin (M + 1), |c j|) * Ch * Cmax * V₁
    have hCinit0 : 0 ≤ Cinit := mul_nonneg (mul_nonneg (mul_nonneg
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hCh0) hCmax0) hV₁0
    let Cshift : ℝ := ((2 : ℝ) ^ (-((M + 1 : ℕ) : ℤ))) ^ α
    have hCshift0 : 0 ≤ Cshift := Real.rpow_nonneg (zpow_nonneg (by norm_num) _) _
    let Cstep : ℝ := Ch * Cshift * C_c * (4 : ℝ) ^ d
    have hCstep0 : 0 ≤ Cstep := mul_nonneg (mul_nonneg (mul_nonneg hCh0 hCshift0) hCc0)
      (pow_nonneg (by norm_num) d)
    let Sδ : ℝ := (1 - ((2 : ℝ) ^ δ)⁻¹)⁻¹
    have hSδ0 : 0 ≤ Sδ := inv_nonneg.mpr (sub_nonneg.mpr (inv_two_rpow_lt_one hδ).le)
    refine ⟨Cinit + Cstep * Sδ, add_nonneg hCinit0 (mul_nonneg hCstep0 hSδ0),
      fun z hz lam hlam hlam1 φ hφ ↦ ?_⟩
    rw [hscale]
    let ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) := anisoScale s z hlam φ
    have hzK_big : z ∈ K_big := by
      have hzR : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR₀ hz
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [le_max_left R₀ 0]
    let n₀ : ℕ := Nat.find (exists_dyadic_le hlam)
    have hn₀_le : (2 : ℝ) ^ (-(n₀ : ℤ)) ≤ lam := Nat.find_spec (exists_dyadic_le hlam)
    have hn₀_gt : lam / 2 < (2 : ℝ) ^ (-(n₀ : ℤ)) := by
      cases hn₀ : n₀ with
      | zero =>
        simp only [Nat.cast_zero, neg_zero, zpow_zero]
        linarith
      | succ m =>
        have hlt : m < n₀ := by omega
        have hgt : lam < (2 : ℝ) ^ (-(m : ℤ)) :=
          not_le.mp (Nat.find_min (exists_dyadic_le hlam) hlt)
        have h2 : (2 : ℝ) ^ (-(m : ℤ)) = 2 * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
          rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
            zpow_neg_one]
          ring
        linarith
    let v : ℕ → (Fin d → ℝ) → ℝ := fun m x ↦
      P z (f z) (anisoScale s x (zpow_pos zero_lt_two (-(m : ℤ))) φ₀)
    have hv_cont : ∀ m : ℕ, Continuous (v m) := fun m ↦
      continuous_translatePairing_dyadScale (P z (f z)) m φ₀
    have hv_ref : ∀ n m : ℕ, n ≤ m → stepOp s ϱ n m (v m) = v n := fun n m hnm ↦
      stepOp_translatePairing_refinable hϱe href (P z (f z)) hnm
    let B : ℕ → ℝ := fun n ↦ ∑ j : Fin (M + 1), c j * ∫ x, v (n + j.1) x * ψ x
    have hB_eq : ∀ n : ℕ, B n =
        ∑ j : Fin (M + 1), c j * P z (f z) (convTF (dScale s (n + j.1) φ₀) ψ) := fun n ↦ by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [apply_convTF_dyadScale]
      congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    have hB_tendsto : Tendsto B atTop (𝓝 (P z (f z) ψ)) := by
      have hterm : ∀ j : Fin (M + 1),
          Tendsto (fun n ↦ c j * P z (f z) (convTF (dScale s (n + j.1) φ₀) ψ))
            atTop (𝓝 (c j * P z (f z) ψ)) := fun j ↦ by
        refine tendsto_const_nhds.mul ((P z (f z)).continuous.continuousAt.tendsto.comp ?_)
        refine tendsto_convTF_of_shrinking (δ := fun n ↦ (2 : ℝ) ^ (-((n + j.1 : ℕ) : ℤ)))
          (fun n ↦ dyadScale_nonneg hφ₀0 (n + j.1))
          (fun n ↦ by rw [integral_dyadScale, hφ₀1])
          (fun n ↦ by
            have hsub := tsupport_anisoScale_closedBall hs
              (zpow_pos zero_lt_two (-((n + j.1 : ℕ) : ℤ)))
              (by rw [zpow_neg, zpow_natCast]
                  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
              zero_le_one hφ₀s1
            rw [one_mul] at hsub
            exact hsub)
          (fun n ↦ by rw [zpow_neg, zpow_natCast]
                      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) ?_ ψ
        have hlim : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + j.1)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (tendsto_add_atTop_nat j.1)
        exact hlim.congr fun n ↦ by rw [zpow_neg, zpow_natCast, inv_pow]
      have hsum := tendsto_finsetSum Finset.univ fun j _ ↦ hterm j
      rw [← Finset.sum_mul, hc1, one_mul] at hsum
      exact hsum.congr fun n ↦ (hB_eq n).symm
    let a_box : Fin d → ℝ := fun i ↦ z i - 2 * lam ^ s i
    let b_box : Fin d → ℝ := fun i ↦ z i + 2 * lam ^ s i
    let box : Set (Fin d → ℝ) := Set.Icc a_box b_box
    have hab_box : a_box ≤ b_box := fun i ↦ by
      dsimp only [a_box, b_box]; linarith [pow_nonneg hlam.le (s i)]
    have hbox_mem : ∀ x : Fin d → ℝ, x ∈ box ↔ ∀ i, |x i - z i| ≤ 2 * lam ^ s i := fun x ↦ by
      simp only [box, Set.mem_Icc, Pi.le_def, a_box, b_box, abs_sub_le_iff]
      constructor
      · intro ⟨h1, h2⟩ i; exact ⟨by linarith [h2 i], by linarith [h1 i]⟩
      · intro h; exact ⟨fun i ↦ by linarith [(h i).2], fun i ↦ by linarith [(h i).1]⟩
    have hbox_Kbig : ∀ x ∈ box, x ∈ K_big := fun x hx ↦ by
      have hx' := (hbox_mem x).mp hx
      have hxz : ‖x - z‖ ≤ 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
        rw [Real.norm_eq_abs, Pi.sub_apply]
        have hpow1 : lam ^ s i ≤ 1 := pow_le_one₀ hlam.le hlam1
        linarith [hx' i]
      have hzR : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR₀ hz
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖x‖ = ‖(x - z) + z‖ := by abel_nf
        _ ≤ ‖x - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ max R₀ 0 + 3 := by linarith [le_max_left R₀ 0]
    have hbox_dist : ∀ x ∈ box, anisoDist s x z ≤ (2 * (d : ℝ)) * lam := fun x hx ↦
      anisoDist_le_of_coord_le hs (by norm_num : (1 : ℝ) ≤ 2) hlam ((hbox_mem x).mp hx)
    have hbox_vol : (volume box).toReal = (4 : ℝ) ^ d * lam ^ (∑ i : Fin d, s i) := by
      rw [Real.volume_Icc_pi_toReal hab_box]
      have hterm : ∀ i : Fin d, b_box i - a_box i = 4 * lam ^ s i := fun i ↦ by
        dsimp only [a_box, b_box]; ring
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum]
    let hz_fun : ℕ → (Fin d → ℝ) → ℝ := fun m x ↦ g m x - v m x
    have hhz_cont : ∀ m : ℕ, Continuous (hz_fun m) := fun m ↦ (hg_cont m).sub (hv_cont m)
    have hhz_ref : ∀ n m : ℕ, n ≤ m → stepOp s ϱ n m (hz_fun m) = hz_fun n := fun n m hnm ↦ by
      ext x
      rw [stepOp_sub s ϱ n m (hg_cont m) (hv_cont m) x, hg_ref n m hnm, hv_ref n m hnm]
    have hhz_bdd : ∀ m : ℕ, n₀ ≤ m → ∀ x ∈ box,
        |hz_fun m x| ≤ Ch * lam ^ γ * ((2 : ℝ) ^ (-(m : ℤ)) / lam) ^ α := fun m hm x hx ↦ by
      let mu : ℝ := (2 : ℝ) ^ (-(m : ℤ))
      have hmu : 0 < mu := zpow_pos zero_lt_two _
      have hmu_le : mu ≤ lam :=
        (zpow_le_zpow_right₀ (by norm_num) (by omega : -(m : ℤ) ≤ -(n₀ : ℤ))).trans hn₀_le
      have h1 : |g m x - u m x| ≤ Cgu * lam ^ γ * (mu / lam) ^ α := by
        have hbase := hgu_big m x (hbox_Kbig x hx)
        have hmu_eq : mu ^ γ = lam ^ γ * (mu / lam) ^ γ := by
          rw [Real.div_rpow hmu.le hlam.le]
          field_simp [(Real.rpow_pos_of_pos hlam γ).ne']
        have hrat : (mu / lam) ^ γ ≤ (mu / lam) ^ α :=
          Real.rpow_le_rpow_of_exponent_ge (div_pos hmu hlam)
            ((div_le_one hlam).mpr hmu_le) hα_le_γ
        calc |g m x - u m x| ≤ Cgu * mu ^ γ := hbase
          _ = Cgu * (lam ^ γ * (mu / lam) ^ γ) := by rw [hmu_eq]
          _ ≤ Cgu * (lam ^ γ * (mu / lam) ^ α) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hrat (Real.rpow_nonneg hlam.le _)) hCgu
          _ = Cgu * lam ^ γ * (mu / lam) ^ α := by ring
      have h2 : |u m x - v m x| ≤ Cdiff * lam ^ γ * (mu / lam) ^ α :=
        hdiff_big x (hbox_Kbig x hx) z hzK_big lam mu hlam hmu hmu_le hlam1 (hbox_dist x hx)
      calc |hz_fun m x| = |(g m x - u m x) + (u m x - v m x)| := by dsimp only [hz_fun]; ring_nf
        _ ≤ |g m x - u m x| + |u m x - v m x| := abs_add_le _ _
        _ ≤ Cgu * lam ^ γ * (mu / lam) ^ α + Cdiff * lam ^ γ * (mu / lam) ^ α := add_le_add h1 h2
        _ = Ch * lam ^ γ * (mu / lam) ^ α := by dsimp only [Ch]; ring
    have hψ_coord : tsupport (ψ : (Fin d → ℝ) → ℝ) ⊆
        {y : Fin d → ℝ | ∀ i, |y i - z i| ≤ lam ^ s i} := fun y hy i ↦ by
      simpa using tsupport_anisoScale_coord z hlam hφ.1 hy i
    have hψ_L1 : ∫ x, |(ψ : (Fin d → ℝ) → ℝ) x| ≤ V₁ := by
      rw [integral_abs_anisoScale]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall 0 1)
        fun w hw ↦ by
          have h0 : φ w = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hw (hφ.1 h)
          simp [h0]]
      have hbd := MeasureTheory.norm_setIntegral_le_of_norm_le_const (C := (1 : ℝ))
        (hs := (isCompact_closedBall (0 : Fin d → ℝ) 1).measure_lt_top (μ := volume))
        (f := fun w ↦ |(φ : (Fin d → ℝ) → ℝ) w|) fun w _ ↦ by
        have h0 := hφ.2 0 (Nat.zero_le r) w
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
      have hnn : 0 ≤ ∫ w in Metric.closedBall (0 : Fin d → ℝ) 1, |(φ : (Fin d → ℝ) → ℝ) w| :=
        setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ abs_nonneg _
      rwa [Real.norm_eq_abs, abs_of_nonneg hnn, one_mul, Measure.real] at hbd
    have hLB_split : ∀ m : ℕ,
        ∑ j : Fin (M + 1), c j * ∫ x, hz_fun (m + j.1) x * ψ x = L m ψ - B m := fun m ↦ by
      dsimp only [L, B]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hi1 : Integrable (fun x ↦ g (m + j.1) x * ψ x) volume :=
        ((hg_cont _).mul ψ.continuous).integrable_of_hasCompactSupport
          ψ.hasCompactSupport.mul_left
      have hi2 : Integrable (fun x ↦ v (m + j.1) x * ψ x) volume :=
        ((hv_cont _).mul ψ.continuous).integrable_of_hasCompactSupport
          ψ.hasCompactSupport.mul_left
      rw [← mul_sub, ← integral_sub hi1 hi2]
      congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [hz_fun]; ring
    -- Initial term `|L n₀ ψ - B n₀| ≤ Cinit * lam ^ γ`.
    have hinit : |L n₀ ψ - B n₀| ≤ Cinit * lam ^ γ := by
      rw [← hLB_split n₀]
      calc |∑ j : Fin (M + 1), c j * ∫ x, hz_fun (n₀ + j.1) x * ψ x|
          ≤ ∑ j : Fin (M + 1), |c j * ∫ x, hz_fun (n₀ + j.1) x * ψ x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin (M + 1), |c j| * (Ch * Cmax * lam ^ γ * V₁) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hrat_lo : (2 : ℝ) ^ (-((M + 1 : ℕ) : ℤ)) ≤
                (2 : ℝ) ^ (-((n₀ + j.1 : ℕ) : ℤ)) / lam := by
              have h1 : (2 : ℝ) ^ (-((n₀ + j.1 : ℕ) : ℤ)) =
                  (2 : ℝ) ^ (-(j.1 : ℤ)) * (2 : ℝ) ^ (-(n₀ : ℤ)) := by
                rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
              have h2 : (2 : ℝ) ^ (-((M + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(j.1 : ℤ)) / 2 := by
                have hj : (2 : ℝ) ^ (-(j.1 : ℤ)) / 2 =
                    (2 : ℝ) ^ (-((j.1 + 1 : ℕ) : ℤ)) := by
                  rw [div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
                    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                  congr 1; omega
                rw [hj]
                exact zpow_le_zpow_right₀ (by norm_num) (by omega)
              have h3 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(n₀ : ℤ)) / lam :=
                (le_div_iff₀ hlam).mpr (by linarith)
              calc (2 : ℝ) ^ (-((M + 1 : ℕ) : ℤ))
                  ≤ (2 : ℝ) ^ (-(j.1 : ℤ)) * (1 / 2 : ℝ) := by linarith
                _ ≤ (2 : ℝ) ^ (-(j.1 : ℤ)) * ((2 : ℝ) ^ (-(n₀ : ℤ)) / lam) :=
                    mul_le_mul_of_nonneg_left h3 (zpow_nonneg (by norm_num) _)
                _ = (2 : ℝ) ^ (-((n₀ + j.1 : ℕ) : ℤ)) / lam := by rw [h1]; ring
            have hrat_hi : (2 : ℝ) ^ (-((n₀ + j.1 : ℕ) : ℤ)) / lam ≤ 1 :=
              (div_le_one hlam).mpr ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans hn₀_le)
            have hrat_pow : ((2 : ℝ) ^ (-((n₀ + j.1 : ℕ) : ℤ)) / lam) ^ α ≤ Cmax := by
              rcases le_or_gt 0 α with hα0 | hα0
              · exact (Real.rpow_le_one (div_nonneg (zpow_nonneg (by norm_num) _) hlam.le)
                  hrat_hi hα0).trans (le_max_left _ _)
              · exact (Real.rpow_le_rpow_of_nonpos (zpow_pos zero_lt_two _) hrat_lo
                  hα0.le).trans (le_max_right _ _)
            have hint1 : Integrable (fun x ↦ hz_fun (n₀ + j.1) x * ψ x) volume :=
              ((hhz_cont _).mul ψ.continuous).integrable_of_hasCompactSupport
                ψ.hasCompactSupport.mul_left
            have hint2 : Integrable (fun x ↦ |(ψ : (Fin d → ℝ) → ℝ) x|) volume :=
              ψ.continuous.norm.integrable_of_hasCompactSupport ψ.hasCompactSupport.norm
            calc |∫ x, hz_fun (n₀ + j.1) x * ψ x|
                ≤ ∫ x, |hz_fun (n₀ + j.1) x * ψ x| := MeasureTheory.abs_integral_le_integral_abs
              _ ≤ ∫ x, (Ch * Cmax * lam ^ γ) * |(ψ : (Fin d → ℝ) → ℝ) x| := by
                  refine integral_mono hint1.norm (hint2.const_mul _) fun x ↦ ?_
                  by_cases hψx : ψ x = 0
                  · simp [hψx]
                  · rw [abs_mul]
                    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                    have hx_box : x ∈ box := (hbox_mem x).mpr fun i ↦ by
                      have hi := hψ_coord (subset_tsupport _ hψx) i
                      linarith [pow_nonneg hlam.le (s i)]
                    have hhb := hhz_bdd (n₀ + j.1) (Nat.le_add_right _ _) x hx_box
                    exact hhb.trans (by
                      calc Ch * lam ^ γ * ((2 : ℝ) ^ (-((n₀ + j.1 : ℕ) : ℤ)) / lam) ^ α
                          ≤ Ch * lam ^ γ * Cmax := mul_le_mul_of_nonneg_left hrat_pow
                            (mul_nonneg hCh0 (Real.rpow_nonneg hlam.le _))
                        _ = Ch * Cmax * lam ^ γ := by ring)
              _ = Ch * Cmax * lam ^ γ * ∫ x, |(ψ : (Fin d → ℝ) → ℝ) x| := integral_const_mul _ _
              _ ≤ Ch * Cmax * lam ^ γ * V₁ := mul_le_mul_of_nonneg_left hψ_L1
                  (mul_nonneg (mul_nonneg hCh0 hCmax0) (Real.rpow_nonneg hlam.le _))
        _ = Cinit * lam ^ γ := by rw [← Finset.sum_mul]; dsimp only [Cinit]; ring
    -- Tail step `n = n₀ + k`.
    have hstep_tail : ∀ k : ℕ,
        |(L (n₀ + k + 1) ψ - B (n₀ + k + 1)) - (L (n₀ + k) ψ - B (n₀ + k))| ≤
          Cstep * lam ^ γ * (((2 : ℝ) ^ δ)⁻¹) ^ k := fun k ↦ by
      let n : ℕ := n₀ + k
      have hdiff_eq : (L (n + 1) ψ - B (n + 1)) - (L n ψ - B n) =
          ∫ x, hz_fun (n + M + 1) x * diffOpTF s ϱ c n ψ x := by
        have h := diff_extrap_pairing hϱe c hz_fun hhz_cont hhz_ref ψ n
        rw [hLB_split (n + 1), hLB_split n] at h
        exact h
      have hn_le : (2 : ℝ) ^ (-(n : ℤ)) ≤ lam :=
        (zpow_le_zpow_right₀ (by norm_num) (by omega : -(n : ℤ) ≤ -(n₀ : ℤ))).trans hn₀_le
      have hsupp_box : tsupport (diffOpTF s ϱ c n ψ : (Fin d → ℝ) → ℝ) ⊆ box := by
        refine (tsupport_diffOpTF_coord hs hϱs c n hψ_coord).trans fun x hx ↦
          (hbox_mem x).mpr fun i ↦ ?_
        have hpow : ((2 : ℝ) ^ (-(n : ℤ))) ^ s i ≤ lam ^ s i :=
          pow_le_pow_left₀ (zpow_nonneg (by norm_num) _) hn_le (s i)
        linarith [hx i, pow_nonneg hlam.le (s i)]
      rw [hdiff_eq]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := box) fun x hx ↦ by
        have h0 : diffOpTF s ϱ c n ψ x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp_box h)
        simp [h0]]
      have hratio_le : (2 : ℝ) ^ (-(n : ℤ)) / lam ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
        have h1 : (2 : ℝ) ^ (-(n : ℤ)) = (2 : ℝ) ^ (-(n₀ : ℤ)) * (2 : ℝ) ^ (-(k : ℤ)) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
        rw [h1, mul_div_right_comm]
        calc (2 : ℝ) ^ (-(n₀ : ℤ)) / lam * (2 : ℝ) ^ (-(k : ℤ))
            ≤ 1 * (2 : ℝ) ^ (-(k : ℤ)) :=
              mul_le_mul_of_nonneg_right ((div_le_one hlam).mpr hn₀_le)
                (zpow_nonneg (by norm_num) _)
          _ = (2 : ℝ) ^ (-(k : ℤ)) := one_mul _
      have hbd := MeasureTheory.norm_setIntegral_le_of_norm_le_const
        (C := Ch * Cshift * C_c * lam ^ γ * lam ^ (-(∑ i : Fin d, s i : ℤ)) *
          (((2 : ℝ) ^ δ)⁻¹) ^ k)
        (hs := isCompact_Icc.measure_lt_top (μ := volume))
        (f := fun x ↦ hz_fun (n + M + 1) x * diffOpTF s ϱ c n ψ x) fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hh1 := hhz_bdd (n + M + 1) (by omega) x hx
        have hd1 : |diffOpTF s ϱ c n ψ x| ≤
            C_c * lam ^ (-(∑ i : Fin d, s i : ℤ)) * ((2 : ℝ) ^ (-(n : ℤ)) / lam) ^ r :=
          abs_diffOpTF_anisoScale_le hs hϱ0 hϱ1 hϱs hφ₀1 href hc1 hck hM n
            (z := z) hlam hn_le (hφ.2 r le_rfl) x
        have hshift_eq : ((2 : ℝ) ^ (-((n + M + 1 : ℕ) : ℤ)) / lam) ^ α =
            Cshift * ((2 : ℝ) ^ (-(n : ℤ)) / lam) ^ α := by
          have h1 : (2 : ℝ) ^ (-((n + M + 1 : ℕ) : ℤ)) / lam =
              (2 : ℝ) ^ (-((M + 1 : ℕ) : ℤ)) * ((2 : ℝ) ^ (-(n : ℤ)) / lam) := by
            have h2 : (2 : ℝ) ^ (-((n + M + 1 : ℕ) : ℤ)) =
                (2 : ℝ) ^ (-((M + 1 : ℕ) : ℤ)) * (2 : ℝ) ^ (-(n : ℤ)) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
            rw [h2]; ring
          rw [h1, Real.mul_rpow (zpow_nonneg (by norm_num) _)
            (div_nonneg (zpow_nonneg (by norm_num) _) hlam.le)]
        have hcomb : ((2 : ℝ) ^ (-(n : ℤ)) / lam) ^ α * ((2 : ℝ) ^ (-(n : ℤ)) / lam) ^ r ≤
            (((2 : ℝ) ^ δ)⁻¹) ^ k := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℤ)) / lam) r,
            ← Real.rpow_add (div_pos (zpow_pos zero_lt_two _) hlam),
            ← dyadic_rpow_eq_geom δ k]
          exact Real.rpow_le_rpow (div_nonneg (zpow_nonneg (by norm_num) _) hlam.le)
            hratio_le hδ.le
        rw [hshift_eq] at hh1
        calc |hz_fun (n + M + 1) x| * |diffOpTF s ϱ c n ψ x|
            ≤ (Ch * lam ^ γ * (Cshift * ((2 : ℝ) ^ (-(n : ℤ)) / lam) ^ α)) *
                (C_c * lam ^ (-(∑ i : Fin d, s i : ℤ)) * ((2 : ℝ) ^ (-(n : ℤ)) / lam) ^ r) :=
              mul_le_mul hh1 hd1 (abs_nonneg _)
                (mul_nonneg (mul_nonneg hCh0 (Real.rpow_nonneg hlam.le _))
                  (mul_nonneg hCshift0
                    (Real.rpow_nonneg (div_nonneg (zpow_nonneg (by norm_num) _) hlam.le) _)))
          _ = (Ch * Cshift * C_c * lam ^ γ * lam ^ (-(∑ i : Fin d, s i : ℤ))) *
                (((2 : ℝ) ^ (-(n : ℤ)) / lam) ^ α * ((2 : ℝ) ^ (-(n : ℤ)) / lam) ^ r) := by ring
          _ ≤ (Ch * Cshift * C_c * lam ^ γ * lam ^ (-(∑ i : Fin d, s i : ℤ))) *
                (((2 : ℝ) ^ δ)⁻¹) ^ k :=
              mul_le_mul_of_nonneg_left hcomb
                (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCh0 hCshift0) hCc0)
                  (Real.rpow_nonneg hlam.le _)) (zpow_nonneg hlam.le _))
      rw [Real.norm_eq_abs, Measure.real, hbox_vol] at hbd
      have hcancel : lam ^ (-(∑ i : Fin d, s i : ℤ)) * lam ^ (∑ i : Fin d, s i) = 1 := by
        rw [← Nat.cast_sum, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hlam _).ne']
      calc |∫ x in box, hz_fun (n + M + 1) x * diffOpTF s ϱ c n ψ x|
          ≤ Ch * Cshift * C_c * lam ^ γ * lam ^ (-(∑ i : Fin d, s i : ℤ)) *
              (((2 : ℝ) ^ δ)⁻¹) ^ k * ((4 : ℝ) ^ d * lam ^ (∑ i : Fin d, s i)) := hbd
        _ = Cstep * lam ^ γ * (((2 : ℝ) ^ δ)⁻¹) ^ k *
              (lam ^ (-(∑ i : Fin d, s i : ℤ)) * lam ^ (∑ i : Fin d, s i)) := by
            dsimp only [Cstep]; ring
        _ = Cstep * lam ^ γ * (((2 : ℝ) ^ δ)⁻¹) ^ k := by rw [hcancel, mul_one]
    have hN_bdd : ∀ N : ℕ, |L (n₀ + N) ψ - B (n₀ + N)| ≤ (Cinit + Cstep * Sδ) * lam ^ γ :=
      fun N ↦ by
        have htel := telescoping_abs_le (a := fun k ↦ L (n₀ + k) ψ - B (n₀ + k))
          (C := Cstep * lam ^ γ) (q := ((2 : ℝ) ^ δ)⁻¹)
          (mul_nonneg hCstep0 (Real.rpow_nonneg hlam.le _))
          (inv_nonneg.mpr (Real.rpow_nonneg (by norm_num) _))
          (inv_two_rpow_lt_one hδ) (fun k ↦ by
            have := hstep_tail k
            simpa [Nat.add_assoc] using this) N
        simp only [Nat.add_zero] at htel
        calc |L (n₀ + N) ψ - B (n₀ + N)|
            = |(L n₀ ψ - B n₀) + ((L (n₀ + N) ψ - B (n₀ + N)) - (L n₀ ψ - B n₀))| := by ring_nf
          _ ≤ |L n₀ ψ - B n₀| + |(L (n₀ + N) ψ - B (n₀ + N)) - (L n₀ ψ - B n₀)| := abs_add_le _ _
          _ ≤ Cinit * lam ^ γ + Cstep * lam ^ γ * Sδ := add_le_add hinit htel
          _ = (Cinit + Cstep * Sδ) * lam ^ γ := by ring
    have hlim : Tendsto (fun N : ℕ ↦ L (n₀ + N) ψ - B (n₀ + N)) atTop
        (𝓝 ((R - P z (f z)) ψ)) := by
      have h1 := (hL_tendsto ψ).comp (tendsto_add_atTop_nat n₀)
      have h2 := hB_tendsto.comp (tendsto_add_atTop_nat n₀)
      simpa [hR_apply, sub_apply, Nat.add_comm] using h1.sub h2
    exact le_of_tendsto hlim.abs (Eventually.of_forall hN_bdd)
  refine ⟨R, hR_bdd, fun R' hR' ↦ ?_⟩
  ext ψ
  let D : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ) := R' - R
  suffices h0 : D ψ = 0 from sub_eq_zero.mp (by simpa [D] using h0)
  let K : Set (Fin d → ℝ) := tsupport (ψ : (Fin d → ℝ) → ℝ)
  obtain ⟨C₁, hC₁, hb₁⟩ := hR' K ψ.hasCompactSupport
  obtain ⟨C₂, hC₂, hb₂⟩ := hR_bdd K ψ.hasCompactSupport
  have hD_pt : ∀ n : ℕ, ∀ x ∈ K,
      |D (anisoScale s x (zpow_pos zero_lt_two (-(n : ℤ))) φ₀)| ≤
        Cφ₀ * (C₁ + C₂) * ((2 : ℝ) ^ (-(n : ℤ))) ^ γ := fun n x hx ↦ by
    have hlam1 : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hsmul : φ₀ = Cφ₀ • (Cφ₀⁻¹ • φ₀) := by
      rw [smul_smul, mul_inv_cancel₀ hCφ₀_pos.ne', one_smul]
    have hval : D (anisoScale s x (zpow_pos zero_lt_two (-(n : ℤ))) φ₀) =
        Cφ₀ * D (anisoScale s x (zpow_pos zero_lt_two (-(n : ℤ))) (Cφ₀⁻¹ • φ₀)) := by
      conv_lhs => rw [hsmul, anisoScale_smul, map_smul, smul_eq_mul]
    rw [hval, abs_mul, abs_of_pos hCφ₀_pos, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCφ₀_pos.le
    have h1 := hb₁ x hx _ (zpow_pos zero_lt_two (-(n : ℤ))) hlam1 (Cφ₀⁻¹ • φ₀) hφ₀_unit
    have h2 := hb₂ x hx _ (zpow_pos zero_lt_two (-(n : ℤ))) hlam1 (Cφ₀⁻¹ • φ₀) hφ₀_unit
    rw [hscale] at h1 h2
    have hsub : D (anisoScale s x (zpow_pos zero_lt_two (-(n : ℤ))) (Cφ₀⁻¹ • φ₀)) =
        (R' - P x (f x)) (anisoScale s x (zpow_pos zero_lt_two (-(n : ℤ))) (Cφ₀⁻¹ • φ₀)) -
          (R - P x (f x)) (anisoScale s x (zpow_pos zero_lt_two (-(n : ℤ))) (Cφ₀⁻¹ • φ₀)) := by
      simp [D]
    rw [hsub]
    calc |(R' - P x (f x)) _ - (R - P x (f x)) _|
        ≤ |(R' - P x (f x)) _| + |(R - P x (f x)) _| := abs_sub _ _
      _ ≤ C₁ * ((2 : ℝ) ^ (-(n : ℤ))) ^ γ + C₂ * ((2 : ℝ) ^ (-(n : ℤ))) ^ γ := add_le_add h1 h2
      _ = (C₁ + C₂) * ((2 : ℝ) ^ (-(n : ℤ))) ^ γ := by ring
  have hD_zero : Tendsto (fun n : ℕ ↦ D (convTF (dScale s n φ₀) ψ)) atTop (𝓝 0) := by
    have hbound : ∀ n : ℕ, ‖D (convTF (dScale s n φ₀) ψ)‖ ≤
        (Cφ₀ * (C₁ + C₂) * ∫ x, |(ψ : (Fin d → ℝ) → ℝ) x|) * (((2 : ℝ) ^ γ)⁻¹) ^ n := fun n ↦ by
      rw [Real.norm_eq_abs, apply_convTF_dyadScale]
      have hi1 : Integrable (fun x ↦ (ψ : (Fin d → ℝ) → ℝ) x *
          D (anisoScale s x (zpow_pos zero_lt_two (-(n : ℤ))) φ₀)) volume :=
        (ψ.continuous.mul
          (continuous_translatePairing_dyadScale D n φ₀)).integrable_of_hasCompactSupport
          ψ.hasCompactSupport.mul_right
      have hi2 : Integrable (fun x ↦ |(ψ : (Fin d → ℝ) → ℝ) x|) volume :=
        ψ.continuous.norm.integrable_of_hasCompactSupport ψ.hasCompactSupport.norm
      calc |∫ x, (ψ : (Fin d → ℝ) → ℝ) x *
              D (anisoScale s x (zpow_pos zero_lt_two (-(n : ℤ))) φ₀)|
          ≤ ∫ x, |(ψ : (Fin d → ℝ) → ℝ) x *
              D (anisoScale s x (zpow_pos zero_lt_two (-(n : ℤ))) φ₀)| :=
            MeasureTheory.abs_integral_le_integral_abs
        _ ≤ ∫ x, (Cφ₀ * (C₁ + C₂) * ((2 : ℝ) ^ (-(n : ℤ))) ^ γ) *
              |(ψ : (Fin d → ℝ) → ℝ) x| := by
            refine integral_mono hi1.norm (hi2.const_mul _) fun x ↦ ?_
            by_cases hψx : ψ x = 0
            · simp [hψx]
            · rw [abs_mul, mul_comm (Cφ₀ * (C₁ + C₂) * ((2 : ℝ) ^ (-(n : ℤ))) ^ γ)]
              exact mul_le_mul_of_nonneg_left (hD_pt n x (subset_tsupport _ hψx)) (abs_nonneg _)
        _ = (Cφ₀ * (C₁ + C₂) * ((2 : ℝ) ^ (-(n : ℤ))) ^ γ) * ∫ x, |(ψ : (Fin d → ℝ) → ℝ) x| :=
            integral_const_mul _ _
        _ = (Cφ₀ * (C₁ + C₂) * ∫ x, |(ψ : (Fin d → ℝ) → ℝ) x|) * (((2 : ℝ) ^ γ)⁻¹) ^ n := by
            rw [dyadic_rpow_eq_geom]; ring
    refine squeeze_zero_norm hbound ?_
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr (Real.rpow_nonneg (by norm_num) _)) (inv_two_rpow_lt_one hγ)).const_mul
      (Cφ₀ * (C₁ + C₂) * ∫ x, |(ψ : (Fin d → ℝ) → ℝ) x|)
    simpa [mul_zero] using hlim
  have hD_lim : Tendsto (fun n : ℕ ↦ D (convTF (dScale s n φ₀) ψ)) atTop (𝓝 (D ψ)) := by
    refine D.continuous.continuousAt.tendsto.comp ?_
    refine tendsto_convTF_of_shrinking (δ := fun n ↦ (2 : ℝ) ^ (-(n : ℤ)))
      (fun n ↦ dyadScale_nonneg hφ₀0 n) (fun n ↦ by rw [integral_dyadScale, hφ₀1])
      (fun n ↦ by
        have hsub := tsupport_anisoScale_closedBall hs
          (zpow_pos zero_lt_two (-(n : ℤ)))
          (by rw [zpow_neg, zpow_natCast]
              exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
          zero_le_one hφ₀s1
        rw [one_mul] at hsub
        exact hsub)
      (fun n ↦ by rw [zpow_neg, zpow_natCast]
                  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) ?_ ψ
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
      (by norm_num) (by norm_num)).congr fun n ↦ by
      rw [zpow_neg, zpow_natCast, inv_pow]
  exact tendsto_nhds_unique hD_lim hD_zero

end MainProof

end ProbabilityTheory

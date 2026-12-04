module

public import PaperLib.Analysis.StokesOseenExterior.BogovskiiGlue

import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Formal Transpose Pairing and $W^{1,q'}$ Estimates for the Annular Bogovskii Operator

This module proves smoothness, compact support inside $B(0, R_2 + 1)$, the exact $L^2$-pairing
identity against `bogovskiiAnnCl`, and uniform $W^{1,q'}(B(0, R_2 + 1))$ bounds for the smooth
formal transpose `bogovskiiAnnAdj` of the glued annular Bogovskii operator.

## Main declarations

* `TauCeti.PDE.AnnularStarCover.contDiff_bogovskiiAnnAdj`: smoothness of `bogovskiiAnnAdj`.
* `TauCeti.PDE.AnnularStarCover.tsupport_bogovskiiAnnAdj_subset`: compact support inside
  $B(0, R_2 + 1)$.
* `TauCeti.PDE.AnnularStarCover.integral_bogovskiiAnnCl_eq_adjoint`: exact pairing between
  `bogovskiiAnnCl` and `bogovskiiAnnAdj`.
* `TauCeti.PDE.AnnularStarCover.exists_eLpNorm_bogovskiiAnnAdj_W1_le`: uniform
  $W^{1,q'}(B(0, R_2 + 1))$ bound on `bogovskiiAnnAdj`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real InnerProductSpace

namespace AnnularStarCover

variable {R₁ R₂ : ℝ} (d : AnnularStarCover R₁ R₂)

/-- Smoothness of `bogovskiiAnnAdj d Ψ` for every smooth $\Psi$. -/
theorem contDiff_bogovskiiAnnAdj {Ψ : Euclid3 → Vec3C} (hΨ : ContDiff ℝ ∞ Ψ) :
    ContDiff ℝ ∞ (d.bogovskiiAnnAdj Ψ) := by
  refine ContDiff.sum fun i _ ↦ ?_
  have hraw : ContDiff ℝ ∞ (bogovskiiRawAdj (d.bump i) Ψ) :=
    contDiff_bogovskiiRawAdj (d.hbump_cd i) (d.hasCompactSupport_bump i) hΨ
  have h1 : ContDiff ℝ ∞ (fun y : Euclid3 ↦ (d.η i y : ℂ) * bogovskiiRawAdj (d.bump i) Ψ y) :=
    (Complex.ofRealCLM.contDiff.comp (d.hη_cd i)).mul hraw
  have h2 : ContDiff ℝ ∞ (fun y : Euclid3 ↦
      if i = d.root then (0 : ℂ) else
        (d.treeWeight i y : ℂ) *
          ∫ z : Euclid3, (d.φ i z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) := by
    by_cases hi : i = d.root
    · simp only [hi, ↓reduceIte]; exact contDiff_const
    · simp only [hi, ↓reduceIte]
      exact (Complex.ofRealCLM.contDiff.comp (d.contDiff_treeWeight i)).mul contDiff_const
  have h3 : ContDiff ℝ ∞ (fun y : Euclid3 ↦ ∑ c ∈ d.children i,
      (d.treeWeight c y : ℂ) * ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) :=
    ContDiff.sum fun c _ ↦
      (Complex.ofRealCLM.contDiff.comp (d.contDiff_treeWeight c)).mul contDiff_const
  exact (h1.sub h2).add h3

/-- Support of `bogovskiiAnnAdj d Ψ` is contained in $B(0, R_2 + 1)$. -/
theorem tsupport_bogovskiiAnnAdj_subset (Ψ : Euclid3 → Vec3C) :
    tsupport (d.bogovskiiAnnAdj Ψ) ⊆ ball 0 (R₂ + 1) := by
  let K : Set Euclid3 :=
    (⋃ i : Fin d.N, tsupport (d.η i)) ∪ ⋃ j : Fin d.N, tsupport (d.treeWeight j)
  have hK_closed : IsClosed K :=
    (isClosed_iUnion_of_finite fun i ↦ isClosed_tsupport _).union
      (isClosed_iUnion_of_finite fun j ↦ isClosed_tsupport _)
  have hK_sub : K ⊆ ball 0 (R₂ + 1) :=
    union_subset (iUnion_subset fun i ↦ d.hη_supp i)
      (iUnion_subset fun j ↦ d.tsupport_treeWeight_subset j)
  have hsupp : Function.support (d.bogovskiiAnnAdj Ψ) ⊆ K := by
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hyK
    apply hy
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hη0 : d.η i y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
      hyK (Or.inl (mem_iUnion.mpr ⟨i, hm⟩))
    have htw0 : ∀ j : Fin d.N, d.treeWeight j y = 0 := fun j ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hyK (Or.inr (mem_iUnion.mpr ⟨j, hm⟩))
    simp [hη0, htw0]
  exact (closure_minimal hsupp hK_closed).trans hK_sub

/-- Exact $L^2$-pairing identity between `bogovskiiAnnCl` and `bogovskiiAnnAdj`:
$$\int_{\mathbb{R}^3} \sum_{j=0}^2 (\mathcal{B}_d h)_j(x)\,\Psi_j(x)\,dx
  = \int_{\mathbb{R}^3} h(y)\,(\mathcal{B}_d^* \Psi)(y)\,dy.$$ -/
theorem integral_bogovskiiAnnCl_eq_adjoint {h : Euclid3 → ℂ} (hh : ContDiff ℝ ∞ h)
    {Ψ : Euclid3 → Vec3C} (hΨ : ContDiff ℝ ∞ Ψ) :
    ∫ x : Euclid3, ∑ j : Fin 3, d.bogovskiiAnnCl h x j * Ψ x j =
      ∫ y : Euclid3, h y * d.bogovskiiAnnAdj Ψ y := by
  have hstar_ball : IsStarShapedWRT (ball (0 : Euclid3) (R₂ + 1)) (ball (0 : Euclid3) (R₂ + 1)) :=
    fun x hx y hy t ht ↦ by
      rw [mem_ball_zero_iff] at hx hy ⊢
      calc ‖(1 - t) • x + t • y‖ ≤ ‖(1 - t) • x‖ + ‖t • y‖ := norm_add_le _ _
        _ = (1 - t) * ‖x‖ + t * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
            Real.norm_of_nonneg ht.1]
        _ < (1 - t) * (R₂ + 1) + t * (R₂ + 1) := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · simp [hx]
          · rcases eq_or_lt_of_le (sub_nonneg.mpr ht.2) with h1t0 | h1t_pos
            · have ht1 : t = 1 := by linarith
              subst ht1; simp [hy]
            · exact add_lt_add (mul_lt_mul_of_pos_left hx h1t_pos)
                (mul_lt_mul_of_pos_left hy ht_pos)
        _ = R₂ + 1 := by ring
  have hraw_cs : ∀ (i : Fin d.N) (j : Fin 3),
      HasCompactSupport (bogovskiiRawCoord (d.bump i) (d.decomp i h) j) := fun i j ↦
    (hasCompactSupport_and_tsupport_subset_bogovskiiRawCoord hstar_ball
      (d.hasCompactSupport_bump i) (d.tsupport_bump_subset_ball i)
      (d.hasCompactSupport_decomp i h) (d.tsupport_decomp_subset_ball i h) j).1
  have hraw_adj_cont : ∀ i : Fin d.N, Continuous (bogovskiiRawAdj (d.bump i) Ψ) := fun i ↦
    (contDiff_bogovskiiRawAdj (d.hbump_cd i) (d.hasCompactSupport_bump i) hΨ).continuous
  have hφ_cs : ∀ j : Fin d.N, HasCompactSupport (d.φ j) := fun j ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R₂ + 1))
      ((subset_tsupport _).trans ((d.tsupport_φ_subset_ball j).trans ball_subset_closedBall))
  have hη_cs : ∀ i : Fin d.N, HasCompactSupport (d.η i) := fun i ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R₂ + 1))
      ((subset_tsupport _).trans ((d.hη_supp i).trans ball_subset_closedBall))
  have hint_L : ∀ i : Fin d.N,
      Integrable (fun x : Euclid3 ↦ ∑ j : Fin 3,
        bogovskiiRaw (d.bump i) (d.decomp i h) x j * Ψ x j) volume := fun i ↦
    integrable_finsetSum _ fun j _ ↦ by
      have hc : Continuous (fun x : Euclid3 ↦
          bogovskiiRawCoord (d.bump i) (d.decomp i h) j x * Ψ x j) :=
        (contDiff_bogovskiiRawCoord (d.hbump_cd i) (d.hasCompactSupport_bump i)
          (d.contDiff_decomp i hh) (d.hasCompactSupport_decomp i h) j).continuous.mul
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) j).comp hΨ.continuous)
      simpa only [bogovskiiRaw_apply] using
        hc.integrable_of_hasCompactSupport ((hraw_cs i j).mul_right)
  have hterm_adj : ∀ i : Fin d.N,
      Integrable (fun y : Euclid3 ↦ h y *
        ((d.η i y : ℂ) * bogovskiiRawAdj (d.bump i) Ψ y -
          (if i = d.root then 0 else
            (d.treeWeight i y : ℂ) *
              ∫ z : Euclid3, (d.φ i z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) +
          ∑ c ∈ d.children i,
            (d.treeWeight c y : ℂ) *
              ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z)) volume ∧
      ∫ y : Euclid3, d.decomp i h y * bogovskiiRawAdj (d.bump i) Ψ y =
        ∫ y : Euclid3, h y *
          ((d.η i y : ℂ) * bogovskiiRawAdj (d.bump i) Ψ y -
            (if i = d.root then 0 else
              (d.treeWeight i y : ℂ) *
                ∫ z : Euclid3, (d.φ i z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) +
            ∑ c ∈ d.children i,
              (d.treeWeight c y : ℂ) *
                ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) := by
    intro i
    let A : Euclid3 → ℂ := bogovskiiRawAdj (d.bump i) Ψ
    have hA_cont : Continuous A := hraw_adj_cont i
    have h1_int : Integrable (fun y : Euclid3 ↦ (d.η i y : ℂ) * h y * A y) volume :=
      (((Complex.continuous_ofReal.comp (d.hη_cd i).continuous).mul hh.continuous).mul hA_cont)
        |>.integrable_of_hasCompactSupport
          ((((hη_cs i).comp_left Complex.ofReal_zero).mul_right).mul_right)
    have hφA_int : ∀ j : Fin d.N, Integrable (fun y : Euclid3 ↦ (d.φ j y : ℂ) * A y) volume :=
      fun j ↦ ((Complex.continuous_ofReal.comp (d.hφ_cd j).continuous).mul hA_cont)
        |>.integrable_of_hasCompactSupport (((hφ_cs j).comp_left Complex.ofReal_zero).mul_right)
    have htw_int : ∀ j : Fin d.N,
        Integrable (fun y : Euclid3 ↦ (d.treeWeight j y : ℂ) * h y) volume := fun j ↦
      ((Complex.continuous_ofReal.comp (d.contDiff_treeWeight j).continuous).mul hh.continuous)
        |>.integrable_of_hasCompactSupport
          (((d.hasCompactSupport_treeWeight j).comp_left Complex.ofReal_zero).mul_right)
    have h2L_int : Integrable (fun y : Euclid3 ↦
        (if i = d.root then (0 : ℂ) else d.treeFlux i h * (d.φ i y : ℂ)) * A y) volume := by
      by_cases hi : i = d.root
      · simp only [hi, ↓reduceIte, zero_mul]; exact integrable_zero _ _ _
      · simp only [hi, ↓reduceIte, mul_assoc]; exact (hφA_int i).const_mul _
    have h3L_int : Integrable (fun y : Euclid3 ↦
        (∑ c ∈ d.children i, d.treeFlux c h * (d.φ c y : ℂ)) * A y) volume := by
      have heq : (fun y : Euclid3 ↦ (∑ c ∈ d.children i, d.treeFlux c h * (d.φ c y : ℂ)) * A y) =
          fun y ↦ ∑ c ∈ d.children i, d.treeFlux c h * ((d.φ c y : ℂ) * A y) := by
        ext y; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      rw [heq]; exact integrable_finsetSum _ fun c _ ↦ (hφA_int c).const_mul _
    have h1R_int : Integrable (fun y : Euclid3 ↦ h y * ((d.η i y : ℂ) * A y)) volume := by
      convert h1_int using 1; ext y; ring
    have h2R_int : Integrable (fun y : Euclid3 ↦ h y * (if i = d.root then (0 : ℂ) else
        (d.treeWeight i y : ℂ) * ∫ z : Euclid3, (d.φ i z : ℂ) * A z)) volume := by
      by_cases hi : i = d.root
      · simp only [hi, ↓reduceIte, mul_zero]; exact integrable_zero _ _ _
      · simp only [hi, ↓reduceIte]
        have heq : (fun y : Euclid3 ↦
            h y * ((d.treeWeight i y : ℂ) * ∫ z : Euclid3, (d.φ i z : ℂ) * A z)) =
            fun y ↦ ((d.treeWeight i y : ℂ) * h y) * ∫ z : Euclid3, (d.φ i z : ℂ) * A z := by
          ext y; ring
        rw [heq]; exact (htw_int i).mul_const _
    have h3R_int : Integrable (fun y : Euclid3 ↦ h y * ∑ c ∈ d.children i,
        (d.treeWeight c y : ℂ) * ∫ z : Euclid3, (d.φ c z : ℂ) * A z) volume := by
      have heq : (fun y : Euclid3 ↦ h y * ∑ c ∈ d.children i,
            (d.treeWeight c y : ℂ) * ∫ z : Euclid3, (d.φ c z : ℂ) * A z) =
          fun y ↦ ∑ c ∈ d.children i,
            ((d.treeWeight c y : ℂ) * h y) * ∫ z : Euclid3, (d.φ c z : ℂ) * A z := by
        ext y; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [heq]; exact integrable_finsetSum _ fun c _ ↦ (htw_int c).mul_const _
    have hR_all : Integrable (fun y : Euclid3 ↦ h y *
        ((d.η i y : ℂ) * A y -
          (if i = d.root then 0 else
            (d.treeWeight i y : ℂ) * ∫ z : Euclid3, (d.φ i z : ℂ) * A z) +
          ∑ c ∈ d.children i,
            (d.treeWeight c y : ℂ) * ∫ z : Euclid3, (d.φ c z : ℂ) * A z)) volume := by
      have heq : (fun y : Euclid3 ↦ h y * ((d.η i y : ℂ) * A y -
            (if i = d.root then 0 else
              (d.treeWeight i y : ℂ) * ∫ z : Euclid3, (d.φ i z : ℂ) * A z) +
            ∑ c ∈ d.children i,
              (d.treeWeight c y : ℂ) * ∫ z : Euclid3, (d.φ c z : ℂ) * A z)) =
          fun y ↦ (h y * ((d.η i y : ℂ) * A y) -
            h y * (if i = d.root then 0 else
              (d.treeWeight i y : ℂ) * ∫ z : Euclid3, (d.φ i z : ℂ) * A z)) +
            h y * ∑ c ∈ d.children i,
              (d.treeWeight c y : ℂ) * ∫ z : Euclid3, (d.φ c z : ℂ) * A z := by
        ext y; ring
      rw [heq]; exact (h1R_int.sub h2R_int).add h3R_int
    refine ⟨hR_all, ?_⟩
    have hL_split : (fun y : Euclid3 ↦ d.decomp i h y * A y) =
        fun y ↦ ((d.η i y : ℂ) * h y * A y -
          (if i = d.root then 0 else d.treeFlux i h * (d.φ i y : ℂ)) * A y) +
          (∑ c ∈ d.children i, d.treeFlux c h * (d.φ c y : ℂ)) * A y := by
      ext y; simp only [decomp_apply]; ring
    have hR_split : (fun y : Euclid3 ↦ h y * ((d.η i y : ℂ) * A y -
          (if i = d.root then 0 else
            (d.treeWeight i y : ℂ) * ∫ z : Euclid3, (d.φ i z : ℂ) * A z) +
          ∑ c ∈ d.children i,
            (d.treeWeight c y : ℂ) * ∫ z : Euclid3, (d.φ c z : ℂ) * A z)) =
        fun y ↦ (h y * ((d.η i y : ℂ) * A y) -
          h y * (if i = d.root then 0 else
            (d.treeWeight i y : ℂ) * ∫ z : Euclid3, (d.φ i z : ℂ) * A z)) +
          h y * ∑ c ∈ d.children i,
            (d.treeWeight c y : ℂ) * ∫ z : Euclid3, (d.φ c z : ℂ) * A z := by
      ext y; ring
    have h12L : Integrable (fun y : Euclid3 ↦ (d.η i y : ℂ) * h y * A y -
        (if i = d.root then 0 else d.treeFlux i h * (d.φ i y : ℂ)) * A y) volume :=
      h1_int.sub h2L_int
    have h12R : Integrable (fun y : Euclid3 ↦ h y * ((d.η i y : ℂ) * A y) -
        h y * (if i = d.root then 0 else
          (d.treeWeight i y : ℂ) * ∫ z : Euclid3, (d.φ i z : ℂ) * A z)) volume :=
      h1R_int.sub h2R_int
    rw [hL_split, hR_split,
      integral_add h12L h3L_int, integral_sub h1_int h2L_int,
      integral_add h12R h3R_int, integral_sub h1R_int h2R_int]
    have hswap : ∀ j : Fin d.N,
        ∫ y : Euclid3, d.treeFlux j h * ((d.φ j y : ℂ) * A y) =
          ∫ y : Euclid3, ((d.treeWeight j y : ℂ) * h y) * ∫ z : Euclid3, (d.φ j z : ℂ) * A z := by
      intro j
      rw [integral_const_mul, integral_mul_const]; rfl
    congr 1
    · congr 1
      · refine integral_congr_ae (ae_of_all _ fun y ↦ by ring)
      · by_cases hi : i = d.root
        · simp [hi]
        · simp only [hi, ↓reduceIte]
          calc ∫ y : Euclid3, d.treeFlux i h * (d.φ i y : ℂ) * A y
              = ∫ y : Euclid3, d.treeFlux i h * ((d.φ i y : ℂ) * A y) :=
                integral_congr_ae (ae_of_all _ fun y ↦ mul_assoc _ _ _)
            _ = ∫ y : Euclid3,
                  ((d.treeWeight i y : ℂ) * h y) * ∫ z : Euclid3, (d.φ i z : ℂ) * A z := hswap i
            _ = ∫ y : Euclid3,
                  h y * ((d.treeWeight i y : ℂ) * ∫ z : Euclid3, (d.φ i z : ℂ) * A z) :=
                integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    · have heqL : (fun y : Euclid3 ↦ (∑ c ∈ d.children i, d.treeFlux c h * (d.φ c y : ℂ)) * A y) =
          fun y ↦ ∑ c ∈ d.children i, d.treeFlux c h * ((d.φ c y : ℂ) * A y) := by
        ext y; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      have heqR : (fun y : Euclid3 ↦ h y * ∑ c ∈ d.children i,
            (d.treeWeight c y : ℂ) * ∫ z : Euclid3, (d.φ c z : ℂ) * A z) =
          fun y ↦ ∑ c ∈ d.children i,
            ((d.treeWeight c y : ℂ) * h y) * ∫ z : Euclid3, (d.φ c z : ℂ) * A z := by
        ext y; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [heqL, heqR,
        integral_finsetSum _ fun c _ ↦ (hφA_int c).const_mul _,
        integral_finsetSum _ fun c _ ↦ (htw_int c).mul_const _]
      exact Finset.sum_congr rfl fun c _ ↦ hswap c
  have hL_sum : (fun x : Euclid3 ↦ ∑ j : Fin 3, d.bogovskiiAnnCl h x j * Ψ x j) =
      fun x ↦ ∑ i : Fin d.N, ∑ j : Fin 3, bogovskiiRaw (d.bump i) (d.decomp i h) x j * Ψ x j := by
    ext x
    simp only [bogovskiiAnnCl_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hR_sum : (fun y : Euclid3 ↦ h y * d.bogovskiiAnnAdj Ψ y) =
      fun y ↦ ∑ i : Fin d.N, h y *
        ((d.η i y : ℂ) * bogovskiiRawAdj (d.bump i) Ψ y -
          (if i = d.root then 0 else
            (d.treeWeight i y : ℂ) *
              ∫ z : Euclid3, (d.φ i z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) +
          ∑ c ∈ d.children i,
            (d.treeWeight c y : ℂ) *
              ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) := by
    ext y; rw [bogovskiiAnnAdj_apply, Finset.mul_sum]
  rw [hL_sum, hR_sum, integral_finsetSum _ fun i _ ↦ hint_L i,
    integral_finsetSum _ fun i _ ↦ (hterm_adj i).1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_bogovskiiRaw_eq_adjoint (d.hbump_cd i).continuous (d.hasCompactSupport_bump i)
    (d.contDiff_decomp i hh).continuous (d.hasCompactSupport_decomp i h) hΨ.continuous]
  exact (hterm_adj i).2

/-- **Uniform $W^{1,q'}(B(0, R_2 + 1))$ bound for `bogovskiiAnnAdj`** on all
$\Psi \in C_c^\infty(B(0, R_2 + 1); \mathbb{C}^3)$. -/
theorem exists_eLpNorm_bogovskiiAnnAdj_W1_le {q : ℝ} (hq : 1 < q) (hR₂ : 0 < R₂ + 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ Ψ : Euclid3 → Vec3C, ContDiff ℝ ∞ Ψ →
      HasCompactSupport Ψ → tsupport Ψ ⊆ ball 0 (R₂ + 1) →
      eLpNorm (d.bogovskiiAnnAdj Ψ) (ENNReal.ofReal (q / (q - 1)))
          (volume.restrict (ball 0 (R₂ + 1))) ≤
        ENNReal.ofReal C *
          eLpNorm Ψ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (ball 0 (R₂ + 1))) ∧
      ∀ k : Fin 3,
        eLpNorm (partialDerivComplex k (d.bogovskiiAnnAdj Ψ)) (ENNReal.ofReal (q / (q - 1)))
            (volume.restrict (ball 0 (R₂ + 1))) ≤
          ENNReal.ofReal C *
            eLpNorm Ψ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (ball 0 (R₂ + 1))) := by
  let R₀ : ℝ := R₂ + 1
  let p : ℝ≥0∞ := ENNReal.ofReal (q / (q - 1))
  let p' : ℝ≥0∞ := ENNReal.ofReal q
  let μB : Measure Euclid3 := volume.restrict (ball (0 : Euclid3) R₀)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqsub : 0 < q - 1 := sub_pos.mpr hq
  have hp1 : 1 ≤ p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by rw [one_le_div hqsub]; linarith)
  have hconj : p'.HolderConjugate p := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_inv_of_pos (div_pos hq0 hqsub),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hsum : q⁻¹ + (q / (q - 1))⁻¹ = 1 := by field_simp [hq0.ne', hqsub.ne']; ring
    rw [hsum, ENNReal.ofReal_one]
  -- Raw adjoint $W^{1,q'}$ constants for each sector $i$.
  have hraw : ∀ i : Fin d.N, ∃ Ci : ℝ, 0 < Ci ∧ ∀ Ψ : Euclid3 → Vec3C, ContDiff ℝ ∞ Ψ →
      HasCompactSupport Ψ → tsupport Ψ ⊆ ball 0 R₀ →
      eLpNorm (bogovskiiRawAdj (d.bump i) Ψ) p μB ≤ ENNReal.ofReal Ci * eLpNorm Ψ p μB ∧
      ∀ k : Fin 3, eLpNorm (partialDerivComplex k (bogovskiiRawAdj (d.bump i) Ψ)) p μB ≤
        ENNReal.ofReal Ci * eLpNorm Ψ p μB := fun i ↦
    exists_eLpNorm_bogovskiiRawAdj_W1_le (d.hbump_cd i) hR₂ (d.tsupport_bump_subset_ball i) hq
  choose Ci hCi_pos hCi using hraw
  -- Uniform bounds on `η i`, `∂_k η i` ($L^\infty$), `φ j` ($L^q$), and
  -- `treeWeight j`, `∂_k treeWeight j` ($L^{q'}$).
  have hη_sup : ∀ i : Fin d.N, ∃ M : ℝ, 0 ≤ M ∧
      (∀ y ∈ closedBall (0 : Euclid3) R₀, ‖d.η i y‖ ≤ M) ∧
      (∀ k : Fin 3, ∀ y ∈ closedBall (0 : Euclid3) R₀, ‖partialDerivReal k (d.η i) y‖ ≤ M) := by
    intro i
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : Euclid3) R₀).exists_bound_of_continuousOn
      (d.hη_cd i).continuous.continuousOn
    have hdM : ∀ k : Fin 3, ∃ Mk : ℝ, ∀ y ∈ closedBall (0 : Euclid3) R₀,
        ‖partialDerivReal k (d.η i) y‖ ≤ Mk := fun k ↦
      (isCompact_closedBall (0 : Euclid3) R₀).exists_bound_of_continuousOn
        (contDiff_partialDerivReal k (d.hη_cd i)).continuous.continuousOn
    choose Mk hMk using hdM
    let M : ℝ := max (max M₀ 0) (∑ k : Fin 3, max (Mk k) 0)
    refine ⟨M, le_trans (le_max_right _ _) (le_max_left _ _),
      fun y hy ↦ (hM₀ y hy).trans ((le_max_left _ _).trans (le_max_left _ _)),
      fun k y hy ↦ ((hMk k y hy).trans (le_max_left _ _)).trans
        ((Finset.single_le_sum (fun l _ ↦ le_max_right _ _) (Finset.mem_univ k)).trans
          (le_max_right _ _))⟩
  choose Mη hMη0 hMη_val hMη_der using hη_sup
  have hφ_lq : ∀ j : Fin d.N, ∃ K : ℝ, 0 ≤ K ∧
      eLpNorm (fun z : Euclid3 ↦ (d.φ j z : ℂ)) p' μB ≤ ENNReal.ofReal K := fun j ↦ by
    have hcs : HasCompactSupport (d.φ j) := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 R₀)
      ((subset_tsupport _).trans ((d.tsupport_φ_subset_ball j).trans ball_subset_closedBall))
    have hmem : MemLp (fun z : Euclid3 ↦ (d.φ j z : ℂ)) p' μB :=
      ((Complex.continuous_ofReal.comp (d.hφ_cd j).continuous).memLp_of_hasCompactSupport
        (hcs.comp_left Complex.ofReal_zero)).restrict _
    exact ⟨(eLpNorm (fun z : Euclid3 ↦ (d.φ j z : ℂ)) p' μB).toReal, ENNReal.toReal_nonneg,
      by rw [ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne]⟩
  choose Kφ hKφ0 hKφ using hφ_lq
  have htw_lp : ∀ j : Fin d.N, ∃ L : ℝ, 0 ≤ L ∧
      eLpNorm (fun y : Euclid3 ↦ (d.treeWeight j y : ℂ)) p μB ≤ ENNReal.ofReal L ∧
      ∀ k : Fin 3, eLpNorm (fun y : Euclid3 ↦ (partialDerivReal k (d.treeWeight j) y : ℂ)) p μB ≤
        ENNReal.ofReal L := fun j ↦ by
    have hmem0 : MemLp (fun y : Euclid3 ↦ (d.treeWeight j y : ℂ)) p μB :=
      ((Complex.continuous_ofReal.comp (d.contDiff_treeWeight j).continuous)
        |>.memLp_of_hasCompactSupport
          ((d.hasCompactSupport_treeWeight j).comp_left Complex.ofReal_zero)).restrict _
    have hmemd : ∀ k : Fin 3,
        MemLp (fun y : Euclid3 ↦ (partialDerivReal k (d.treeWeight j) y : ℂ)) p μB := fun k ↦
      ((Complex.continuous_ofReal.comp
        (contDiff_partialDerivReal k (d.contDiff_treeWeight j)).continuous)
        |>.memLp_of_hasCompactSupport
          ((HasCompactSupport.of_support_subset_isCompact
            (d.hasCompactSupport_treeWeight j).isCompact
            ((subset_tsupport _).trans (tsupport_partialDerivReal_subset k _))).comp_left
            Complex.ofReal_zero)).restrict _
    let L : ℝ := (eLpNorm (fun y : Euclid3 ↦ (d.treeWeight j y : ℂ)) p μB).toReal +
      ∑ k : Fin 3,
        (eLpNorm (fun y : Euclid3 ↦ (partialDerivReal k (d.treeWeight j) y : ℂ)) p μB).toReal
    refine ⟨L, by positivity, ?_, fun k ↦ ?_⟩
    · rw [← ENNReal.ofReal_toReal hmem0.eLpNorm_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal (by
        have : 0 ≤ ∑ k : Fin 3, (eLpNorm (fun y : Euclid3 ↦
            (partialDerivReal k (d.treeWeight j) y : ℂ)) p μB).toReal :=
          Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
        linarith)
    · rw [← ENNReal.ofReal_toReal (hmemd k).eLpNorm_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal (by
        have hle : (eLpNorm (fun y : Euclid3 ↦ (partialDerivReal k (d.treeWeight j) y : ℂ))
            p μB).toReal ≤
          ∑ l : Fin 3, (eLpNorm (fun y : Euclid3 ↦ (partialDerivReal l (d.treeWeight j) y : ℂ))
            p μB).toReal :=
          Finset.single_le_sum
            (f := fun l : Fin 3 ↦ (eLpNorm (fun y : Euclid3 ↦
              (partialDerivReal l (d.treeWeight j) y : ℂ)) p μB).toReal)
            (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ k)
        linarith [ENNReal.toReal_nonneg (a := eLpNorm (fun y : Euclid3 ↦
          (d.treeWeight j y : ℂ)) p μB)])
  choose Ltw hLtw0 hLtw_val hLtw_der using htw_lp
  let Mmax : ℝ := ∑ i : Fin d.N, Mη i
  let KL : ℝ := ∑ j : Fin d.N, Kφ j * Ltw j
  let Csum : ℝ := ∑ i : Fin d.N, Ci i
  have hMmax0 : 0 ≤ Mmax := Finset.sum_nonneg fun i _ ↦ hMη0 i
  have hKL0 : 0 ≤ KL := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hKφ0 j) (hLtw0 j)
  have hCsum0 : 0 ≤ Csum := Finset.sum_nonneg fun i _ ↦ (hCi_pos i).le
  let C : ℝ := (2 * Mmax + 2 * KL) * Csum + 1
  have hMle : ∀ i : Fin d.N, Mη i ≤ Mmax := fun i ↦
    Finset.single_le_sum (fun j _ ↦ hMη0 j) (Finset.mem_univ i)
  have hKL_le : ∀ j : Fin d.N, Kφ j * Ltw j ≤ KL := fun j ↦
    Finset.single_le_sum (fun l _ ↦ mul_nonneg (hKφ0 l) (hLtw0 l)) (Finset.mem_univ j)
  refine ⟨C, by dsimp only [C]; positivity, fun Ψ hΨ hΨs hΨR ↦ ?_⟩
  -- Pairing bound for scalar coefficients `∫ φ_j * A_i`.
  have hcoeff_bd : ∀ (i j : Fin d.N),
      ‖∫ z : Euclid3, (d.φ j z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z‖ₑ ≤
        ENNReal.ofReal (Kφ j * Ci i) * eLpNorm Ψ p μB := by
    intro i j
    have hrest : ∫ z : Euclid3, (d.φ j z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z =
        ∫ z in ball (0 : Euclid3) R₀, (d.φ j z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      by_cases hz : z ∈ ball (0 : Euclid3) R₀
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz]
        have h0 : d.φ j z = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hz (d.tsupport_φ_subset_ball j hm)
        simp [h0]
    rw [hrest, ENNReal.ofReal_mul (hKφ0 j), mul_assoc]
    have h1 : ‖∫ z in ball (0 : Euclid3) R₀, (d.φ j z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z‖ₑ ≤
        eLpNorm (fun z : Euclid3 ↦ (d.φ j z : ℂ)) p' μB *
          eLpNorm (bogovskiiRawAdj (d.bump i) Ψ) p μB :=
      @TauCeti.enorm_integral_mul_le _ _ _ _ _ _ _ _ hconj _ _
    exact h1.trans (mul_le_mul' (hKφ j) (hCi i Ψ hΨ hΨs hΨR).1)
  have hmul_ball : ∀ (a : Euclid3 → ℝ) (u : Euclid3 → ℂ) (M : ℝ),
      Continuous a → Continuous u → 0 ≤ M → (∀ y ∈ closedBall (0 : Euclid3) R₀, ‖a y‖ ≤ M) →
      eLpNorm (fun y ↦ (a y : ℂ) * u y) p μB ≤ ENNReal.ofReal M * eLpNorm u p μB := by
    intro a u M ha hu hM0 hMa
    have he : eLpNorm (fun y ↦ (a y : ℂ) * u y) p μB ≤ eLpNorm (M • u) p μB :=
      eLpNorm_mono_eNorm_ae ((Complex.continuous_ofReal.comp ha).mul hu).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ by
          rw [← ofReal_norm, ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_mul, Complex.norm_real, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hM0]
          exact mul_le_mul_of_nonneg_right (hMa y (ball_subset_closedBall hy)) (norm_nonneg _))
    refine he.trans ?_
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM0]
  have htw_term : ∀ (i j : Fin d.N) (ψ : Euclid3 → ℝ),
      eLpNorm (fun y ↦ (ψ y : ℂ)) p μB ≤ ENNReal.ofReal (Ltw j) →
      eLpNorm (fun y ↦ (ψ y : ℂ) * ∫ z : Euclid3, (d.φ j z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z)
          p μB ≤
        ENNReal.ofReal (Kφ j * Ltw j * Ci i) * eLpNorm Ψ p μB := by
    intro i j ψ hψL
    have hcomm : (fun y ↦ (ψ y : ℂ) *
          ∫ z : Euclid3, (d.φ j z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) =
        (∫ z : Euclid3, (d.φ j z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) •
          fun y ↦ (ψ y : ℂ) := by
      ext y; simp [Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hcomm, eLpNorm_const_smul]
    calc ‖∫ z : Euclid3, (d.φ j z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z‖ₑ *
            eLpNorm (fun y ↦ (ψ y : ℂ)) p μB
        ≤ (ENNReal.ofReal (Kφ j * Ci i) * eLpNorm Ψ p μB) * ENNReal.ofReal (Ltw j) :=
          mul_le_mul' (hcoeff_bd i j) hψL
      _ = ENNReal.ofReal (Kφ j * Ltw j * Ci i) * eLpNorm Ψ p μB := by
          rw [ENNReal.ofReal_mul (hKφ0 j), ENNReal.ofReal_mul (mul_nonneg (hKφ0 j) (hLtw0 j)),
            ENNReal.ofReal_mul (hKφ0 j)]
          ring
  have hchildren_bd : ∀ (i : Fin d.N) (ψ : Fin d.N → Euclid3 → ℝ),
      (∀ c, Continuous (ψ c)) →
      (∀ c, eLpNorm (fun y ↦ (ψ c y : ℂ)) p μB ≤ ENNReal.ofReal (Ltw c)) →
      eLpNorm (fun y ↦ ∑ c ∈ d.children i,
          (ψ c y : ℂ) * ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) p μB ≤
        ENNReal.ofReal (KL * Ci i) * eLpNorm Ψ p μB := by
    intro i ψ _ hψL
    calc eLpNorm (fun y ↦ ∑ c ∈ d.children i,
            (ψ c y : ℂ) * ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) p μB
        ≤ ∑ c ∈ d.children i, eLpNorm (fun y ↦ (ψ c y : ℂ) *
            ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) p μB :=
          eLpNorm_finsetSum_le hp1 _ _
      _ ≤ ∑ c ∈ d.children i, ENNReal.ofReal (Kφ c * Ltw c * Ci i) * eLpNorm Ψ p μB :=
          Finset.sum_le_sum fun c _ ↦ htw_term i c (ψ c) (hψL c)
      _ = (∑ c ∈ d.children i, ENNReal.ofReal (Kφ c * Ltw c * Ci i)) * eLpNorm Ψ p μB := by
          rw [Finset.sum_mul]
      _ ≤ ENNReal.ofReal (KL * Ci i) * eLpNorm Ψ p μB := by
          gcongr
          rw [← ENNReal.ofReal_sum_of_nonneg
            fun c _ ↦ mul_nonneg (mul_nonneg (hKφ0 c) (hLtw0 c)) (hCi_pos i).le]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right
            (Finset.sum_le_univ_sum_of_nonneg fun l ↦ mul_nonneg (hKφ0 l) (hLtw0 l)) (hCi_pos i).le
  have hsum_combine : ∀ (G : Fin d.N → Euclid3 → ℂ) (K₀ : ℝ), 0 ≤ K₀ →
      K₀ ≤ 2 * Mmax + 2 * KL →
      (∀ i, Continuous (G i)) →
      (∀ i, eLpNorm (G i) p μB ≤ ENNReal.ofReal (K₀ * Ci i) * eLpNorm Ψ p μB) →
      eLpNorm (fun y ↦ ∑ i : Fin d.N, G i y) p μB ≤ ENNReal.ofReal C * eLpNorm Ψ p μB := by
    intro G K₀ hK₀ hK₀le _ hGbd
    calc eLpNorm (fun y ↦ ∑ i : Fin d.N, G i y) p μB
        ≤ ∑ i : Fin d.N, eLpNorm (G i) p μB :=
          eLpNorm_finsetSum_le hp1 _ _
      _ ≤ ∑ i : Fin d.N, ENNReal.ofReal (K₀ * Ci i) * eLpNorm Ψ p μB :=
          Finset.sum_le_sum fun i _ ↦ hGbd i
      _ = (∑ i : Fin d.N, ENNReal.ofReal (K₀ * Ci i)) * eLpNorm Ψ p μB := by rw [Finset.sum_mul]
      _ ≤ ENNReal.ofReal C * eLpNorm Ψ p μB := by
          gcongr
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg hK₀ (hCi_pos i).le]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          dsimp only [C]; nlinarith
  have hA_cd : ∀ i : Fin d.N, ContDiff ℝ ∞ (bogovskiiRawAdj (d.bump i) Ψ) := fun i ↦
    contDiff_bogovskiiRawAdj (d.hbump_cd i) (d.hasCompactSupport_bump i) hΨ
  constructor
  · -- Estimate `eLpNorm (d.bogovskiiAnnAdj Ψ) p μB`.
    refine hsum_combine (fun i y ↦ (d.η i y : ℂ) * bogovskiiRawAdj (d.bump i) Ψ y -
        (if i = d.root then 0 else
          (d.treeWeight i y : ℂ) * ∫ z : Euclid3, (d.φ i z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) +
        ∑ c ∈ d.children i,
          (d.treeWeight c y : ℂ) * ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z)
      (Mmax + 2 * KL) (by positivity) (by linarith)
      (fun i ↦ by
        refine (((Complex.continuous_ofReal.comp (d.hη_cd i).continuous).mul
          (hA_cd i).continuous).sub ?_).add ?_
        · by_cases hi : i = d.root
          · simp only [hi, ↓reduceIte]; exact continuous_const
          · simp only [hi, ↓reduceIte]
            exact (Complex.continuous_ofReal.comp (d.contDiff_treeWeight i).continuous).mul
              continuous_const
        · exact (ContDiff.sum fun c _ ↦
            (Complex.ofRealCLM.contDiff.comp (d.contDiff_treeWeight c)).mul
              contDiff_const).continuous)
      (fun i ↦ by
        have h1 : eLpNorm (fun y ↦ (d.η i y : ℂ) * bogovskiiRawAdj (d.bump i) Ψ y) p μB ≤
            ENNReal.ofReal (Mη i * Ci i) * eLpNorm Ψ p μB := by
          rw [ENNReal.ofReal_mul (hMη0 i), mul_assoc]
          exact (hmul_ball (d.η i) _ (Mη i) (d.hη_cd i).continuous (hA_cd i).continuous
            (hMη0 i) (hMη_val i)).trans (by gcongr; exact (hCi i Ψ hΨ hΨs hΨR).1)
        have h2 : eLpNorm (fun y ↦ if i = d.root then (0 : ℂ) else (d.treeWeight i y : ℂ) *
              ∫ z : Euclid3, (d.φ i z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) p μB ≤
            ENNReal.ofReal (KL * Ci i) * eLpNorm Ψ p μB := by
          by_cases hi : i = d.root
          · simp [hi]
          · simp only [hi, ↓reduceIte]
            exact (htw_term i i (d.treeWeight i) (hLtw_val i)).trans
              (by have := (hCi_pos i).le; gcongr; exact hKL_le i)
        have h3 := hchildren_bd i (fun c ↦ d.treeWeight c)
          (fun c ↦ (d.contDiff_treeWeight c).continuous) (fun c ↦ hLtw_val c)
        calc eLpNorm (fun y ↦ (d.η i y : ℂ) * bogovskiiRawAdj (d.bump i) Ψ y -
                (if i = d.root then 0 else (d.treeWeight i y : ℂ) *
                  ∫ z : Euclid3, (d.φ i z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) +
                ∑ c ∈ d.children i, (d.treeWeight c y : ℂ) *
                  ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) p μB
            ≤ eLpNorm (fun y ↦ (d.η i y : ℂ) * bogovskiiRawAdj (d.bump i) Ψ y) p μB +
                eLpNorm (fun y ↦ if i = d.root then (0 : ℂ) else (d.treeWeight i y : ℂ) *
                  ∫ z : Euclid3, (d.φ i z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) p μB +
                eLpNorm (fun y ↦ ∑ c ∈ d.children i, (d.treeWeight c y : ℂ) *
                  ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) p μB := by
              have heq : (fun y ↦ (d.η i y : ℂ) * bogovskiiRawAdj (d.bump i) Ψ y -
                  (if i = d.root then 0 else (d.treeWeight i y : ℂ) *
                    ∫ z : Euclid3, (d.φ i z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) +
                  ∑ c ∈ d.children i, (d.treeWeight c y : ℂ) *
                    ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) =
                  ((fun y ↦ (d.η i y : ℂ) * bogovskiiRawAdj (d.bump i) Ψ y) -
                    (fun y ↦ if i = d.root then 0 else (d.treeWeight i y : ℂ) *
                      ∫ z : Euclid3, (d.φ i z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z)) +
                  (fun y ↦ ∑ c ∈ d.children i, (d.treeWeight c y : ℂ) *
                    ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) := rfl
              rw [heq]
              exact (eLpNorm_add_le hp1).trans (add_le_add (eLpNorm_sub_le hp1) le_rfl)
          _ ≤ ENNReal.ofReal (Mη i * Ci i) * eLpNorm Ψ p μB +
                ENNReal.ofReal (KL * Ci i) * eLpNorm Ψ p μB +
                ENNReal.ofReal (KL * Ci i) * eLpNorm Ψ p μB := by gcongr
          _ = ENNReal.ofReal ((Mη i + 2 * KL) * Ci i) * eLpNorm Ψ p μB := by
              have hM0i := hMη0 i; have hCi0 := (hCi_pos i).le
              rw [show (Mη i + 2 * KL) * Ci i = Mη i * Ci i + KL * Ci i + KL * Ci i by ring,
                ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_add (by positivity) (by positivity)]
              ring
          _ ≤ ENNReal.ofReal ((Mmax + 2 * KL) * Ci i) * eLpNorm Ψ p μB := by
              have := (hCi_pos i).le; gcongr; exact hMle i)
  · -- Estimate `eLpNorm (partialDerivComplex k (d.bogovskiiAnnAdj Ψ)) p μB`.
    intro k
    have hder_eq : partialDerivComplex k (d.bogovskiiAnnAdj Ψ) = fun y ↦
        ∑ i : Fin d.N,
          (((partialDerivReal k (d.η i) y : ℂ) * bogovskiiRawAdj (d.bump i) Ψ y +
              (d.η i y : ℂ) * partialDerivComplex k (bogovskiiRawAdj (d.bump i) Ψ) y) -
            (if i = d.root then (0 : ℂ) else
              (partialDerivReal k (d.treeWeight i) y : ℂ) *
                ∫ z : Euclid3, (d.φ i z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) +
            ∑ c ∈ d.children i,
              (partialDerivReal k (d.treeWeight c) y : ℂ) *
                ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) := by
      ext y
      have htw_der : ∀ (j : Fin d.N) (a : ℂ),
          partialDerivComplex k (fun x ↦ (d.treeWeight j x : ℂ) * a) y =
            (partialDerivReal k (d.treeWeight j) y : ℂ) * a := fun j a ↦ by
        have hcd_j : HasFDerivAt (fun x : Euclid3 ↦ (d.treeWeight j x : ℂ))
            (Complex.ofRealCLM.comp (fderiv ℝ (d.treeWeight j) y)) y :=
          Complex.ofRealCLM.hasFDerivAt.comp y
            ((d.contDiff_treeWeight j).differentiable (by simp)).differentiableAt.hasFDerivAt
        rw [partialDerivComplex_apply, (hcd_j.mul_const a).fderiv]
        simp [partialDerivReal_apply, mul_comm]
      have hterm_cd : ∀ i : Fin d.N, ContDiff ℝ ∞ (fun x : Euclid3 ↦
          (d.η i x : ℂ) * bogovskiiRawAdj (d.bump i) Ψ x -
            (if i = d.root then (0 : ℂ) else (d.treeWeight i x : ℂ) *
              ∫ z : Euclid3, (d.φ i z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) +
            ∑ c ∈ d.children i, (d.treeWeight c x : ℂ) *
              ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) := fun i ↦ by
        refine (((Complex.ofRealCLM.contDiff.comp (d.hη_cd i)).mul (hA_cd i)).sub ?_).add ?_
        · by_cases hi : i = d.root
          · simp only [hi, ↓reduceIte]; exact contDiff_const
          · simp only [hi, ↓reduceIte]
            exact (Complex.ofRealCLM.contDiff.comp (d.contDiff_treeWeight i)).mul contDiff_const
        · exact ContDiff.sum fun c _ ↦
            (Complex.ofRealCLM.contDiff.comp (d.contDiff_treeWeight c)).mul contDiff_const
      have hfn : d.bogovskiiAnnAdj Ψ = ∑ i : Fin d.N, fun x : Euclid3 ↦
          (d.η i x : ℂ) * bogovskiiRawAdj (d.bump i) Ψ x -
            (if i = d.root then (0 : ℂ) else (d.treeWeight i x : ℂ) *
              ∫ z : Euclid3, (d.φ i z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) +
            ∑ c ∈ d.children i, (d.treeWeight c x : ℂ) *
              ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z := by
        ext x; simp [bogovskiiAnnAdj_apply]
      rw [hfn, partialDerivComplex_apply,
        fderiv_sum fun i _ ↦ ((hterm_cd i).differentiable (by simp)).differentiableAt,
        sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1_cd : ContDiff ℝ ∞ (fun x : Euclid3 ↦
          (d.η i x : ℂ) * bogovskiiRawAdj (d.bump i) Ψ x) :=
        (Complex.ofRealCLM.contDiff.comp (d.hη_cd i)).mul (hA_cd i)
      have h2_cd : ContDiff ℝ ∞ (fun x : Euclid3 ↦ if i = d.root then (0 : ℂ) else
          (d.treeWeight i x : ℂ) *
            ∫ z : Euclid3, (d.φ i z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) := by
        by_cases hi : i = d.root
        · simp only [hi, ↓reduceIte]; exact contDiff_const
        · simp only [hi, ↓reduceIte]
          exact (Complex.ofRealCLM.contDiff.comp (d.contDiff_treeWeight i)).mul contDiff_const
      have h3_cd : ∀ c ∈ d.children i, ContDiff ℝ ∞ (fun x : Euclid3 ↦
          (d.treeWeight c x : ℂ) * ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) :=
        fun c _ ↦ (Complex.ofRealCLM.contDiff.comp (d.contDiff_treeWeight c)).mul contDiff_const
      have h3_sum_cd : ContDiff ℝ ∞ (∑ c ∈ d.children i, fun x : Euclid3 ↦
          (d.treeWeight c x : ℂ) *
            ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) := by
        have heq : (∑ c ∈ d.children i, fun x : Euclid3 ↦ (d.treeWeight c x : ℂ) *
              ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) =
            fun x ↦ ∑ c ∈ d.children i, (d.treeWeight c x : ℂ) *
              ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z := by ext x; simp
        rw [heq]; exact ContDiff.sum fun c hc ↦ h3_cd c hc
      have hsplit : (fun x : Euclid3 ↦ (d.η i x : ℂ) * bogovskiiRawAdj (d.bump i) Ψ x -
            (if i = d.root then (0 : ℂ) else (d.treeWeight i x : ℂ) *
              ∫ z : Euclid3, (d.φ i z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) +
            ∑ c ∈ d.children i, (d.treeWeight c x : ℂ) *
              ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) =
          ((fun x ↦ (d.η i x : ℂ) * bogovskiiRawAdj (d.bump i) Ψ x) -
            (fun x ↦ if i = d.root then (0 : ℂ) else (d.treeWeight i x : ℂ) *
              ∫ z : Euclid3, (d.φ i z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z)) +
          ∑ c ∈ d.children i, fun x ↦ (d.treeWeight c x : ℂ) *
            ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z := by
        ext x; simp
      have h12_diff : DifferentiableAt ℝ
          ((fun x ↦ (d.η i x : ℂ) * bogovskiiRawAdj (d.bump i) Ψ x) -
            (fun x ↦ if i = d.root then (0 : ℂ) else (d.treeWeight i x : ℂ) *
              ∫ z : Euclid3, (d.φ i z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z)) y :=
        ((h1_cd.differentiable (by simp)).differentiableAt).sub
          ((h2_cd.differentiable (by simp)).differentiableAt)
      rw [hsplit,
        fderiv_add h12_diff ((h3_sum_cd.differentiable (by simp)).differentiableAt),
        fderiv_sub ((h1_cd.differentiable (by simp)).differentiableAt)
          ((h2_cd.differentiable (by simp)).differentiableAt),
        fderiv_sum fun c hc ↦ ((h3_cd c hc).differentiable (by simp)).differentiableAt]
      simp only [add_apply, sub_apply, sum_apply]
      congr 1
      · congr 1
        · exact partialDerivComplex_real_mul (d.hη_cd i) (hA_cd i) k y
        · by_cases hi : i = d.root
          · simp [hi]
          · simp only [hi, ↓reduceIte]
            exact htw_der i _
      · exact Finset.sum_congr rfl fun c _ ↦ htw_der c _
    rw [hder_eq]
    refine hsum_combine _ (2 * Mmax + 2 * KL) (by positivity) le_rfl
      (fun i ↦ by
        refine ((((Complex.continuous_ofReal.comp
          (contDiff_partialDerivReal k (d.hη_cd i)).continuous).mul
          (hA_cd i).continuous).add
          ((Complex.continuous_ofReal.comp (d.hη_cd i).continuous).mul
            (contDiff_partialDerivComplex k (hA_cd i)).continuous)).sub ?_).add ?_
        · by_cases hi : i = d.root
          · simp only [hi, ↓reduceIte]; exact continuous_const
          · simp only [hi, ↓reduceIte]
            exact (Complex.continuous_ofReal.comp
              (contDiff_partialDerivReal k (d.contDiff_treeWeight i)).continuous).mul
              continuous_const
        · exact (ContDiff.sum fun c _ ↦
            (Complex.ofRealCLM.contDiff.comp
              (contDiff_partialDerivReal k (d.contDiff_treeWeight c))).mul
              contDiff_const).continuous)
      (fun i ↦ by
        have h1a : eLpNorm (fun y ↦ (partialDerivReal k (d.η i) y : ℂ) *
              bogovskiiRawAdj (d.bump i) Ψ y) p μB ≤
            ENNReal.ofReal (Mη i * Ci i) * eLpNorm Ψ p μB := by
          rw [ENNReal.ofReal_mul (hMη0 i), mul_assoc]
          exact (hmul_ball _ _ (Mη i) (contDiff_partialDerivReal k (d.hη_cd i)).continuous
            (hA_cd i).continuous (hMη0 i) (hMη_der i k)).trans
            (by gcongr; exact (hCi i Ψ hΨ hΨs hΨR).1)
        have h1b : eLpNorm (fun y ↦ (d.η i y : ℂ) *
              partialDerivComplex k (bogovskiiRawAdj (d.bump i) Ψ) y) p μB ≤
            ENNReal.ofReal (Mη i * Ci i) * eLpNorm Ψ p μB := by
          rw [ENNReal.ofReal_mul (hMη0 i), mul_assoc]
          exact (hmul_ball _ _ (Mη i) (d.hη_cd i).continuous
            (contDiff_partialDerivComplex k (hA_cd i)).continuous (hMη0 i) (hMη_val i)).trans
            (by gcongr; exact (hCi i Ψ hΨ hΨs hΨR).2 k)
        have h2 : eLpNorm (fun y ↦ if i = d.root then (0 : ℂ) else
              (partialDerivReal k (d.treeWeight i) y : ℂ) *
                ∫ z : Euclid3, (d.φ i z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) p μB ≤
            ENNReal.ofReal (KL * Ci i) * eLpNorm Ψ p μB := by
          by_cases hi : i = d.root
          · simp [hi]
          · simp only [hi, ↓reduceIte]
            exact (htw_term i i (partialDerivReal k (d.treeWeight i)) (hLtw_der i k)).trans
              (by have := (hCi_pos i).le; gcongr; exact hKL_le i)
        have h3 := hchildren_bd i (fun c ↦ partialDerivReal k (d.treeWeight c))
          (fun c ↦ (contDiff_partialDerivReal k (d.contDiff_treeWeight c)).continuous)
          (fun c ↦ hLtw_der c k)
        calc eLpNorm (fun y ↦
                ((partialDerivReal k (d.η i) y : ℂ) * bogovskiiRawAdj (d.bump i) Ψ y +
                  (d.η i y : ℂ) * partialDerivComplex k (bogovskiiRawAdj (d.bump i) Ψ) y) -
                (if i = d.root then (0 : ℂ) else
                  (partialDerivReal k (d.treeWeight i) y : ℂ) *
                    ∫ z : Euclid3, (d.φ i z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) +
                ∑ c ∈ d.children i, (partialDerivReal k (d.treeWeight c) y : ℂ) *
                  ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) p μB
            ≤ eLpNorm (fun y ↦ (partialDerivReal k (d.η i) y : ℂ) *
                  bogovskiiRawAdj (d.bump i) Ψ y) p μB +
                eLpNorm (fun y ↦ (d.η i y : ℂ) *
                  partialDerivComplex k (bogovskiiRawAdj (d.bump i) Ψ) y) p μB +
                eLpNorm (fun y ↦ if i = d.root then (0 : ℂ) else
                  (partialDerivReal k (d.treeWeight i) y : ℂ) *
                    ∫ z : Euclid3, (d.φ i z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) p μB +
                eLpNorm (fun y ↦ ∑ c ∈ d.children i, (partialDerivReal k (d.treeWeight c) y : ℂ) *
                  ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) p μB := by
              have heq : (fun y ↦
                  ((partialDerivReal k (d.η i) y : ℂ) * bogovskiiRawAdj (d.bump i) Ψ y +
                    (d.η i y : ℂ) * partialDerivComplex k (bogovskiiRawAdj (d.bump i) Ψ) y) -
                  (if i = d.root then (0 : ℂ) else
                    (partialDerivReal k (d.treeWeight i) y : ℂ) *
                      ∫ z : Euclid3, (d.φ i z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) +
                  ∑ c ∈ d.children i, (partialDerivReal k (d.treeWeight c) y : ℂ) *
                    ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) =
                  (((fun y ↦ (partialDerivReal k (d.η i) y : ℂ) *
                      bogovskiiRawAdj (d.bump i) Ψ y) +
                    (fun y ↦ (d.η i y : ℂ) *
                      partialDerivComplex k (bogovskiiRawAdj (d.bump i) Ψ) y)) -
                  (fun y ↦ if i = d.root then (0 : ℂ) else
                    (partialDerivReal k (d.treeWeight i) y : ℂ) *
                      ∫ z : Euclid3, (d.φ i z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z)) +
                  (fun y ↦ ∑ c ∈ d.children i, (partialDerivReal k (d.treeWeight c) y : ℂ) *
                    ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) := rfl
              rw [heq]
              exact (eLpNorm_add_le hp1).trans
                (add_le_add ((eLpNorm_sub_le hp1).trans
                  (add_le_add (eLpNorm_add_le hp1) le_rfl)) le_rfl)
          _ ≤ ENNReal.ofReal (Mη i * Ci i) * eLpNorm Ψ p μB +
                ENNReal.ofReal (Mη i * Ci i) * eLpNorm Ψ p μB +
                ENNReal.ofReal (KL * Ci i) * eLpNorm Ψ p μB +
                ENNReal.ofReal (KL * Ci i) * eLpNorm Ψ p μB := by gcongr
          _ = ENNReal.ofReal ((2 * Mη i + 2 * KL) * Ci i) * eLpNorm Ψ p μB := by
              have hM0i := hMη0 i; have hCi0 := (hCi_pos i).le
              rw [show (2 * Mη i + 2 * KL) * Ci i =
                  Mη i * Ci i + Mη i * Ci i + KL * Ci i + KL * Ci i by ring,
                ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_add (by positivity) (by positivity)]
              ring
          _ ≤ ENNReal.ofReal ((2 * Mmax + 2 * KL) * Ci i) * eLpNorm Ψ p μB := by
              have := (hCi_pos i).le; gcongr; exact hMle i)

end AnnularStarCover

end TauCeti.PDE

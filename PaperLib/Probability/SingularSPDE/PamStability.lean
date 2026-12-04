module

public import PaperLib.Probability.SingularSPDE.PamLocalSol

/-!
# Local Lipschitz Stability in Enhanced Noise for 2D PAM

Under standard Lean axioms, quantitative Lipschitz dependence of local 2D PAM paracontrolled mild
solutions on the
initial datum $u_0 \in \mathcal{C}^\alpha(\mathbb{T}^2)$ and enhanced noise pair
$(\xi, \Xi) \in \mathcal{C}^{\alpha - 2}(\mathbb{T}^2) \times
\mathcal{C}^{2\alpha - 2}(\mathbb{T}^2)$.
-/

@[expose] public section

open Filter MeasureTheory Topology UnitAddTorus
open scoped ContDiff

namespace ProbabilityTheory

/-! ### Local Lipschitz Stability in `(u₀, ξ, Ξ)` -/

section LocalLipschitz

/-- Congruence of `IsPamBoundedPair` along functions agreeing on $[0, T_0]$ and $(0, T_0]$. -/
theorem isPamBoundedPair_congr {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ} {α T₀ B : ℝ}
    {u uS u' uS' : ℝ → TorusDistribution 2}
    (hbd : IsPamBoundedPair χ ϱ α T₀ B u uS)
    (hu : Set.EqOn u u' (Set.Icc 0 T₀)) (huS : Set.EqOn uS uS' (Set.Ioc 0 T₀)) :
    IsPamBoundedPair χ ϱ α T₀ B u' uS' :=
  ⟨fun t ht ↦ by rw [← hu ht]; exact hbd.1 t ht,
    fun s hs t ht y ↦ by rw [← hu ht, ← hu hs]; exact hbd.2.1 s hs t ht y,
    fun t ht ↦ by rw [← huS ht]; exact hbd.2.2 t ht⟩

private lemma pamNoiseDiff_pieces {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T₀ M : ℝ}
    (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT₀ : 0 < T₀) (hM : 0 ≤ M)
    {ξ₁ Ξ₁ ξ₂ Ξ₂ : TorusDistribution 2}
    (hE₁ : IsPamEnhancedNoise χ ϱ α ξ₁ Ξ₁) (hE₂ : IsPamEnhancedNoise χ ϱ α ξ₂ Ξ₂)
    {u uS : ℝ → TorusDistribution 2}
    (hr : IsPamRegPair χ ϱ α T₀ u uS) (hbd : IsPamBoundedPair χ ϱ α T₀ M u uS) :
    let X₁ := torusBesselInv ξ₁
    let X₂ := torusBesselInv ξ₂
    let dξ := ξ₁ - ξ₂
    let dX := torusBesselInv dξ
    let wRem := fun s ↦ pamRem₁ χ ϱ X₁ ξ₁ Ξ₁ (u s) - pamRem₁ χ ϱ X₂ ξ₂ Ξ₂ (u s)
    (∀ t ∈ Set.Icc 0 T₀,
      HasTorusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) dξ) t ∧
      HasTorusDuhamelIntegral wRem t ∧
      HasTorusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uS s) dξ) t ∧
      pamPicardLin χ ϱ ξ₁ Ξ₁ u uS t - pamPicardLin χ ϱ ξ₂ Ξ₂ u uS t =
        torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) dξ) t +
        torusDuhamelIntegral wRem t +
        torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uS s) dξ) t ∧
      pamPicardLinSharp χ ϱ ξ₁ Ξ₁ u uS t - pamPicardLinSharp χ ϱ ξ₂ Ξ₂ u uS t =
        (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) dξ) t -
          torusParaproduct χ ϱ (u t) dX) +
        torusDuhamelIntegral wRem t +
        torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uS s) dξ) t) ∧
    (∀ s ∈ Set.Icc 0 T₀, ∀ τ : ℝ, 0 ≤ τ → s + τ ≤ T₀ →
      HasTorusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (s + r)) dξ) τ ∧
      HasTorusDuhamelIntegral (fun r ↦ wRem (s + r)) τ ∧
      HasTorusDuhamelIntegral (fun r ↦ torusResonant χ ϱ (uS (s + r)) dξ) τ ∧
      (pamPicardLin χ ϱ ξ₁ Ξ₁ u uS (s + τ) - pamPicardLin χ ϱ ξ₂ Ξ₂ u uS (s + τ)) -
          (pamPicardLin χ ϱ ξ₁ Ξ₁ u uS s - pamPicardLin χ ϱ ξ₂ Ξ₂ u uS s) =
        (torusHeatSemigroup τ
          (pamPicardLin χ ϱ ξ₁ Ξ₁ u uS s - pamPicardLin χ ϱ ξ₂ Ξ₂ u uS s) -
          (pamPicardLin χ ϱ ξ₁ Ξ₁ u uS s - pamPicardLin χ ϱ ξ₂ Ξ₂ u uS s)) +
        (torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (s + r)) dξ) τ +
          torusDuhamelIntegral (fun r ↦ wRem (s + r)) τ +
          torusDuhamelIntegral (fun r ↦ torusResonant χ ϱ (uS (s + r)) dξ) τ)) := by
  intro X₁ X₂ dξ dX wRem
  have hp1 := pamPieces_cont_and_hasDuhamel hLP hα_lo hα_hi hT₀ hM hM hE₁ hr hbd.1 hbd.2.2
  have hp2 := pamPieces_cont_and_hasDuhamel hLP hα_lo hα_hi hT₀ hM hM hE₂ hr hbd.1 hbd.2.2
  have hdX_eq : dX = X₁ - X₂ := torusBesselInv_sub ξ₁ ξ₂
  have h3α : 0 < 2 * α + (α - 2) := by linarith
  refine ⟨fun t ht ↦ ?_, fun s hs τ hτ hsτ ↦ ?_⟩
  · have h1 := hp1.2.2.2.1 t ht
    have h2 := hp2.2.2.2.1 t ht
    have hpeq : Set.EqOn
        (fun s ↦ torusParaproduct χ ϱ (u s) ξ₁ - torusParaproduct χ ϱ (u s) ξ₂)
        (fun s ↦ torusParaproduct χ ϱ (u s) dξ) (Set.Ioc 0 t) := fun s hs ↦
      (torusParaproduct_sub_right hLP (hbd.1 s ⟨hs.1.le, hs.2.trans ht.2⟩).1 hE₁.1 hE₂.1).symm
    have hreq : Set.EqOn
        (fun s ↦ torusResonant χ ϱ (uS s) ξ₁ - torusResonant χ ϱ (uS s) ξ₂)
        (fun s ↦ torusResonant χ ϱ (uS s) dξ) (Set.Ioc 0 t) := fun s hs ↦
      (torusResonant_sub_right hLP h3α (hbd.2.2 s ⟨hs.1, hs.2.trans ht.2⟩).1 hE₁.1 hE₂.1).symm
    have hh1 := hasTorusDuhamelIntegral_congr hpeq (hasTorusDuhamelIntegral_sub h1.1 h2.1)
    have hh2 := hasTorusDuhamelIntegral_sub h1.2.1 h2.2.1
    have hh3 := hasTorusDuhamelIntegral_congr hreq (hasTorusDuhamelIntegral_sub h1.2.2.1 h2.2.2.1)
    have heq1 : torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) dξ) t =
        torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ₁) t -
          torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ₂) t := by
      rw [← torusDuhamelIntegral_congr hpeq (hasTorusDuhamelIntegral_sub h1.1 h2.1),
        torusDuhamelIntegral_sub h1.1 h2.1]
    have heq2 : torusDuhamelIntegral wRem t =
        torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ X₁ ξ₁ Ξ₁ (u s)) t -
          torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ X₂ ξ₂ Ξ₂ (u s)) t :=
      torusDuhamelIntegral_sub h1.2.1 h2.2.1
    have heq3 : torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uS s) dξ) t =
        torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uS s) ξ₁) t -
          torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uS s) ξ₂) t := by
      rw [← torusDuhamelIntegral_congr hreq (hasTorusDuhamelIntegral_sub h1.2.2.1 h2.2.2.1),
        torusDuhamelIntegral_sub h1.2.2.1 h2.2.2.1]
    have hlin : pamPicardLin χ ϱ ξ₁ Ξ₁ u uS t - pamPicardLin χ ϱ ξ₂ Ξ₂ u uS t =
        torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) dξ) t +
        torusDuhamelIntegral wRem t +
        torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uS s) dξ) t := by
      rw [h1.2.2.2.2, h2.2.2.2.2, heq1, heq2, heq3]; abel
    refine ⟨hh1, hh2, hh3, hlin, ?_⟩
    rw [pamPicardLinSharp_apply, pamPicardLinSharp_apply]
    have hpX : torusParaproduct χ ϱ (u t) dX =
        torusParaproduct χ ϱ (u t) X₁ - torusParaproduct χ ϱ (u t) X₂ := by
      rw [hdX_eq]; exact torusParaproduct_sub_right hLP (hbd.1 t ht).1 hE₁.2.1 hE₂.2.1
    calc (pamPicardLin χ ϱ ξ₁ Ξ₁ u uS t - torusParaproduct χ ϱ (u t) X₁) -
          (pamPicardLin χ ϱ ξ₂ Ξ₂ u uS t - torusParaproduct χ ϱ (u t) X₂)
        = (pamPicardLin χ ϱ ξ₁ Ξ₁ u uS t - pamPicardLin χ ϱ ξ₂ Ξ₂ u uS t) -
          (torusParaproduct χ ϱ (u t) X₁ - torusParaproduct χ ϱ (u t) X₂) := by abel
      _ = (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) dξ) t -
            torusParaproduct χ ϱ (u t) dX) +
          torusDuhamelIntegral wRem t +
          torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uS s) dξ) t := by
            rw [hlin, ← hpX]; abel
  · have hsh1 := hp1.2.2.2.2.1 s hs τ hτ hsτ
    have hsh2 := hp2.2.2.2.2.1 s hs τ hτ hsτ
    have hpeq : Set.EqOn
        (fun r ↦ torusParaproduct χ ϱ (u (s + r)) ξ₁ - torusParaproduct χ ϱ (u (s + r)) ξ₂)
        (fun r ↦ torusParaproduct χ ϱ (u (s + r)) dξ) (Set.Ioc 0 τ) := fun r hr ↦
      (torusParaproduct_sub_right hLP
        (hbd.1 (s + r) ⟨by linarith [hs.1, hr.1], by linarith [hr.2]⟩).1 hE₁.1 hE₂.1).symm
    have hreq : Set.EqOn
        (fun r ↦ torusResonant χ ϱ (uS (s + r)) ξ₁ - torusResonant χ ϱ (uS (s + r)) ξ₂)
        (fun r ↦ torusResonant χ ϱ (uS (s + r)) dξ) (Set.Ioc 0 τ) := fun r hr ↦
      (torusResonant_sub_right hLP h3α
        (hbd.2.2 (s + r) ⟨by linarith [hs.1, hr.1], by linarith [hr.2]⟩).1 hE₁.1 hE₂.1).symm
    have hh1 := hasTorusDuhamelIntegral_congr hpeq (hasTorusDuhamelIntegral_sub hsh1.1 hsh2.1)
    have hh2 := hasTorusDuhamelIntegral_sub hsh1.2.1 hsh2.2.1
    have hh3 := hasTorusDuhamelIntegral_congr hreq
      (hasTorusDuhamelIntegral_sub hsh1.2.2.1 hsh2.2.2.1)
    refine ⟨hh1, hh2, hh3, ?_⟩
    have hstC : s + τ ∈ Set.Icc 0 T₀ := ⟨by linarith [hs.1], hsτ⟩
    have hadd1 := torusDuhamelIntegral_add_time hs.1 hτ (hp1.2.2.2.1 (s + τ) hstC).2.2.2.1
      (hp1.2.2.2.1 s hs).2.2.2.1 hsh1.2.2.2.1
    have hadd2 := torusDuhamelIntegral_add_time hs.1 hτ (hp2.2.2.2.1 (s + τ) hstC).2.2.2.1
      (hp2.2.2.2.1 s hs).2.2.2.1 hsh2.2.2.2.1
    have heq1 : torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (s + r)) dξ) τ =
        torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (s + r)) ξ₁) τ -
          torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (s + r)) ξ₂) τ := by
      rw [← torusDuhamelIntegral_congr hpeq (hasTorusDuhamelIntegral_sub hsh1.1 hsh2.1),
        torusDuhamelIntegral_sub hsh1.1 hsh2.1]
    have heq2 : torusDuhamelIntegral (fun r ↦ wRem (s + r)) τ =
        torusDuhamelIntegral (fun r ↦ pamRem₁ χ ϱ X₁ ξ₁ Ξ₁ (u (s + r))) τ -
          torusDuhamelIntegral (fun r ↦ pamRem₁ χ ϱ X₂ ξ₂ Ξ₂ (u (s + r))) τ :=
      torusDuhamelIntegral_sub hsh1.2.1 hsh2.2.1
    have heq3 : torusDuhamelIntegral (fun r ↦ torusResonant χ ϱ (uS (s + r)) dξ) τ =
        torusDuhamelIntegral (fun r ↦ torusResonant χ ϱ (uS (s + r)) ξ₁) τ -
          torusDuhamelIntegral (fun r ↦ torusResonant χ ϱ (uS (s + r)) ξ₂) τ := by
      rw [← torusDuhamelIntegral_congr hreq (hasTorusDuhamelIntegral_sub hsh1.2.2.1 hsh2.2.2.1),
        torusDuhamelIntegral_sub hsh1.2.2.1 hsh2.2.2.1]
    rw [pamPicardLin_apply, pamPicardLin_apply, pamPicardLin_apply, pamPicardLin_apply,
      hadd1, hadd2, hsh1.2.2.2.2, hsh2.2.2.2.2, torusHeatSemigroup_sub, heq1, heq2, heq3]
    abel

private lemma pamRem₁_noise_diff_bound {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {α R M Cdiff Cb : ℝ} (hCdiff : 0 ≤ Cdiff) (hCb : 0 ≤ Cb)
    {X₁ ξ₁ Ξ₁ X₂ ξ₂ Ξ₂ u : TorusDistribution 2}
    (h1 : torusBesovNorm χ ϱ (2 * α - 2) (pamRem₁ χ ϱ X₁ ξ₁ Ξ₁ u - pamRem₁ χ ϱ X₂ ξ₂ Ξ₂ u) ≤
      Cdiff * (1 + max R M) ^ 2 *
        (torusBesovNorm χ ϱ α (u - u) + torusBesovNorm χ ϱ α (X₁ - X₂) +
          torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂) + torusBesovNorm χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂)))
    (hbX : torusBesovNorm χ ϱ α (X₁ - X₂) ≤ Cb * torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂)) :
    torusBesovNorm χ ϱ (2 * α - 2) (pamRem₁ χ ϱ X₁ ξ₁ Ξ₁ u - pamRem₁ χ ϱ X₂ ξ₂ Ξ₂ u) ≤
      Cdiff * (1 + max R M) ^ 2 * (1 + Cb) *
        (torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂) + torusBesovNorm χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂)) := by
  rw [sub_self, torusBesovNorm_zero, zero_add] at h1
  have hdξ := torusBesovNorm_nonneg χ ϱ (α - 2) (ξ₁ - ξ₂)
  have hdΞ := torusBesovNorm_nonneg χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂)
  have hsum : torusBesovNorm χ ϱ α (X₁ - X₂) + torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂) +
      torusBesovNorm χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂) ≤
      (1 + Cb) * (torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂) +
        torusBesovNorm χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂)) := by nlinarith
  have hfac : 0 ≤ Cdiff * (1 + max R M) ^ 2 := by positivity
  exact (h1.trans (mul_le_mul_of_nonneg_left hsum hfac)).trans_eq (by ring)

private lemma pamNoiseDiff_besselInv_bound {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α Cb : ℝ}
    (hBes : ∀ {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}, IsDyadicLPPartition 2 χ ϱ →
      ∀ (β : ℝ) {u : TorusDistribution 2}, MemTorusBesovHolder χ ϱ β u →
        MemTorusBesovHolder χ ϱ (β + 2) (torusBesselInv u) ∧
        torusBesovNorm χ ϱ (β + 2) (torusBesselInv u) ≤ Cb * torusBesovNorm χ ϱ β u)
    {ξ₁ Ξ₁ ξ₂ Ξ₂ : TorusDistribution 2}
    (hE₁ : IsPamEnhancedNoise χ ϱ α ξ₁ Ξ₁) (hE₂ : IsPamEnhancedNoise χ ϱ α ξ₂ Ξ₂) :
    MemTorusBesovHolder χ ϱ (α - 2) (ξ₁ - ξ₂) ∧
    MemTorusBesovHolder χ ϱ α (torusBesselInv (ξ₁ - ξ₂)) ∧
    torusBesovNorm χ ϱ α (torusBesselInv ξ₁ - torusBesselInv ξ₂) ≤
      Cb * torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂) := by
  have hdξ_mem : MemTorusBesovHolder χ ϱ (α - 2) (ξ₁ - ξ₂) := hE₁.1.sub hE₂.1
  have hbX := hBes hLP (α - 2) hdξ_mem
  rw [show α - 2 + 2 = α by ring] at hbX
  refine ⟨hdξ_mem, hbX.1, ?_⟩
  rw [← torusBesselInv_sub]
  exact hbX.2

private theorem exists_noise_diff_besov_const {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T R M : ℝ}
    (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT : 0 < T) (hR : 0 ≤ R) (hM : 0 ≤ M) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ {T₀ : ℝ}, 0 < T₀ → T₀ ≤ min T 1 →
      ∀ {ξ₁ Ξ₁ ξ₂ Ξ₂ : TorusDistribution 2},
        IsPamEnhancedNoise χ ϱ α ξ₁ Ξ₁ → IsPamEnhancedNoise χ ϱ α ξ₂ Ξ₂ →
        torusBesovNorm χ ϱ (α - 2) ξ₁ ≤ R → torusBesovNorm χ ϱ α (torusBesselInv ξ₁) ≤ R →
        torusBesovNorm χ ϱ (2 * α - 2) Ξ₁ ≤ R →
        torusBesovNorm χ ϱ (α - 2) ξ₂ ≤ R → torusBesovNorm χ ϱ α (torusBesselInv ξ₂) ≤ R →
        torusBesovNorm χ ϱ (2 * α - 2) Ξ₂ ≤ R →
        ∀ {u uS : ℝ → TorusDistribution 2},
          IsPamRegPair χ ϱ α T₀ u uS → IsPamBoundedPair χ ϱ α T₀ M u uS →
          ∀ t ∈ Set.Icc 0 T₀,
            MemTorusBesovHolder χ ϱ α
              (pamPicardLin χ ϱ ξ₁ Ξ₁ u uS t - pamPicardLin χ ϱ ξ₂ Ξ₂ u uS t) ∧
            torusBesovNorm χ ϱ α
              (pamPicardLin χ ϱ ξ₁ Ξ₁ u uS t - pamPicardLin χ ϱ ξ₂ Ξ₂ u uS t) ≤
              C1 * (torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂) +
                torusBesovNorm χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂)) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨Cb, hCb, hBes⟩ := exists_memTorusBesovHolder_besselInv_const
  obtain ⟨Cg2, hCg2, hG2⟩ := exists_duhamel_schauder_gain2_const
  obtain ⟨Cw3, hCw3, hW3⟩ := exists_duhamel_schauder_weighted_const
    (γ := α / 2) (δ := 2 - 2 * α) (T := T) (by linarith) (by linarith) (by linarith) hT
  obtain ⟨Cp, hCp, hPara⟩ := exists_paraproduct_pos_const hLP hα0 (α - 2)
  obtain ⟨Cdiff, hCdiff, hDiff⟩ := exists_pamRem₁_diff_const hLP hα_lo hα_hi
  obtain ⟨Crem, hCrem, hRem⟩ := exists_pamRem₁_const hLP hα_lo hα_hi
  obtain ⟨Cres, hCres, hRes⟩ := exists_resonant_const hLP (α := 2 * α) (β := α - 2) (by linarith)
  let Krm : ℝ := Cdiff * (1 + max R M) ^ 2 * (1 + Cb)
  let C1 : ℝ := 2 * Cg2 * Cp * M + (2 : ℝ) ^ α * 2 * Cg2 * Krm + Cw3 * Cres * M + 1
  have hKrm : 0 ≤ Krm := by positivity
  have hC1 : 0 < C1 := by positivity
  refine ⟨C1, hC1, fun {T₀} hT₀ hT₀m {ξ₁ Ξ₁ ξ₂ Ξ₂} hE₁ hE₂ bξ₁ bX₁ bΞ₁ bξ₂ bX₂ bΞ₂
    {u uS} hr hbd t ht ↦ ?_⟩
  let dξ := ξ₁ - ξ₂
  let dΞ := Ξ₁ - Ξ₂
  let Δ : ℝ := torusBesovNorm χ ϱ (α - 2) dξ + torusBesovNorm χ ϱ (2 * α - 2) dΞ
  have hdξ0 : 0 ≤ torusBesovNorm χ ϱ (α - 2) dξ := torusBesovNorm_nonneg _ _ _ _
  have hdΞ0 : 0 ≤ torusBesovNorm χ ϱ (2 * α - 2) dΞ := torusBesovNorm_nonneg _ _ _ _
  have hΔ0 : 0 ≤ Δ := add_nonneg hdξ0 hdΞ0
  rcases eq_or_lt_of_le ht.1 with rfl | htpos
  · rw [pamPicardLin_zero_time, pamPicardLin_zero_time, sub_self]
    exact ⟨MemTorusBesovHolder.zero _ _ _, by rw [torusBesovNorm_zero]; positivity⟩
  have hT₀T : T₀ ≤ T := hT₀m.trans (min_le_left _ _)
  have hT₀1 : T₀ ≤ 1 := hT₀m.trans (min_le_right _ _)
  have htT : t ≤ T := ht.2.trans hT₀T
  have ht1 : t ≤ 1 := ht.2.trans hT₀1
  obtain ⟨hdξ_mem, _, hbX_diff⟩ := pamNoiseDiff_besselInv_bound hLP hBes hE₁ hE₂
  have hpcs := pamNoiseDiff_pieces hLP hα_lo hα_hi hT₀ hM hE₁ hE₂ hr hbd
  have hht := hpcs.1 t ht
  have hRM : 0 ≤ max R M := le_trans hR (le_max_left _ _)
  -- Piece 1: `I(u ≺ dξ)(t)` in `C^α`
  have hI1 := hG2 hLP (α - 2) ht.1 (by positivity : 0 ≤ Cp * M * Δ) hht.1 fun s hs ↦ by
    have hsC : s ∈ Set.Icc 0 T₀ := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hp := hPara (hbd.1 s hsC).1 hdξ_mem
    refine ⟨hp.1, hp.2.trans ?_⟩
    have hm1 := mul_le_mul_of_nonneg_left (hbd.1 s hsC).2 hCp.le
    have hm2 := mul_le_mul hm1 (le_add_of_nonneg_right hdΞ0) hdξ0 (by positivity)
    exact hm2
  rw [show α - 2 + 2 = α by ring] at hI1
  have hI1_bd : torusBesovNorm χ ϱ α
        (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) dξ) t) ≤
      2 * Cg2 * Cp * M * Δ :=
    (hI1.2.trans (mul_le_mul_of_nonneg_right
      (by nlinarith only [hCg2, ht1] : Cg2 * (t + 1) ≤ 2 * Cg2)
      (by positivity))).trans_eq (by ring)
  -- Piece 2: `I(wRem)(t)` in `C^{2α} ⊂ C^α`
  have hI2 := hG2 hLP (2 * α - 2) ht.1 (by positivity : 0 ≤ Krm * Δ) hht.2.1 fun s hs ↦ by
    have hsC : s ∈ Set.Icc 0 T₀ := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hrm1 := (hRem hE₁.2.1 hE₁.1 hE₁.2.2 (hbd.1 s hsC).1).1
    have hrm2 := (hRem hE₂.2.1 hE₂.1 hE₂.2.2 (hbd.1 s hsC).1).1
    have hrmd := hDiff hRM hE₁.2.1 hE₁.1 hE₁.2.2 (hbd.1 s hsC).1
      hE₂.2.1 hE₂.1 hE₂.2.2 (hbd.1 s hsC).1
      (bX₁.trans (le_max_left _ _)) (bξ₁.trans (le_max_left _ _)) (bΞ₁.trans (le_max_left _ _))
      ((hbd.1 s hsC).2.trans (le_max_right _ _))
      (bX₂.trans (le_max_left _ _)) (bξ₂.trans (le_max_left _ _)) (bΞ₂.trans (le_max_left _ _))
      ((hbd.1 s hsC).2.trans (le_max_right _ _))
    exact ⟨hrm1.sub hrm2, pamRem₁_noise_diff_bound hCdiff.le hCb.le hrmd hbX_diff⟩
  rw [show 2 * α - 2 + 2 = 2 * α by ring] at hI2
  have hI2_mem : MemTorusBesovHolder χ ϱ α
      (torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ (torusBesselInv ξ₁) ξ₁ Ξ₁ (u s) -
        pamRem₁ χ ϱ (torusBesselInv ξ₂) ξ₂ Ξ₂ (u s)) t) := hI2.1.mono (by linarith)
  have hI2_bd : torusBesovNorm χ ϱ α
        (torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ (torusBesselInv ξ₁) ξ₁ Ξ₁ (u s) -
          pamRem₁ χ ϱ (torusBesselInv ξ₂) ξ₂ Ξ₂ (u s)) t) ≤
      (2 : ℝ) ^ α * 2 * Cg2 * Krm * Δ := by
    have hmo := torusBesovNorm_le_of_le (by linarith : α ≤ 2 * α) hI2.1
    rw [show 2 * α - α = α by ring] at hmo
    have hle := hI2.2.trans (mul_le_mul_of_nonneg_right
      (by nlinarith only [hCg2, ht1] : Cg2 * (t + 1) ≤ 2 * Cg2) (by positivity))
    exact (hmo.trans (mul_le_mul_of_nonneg_left hle (by positivity))).trans_eq (by ring)
  -- Piece 3: `I(uS ∘ dξ)(t)` in `C^α`
  have hI3 := hW3 hLP (3 * α - 2) htpos htT (by positivity : 0 ≤ Cres * M * Δ)
    hht.2.2.1 fun s hs ↦ by
      have hsT : s ∈ Set.Ioc 0 T₀ := ⟨hs.1, hs.2.trans ht.2⟩
      have hres := hRes (hbd.2.2 s hsT).1 hdξ_mem
      rw [show 2 * α + (α - 2) = 3 * α - 2 by ring] at hres
      have huS_le : torusBesovNorm χ ϱ (2 * α) (uS s) ≤ M * s ^ (-(α / 2)) := by
        have hm := mul_le_mul_of_nonneg_right (hbd.2.2 s hsT).2
          (Real.rpow_nonneg hs.1.le (-(α / 2)))
        rw [mul_assoc, mul_comm (torusBesovNorm _ _ _ _), ← mul_assoc, ← Real.rpow_add hs.1,
          add_neg_cancel, Real.rpow_zero, one_mul] at hm
        exact hm
      have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left huS_le hCres.le)
        (le_add_of_nonneg_right hdΞ0) hdξ0
        (mul_nonneg hCres.le (mul_nonneg hM (Real.rpow_nonneg hs.1.le (-(α / 2)))))
      exact ⟨hres.2.1, hres.2.2.trans (hm1.trans_eq (by ring))⟩
  rw [show 3 * α - 2 + (2 - 2 * α) = α by ring,
    show 1 - α / 2 - (2 - 2 * α) / 2 = α / 2 by ring] at hI3
  have hI3_bd : torusBesovNorm χ ϱ α
        (torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uS s) dξ) t) ≤
      Cw3 * Cres * M * Δ := by
    have ht_le : t ^ (α / 2) ≤ 1 := Real.rpow_le_one ht.1 ht1 (by linarith)
    have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le hCw3.le)
      (by positivity : 0 ≤ Cres * M * Δ)
    exact (hI3.2.trans hle).trans_eq (by ring)
  rw [hht.2.2.2.1]
  refine ⟨(hI1.1.add hI2_mem).add hI3.1, ?_⟩
  have htri1 := torusBesovNorm_add_le α (hI1.1.add hI2_mem) hI3.1
  have htri2 := torusBesovNorm_add_le α hI1.1 hI2_mem
  have hsum := (htri1.trans (add_le_add htri2 le_rfl)).trans
    (add_le_add (add_le_add hI1_bd hI2_bd) hI3_bd)
  have hfin : 2 * Cg2 * Cp * M * Δ + (2 : ℝ) ^ α * 2 * Cg2 * Krm * Δ + Cw3 * Cres * M * Δ ≤
      C1 * Δ := by dsimp only [C1]; linarith only [hΔ0]
  exact hsum.trans hfin

/-- Convert a weighted `t^(α/2) * ‖w‖_{C^{2α}} ≤ M` bound into `‖w‖_{C^{2α}} ≤ M * t^(-α/2)`. -/
theorem norm_uSharp_le_of_weighted {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {α M s : ℝ} (hs : 0 < s) {w : TorusDistribution 2}
    (h : s ^ (α / 2) * torusBesovNorm χ ϱ (2 * α) w ≤ M) :
    torusBesovNorm χ ϱ (2 * α) w ≤ M * s ^ (-(α / 2)) := by
  have hm := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hs.le (-(α / 2)))
  rw [mul_assoc, mul_comm (torusBesovNorm _ _ _ _), ← mul_assoc, ← Real.rpow_add hs,
    add_neg_cancel, Real.rpow_zero, one_mul] at hm
  exact hm

private theorem exists_noise_diff_holder_const {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T R M : ℝ}
    (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT : 0 < T) (hR : 0 ≤ R) (hM : 0 ≤ M) :
    ∃ C2 : ℝ, 0 < C2 ∧ ∀ {T₀ : ℝ}, 0 < T₀ → T₀ ≤ min T 1 →
      ∀ {ξ₁ Ξ₁ ξ₂ Ξ₂ : TorusDistribution 2},
        IsPamEnhancedNoise χ ϱ α ξ₁ Ξ₁ → IsPamEnhancedNoise χ ϱ α ξ₂ Ξ₂ →
        torusBesovNorm χ ϱ (α - 2) ξ₁ ≤ R → torusBesovNorm χ ϱ α (torusBesselInv ξ₁) ≤ R →
        torusBesovNorm χ ϱ (2 * α - 2) Ξ₁ ≤ R →
        torusBesovNorm χ ϱ (α - 2) ξ₂ ≤ R → torusBesovNorm χ ϱ α (torusBesselInv ξ₂) ≤ R →
        torusBesovNorm χ ϱ (2 * α - 2) Ξ₂ ≤ R →
        ∀ {u uS : ℝ → TorusDistribution 2},
          IsPamRegPair χ ϱ α T₀ u uS → IsPamBoundedPair χ ϱ α T₀ M u uS →
          ∀ s ∈ Set.Icc 0 T₀, ∀ t ∈ Set.Icc 0 T₀, ∀ y : UnitAddTorus (Fin 2),
            ‖torusContinuousRep χ ϱ
                ((pamPicardLin χ ϱ ξ₁ Ξ₁ u uS t - pamPicardLin χ ϱ ξ₂ Ξ₂ u uS t) -
                  (pamPicardLin χ ϱ ξ₁ Ξ₁ u uS s - pamPicardLin χ ϱ ξ₂ Ξ₂ u uS s)) y‖ ≤
              C2 * (torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂) +
                torusBesovNorm χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂)) * |t - s| ^ (α / 2) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨C1, hC1, hB1⟩ := exists_noise_diff_besov_const hLP hα_lo hα_hi hT hR hM
  obtain ⟨Cb, hCb, hBes⟩ := exists_memTorusBesovHolder_besselInv_const
  obtain ⟨Cs, hCs, hSelf⟩ := exists_heat_self_bound_const
  obtain ⟨Cht, hCht, hHt⟩ := exists_heat_time_holder_rep_const hα0 hα_hi
  obtain ⟨Cg2, hCg2, hG2⟩ := exists_duhamel_schauder_gain2_const
  obtain ⟨Cdt, hCdt, hDt⟩ := exists_duhamel_time_holder_rep_const hα0 hα_hi hT
  obtain ⟨Cw2, hCw2, hW2⟩ := exists_duhamel_schauder_weighted_const
    (γ := 0) (δ := 2 - 3 * α / 2) (T := T) zero_lt_one (by linarith) (by linarith) hT
  obtain ⟨Cw3, hCw3, hW3⟩ := exists_duhamel_schauder_weighted_const
    (γ := α / 2) (δ := 0) (T := T) (by linarith) le_rfl (by norm_num) hT
  obtain ⟨Cp, hCp, hPara⟩ := exists_paraproduct_pos_const hLP hα0 (α - 2)
  obtain ⟨Cdiff, hCdiff, hDiff⟩ := exists_pamRem₁_diff_const hLP hα_lo hα_hi
  obtain ⟨Crem, hCrem, hRem⟩ := exists_pamRem₁_const hLP hα_lo hα_hi
  obtain ⟨Cres, hCres, hRes⟩ := exists_resonant_const hLP (α := 2 * α) (β := α - 2) (by linarith)
  have hr2 : (2 : ℝ) ^ (-(α / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hr3 : (2 : ℝ) ^ (-(3 * α - 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let K2 : ℝ := (2 : ℝ) ^ (α / 2) + (1 - (2 : ℝ) ^ (-(α / 2)))⁻¹
  let K3 : ℝ := (2 : ℝ) ^ (3 * α - 2) + (1 - (2 : ℝ) ^ (-(3 * α - 2)))⁻¹
  have hK2 : 0 < K2 := add_pos (by positivity) (inv_pos.mpr (sub_pos.mpr hr2))
  have hK3 : 0 < K3 := add_pos (by positivity) (inv_pos.mpr (sub_pos.mpr hr3))
  let Krm : ℝ := Cdiff * (1 + max R M) ^ 2 * (1 + Cb)
  let C2 : ℝ := Cht * C1 + Cdt * Cp * M + K2 * Cw2 * Krm + K3 * Cw3 * Cres * M + 1
  have hKrm : 0 ≤ Krm := by positivity
  have hC2 : 0 < C2 := by positivity
  refine ⟨C2, hC2, fun {T₀} hT₀ hT₀m {ξ₁ Ξ₁ ξ₂ Ξ₂} hE₁ hE₂ bξ₁ bX₁ bΞ₁ bξ₂ bX₂ bΞ₂
    {u uS} hr hbd ↦ ?_⟩
  have hT₀T : T₀ ≤ T := hT₀m.trans (min_le_left _ _)
  have hT₀1 : T₀ ≤ 1 := hT₀m.trans (min_le_right _ _)
  let E : ℝ → TorusDistribution 2 :=
    fun r ↦ pamPicardLin χ ϱ ξ₁ Ξ₁ u uS r - pamPicardLin χ ϱ ξ₂ Ξ₂ u uS r
  let dξ := ξ₁ - ξ₂
  let Δ : ℝ := torusBesovNorm χ ϱ (α - 2) dξ + torusBesovNorm χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂)
  have hdξ0 : 0 ≤ torusBesovNorm χ ϱ (α - 2) dξ := torusBesovNorm_nonneg _ _ _ _
  have hdΞ0 : 0 ≤ torusBesovNorm χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂) := torusBesovNorm_nonneg _ _ _ _
  have hΔ0 : 0 ≤ Δ := add_nonneg hdξ0 hdΞ0
  obtain ⟨hdξ_mem, _, hbX_diff⟩ := pamNoiseDiff_besselInv_bound hLP hBes hE₁ hE₂
  have hRM : 0 ≤ max R M := le_trans hR (le_max_left _ _)
  let β₀ : ℝ := min (α / 2) (3 * α - 2)
  have hβ₀ : 0 < β₀ := lt_min (by linarith) (by linarith)
  have hpcs := pamNoiseDiff_pieces hLP hα_lo hα_hi hT₀ hM hE₁ hE₂ hr hbd
  have hle : ∀ s ∈ Set.Icc 0 T₀, ∀ t ∈ Set.Icc 0 T₀, s ≤ t → ∀ y : UnitAddTorus (Fin 2),
      ‖torusContinuousRep χ ϱ (E t - E s) y‖ ≤ C2 * Δ * (t - s) ^ (α / 2) := by
    intro s hs t ht hst y
    rcases eq_or_lt_of_le hst with rfl | hlt
    · simp only [sub_self, torusContinuousRep_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg (mul_nonneg hC2.le hΔ0) (Real.rpow_nonneg le_rfl _)
    let τ : ℝ := t - s
    have hτ : 0 < τ := sub_pos.mpr hlt
    have hsτ : s + τ = t := add_sub_cancel s t
    have hτ1 : τ ≤ 1 := (by linarith [hs.1, ht.2] : τ ≤ T₀).trans hT₀1
    have hτT : τ ≤ T := (by linarith [hs.1, ht.2] : τ ≤ T₀).trans hT₀T
    have hsh := hpcs.2 s hs τ hτ.le (by linarith [ht.2])
    have hEs := hB1 hT₀ hT₀m hE₁ hE₂ bξ₁ bX₁ bΞ₁ bξ₂ bX₂ bΞ₂ hr hbd s hs
    -- Term A: `(e^{τΔ} - I)(E s)`
    have hA_mem : MemTorusBesovHolder χ ϱ β₀ (torusHeatSemigroup τ (E s) - E s) :=
      ((hSelf hLP α hτ.le hEs.1).1.sub hEs.1).mono ((min_le_left _ _).trans (by linarith))
    have hA_bd : ‖torusContinuousRep χ ϱ (torusHeatSemigroup τ (E s) - E s) y‖ ≤
        Cht * C1 * Δ * τ ^ (α / 2) := by
      have h1 := hHt hLP le_rfl hτ.le hEs.1 y
      rw [torusHeatSemigroup_zero, sub_zero] at h1
      have h2 := mul_le_mul_of_nonneg_left hEs.2
        (mul_nonneg hCht.le (Real.rpow_nonneg hτ.le (α / 2)))
      linarith
    -- Term B1: `I(r ↦ u (s + r) ≺ dξ)(τ)`
    have hbd1 : ∀ r ∈ Set.Ioc 0 τ,
        MemTorusBesovHolder χ ϱ (α - 2) (torusParaproduct χ ϱ (u (s + r)) dξ) ∧
        torusBesovNorm χ ϱ (α - 2) (torusParaproduct χ ϱ (u (s + r)) dξ) ≤ Cp * M * Δ := by
      intro r hr'
      have hsr : s + r ∈ Set.Icc 0 T₀ := ⟨by linarith [hs.1, hr'.1], by linarith [hr'.2, ht.2]⟩
      have hp := hPara (hbd.1 _ hsr).1 hdξ_mem
      refine ⟨hp.1, hp.2.trans ?_⟩
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hbd.1 _ hsr).2 hCp.le)
        (le_add_of_nonneg_right hdΞ0) hdξ0 (by positivity)
    have hB1_mem : MemTorusBesovHolder χ ϱ β₀
        (torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (s + r)) dξ) τ) := by
      have h := (hG2 hLP (α - 2) hτ.le (by positivity : 0 ≤ Cp * M * Δ) hsh.1 hbd1).1
      rw [show α - 2 + 2 = α by ring] at h
      exact h.mono ((min_le_left _ _).trans (by linarith))
    have hB1_bd : ‖torusContinuousRep χ ϱ
          (torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (s + r)) dξ) τ) y‖ ≤
        Cdt * Cp * M * Δ * τ ^ (α / 2) := by
      have h := hDt hLP hτ.le hτT (by positivity : 0 ≤ Cp * M * Δ) hsh.1 hbd1 y
      linarith
    -- Term B2: `I(r ↦ wRem (s + r))(τ)`
    have hB2_w := hW2 hLP (2 * α - 2) hτ hτT (by positivity : 0 ≤ Krm * Δ) hsh.2.1 fun r hr' ↦ by
      have hsr : s + r ∈ Set.Icc 0 T₀ := ⟨by linarith [hs.1, hr'.1], by linarith [hr'.2, ht.2]⟩
      have hrm1 := (hRem hE₁.2.1 hE₁.1 hE₁.2.2 (hbd.1 _ hsr).1).1
      have hrm2 := (hRem hE₂.2.1 hE₂.1 hE₂.2.2 (hbd.1 _ hsr).1).1
      have hrmd := hDiff hRM hE₁.2.1 hE₁.1 hE₁.2.2 (hbd.1 _ hsr).1
        hE₂.2.1 hE₂.1 hE₂.2.2 (hbd.1 _ hsr).1
        (bX₁.trans (le_max_left _ _)) (bξ₁.trans (le_max_left _ _)) (bΞ₁.trans (le_max_left _ _))
        ((hbd.1 _ hsr).2.trans (le_max_right _ _))
        (bX₂.trans (le_max_left _ _)) (bξ₂.trans (le_max_left _ _)) (bΞ₂.trans (le_max_left _ _))
        ((hbd.1 _ hsr).2.trans (le_max_right _ _))
      refine ⟨hrm1.sub hrm2, ?_⟩
      rw [neg_zero, Real.rpow_zero, mul_one]
      exact pamRem₁_noise_diff_bound hCdiff.le hCb.le hrmd hbX_diff
    rw [show (2 * α - 2) + (2 - 3 * α / 2) = α / 2 by ring,
      show 1 - (0 : ℝ) - (2 - 3 * α / 2) / 2 = 3 * α / 4 by ring] at hB2_w
    have hB2_mem : MemTorusBesovHolder χ ϱ β₀
        (torusDuhamelIntegral (fun r ↦ pamRem₁ χ ϱ (torusBesselInv ξ₁) ξ₁ Ξ₁ (u (s + r)) -
          pamRem₁ χ ϱ (torusBesselInv ξ₂) ξ₂ Ξ₂ (u (s + r))) τ) := hB2_w.1.mono (min_le_left _ _)
    have hB2_bd : ‖torusContinuousRep χ ϱ
          (torusDuhamelIntegral (fun r ↦ pamRem₁ χ ϱ (torusBesselInv ξ₁) ξ₁ Ξ₁ (u (s + r)) -
            pamRem₁ χ ϱ (torusBesselInv ξ₂) ξ₂ Ξ₂ (u (s + r))) τ) y‖ ≤
        K2 * Cw2 * Krm * Δ * τ ^ (α / 2) := by
      have hrp := norm_torusContinuousRep_le (by linarith : 0 < α / 2) hB2_w.1 y
      have hτ_le : τ ^ (3 * α / 4) ≤ τ ^ (α / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hτ hτ1 (by linarith)
      have h1 := hrp.trans (mul_le_mul_of_nonneg_left hB2_w.2 hK2.le)
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le hCw2.le)
          (by positivity : 0 ≤ Krm * Δ)) hK2.le
      linarith
    -- Term B3: `I(r ↦ uS (s + r) ∘ dξ)(τ)`
    have hB3_w := hW3 hLP (3 * α - 2) hτ hτT (by positivity : 0 ≤ Cres * M * Δ)
      hsh.2.2.1 fun r hr' ↦ by
        have hsr : s + r ∈ Set.Ioc 0 T₀ := ⟨by linarith [hs.1, hr'.1], by linarith [hr'.2, ht.2]⟩
        have hres := hRes (hbd.2.2 _ hsr).1 hdξ_mem
        rw [show 2 * α + (α - 2) = 3 * α - 2 by ring] at hres
        have huS_le : torusBesovNorm χ ϱ (2 * α) (uS (s + r)) ≤ M * r ^ (-(α / 2)) :=
          (norm_uSharp_le_of_weighted hsr.1 (hbd.2.2 _ hsr).2).trans
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hr'.1 (by linarith [hs.1]) (by linarith)) hM)
        have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left huS_le hCres.le)
          (le_add_of_nonneg_right hdΞ0) hdξ0
          (mul_nonneg hCres.le (mul_nonneg hM (Real.rpow_nonneg hr'.1.le (-(α / 2)))))
        exact ⟨hres.2.1, hres.2.2.trans (hm1.trans_eq (by ring))⟩
    rw [add_zero, show 1 - α / 2 - (0 : ℝ) / 2 = 1 - α / 2 by ring] at hB3_w
    have hB3_mem : MemTorusBesovHolder χ ϱ β₀
        (torusDuhamelIntegral (fun r ↦ torusResonant χ ϱ (uS (s + r)) dξ) τ) :=
      hB3_w.1.mono (min_le_right _ _)
    have hB3_bd : ‖torusContinuousRep χ ϱ
          (torusDuhamelIntegral (fun r ↦ torusResonant χ ϱ (uS (s + r)) dξ) τ) y‖ ≤
        K3 * Cw3 * Cres * M * Δ * τ ^ (α / 2) := by
      have hrp := norm_torusContinuousRep_le (by linarith : 0 < 3 * α - 2) hB3_w.1 y
      have hτ_le : τ ^ (1 - α / 2) ≤ τ ^ (α / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hτ hτ1 (by linarith)
      have h1 := hrp.trans (mul_le_mul_of_nonneg_left hB3_w.2 hK3.le)
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le hCw3.le)
          (by positivity : 0 ≤ Cres * M * Δ)) hK3.le
      linarith
    have hEt_sub : E t - E s = (torusHeatSemigroup τ (E s) - E s) +
        (torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (s + r)) dξ) τ +
          torusDuhamelIntegral (fun r ↦ pamRem₁ χ ϱ (torusBesselInv ξ₁) ξ₁ Ξ₁ (u (s + r)) -
            pamRem₁ χ ϱ (torusBesselInv ξ₂) ξ₂ Ξ₂ (u (s + r))) τ +
          torusDuhamelIntegral (fun r ↦ torusResonant χ ϱ (uS (s + r)) dξ) τ) := by
      rw [← hsτ]; exact hsh.2.2.2
    rw [hEt_sub, torusContinuousRep_add hβ₀ hA_mem ((hB1_mem.add hB2_mem).add hB3_mem) y,
      torusContinuousRep_add hβ₀ (hB1_mem.add hB2_mem) hB3_mem y,
      torusContinuousRep_add hβ₀ hB1_mem hB2_mem y]
    have htri4 : ∀ z₁ z₂ z₃ z₄ : ℂ, ‖z₁ + (z₂ + z₃ + z₄)‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ :=
      fun z₁ z₂ z₃ z₄ ↦ by
        have h1 := norm_add_le z₁ (z₂ + z₃ + z₄)
        have h2 := norm_add_le (z₂ + z₃) z₄
        have h3 := norm_add_le z₂ z₃
        linarith only [h1, h2, h3]
    have hsum := (htri4 _ _ _ _).trans (add_le_add (add_le_add (add_le_add hA_bd hB1_bd) hB2_bd)
      hB3_bd)
    have hpad : 0 ≤ Δ * τ ^ (α / 2) := mul_nonneg hΔ0 (Real.rpow_nonneg hτ.le _)
    have hfin : Cht * C1 * Δ * τ ^ (α / 2) + Cdt * Cp * M * Δ * τ ^ (α / 2) +
          K2 * Cw2 * Krm * Δ * τ ^ (α / 2) + K3 * Cw3 * Cres * M * Δ * τ ^ (α / 2) ≤
        C2 * Δ * τ ^ (α / 2) := by dsimp only [C2]; linarith only [hpad]
    exact hsum.trans hfin
  intro s hs t ht y
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hle s hs t ht hst y
  · have hEt := (hB1 hT₀ hT₀m hE₁ hE₂ bξ₁ bX₁ bΞ₁ bξ₂ bX₂ bΞ₂ hr hbd t ht).1
    have hEs := (hB1 hT₀ hT₀m hE₁ hE₂ bξ₁ bX₁ bΞ₁ bξ₂ bX₂ bΞ₂ hr hbd s hs).1
    rw [torusContinuousRep_sub hα0 hEt hEs y, norm_sub_rev,
      ← torusContinuousRep_sub hα0 hEs hEt y,
      show |t - s| = s - t by rw [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]]
    exact hle t ht s hs hts y

private theorem exists_noise_diff_sharp_const {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T R M : ℝ}
    (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT : 0 < T) (hR : 0 ≤ R) (hM : 0 ≤ M) :
    ∃ C3 : ℝ, 0 < C3 ∧ ∀ {T₀ : ℝ}, 0 < T₀ → T₀ ≤ min T 1 →
      ∀ {ξ₁ Ξ₁ ξ₂ Ξ₂ : TorusDistribution 2},
        IsPamEnhancedNoise χ ϱ α ξ₁ Ξ₁ → IsPamEnhancedNoise χ ϱ α ξ₂ Ξ₂ →
        torusBesovNorm χ ϱ (α - 2) ξ₁ ≤ R → torusBesovNorm χ ϱ α (torusBesselInv ξ₁) ≤ R →
        torusBesovNorm χ ϱ (2 * α - 2) Ξ₁ ≤ R →
        torusBesovNorm χ ϱ (α - 2) ξ₂ ≤ R → torusBesovNorm χ ϱ α (torusBesselInv ξ₂) ≤ R →
        torusBesovNorm χ ϱ (2 * α - 2) Ξ₂ ≤ R →
        ∀ {u uS : ℝ → TorusDistribution 2},
          IsPamRegPair χ ϱ α T₀ u uS → IsPamBoundedPair χ ϱ α T₀ M u uS →
          ∀ t ∈ Set.Ioc 0 T₀,
            MemTorusBesovHolder χ ϱ (2 * α)
              (pamPicardLinSharp χ ϱ ξ₁ Ξ₁ u uS t - pamPicardLinSharp χ ϱ ξ₂ Ξ₂ u uS t) ∧
            t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α)
                (pamPicardLinSharp χ ϱ ξ₁ Ξ₁ u uS t - pamPicardLinSharp χ ϱ ξ₂ Ξ₂ u uS t) ≤
              C3 * (torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂) +
                torusBesovNorm χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂)) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨Cb, hCb, hBes⟩ := exists_memTorusBesovHolder_besselInv_const
  obtain ⟨Ccomm, hCcomm, hComm⟩ := exists_duhamel_paraproduct_comm_const hLP hα0 hα_hi hT
  obtain ⟨Cg2, hCg2, hG2⟩ := exists_duhamel_schauder_gain2_const
  obtain ⟨Cw3, hCw3, hW3⟩ := exists_duhamel_schauder_weighted_const
    (γ := α / 2) (δ := 2 - α) (T := T) (by linarith) (by linarith) (by linarith) hT
  obtain ⟨Cdiff, hCdiff, hDiff⟩ := exists_pamRem₁_diff_const hLP hα_lo hα_hi
  obtain ⟨Crem, hCrem, hRem⟩ := exists_pamRem₁_const hLP hα_lo hα_hi
  obtain ⟨Cres, hCres, hRes⟩ := exists_resonant_const hLP (α := 2 * α) (β := α - 2) (by linarith)
  let Krm : ℝ := Cdiff * (1 + max R M) ^ 2 * (1 + Cb)
  let C3 : ℝ := Ccomm * M * (3 * Cb + 1) + 2 * Cg2 * Krm + Cw3 * Cres * M + 1
  have hKrm : 0 ≤ Krm := by positivity
  have hC3 : 0 < C3 := by positivity
  refine ⟨C3, hC3, fun {T₀} hT₀ hT₀m {ξ₁ Ξ₁ ξ₂ Ξ₂} hE₁ hE₂ bξ₁ bX₁ bΞ₁ bξ₂ bX₂ bΞ₂
    {u uS} hr hbd t ht ↦ ?_⟩
  have hT₀T : T₀ ≤ T := hT₀m.trans (min_le_left _ _)
  have hT₀1 : T₀ ≤ 1 := hT₀m.trans (min_le_right _ _)
  have htT : t ≤ T := ht.2.trans hT₀T
  have ht1 : t ≤ 1 := ht.2.trans hT₀1
  have ht_nn : 0 ≤ t ^ (α / 2) := Real.rpow_nonneg ht.1.le _
  have ht_le1 : t ^ (α / 2) ≤ 1 := Real.rpow_le_one ht.1.le ht1 (by linarith)
  let dξ := ξ₁ - ξ₂
  let Δ : ℝ := torusBesovNorm χ ϱ (α - 2) dξ + torusBesovNorm χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂)
  have hdξ0 : 0 ≤ torusBesovNorm χ ϱ (α - 2) dξ := torusBesovNorm_nonneg _ _ _ _
  have hdΞ0 : 0 ≤ torusBesovNorm χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂) := torusBesovNorm_nonneg _ _ _ _
  have hΔ0 : 0 ≤ Δ := add_nonneg hdξ0 hdΞ0
  obtain ⟨hdξ_mem, hdX_mem, hbX_diff⟩ := pamNoiseDiff_besselInv_bound hLP hBes hE₁ hE₂
  have hbX2 : torusBesovNorm χ ϱ α (torusBesselInv dξ) ≤ Cb * torusBesovNorm χ ϱ (α - 2) dξ := by
    rwa [torusBesselInv_sub]
  have hRM : 0 ≤ max R M := le_trans hR (le_max_left _ _)
  have hpcs := pamNoiseDiff_pieces hLP hα_lo hα_hi hT₀ hM hE₁ hE₂ hr hbd
  have hht := hpcs.1 t ⟨ht.1.le, ht.2⟩
  -- Piece 1: commutator `I(u ≺ dξ)(t) - u(t) ≺ dX`
  have h1 := hComm ht.1 htT hM hM hdξ_mem hdX_mem
    (fun s hs ↦ hbd.1 s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs y ↦ by
      have hh := hbd.2.1 t ⟨ht.1.le, ht.2⟩ s ⟨hs.1, hs.2.trans ht.2⟩ y
      have habs : |s - t| = t - s := by rw [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
      rwa [habs] at hh) hht.1
  have h1_bd : t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α)
        (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) dξ) t -
          torusParaproduct χ ϱ (u t) (torusBesselInv dξ)) ≤
      Ccomm * M * (3 * Cb + 1) * Δ := by
    have hu0_le : torusBesovNorm χ ϱ α (u 0) ≤ M := (hbd.1 0 ⟨le_rfl, hT₀.le⟩).2
    have h_a : torusBesovNorm χ ϱ α (u 0) * torusBesovNorm χ ϱ α (torusBesselInv dξ) ≤
        M * (Cb * Δ) :=
      mul_le_mul hu0_le (hbX2.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hdΞ0)
        hCb.le)) (torusBesovNorm_nonneg _ _ _ _) hM
    have h_b : (M + M) * torusBesovNorm χ ϱ α (torusBesselInv dξ) +
        M * torusBesovNorm χ ϱ (α - 2) dξ ≤ M * (2 * Cb + 1) * Δ := by
      have hm1 := mul_le_mul_of_nonneg_left
        (hbX2.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hdΞ0) hCb.le))
        (by linarith only [hM] : 0 ≤ M + M)
      have hm2 := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (a := torusBesovNorm χ ϱ (α - 2) dξ) hdΞ0) hM
      linarith only [hm1, hm2]
    have h_t : t ^ (α / 2) * ((M + M) * torusBesovNorm χ ϱ α (torusBesselInv dξ) +
        M * torusBesovNorm χ ϱ (α - 2) dξ) ≤ M * (2 * Cb + 1) * Δ := by
      have hnn : 0 ≤ (M + M) * torusBesovNorm χ ϱ α (torusBesselInv dξ) +
          M * torusBesovNorm χ ϱ (α - 2) dξ :=
        add_nonneg (mul_nonneg (by linarith only [hM]) (torusBesovNorm_nonneg _ _ _ _))
          (mul_nonneg hM hdξ0)
      simpa only [one_mul] using mul_le_mul ht_le1 h_b hnn zero_le_one
    have hcomb := mul_le_mul_of_nonneg_left (add_le_add h_a h_t) hCcomm.le
    exact (h1.2.trans hcomb).trans_eq (by ring)
  -- Piece 2: `I(wRem)(t)` in `C^{2α}`
  have h2_g := hG2 hLP (2 * α - 2) ht.1.le (by positivity : 0 ≤ Krm * Δ) hht.2.1 fun s hs ↦ by
    have hsC : s ∈ Set.Icc 0 T₀ := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hrm1 := (hRem hE₁.2.1 hE₁.1 hE₁.2.2 (hbd.1 s hsC).1).1
    have hrm2 := (hRem hE₂.2.1 hE₂.1 hE₂.2.2 (hbd.1 s hsC).1).1
    have hrmd := hDiff hRM hE₁.2.1 hE₁.1 hE₁.2.2 (hbd.1 s hsC).1
      hE₂.2.1 hE₂.1 hE₂.2.2 (hbd.1 s hsC).1
      (bX₁.trans (le_max_left _ _)) (bξ₁.trans (le_max_left _ _)) (bΞ₁.trans (le_max_left _ _))
      ((hbd.1 s hsC).2.trans (le_max_right _ _))
      (bX₂.trans (le_max_left _ _)) (bξ₂.trans (le_max_left _ _)) (bΞ₂.trans (le_max_left _ _))
      ((hbd.1 s hsC).2.trans (le_max_right _ _))
    exact ⟨hrm1.sub hrm2, pamRem₁_noise_diff_bound hCdiff.le hCb.le hrmd hbX_diff⟩
  rw [show 2 * α - 2 + 2 = 2 * α by ring] at h2_g
  have h2_bd : t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α)
        (torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ (torusBesselInv ξ₁) ξ₁ Ξ₁ (u s) -
          pamRem₁ χ ϱ (torusBesselInv ξ₂) ξ₂ Ξ₂ (u s)) t) ≤
      2 * Cg2 * Krm * Δ := by
    have hle2 : torusBesovNorm χ ϱ (2 * α)
          (torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ (torusBesselInv ξ₁) ξ₁ Ξ₁ (u s) -
            pamRem₁ χ ϱ (torusBesselInv ξ₂) ξ₂ Ξ₂ (u s)) t) ≤ 2 * Cg2 * (Krm * Δ) :=
      h2_g.2.trans (mul_le_mul_of_nonneg_right
        (by nlinarith only [hCg2, ht1] : Cg2 * (t + 1) ≤ 2 * Cg2) (by positivity))
    exact ((mul_le_mul ht_le1 hle2 (torusBesovNorm_nonneg _ _ _ _) zero_le_one).trans_eq
      (by ring))
  -- Piece 3: `I(uS ∘ dξ)(t)` in `C^{2α}`
  have h3_w := hW3 hLP (3 * α - 2) ht.1 htT (by positivity : 0 ≤ Cres * M * Δ)
    hht.2.2.1 fun s hs ↦ by
      have hsT : s ∈ Set.Ioc 0 T₀ := ⟨hs.1, hs.2.trans ht.2⟩
      have hres := hRes (hbd.2.2 s hsT).1 hdξ_mem
      rw [show 2 * α + (α - 2) = 3 * α - 2 by ring] at hres
      have huS_le := norm_uSharp_le_of_weighted hs.1 (hbd.2.2 s hsT).2
      have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left huS_le hCres.le)
        (le_add_of_nonneg_right hdΞ0) hdξ0
        (mul_nonneg hCres.le (mul_nonneg hM (Real.rpow_nonneg hs.1.le (-(α / 2)))))
      exact ⟨hres.2.1, hres.2.2.trans (hm1.trans_eq (by ring))⟩
  rw [show (3 * α - 2) + (2 - α) = 2 * α by ring,
    show 1 - α / 2 - (2 - α) / 2 = 0 by ring, Real.rpow_zero, mul_one] at h3_w
  have h3_bd : t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α)
        (torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uS s) dξ) t) ≤
      Cw3 * Cres * M * Δ :=
    (mul_le_mul ht_le1 h3_w.2 (torusBesovNorm_nonneg _ _ _ _) zero_le_one).trans_eq (by ring)
  rw [hht.2.2.2.2]
  constructor
  · exact (h1.1.add h2_g.1).add h3_w.1
  · have htri1 := torusBesovNorm_add_le (2 * α) (h1.1.add h2_g.1) h3_w.1
    have htri2 := torusBesovNorm_add_le (2 * α) h1.1 h2_g.1
    have hmul := mul_le_mul_of_nonneg_left (htri1.trans (add_le_add htri2 le_rfl)) ht_nn
    rw [mul_add, mul_add] at hmul
    have hsum := hmul.trans (add_le_add (add_le_add h1_bd h2_bd) h3_bd)
    have hfin : Ccomm * M * (3 * Cb + 1) * Δ + 2 * Cg2 * Krm * Δ + Cw3 * Cres * M * Δ ≤
        C3 * Δ := by dsimp only [C3]; linarith only [hΔ0]
    exact hsum.trans hfin

/-- **Local Lipschitz stability** of 2D PAM mild solutions in $(u_0, \xi, \Xi)$ on any contraction
interval $[0, T_0]$ where the reference solution $(u_2, u_2^\sharp)$ is $M_{\mathrm{sol}}$-bounded
and both enhanced noises lie in the Besov ball of radius $R$. -/
theorem exists_local_pam_lipschitz_const {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T R M_sol C_init C_con : ℝ}
    (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT : 0 < T) (hR : 0 ≤ R) (hMs : 0 ≤ M_sol)
    (hCon : ∀ {T₀ B : ℝ}, 0 < T₀ → T₀ ≤ min T 1 → 0 ≤ B →
      ∀ {ξ Ξ : TorusDistribution 2}, IsPamEnhancedNoise χ ϱ α ξ Ξ →
        torusBesovNorm χ ϱ (α - 2) ξ ≤ R → torusBesovNorm χ ϱ α (torusBesselInv ξ) ≤ R →
        torusBesovNorm χ ϱ (2 * α - 2) Ξ ≤ R →
        ∀ {u uS : ℝ → TorusDistribution 2},
          IsPamRegPair χ ϱ α T₀ u uS → IsPamBoundedPair χ ϱ α T₀ B u uS →
            IsPamBoundedPair χ ϱ α T₀
              (C_init * torusBesovNorm χ ϱ α (u 0) + C_con * T₀ ^ (min (α / 4) (1 - α)) * B)
              (pamPicardLin χ ϱ ξ Ξ u uS) (pamPicardLinSharp χ ϱ ξ Ξ u uS) ∧
            IsPamRegPair χ ϱ α T₀
              (pamPicardLin χ ϱ ξ Ξ u uS) (pamPicardLinSharp χ ϱ ξ Ξ u uS)) :
    ∃ L_loc : ℝ, 0 < L_loc ∧ ∀ {T₀ : ℝ}, 0 < T₀ → T₀ ≤ min T 1 →
      C_con * T₀ ^ (min (α / 4) (1 - α)) ≤ 1 / 2 →
      ∀ {u₀₁ ξ₁ Ξ₁ u₀₂ ξ₂ Ξ₂ : TorusDistribution 2},
        MemTorusBesovHolder χ ϱ α u₀₁ → IsPamEnhancedNoise χ ϱ α ξ₁ Ξ₁ →
        MemTorusBesovHolder χ ϱ α u₀₂ → IsPamEnhancedNoise χ ϱ α ξ₂ Ξ₂ →
        torusBesovNorm χ ϱ (α - 2) ξ₁ ≤ R → torusBesovNorm χ ϱ α (torusBesselInv ξ₁) ≤ R →
        torusBesovNorm χ ϱ (2 * α - 2) Ξ₁ ≤ R →
        torusBesovNorm χ ϱ (α - 2) ξ₂ ≤ R → torusBesovNorm χ ϱ α (torusBesselInv ξ₂) ≤ R →
        torusBesovNorm χ ϱ (2 * α - 2) Ξ₂ ≤ R →
        ∀ {u₁ u₁S u₂ u₂S : ℝ → TorusDistribution 2},
          IsPamMildSolution χ ϱ α T₀ u₀₁ ξ₁ Ξ₁ u₁ u₁S →
          IsPamMildSolution χ ϱ α T₀ u₀₂ ξ₂ Ξ₂ u₂ u₂S →
          IsPamBoundedPair χ ϱ α T₀ M_sol u₂ u₂S →
          ∀ t ∈ Set.Icc 0 T₀,
            MemTorusBesovHolder χ ϱ α (u₁ t - u₂ t) ∧
            torusBesovNorm χ ϱ α (u₁ t - u₂ t) ≤
              L_loc * pamEnhancedDist χ ϱ α u₀₁ ξ₁ Ξ₁ u₀₂ ξ₂ Ξ₂ := by
  have hα0 : 0 < α := by linarith
  obtain ⟨Ch, hCh, hHeat⟩ := exists_heat_boundedPair_const hLP hα_lo hα_hi hT
  obtain ⟨C1, hC1, hE1⟩ := exists_noise_diff_besov_const hLP hα_lo hα_hi hT hR hMs
  obtain ⟨C2, hC2, hE2⟩ := exists_noise_diff_holder_const hLP hα_lo hα_hi hT hR hMs
  obtain ⟨C3, hC3, hE3⟩ := exists_noise_diff_sharp_const hLP hα_lo hα_hi hT hR hMs
  let Cerr : ℝ := max (max C1 C2) C3
  have hCerr : 0 < Cerr := lt_of_lt_of_le hC1 ((le_max_left _ _).trans (le_max_left _ _))
  let L_loc : ℝ := 2 * max (Ch + max C_init 0) Cerr
  have hL_loc : 0 < L_loc := by
    have : 0 < max (Ch + max C_init 0) Cerr := lt_of_lt_of_le hCerr (le_max_right _ _)
    linarith
  refine ⟨L_loc, hL_loc, fun {T₀} hT₀ hT₀m hcontr {u₀₁ ξ₁ Ξ₁ u₀₂ ξ₂ Ξ₂}
    hu₀₁ hE₁ hu₀₂ hE₂ bξ₁ bX₁ bΞ₁ bξ₂ bX₂ bΞ₂ {u₁ u₁S u₂ u₂S} hsol₁ hsol₂ hbd₂ ↦ ?_⟩
  have hT₀T : T₀ ≤ T := hT₀m.trans (min_le_left _ _)
  obtain ⟨hreg₁, B₁, hB₁, hbd₁⟩ := isPamBoundedPair_of_isPamMildSolution hLP hα_lo hα_hi hT₀
    hu₀₁ hE₁ hsol₁
  obtain ⟨hreg₂, _, _, _⟩ := isPamBoundedPair_of_isPamMildSolution hLP hα_lo hα_hi hT₀
    hu₀₂ hE₂ hsol₂
  let w : ℝ → TorusDistribution 2 := fun t ↦ u₁ t - u₂ t
  let wS : ℝ → TorusDistribution 2 := fun t ↦ u₁S t - u₂S t
  let Elin : ℝ → TorusDistribution 2 :=
    fun t ↦ pamPicardLin χ ϱ ξ₁ Ξ₁ u₂ u₂S t - pamPicardLin χ ϱ ξ₂ Ξ₂ u₂ u₂S t
  let Esh : ℝ → TorusDistribution 2 :=
    fun t ↦ pamPicardLinSharp χ ϱ ξ₁ Ξ₁ u₂ u₂S t - pamPicardLinSharp χ ϱ ξ₂ Ξ₂ u₂ u₂S t
  have hw_reg : IsPamRegPair χ ϱ α T₀ w wS := hreg₁.sub hreg₂
  let B₀ : ℝ := B₁ + M_sol
  have hB₀ : 0 ≤ B₀ := add_nonneg hB₁ hMs
  have hw_bd0 : IsPamBoundedPair χ ϱ α T₀ B₀ w wS := hbd₁.sub hα0 hbd₂
  have hw0 : w 0 = u₀₁ - u₀₂ := by
    dsimp only [w]; rw [hsol₁.initial_eq hT₀.le, hsol₂.initial_eq hT₀.le]
  let Δn : ℝ := torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂) + torusBesovNorm χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂)
  have hΔn0 : 0 ≤ Δn := add_nonneg (torusBesovNorm_nonneg _ _ _ _) (torusBesovNorm_nonneg _ _ _ _)
  have hdu0 : 0 ≤ torusBesovNorm χ ϱ α (u₀₁ - u₀₂) := torusBesovNorm_nonneg _ _ _ _
  have hE_bd : IsPamBoundedPair χ ϱ α T₀ (Cerr * Δn) Elin Esh := by
    have b1 := hE1 hT₀ hT₀m hE₁ hE₂ bξ₁ bX₁ bΞ₁ bξ₂ bX₂ bΞ₂ hreg₂ hbd₂
    have b2 := hE2 hT₀ hT₀m hE₁ hE₂ bξ₁ bX₁ bΞ₁ bξ₂ bX₂ bΞ₂ hreg₂ hbd₂
    have b3 := hE3 hT₀ hT₀m hE₁ hE₂ bξ₁ bX₁ bΞ₁ bξ₂ bX₂ bΞ₂ hreg₂ hbd₂
    refine ⟨fun t ht ↦ ⟨(b1 t ht).1, (b1 t ht).2.trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hΔn0)⟩,
      fun s hs t ht y ↦ (b2 s hs t ht y).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hΔn0)
        (Real.rpow_nonneg (abs_nonneg _) _)),
      fun t ht ↦ ⟨(b3 t ht).1, (b3 t ht).2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hΔn0)⟩⟩
  have hht_diff := (hHeat hT₀ hT₀T (hu₀₁.sub hu₀₂)).1
  have hlin_sub := pamPicardLin_sub hLP hα_lo hα_hi hT₀ hB₁ hB₁ hMs hMs hE₁
    hreg₁ hreg₂ hbd₁.1 hbd₁.2.2 hbd₂.1 hbd₂.2.2
  have hw_eq : Set.EqOn
      (fun t ↦ (torusHeatSemigroup t (u₀₁ - u₀₂) + pamPicardLin χ ϱ ξ₁ Ξ₁ w wS t) + Elin t)
      w (Set.Icc 0 T₀) := fun t ht ↦ by
    dsimp only [w, Elin]
    rw [← (hlin_sub t ht).1, torusHeatSemigroup_sub,
      (hsol₁.2.2.2.2.2.2.2 t ht).2, (hsol₂.2.2.2.2.2.2.2 t ht).2,
      pamPicardLin_apply, pamPicardLin_apply]
    abel
  have hwS_eq : Set.EqOn
      (fun t ↦ (torusHeatSemigroup t (u₀₁ - u₀₂) + pamPicardLinSharp χ ϱ ξ₁ Ξ₁ w wS t) + Esh t)
      wS (Set.Ioc 0 T₀) := fun t ht ↦ by
    have htC : t ∈ Set.Icc 0 T₀ := ⟨ht.1.le, ht.2⟩
    dsimp only [wS, Esh]
    rw [← (hlin_sub t htC).2, torusHeatSemigroup_sub]
    simp only [pamPicardLinSharp_apply, pamPicardLin_apply]
    have hp1 : u₁S t = u₁ t - torusParaproduct χ ϱ (u₁ t) (torusBesselInv ξ₁) :=
      (sub_eq_of_eq_add' (hsol₁.2.2.2.2.2.2.1 t ht)).symm
    have hp2 : u₂S t = u₂ t - torusParaproduct χ ϱ (u₂ t) (torusBesselInv ξ₂) :=
      (sub_eq_of_eq_add' (hsol₂.2.2.2.2.2.2.1 t ht)).symm
    rw [hp1, hp2, (hsol₁.2.2.2.2.2.2.2 t htC).2, (hsol₂.2.2.2.2.2.2.2 t htC).2]
    abel
  let Dtot : ℝ := (Ch + max C_init 0) * torusBesovNorm χ ϱ α (u₀₁ - u₀₂) + Cerr * Δn
  have hDtot : 0 ≤ Dtot := by positivity
  have hiter : ∀ n : ℕ, IsPamBoundedPair χ ϱ α T₀ (2 * Dtot + (1 / 2 : ℝ) ^ n * B₀) w wS := by
    intro n
    induction n with
    | zero =>
      refine hw_bd0.mono_B ?_
      rw [pow_zero, one_mul]; linarith
    | succ n ihn =>
      have hBn0 : 0 ≤ 2 * Dtot + (1 / 2 : ℝ) ^ n * B₀ := by positivity
      have hc := (hCon hT₀ hT₀m hBn0 hE₁ bξ₁ bX₁ bΞ₁ hw_reg ihn).1
      have hadd := (hht_diff.add hα0 hc).add hα0 hE_bd
      refine (isPamBoundedPair_congr hadd hw_eq hwS_eq).mono_B ?_
      rw [hw0]
      have hc1 : C_init * torusBesovNorm χ ϱ α (u₀₁ - u₀₂) ≤
          max C_init 0 * torusBesovNorm χ ϱ α (u₀₁ - u₀₂) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hdu0
      have hc2 : C_con * T₀ ^ (min (α / 4) (1 - α)) * (2 * Dtot + (1 / 2 : ℝ) ^ n * B₀) ≤
          (1 / 2 : ℝ) * (2 * Dtot + (1 / 2 : ℝ) ^ n * B₀) :=
        mul_le_mul_of_nonneg_right hcontr hBn0
      have hstep : Ch * torusBesovNorm χ ϱ α (u₀₁ - u₀₂) +
            (max C_init 0 * torusBesovNorm χ ϱ α (u₀₁ - u₀₂) +
              (1 / 2 : ℝ) * (2 * Dtot + (1 / 2 : ℝ) ^ n * B₀)) + Cerr * Δn =
          2 * Dtot + (1 / 2 : ℝ) ^ (n + 1) * B₀ := by dsimp only [Dtot]; ring
      linarith
  intro t ht
  refine ⟨(hw_bd0.1 t ht).1, ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ 2 * Dtot + (1 / 2 : ℝ) ^ n * B₀) atTop (𝓝 (2 * Dtot)) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * B₀) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const B₀
    simpa only [add_zero] using hpow.const_add (2 * Dtot)
  have hle_2D : torusBesovNorm χ ϱ α (u₁ t - u₂ t) ≤ 2 * Dtot :=
    ge_of_tendsto' htend fun n ↦ (hiter n).1 t ht |>.2
  have h2D_le : 2 * Dtot ≤ L_loc * pamEnhancedDist χ ϱ α u₀₁ ξ₁ Ξ₁ u₀₂ ξ₂ Ξ₂ := by
    rw [pamEnhancedDist_apply]
    have h1 := mul_le_mul_of_nonneg_right (le_max_left (Ch + max C_init 0) Cerr) hdu0
    have h2 := mul_le_mul_of_nonneg_right (le_max_right (Ch + max C_init 0) Cerr) hΔn0
    dsimp only [L_loc, Dtot, Δn] at *
    linarith only [h1, h2]
  exact hle_2D.trans h2D_le

end LocalLipschitz

end ProbabilityTheory

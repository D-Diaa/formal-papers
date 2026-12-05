/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.ConservationLaw.BesselMultiplier2D
import PaperLib.Analysis.ConservationLaw.MuratCompactness2D
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Lp

/-!
# Two-Dimensional Murat–Tartar Div–Curl Lemma

This module proves the two-dimensional Murat–Tartar div–curl lemma for uniformly $L^\infty$-bounded
sequences of planar vector fields on an open set $\Omega \subseteq \mathbb{R}^2$ whose
distributional divergences are uniformly bounded of order zero on compact subsets of $\Omega$,
together with the order-zero bound for nonpositive distributional divergences.

## Main declarations

* `ConservationLaw.exists_div_orderZero_bound_of_nonneg`: nonpositive distributional divergences of
  uniformly $L^\infty$-bounded planar vector fields are uniformly bounded of order zero on compacts.
* `ConservationLaw.tendsto_divCurl_pairing_of_weakStar`: two-dimensional Murat–Tartar div–curl
  lemma against smooth compactly supported test functions
  $\varphi \in \mathcal{D}(\Omega, \mathbb{R})$.
* `ConservationLaw.tendsto_divCurl_pairing_of_weakStar_integrableOn`: extension of the
  two-dimensional div–curl limit to all $h \in L^1(\Omega)$ (weak-$*$ convergence in
  $L^\infty(\Omega)$).
-/

public section

noncomputable section

namespace ConservationLaw

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ComplexConjugate ContDiff Distributions ENNReal
  InnerProductSpace Real
open TauCeti TopologicalSpace

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev e0 : E2 := EuclideanSpace.single 0 1

private abbrev e1 : E2 := EuclideanSpace.single 1 1

/-! ### Nonpositive Distributional Divergences Are Order-Zero -/

/-- If a uniformly bounded planar vector field sequence `(P r, Q r)` on an open set `Ω ⊆ ℝ²` has
nonpositive distributional divergence (i.e., `0 ≤ ∫_Ω (P r * ∂₀ φ + Q r * ∂₁ φ)` for every
nonnegative test function `φ : 𝓓(Ω, ℝ)`), then its divergence is uniformly bounded of order zero
on every compact subset `K ⊆ Ω`. -/
theorem exists_div_orderZero_bound_of_nonneg {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {P Q : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hP_meas : ∀ r, AEStronglyMeasurable (P r) (volume.restrict (Ω : Set _)))
    (hQ_meas : ∀ r, AEStronglyMeasurable (Q r) (volume.restrict (Ω : Set _)))
    (hP_bdd : ∀ r, ∀ᵐ p ∂(volume.restrict (Ω : Set _)), |P r p| ≤ M)
    (hQ_bdd : ∀ r, ∀ᵐ p ∂(volume.restrict (Ω : Set _)), |Q r p| ≤ M)
    (hnonneg : ∀ r (φ : 𝓓(Ω, ℝ)), (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ p in (Ω : Set _),
        (P r p * fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 0 1) +
          Q r p * fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 1 1)))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set _)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ) (B : ℝ) (φ : 𝓓(Ω, ℝ)), 0 ≤ B →
      tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ K → (∀ x, |φ x| ≤ B) →
      |∫ p in (Ω : Set _),
        (P r p * fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 0 1) +
          Q r p * fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 1 1))| ≤
        C * B := by
  obtain ⟨χfun, -, hχ_smooth, hχ_range, hχ_one, hχ_cs, hχ_ts, -, -, -⟩ :=
    hK.exists_contDiff_cutoff_with_bounds Ω.isOpen hKΩ
  let χ : 𝓓(Ω, ℝ) := ⟨χfun, hχ_smooth, hχ_cs, hχ_ts⟩
  have hχ_ge : ∀ x ∈ K, χ x = 1 := fun x hx ↦ interior_subset (hχ_one hx)
  have hχ_nn : ∀ x, 0 ≤ χ x := fun x ↦ (hχ_range (mem_range_self x)).1
  have hint_d : ∀ (ψ : 𝓓(Ω, ℝ)) (v : E2),
      IntegrableOn (fun p : E2 ↦ fderiv ℝ (ψ : E2 → ℝ) p v) (Ω : Set E2) volume := fun ψ v ↦
    (((ψ.contDiff.continuous_fderiv (by simp)).clm_apply
      continuous_const).integrable_of_hasCompactSupport
      ((ψ.hasCompactSupport.fderiv ℝ).comp_left (g := fun L : E2 →L[ℝ] ℝ ↦ L v)
        (by simp))).integrableOn
  have hint_mul : ∀ (ψ : 𝓓(Ω, ℝ)) (v : E2) (r : ℕ),
      IntegrableOn (fun p : E2 ↦ P r p * fderiv ℝ (ψ : E2 → ℝ) p v) (Ω : Set E2) volume ∧
      IntegrableOn (fun p : E2 ↦ Q r p * fderiv ℝ (ψ : E2 → ℝ) p v) (Ω : Set E2) volume := by
    intro ψ v r
    have hd := hint_d ψ v
    refine ⟨(hd.norm.const_mul M).mono' ((hP_meas r).mul hd.aestronglyMeasurable)
        ((hP_bdd r).mono fun p hp ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)),
      (hd.norm.const_mul M).mono' ((hQ_meas r).mul hd.aestronglyMeasurable)
        ((hQ_bdd r).mono fun p hp ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hp (abs_nonneg _))⟩
  let d0 : E2 → ℝ := fun p ↦ fderiv ℝ (χ : E2 → ℝ) p e0
  let d1 : E2 → ℝ := fun p ↦ fderiv ℝ (χ : E2 → ℝ) p e1
  have hd0_int : IntegrableOn (fun p ↦ |d0 p|) (Ω : Set E2) volume := (hint_d χ e0).abs
  have hd1_int : IntegrableOn (fun p ↦ |d1 p|) (Ω : Set E2) volume := (hint_d χ e1).abs
  let C : ℝ := M * ((∫ p in (Ω : Set E2), |d0 p|) + ∫ p in (Ω : Set E2), |d1 p|)
  refine ⟨C, mul_nonneg hM (add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
    (integral_nonneg fun _ ↦ abs_nonneg _)), fun r B φ hB hφK hφB ↦ ?_⟩
  let L : 𝓓(Ω, ℝ) → ℝ := fun ψ ↦
    ∫ p in (Ω : Set E2), (P r p * fderiv ℝ (ψ : E2 → ℝ) p e0 + Q r p * fderiv ℝ (ψ : E2 → ℝ) p e1)
  have hL_add : ∀ ψ₁ ψ₂ : 𝓓(Ω, ℝ), L (ψ₁ + ψ₂) = L ψ₁ + L ψ₂ := fun ψ₁ ψ₂ ↦ by
    have h1 : IntegrableOn (fun p ↦ P r p * fderiv ℝ (ψ₁ : E2 → ℝ) p e0 +
        Q r p * fderiv ℝ (ψ₁ : E2 → ℝ) p e1) (Ω : Set E2) volume :=
      (hint_mul ψ₁ e0 r).1.add (hint_mul ψ₁ e1 r).2
    have h2 : IntegrableOn (fun p ↦ P r p * fderiv ℝ (ψ₂ : E2 → ℝ) p e0 +
        Q r p * fderiv ℝ (ψ₂ : E2 → ℝ) p e1) (Ω : Set E2) volume :=
      (hint_mul ψ₂ e0 r).1.add (hint_mul ψ₂ e1 r).2
    dsimp only [L]
    rw [← integral_add h1 h2]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun p _ ↦ ?_
    have hd : fderiv ℝ ((ψ₁ + ψ₂ : 𝓓(Ω, ℝ)) : E2 → ℝ) p =
        fderiv ℝ (ψ₁ : E2 → ℝ) p + fderiv ℝ (ψ₂ : E2 → ℝ) p :=
      fderiv_add (ψ₁.contDiff.differentiable (by simp) p) (ψ₂.contDiff.differentiable (by simp) p)
    simp only [hd, add_apply]; ring
  have hL_smul : ∀ (c : ℝ) (ψ : 𝓓(Ω, ℝ)), L (c • ψ) = c * L ψ := fun c ψ ↦ by
    dsimp only [L]; rw [← integral_const_mul]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun p _ ↦ ?_
    have hd : fderiv ℝ ((c • ψ : 𝓓(Ω, ℝ)) : E2 → ℝ) p = c • fderiv ℝ (ψ : E2 → ℝ) p :=
      fderiv_const_smul (ψ.contDiff.differentiable (by simp) p) c
    simp only [hd, smul_apply, smul_eq_mul]; ring
  have hpos_s : ∀ s : ℝ, |s| ≤ 1 → ∀ x, 0 ≤ (B • χ + s • φ) x := fun s hs x ↦ by
    change 0 ≤ B * χ x + s * φ x
    by_cases hx : x ∈ K
    · rw [hχ_ge x hx, mul_one]
      have h1 : |s * φ x| ≤ B := by
        rw [abs_mul]
        exact (mul_le_mul hs (hφB x) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      linarith [(abs_le.mp h1).1]
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hφK hmem)
      rw [h0, mul_zero, add_zero]; exact mul_nonneg hB (hχ_nn x)
  have hge1 : 0 ≤ B * L χ + L φ := by
    have h : 0 ≤ L (B • χ + (1 : ℝ) • φ) := hnonneg r (B • χ + (1 : ℝ) • φ) (hpos_s 1 (by norm_num))
    rw [hL_add, hL_smul, hL_smul, one_mul] at h; exact h
  have hge2 : 0 ≤ B * L χ - L φ := by
    have h : 0 ≤ L (B • χ + (-1 : ℝ) • φ) :=
      hnonneg r (B • χ + (-1 : ℝ) • φ) (hpos_s (-1) (by norm_num))
    rw [hL_add, hL_smul, hL_smul] at h; linarith
  have hLχ_le : L χ ≤ C := by
    calc L χ ≤ ∫ p in (Ω : Set E2), (M * |d0 p| + M * |d1 p|) := by
          refine integral_mono_ae ((hint_mul χ e0 r).1.add (hint_mul χ e1 r).2)
            ((hd0_int.const_mul M).add (hd1_int.const_mul M)) ?_
          filter_upwards [hP_bdd r, hQ_bdd r] with p hp hq
          exact add_le_add
            ((le_abs_self _).trans <| by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right hp (abs_nonneg _))
            ((le_abs_self _).trans <| by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right hq (abs_nonneg _))
      _ = C := by
          rw [integral_add (hd0_int.const_mul M) (hd1_int.const_mul M), integral_const_mul,
            integral_const_mul]
          dsimp only [C]; ring
  have habs : |L φ| ≤ B * L χ := abs_le.mpr ⟨by linarith, by linarith⟩
  exact habs.trans (by rw [mul_comm C B]; exact mul_le_mul_of_nonneg_left hLχ_le hB)

/-! ### Pure `L²` Div–Curl Identity and Strong × Weak Inner-Product Limits -/

private lemma divCurl_inner_identity_abstract {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A₀ A₁ A₂ : H →L[ℂ] H)
    (hA₀ : ∀ x y, inner ℂ (A₀ x) y = inner ℂ x (A₀ y))
    (hA₁ : ∀ x y, inner ℂ (A₁ x) y = inner ℂ x (A₁ y))
    (hA₂ : ∀ x y, inner ℂ (A₂ x) y = inner ℂ x (A₂ y))
    (hcomm : ∀ x, A₁ (A₂ x) = A₂ (A₁ x))
    (hsum : ∀ x, A₀ (A₀ x) + A₁ (A₁ x) + A₂ (A₂ x) = x) (P₁ Q₁ P₂ Q₂ : H) :
    inner ℂ P₁ Q₂ - inner ℂ Q₁ P₂ =
      (inner ℂ (A₀ P₁) (A₀ Q₂) - inner ℂ (A₀ Q₁) (A₀ P₂)) +
        inner ℂ (A₁ P₁ + A₂ Q₁) (A₁ Q₂ - A₂ P₂) -
        inner ℂ (A₁ Q₁ - A₂ P₁) (A₁ P₂ + A₂ Q₂) := by
  have hP₁ : inner ℂ P₁ Q₂ =
      inner ℂ (A₀ P₁) (A₀ Q₂) + inner ℂ (A₁ P₁) (A₁ Q₂) + inner ℂ (A₂ P₁) (A₂ Q₂) := by
    nth_rw 1 [← hsum P₁]
    rw [inner_add_left, inner_add_left, hA₀, hA₁, hA₂]
  have hQ₁ : inner ℂ Q₁ P₂ =
      inner ℂ (A₀ Q₁) (A₀ P₂) + inner ℂ (A₁ Q₁) (A₁ P₂) + inner ℂ (A₂ Q₁) (A₂ P₂) := by
    nth_rw 1 [← hsum Q₁]
    rw [inner_add_left, inner_add_left, hA₀, hA₁, hA₂]
  have hA : inner ℂ (A₁ P₁ + A₂ Q₁) (A₁ Q₂ - A₂ P₂) =
      inner ℂ (A₁ P₁) (A₁ Q₂) - inner ℂ (A₁ P₁) (A₂ P₂) +
        inner ℂ (A₂ Q₁) (A₁ Q₂) - inner ℂ (A₂ Q₁) (A₂ P₂) := by
    rw [inner_add_left, inner_sub_right, inner_sub_right]; ring
  have hB : inner ℂ (A₁ Q₁ - A₂ P₁) (A₁ P₂ + A₂ Q₂) =
      inner ℂ (A₁ Q₁) (A₁ P₂) + inner ℂ (A₁ Q₁) (A₂ Q₂) -
        inner ℂ (A₂ P₁) (A₁ P₂) - inner ℂ (A₂ P₁) (A₂ Q₂) := by
    rw [inner_sub_left, inner_add_right, inner_add_right]; ring
  have hcross1 : inner ℂ (A₁ P₁) (A₂ P₂) = inner ℂ (A₂ P₁) (A₁ P₂) := by
    rw [hA₁, hcomm, ← hA₂]
  have hcross2 : inner ℂ (A₂ Q₁) (A₁ Q₂) = inner ℂ (A₁ Q₁) (A₂ Q₂) := by
    rw [hA₂, ← hcomm, ← hA₁]
  linear_combination hP₁ - hQ₁ - hA + hB + hcross1 - hcross2

private lemma divCurl_inner_identity (P₁ Q₁ P₂ Q₂ : Lp ℂ 2 (volume : Measure E2)) :
    inner ℂ P₁ Q₂ - inner ℂ Q₁ P₂ =
      (inner ℂ (besselMultiplier0 P₁) (besselMultiplier0 Q₂) -
        inner ℂ (besselMultiplier0 Q₁) (besselMultiplier0 P₂)) +
        inner ℂ (besselMultiplier1 P₁ + besselMultiplier2 Q₁)
          (besselMultiplier1 Q₂ - besselMultiplier2 P₂) -
        inner ℂ (besselMultiplier1 Q₁ - besselMultiplier2 P₁)
          (besselMultiplier1 P₂ + besselMultiplier2 Q₂) :=
  divCurl_inner_identity_abstract besselMultiplier0 besselMultiplier1 besselMultiplier2
    inner_besselMultiplier0_left inner_besselMultiplier1_left inner_besselMultiplier2_left
    besselMultiplier1_besselMultiplier2_comm
    besselMultiplier0_sq_add_besselMultiplier1_sq_add_besselMultiplier2_sq P₁ Q₁ P₂ Q₂

private lemma tendsto_inner_of_tendsto_of_weak {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u v : ℕ → H} {u₀ v₀ : H} {C : ℝ}
    (hu : Tendsto u atTop (𝓝 u₀)) (hv_bdd : ∀ n, ‖v n‖ ≤ C)
    (hv_weak : ∀ z : H, Tendsto (fun n ↦ inner ℂ z (v n)) atTop (𝓝 (inner ℂ z v₀))) :
    Tendsto (fun n ↦ inner ℂ (u n) (v n)) atTop (𝓝 (inner ℂ u₀ v₀)) := by
  have hC_nn : 0 ≤ C := (norm_nonneg (v 0)).trans (hv_bdd 0)
  have hsplit : (fun n ↦ inner ℂ (u n) (v n)) =
      fun n ↦ inner ℂ (u n - u₀) (v n) + inner ℂ u₀ (v n) := by
    ext n; rw [inner_sub_left, sub_add_cancel]
  rw [hsplit, ← zero_add (inner ℂ u₀ v₀)]
  refine Tendsto.add ?_ (hv_weak u₀)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu (ε / (C + 1)) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_zero_right]
  calc ‖inner ℂ (u n - u₀) (v n)‖ ≤ ‖u n - u₀‖ * ‖v n‖ := norm_inner_le_norm _ _
    _ ≤ (ε / (C + 1)) * C := by
        have hlt := hN n hn; rw [dist_eq_norm] at hlt
        exact mul_le_mul hlt.le (hv_bdd n) (norm_nonneg _) (by positivity)
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < C + 1)]; nlinarith

private lemma tendsto_inner_of_weak_of_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u v : ℕ → H} {u₀ v₀ : H} {C : ℝ}
    (hu_bdd : ∀ n, ‖u n‖ ≤ C)
    (hu_weak : ∀ z : H, Tendsto (fun n ↦ inner ℂ (u n) z) atTop (𝓝 (inner ℂ u₀ z)))
    (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n ↦ inner ℂ (u n) (v n)) atTop (𝓝 (inner ℂ u₀ v₀)) := by
  have h := tendsto_inner_of_tendsto_of_weak hv hu_bdd (fun z ↦ by
    simpa only [Function.comp_def, inner_conj_symm] using
      (Complex.continuous_conj.tendsto _).comp (hu_weak z))
  simpa only [Function.comp_def, inner_conj_symm] using (Complex.continuous_conj.tendsto _).comp h

/-! ### Global Compactly Supported 2D Div–Curl Limit -/

private lemma inner_ofRealLp (f g : Lp ℝ 2 (volume : Measure E2)) :
    inner ℂ (Complex.ofRealCLM.compLp f) (Complex.ofRealCLM.compLp g) =
      ((∫ x : E2, f x * g x : ℝ) : ℂ) := by
  rw [L2.inner_def]
  have hint : Integrable (fun x : E2 ↦ f x * g x) volume :=
    (L2.integrable_inner (𝕜 := ℝ) f g).congr (.of_forall fun x ↦ by simp [mul_comm])
  have hcomm := Complex.ofRealCLM.integral_comp_comm hint
  change _ = Complex.ofRealCLM _
  rw [← hcomm]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp f, Complex.ofRealCLM.coeFn_compLp g] with x hf hg
  simp [hf, hg, RCLike.inner_apply, mul_comm]

private lemma norm_ofRealLp_le_of_bdd_supp {K : Set E2} (hK : IsCompact K) {M : ℝ} (hM : 0 ≤ M)
    (f : Lp ℝ 2 (volume : Measure E2)) (hfb : ∀ᵐ x ∂(volume : Measure E2), |f x| ≤ M)
    (hfs : ∀ᵐ x ∂(volume : Measure E2), x ∉ K → f x = 0) :
    ‖Complex.ofRealCLM.compLp f‖ ≤ M * (volume K).toReal ^ (1 / 2 : ℝ) := by
  have h1 : ‖Complex.ofRealCLM.compLp f‖ ≤ ‖f‖ := by
    have hop : ‖Complex.ofRealCLM‖ ≤ 1 :=
      Complex.ofRealCLM.opNorm_le_bound zero_le_one fun x ↦ by simp
    exact (Complex.ofRealCLM.norm_compLp_le f).trans <|
      (mul_le_mul_of_nonneg_right hop (norm_nonneg f)).trans (by rw [one_mul])
  refine h1.trans ?_
  rw [Lp.norm_def]
  have hle : eLpNorm f 2 (volume : Measure E2) ≤ ENNReal.ofReal M * volume K ^ (1 / 2 : ℝ) := by
    have heq : eLpNorm f 2 (volume : Measure E2) =
        eLpNorm f 2 ((volume : Measure E2).restrict K) := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet]
      exact eLpNorm_congr_ae (hfs.mono fun x hx ↦ by by_cases hm : x ∈ K <;> simp [hm, hx])
    rw [heq, mul_comm]
    simpa [Measure.restrict_apply_univ, ENNReal.toReal_ofNat] using
      eLpNorm_le_of_ae_bound (p := 2) (μ := (volume : Measure E2).restrict K) (C := M)
        (Lp.aestronglyMeasurable f).restrict
        (ae_restrict_of_ae (hfb.mono fun x hx ↦ by rwa [Real.norm_eq_abs]))
  calc (eLpNorm f 2 (volume : Measure E2)).toReal
      ≤ (ENNReal.ofReal M * volume K ^ (1 / 2 : ℝ)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK.measure_lt_top.ne)) hle
    _ = M * (volume K).toReal ^ (1 / 2 : ℝ) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, ENNReal.toReal_rpow]

private lemma tendsto_inner_ofRealLp_of_weakStar {K : Set E2} (hK : IsCompact K)
    {f : ℕ → Lp ℝ 2 (volume : Measure E2)} {f₀ : Lp ℝ 2 (volume : Measure E2)}
    (hf_supp : ∀ r, ∀ᵐ x ∂(volume : Measure E2), x ∉ K → f r x = 0)
    (hf₀_supp : ∀ᵐ x ∂(volume : Measure E2), x ∉ K → f₀ x = 0)
    (hf_weak : ∀ h : E2 → ℝ, Integrable h volume →
      Tendsto (fun r ↦ ∫ x, f r x * h x) atTop (𝓝 (∫ x, f₀ x * h x)))
    (z : Lp ℂ 2 (volume : Measure E2)) :
    Tendsto (fun r ↦ inner ℂ z (Complex.ofRealCLM.compLp (f r))) atTop
      (𝓝 (inner ℂ z (Complex.ofRealCLM.compLp f₀))) := by
  have : IsFiniteMeasure ((volume : Measure E2).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hz_int : Integrable (K.indicator (z : E2 → ℂ)) volume :=
    (integrable_indicator_iff hK.measurableSet).mpr
      (((Lp.memLp z).restrict K).integrable (by norm_num))
  have hre_int : Integrable (fun x : E2 ↦ (K.indicator (z : E2 → ℂ) x).re) volume :=
    Complex.reCLM.integrable_comp hz_int
  have him_int : Integrable (fun x : E2 ↦ (K.indicator (z : E2 → ℂ) x).im) volume :=
    Complex.imCLM.integrable_comp hz_int
  have hinner_eq : ∀ (g : Lp ℝ 2 (volume : Measure E2)),
      (∀ᵐ x ∂(volume : Measure E2), x ∉ K → g x = 0) →
      inner ℂ z (Complex.ofRealCLM.compLp g) =
        ((∫ x : E2, g x * (K.indicator (z : E2 → ℂ) x).re : ℝ) : ℂ) -
        Complex.I * ((∫ x : E2, g x * (K.indicator (z : E2 → ℂ) x).im : ℝ) : ℂ) := by
    intro g hgs
    rw [L2.inner_def]
    have hi := L2.integrable_inner (𝕜 := ℂ) z (Complex.ofRealCLM.compLp g)
    apply Complex.ext
    · change Complex.reCLM _ = _
      rw [← Complex.reCLM.integral_comp_comm hi]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero]
      refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp g, hgs] with x hgx hsupp
      by_cases hx : x ∈ K <;> simp [hgx, hx, hsupp, RCLike.inner_apply, mul_comm]
    · change Complex.imCLM _ = _
      rw [← Complex.imCLM.integral_comp_comm hi]
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_re, one_mul, zero_add, zero_sub]
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp g, hgs] with x hgx hsupp
      by_cases hx : x ∈ K <;> simp [hgx, hx, hsupp, RCLike.inner_apply, mul_comm]
  simp_rw [hinner_eq (f _) (hf_supp _), hinner_eq f₀ hf₀_supp]
  exact ((Complex.continuous_ofReal.tendsto _).comp (hf_weak _ hre_int)).sub
    (((Complex.continuous_ofReal.tendsto _).comp (hf_weak _ him_int)).const_mul Complex.I)

private lemma tendsto_divCurl_global {K : Set E2} (hK : IsCompact K) {M C₁ C₂ : ℝ}
    (hM : 0 ≤ M) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {p₁ q₁ p₂ q₂ : ℕ → Lp ℝ 2 (volume : Measure E2)}
    {p₁₀ q₁₀ p₂₀ q₂₀ : Lp ℝ 2 (volume : Measure E2)}
    (hp₁_bdd : ∀ r, ∀ᵐ x ∂(volume : Measure E2), |p₁ r x| ≤ M)
    (hq₁_bdd : ∀ r, ∀ᵐ x ∂(volume : Measure E2), |q₁ r x| ≤ M)
    (hp₂_bdd : ∀ r, ∀ᵐ x ∂(volume : Measure E2), |p₂ r x| ≤ M)
    (hq₂_bdd : ∀ r, ∀ᵐ x ∂(volume : Measure E2), |q₂ r x| ≤ M)
    (hp₁₀_bdd : ∀ᵐ x ∂(volume : Measure E2), |p₁₀ x| ≤ M)
    (hq₁₀_bdd : ∀ᵐ x ∂(volume : Measure E2), |q₁₀ x| ≤ M)
    (hp₂₀_bdd : ∀ᵐ x ∂(volume : Measure E2), |p₂₀ x| ≤ M)
    (hq₂₀_bdd : ∀ᵐ x ∂(volume : Measure E2), |q₂₀ x| ≤ M)
    (hp₁_supp : ∀ r, ∀ᵐ x ∂(volume : Measure E2), x ∉ K → p₁ r x = 0)
    (hq₁_supp : ∀ r, ∀ᵐ x ∂(volume : Measure E2), x ∉ K → q₁ r x = 0)
    (hp₂_supp : ∀ r, ∀ᵐ x ∂(volume : Measure E2), x ∉ K → p₂ r x = 0)
    (hq₂_supp : ∀ r, ∀ᵐ x ∂(volume : Measure E2), x ∉ K → q₂ r x = 0)
    (hp₁₀_supp : ∀ᵐ x ∂(volume : Measure E2), x ∉ K → p₁₀ x = 0)
    (hq₁₀_supp : ∀ᵐ x ∂(volume : Measure E2), x ∉ K → q₁₀ x = 0)
    (hp₂₀_supp : ∀ᵐ x ∂(volume : Measure E2), x ∉ K → p₂₀ x = 0)
    (hq₂₀_supp : ∀ᵐ x ∂(volume : Measure E2), x ∉ K → q₂₀ x = 0)
    (hp₁_weak : ∀ h : E2 → ℝ, Integrable h volume →
      Tendsto (fun r ↦ ∫ x, p₁ r x * h x) atTop (𝓝 (∫ x, p₁₀ x * h x)))
    (hq₁_weak : ∀ h : E2 → ℝ, Integrable h volume →
      Tendsto (fun r ↦ ∫ x, q₁ r x * h x) atTop (𝓝 (∫ x, q₁₀ x * h x)))
    (hp₂_weak : ∀ h : E2 → ℝ, Integrable h volume →
      Tendsto (fun r ↦ ∫ x, p₂ r x * h x) atTop (𝓝 (∫ x, p₂₀ x * h x)))
    (hq₂_weak : ∀ h : E2 → ℝ, Integrable h volume →
      Tendsto (fun r ↦ ∫ x, q₂ r x * h x) atTop (𝓝 (∫ x, q₂₀ x * h x)))
    (hdiv₁ : ∀ (r : ℕ) (B : ℝ) (Φ : 𝓓((⊤ : Opens E2), ℝ)), 0 ≤ B → (∀ x ∈ K, |Φ x| ≤ B) →
      |∫ x, (p₁ r x * fderiv ℝ (Φ : E2 → ℝ) x e0 + q₁ r x * fderiv ℝ (Φ : E2 → ℝ) x e1)| ≤
        C₁ * B)
    (hdiv₂ : ∀ (r : ℕ) (B : ℝ) (Φ : 𝓓((⊤ : Opens E2), ℝ)), 0 ≤ B → (∀ x ∈ K, |Φ x| ≤ B) →
      |∫ x, (p₂ r x * fderiv ℝ (Φ : E2 → ℝ) x e0 + q₂ r x * fderiv ℝ (Φ : E2 → ℝ) x e1)| ≤
        C₂ * B) :
    Tendsto (fun r ↦ ∫ x : E2, (p₁ r x * q₂ r x - q₁ r x * p₂ r x)) atTop
      (𝓝 (∫ x : E2, (p₁₀ x * q₂₀ x - q₁₀ x * p₂₀ x))) := by
  set P₁ : ℕ → Lp ℂ 2 (volume : Measure E2) := fun r ↦ Complex.ofRealCLM.compLp (p₁ r)
  set Q₁ : ℕ → Lp ℂ 2 (volume : Measure E2) := fun r ↦ Complex.ofRealCLM.compLp (q₁ r)
  set P₂ : ℕ → Lp ℂ 2 (volume : Measure E2) := fun r ↦ Complex.ofRealCLM.compLp (p₂ r)
  set Q₂ : ℕ → Lp ℂ 2 (volume : Measure E2) := fun r ↦ Complex.ofRealCLM.compLp (q₂ r)
  set P₁₀ : Lp ℂ 2 (volume : Measure E2) := Complex.ofRealCLM.compLp p₁₀
  set Q₁₀ : Lp ℂ 2 (volume : Measure E2) := Complex.ofRealCLM.compLp q₁₀
  set P₂₀ : Lp ℂ 2 (volume : Measure E2) := Complex.ofRealCLM.compLp p₂₀
  set Q₂₀ : Lp ℂ 2 (volume : Measure E2) := Complex.ofRealCLM.compLp q₂₀
  set B₂ : ℝ := M * (volume K).toReal ^ (1 / 2 : ℝ)
  have hP₁_n : ∀ r, ‖P₁ r‖ ≤ B₂ := fun r ↦
    norm_ofRealLp_le_of_bdd_supp hK hM _ (hp₁_bdd r) (hp₁_supp r)
  have hQ₁_n : ∀ r, ‖Q₁ r‖ ≤ B₂ := fun r ↦
    norm_ofRealLp_le_of_bdd_supp hK hM _ (hq₁_bdd r) (hq₁_supp r)
  have hP₂_n : ∀ r, ‖P₂ r‖ ≤ B₂ := fun r ↦
    norm_ofRealLp_le_of_bdd_supp hK hM _ (hp₂_bdd r) (hp₂_supp r)
  have hQ₂_n : ∀ r, ‖Q₂ r‖ ≤ B₂ := fun r ↦
    norm_ofRealLp_le_of_bdd_supp hK hM _ (hq₂_bdd r) (hq₂_supp r)
  have hP₁_w : ∀ z, Tendsto (fun r ↦ inner ℂ z (P₁ r)) atTop (𝓝 (inner ℂ z P₁₀)) :=
    tendsto_inner_ofRealLp_of_weakStar hK hp₁_supp hp₁₀_supp hp₁_weak
  have hQ₁_w : ∀ z, Tendsto (fun r ↦ inner ℂ z (Q₁ r)) atTop (𝓝 (inner ℂ z Q₁₀)) :=
    tendsto_inner_ofRealLp_of_weakStar hK hq₁_supp hq₁₀_supp hq₁_weak
  have hP₂_w : ∀ z, Tendsto (fun r ↦ inner ℂ z (P₂ r)) atTop (𝓝 (inner ℂ z P₂₀)) :=
    tendsto_inner_ofRealLp_of_weakStar hK hp₂_supp hp₂₀_supp hp₂_weak
  have hQ₂_w : ∀ z, Tendsto (fun r ↦ inner ℂ z (Q₂ r)) atTop (𝓝 (inner ℂ z Q₂₀)) :=
    tendsto_inner_ofRealLp_of_weakStar hK hq₂_supp hq₂₀_supp hq₂_weak
  have hP₁_s : ∀ r, ∀ᵐ x ∂(volume : Measure E2), x ∉ K → P₁ r x = 0 := fun r ↦ by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (p₁ r), hp₁_supp r] with x h1 h2 hx
    simp [P₁, h1, h2 hx]
  have hQ₁_s : ∀ r, ∀ᵐ x ∂(volume : Measure E2), x ∉ K → Q₁ r x = 0 := fun r ↦ by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (q₁ r), hq₁_supp r] with x h1 h2 hx
    simp [Q₁, h1, h2 hx]
  have hT0P₁ : Tendsto (fun r ↦ besselMultiplier0 (P₁ r)) atTop (𝓝 (besselMultiplier0 P₁₀)) :=
    tendsto_besselMultiplier0_strong_of_compact_support hK hP₁_n hP₁_s hP₁_w
  have hT0Q₁ : Tendsto (fun r ↦ besselMultiplier0 (Q₁ r)) atTop (𝓝 (besselMultiplier0 Q₁₀)) :=
    tendsto_besselMultiplier0_strong_of_compact_support hK hQ₁_n hQ₁_s hQ₁_w
  have hdiv₁_s : Tendsto (fun r ↦ besselMultiplier1 (P₁ r) + besselMultiplier2 (Q₁ r))
      atTop (𝓝 (besselMultiplier1 P₁₀ + besselMultiplier2 Q₁₀)) :=
    tendsto_div_besselNegOne_strong hK hM hC₁ hp₁_bdd hq₁_bdd hp₁₀_bdd hq₁₀_bdd
      hp₁_supp hq₁_supp hp₁₀_supp hq₁₀_supp hp₁_weak hq₁_weak hdiv₁
  have hdiv₂_s : Tendsto (fun r ↦ besselMultiplier1 (P₂ r) + besselMultiplier2 (Q₂ r))
      atTop (𝓝 (besselMultiplier1 P₂₀ + besselMultiplier2 Q₂₀)) :=
    tendsto_div_besselNegOne_strong hK hM hC₂ hp₂_bdd hq₂_bdd hp₂₀_bdd hq₂₀_bdd
      hp₂_supp hq₂_supp hp₂₀_supp hq₂₀_supp hp₂_weak hq₂_weak hdiv₂
  have hterm1 : Tendsto (fun r ↦ inner ℂ (besselMultiplier0 (P₁ r)) (besselMultiplier0 (Q₂ r)))
      atTop (𝓝 (inner ℂ (besselMultiplier0 P₁₀) (besselMultiplier0 Q₂₀))) :=
    tendsto_inner_of_tendsto_of_weak hT0P₁
      (fun r ↦ (besselMultiplier0.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hQ₂_n r) (norm_nonneg _)))
      (fun z ↦ by simpa only [← inner_besselMultiplier0_left] using hQ₂_w (besselMultiplier0 z))
  have hterm2 : Tendsto (fun r ↦ inner ℂ (besselMultiplier0 (Q₁ r)) (besselMultiplier0 (P₂ r)))
      atTop (𝓝 (inner ℂ (besselMultiplier0 Q₁₀) (besselMultiplier0 P₂₀))) :=
    tendsto_inner_of_tendsto_of_weak hT0Q₁
      (fun r ↦ (besselMultiplier0.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hP₂_n r) (norm_nonneg _)))
      (fun z ↦ by simpa only [← inner_besselMultiplier0_left] using hP₂_w (besselMultiplier0 z))
  have hterm3 : Tendsto (fun r ↦ inner ℂ (besselMultiplier1 (P₁ r) + besselMultiplier2 (Q₁ r))
      (besselMultiplier1 (Q₂ r) - besselMultiplier2 (P₂ r))) atTop
      (𝓝 (inner ℂ (besselMultiplier1 P₁₀ + besselMultiplier2 Q₁₀)
        (besselMultiplier1 Q₂₀ - besselMultiplier2 P₂₀))) :=
    tendsto_inner_of_tendsto_of_weak hdiv₁_s
      (fun r ↦ (norm_sub_le _ _).trans <| add_le_add
        ((besselMultiplier1.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hQ₂_n r) (norm_nonneg _)))
        ((besselMultiplier2.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hP₂_n r) (norm_nonneg _))))
      (fun z ↦ by
        simp only [inner_sub_right, ← inner_besselMultiplier1_left, ← inner_besselMultiplier2_left]
        exact (hQ₂_w (besselMultiplier1 z)).sub (hP₂_w (besselMultiplier2 z)))
  have hterm4 : Tendsto (fun r ↦ inner ℂ (besselMultiplier1 (Q₁ r) - besselMultiplier2 (P₁ r))
      (besselMultiplier1 (P₂ r) + besselMultiplier2 (Q₂ r))) atTop
      (𝓝 (inner ℂ (besselMultiplier1 Q₁₀ - besselMultiplier2 P₁₀)
        (besselMultiplier1 P₂₀ + besselMultiplier2 Q₂₀))) :=
    tendsto_inner_of_weak_of_tendsto
      (fun r ↦ (norm_sub_le _ _).trans <| add_le_add
        ((besselMultiplier1.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hQ₁_n r) (norm_nonneg _)))
        ((besselMultiplier2.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hP₁_n r) (norm_nonneg _))))
      (fun z ↦ by
        simp only [inner_sub_left, inner_besselMultiplier1_left, inner_besselMultiplier2_left]
        have hb : Tendsto (fun r ↦ inner ℂ (Q₁ r) (besselMultiplier1 z)) atTop
            (𝓝 (inner ℂ Q₁₀ (besselMultiplier1 z))) := by
          simpa only [Function.comp_def, inner_conj_symm] using
            (Complex.continuous_conj.tendsto _).comp (hQ₁_w (besselMultiplier1 z))
        have hc : Tendsto (fun r ↦ inner ℂ (P₁ r) (besselMultiplier2 z)) atTop
            (𝓝 (inner ℂ P₁₀ (besselMultiplier2 z))) := by
          simpa only [Function.comp_def, inner_conj_symm] using
            (Complex.continuous_conj.tendsto _).comp (hP₁_w (besselMultiplier2 z))
        exact hb.sub hc)
      hdiv₂_s
  have hcomplex : Tendsto (fun r ↦ inner ℂ (P₁ r) (Q₂ r) - inner ℂ (Q₁ r) (P₂ r)) atTop
      (𝓝 (inner ℂ P₁₀ Q₂₀ - inner ℂ Q₁₀ P₂₀)) := by
    have hfun : (fun r ↦ inner ℂ (P₁ r) (Q₂ r) - inner ℂ (Q₁ r) (P₂ r)) = fun r ↦
        (inner ℂ (besselMultiplier0 (P₁ r)) (besselMultiplier0 (Q₂ r)) -
          inner ℂ (besselMultiplier0 (Q₁ r)) (besselMultiplier0 (P₂ r))) +
          inner ℂ (besselMultiplier1 (P₁ r) + besselMultiplier2 (Q₁ r))
            (besselMultiplier1 (Q₂ r) - besselMultiplier2 (P₂ r)) -
          inner ℂ (besselMultiplier1 (Q₁ r) - besselMultiplier2 (P₁ r))
            (besselMultiplier1 (P₂ r) + besselMultiplier2 (Q₂ r)) :=
      funext fun r ↦ divCurl_inner_identity _ _ _ _
    rw [hfun, divCurl_inner_identity P₁₀ Q₁₀ P₂₀ Q₂₀]
    exact ((hterm1.sub hterm2).add hterm3).sub hterm4
  have hre := (Complex.reCLM.continuous.tendsto _).comp hcomplex
  have hval : ∀ (a b c d : Lp ℝ 2 (volume : Measure E2)),
      (inner ℂ (Complex.ofRealCLM.compLp a) (Complex.ofRealCLM.compLp b) -
        inner ℂ (Complex.ofRealCLM.compLp c) (Complex.ofRealCLM.compLp d)).re =
        ∫ x : E2, (a x * b x - c x * d x) := fun a b c d ↦ by
    have hi : ∀ u v : Lp ℝ 2 (volume : Measure E2), Integrable (fun x : E2 ↦ u x * v x) volume :=
      fun u v ↦ (L2.integrable_inner (𝕜 := ℝ) u v).congr (.of_forall fun x ↦ by simp [mul_comm])
    rw [inner_ofRealLp, inner_ofRealLp, ← Complex.ofReal_sub, Complex.ofReal_re,
      integral_sub (hi a b) (hi c d)]
  simpa only [Function.comp_def, Complex.reCLM_apply, P₁, Q₁, P₂, Q₂, P₁₀, Q₁₀, P₂₀, Q₂₀, hval]
    using hre

/-! ### Localization and the 2D Murat–Tartar Div–Curl Lemma -/

private lemma localize_lp2 {Ω : Opens E2} {K : Set E2} (hK : IsCompact K) (ψ : 𝓓(Ω, ℝ))
    (hψK : tsupport (ψ : E2 → ℝ) ⊆ K) {F : E2 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF_meas : AEStronglyMeasurable F (volume.restrict (Ω : Set E2)))
    (hF_bdd : ∀ᵐ x ∂(volume.restrict (Ω : Set E2)), |F x| ≤ M) :
    ∃ (f : Lp ℝ 2 (volume : Measure E2)),
      (∀ᵐ x ∂(volume : Measure E2), f x = ψ x * (Ω : Set E2).indicator F x) ∧
      (∀ᵐ x ∂(volume : Measure E2), |f x| ≤ ‖(ψ : E2 →ᵇ ℝ)‖ * M) ∧
      (∀ᵐ x ∂(volume : Measure E2), x ∉ K → f x = 0) := by
  let g : E2 → ℝ := fun x ↦ ψ x * (Ω : Set E2).indicator F x
  have hg_meas : AEStronglyMeasurable g (volume : Measure E2) :=
    ψ.continuous.aestronglyMeasurable.mul
      ((aestronglyMeasurable_indicator_iff Ω.isOpen.measurableSet).mpr hF_meas)
  have hg_bdd : ∀ᵐ x ∂(volume : Measure E2), |g x| ≤ ‖(ψ : E2 →ᵇ ℝ)‖ * M := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp hF_bdd] with x hx
    dsimp only [g]; rw [abs_mul]
    by_cases hΩ : x ∈ (Ω : Set E2)
    · rw [indicator_of_mem hΩ]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using (ψ : E2 →ᵇ ℝ).norm_coe_le_norm x)
        (hx hΩ) (abs_nonneg _) (norm_nonneg _)
    · rw [indicator_of_notMem hΩ, abs_zero, mul_zero]; exact mul_nonneg (norm_nonneg _) hM
  have hg_supp : ∀ x, x ∉ K → g x = 0 := fun x hx ↦ by
    have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψK hm)
    simp [g, h0]
  have : IsFiniteMeasure ((volume : Measure E2).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hg_mem : MemLp g 2 (volume : Measure E2) :=
    ((memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr
      ((memLp_top_of_bound hg_meas.restrict (‖(ψ : E2 →ᵇ ℝ)‖ * M)
        (ae_restrict_of_ae (hg_bdd.mono fun x hx ↦ by rwa [Real.norm_eq_abs]))).mono_exponent
        le_top)).ae_eq (.of_forall fun x ↦ by by_cases hm : x ∈ K <;> simp [hm, hg_supp])
  refine ⟨hg_mem.toLp g, hg_mem.coeFn_toLp, ?_, ?_⟩
  · filter_upwards [hg_mem.coeFn_toLp, hg_bdd] with x h1 h2; rwa [h1]
  · filter_upwards [hg_mem.coeFn_toLp] with x h1 hx; rw [h1, hg_supp x hx]

private lemma localize_weakStar {Ω : Opens E2} (ψ : 𝓓(Ω, ℝ)) {F : ℕ → E2 → ℝ} {F₀ : E2 → ℝ}
    {f : ℕ → Lp ℝ 2 (volume : Measure E2)} {f₀ : Lp ℝ 2 (volume : Measure E2)}
    (hf_ae : ∀ r, ∀ᵐ x ∂(volume : Measure E2), f r x = ψ x * (Ω : Set E2).indicator (F r) x)
    (hf₀_ae : ∀ᵐ x ∂(volume : Measure E2), f₀ x = ψ x * (Ω : Set E2).indicator F₀ x)
    (hF_weak : ∀ h : E2 → ℝ, IntegrableOn h (Ω : Set E2) volume →
      Tendsto (fun r ↦ ∫ x in (Ω : Set E2), F r x * h x) atTop
        (𝓝 (∫ x in (Ω : Set E2), F₀ x * h x))) :
    ∀ h : E2 → ℝ, Integrable h volume →
      Tendsto (fun r ↦ ∫ x : E2, f r x * h x) atTop (𝓝 (∫ x : E2, f₀ x * h x)) := by
  intro h hh
  have hψh : IntegrableOn (fun x : E2 ↦ ψ x * h x) (Ω : Set E2) volume :=
    ((hh.norm.const_mul ‖(ψ : E2 →ᵇ ℝ)‖).mono'
      (ψ.continuous.aestronglyMeasurable.mul hh.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using (ψ : E2 →ᵇ ℝ).norm_coe_le_norm x)
          (abs_nonneg _))).integrableOn
  have hrewrite : ∀ (g : Lp ℝ 2 (volume : Measure E2)) (G : E2 → ℝ),
      (∀ᵐ x ∂(volume : Measure E2), g x = ψ x * (Ω : Set E2).indicator G x) →
      ∫ x : E2, g x * h x = ∫ x in (Ω : Set E2), G x * (ψ x * h x) := fun g G hgae ↦ by
    rw [← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae (hgae.mono fun x hx ↦ ?_)
    dsimp only
    by_cases hΩ : x ∈ (Ω : Set E2)
    · rw [hx, indicator_of_mem hΩ, indicator_of_mem hΩ]; ring
    · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hΩ (ψ.tsupport_subset hm)
      simp [hx, hΩ, h0]
  simp_rw [hrewrite (f _) (F _) (hf_ae _), hrewrite f₀ F₀ hf₀_ae]
  exact hF_weak _ hψh

private lemma localize_div_orderZero {Ω : Opens E2} {K : Set E2} (ψ : 𝓓(Ω, ℝ))
    (hψK : tsupport (ψ : E2 → ℝ) ⊆ K) {P Q : ℕ → E2 → ℝ} {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hP_meas : ∀ r, AEStronglyMeasurable (P r) (volume.restrict (Ω : Set E2)))
    (hQ_meas : ∀ r, AEStronglyMeasurable (Q r) (volume.restrict (Ω : Set E2)))
    (hP_bdd : ∀ r, ∀ᵐ x ∂(volume.restrict (Ω : Set E2)), |P r x| ≤ M)
    (hQ_bdd : ∀ r, ∀ᵐ x ∂(volume.restrict (Ω : Set E2)), |Q r x| ≤ M)
    {p q : ℕ → Lp ℝ 2 (volume : Measure E2)}
    (hp_ae : ∀ r, ∀ᵐ x ∂(volume : Measure E2), p r x = ψ x * (Ω : Set E2).indicator (P r) x)
    (hq_ae : ∀ r, ∀ᵐ x ∂(volume : Measure E2), q r x = ψ x * (Ω : Set E2).indicator (Q r) x)
    (hdiv : ∀ (r : ℕ) (B : ℝ) (φ : 𝓓(Ω, ℝ)), 0 ≤ B →
      tsupport (φ : E2 → ℝ) ⊆ K → (∀ x, |φ x| ≤ B) →
      |∫ x in (Ω : Set E2), (P r x * fderiv ℝ (φ : E2 → ℝ) x e0 +
        Q r x * fderiv ℝ (φ : E2 → ℝ) x e1)| ≤ C * B) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (r : ℕ) (B : ℝ) (Φ : 𝓓((⊤ : Opens E2), ℝ)), 0 ≤ B →
      (∀ x ∈ K, |Φ x| ≤ B) →
      |∫ x : E2, (p r x * fderiv ℝ (Φ : E2 → ℝ) x e0 + q r x * fderiv ℝ (Φ : E2 → ℝ) x e1)| ≤
        C' * B := by
  have hd_int : ∀ v : E2, IntegrableOn (fun x : E2 ↦ |fderiv ℝ (ψ : E2 → ℝ) x v|)
      (Ω : Set E2) volume := fun v ↦
    (((ψ.contDiff.continuous_fderiv (by simp)).clm_apply
      continuous_const).abs.integrable_of_hasCompactSupport
      (((ψ.hasCompactSupport.fderiv ℝ).comp_left (g := fun L : E2 →L[ℝ] ℝ ↦ L v)
        (by simp)).comp_left abs_zero)).integrableOn
  set D : ℝ := (∫ x in (Ω : Set E2), |fderiv ℝ (ψ : E2 → ℝ) x e0|) +
    ∫ x in (Ω : Set E2), |fderiv ℝ (ψ : E2 → ℝ) x e1|
  have hD_nn : 0 ≤ D := add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
    (integral_nonneg fun _ ↦ abs_nonneg _)
  set C' : ℝ := C * ‖(ψ : E2 →ᵇ ℝ)‖ + M * D
  refine ⟨C', by positivity, fun r B Φ hB hΦB ↦ ?_⟩
  let ψΦ : 𝓓(Ω, ℝ) := ⟨fun x ↦ ψ x * Φ x, ψ.contDiff.mul Φ.contDiff,
    ψ.hasCompactSupport.mul_right, (tsupport_mul_subset_left).trans ψ.tsupport_subset⟩
  have hψΦ_K : tsupport (ψΦ : E2 → ℝ) ⊆ K := (tsupport_mul_subset_left).trans hψK
  have hψΦ_bdd : ∀ x, |ψΦ x| ≤ ‖(ψ : E2 →ᵇ ℝ)‖ * B := fun x ↦ by
    change |ψ x * Φ x| ≤ _; rw [abs_mul]
    by_cases hx : x ∈ K
    · exact mul_le_mul (by simpa [Real.norm_eq_abs] using (ψ : E2 →ᵇ ℝ).norm_coe_le_norm x)
        (hΦB x hx) (abs_nonneg _) (norm_nonneg _)
    · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψK hm)
      rw [h0, abs_zero, zero_mul]; exact mul_nonneg (norm_nonneg _) hB
  have hprod : ∀ (x v : E2), fderiv ℝ (ψΦ : E2 → ℝ) x v =
      ψ x * fderiv ℝ (Φ : E2 → ℝ) x v + Φ x * fderiv ℝ (ψ : E2 → ℝ) x v := fun x v ↦ by
    have hd := ((ψ.contDiff.differentiable (by simp) x).hasFDerivAt.mul
      (Φ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
    have hval := congrArg (fun L : E2 →L[ℝ] ℝ ↦ L v) hd
    change fderiv ℝ (fun y ↦ ψ y * Φ y) x v = _ at hval
    simpa [ψΦ, mul_comm] using hval
  have hint_prod : IntegrableOn (fun x : E2 ↦ P r x * fderiv ℝ (ψΦ : E2 → ℝ) x e0 +
      Q r x * fderiv ℝ (ψΦ : E2 → ℝ) x e1) (Ω : Set E2) volume := by
    have h1 : ∀ (F : E2 → ℝ) (v : E2), AEStronglyMeasurable F (volume.restrict (Ω : Set E2)) →
        (∀ᵐ x ∂(volume.restrict (Ω : Set E2)), |F x| ≤ M) →
        IntegrableOn (fun x : E2 ↦ F x * fderiv ℝ (ψΦ : E2 → ℝ) x v) (Ω : Set E2) volume :=
      fun F v hFm hFb ↦ by
        have hd : IntegrableOn (fun x : E2 ↦ fderiv ℝ (ψΦ : E2 → ℝ) x v) (Ω : Set E2) volume :=
          (((ψΦ.contDiff.continuous_fderiv (by simp)).clm_apply
            continuous_const).integrable_of_hasCompactSupport
            ((ψΦ.hasCompactSupport.fderiv ℝ).comp_left (g := fun L : E2 →L[ℝ] ℝ ↦ L v)
              (by simp))).integrableOn
        exact (hd.norm.const_mul M).mono' (hFm.mul hd.aestronglyMeasurable) <|
          hFb.mono fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    exact (h1 (P r) e0 (hP_meas r) (hP_bdd r)).add (h1 (Q r) e1 (hQ_meas r) (hQ_bdd r))
  have hint_rem : IntegrableOn (fun x : E2 ↦ (P r x * fderiv ℝ (ψ : E2 → ℝ) x e0 +
      Q r x * fderiv ℝ (ψ : E2 → ℝ) x e1) * Φ x) (Ω : Set E2) volume := by
    have h1 : ∀ (F : E2 → ℝ) (v : E2), AEStronglyMeasurable F (volume.restrict (Ω : Set E2)) →
        (∀ᵐ x ∂(volume.restrict (Ω : Set E2)), |F x| ≤ M) →
        IntegrableOn (fun x : E2 ↦ F x * fderiv ℝ (ψ : E2 → ℝ) x v * Φ x) (Ω : Set E2) volume :=
      fun F v hFm hFb ↦ by
        have hdom : IntegrableOn (fun x : E2 ↦ M * B * |fderiv ℝ (ψ : E2 → ℝ) x v|)
            (Ω : Set E2) volume := (hd_int v).const_mul (M * B)
        refine hdom.mono' ((hFm.mul ((ψ.contDiff.continuous_fderiv (by simp)).clm_apply
          continuous_const).aestronglyMeasurable).mul Φ.continuous.aestronglyMeasurable) ?_
        filter_upwards [hFb] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        by_cases hxK : x ∈ K
        · calc |F x| * |fderiv ℝ (ψ : E2 → ℝ) x v| * |Φ x|
              ≤ M * |fderiv ℝ (ψ : E2 → ℝ) x v| * B := by
                exact mul_le_mul (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
                  (hΦB x hxK) (abs_nonneg _) (mul_nonneg hM (abs_nonneg _))
            _ = M * B * |fderiv ℝ (ψ : E2 → ℝ) x v| := by ring
        · have hd0 : fderiv ℝ (ψ : E2 → ℝ) x = 0 := by
            have hev : (ψ : E2 → ℝ) =ᶠ[𝓝 x] 0 :=
              notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hxK (hψK hm)
            rw [hev.fderiv_eq]; simp [Pi.zero_def]
          simp [hd0]
    have hsum := (h1 (P r) e0 (hP_meas r) (hP_bdd r)).add (h1 (Q r) e1 (hQ_meas r) (hQ_bdd r))
    exact hsum.congr_fun (fun x _ ↦ by dsimp only [Pi.add_apply]; ring) Ω.isOpen.measurableSet
  have hsplit : ∫ x : E2, (p r x * fderiv ℝ (Φ : E2 → ℝ) x e0 +
        q r x * fderiv ℝ (Φ : E2 → ℝ) x e1) =
      (∫ x in (Ω : Set E2), (P r x * fderiv ℝ (ψΦ : E2 → ℝ) x e0 +
        Q r x * fderiv ℝ (ψΦ : E2 → ℝ) x e1)) -
      ∫ x in (Ω : Set E2), (P r x * fderiv ℝ (ψ : E2 → ℝ) x e0 +
        Q r x * fderiv ℝ (ψ : E2 → ℝ) x e1) * Φ x := by
    rw [← integral_sub hint_prod hint_rem, ← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [hp_ae r, hq_ae r] with x hpx hqx
    by_cases hΩ : x ∈ (Ω : Set E2)
    · rw [hpx, hqx, indicator_of_mem hΩ, indicator_of_mem hΩ, indicator_of_mem hΩ,
        hprod x e0, hprod x e1]; ring
    · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hΩ (ψ.tsupport_subset hm)
      simp [hpx, hqx, hΩ, h0]
  have hrem_le : |∫ x in (Ω : Set E2), (P r x * fderiv ℝ (ψ : E2 → ℝ) x e0 +
      Q r x * fderiv ℝ (ψ : E2 → ℝ) x e1) * Φ x| ≤ M * D * B := by
    have hdom_int : IntegrableOn (fun x : E2 ↦ M * B * |fderiv ℝ (ψ : E2 → ℝ) x e0| +
        M * B * |fderiv ℝ (ψ : E2 → ℝ) x e1|) (Ω : Set E2) volume :=
      ((hd_int e0).const_mul (M * B)).add ((hd_int e1).const_mul (M * B))
    calc |∫ x in (Ω : Set E2), (P r x * fderiv ℝ (ψ : E2 → ℝ) x e0 +
            Q r x * fderiv ℝ (ψ : E2 → ℝ) x e1) * Φ x|
        ≤ ∫ x in (Ω : Set E2), |(P r x * fderiv ℝ (ψ : E2 → ℝ) x e0 +
            Q r x * fderiv ℝ (ψ : E2 → ℝ) x e1) * Φ x| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun x : E2 ↦ (P r x * fderiv ℝ (ψ : E2 → ℝ) x e0 +
              Q r x * fderiv ℝ (ψ : E2 → ℝ) x e1) * Φ x)
      _ ≤ ∫ x in (Ω : Set E2), (M * B * |fderiv ℝ (ψ : E2 → ℝ) x e0| +
            M * B * |fderiv ℝ (ψ : E2 → ℝ) x e1|) := by
          refine integral_mono_ae hint_rem.abs hdom_int ?_
          filter_upwards [hP_bdd r, hQ_bdd r] with x hp hq
          by_cases hxK : x ∈ K
          · calc |(P r x * fderiv ℝ (ψ : E2 → ℝ) x e0 +
                    Q r x * fderiv ℝ (ψ : E2 → ℝ) x e1) * Φ x|
                = |P r x * fderiv ℝ (ψ : E2 → ℝ) x e0 +
                    Q r x * fderiv ℝ (ψ : E2 → ℝ) x e1| * |Φ x| := abs_mul _ _
              _ ≤ (|P r x| * |fderiv ℝ (ψ : E2 → ℝ) x e0| +
                    |Q r x| * |fderiv ℝ (ψ : E2 → ℝ) x e1|) * B := by
                  refine mul_le_mul ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul]))
                    (hΦB x hxK) (abs_nonneg _) (by positivity)
              _ ≤ (M * |fderiv ℝ (ψ : E2 → ℝ) x e0| +
                    M * |fderiv ℝ (ψ : E2 → ℝ) x e1|) * B := by
                  gcongr
              _ = M * B * |fderiv ℝ (ψ : E2 → ℝ) x e0| +
                    M * B * |fderiv ℝ (ψ : E2 → ℝ) x e1| := by ring
          · have hd0 : fderiv ℝ (ψ : E2 → ℝ) x = 0 := by
              have hev : (ψ : E2 → ℝ) =ᶠ[𝓝 x] 0 :=
                notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hxK (hψK hm)
              rw [hev.fderiv_eq]; simp [Pi.zero_def]
            simp [hd0]
      _ = M * D * B := by
          rw [integral_add ((hd_int e0).const_mul _) ((hd_int e1).const_mul _),
            integral_const_mul, integral_const_mul]
          dsimp only [D]; ring
  rw [hsplit]
  calc _ ≤ |∫ x in (Ω : Set E2), (P r x * fderiv ℝ (ψΦ : E2 → ℝ) x e0 +
              Q r x * fderiv ℝ (ψΦ : E2 → ℝ) x e1)| +
            |∫ x in (Ω : Set E2), (P r x * fderiv ℝ (ψ : E2 → ℝ) x e0 +
              Q r x * fderiv ℝ (ψ : E2 → ℝ) x e1) * Φ x| := abs_sub _ _
    _ ≤ C * (‖(ψ : E2 →ᵇ ℝ)‖ * B) + M * D * B :=
        add_le_add (hdiv r (‖(ψ : E2 →ᵇ ℝ)‖ * B) ψΦ (mul_nonneg (norm_nonneg _) hB) hψΦ_K hψΦ_bdd)
          hrem_le
    _ = C' * B := by dsimp only [C']; ring

/-- **Two-dimensional Murat–Tartar div–curl lemma** (test-function form): if `(P₁ r, Q₁ r)` and
`(P₂ r, Q₂ r)` are uniformly bounded in `L^∞(Ω)` on an open set `Ω ⊆ ℝ²`, converge weak-$*$ to
`(P₁₀, Q₁₀)` and `(P₂₀, Q₂₀)`, and have distributional divergences uniformly bounded of order zero
on every compact subset of `Ω`, then `P₁ r * Q₂ r - Q₁ r * P₂ r` converges distributionally against
every test function `φ : 𝓓(Ω, ℝ)` to `P₁₀ * Q₂₀ - Q₁₀ * P₂₀`. -/
theorem tendsto_divCurl_pairing_of_weakStar {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {P₁ Q₁ P₂ Q₂ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {P₁₀ Q₁₀ P₂₀ Q₂₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hP₁_meas : ∀ r, AEStronglyMeasurable (P₁ r) (volume.restrict (Ω : Set _)))
    (hQ₁_meas : ∀ r, AEStronglyMeasurable (Q₁ r) (volume.restrict (Ω : Set _)))
    (hP₂_meas : ∀ r, AEStronglyMeasurable (P₂ r) (volume.restrict (Ω : Set _)))
    (hQ₂_meas : ∀ r, AEStronglyMeasurable (Q₂ r) (volume.restrict (Ω : Set _)))
    (hP₁₀_meas : AEStronglyMeasurable P₁₀ (volume.restrict (Ω : Set _)))
    (hQ₁₀_meas : AEStronglyMeasurable Q₁₀ (volume.restrict (Ω : Set _)))
    (hP₂₀_meas : AEStronglyMeasurable P₂₀ (volume.restrict (Ω : Set _)))
    (hQ₂₀_meas : AEStronglyMeasurable Q₂₀ (volume.restrict (Ω : Set _)))
    (hP₁_bdd : ∀ r, ∀ᵐ p ∂(volume.restrict (Ω : Set _)), |P₁ r p| ≤ M)
    (hQ₁_bdd : ∀ r, ∀ᵐ p ∂(volume.restrict (Ω : Set _)), |Q₁ r p| ≤ M)
    (hP₂_bdd : ∀ r, ∀ᵐ p ∂(volume.restrict (Ω : Set _)), |P₂ r p| ≤ M)
    (hQ₂_bdd : ∀ r, ∀ᵐ p ∂(volume.restrict (Ω : Set _)), |Q₂ r p| ≤ M)
    (hP₁₀_bdd : ∀ᵐ p ∂(volume.restrict (Ω : Set _)), |P₁₀ p| ≤ M)
    (hQ₁₀_bdd : ∀ᵐ p ∂(volume.restrict (Ω : Set _)), |Q₁₀ p| ≤ M)
    (hP₂₀_bdd : ∀ᵐ p ∂(volume.restrict (Ω : Set _)), |P₂₀ p| ≤ M)
    (hQ₂₀_bdd : ∀ᵐ p ∂(volume.restrict (Ω : Set _)), |Q₂₀ p| ≤ M)
    (hP₁_weak : ∀ h : EuclideanSpace ℝ (Fin 2) → ℝ, IntegrableOn h (Ω : Set _) volume →
      Tendsto (fun r ↦ ∫ p in (Ω : Set _), P₁ r p * h p) atTop
        (𝓝 (∫ p in (Ω : Set _), P₁₀ p * h p)))
    (hQ₁_weak : ∀ h : EuclideanSpace ℝ (Fin 2) → ℝ, IntegrableOn h (Ω : Set _) volume →
      Tendsto (fun r ↦ ∫ p in (Ω : Set _), Q₁ r p * h p) atTop
        (𝓝 (∫ p in (Ω : Set _), Q₁₀ p * h p)))
    (hP₂_weak : ∀ h : EuclideanSpace ℝ (Fin 2) → ℝ, IntegrableOn h (Ω : Set _) volume →
      Tendsto (fun r ↦ ∫ p in (Ω : Set _), P₂ r p * h p) atTop
        (𝓝 (∫ p in (Ω : Set _), P₂₀ p * h p)))
    (hQ₂_weak : ∀ h : EuclideanSpace ℝ (Fin 2) → ℝ, IntegrableOn h (Ω : Set _) volume →
      Tendsto (fun r ↦ ∫ p in (Ω : Set _), Q₂ r p * h p) atTop
        (𝓝 (∫ p in (Ω : Set _), Q₂₀ p * h p)))
    (hdiv₁ : ∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K → K ⊆ (Ω : Set _) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ) (B : ℝ) (φ : 𝓓(Ω, ℝ)), 0 ≤ B →
        tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ K → (∀ x, |φ x| ≤ B) →
        |∫ p in (Ω : Set _),
          (P₁ r p * fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 0 1) +
            Q₁ r p * fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 1 1))| ≤
          C * B)
    (hdiv₂ : ∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K → K ⊆ (Ω : Set _) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ) (B : ℝ) (φ : 𝓓(Ω, ℝ)), 0 ≤ B →
        tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ K → (∀ x, |φ x| ≤ B) →
        |∫ p in (Ω : Set _),
          (P₂ r p * fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 0 1) +
            Q₂ r p * fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 1 1))| ≤
          C * B)
    (φ : 𝓓(Ω, ℝ)) :
    Tendsto (fun r ↦ ∫ p in (Ω : Set _), (P₁ r p * Q₂ r p - Q₁ r p * P₂ r p) * φ p) atTop
      (𝓝 (∫ p in (Ω : Set _), (P₁₀ p * Q₂₀ p - Q₁₀ p * P₂₀ p) * φ p)) := by
  obtain ⟨ηfun, -, hη_smooth, -, hη_one, hη_cs, hη_ts, -, -, -⟩ :=
    φ.hasCompactSupport.isCompact.exists_contDiff_cutoff_with_bounds Ω.isOpen φ.tsupport_subset
  let η : 𝓓(Ω, ℝ) := ⟨ηfun, hη_smooth, hη_cs, hη_ts⟩
  set K : Set E2 := tsupport (η : E2 → ℝ)
  have hK : IsCompact K := η.hasCompactSupport.isCompact
  have hKΩ : K ⊆ (Ω : Set E2) := η.tsupport_subset
  have hφK : tsupport (φ : E2 → ℝ) ⊆ K := fun x hx ↦ by
    have h1 : η x = 1 := interior_subset (hη_one hx)
    exact subset_tsupport _ (show η x ≠ 0 by rw [h1]; exact one_ne_zero)
  choose p₁ hp₁_ae hp₁_bdd hp₁_supp using fun r ↦
    localize_lp2 hK φ hφK hM (hP₁_meas r) (hP₁_bdd r)
  choose q₁ hq₁_ae hq₁_bdd hq₁_supp using fun r ↦
    localize_lp2 hK φ hφK hM (hQ₁_meas r) (hQ₁_bdd r)
  choose p₂ hp₂_ae hp₂_bdd hp₂_supp using fun r ↦
    localize_lp2 hK η subset_rfl hM (hP₂_meas r) (hP₂_bdd r)
  choose q₂ hq₂_ae hq₂_bdd hq₂_supp using fun r ↦
    localize_lp2 hK η subset_rfl hM (hQ₂_meas r) (hQ₂_bdd r)
  obtain ⟨p₁₀, hp₁₀_ae, hp₁₀_bdd, hp₁₀_supp⟩ := localize_lp2 hK φ hφK hM hP₁₀_meas hP₁₀_bdd
  obtain ⟨q₁₀, hq₁₀_ae, hq₁₀_bdd, hq₁₀_supp⟩ := localize_lp2 hK φ hφK hM hQ₁₀_meas hQ₁₀_bdd
  obtain ⟨p₂₀, hp₂₀_ae, hp₂₀_bdd, hp₂₀_supp⟩ := localize_lp2 hK η subset_rfl hM hP₂₀_meas hP₂₀_bdd
  obtain ⟨q₂₀, hq₂₀_ae, hq₂₀_bdd, hq₂₀_supp⟩ := localize_lp2 hK η subset_rfl hM hQ₂₀_meas hQ₂₀_bdd
  obtain ⟨C₁, hC₁, hdiv₁_K⟩ := hdiv₁ K hK hKΩ
  obtain ⟨C₂, hC₂, hdiv₂_K⟩ := hdiv₂ K hK hKΩ
  obtain ⟨C₁', hC₁', hdiv₁_loc⟩ := localize_div_orderZero φ hφK hM hC₁ hP₁_meas hQ₁_meas hP₁_bdd
    hQ₁_bdd hp₁_ae hq₁_ae hdiv₁_K
  obtain ⟨C₂', hC₂', hdiv₂_loc⟩ := localize_div_orderZero η subset_rfl hM hC₂ hP₂_meas hQ₂_meas
    hP₂_bdd hQ₂_bdd hp₂_ae hq₂_ae hdiv₂_K
  set M' : ℝ := max ‖(φ : E2 →ᵇ ℝ)‖ ‖(η : E2 →ᵇ ℝ)‖ * M
  have hM'_nn : 0 ≤ M' := mul_nonneg (le_trans (norm_nonneg _) (le_max_left _ _)) hM
  have hle_φ : ‖(φ : E2 →ᵇ ℝ)‖ * M ≤ M' := mul_le_mul_of_nonneg_right (le_max_left _ _) hM
  have hle_η : ‖(η : E2 →ᵇ ℝ)‖ * M ≤ M' := mul_le_mul_of_nonneg_right (le_max_right _ _) hM
  have hglob := tendsto_divCurl_global hK hM'_nn hC₁' hC₂'
    (fun r ↦ (hp₁_bdd r).mono fun _ h ↦ h.trans hle_φ)
    (fun r ↦ (hq₁_bdd r).mono fun _ h ↦ h.trans hle_φ)
    (fun r ↦ (hp₂_bdd r).mono fun _ h ↦ h.trans hle_η)
    (fun r ↦ (hq₂_bdd r).mono fun _ h ↦ h.trans hle_η)
    (hp₁₀_bdd.mono fun _ h ↦ h.trans hle_φ) (hq₁₀_bdd.mono fun _ h ↦ h.trans hle_φ)
    (hp₂₀_bdd.mono fun _ h ↦ h.trans hle_η) (hq₂₀_bdd.mono fun _ h ↦ h.trans hle_η)
    hp₁_supp hq₁_supp hp₂_supp hq₂_supp hp₁₀_supp hq₁₀_supp hp₂₀_supp hq₂₀_supp
    (localize_weakStar φ hp₁_ae hp₁₀_ae hP₁_weak) (localize_weakStar φ hq₁_ae hq₁₀_ae hQ₁_weak)
    (localize_weakStar η hp₂_ae hp₂₀_ae hP₂_weak) (localize_weakStar η hq₂_ae hq₂₀_ae hQ₂_weak)
    hdiv₁_loc hdiv₂_loc
  have hpair_eq : ∀ (a b c d : Lp ℝ 2 (volume : Measure E2)) (A B C D : E2 → ℝ),
      (∀ᵐ x ∂(volume : Measure E2), a x = φ x * (Ω : Set E2).indicator A x) →
      (∀ᵐ x ∂(volume : Measure E2), b x = φ x * (Ω : Set E2).indicator B x) →
      (∀ᵐ x ∂(volume : Measure E2), c x = η x * (Ω : Set E2).indicator C x) →
      (∀ᵐ x ∂(volume : Measure E2), d x = η x * (Ω : Set E2).indicator D x) →
      ∫ x : E2, (a x * d x - b x * c x) =
        ∫ x in (Ω : Set E2), (A x * D x - B x * C x) * φ x := by
    intro a b c d A B C D ha hb hc hd
    rw [← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [ha, hb, hc, hd] with x hax hbx hcx hdx
    by_cases hx : x ∈ tsupport (φ : E2 → ℝ)
    · have hΩ : x ∈ (Ω : Set E2) := φ.tsupport_subset hx
      have hη1 : η x = 1 := interior_subset (hη_one hx)
      rw [hax, hbx, hcx, hdx, hη1, one_mul, indicator_of_mem hΩ, indicator_of_mem hΩ,
        indicator_of_mem hΩ, indicator_of_mem hΩ, indicator_of_mem hΩ]; ring
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      by_cases hΩ : x ∈ (Ω : Set E2) <;> simp [hax, hbx, hcx, hdx, hφ0, hΩ]
  simp_rw [hpair_eq (p₁ _) (q₁ _) (p₂ _) (q₂ _) (P₁ _) (Q₁ _) (P₂ _) (Q₂ _)
    (hp₁_ae _) (hq₁_ae _) (hp₂_ae _) (hq₂_ae _),
    hpair_eq p₁₀ q₁₀ p₂₀ q₂₀ P₁₀ Q₁₀ P₂₀ Q₂₀ hp₁₀_ae hq₁₀_ae hp₂₀_ae hq₂₀_ae] at hglob
  exact hglob

/-- **Two-dimensional Murat–Tartar div–curl lemma** (`L^∞`-weak-$*$ form): under the hypotheses of
`tendsto_divCurl_pairing_of_weakStar`, `P₁ r * Q₂ r - Q₁ r * P₂ r` converges weak-$*$ in `L^∞(Ω)`
(against every `h` with `IntegrableOn h (Ω : Set _) volume`) to `P₁₀ * Q₂₀ - Q₁₀ * P₂₀`. -/
theorem tendsto_divCurl_pairing_of_weakStar_integrableOn {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {P₁ Q₁ P₂ Q₂ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {P₁₀ Q₁₀ P₂₀ Q₂₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hP₁_meas : ∀ r, AEStronglyMeasurable (P₁ r) (volume.restrict (Ω : Set _)))
    (hQ₁_meas : ∀ r, AEStronglyMeasurable (Q₁ r) (volume.restrict (Ω : Set _)))
    (hP₂_meas : ∀ r, AEStronglyMeasurable (P₂ r) (volume.restrict (Ω : Set _)))
    (hQ₂_meas : ∀ r, AEStronglyMeasurable (Q₂ r) (volume.restrict (Ω : Set _)))
    (hP₁₀_meas : AEStronglyMeasurable P₁₀ (volume.restrict (Ω : Set _)))
    (hQ₁₀_meas : AEStronglyMeasurable Q₁₀ (volume.restrict (Ω : Set _)))
    (hP₂₀_meas : AEStronglyMeasurable P₂₀ (volume.restrict (Ω : Set _)))
    (hQ₂₀_meas : AEStronglyMeasurable Q₂₀ (volume.restrict (Ω : Set _)))
    (hP₁_bdd : ∀ r, ∀ᵐ p ∂(volume.restrict (Ω : Set _)), |P₁ r p| ≤ M)
    (hQ₁_bdd : ∀ r, ∀ᵐ p ∂(volume.restrict (Ω : Set _)), |Q₁ r p| ≤ M)
    (hP₂_bdd : ∀ r, ∀ᵐ p ∂(volume.restrict (Ω : Set _)), |P₂ r p| ≤ M)
    (hQ₂_bdd : ∀ r, ∀ᵐ p ∂(volume.restrict (Ω : Set _)), |Q₂ r p| ≤ M)
    (hP₁₀_bdd : ∀ᵐ p ∂(volume.restrict (Ω : Set _)), |P₁₀ p| ≤ M)
    (hQ₁₀_bdd : ∀ᵐ p ∂(volume.restrict (Ω : Set _)), |Q₁₀ p| ≤ M)
    (hP₂₀_bdd : ∀ᵐ p ∂(volume.restrict (Ω : Set _)), |P₂₀ p| ≤ M)
    (hQ₂₀_bdd : ∀ᵐ p ∂(volume.restrict (Ω : Set _)), |Q₂₀ p| ≤ M)
    (hP₁_weak : ∀ h : EuclideanSpace ℝ (Fin 2) → ℝ, IntegrableOn h (Ω : Set _) volume →
      Tendsto (fun r ↦ ∫ p in (Ω : Set _), P₁ r p * h p) atTop
        (𝓝 (∫ p in (Ω : Set _), P₁₀ p * h p)))
    (hQ₁_weak : ∀ h : EuclideanSpace ℝ (Fin 2) → ℝ, IntegrableOn h (Ω : Set _) volume →
      Tendsto (fun r ↦ ∫ p in (Ω : Set _), Q₁ r p * h p) atTop
        (𝓝 (∫ p in (Ω : Set _), Q₁₀ p * h p)))
    (hP₂_weak : ∀ h : EuclideanSpace ℝ (Fin 2) → ℝ, IntegrableOn h (Ω : Set _) volume →
      Tendsto (fun r ↦ ∫ p in (Ω : Set _), P₂ r p * h p) atTop
        (𝓝 (∫ p in (Ω : Set _), P₂₀ p * h p)))
    (hQ₂_weak : ∀ h : EuclideanSpace ℝ (Fin 2) → ℝ, IntegrableOn h (Ω : Set _) volume →
      Tendsto (fun r ↦ ∫ p in (Ω : Set _), Q₂ r p * h p) atTop
        (𝓝 (∫ p in (Ω : Set _), Q₂₀ p * h p)))
    (hdiv₁ : ∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K → K ⊆ (Ω : Set _) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ) (B : ℝ) (φ : 𝓓(Ω, ℝ)), 0 ≤ B →
        tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ K → (∀ x, |φ x| ≤ B) →
        |∫ p in (Ω : Set _),
          (P₁ r p * fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 0 1) +
            Q₁ r p * fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 1 1))| ≤
          C * B)
    (hdiv₂ : ∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K → K ⊆ (Ω : Set _) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ) (B : ℝ) (φ : 𝓓(Ω, ℝ)), 0 ≤ B →
        tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ K → (∀ x, |φ x| ≤ B) →
        |∫ p in (Ω : Set _),
          (P₂ r p * fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 0 1) +
            Q₂ r p * fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single 1 1))| ≤
          C * B)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : IntegrableOn h (Ω : Set _) volume) :
    Tendsto (fun r ↦ ∫ p in (Ω : Set _), (P₁ r p * Q₂ r p - Q₁ r p * P₂ r p) * h p) atTop
      (𝓝 (∫ p in (Ω : Set _), (P₁₀ p * Q₂₀ p - Q₁₀ p * P₂₀ p) * h p)) := by
  let D : ℕ → E2 → ℝ := fun r p ↦ P₁ r p * Q₂ r p - Q₁ r p * P₂ r p
  let D₀ : E2 → ℝ := fun p ↦ P₁₀ p * Q₂₀ p - Q₁₀ p * P₂₀ p
  have hD_meas : ∀ r, AEStronglyMeasurable (D r) (volume.restrict (Ω : Set E2)) := fun r ↦
    ((hP₁_meas r).mul (hQ₂_meas r)).sub ((hQ₁_meas r).mul (hP₂_meas r))
  have hD₀_meas : AEStronglyMeasurable D₀ (volume.restrict (Ω : Set E2)) :=
    (hP₁₀_meas.mul hQ₂₀_meas).sub (hQ₁₀_meas.mul hP₂₀_meas)
  have hD_bdd : ∀ r, ∀ᵐ p ∂(volume.restrict (Ω : Set E2)), |D r p| ≤ 2 * M ^ 2 := fun r ↦ by
    filter_upwards [hP₁_bdd r, hQ₁_bdd r, hP₂_bdd r, hQ₂_bdd r] with p h1 h2 h3 h4
    calc |P₁ r p * Q₂ r p - Q₁ r p * P₂ r p|
        ≤ |P₁ r p| * |Q₂ r p| + |Q₁ r p| * |P₂ r p| := by
          simpa only [abs_mul] using abs_sub (P₁ r p * Q₂ r p) (Q₁ r p * P₂ r p)
      _ ≤ M * M + M * M := add_le_add (mul_le_mul h1 h4 (abs_nonneg _) hM)
          (mul_le_mul h2 h3 (abs_nonneg _) hM)
      _ = 2 * M ^ 2 := by ring
  have hD₀_bdd : ∀ᵐ p ∂(volume.restrict (Ω : Set E2)), |D₀ p| ≤ 2 * M ^ 2 := by
    filter_upwards [hP₁₀_bdd, hQ₁₀_bdd, hP₂₀_bdd, hQ₂₀_bdd] with p h1 h2 h3 h4
    calc |P₁₀ p * Q₂₀ p - Q₁₀ p * P₂₀ p|
        ≤ |P₁₀ p| * |Q₂₀ p| + |Q₁₀ p| * |P₂₀ p| := by
          simpa only [abs_mul] using abs_sub (P₁₀ p * Q₂₀ p) (Q₁₀ p * P₂₀ p)
      _ ≤ M * M + M * M := add_le_add (mul_le_mul h1 h4 (abs_nonneg _) hM)
          (mul_le_mul h2 h3 (abs_nonneg _) hM)
      _ = 2 * M ^ 2 := by ring
  let μΩ : Measure Ω := (volume : Measure E2).comap Subtype.val
  have : μΩ.Regular := Measure.Regular.comap' volume Ω.isOpen.isOpenEmbedding_subtypeVal
  have hh_sub : Integrable (fun x : Ω ↦ h x.1) μΩ :=
    (integrableOn_iff_comap_subtypeVal Ω.isOpen.measurableSet).mp hh
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := ε / (3 * (2 * M ^ 2 + 1))
  have hδ : 0 < δ := by positivity
  have hdense : DenseRange (TestFunction.toLp 1 μΩ : 𝓓(Ω, ℝ) →L[ℝ] Lp ℝ 1 μΩ) :=
    TestFunction.denseRange_toLp ENNReal.one_ne_top
  obtain ⟨φ, hφ_dist⟩ := Metric.mem_closure_range_iff.mp
    (hdense ((memLp_one_iff_integrable.mpr hh_sub).toLp _)) δ hδ
  have hφ_int : IntegrableOn (φ : E2 → ℝ) (Ω : Set E2) volume :=
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).integrableOn
  have hL1_diff : ∫ p in (Ω : Set E2), |h p - φ p| < δ := by
    have hnorm : ‖(memLp_one_iff_integrable.mpr hh_sub).toLp _ - TestFunction.toLp 1 μΩ φ‖ =
        ∫ x : Ω, |h x.1 - φ x.1| ∂μΩ := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((memLp_one_iff_integrable.mpr hh_sub).toLp _)
        (TestFunction.toLp 1 μΩ φ), (memLp_one_iff_integrable.mpr hh_sub).coeFn_toLp,
        TestFunction.coeFn_toLp (p := 1) (μ := μΩ) φ] with x h1 h2 h3
      change ‖((memLp_one_iff_integrable.mpr hh_sub).toLp _ - TestFunction.toLp 1 μΩ φ) x‖ = _
      rw [Real.norm_eq_abs, h1, Pi.sub_apply, h2, h3]
    have hcomap : ∫ x : Ω, |h x.1 - φ x.1| ∂μΩ = ∫ p in (Ω : Set E2), |h p - φ p| :=
      integral_subtype_comap Ω.isOpen.measurableSet (fun p ↦ |h p - φ p|)
    rw [← hcomap, ← hnorm, ← dist_eq_norm]; exact hφ_dist
  have herr : ∀ (G : E2 → ℝ), AEStronglyMeasurable G (volume.restrict (Ω : Set E2)) →
      (∀ᵐ p ∂(volume.restrict (Ω : Set E2)), |G p| ≤ 2 * M ^ 2) →
      |(∫ p in (Ω : Set E2), G p * h p) - ∫ p in (Ω : Set E2), G p * φ p| ≤
        2 * M ^ 2 * ∫ p in (Ω : Set E2), |h p - φ p| := by
    intro G hGm hGb
    have hi1 : IntegrableOn (fun p ↦ G p * h p) (Ω : Set E2) volume :=
      (hh.norm.const_mul (2 * M ^ 2)).mono' (hGm.mul hh.aestronglyMeasurable) <|
        hGb.mono fun p hp ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)
    have hi2 : IntegrableOn (fun p ↦ G p * φ p) (Ω : Set E2) volume :=
      (hφ_int.norm.const_mul (2 * M ^ 2)).mono' (hGm.mul hφ_int.aestronglyMeasurable) <|
        hGb.mono fun p hp ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)
    rw [← integral_sub hi1 hi2, ← integral_const_mul]
    calc |∫ p in (Ω : Set E2), (G p * h p - G p * φ p)|
        ≤ ∫ p in (Ω : Set E2), ‖G p * h p - G p * φ p‖ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun p : E2 ↦ G p * h p - G p * φ p)
      _ ≤ ∫ p in (Ω : Set E2), 2 * M ^ 2 * |h p - φ p| := by
          refine integral_mono_ae (hi1.sub hi2).norm ((hh.sub hφ_int).abs.const_mul (2 * M ^ 2)) ?_
          filter_upwards [hGb] with p hp
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)
  have hlim_φ := tendsto_divCurl_pairing_of_weakStar hM hP₁_meas hQ₁_meas hP₂_meas hQ₂_meas
    hP₁₀_meas hQ₁₀_meas hP₂₀_meas hQ₂₀_meas hP₁_bdd hQ₁_bdd hP₂_bdd hQ₂_bdd
    hP₁₀_bdd hQ₁₀_bdd hP₂₀_bdd hQ₂₀_bdd hP₁_weak hQ₁_weak hP₂_weak hQ₂_weak hdiv₁ hdiv₂ φ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_φ (ε / 3) (by positivity)
  refine ⟨N, fun r hr ↦ ?_⟩
  have hmid : |(∫ p in (Ω : Set E2), D r p * φ p) - ∫ p in (Ω : Set E2), D₀ p * φ p| < ε / 3 := by
    simpa only [Real.dist_eq, D, D₀] using hN r hr
  have he1 := (herr (D r) (hD_meas r) (hD_bdd r)).trans
    (mul_le_mul_of_nonneg_left hL1_diff.le (by positivity))
  have he2 := (herr D₀ hD₀_meas hD₀_bdd).trans
    (mul_le_mul_of_nonneg_left hL1_diff.le (by positivity))
  have hδ_le : 2 * M ^ 2 * δ < ε / 3 := by
    dsimp only [δ]; rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  rw [Real.dist_eq]
  calc |(∫ p in (Ω : Set E2), D r p * h p) - ∫ p in (Ω : Set E2), D₀ p * h p|
      = |((∫ p in (Ω : Set E2), D r p * h p) - ∫ p in (Ω : Set E2), D r p * φ p) +
          ((∫ p in (Ω : Set E2), D r p * φ p) - ∫ p in (Ω : Set E2), D₀ p * φ p) -
          ((∫ p in (Ω : Set E2), D₀ p * h p) - ∫ p in (Ω : Set E2), D₀ p * φ p)| := by ring_nf
    _ ≤ |((∫ p in (Ω : Set E2), D r p * h p) - ∫ p in (Ω : Set E2), D r p * φ p) +
            ((∫ p in (Ω : Set E2), D r p * φ p) - ∫ p in (Ω : Set E2), D₀ p * φ p)| +
          |(∫ p in (Ω : Set E2), D₀ p * h p) - ∫ p in (Ω : Set E2), D₀ p * φ p| := abs_sub _ _
    _ ≤ |(∫ p in (Ω : Set E2), D r p * h p) - ∫ p in (Ω : Set E2), D r p * φ p| +
          |(∫ p in (Ω : Set E2), D r p * φ p) - ∫ p in (Ω : Set E2), D₀ p * φ p| +
          |(∫ p in (Ω : Set E2), D₀ p * h p) - ∫ p in (Ω : Set E2), D₀ p * φ p| := by
        gcongr; exact abs_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

end ConservationLaw

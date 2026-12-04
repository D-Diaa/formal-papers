module

public import PaperLib.Analysis.PDE.MongeAmpere.LinearizedOperator

import PaperLib.Analysis.PDE.MongeAmpere.SectionGeometry
import PaperLib.Analysis.PDE.MongeAmpere.SectionNormalization
import PaperLib.Analysis.PDE.MongeAmpere.SectionOscillation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Interior Hölder Estimate for Linearized Monge–Ampère Equations with Drift

Pure-proof under standard Lean axioms of the Caffarelli–Gutiérrez / Le interior Hölder estimate
for classical solutions of
the linearized Monge–Ampère equation with bounded drift on normalized sections
`ball 0 r₁ ⊆ S_u(0, 1) ⊆ ball 0 r₂`:

* Unimodular pullback of the one-step section oscillation decay
  (`exists_section_oscillation_decay`) onto dyadic sub-sections `S_u(x, h₀ / 4^k)` using the
  uniform tangent-growth inner ball bound (`exists_tangent_growth_inner_ball_convexSection`) and
  unimodular section normalization (`exists_unimodular_section_normalization`), with uniform
  rescaled drift bound `‖b'‖ ≤ (ρ₂ M₀ / R₀) M`.
* Dyadic oscillation iteration with contraction factor `θ = max θ_osc (3 / 4) ∈ [3 / 4, 1)` and
  conversion to a Euclidean Hölder estimate with universal exponent
  `β₀ = (1 + α) * (-log θ / log 4) ∈ (0, 1)`.
* Reduction from general convex `C²` potentials `u` to normalized potentials (`u 0 = 0`,
  `∇ u 0 = 0`) via `mongeAmpereSectionPotential u 0 1 refl`.
-/

public section

noncomputable section

open PaperLib.PDE (mongeAmpereDet)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix MeasureTheory Metric Set Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

section InteriorHolder

/-- One-step unimodular pullback oscillation decay on a sub-section `S_u(x, t)` (`0 < t ≤ h₀`). -/
private lemma unimodular_section_oscillation_step
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v f : EuclideanSpace ℝ (Fin n) → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    {lam Lam M α R₀ M₀ h_star h₀ ρ₁ ρ₂ θ_osc C_osc θ t m Mv : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂) (hM : 0 ≤ M)
    (hα_pos : 0 < α) (hR₀ : 0 < R₀) (hM₀ : 0 < M₀)
    (hh₀_star : h₀ ≤ h_star) (hh₀_M₀ : h₀ ≤ M₀)
    (hθ_ge : θ_osc ≤ θ) (hC_osc : 0 < C_osc)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hxΩ : x ∈ Ω)
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hdet : ∀ p ∈ Ω, lam ≤ mongeAmpereDet u p ∧ mongeAmpereDet u p ≤ Lam)
    (hS₇₈_S₁ : TauCeti.convexSection Ω u 0 0 (7 / 8) ⊆ TauCeti.convexSection Ω u 0 0 1)
    (hcl78 : closure (TauCeti.convexSection Ω u 0 0 (7 / 8)) ⊆ Ω)
    (hS₁o : IsOpen (TauCeti.convexSection Ω u 0 0 1))
    (hb : ∀ p ∈ TauCeti.convexSection Ω u 0 0 1, ‖b p‖ ≤ M)
    (hf : MemLp f n (volume.restrict (TauCeti.convexSection Ω u 0 0 1)))
    (hv_cd : ContDiffOn ℝ 2 v (TauCeti.convexSection Ω u 0 0 1))
    (heq : ∀ p ∈ TauCeti.convexSection Ω u 0 0 1, linearizedMongeAmpereDriftOp u b v p = f p)
    (hcont_x : TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) h_star ⊆
      TauCeti.convexSection Ω u 0 0 (7 / 8))
    (hball_inner_x : ∀ s : ℝ, 0 < s → s ≤ M₀ →
      ball x (R₀ * (s / M₀) ^ (1 + α)⁻¹) ⊆
        TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) s)
    (hNorm : ∀ {h : ℝ}, 0 < h →
      let S := TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) h
      Bornology.IsBounded S → closure S ⊆ Ω →
      ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
        A.toLinearMap.det = 1 ∧
        ball (0 : EuclideanSpace ℝ (Fin n)) ρ₁ ⊆ mongeAmpereSectionMap x h A ⁻¹' S ∧
        mongeAmpereSectionMap x h A ⁻¹' S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) ρ₂ ∧
        ∀ {r_in : ℝ}, 0 < r_in → ball x r_in ⊆ S →
          ‖(A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤
            ρ₂ * Real.sqrt h / r_in)
    (hOsc : ∀ {Ω' : Set (EuclideanSpace ℝ (Fin n))} {u' v' f' : EuclideanSpace ℝ (Fin n) → ℝ}
      {b' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {m_v M_v : ℝ},
      IsOpen Ω' → Bornology.IsBounded Ω' → (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω' →
      ContDiffOn ℝ 2 u' Ω' → ConvexOn ℝ Ω' u' → u' 0 = 0 → ∇ u' 0 = 0 →
      (∀ p ∈ Ω', lam ≤ mongeAmpereDet u' p ∧ mongeAmpereDet u' p ≤ Lam) →
      ball (0 : EuclideanSpace ℝ (Fin n)) ρ₁ ⊆ TauCeti.convexSection Ω' u' 0 0 1 →
      TauCeti.convexSection Ω' u' 0 0 1 ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) ρ₂ →
      closure (TauCeti.convexSection Ω' u' 0 0 (7 / 8)) ⊆ Ω' →
      (∀ p ∈ TauCeti.convexSection Ω' u' 0 0 1, ‖b' p‖ ≤ (ρ₂ * M₀ / R₀) * M) →
      MemLp f' n (volume.restrict (TauCeti.convexSection Ω' u' 0 0 1)) →
      ContDiffOn ℝ 2 v' (TauCeti.convexSection Ω' u' 0 0 1) →
      (∀ p ∈ TauCeti.convexSection Ω' u' 0 0 1, m_v ≤ v' p ∧ v' p ≤ M_v) →
      (∀ p ∈ TauCeti.convexSection Ω' u' 0 0 1, linearizedMongeAmpereDriftOp u' b' v' p = f' p) →
      ∃ m' M' : ℝ,
        (∀ p ∈ TauCeti.convexSection Ω' u' 0 0 (1 / 4), m' ≤ v' p ∧ v' p ≤ M') ∧
        M' - m' ≤ θ_osc * (M_v - m_v) +
          C_osc * (eLpNorm f' n (volume.restrict (TauCeti.convexSection Ω' u' 0 0 1))).toReal)
    (ht : 0 < t) (ht_le : t ≤ h₀)
    (hbd : ∀ p ∈ TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) t, m ≤ v p ∧ v p ≤ Mv) :
    ∃ m' M' : ℝ,
      (∀ p ∈ TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) (t / 4), m' ≤ v p ∧ v p ≤ M') ∧
      M' - m' ≤ θ * (Mv - m) + C_osc * Real.sqrt t *
        (eLpNorm f n (volume.restrict (TauCeti.convexSection Ω u 0 0 1))).toReal := by
  have hρ₂ : 0 < ρ₂ := hρ₁.trans_le hρ₁₂
  set S₁ := TauCeti.convexSection Ω u 0 0 1
  set S_t := TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) t
  have hSt_S₇₈ : S_t ⊆ TauCeti.convexSection Ω u 0 0 (7 / 8) :=
    (TauCeti.convexSection_mono_height (ht_le.trans hh₀_star)).trans hcont_x
  have hSt_S₁ : S_t ⊆ S₁ := hSt_S₇₈.trans hS₇₈_S₁
  have hSt_b : Bornology.IsBounded S_t :=
    hΩb.subset (hSt_S₇₈.trans TauCeti.convexSection_subset)
  have hSt_cl : closure S_t ⊆ Ω := (closure_mono hSt_S₇₈).trans hcl78
  have hSt_o : IsOpen S_t :=
    TauCeti.isOpen_convexSection hΩ hu_cd.continuousOn
      (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x)).continuous_of_finiteDimensional
  obtain ⟨A, hdetA, hT_in, hT_out, hA_bound⟩ := hNorm ht hSt_b hSt_cl
  set r_in : ℝ := R₀ * (t / M₀) ^ (1 + α)⁻¹
  have hr_in : 0 < r_in := by positivity
  have hA_le : ‖(A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤
      ρ₂ * Real.sqrt t / r_in :=
    hA_bound hr_in (hball_inner_x t ht (ht_le.trans hh₀_M₀))
  set T := mongeAmpereSectionMap x t A
  set Ω' := T ⁻¹' Ω
  set u' := mongeAmpereSectionPotential u x t A
  set b' := mongeAmpereSectionDrift b x t A
  set v' := mongeAmpereSectionSol v x t A 0
  set f' := mongeAmpereSectionRHS f x t A
  have hT_eq : T = fun z ↦ x + Real.sqrt t • A.symm z :=
    funext fun z ↦ mongeAmpereSectionMap_apply x t A z
  have hT_cd : ContDiff ℝ 2 T := by
    rw [hT_eq]
    exact contDiff_const.add ((A.symm.contDiff.of_le le_top).const_smul (Real.sqrt t))
  have hT_cont : Continuous T := hT_cd.continuous
  have hΩ'o : IsOpen Ω' := hΩ.preimage hT_cont
  have hΩ'b : Bornology.IsBounded Ω' := by
    rw [show Ω' = (fun z ↦ (Real.sqrt t)⁻¹ • A (z - x)) '' Ω from
      (image_normalizingMap_eq_preimage_sectionMap x ht A Ω).symm]
    have hL : LipschitzWith ‖((Real.sqrt t)⁻¹ • A.toContinuousLinearMap)‖₊
        (fun z ↦ (Real.sqrt t)⁻¹ • A (z - x)) := by
      refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, ← map_sub,
        show (z₁ - x) - (z₂ - x) = z₁ - z₂ by abel]
      simpa only [smul_apply, ContinuousLinearEquiv.coe_coe, coe_nnNorm] using
        ((Real.sqrt t)⁻¹ • A.toContinuousLinearMap).le_opNorm (z₁ - z₂)
    exact hL.isBounded_image hΩb
  have h0Ω' : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω' := by simpa [Ω', T] using hxΩ
  obtain ⟨hu'0, hgrad'0, hu'_cd, hu'_conv⟩ :=
    mongeAmpereSectionPotential_props hΩ hxΩ ht A hu_cd hu_conv
  have hdet' : ∀ z ∈ Ω', lam ≤ mongeAmpereDet u' z ∧ mongeAmpereDet u' z ≤ Lam := fun z hz ↦ by
    have h1 := (mongeAmpere_sectionPotential_identities ht hdetA
      (hu_cd.contDiffAt (hΩ.mem_nhds hz))).2.1
    rw [h1]
    exact hdet (T z) hz
  have hS'_eq : ∀ s : ℝ, TauCeti.convexSection Ω' u' 0 0 s =
      T ⁻¹' TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) (s * t) := fun s ↦
    mongeAmpereSection_convexSection Ω u x ht A s
  have hS'1 : TauCeti.convexSection Ω' u' 0 0 1 = T ⁻¹' S_t := by
    simpa only [one_mul] using hS'_eq 1
  have hS'cl78 : closure (TauCeti.convexSection Ω' u' 0 0 (7 / 8)) ⊆ Ω' := by
    rw [hS'_eq (7 / 8)]
    refine (hT_cont.closure_preimage_subset _).trans (preimage_mono ?_)
    exact (closure_mono (TauCeti.convexSection_mono_height (by nlinarith))).trans hSt_cl
  have hb' : ∀ z ∈ TauCeti.convexSection Ω' u' 0 0 1, ‖b' z‖ ≤ (ρ₂ * M₀ / R₀) * M := fun z hz ↦ by
    rw [hS'1, mem_preimage] at hz
    have hq_pos : 0 < t / M₀ := div_pos ht hM₀
    have hq_le1 : t / M₀ ≤ 1 := (div_le_one hM₀).mpr (ht_le.trans hh₀_M₀)
    have hexp_le : t / M₀ ≤ (t / M₀) ^ (1 + α)⁻¹ := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le1 (inv_le_one_of_one_le₀ (by linarith))
    have ht_le_rin : t ≤ M₀ * (t / M₀) ^ (1 + α)⁻¹ := by
      have := mul_le_mul_of_nonneg_left hexp_le hM₀.le
      rwa [mul_div_cancel₀ t hM₀.ne'] at this
    have hfac_le : Real.sqrt t * (ρ₂ * Real.sqrt t / r_in) ≤ ρ₂ * M₀ / R₀ := by
      have h1 : Real.sqrt t * (ρ₂ * Real.sqrt t / r_in) = ρ₂ * t / r_in := by
        rw [mul_div_assoc', ← mul_assoc, mul_comm (Real.sqrt t) ρ₂, mul_assoc,
          Real.mul_self_sqrt ht.le]
      rw [h1, div_le_div_iff₀ hr_in hR₀]
      simp only [r_in]
      have := mul_le_mul_of_nonneg_left ht_le_rin (mul_nonneg hρ₂.le hR₀.le)
      linarith
    calc ‖b' z‖
        = Real.sqrt t * ‖A (b (T z))‖ := by
          simp only [b', T, mongeAmpereSectionDrift_apply, norm_smul,
            Real.norm_of_nonneg (Real.sqrt_nonneg t)]
      _ ≤ Real.sqrt t * (‖(A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ *
            ‖b (T z)‖) :=
          mul_le_mul_of_nonneg_left (A.toContinuousLinearMap.le_opNorm _) (Real.sqrt_nonneg t)
      _ ≤ Real.sqrt t * ((ρ₂ * Real.sqrt t / r_in) * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hA_le (hb (T z) (hSt_S₁ hz)) (norm_nonneg _)
            (by positivity)) (Real.sqrt_nonneg t)
      _ = (Real.sqrt t * (ρ₂ * Real.sqrt t / r_in)) * M := by ring
      _ ≤ (ρ₂ * M₀ / R₀) * M := mul_le_mul_of_nonneg_right hfac_le hM
  obtain ⟨hf'_iff, hf'_norm⟩ :=
    mongeAmpereSectionRHS_memLp_and_eLpNorm hn x ht hdetA hSt_o.measurableSet
  have hf_St : MemLp f n (volume.restrict S_t) :=
    hf.mono_measure (Measure.restrict_mono hSt_S₁ le_rfl)
  have hf' : MemLp f' n (volume.restrict (TauCeti.convexSection Ω' u' 0 0 1)) := by
    rw [hS'1]; exact hf'_iff.mpr hf_St
  have hv'_fn : v' = fun z ↦ v (T z) :=
    funext fun z ↦ by simp only [v', T, mongeAmpereSectionSol_apply, sub_zero]
  have hv'_cd : ContDiffOn ℝ 2 v' (TauCeti.convexSection Ω' u' 0 0 1) := by
    rw [hS'1, hv'_fn]
    exact (hv_cd.mono hSt_S₁).comp hT_cd.contDiffOn (mapsTo_preimage _ _)
  have hv'_bd : ∀ z ∈ TauCeti.convexSection Ω' u' 0 0 1, m ≤ v' z ∧ v' z ≤ Mv := fun z hz ↦ by
    rw [hS'1, mem_preimage] at hz
    rw [hv'_fn]
    exact hbd (T z) hz
  have hv'_eq : ∀ z ∈ TauCeti.convexSection Ω' u' 0 0 1,
      linearizedMongeAmpereDriftOp u' b' v' z = f' z := fun z hz ↦ by
    rw [hS'1, mem_preimage] at hz
    have h1 := linearizedMongeAmpereDriftOp_sectionRescale b x ht hdetA 0
      (hu_cd.contDiffAt (hΩ.mem_nhds (TauCeti.convexSection_subset hz)))
      (hv_cd.contDiffAt (hS₁o.mem_nhds (hSt_S₁ hz)))
    dsimp only [f']
    rw [h1, heq (T z) (hSt_S₁ hz), mongeAmpereSectionRHS_apply]
  obtain ⟨m', M', hbd', hosc'⟩ :=
    hOsc hΩ'o hΩ'b h0Ω' hu'_cd hu'_conv hu'0 hgrad'0 hdet'
      (hS'1.symm ▸ hT_in) (hS'1.symm ▸ hT_out) hS'cl78 hb' hf' hv'_cd hv'_bd hv'_eq
  have hosc_nn : 0 ≤ Mv - m := by
    have hxSt : x ∈ S_t := TauCeti.mem_convexSection_iff.mpr ⟨hxΩ, by simp [ht]⟩
    linarith [(hbd x hxSt).1, (hbd x hxSt).2]
  have hN'_le : (eLpNorm f' n (volume.restrict (TauCeti.convexSection Ω' u' 0 0 1))).toReal ≤
      Real.sqrt t * (eLpNorm f n (volume.restrict S₁)).toReal := by
    rw [hS'1, hf'_norm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg t)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg t)
    exact ENNReal.toReal_mono hf.eLpNorm_lt_top.ne
      (eLpNorm_mono_measure f (Measure.restrict_mono hSt_S₁ le_rfl))
  refine ⟨m', M', fun p hp ↦ ?_, ?_⟩
  · set z : EuclideanSpace ℝ (Fin n) := (Real.sqrt t)⁻¹ • A (p - x)
    have hTz : T z = p := by
      simp [T, z, mongeAmpereSectionMap_apply, map_smul, smul_smul,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne']
    have hz14 : z ∈ TauCeti.convexSection Ω' u' 0 0 (1 / 4) := by
      rw [hS'_eq (1 / 4), mem_preimage, hTz, show (1 / 4 : ℝ) * t = t / 4 by ring]
      exact hp
    have hres := hbd' z hz14
    rw [hv'_fn] at hres
    dsimp only at hres
    rwa [hTz] at hres
  · calc M' - m'
        ≤ θ_osc * (Mv - m) +
            C_osc * (eLpNorm f' n (volume.restrict (TauCeti.convexSection Ω' u' 0 0 1))).toReal :=
          hosc'
      _ ≤ θ * (Mv - m) + C_osc * (Real.sqrt t * (eLpNorm f n (volume.restrict S₁)).toReal) :=
          add_le_add (mul_le_mul_of_nonneg_right hθ_ge hosc_nn)
            (mul_le_mul_of_nonneg_left hN'_le hC_osc.le)
      _ = θ * (Mv - m) + C_osc * Real.sqrt t * (eLpNorm f n (volume.restrict S₁)).toReal := by
          ring

/-- Dyadic oscillation iteration on `S_u(x, h₀ / 4^k)` with contraction factor `θ ∈ [3/4, 1)`. -/
private lemma dyadic_section_oscillation_decay
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {h₀ θ C_osc V_sup N : ℝ}
    (hh₀ : 0 < h₀) (hθ_ge34 : (3 / 4 : ℝ) ≤ θ) (hC_osc : 0 < C_osc) (hN_nn : 0 ≤ N)
    (hbd0 : ∀ p ∈ TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) h₀, |v p| ≤ V_sup)
    (hstep : ∀ {t m Mv : ℝ}, 0 < t → t ≤ h₀ →
      (∀ p ∈ TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) t, m ≤ v p ∧ v p ≤ Mv) →
      ∃ m' M' : ℝ,
        (∀ p ∈ TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) (t / 4), m' ≤ v p ∧ v p ≤ M') ∧
        M' - m' ≤ θ * (Mv - m) + C_osc * Real.sqrt t * N) :
    ∀ k : ℕ, ∃ m_k M_k : ℝ,
      (∀ p ∈ TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) (h₀ * (1 / 4 : ℝ) ^ k),
        m_k ≤ v p ∧ v p ≤ M_k) ∧
      M_k - m_k ≤ θ ^ k * (2 * V_sup) +
        4 * C_osc * Real.sqrt h₀ * (θ ^ k - (1 / 2 : ℝ) ^ k) * N := by
  have hθ_pos : 0 < θ := by linarith
  intro k
  induction k with
  | zero =>
    refine ⟨-V_sup, V_sup, fun p hp ↦ ?_, by simp; linarith⟩
    rw [pow_zero, mul_one] at hp
    exact abs_le.mp (hbd0 p hp)
  | succ k ih =>
    obtain ⟨m_k, M_k, hbd_k, hosc_k⟩ := ih
    set t_k : ℝ := h₀ * (1 / 4 : ℝ) ^ k
    have ht_k_pos : 0 < t_k := by positivity
    have ht_k_le : t_k ≤ h₀ :=
      mul_le_of_le_one_right hh₀.le (pow_le_one₀ (by norm_num) (by norm_num))
    obtain ⟨m', M', hbd', hosc'⟩ := hstep ht_k_pos ht_k_le hbd_k
    have htk4 : t_k / 4 = h₀ * (1 / 4 : ℝ) ^ (k + 1) := by
      simp only [t_k, pow_succ]; ring
    have hsqrt_tk : Real.sqrt t_k = Real.sqrt h₀ * (1 / 2 : ℝ) ^ k := by
      simp only [t_k]
      rw [Real.sqrt_mul hh₀.le,
        show (1 / 4 : ℝ) ^ k = ((1 / 2 : ℝ) ^ k) ^ 2 by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num,
        Real.sqrt_sq (by positivity)]
    refine ⟨m', M', htk4 ▸ hbd', ?_⟩
    have hCN : 0 ≤ C_osc * Real.sqrt h₀ * N := by positivity
    have hhalf_nn : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
    have hcoeff : (4 * θ - 1) * (1 / 2 : ℝ) ^ k ≥ 4 * (1 / 2 : ℝ) ^ (k + 1) := by
      rw [pow_succ]; nlinarith
    calc M' - m'
        ≤ θ * (M_k - m_k) + C_osc * Real.sqrt t_k * N := hosc'
      _ ≤ θ * (θ ^ k * (2 * V_sup) +
            4 * C_osc * Real.sqrt h₀ * (θ ^ k - (1 / 2 : ℝ) ^ k) * N) +
            C_osc * (Real.sqrt h₀ * (1 / 2 : ℝ) ^ k) * N := by
          rw [hsqrt_tk]
          exact add_le_add (mul_le_mul_of_nonneg_left hosc_k hθ_pos.le) le_rfl
      _ = θ ^ (k + 1) * (2 * V_sup) +
            C_osc * Real.sqrt h₀ * N *
              (4 * θ ^ (k + 1) - (4 * θ - 1) * (1 / 2 : ℝ) ^ k) := by
          rw [pow_succ θ k]; ring
      _ ≤ θ ^ (k + 1) * (2 * V_sup) +
            C_osc * Real.sqrt h₀ * N *
              (4 * θ ^ (k + 1) - 4 * (1 / 2 : ℝ) ^ (k + 1)) := by
          nlinarith
      _ = θ ^ (k + 1) * (2 * V_sup) +
            4 * C_osc * Real.sqrt h₀ * (θ ^ (k + 1) - (1 / 2 : ℝ) ^ (k + 1)) * N := by ring

/-- Convert dyadic section oscillation decay and inner Euclidean balls into a Hölder estimate. -/
private lemma holder_of_dyadic_section_oscillation
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} {α R₀ M₀ h₀ θ C_osc V_sup N : ℝ} {β₀ : ℝ≥0}
    (hα_pos : 0 < α) (hR₀ : 0 < R₀) (hM₀ : 0 < M₀) (hh₀ : 0 < h₀) (hh₀_M₀ : h₀ ≤ M₀)
    (hθ_pos : 0 < θ) (hθ_lt1 : θ < 1) (hC_osc : 0 < C_osc) (hV0 : 0 ≤ V_sup) (hN_nn : 0 ≤ N)
    (hβ₀_coe : (β₀ : ℝ) = (1 + α) * (-Real.log θ / Real.log 4))
    (hxΩ : x ∈ Ω) (hVx : |v x| ≤ V_sup) (hVy : |v y| ≤ V_sup)
    (hball_inner : ∀ t : ℝ, 0 < t → t ≤ M₀ →
      ball x (R₀ * (t / M₀) ^ (1 + α)⁻¹) ⊆
        TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) t)
    (hdyadic : ∀ k : ℕ, ∃ m_k M_k : ℝ,
      (∀ p ∈ TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) (h₀ * (1 / 4 : ℝ) ^ k),
        m_k ≤ v p ∧ v p ≤ M_k) ∧
      M_k - m_k ≤ θ ^ k * (2 * V_sup) +
        4 * C_osc * Real.sqrt h₀ * (θ ^ k - (1 / 2 : ℝ) ^ k) * N) :
    let γ : ℝ := -Real.log θ / Real.log 4
    let r₀ : ℝ := R₀ * (h₀ / (4 * M₀)) ^ (1 + α)⁻¹
    let K₁ : ℝ := (2 + 4 * C_osc * Real.sqrt h₀) * (8 * M₀ / h₀) ^ γ * R₀ ^ (-(β₀ : ℝ))
    let K₂ : ℝ := 2 * r₀ ^ (-(β₀ : ℝ))
    |v x - v y| ≤ max K₁ K₂ * ‖x - y‖ ^ (β₀ : ℝ) * (V_sup + N) := by
  intro γ r₀ K₁ K₂
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlogθ_neg : Real.log θ < 0 := Real.log_neg hθ_pos hθ_lt1
  have hγ_pos : 0 < γ := div_pos (neg_pos.mpr hlogθ_neg) hlog4
  have h1α : 0 < 1 + α := by linarith
  have hr₀ : 0 < r₀ := by positivity
  have hK₁ : 0 < K₁ := by positivity
  rcases eq_or_ne x y with rfl | hxy
  · rw [sub_self, abs_zero]
    have hC_nn : 0 ≤ max K₁ K₂ := (lt_max_of_lt_left hK₁).le
    have hVN_nn : 0 ≤ V_sup + N := add_nonneg hV0 hN_nn
    exact mul_nonneg (mul_nonneg hC_nn (Real.rpow_nonneg (norm_nonneg _) _)) hVN_nn
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  rcases le_or_gt r₀ ‖x - y‖ with hfar | hnear
  · have hpow : 1 ≤ r₀ ^ (-(β₀ : ℝ)) * ‖x - y‖ ^ (β₀ : ℝ) := by
      calc (1 : ℝ) = r₀ ^ (-(β₀ : ℝ)) * r₀ ^ (β₀ : ℝ) := by
            rw [← Real.rpow_add hr₀, neg_add_cancel, Real.rpow_zero]
        _ ≤ r₀ ^ (-(β₀ : ℝ)) * ‖x - y‖ ^ (β₀ : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr₀.le hfar β₀.coe_nonneg)
              (Real.rpow_nonneg hr₀.le _)
    calc |v x - v y|
        ≤ |v x| + |v y| := abs_sub (v x) (v y)
      _ ≤ V_sup + V_sup := add_le_add hVx hVy
      _ ≤ 2 * (V_sup + N) := by linarith
      _ ≤ 2 * (r₀ ^ (-(β₀ : ℝ)) * ‖x - y‖ ^ (β₀ : ℝ)) * (V_sup + N) := by
          nlinarith [add_nonneg hV0 hN_nn]
      _ = K₂ * ‖x - y‖ ^ (β₀ : ℝ) * (V_sup + N) := by simp only [K₂]; ring
      _ ≤ max K₁ K₂ * ‖x - y‖ ^ (β₀ : ℝ) * (V_sup + N) := by
          gcongr; exact le_max_right K₁ K₂
  · set s : ℝ := M₀ * (‖x - y‖ / R₀) ^ (1 + α)
    have hs_pos : 0 < s := by positivity
    have hs_lt : s < h₀ / 4 := by
      have h1 : ‖x - y‖ / R₀ < (h₀ / (4 * M₀)) ^ (1 + α)⁻¹ := (div_lt_iff₀ hR₀).mpr (by linarith)
      have h2 : (‖x - y‖ / R₀) ^ (1 + α) < h₀ / (4 * M₀) := by
        calc (‖x - y‖ / R₀) ^ (1 + α)
            < ((h₀ / (4 * M₀)) ^ (1 + α)⁻¹) ^ (1 + α) :=
              Real.rpow_lt_rpow (by positivity) h1 h1α
          _ = h₀ / (4 * M₀) := by
              rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h1α.ne', Real.rpow_one]
      calc s = M₀ * (‖x - y‖ / R₀) ^ (1 + α) := rfl
        _ < M₀ * (h₀ / (4 * M₀)) := mul_lt_mul_of_pos_left h2 hM₀
        _ = h₀ / 4 := by field_simp [hM₀.ne']
    have hrat_gt1 : 1 < h₀ / (2 * s) := by
      rw [one_lt_div (by positivity)]; linarith
    set L : ℝ := Real.log (h₀ / (2 * s)) / Real.log 4
    have hL_pos : 0 < L := div_pos (Real.log_pos hrat_gt1) hlog4
    set k : ℕ := Nat.floor L
    have hk_le : (k : ℝ) ≤ L := Nat.floor_le hL_pos.le
    have hL_lt : L < (k : ℝ) + 1 := Nat.lt_floor_add_one L
    have h4k_le : (4 : ℝ) ^ k ≤ h₀ / (2 * s) := by
      have h1 : Real.log 4 * (k : ℝ) ≤ Real.log (h₀ / (2 * s)) := by
        rw [mul_comm]; exact (le_div_iff₀ hlog4).mp hk_le
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (by positivity), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
        Real.rpow_natCast] at h2
      exact h2
    have hlt_4k1 : h₀ / (2 * s) < (4 : ℝ) ^ (k + 1) := by
      have h1 : Real.log (h₀ / (2 * s)) < Real.log 4 * ((k : ℝ) + 1) := by
        rw [mul_comm (Real.log 4)]; exact (div_lt_iff₀ hlog4).mp hL_lt
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log (by positivity), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
        show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h2
      exact h2
    set t_k : ℝ := h₀ * (1 / 4 : ℝ) ^ k
    have ht_k_pos : 0 < t_k := by positivity
    have ht_k_le_M₀ : t_k ≤ M₀ :=
      (mul_le_of_le_one_right hh₀.le (pow_le_one₀ (by norm_num) (by norm_num))).trans hh₀_M₀
    have hs_lt_tk : s < t_k := by
      have h1 : 2 * s * (4 : ℝ) ^ k ≤ h₀ := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * s)).mp h4k_le
        linarith
      have h2 : s * (4 : ℝ) ^ k < h₀ := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) k]
      have h3 : (1 / 4 : ℝ) ^ k = ((4 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
      rw [show t_k = h₀ * ((4 : ℝ) ^ k)⁻¹ from by simp only [t_k, h3]]
      exact (lt_mul_inv_iff₀ (by positivity)).mpr h2
    have hx_tk : x ∈ TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) t_k :=
      TauCeti.mem_convexSection_iff.mpr ⟨hxΩ, by simp [ht_k_pos]⟩
    have hy_tk : y ∈ TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) t_k := by
      refine hball_inner t_k ht_k_pos ht_k_le_M₀ ?_
      rw [mem_ball, dist_eq_norm, norm_sub_rev]
      have hdiv : (‖x - y‖ / R₀) ^ (1 + α) < t_k / M₀ := by
        rw [lt_div_iff₀ hM₀]; linarith
      have hr : ‖x - y‖ / R₀ < (t_k / M₀) ^ (1 + α)⁻¹ := by
        calc ‖x - y‖ / R₀
            = ((‖x - y‖ / R₀) ^ (1 + α)) ^ (1 + α)⁻¹ := by
              rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ h1α.ne', Real.rpow_one]
          _ < (t_k / M₀) ^ (1 + α)⁻¹ :=
              Real.rpow_lt_rpow (by positivity) hdiv (inv_pos.mpr h1α)
      rw [mul_comm]
      exact (div_lt_iff₀ hR₀).mp hr
    obtain ⟨m_k, M_k, hbd_k, hosc_k⟩ := hdyadic k
    have hdiff_le : |v x - v y| ≤ M_k - m_k := by
      rw [abs_le]; constructor <;> linarith [(hbd_k x hx_tk).1, (hbd_k x hx_tk).2,
        (hbd_k y hy_tk).1, (hbd_k y hy_tk).2]
    have h14k_lt : (1 / 4 : ℝ) ^ k < 8 * s / h₀ := by
      have h1 : h₀ < 8 * s * (4 : ℝ) ^ k := by
        have h' := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * s)).mp hlt_4k1
        rw [pow_succ] at h'; linarith
      have h2 : (1 / 4 : ℝ) ^ k = ((4 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
      rw [h2, lt_div_iff₀ hh₀, inv_mul_lt_iff₀ (by positivity)]
      linarith
    have hθk_eq : θ ^ k = ((1 / 4 : ℝ) ^ k) ^ γ := by
      have h1 : Real.log ((1 / 4 : ℝ) ^ k) * γ = Real.log θ * (k : ℝ) := by
        rw [Real.log_pow, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv]
        simp only [γ]; field_simp [hlog4.ne']
      rw [Real.rpow_def_of_pos (by positivity), h1, ← Real.rpow_def_of_pos hθ_pos,
        Real.rpow_natCast]
    have hθk_le : θ ^ k ≤ (8 * M₀ / h₀) ^ γ * R₀ ^ (-(β₀ : ℝ)) * ‖x - y‖ ^ (β₀ : ℝ) := by
      have h1 : θ ^ k ≤ (8 * s / h₀) ^ γ := by
        rw [hθk_eq]
        exact Real.rpow_le_rpow (by positivity) h14k_lt.le hγ_pos.le
      have h2 : 8 * s / h₀ = (8 * M₀ / h₀) * (‖x - y‖ / R₀) ^ (1 + α) := by
        simp only [s]; ring
      rw [h2, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        show (1 + α) * γ = (β₀ : ℝ) from hβ₀_coe.symm, Real.div_rpow hnorm_pos.le hR₀.le] at h1
      rw [div_eq_mul_inv (‖x - y‖ ^ (β₀ : ℝ)), ← Real.rpow_neg hR₀.le] at h1
      calc θ ^ k
          ≤ (8 * M₀ / h₀) ^ γ * (‖x - y‖ ^ (β₀ : ℝ) * R₀ ^ (-(β₀ : ℝ))) := h1
        _ = (8 * M₀ / h₀) ^ γ * R₀ ^ (-(β₀ : ℝ)) * ‖x - y‖ ^ (β₀ : ℝ) := by ring
    have hosc_drop : M_k - m_k ≤ θ ^ k * (2 + 4 * C_osc * Real.sqrt h₀) * (V_sup + N) := by
      have hdrop : 0 ≤ 4 * C_osc * Real.sqrt h₀ * (1 / 2 : ℝ) ^ k * N := by positivity
      have h2_nn : 0 ≤ θ ^ k * (4 * C_osc * Real.sqrt h₀ * V_sup + 2 * N) := by positivity
      have hsum : θ ^ k * (2 * V_sup) +
          4 * C_osc * Real.sqrt h₀ * (θ ^ k - (1 / 2 : ℝ) ^ k) * N +
          4 * C_osc * Real.sqrt h₀ * (1 / 2 : ℝ) ^ k * N +
          θ ^ k * (4 * C_osc * Real.sqrt h₀ * V_sup + 2 * N) =
          θ ^ k * (2 + 4 * C_osc * Real.sqrt h₀) * (V_sup + N) := by ring
      linarith
    calc |v x - v y|
        ≤ θ ^ k * (2 + 4 * C_osc * Real.sqrt h₀) * (V_sup + N) := hdiff_le.trans hosc_drop
      _ ≤ ((8 * M₀ / h₀) ^ γ * R₀ ^ (-(β₀ : ℝ)) * ‖x - y‖ ^ (β₀ : ℝ)) *
            (2 + 4 * C_osc * Real.sqrt h₀) * (V_sup + N) := by
          gcongr
      _ = K₁ * ‖x - y‖ ^ (β₀ : ℝ) * (V_sup + N) := by simp only [K₁]; ring
      _ ≤ max K₁ K₂ * ‖x - y‖ ^ (β₀ : ℝ) * (V_sup + N) := by
          gcongr; exact le_max_left K₁ K₂

/-- **Normalized interior Hölder estimate (`u 0 = 0`, `∇ u 0 = 0`).**
Combines unimodular section normalization, tangent-growth inner Euclidean balls, one-step section
oscillation decay, and dyadic iteration on `S_u(x, h₀ / 4^k)` (`x ∈ S(0, 1/2)`). -/
private theorem normalized_interior_holder_convexSection
    {n : ℕ} (hn : 0 < n) {r₁ r₂ lam Lam M : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hM : 0 ≤ M) :
    ∃ (β₀ : ℝ≥0) (C : ℝ), 0 < β₀ ∧ β₀ < 1 ∧ 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {u v f : EuclideanSpace ℝ (Fin n) → ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {V_sup : ℝ},
        IsOpen Ω → Bornology.IsBounded Ω → (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω →
        ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        u 0 = 0 → ∇ u 0 = 0 →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ TauCeti.convexSection Ω u 0 0 1 →
        TauCeti.convexSection Ω u 0 0 1 ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂ →
        (∀ t : ℝ, 0 < t → t < 1 → closure (TauCeti.convexSection Ω u 0 0 t) ⊆ Ω) →
        (∀ x ∈ TauCeti.convexSection Ω u 0 0 1, ‖b x‖ ≤ M) →
        MemLp f n (volume.restrict (TauCeti.convexSection Ω u 0 0 1)) →
        ContDiffOn ℝ 2 v (TauCeti.convexSection Ω u 0 0 1) →
        0 ≤ V_sup → (∀ x ∈ TauCeti.convexSection Ω u 0 0 1, |v x| ≤ V_sup) →
        (∀ x ∈ TauCeti.convexSection Ω u 0 0 1, linearizedMongeAmpereDriftOp u b v x = f x) →
        ∀ x ∈ TauCeti.convexSection Ω u 0 0 (1 / 2),
        ∀ y ∈ TauCeti.convexSection Ω u 0 0 (1 / 2),
          |v x - v y| ≤ C * ‖x - y‖ ^ (β₀ : ℝ) *
            (V_sup + (eLpNorm f n (volume.restrict (TauCeti.convexSection Ω u 0 0 1))).toReal) := by
  have _ := hr₁₂
  obtain ⟨α, R₀, M₀, h_star, hα_pos, hα_le1, hR₀, hM₀, hh_star, hTG⟩ :=
    exists_tangent_growth_inner_ball_convexSection hn hr₁ hlam hlamLam
  obtain ⟨ρ₁, ρ₂, hρ₁, hρ₁₂, hNorm⟩ :=
    exists_unimodular_section_normalization hn hlam hlamLam
  have hρ₂ : 0 < ρ₂ := hρ₁.trans_le hρ₁₂
  set h₀ : ℝ := min h_star M₀
  have hh₀ : 0 < h₀ := lt_min hh_star hM₀
  have hh₀_star : h₀ ≤ h_star := min_le_left _ _
  have hh₀_M₀ : h₀ ≤ M₀ := min_le_right _ _
  set M_star : ℝ := (ρ₂ * M₀ / R₀) * M
  have hM_star : 0 ≤ M_star := by positivity
  obtain ⟨θ_osc, C_osc, _, hθ_osc_lt1, hC_osc, hOsc⟩ :=
    exists_section_oscillation_decay hn hρ₁ hρ₁₂ hlam hlamLam hM_star
  set θ : ℝ := max θ_osc (3 / 4)
  have hθ_ge34 : (3 / 4 : ℝ) ≤ θ := le_max_right _ _
  have hθ_pos : 0 < θ := by linarith
  have hθ_lt1 : θ < 1 := max_lt hθ_osc_lt1 (by norm_num)
  have hθ_ge : θ_osc ≤ θ := le_max_left _ _
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlogθ_neg : Real.log θ < 0 := Real.log_neg hθ_pos hθ_lt1
  set γ : ℝ := -Real.log θ / Real.log 4
  have hγ_pos : 0 < γ := div_pos (neg_pos.mpr hlogθ_neg) hlog4
  have h1α : 0 < 1 + α := by linarith
  have hβ_real_pos : 0 < (1 + α) * γ := mul_pos h1α hγ_pos
  have hβ_real_lt1 : (1 + α) * γ < 1 := by
    have hneglog_le : -Real.log θ ≤ Real.log (4 / 3) := by
      have h1 : Real.log (3 / 4) ≤ Real.log θ := Real.log_le_log (by norm_num) hθ_ge34
      have h2 : Real.log (4 / 3) = -Real.log (3 / 4) := by
        rw [show (4 / 3 : ℝ) = (3 / 4)⁻¹ by norm_num, Real.log_inv]
      linarith
    rw [show (1 + α) * γ = (1 + α) * (-Real.log θ) / Real.log 4 by simp only [γ]; ring,
      div_lt_one hlog4]
    have hlog43_nn : 0 ≤ Real.log (4 / 3) := Real.log_nonneg (by norm_num)
    calc (1 + α) * (-Real.log θ)
        ≤ 2 * Real.log (4 / 3) := by nlinarith
      _ = Real.log ((4 / 3 : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
      _ < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  let β₀ : ℝ≥0 := ⟨(1 + α) * γ, hβ_real_pos.le⟩
  have hβ₀_coe : (β₀ : ℝ) = (1 + α) * (-Real.log θ / Real.log 4) := rfl
  have hβ₀_pos : 0 < β₀ := by exact_mod_cast hβ_real_pos
  have hβ₀_lt1 : β₀ < 1 := by exact_mod_cast hβ_real_lt1
  set r₀ : ℝ := R₀ * (h₀ / (4 * M₀)) ^ (1 + α)⁻¹
  have hr₀ : 0 < r₀ := by positivity
  set K₁ : ℝ := (2 + 4 * C_osc * Real.sqrt h₀) * (8 * M₀ / h₀) ^ γ * R₀ ^ (-(β₀ : ℝ))
  set K₂ : ℝ := 2 * r₀ ^ (-(β₀ : ℝ))
  have hK₁ : 0 < K₁ := by positivity
  refine ⟨β₀, max K₁ K₂, hβ₀_pos, hβ₀_lt1, lt_max_of_lt_left hK₁,
    fun {Ω u v f b V_sup} hΩ hΩb h0Ω hu_cd hu_conv hu0 hgrad0 hdet hball₁ _ hcl
      hb hf hv_cd hV0 hV heq x hx y hy ↦ ?_⟩
  set S₁ := TauCeti.convexSection Ω u 0 0 1
  set S₇₈ := TauCeti.convexSection Ω u 0 0 (7 / 8)
  have hS₁o : IsOpen S₁ :=
    TauCeti.isOpen_convexSection hΩ hu_cd.continuousOn continuous_const
  have hS₇₈_S₁ : S₇₈ ⊆ S₁ := TauCeti.convexSection_mono_height (by norm_num)
  have hcl78 : closure S₇₈ ⊆ Ω := hcl (7 / 8) (by norm_num) (by norm_num)
  obtain ⟨hcont_58, -, hball_inner⟩ :=
    hTG hΩ hΩb h0Ω hu_cd hu_conv hu0 hgrad0 hdet hball₁ hcl78
  have hx58 : x ∈ TauCeti.convexSection Ω u 0 0 (5 / 8) :=
    TauCeti.convexSection_mono_height (by norm_num) hx
  have hxΩ : x ∈ Ω := TauCeti.convexSection_subset hx58
  have hxS₁ : x ∈ S₁ := TauCeti.convexSection_mono_height (by norm_num) hx
  have hyS₁ : y ∈ S₁ := TauCeti.convexSection_mono_height (by norm_num) hy
  have hstep : ∀ {t m Mv : ℝ}, 0 < t → t ≤ h₀ →
      (∀ p ∈ TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) t, m ≤ v p ∧ v p ≤ Mv) →
      ∃ m' M' : ℝ,
        (∀ p ∈ TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) (t / 4), m' ≤ v p ∧ v p ≤ M') ∧
        M' - m' ≤ θ * (Mv - m) + C_osc * Real.sqrt t *
          (eLpNorm f n (volume.restrict S₁)).toReal :=
    fun ht ht_le hbd ↦ unimodular_section_oscillation_step hn hρ₁ hρ₁₂ hM hα_pos hR₀ hM₀
      hh₀_star hh₀_M₀ hθ_ge hC_osc hΩ hΩb hxΩ hu_cd hu_conv hdet hS₇₈_S₁ hcl78 hS₁o
      hb hf hv_cd heq (hcont_58 x hx58) (hball_inner x hx58)
      (fun hh hSb hScl ↦ hNorm hΩ hu_cd hu_conv hdet hxΩ hh hSb hScl)
      hOsc ht ht_le hbd
  have hbd0 : ∀ p ∈ TauCeti.convexSection Ω u x (innerₗ _ (∇ u x)) h₀, |v p| ≤ V_sup :=
    fun p hp ↦ hV p (hS₇₈_S₁ (hcont_58 x hx58 (TauCeti.convexSection_mono_height hh₀_star hp)))
  have hdyadic := dyadic_section_oscillation_decay hh₀ hθ_ge34 hC_osc ENNReal.toReal_nonneg
    hbd0 hstep
  exact holder_of_dyadic_section_oscillation hα_pos hR₀ hM₀ hh₀ hh₀_M₀ hθ_pos hθ_lt1 hC_osc
    hV0 ENNReal.toReal_nonneg hβ₀_coe hxΩ (hV x hxS₁) (hV y hyS₁) (hball_inner x hx58) hdyadic

/-- **Pure-proof under standard Lean axioms of `le_linearizedMongeAmpere_drift_interior_holder`.**
Reduces general convex `C²` potentials `u` to the normalized setting (`u 0 = 0`, `∇ u 0 = 0`)
via `mongeAmpereSectionPotential u 0 1 refl` and applies `normalized_interior_holder_convexSection`.
-/
theorem le_linearizedMongeAmpere_drift_interior_holder_proof
    {n : ℕ} (hn : 0 < n) {r₁ r₂ lam Lam M : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hM : 0 ≤ M) :
    ∃ (β₀ : ℝ≥0) (C : ℝ), 0 < β₀ ∧ β₀ < 1 ∧ 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {u v f : EuclideanSpace ℝ (Fin n) → ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {V_sup : ℝ},
        IsOpen Ω → Bornology.IsBounded Ω → (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω →
        ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        let S₁ := TauCeti.convexSection Ω u 0 (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u 0)) 1
        let S_half :=
          TauCeti.convexSection Ω u 0 (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u 0)) (1 / 2)
        ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S₁ →
        S₁ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂ →
        (∀ t : ℝ, 0 < t → t < 1 →
          closure (TauCeti.convexSection Ω u 0 (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u 0)) t)
            ⊆ Ω) →
        (∀ x ∈ S₁, ‖b x‖ ≤ M) →
        MemLp f n (volume.restrict S₁) →
        ContDiffOn ℝ 2 v S₁ →
        0 ≤ V_sup → (∀ x ∈ S₁, |v x| ≤ V_sup) →
        (∀ x ∈ S₁, linearizedMongeAmpereDriftOp u b v x = f x) →
        ∀ x ∈ S_half, ∀ y ∈ S_half,
          |v x - v y| ≤ C * ‖x - y‖ ^ (β₀ : ℝ) *
            (V_sup + (eLpNorm f n (volume.restrict S₁)).toReal) := by
  obtain ⟨β₀, C, hβ₀, hβ₀1, hC, hNorm⟩ :=
    normalized_interior_holder_convexSection hn hr₁ hr₁₂ hlam hlamLam hM
  refine ⟨β₀, C, hβ₀, hβ₀1, hC,
    fun {Ω u v f b V_sup} hΩ hΩb h0Ω hu_cd hu_conv hdet hball₁ hball₂ hcl
      hb hf hv_cd hV0 hV heq x hx y hy ↦ ?_⟩
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))
  have hdetA : A.toLinearMap.det = 1 := by
    change (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _).det = 1
    exact LinearMap.det_id
  have hTid : mongeAmpereSectionMap (0 : EuclideanSpace ℝ (Fin n)) 1 A = id := by
    ext z; simp [A, mongeAmpereSectionMap_apply]
  set u₀ := mongeAmpereSectionPotential u 0 1 A
  obtain ⟨hu₀0, hgrad₀0, hu₀_cd, hu₀_conv⟩ :=
    mongeAmpereSectionPotential_props hΩ h0Ω one_pos A hu_cd hu_conv
  rw [hTid, preimage_id] at hu₀_cd hu₀_conv
  have hS_eq : ∀ t : ℝ, TauCeti.convexSection Ω u₀ 0 0 t =
      TauCeti.convexSection Ω u 0 (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u 0)) t := fun t ↦ by
    have h1 := mongeAmpereSection_convexSection Ω u 0 one_pos A t
    simpa only [u₀, hTid, preimage_id, mul_one] using h1
  have hdet₀ : ∀ p ∈ Ω, lam ≤ mongeAmpereDet u₀ p ∧ mongeAmpereDet u₀ p ≤ Lam := fun p hp ↦ by
    have hTp : mongeAmpereSectionMap (0 : EuclideanSpace ℝ (Fin n)) 1 A p = p := congrFun hTid p
    have h1 := (mongeAmpere_sectionPotential_identities one_pos hdetA
      (hTp.symm ▸ hu_cd.contDiffAt (hΩ.mem_nhds hp))).2.1
    rw [hTp] at h1
    change lam ≤ mongeAmpereDet (mongeAmpereSectionPotential u 0 1 A) p ∧
      mongeAmpereDet (mongeAmpereSectionPotential u 0 1 A) p ≤ Lam
    rw [h1]
    exact hdet p hp
  have hS₁o : IsOpen (TauCeti.convexSection Ω u 0
      (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u 0)) 1) :=
    TauCeti.isOpen_convexSection hΩ hu_cd.continuousOn
      (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u 0)).continuous_of_finiteDimensional
  have heq₀ : ∀ p ∈ TauCeti.convexSection Ω u₀ 0 0 1,
      linearizedMongeAmpereDriftOp u₀ b v p = f p := fun p hp ↦ by
    rw [hS_eq 1] at hp
    have hTp : mongeAmpereSectionMap (0 : EuclideanSpace ℝ (Fin n)) 1 A p = p := congrFun hTid p
    have hb_eq : mongeAmpereSectionDrift b 0 1 A = b := by
      ext z i; simp [A, mongeAmpereSectionDrift_apply, mongeAmpereSectionMap_apply]
    have hv_eq : mongeAmpereSectionSol v 0 1 A 0 = v := by
      ext z; simp [A, mongeAmpereSectionSol_apply, mongeAmpereSectionMap_apply]
    have h1 := linearizedMongeAmpereDriftOp_sectionRescale b 0 one_pos hdetA 0
      (hTp.symm ▸ hu_cd.contDiffAt (hΩ.mem_nhds (TauCeti.convexSection_subset hp)))
      (hTp.symm ▸ hv_cd.contDiffAt (hS₁o.mem_nhds hp))
    rw [hb_eq, hv_eq, hTp, one_mul] at h1
    exact h1.trans (heq p hp)
  have hres := hNorm hΩ hΩb h0Ω hu₀_cd hu₀_conv hu₀0 hgrad₀0 hdet₀
    (by rw [hS_eq 1]; exact hball₁)
    (by rw [hS_eq 1]; exact hball₂)
    (fun t ht ht1 ↦ by rw [hS_eq t]; exact hcl t ht ht1)
    (by rw [hS_eq 1]; exact hb)
    (by rw [hS_eq 1]; exact hf)
    (by rw [hS_eq 1]; exact hv_cd)
    hV0
    (by rw [hS_eq 1]; exact hV)
    heq₀
    x (by rw [hS_eq (1 / 2)]; exact hx)
    y (by rw [hS_eq (1 / 2)]; exact hy)
  rwa [hS_eq 1] at hres

end InteriorHolder

end TauCeti.PDE

end

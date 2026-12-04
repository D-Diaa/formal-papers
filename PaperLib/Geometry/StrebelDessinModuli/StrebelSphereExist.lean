module

public import PaperLib.Geometry.StrebelDessinModuli.StrebelPredicate.Mobius

import PaperLib.Geometry.StrebelDessinModuli.StrebelMaximizer
import PaperLib.Geometry.StrebelDessinModuli.StrebelVariation
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Normalized Existence of Jenkins–Strebel Differentials on the Riemann Sphere

Assembles the existence half of Strebel's theorem on the normalized Riemann sphere `OnePoint ℂ`:
starting from the maximizer `Φ_* : AdmissibleDiscs A` (`exists_maximizer_admissibleDiscs`) and
the variational inequality (`exists_rational_variational_ineq_of_maximizer`), applies the
fundamental lemma of the calculus of variations to show `q_ext = R` almost everywhere on
`(A : Set ℂ)ᶜ`, deduces density of the ring domains by the identity theorem on the connected
punctured plane `(A : Set ℂ)ᶜ`, and verifies all clauses of `QuadraticDifferential.IsStrebelOn`.

## Main declarations

* `TauCeti.RiemannSurface.exists_isStrebelOn_sphere_normalized`: for any finite set `A : Finset ℂ`
  containing `0` and `1` and strictly positive prescribed circumferences `L` on
  `insert ∞ (A.image Coe)`, there exists `q : QuadraticDifferential (OnePoint ℂ)` satisfying
  `q.IsStrebelOn (insert ∞ (A.image Coe)) L`.
-/

public noncomputable section

open Complex Metric MeasureTheory Set Filter Topology Function OnePoint IsManifold
open scoped Real ContDiff Manifold

namespace TauCeti.RiemannSurface

private theorem pi_ne_zero_C : (Real.pi : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

private theorem eq_zero_of_continuousOn_of_ae_zero {V : Set ℂ} {f : ℂ → ℂ}
    (hV : IsOpen V) (hf : ContinuousOn f V) (hae : ∀ᵐ z ∂volume, z ∈ V → f z = 0) :
    ∀ z ∈ V, f z = 0 := by
  intro z hz
  by_contra hne
  have hopen : IsOpen (V ∩ f ⁻¹' {0}ᶜ) :=
    hf.isOpen_inter_preimage hV isClosed_singleton.isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z ⟨hz, hne⟩
  have hsub : ball z r ⊆ {w : ℂ | ¬ (w ∈ V → f w = 0)} := fun w hw h ↦
    (hball hw).2 (h (hball hw).1)
  have hzero : volume (ball z r) = 0 :=
    measure_mono_null hsub (ae_iff.mp hae)
  exact (measure_ball_pos volume z hr).ne' hzero

private theorem isConnected_compl_finset_C (A : Finset ℂ) : IsConnected ((A : Set ℂ)ᶜ) := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact_mod_cast (by norm_num : 1 < 2)
  exact A.countable_toSet.isConnected_compl_of_one_lt_rank hrank

private theorem deriv_symm_eq_inv' {f : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (hinj : InjOn f U)
    {z : ℂ} (hz : z ∈ U) :
    let e := DifferentiableOn.toOpenPartialHomeomorph hf hU hinj
    deriv e.symm (f z) = (deriv f z)⁻¹ := by
  intro e
  have hfz : f z ∈ f '' U := ⟨z, hz, rfl⟩
  have hU_im : IsOpen (f '' U) := TauCeti.isOpen_image_of_differentiableOn_of_injOn hU hf hinj
  have hf_da : DifferentiableAt ℂ f z := hf.differentiableAt (hU.mem_nhds hz)
  have hinv_da : DifferentiableAt ℂ e.symm (f z) :=
    (DifferentiableOn.differentiableOn_toOpenPartialHomeomorph_symm hf hU hinj).differentiableAt
      (hU_im.mem_nhds hfz)
  have hev : (e.symm ∘ f) =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ by
      simpa [e] using e.left_inv (by simpa [e] using hw)
  have hchain : deriv e.symm (f z) * deriv f z = 1 := by
    have h1 := (hinv_da.hasDerivAt.comp z hf_da.hasDerivAt).deriv
    rw [hev.deriv_eq, deriv_id] at h1
    exact h1.symm
  exact eq_inv_of_mul_eq_one_left hchain

/-- Existence of a Jenkins–Strebel quadratic differential on `OnePoint ℂ` for a normalized pole
set `insert ∞ (A.image Coe)` with `0 ∈ A`, `1 ∈ A`, and strictly positive prescribed
circumferences `L`. -/
theorem exists_isStrebelOn_sphere_normalized [DecidableEq (OnePoint ℂ)]
    (A : Finset ℂ) (h0 : (0 : ℂ) ∈ A) (h1 : (1 : ℂ) ∈ A)
    (L : OnePoint ℂ → ℝ)
    (hL_fin : ∀ a ∈ A, 0 < L (a : OnePoint ℂ)) (hL_inf : 0 < L ∞) :
    ∃ q : QuadraticDifferential (OnePoint ℂ),
      q.IsStrebelOn (insert (∞ : OnePoint ℂ) (A.image (fun a : ℂ ↦ (a : OnePoint ℂ)))) L := by
  classical
  let P : Finset (OnePoint ℂ) := insert (∞ : OnePoint ℂ) (A.image (fun a : ℂ ↦ (a : OnePoint ℂ)))
  let L_fin : ℂ → ℝ := fun a ↦ L (a : OnePoint ℂ)
  let L_inf : ℝ := L ∞
  obtain ⟨Φ_star, hmax⟩ := exists_maximizer_admissibleDiscs A h0 h1 L_fin hL_fin L_inf hL_inf
  -- Set up ring-domain charts and candidate differentials from `Φ_star`.
  let U_fin : A → Set ℂ := fun a ↦ Φ_star.φ a.1 '' ball (0 : ℂ) 1
  let e_fin : A → OpenPartialHomeomorph ℂ ℂ := fun a ↦
    DifferentiableOn.toOpenPartialHomeomorph (Φ_star.φ_diff a.1 a.2) isOpen_ball
      (Φ_star.φ_inj a.1 a.2)
  let ψ_fin : A → ℂ → ℂ := fun a ↦ (e_fin a).symm
  let q_fin : A → ℂ → ℂ := fun a z ↦
    -(((L_fin a.1 : ℂ) / (2 * Real.pi)) ^ 2) * (deriv (ψ_fin a) z) ^ 2 / (ψ_fin a z) ^ 2
  let U_inf_inv : Set ℂ := Φ_star.g '' ball (0 : ℂ) 1
  let U_inf_C : Set ℂ := (fun ζ : ℂ ↦ (Φ_star.g ζ)⁻¹) '' (ball (0 : ℂ) 1 \ {0})
  let e_inf : OpenPartialHomeomorph ℂ ℂ :=
    DifferentiableOn.toOpenPartialHomeomorph Φ_star.g_diff isOpen_ball Φ_star.g_inj
  let ψ_inf : ℂ → ℂ := e_inf.symm
  let q_inf : ℂ → ℂ := fun z ↦
    -(((L_inf : ℂ) / (2 * Real.pi)) ^ 2) * (deriv ψ_inf z⁻¹) ^ 2 / (z ^ 4 * (ψ_inf z⁻¹) ^ 2)
  let q_ext : ℂ → ℂ := fun z ↦
    (∑ a : A, (U_fin a \ {a.1}).indicator (q_fin a) z) + U_inf_C.indicator q_inf z
  -- Obtain the rational function `R` satisfying the variational inequality.
  obtain ⟨α, hloc, hineq⟩ :=
    exists_rational_variational_ineq_of_maximizer h0 h1 hmax
  let R : ℂ → ℂ := fun z ↦
    (-∑ a : A, (((L_fin a.1 : ℂ) / (2 * Real.pi)) ^ 2) / (z - a.1) ^ 2) -
      ∑ a : A, α a / (z - a.1)
  -- Step 1: Fundamental lemma of the calculus of variations gives `q_ext =ᵐ R` on `(A : Set ℂ)ᶜ`.
  have hAc_open : IsOpen ((A : Set ℂ)ᶜ) := A.finite_toSet.isClosed.isOpen_compl
  have hae_eq : ∀ᵐ z ∂volume, z ∈ (A : Set ℂ)ᶜ → q_ext z - R z = 0 := by
    refine hAc_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
    intro g hg_cd hg_cpt hg_supp
    have htest : ∀ u : ℂ, 0 ≤ ∫ z, (u * ((g z : ℂ) * (q_ext z - R z))).re := fun u ↦ by
      let μ₀ : ℂ → ℂ := fun z ↦ u * (g z : ℂ)
      have hμ₀_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ₀ :=
        contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hg_cd)
      have hsupp_sub : support μ₀ ⊆ support g := fun z hz hgz ↦ hz (by simp [μ₀, hgz])
      have htsupp_sub : tsupport μ₀ ⊆ tsupport g := closure_mono hsupp_sub
      have hμ₀_cpt : HasCompactSupport μ₀ :=
        HasCompactSupport.of_support_subset_isCompact hg_cpt.isCompact
          (hsupp_sub.trans (subset_tsupport g))
      have h := hineq μ₀ hμ₀_cd hμ₀_cpt (htsupp_sub.trans hg_supp)
      simpa only [μ₀, mul_assoc] using h
    have hint_g : Integrable (fun z ↦ g z • (q_ext z - R z)) := by
      have hloc_g : IntegrableOn (fun z ↦ q_ext z - R z) (tsupport g) :=
        (hloc.mono_set hg_supp).integrableOn_isCompact hg_cpt.isCompact
      obtain ⟨C, hC⟩ := hg_cpt.exists_bound_of_continuous hg_cd.continuous
      set M : ℝ := max 0 C
      have hM : 0 ≤ M := le_max_left _ _
      have hint_on : IntegrableOn (fun z ↦ g z • (q_ext z - R z)) (tsupport g) := by
        refine Integrable.mono' (hloc_g.norm.const_mul M)
          ((hg_cd.continuous.aestronglyMeasurable.restrict).smul hloc_g.aestronglyMeasurable) ?_
        filter_upwards with z
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hC z).trans (le_max_right _ _)) (norm_nonneg _)
      have hind : (fun z ↦ g z • (q_ext z - R z)) =
          (tsupport g).indicator (fun z ↦ g z • (q_ext z - R z)) := by
        ext z; by_cases hz : z ∈ tsupport g
        · simp [hz]
        · simp [hz, image_eq_zero_of_notMem_tsupport hz]
      rw [hind, integrable_indicator_iff (isClosed_tsupport g).measurableSet]
      exact hint_on
    have hre_comm : (∫ z, g z • (q_ext z - R z)).re = ∫ z, (g z • (q_ext z - R z)).re := by
      simpa using (Complex.reCLM.integral_comp_comm hint_g).symm
    have him_comm : (∫ z, g z • (q_ext z - R z)).im = ∫ z, (g z • (q_ext z - R z)).im := by
      simpa using (Complex.imCLM.integral_comp_comm hint_g).symm
    have hre0 : (∫ z, g z • (q_ext z - R z)).re = 0 := by
      have hpos : 0 ≤ (∫ z, g z • (q_ext z - R z)).re := by
        rw [hre_comm]
        simpa [Complex.real_smul] using htest 1
      have hneg : 0 ≤ -(∫ z, g z • (q_ext z - R z)).re := by
        rw [hre_comm, ← integral_neg]
        simpa [Complex.real_smul] using htest (-1)
      linarith
    have him0 : (∫ z, g z • (q_ext z - R z)).im = 0 := by
      have hneg : 0 ≤ -(∫ z, g z • (q_ext z - R z)).im := by
        rw [him_comm, ← integral_neg]
        simpa [Complex.real_smul, Complex.I_mul] using htest Complex.I
      have hpos : 0 ≤ (∫ z, g z • (q_ext z - R z)).im := by
        rw [him_comm]
        simpa [Complex.real_smul, neg_mul, Complex.I_mul] using htest (-Complex.I)
      linarith
    exact Complex.ext hre0 him0
  -- Step 2: Basic domain openness, disjointness, and analyticity of `R` on `(A : Set ℂ)ᶜ`.
  have hU_open : ∀ a : A, IsOpen (U_fin a) := fun a ↦
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
      (Φ_star.φ_diff a.1 a.2) (Φ_star.φ_inj a.1 a.2)
  have hUinf_open : IsOpen U_inf_inv :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball Φ_star.g_diff Φ_star.g_inj
  have hg_ne0 : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0}, Φ_star.g ζ ≠ 0 := fun ζ hζ h0' ↦
    hζ.2 (Φ_star.g_inj hζ.1 (mem_ball_self one_pos) (h0'.trans Φ_star.g_zero.symm))
  have hh_inf_diff : DifferentiableOn ℂ (fun ζ ↦ (Φ_star.g ζ)⁻¹) (ball (0 : ℂ) 1 \ {0}) :=
    (Φ_star.g_diff.mono sdiff_subset).inv hg_ne0
  have hh_inf_inj : InjOn (fun ζ ↦ (Φ_star.g ζ)⁻¹) (ball (0 : ℂ) 1 \ {0}) :=
    fun ζ₁ hζ₁ ζ₂ hζ₂ heq ↦ Φ_star.g_inj hζ₁.1 hζ₂.1 (inv_injective heq)
  have hUinf_C_open : IsOpen U_inf_C :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn
      (isOpen_ball.sdiff isClosed_singleton) hh_inf_diff hh_inf_inj
  have hU_fin_sub : ∀ a : A, U_fin a \ {a.1} ⊆ (A : Set ℂ)ᶜ := by
    intro a z ⟨hzU, hza⟩ hzA
    exact Set.disjoint_left.mp (Φ_star.disj_fin a.1 a.2 z hzA (Ne.symm hza)) hzU
      ⟨0, mem_ball_self one_pos, Φ_star.φ_zero z hzA⟩
  have hUinf_C_sub : U_inf_C ⊆ (A : Set ℂ)ᶜ := by
    rintro z ⟨ζ, hζ, rfl⟩ ha
    exact Φ_star.disj_inf _ ha 0 (mem_ball_self one_pos) ζ hζ.1
      (by rw [Φ_star.φ_zero _ ha, inv_mul_cancel₀ (hg_ne0 ζ hζ)])
  have hU_fin_disj_inf : ∀ a : A, Disjoint (U_fin a) U_inf_C := fun a ↦ by
    rw [Set.disjoint_left]
    rintro z ⟨ζ₁, hζ₁, rfl⟩ ⟨ζ₂, hζ₂, heq⟩
    exact Φ_star.disj_inf a.1 a.2 ζ₁ hζ₁ ζ₂ hζ₂.1
      (by rw [← heq, inv_mul_cancel₀ (hg_ne0 ζ₂ hζ₂)])
  have hR_an : AnalyticOnNhd ℂ R (A : Set ℂ)ᶜ := by
    intro z hz
    have hne : ∀ a : A, z - a.1 ≠ 0 := fun a h0' ↦ hz (sub_eq_zero.mp h0' ▸ a.2)
    have h1 : AnalyticAt ℂ
        (fun w ↦ -∑ a : A, (((L_fin a.1 : ℂ) / (2 * Real.pi)) ^ 2) / (w - a.1) ^ 2) z := by
      refine AnalyticAt.neg (Finset.analyticAt_fun_sum _ fun a _ ↦ ?_)
      exact analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow 2)
        (pow_ne_zero 2 (hne a))
    have h2 : AnalyticAt ℂ (fun w ↦ ∑ a : A, α a / (w - a.1)) z :=
      Finset.analyticAt_fun_sum _ fun a _ ↦
        analyticAt_const.div (analyticAt_id.sub analyticAt_const) (hne a)
    exact h1.sub h2
  -- Step 3: Pointwise identifications `R = q_fin a` on `U_fin a \ {a.1}` and `R = q_inf`.
  have hψ_fin_diff : ∀ a : A, DifferentiableOn ℂ (ψ_fin a) (U_fin a) := fun a ↦
    DifferentiableOn.differentiableOn_toOpenPartialHomeomorph_symm
      (Φ_star.φ_diff a.1 a.2) isOpen_ball (Φ_star.φ_inj a.1 a.2)
  have hψ_fin_zero : ∀ a : A, ψ_fin a a.1 = 0 := fun a ↦ by
    have h := (e_fin a).left_inv (x := (0 : ℂ)) (by simp [e_fin])
    simpa [e_fin, ψ_fin, Φ_star.φ_zero a.1 a.2] using h
  have hψ_fin_ne0 : ∀ (a : A), ∀ z ∈ U_fin a \ {a.1}, ψ_fin a z ≠ 0 := fun a z hz h0' ↦ by
    obtain ⟨ζ, hζ, rfl⟩ := hz.1
    have hζ0 : ζ = 0 := by
      have h := (e_fin a).left_inv (by simpa [e_fin] using hζ)
      rw [← h0']
      simpa [e_fin, ψ_fin] using h.symm
    exact hz.2 (by simp [hζ0, Φ_star.φ_zero a.1 a.2])
  have hR_eq_qfin : ∀ (a : A), ∀ z ∈ U_fin a \ {a.1}, R z = q_fin a z := by
    intro a z hz
    have hV_open : IsOpen (U_fin a \ {a.1}) := (hU_open a).sdiff isClosed_singleton
    have hcont_q : ContinuousOn (q_fin a) (U_fin a \ {a.1}) := by
      have hd_cont : ContinuousOn (deriv (ψ_fin a)) (U_fin a \ {a.1}) :=
        (((hψ_fin_diff a).contDiffOn (hU_open a)).continuousOn_deriv_of_isOpen
          (hU_open a) le_rfl).mono sdiff_subset
      exact (continuousOn_const.mul (hd_cont.pow 2)).div
        (((hψ_fin_diff a).continuousOn.mono sdiff_subset).pow 2)
        (fun w hw ↦ pow_ne_zero 2 (hψ_fin_ne0 a w hw))
    have hcont_diff : ContinuousOn (fun w ↦ q_fin a w - R w) (U_fin a \ {a.1}) :=
      hcont_q.sub (hR_an.continuousOn.mono (hU_fin_sub a))
    have hae_V : ∀ᵐ w ∂volume, w ∈ U_fin a \ {a.1} → q_fin a w - R w = 0 := by
      refine hae_eq.mono fun w hw hwV ↦ ?_
      have hqext : q_ext w = q_fin a w := by
        have hnot_inf : w ∉ U_inf_C := Set.disjoint_left.mp (hU_fin_disj_inf a) hwV.1
        have hsum : ∑ b : A, (U_fin b \ {b.1}).indicator (q_fin b) w = q_fin a w := by
          rw [Finset.sum_eq_single a]
          · simp [hwV]
          · intro b _ hba
            have hnotb : w ∉ U_fin b \ {b.1} := fun hwb ↦
              Set.disjoint_left.mp
                (Φ_star.disj_fin a.1 a.2 b.1 b.2 (fun h ↦ hba (Subtype.ext h.symm)))
                hwV.1 hwb.1
            simp [hnotb]
          · intro ha; exact (ha (Finset.mem_univ a)).elim
        simp only [q_ext, hsum, indicator_of_notMem hnot_inf, add_zero]
      rw [← hqext]
      exact hw (hU_fin_sub a hwV)
    exact (sub_eq_zero.mp (eq_zero_of_continuousOn_of_ae_zero hV_open hcont_diff hae_V z hz)).symm
  have hψ_inf_diff : DifferentiableOn ℂ ψ_inf U_inf_inv :=
    DifferentiableOn.differentiableOn_toOpenPartialHomeomorph_symm
      Φ_star.g_diff isOpen_ball Φ_star.g_inj
  have hψ_inf_zero : ψ_inf 0 = 0 := by
    have h := e_inf.left_inv (x := (0 : ℂ)) (by simp [e_inf])
    simpa [e_inf, ψ_inf, Φ_star.g_zero] using h
  have hψ_inf_ne0 : ∀ w ∈ U_inf_inv \ {0}, ψ_inf w ≠ 0 := fun w hw h0' ↦ by
    obtain ⟨ζ, hζ, rfl⟩ := hw.1
    have hζ0 : ζ = 0 := by
      have h := e_inf.left_inv (by simpa [e_inf] using hζ)
      rw [← h0']
      simpa [e_inf, ψ_inf] using h.symm
    exact hw.2 (by simp [hζ0, Φ_star.g_zero])
  have hUinf_C_ne0 : ∀ z ∈ U_inf_C, z ≠ 0 := by
    rintro z ⟨ζ, hζ, rfl⟩; exact inv_ne_zero (hg_ne0 ζ hζ)
  have hUinf_C_inv_mem : ∀ z ∈ U_inf_C, z⁻¹ ∈ U_inf_inv \ {0} := by
    rintro z ⟨ζ, hζ, rfl⟩; rw [inv_inv]; exact ⟨⟨ζ, hζ.1, rfl⟩, hg_ne0 ζ hζ⟩
  have hR_eq_qinf : ∀ z ∈ U_inf_C, R z = q_inf z := by
    intro z hz
    have hcont_q : ContinuousOn q_inf U_inf_C := by
      have hinv_cont : ContinuousOn (fun w : ℂ ↦ w⁻¹) U_inf_C :=
        continuousOn_inv₀.mono fun w hw ↦ hUinf_C_ne0 w hw
      have hd_cont : ContinuousOn (deriv ψ_inf) U_inf_inv :=
        (hψ_inf_diff.contDiffOn hUinf_open).continuousOn_deriv_of_isOpen hUinf_open le_rfl
      have hnum : ContinuousOn (fun w ↦ -(((L_inf : ℂ) / (2 * Real.pi)) ^ 2) *
          (deriv ψ_inf w⁻¹) ^ 2) U_inf_C :=
        continuousOn_const.mul ((hd_cont.comp hinv_cont fun w hw ↦ (hUinf_C_inv_mem w hw).1).pow 2)
      have hden : ContinuousOn (fun w ↦ w ^ 4 * (ψ_inf w⁻¹) ^ 2) U_inf_C :=
        (continuousOn_pow 4).mul
          ((hψ_inf_diff.continuousOn.comp hinv_cont fun w hw ↦ (hUinf_C_inv_mem w hw).1).pow 2)
      exact hnum.div hden fun w hw ↦ mul_ne_zero (pow_ne_zero 4 (hUinf_C_ne0 w hw))
        (pow_ne_zero 2 (hψ_inf_ne0 w⁻¹ (hUinf_C_inv_mem w hw)))
    have hcont_diff : ContinuousOn (fun w ↦ q_inf w - R w) U_inf_C :=
      hcont_q.sub (hR_an.continuousOn.mono hUinf_C_sub)
    have hae_V : ∀ᵐ w ∂volume, w ∈ U_inf_C → q_inf w - R w = 0 := by
      refine hae_eq.mono fun w hw hwV ↦ ?_
      have hqext : q_ext w = q_inf w := by
        have hsum : ∑ a : A, (U_fin a \ {a.1}).indicator (q_fin a) w = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by
            have hnota : w ∉ U_fin a \ {a.1} := fun hwa ↦
              Set.disjoint_left.mp (hU_fin_disj_inf a) hwa.1 hwV
            simp [hnota]
        simp only [q_ext, hsum, zero_add, indicator_of_mem hwV]
      rw [← hqext]
      exact hw (hUinf_C_sub hwV)
    exact (sub_eq_zero.mp
      (eq_zero_of_continuousOn_of_ae_zero hUinf_C_open hcont_diff hae_V z hz)).symm
  -- Step 4: Construct the quadratic differential `q` on `OnePoint ℂ`.
  let qCoeff : OnePoint ℂ → ℂ := fun x ↦
    OnePoint.rec (0 : ℂ) (fun z : ℂ ↦ if z ∈ A then 0 else R z) x
  let q : QuadraticDifferential (OnePoint ℂ) := qCoeff • sphereCoordinateDifferential.sq
  have hq_affine : ∀ z : ℂ, q.coeff affineChart z = if z ∈ A then 0 else R z := fun z ↦ by
    rw [QuadraticDifferential.coeff_smul, QuadraticDifferential.coeff_sq,
      coeff_sphereCoordinateDifferential_affineChart]
    simp only [Pi.mul_apply, comp_apply, OnePoint.affineChart_symm_apply, Pi.pow_apply, one_pow,
      mul_one]
    rfl
  have hq_affine_notMem : ∀ z : ℂ, z ∉ A → q.coeff affineChart z = R z := fun z hz ↦ by
    simp [hq_affine, hz]
  have hq_zero_P : ∀ p ∈ P, q p = 0 := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_image] at hp
    have hc : qCoeff p = 0 := by
      rcases hp with rfl | ⟨a, ha, rfl⟩
      · rfl
      · change (if a ∈ A then (0 : ℂ) else R a) = 0
        simp [ha]
    change qCoeff p • sphereCoordinateDifferential.sq p = 0
    rw [hc, zero_smul]
  -- Local Laurent expansions at every finite pole `a ∈ A` and at `∞` via `dslope`.
  have hq_laurent_fin : ∀ a : A,
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g a.1 ∧ g a.1 = -(((L_fin a.1 : ℂ) / (2 * Real.pi)) ^ 2) ∧
        q.coeff affineChart =ᶠ[𝓝[≠] a.1] fun z ↦ (z - a.1) ^ (-2 : ℤ) • g z := by
    intro a
    have hψ_an : AnalyticAt ℂ (ψ_fin a) a.1 :=
      (hψ_fin_diff a).analyticAt ((hU_open a).mem_nhds
        ⟨0, mem_ball_self one_pos, Φ_star.φ_zero a.1 a.2⟩)
    have hdψ_ne : deriv (ψ_fin a) a.1 ≠ 0 := by
      have h := deriv_symm_eq_inv' (Φ_star.φ_diff a.1 a.2) isOpen_ball (Φ_star.φ_inj a.1 a.2)
        (mem_ball_self one_pos)
      rw [Φ_star.φ_zero a.1 a.2] at h
      change deriv (ψ_fin a) a.1 = (deriv (Φ_star.φ a.1) 0)⁻¹ at h
      rw [h]
      exact inv_ne_zero (Φ_star.deriv_φ_zero_ne a.2)
    let g : ℂ → ℂ := fun z ↦
      -(((L_fin a.1 : ℂ) / (2 * Real.pi)) ^ 2) *
        (deriv (ψ_fin a) z / dslope (ψ_fin a) a.1 z) ^ 2
    have hg_an : AnalyticAt ℂ g a.1 :=
      analyticAt_const.mul
        ((hψ_an.deriv.div (hψ_an.dslope a.1) (by rwa [dslope_same])).pow 2)
    have hg_val : g a.1 = -(((L_fin a.1 : ℂ) / (2 * Real.pi)) ^ 2) := by
      simp [g, dslope_same, div_self hdψ_ne]
    refine ⟨g, hg_an, hg_val, ?_⟩
    filter_upwards [nhdsWithin_le_nhds ((hU_open a).mem_nhds
      ⟨0, mem_ball_self one_pos, Φ_star.φ_zero a.1 a.2⟩), self_mem_nhdsWithin] with z hzU hzne
    have hzS : z ∈ U_fin a \ {a.1} := ⟨hzU, hzne⟩
    have hz_notA : z ∉ A := hU_fin_sub a hzS
    rw [hq_affine_notMem z hz_notA, hR_eq_qfin a z hzS]
    have hds : (z - a.1) * dslope (ψ_fin a) a.1 z = ψ_fin a z := by
      simpa [smul_eq_mul] using sub_smul_dslope_of_zero (hψ_fin_zero a) z
    have hds_ne : dslope (ψ_fin a) a.1 z ≠ 0 := fun h0' ↦ by
      rw [h0', mul_zero] at hds
      exact hψ_fin_ne0 a z hzS hds.symm
    have hza : z - a.1 ≠ 0 := sub_ne_zero.mpr hzne
    simp only [q_fin, g, ← hds, smul_eq_mul, zpow_neg, zpow_ofNat]
    field_simp [hza, hds_ne, pi_ne_zero_C]
  have hq_invChart_eq : ∀ w ∈ U_inf_inv \ {0},
      q.coeff invChart w =
        -(((L_inf : ℂ) / (2 * Real.pi)) ^ 2) * (deriv ψ_inf w) ^ 2 / (ψ_inf w) ^ 2 := by
    intro w hw
    have hw0 : w ≠ 0 := hw.2
    have hwinv_mem : w⁻¹ ∈ U_inf_C := by
      obtain ⟨ζ, hζ, rfl⟩ := hw.1
      have hζ0 : ζ ≠ 0 := fun h0' ↦ hw0 (by rw [h0', Φ_star.g_zero])
      exact ⟨ζ, ⟨hζ, hζ0⟩, rfl⟩
    rw [coeff_invChart_of_affineChart q hw0,
      hq_affine_notMem w⁻¹ (hUinf_C_sub hwinv_mem), hR_eq_qinf w⁻¹ hwinv_mem]
    simp only [q_inf, inv_inv]
    have hψne : ψ_inf w ≠ 0 := hψ_inf_ne0 w hw
    field_simp [hw0, hψne, pi_ne_zero_C]
  have hq_laurent_inf :
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = -(((L_inf : ℂ) / (2 * Real.pi)) ^ 2) ∧
        q.coeff invChart =ᶠ[𝓝[≠] (0 : ℂ)] fun w ↦ (w - 0) ^ (-2 : ℤ) • g w := by
    have hψ_an : AnalyticAt ℂ ψ_inf 0 :=
      hψ_inf_diff.analyticAt (hUinf_open.mem_nhds ⟨0, mem_ball_self one_pos, Φ_star.g_zero⟩)
    have hdψ_ne : deriv ψ_inf 0 ≠ 0 := by
      have h := deriv_symm_eq_inv' Φ_star.g_diff isOpen_ball Φ_star.g_inj
        (mem_ball_self one_pos)
      rw [Φ_star.g_zero] at h
      change deriv ψ_inf 0 = (deriv Φ_star.g 0)⁻¹ at h
      rw [h]
      exact inv_ne_zero Φ_star.deriv_g_zero_ne
    let g : ℂ → ℂ := fun w ↦
      -(((L_inf : ℂ) / (2 * Real.pi)) ^ 2) * (deriv ψ_inf w / dslope ψ_inf 0 w) ^ 2
    have hg_an : AnalyticAt ℂ g 0 :=
      analyticAt_const.mul
        ((hψ_an.deriv.div (hψ_an.dslope 0) (by rwa [dslope_same])).pow 2)
    have hg_val : g 0 = -(((L_inf : ℂ) / (2 * Real.pi)) ^ 2) := by
      simp [g, dslope_same, div_self hdψ_ne]
    refine ⟨g, hg_an, hg_val, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (hUinf_open.mem_nhds
      ⟨0, mem_ball_self one_pos, Φ_star.g_zero⟩), self_mem_nhdsWithin] with w hwU hw0
    have hwS : w ∈ U_inf_inv \ {0} := ⟨hwU, hw0⟩
    rw [hq_invChart_eq w hwS]
    have hds : (w - 0) * dslope ψ_inf 0 w = ψ_inf w := by
      simpa [smul_eq_mul] using sub_smul_dslope_of_zero hψ_inf_zero w
    have hds_ne : dslope ψ_inf 0 w ≠ 0 := fun h0' ↦ by
      rw [h0', mul_zero] at hds
      exact hψ_inf_ne0 w hwS hds.symm
    simp only [g, ← hds, sub_zero, smul_eq_mul, zpow_neg, zpow_ofNat]
    field_simp [hw0, hds_ne, pi_ne_zero_C]
  -- Step 5: Holomorphicity away from `P`, meromorphicity everywhere, and Strebel ring poles.
  have hq_hol : ∀ x : OnePoint ℂ, x ∉ P → q.HolomorphicAt x := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact (hx (Finset.mem_insert_self _ _)).elim
    | coe z =>
      have hzA : z ∉ A := fun hmem ↦
        hx (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmem))
      rw [QuadraticDifferential.holomorphicAt_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
      refine (hR_an z hzA).congr ?_
      filter_upwards [hAc_open.mem_nhds hzA] with w hw
      exact (hq_affine_notMem w hw).symm
  have hq_mero : ∀ x : OnePoint ℂ, q.MeromorphicAt x := by
    intro x
    by_cases hx : x ∈ P
    · simp only [P, Finset.mem_insert, Finset.mem_image] at hx
      rcases hx with rfl | ⟨a, ha, rfl⟩
      · obtain ⟨g, hg_an, _, hev⟩ := hq_laurent_inf
        rw [QuadraticDifferential.meromorphicAt_def, OnePoint.chartAt_infty,
          OnePoint.invChart_infty]
        exact (((analyticAt_id.sub analyticAt_const).meromorphicAt.zpow (-2)).smul
          hg_an.meromorphicAt).congr hev.symm
      · obtain ⟨g, hg_an, _, hev⟩ := hq_laurent_fin ⟨a, ha⟩
        rw [QuadraticDifferential.meromorphicAt_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
        exact (((analyticAt_id.sub analyticAt_const).meromorphicAt.zpow (-2)).smul
          hg_an.meromorphicAt).congr hev.symm
    · exact (hq_hol x hx).meromorphicAt
  have hq_pole : ∀ p ∈ P, q.IsStrebelRingPole p (L p) := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_image] at hp
    rcases hp with rfl | ⟨a, ha, rfl⟩
    · obtain ⟨g, hg_an, hg_val, hev⟩ := hq_laurent_inf
      exact isStrebelRingPole_of_coeff_eventuallyEq hL_inf (hq_mero ∞)
        (by simpa [OnePoint.chartAt_infty, OnePoint.invChart_infty] using hg_an)
        (by simpa [OnePoint.chartAt_infty, OnePoint.invChart_infty] using hg_val)
        (by simpa [OnePoint.chartAt_infty, OnePoint.invChart_infty] using hev)
    · obtain ⟨g, hg_an, hg_val, hev⟩ := hq_laurent_fin ⟨a, ha⟩
      exact isStrebelRingPole_of_coeff_eventuallyEq (hL_fin a ha) (hq_mero (a : OnePoint ℂ))
        (by simpa [OnePoint.chartAt_coe, OnePoint.affineChart_coe] using hg_an)
        (by simpa [OnePoint.chartAt_coe, OnePoint.affineChart_coe] using hg_val)
        (by simpa [OnePoint.chartAt_coe, OnePoint.affineChart_coe] using hev)
  -- Step 6: Ring-domain charts `(U, φ, ψ)` on `OnePoint ℂ` and density of `⋃ p : P, U p`.
  have hp_mem : ∀ p : P, p.1 = (∞ : OnePoint ℂ) ∨ ∃ a : A, p.1 = (a.1 : OnePoint ℂ) := fun p ↦ by
    have hp := p.2
    simp only [P, Finset.mem_insert, Finset.mem_image] at hp
    rcases hp with h | ⟨a, ha, hpa⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨a, ha⟩, hpa.symm⟩
  let U : P → Set (OnePoint ℂ) := fun p ↦
    OnePoint.rec (invChart.symm '' U_inf_inv)
      (fun a : ℂ ↦ affineChart.symm '' (Φ_star.φ a '' ball (0 : ℂ) 1)) p.1
  let φ : P → ℂ → OnePoint ℂ := fun p ↦
    OnePoint.rec (invChart.symm ∘ Φ_star.g) (fun a : ℂ ↦ affineChart.symm ∘ Φ_star.φ a) p.1
  let ψ : P → OnePoint ℂ → ℂ := fun p ↦
    OnePoint.rec (ψ_inf ∘ invChart)
      (fun a : ℂ ↦ if ha : a ∈ A then ψ_fin ⟨a, ha⟩ ∘ affineChart else fun _ ↦ 0) p.1
  have hU_open_P : ∀ p : P, IsOpen (U p) ∧ p.1 ∈ U p := fun p ↦ by
    rcases hp_mem p with hinf | ⟨a, ha⟩
    · have hUeq : U p = invChart.symm '' U_inf_inv := by dsimp only [U]; rw [hinf]; rfl
      rw [hUeq, hinf]
      exact ⟨invChart.symm.isOpen_image_of_subset_source hUinf_open (by simp),
        ⟨0, ⟨0, mem_ball_self one_pos, Φ_star.g_zero⟩, by simp⟩⟩
    · have hUeq : U p = affineChart.symm '' U_fin a := by dsimp only [U, U_fin]; rw [ha]; rfl
      rw [hUeq, ha]
      exact ⟨affineChart.symm.isOpen_image_of_subset_source (hU_open a) (by simp),
        ⟨a.1, ⟨0, mem_ball_self one_pos, Φ_star.φ_zero a.1 a.2⟩, by simp⟩⟩
  have hU_disj_P : Pairwise fun p₁ p₂ : P ↦ Disjoint (U p₁) (U p₂) := by
    intro p₁ p₂ hne
    rcases hp_mem p₁ with h1 | ⟨a₁, h1⟩ <;> rcases hp_mem p₂ with h2 | ⟨a₂, h2⟩
    · exact (hne (Subtype.ext (h1.trans h2.symm))).elim
    · have hU1 : U p₁ = invChart.symm '' U_inf_inv := by dsimp only [U]; rw [h1]; rfl
      have hU2 : U p₂ = affineChart.symm '' U_fin a₂ := by dsimp only [U, U_fin]; rw [h2]; rfl
      rw [hU1, hU2, Set.disjoint_left]
      rintro _ ⟨w, ⟨ζ₁, hζ₁, rfl⟩, rfl⟩ ⟨z, ⟨ζ₂, hζ₂, rfl⟩, heq⟩
      rw [OnePoint.affineChart_symm_apply] at heq
      by_cases hg0 : Φ_star.g ζ₁ = 0
      · rw [hg0, OnePoint.invChart_symm_zero] at heq
        exact OnePoint.coe_ne_infty _ heq
      · rw [OnePoint.invChart_symm_of_ne_zero hg0] at heq
        have hval := OnePoint.coe_injective heq
        exact Φ_star.disj_inf a₂.1 a₂.2 ζ₂ hζ₂ ζ₁ hζ₁ (by rw [hval, inv_mul_cancel₀ hg0])
    · have hU1 : U p₁ = affineChart.symm '' U_fin a₁ := by dsimp only [U, U_fin]; rw [h1]; rfl
      have hU2 : U p₂ = invChart.symm '' U_inf_inv := by dsimp only [U]; rw [h2]; rfl
      rw [hU1, hU2, Set.disjoint_left]
      rintro _ ⟨z, ⟨ζ₁, hζ₁, rfl⟩, rfl⟩ ⟨w, ⟨ζ₂, hζ₂, rfl⟩, heq⟩
      rw [OnePoint.affineChart_symm_apply] at heq
      by_cases hg0 : Φ_star.g ζ₂ = 0
      · rw [hg0, OnePoint.invChart_symm_zero] at heq
        exact OnePoint.infty_ne_coe _ heq
      · rw [OnePoint.invChart_symm_of_ne_zero hg0] at heq
        have hval := OnePoint.coe_injective heq
        exact Φ_star.disj_inf a₁.1 a₁.2 ζ₁ hζ₁ ζ₂ hζ₂ (by rw [← hval, inv_mul_cancel₀ hg0])
    · have hU1 : U p₁ = affineChart.symm '' U_fin a₁ := by dsimp only [U, U_fin]; rw [h1]; rfl
      have hU2 : U p₂ = affineChart.symm '' U_fin a₂ := by dsimp only [U, U_fin]; rw [h2]; rfl
      have hab : a₁.1 ≠ a₂.1 := fun h ↦ hne (Subtype.ext (by rw [h1, h2, h]))
      rw [hU1, hU2, Set.disjoint_left]
      rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
      rw [OnePoint.affineChart_symm_apply, OnePoint.affineChart_symm_apply] at heq
      have hzeq := OnePoint.coe_injective heq
      rw [hzeq] at hz₂
      exact Set.disjoint_left.mp (Φ_star.disj_fin a₁.1 a₁.2 a₂.1 a₂.2 hab) hz₁ hz₂
  have hdense : Dense (⋃ p : P, U p) := by
    rw [dense_iff_inter_open]
    intro W₀ hW₀_open hW₀_ne
    by_contra hdisj_W
    rw [Set.not_nonempty_iff_eq_empty] at hdisj_W
    have hW_disj_all : ∀ p : P, Disjoint W₀ (U p) := fun p ↦ by
      rw [Set.disjoint_left]
      intro x hxW hxU
      have : x ∈ W₀ ∩ ⋃ p : P, U p := ⟨hxW, mem_iUnion.mpr ⟨p, hxU⟩⟩
      rw [hdisj_W] at this
      exact this
    -- Since `∞ ∈ U ∞`, `∞ ∉ W₀`, so `W := OnePoint.some ⁻¹' W₀` is nonempty open in `(A : Set ℂ)ᶜ`.
    have hinf_not : (∞ : OnePoint ℂ) ∉ W₀ := fun hmem ↦
      Set.disjoint_left.mp (hW_disj_all ⟨∞, Finset.mem_insert_self _ _⟩) hmem
        (hU_open_P ⟨∞, Finset.mem_insert_self _ _⟩).2
    let W : Set ℂ := OnePoint.some ⁻¹' W₀
    have hW_open : IsOpen W := hW₀_open.preimage OnePoint.continuous_coe
    have hW_ne : W.Nonempty := by
      obtain ⟨x, hx⟩ := hW₀_ne
      induction x using OnePoint.rec with
      | infty => exact (hinf_not hx).elim
      | coe z => exact ⟨z, hx⟩
    have hW_sub : W ⊆ (A : Set ℂ)ᶜ := fun z hz ha ↦ by
      have hp : ((z : ℂ) : OnePoint ℂ) ∈ P :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)
      exact Set.disjoint_left.mp (hW_disj_all ⟨(z : OnePoint ℂ), hp⟩) hz
        (hU_open_P ⟨(z : OnePoint ℂ), hp⟩).2
    have hW_qext0 : ∀ z ∈ W, q_ext z = 0 := fun z hz ↦ by
      have hnot_fin : ∀ a : A, z ∉ U_fin a \ {a.1} := fun a hza ↦ by
        have hp : (a.1 : OnePoint ℂ) ∈ P :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ a.2)
        have hzU : (z : OnePoint ℂ) ∈ U ⟨(a.1 : OnePoint ℂ), hp⟩ := by
          change (z : OnePoint ℂ) ∈ affineChart.symm '' U_fin a
          exact ⟨z, hza.1, OnePoint.affineChart_symm_apply z⟩
        exact Set.disjoint_left.mp (hW_disj_all ⟨(a.1 : OnePoint ℂ), hp⟩) hz hzU
      have hnot_inf : z ∉ U_inf_C := fun hzinf ↦ by
        obtain ⟨ζ, hζ, rfl⟩ := hzinf
        have hp : (∞ : OnePoint ℂ) ∈ P := Finset.mem_insert_self _ _
        have hzU : (((Φ_star.g ζ)⁻¹ : ℂ) : OnePoint ℂ) ∈ U ⟨∞, hp⟩ := by
          change (((Φ_star.g ζ)⁻¹ : ℂ) : OnePoint ℂ) ∈ invChart.symm '' U_inf_inv
          exact ⟨Φ_star.g ζ, ⟨ζ, hζ.1, rfl⟩, OnePoint.invChart_symm_of_ne_zero (hg_ne0 ζ hζ)⟩
        exact Set.disjoint_left.mp (hW_disj_all ⟨∞, hp⟩) hz hzU
      have hsum0 : ∑ a : A, (U_fin a \ {a.1}).indicator (q_fin a) z = 0 :=
        Finset.sum_eq_zero fun a _ ↦ indicator_of_notMem (hnot_fin a) _
      simp only [q_ext, hsum0, zero_add, indicator_of_notMem hnot_inf]
    have hR_zero_W : ∀ z ∈ W, R z = 0 := fun z hz ↦ by
      have hcont : ContinuousOn R W := hR_an.continuousOn.mono hW_sub
      have hae_W : ∀ᵐ w ∂volume, w ∈ W → R w = 0 := hae_eq.mono fun w hw hwW ↦ by
        have h1 := hw (hW_sub hwW)
        rw [hW_qext0 w hwW, zero_sub, neg_eq_zero] at h1
        exact h1
      exact eq_zero_of_continuousOn_of_ae_zero hW_open hcont hae_W z hz
    -- By the identity theorem on the connected open set `(A : Set ℂ)ᶜ`, `R = 0` everywhere.
    obtain ⟨z₀, hz₀⟩ := hW_ne
    have hR_ev0 : R =ᶠ[𝓝 z₀] 0 :=
      Filter.eventually_of_mem (hW_open.mem_nhds hz₀) fun w hw ↦ hR_zero_W w hw
    have hR_zero_all : EqOn R 0 (A : Set ℂ)ᶜ :=
      hR_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (isConnected_compl_finset_C A).isPreconnected (hW_sub hz₀) hR_ev0
    -- Contradiction: `R (Φ_star.φ 0 (1/2)) = q_fin 0 (Φ_star.φ 0 (1/2)) ≠ 0`.
    let a₀ : A := ⟨0, h0⟩
    have hhalf_mem : ((2⁻¹ : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      norm_num
    have hhalf_ne : ((2⁻¹ : ℝ) : ℂ) ≠ 0 := by norm_num
    set z_test : ℂ := Φ_star.φ 0 ((2⁻¹ : ℝ) : ℂ)
    have hz_test_mem : z_test ∈ U_fin a₀ \ {a₀.1} := by
      refine ⟨⟨_, hhalf_mem, rfl⟩, fun h0' ↦ hhalf_ne ?_⟩
      exact Φ_star.φ_inj 0 h0 hhalf_mem (mem_ball_self one_pos)
        (h0'.trans (Φ_star.φ_zero 0 h0).symm)
    have hR_test0 : R z_test = 0 := hR_zero_all (hU_fin_sub a₀ hz_test_mem)
    rw [hR_eq_qfin a₀ z_test hz_test_mem] at hR_test0
    have hψ_val : ψ_fin a₀ z_test = ((2⁻¹ : ℝ) : ℂ) := by
      simpa [e_fin, ψ_fin, z_test] using (e_fin a₀).left_inv (by simpa [e_fin] using hhalf_mem)
    have hψ_der : deriv (ψ_fin a₀) z_test = (deriv (Φ_star.φ 0) ((2⁻¹ : ℝ) : ℂ))⁻¹ :=
      deriv_symm_eq_inv' (Φ_star.φ_diff 0 h0) isOpen_ball (Φ_star.φ_inj 0 h0) hhalf_mem
    have hd_ne : deriv (Φ_star.φ 0) ((2⁻¹ : ℝ) : ℂ) ≠ 0 :=
      TauCeti.deriv_ne_zero_of_injOn (Φ_star.φ_diff 0 h0) isOpen_ball (Φ_star.φ_inj 0 h0) hhalf_mem
    have hq_ne : q_fin a₀ z_test ≠ 0 := by
      simp only [q_fin, hψ_val, hψ_der]
      refine div_ne_zero (mul_ne_zero ?_ (pow_ne_zero 2 (inv_ne_zero hd_ne)))
        (pow_ne_zero 2 hhalf_ne)
      exact neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero
        (Complex.ofReal_ne_zero.mpr (hL_fin 0 h0).ne') (mul_ne_zero two_ne_zero pi_ne_zero_C)))
    exact hq_ne hR_test0
  -- Verify chart conditions for every `p : P`.
  have hmd_aff_symm : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (affineChart.symm : ℂ → OnePoint ℂ) := by
    rw [show (affineChart.symm : ℂ → OnePoint ℂ) = OnePoint.some from
      funext OnePoint.affineChart_symm_apply]
    exact OnePoint.contMDiff_coe.mdifferentiable (by simp)
  have hmd_inv_symm : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (invChart.symm : ℂ → OnePoint ℂ) :=
    OnePoint.contMDiff_invChart_symm.mdifferentiable (by simp)
  refine ⟨q, hq_mero, hq_hol, hq_pole, hq_zero_P, U, φ, ψ, hU_open_P, hU_disj_P, hdense, ?_⟩
  intro p
  rcases hp_mem p with hinf | ⟨a, ha⟩
  · -- Pole at `∞`.
    have hUeq : U p = invChart.symm '' U_inf_inv := by dsimp only [U]; rw [hinf]; rfl
    have hφeq : φ p = invChart.symm ∘ Φ_star.g := by dsimp only [φ]; rw [hinf]; rfl
    have hψeq : ψ p = ψ_inf ∘ invChart := by dsimp only [ψ]; rw [hinf]; rfl
    rw [hUeq, hφeq, hψeq, hinf]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ζ hζ; exact ⟨Φ_star.g ζ, ⟨ζ, hζ, rfl⟩, rfl⟩
    · rintro _ ⟨w, ⟨ζ, hζ, rfl⟩, rfl⟩
      rw [Function.comp_apply, invChart.right_inv (by simp)]
      have h : ψ_inf (Φ_star.g ζ) = ζ := by
        simpa [e_inf, ψ_inf] using e_inf.left_inv (by simpa [e_inf] using hζ)
      rwa [h]
    · intro ζ hζ
      simp only [Function.comp_apply]
      rw [invChart.right_inv (by simp)]
      simpa [e_inf, ψ_inf] using e_inf.left_inv (by simpa [e_inf] using hζ)
    · rintro _ ⟨w, hw, rfl⟩
      simp only [Function.comp_apply]
      rw [invChart.right_inv (by simp)]
      have h := e_inf.right_inv (x := w) (by simpa [e_inf, U_inf_inv] using hw)
      simpa [e_inf, ψ_inf] using congrArg invChart.symm h
    · simp [Φ_star.g_zero, OnePoint.invChart_symm_zero]
    · exact hmd_inv_symm.comp_mdifferentiableOn
        (mdifferentiableOn_iff_differentiableOn.mpr Φ_star.g_diff)
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := hx
      have hda_ψ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ_inf (invChart (invChart.symm w)) := by
        rw [invChart.right_inv (by simp)]
        exact mdifferentiableAt_iff_differentiableAt.mpr
          (hψ_inf_diff.differentiableAt (hUinf_open.mem_nhds hw))
      have hda_inv : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) invChart (invChart.symm w) :=
        mdifferentiableAt_atlas (Or.inr rfl) (invChart.map_target (by simp))
      exact (hda_ψ.comp _ hda_inv).mdifferentiableWithinAt
    · intro ζ hζ
      have hda_g : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Φ_star.g ζ :=
        mdifferentiableAt_iff_differentiableAt.mpr
          (Φ_star.g_diff.differentiableAt (isOpen_ball.mem_nhds hζ.1))
      have hpb := q.coeff_pullback (φ := invChart.symm ∘ Φ_star.g)
        (e := OpenPartialHomeomorph.refl ℂ) (d := invChart)
        (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) ζ) invChart_mem_maxAtlas
        (mem_univ ζ) (invChart.map_target (by simp))
        ((hmd_inv_symm _).comp ζ hda_g)
      have hcomp : ((invChart ∘ (invChart.symm ∘ Φ_star.g)) ∘
          (OpenPartialHomeomorph.refl ℂ).symm) = Φ_star.g := by
        ext z; simp
      rw [hcomp, OpenPartialHomeomorph.refl_apply, id_eq, comp_apply,
        invChart.right_inv (by simp)] at hpb
      rw [hpb, hq_invChart_eq (Φ_star.g ζ) ⟨⟨ζ, hζ.1, rfl⟩, hg_ne0 ζ hζ⟩]
      have hψ_val : ψ_inf (Φ_star.g ζ) = ζ := by
        simpa [e_inf, ψ_inf] using e_inf.left_inv (by simpa [e_inf] using hζ.1)
      have hψ_der : deriv ψ_inf (Φ_star.g ζ) = (deriv Φ_star.g ζ)⁻¹ :=
        deriv_symm_eq_inv' Φ_star.g_diff isOpen_ball Φ_star.g_inj hζ.1
      have hdg : deriv Φ_star.g ζ ≠ 0 :=
        TauCeti.deriv_ne_zero_of_injOn Φ_star.g_diff isOpen_ball Φ_star.g_inj hζ.1
      simp only [L_inf, hψ_val, hψ_der]
      field_simp [hdg, hζ.2, pi_ne_zero_C]
  · -- Finite pole `a : A`.
    have hUeq : U p = affineChart.symm '' U_fin a := by dsimp only [U, U_fin]; rw [ha]; rfl
    have hφeq : φ p = affineChart.symm ∘ Φ_star.φ a.1 := by dsimp only [φ]; rw [ha]; rfl
    have hψeq : ψ p = ψ_fin a ∘ affineChart := by
      dsimp only [ψ]; rw [ha]
      change (if h : a.1 ∈ A then ψ_fin ⟨a.1, h⟩ ∘ affineChart else fun _ ↦ 0) =
        ψ_fin a ∘ affineChart
      simp only [a.2, ↓reduceDIte]
    rw [hUeq, hφeq, hψeq, ha]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ζ hζ; exact ⟨Φ_star.φ a.1 ζ, ⟨ζ, hζ, rfl⟩, rfl⟩
    · rintro _ ⟨w, ⟨ζ, hζ, rfl⟩, rfl⟩
      simp only [comp_apply, OnePoint.affineChart_symm_apply, OnePoint.affineChart_coe]
      have h : ψ_fin a (Φ_star.φ a.1 ζ) = ζ := by
        simpa [e_fin, ψ_fin] using (e_fin a).left_inv (by simpa [e_fin] using hζ)
      rwa [h]
    · intro ζ hζ
      simp only [comp_apply, OnePoint.affineChart_symm_apply, OnePoint.affineChart_coe]
      simpa [e_fin, ψ_fin] using (e_fin a).left_inv (by simpa [e_fin] using hζ)
    · rintro _ ⟨w, hw, rfl⟩
      simp only [comp_apply, OnePoint.affineChart_symm_apply, OnePoint.affineChart_coe]
      have h := (e_fin a).right_inv (x := w) (by simpa [e_fin, U_fin] using hw)
      simpa [e_fin, ψ_fin] using congrArg affineChart.symm h
    · simp [Φ_star.φ_zero a.1 a.2]
    · exact hmd_aff_symm.comp_mdifferentiableOn
        (mdifferentiableOn_iff_differentiableOn.mpr (Φ_star.φ_diff a.1 a.2))
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := hx
      have hda_ψ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (ψ_fin a) (affineChart (affineChart.symm w)) := by
        rw [OnePoint.affineChart_symm_apply, OnePoint.affineChart_coe]
        exact mdifferentiableAt_iff_differentiableAt.mpr
          ((hψ_fin_diff a).differentiableAt ((hU_open a).mem_nhds hw))
      have hda_aff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) affineChart (affineChart.symm w) :=
        mdifferentiableAt_atlas (Or.inl rfl) (affineChart.map_target (by simp))
      exact (hda_ψ.comp _ hda_aff).mdifferentiableWithinAt
    · intro ζ hζ
      have hda_φ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Φ_star.φ a.1) ζ :=
        mdifferentiableAt_iff_differentiableAt.mpr
          ((Φ_star.φ_diff a.1 a.2).differentiableAt (isOpen_ball.mem_nhds hζ.1))
      have hpb := q.coeff_pullback (φ := affineChart.symm ∘ Φ_star.φ a.1)
        (e := OpenPartialHomeomorph.refl ℂ) (d := affineChart)
        (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) ζ) affineChart_mem_maxAtlas
        (mem_univ ζ) (affineChart.map_target (by simp))
        ((hmd_aff_symm _).comp ζ hda_φ)
      have hcomp : ((affineChart ∘ (affineChart.symm ∘ Φ_star.φ a.1)) ∘
          (OpenPartialHomeomorph.refl ℂ).symm) = Φ_star.φ a.1 := by
        ext z; simp
      rw [hcomp, OpenPartialHomeomorph.refl_apply, id_eq, comp_apply,
        OnePoint.affineChart_symm_apply, OnePoint.affineChart_coe] at hpb
      have hφ_mem : Φ_star.φ a.1 ζ ∈ U_fin a \ {a.1} := by
        refine ⟨⟨ζ, hζ.1, rfl⟩, fun h0' ↦ hζ.2 ?_⟩
        exact Φ_star.φ_inj a.1 a.2 hζ.1 (mem_ball_self one_pos)
          (h0'.trans (Φ_star.φ_zero a.1 a.2).symm)
      rw [hpb, hq_affine_notMem _ (hU_fin_sub a hφ_mem), hR_eq_qfin a _ hφ_mem]
      have hψ_val : ψ_fin a (Φ_star.φ a.1 ζ) = ζ := by
        simpa [e_fin, ψ_fin] using (e_fin a).left_inv (by simpa [e_fin] using hζ.1)
      have hψ_der : deriv (ψ_fin a) (Φ_star.φ a.1 ζ) = (deriv (Φ_star.φ a.1) ζ)⁻¹ :=
        deriv_symm_eq_inv' (Φ_star.φ_diff a.1 a.2) isOpen_ball (Φ_star.φ_inj a.1 a.2) hζ.1
      have hdφ : deriv (Φ_star.φ a.1) ζ ≠ 0 :=
        TauCeti.deriv_ne_zero_of_injOn (Φ_star.φ_diff a.1 a.2) isOpen_ball
          (Φ_star.φ_inj a.1 a.2) hζ.1
      simp only [q_fin, L_fin, hψ_val, hψ_der]
      field_simp [hdφ, hζ.2, pi_ne_zero_C]

end TauCeti.RiemannSurface

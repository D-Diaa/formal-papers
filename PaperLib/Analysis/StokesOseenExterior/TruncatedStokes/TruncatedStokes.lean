module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.TruncatedApriori
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.TraceLift
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.StokesL2Uniqueness

/-!
# Bounded Truncated-Domain Dirichlet Stokes Resolvent Regularity

This module completes the pure-proof under standard Lean axioms of Agmon--Douglis--Nirenberg and
Farwig--Sohr
$s$-uniform Dirichlet Stokes resolvent regularity and $L^{q_0} \to W^{2,q}$ elliptic bootstrap
on truncated connected exterior $C^{1,1}$ domains $\Omega_R = \Omega \cap B(0, R)$:

1. `truncated_stokes_regularity_bootstrap`: finite-step Sobolev + local model-solver regularity
   bootstrap lifting any zero-mean strong $L^{q_0}(\Omega_R)$ Dirichlet Stokes resolvent solution
   with $F \in L^q(\Omega_R)$ to $W^{2,q}(\Omega_R)^3 \cap W_0^{1,q}(\Omega_R)^3 \times
   W^{1,q}(\Omega_R)$.
2. `bounded_truncated_stokes_resolvent_regularity_core`: combines the high-frequency resolvent
   estimate (`TruncatedApriori`), low-frequency compactness-contradiction elimination using
   `TruncatedCompactness` and `StokesL2Uniqueness` (with Part B bootstrap for $q < 2$), and the
   $L^{q_0} \to W^{2,q}$ bootstrap into the exact target megatheorem statement.
-/

public section

noncomputable section

namespace TauCeti.PDE

open PaperLib.Analysis.StokesOseenExterior.TruncatedStokes
open PaperLib.Analysis.PDE
open _root_.MeasureTheory Metric Set Filter
open scoped ContDiff ENNReal NNReal Topology

section BootstrapHelpers

private lemma isFiniteMeasure_truncatedDomain_ts {Ω : Set Euclid3} {R : ℝ} :
    IsFiniteMeasure (volume.restrict (truncatedDomain Ω R)) :=
  isFiniteMeasure_restrict.mpr
    ((measure_mono (truncatedDomain_subset_ball Ω R)).trans_lt measure_ball_lt_top).ne

private lemma memLp_univ_of_vanish_ts {E : Type*} [NormedAddCommGroup E]
    {D : Set Euclid3} (hD : IsOpen D) {K : Set Euclid3} (hK_sub : K ⊆ D)
    {p : ℝ≥0∞} {f : Euclid3 → E}
    (hf : MemLp f p (volume.restrict D)) (hf0 : ∀ x, x ∉ K → f x = 0) :
    MemLp f p (volume : Measure Euclid3) := by
  have hind : D.indicator f = f := by
    ext x
    by_cases hx : x ∈ D
    · simp [hx]
    · rw [Set.indicator_of_notMem hx, hf0 x fun hK ↦ hx (hK_sub hK)]
  have hm := (memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).mpr hf
  rwa [hind] at hm

private lemma memLp_of_partition_sum_ts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set Euclid3} (hD : IsOpen D) {p : ℝ≥0∞} {N : ℕ}
    {η₀ : Euclid3 → ℝ} {η : Fin N → Euclid3 → ℝ}
    (hpart : ∀ x ∈ closure D, η₀ x + ∑ i : Fin N, η i x = 1) {f : Euclid3 → E}
    (h0 : MemLp (fun x ↦ (η₀ x : ℂ) • f x) p (volume.restrict D))
    (hi : ∀ i : Fin N, MemLp (fun x ↦ (η i x : ℂ) • f x) p (volume.restrict D)) :
    MemLp f p (volume.restrict D) := by
  have hsum : MemLp (fun x ↦ (η₀ x : ℂ) • f x + ∑ i : Fin N, (η i x : ℂ) • f x)
      p (volume.restrict D) := h0.add (memLp_finsetSum Finset.univ fun i _ ↦ hi i)
  exact hsum.ae_eq ((ae_restrict_mem hD.measurableSet).mono fun x hx ↦ by
    rw [← Finset.sum_smul, ← add_smul, ← Complex.ofReal_sum, ← Complex.ofReal_add,
      hpart x (subset_closure hx), Complex.ofReal_one, one_smul])

private lemma memLp_real_mul_bounded_ts {μ : Measure Euclid3} {p : ℝ≥0∞}
    {χ : Euclid3 → ℝ} {B : ℝ} (hχ_c : Continuous χ) (hbd : ∀ x, |χ x| ≤ B)
    {f : Euclid3 → ℂ} (hf : MemLp f p μ) :
    MemLp (fun x ↦ (χ x : ℂ) * f x) p μ :=
  (hf.norm.const_mul B).mono'
    ((Complex.ofRealCLM.continuous.comp hχ_c).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _))

private lemma memLp_locVec_and_locGrad_ts {D : Set Euclid3} {r : ℝ}
    {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn Set.univ η)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (hu : MemLp u (ENNReal.ofReal r) (volume.restrict D))
    (hDu : MemLp Du (ENNReal.ofReal r) (volume.restrict D)) :
    MemLp (locVec η u) (ENNReal.ofReal r) (volume.restrict D) ∧
    MemLp (locGrad η u Du) (ENNReal.ofReal r) (volume.restrict D) := by
  obtain ⟨B, _, hB0, hB1, _, _⟩ := smooth_lipschitz_bound hη
  refine ⟨memLp_piLp_iff.mpr fun j ↦
      memLp_real_mul_bounded_ts hη.2.1.continuous hB0 (memLp_piLp_iff.mp hu j),
    memLp_piLp_iff.mpr fun jk ↦
      (memLp_real_mul_bounded_ts hη.2.1.continuous hB0 (memLp_piLp_iff.mp hDu jk)).add
        (memLp_real_mul_bounded_ts (hη.partialDerivReal jk.2).2.1.continuous
          (hB1 jk.2) (memLp_piLp_iff.mp hu jk.1))⟩

private lemma sobolev_lift_vec_mat_pi_ts {Ω : Set Euclid3} {R p r : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hp : 1 < p) (hr : 1 < r) (hgap : p⁻¹ < r⁻¹ + 1 / 3)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    {pi : Euclid3 → ℂ} {Dpi : Euclid3 → Vec3C}
    (hhess : HasWeakSpatialHessVec (truncatedDomain Ω R) u Du D2u)
    (hpgrad : HasWeakGradScalarOn (truncatedDomain Ω R) pi Dpi)
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict (truncatedDomain Ω R)))
    (hDu : MemLp Du (ENNReal.ofReal p) (volume.restrict (truncatedDomain Ω R)))
    (hD2u : MemLp D2u (ENNReal.ofReal p) (volume.restrict (truncatedDomain Ω R)))
    (hpi : MemLp pi (ENNReal.ofReal p) (volume.restrict (truncatedDomain Ω R)))
    (hDpi : MemLp Dpi (ENNReal.ofReal p) (volume.restrict (truncatedDomain Ω R))) :
    let μ := volume.restrict (truncatedDomain Ω R)
    MemLp u (ENNReal.ofReal r) μ ∧ MemLp Du (ENNReal.ofReal r) μ ∧
      MemLp pi (ENNReal.ofReal r) μ := by
  intro μ
  obtain ⟨_, _, hsob⟩ :=
    exists_sobolev_embedding_truncatedDomain hΩ hR hcompl hp.le hr.le hgap
  have hu_r : MemLp u (ENNReal.ofReal r) μ := memLp_piLp_iff.mpr fun j ↦
    (hsob (fun x ↦ u x j) (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ Du x (j, k))
      (fun k ↦ hhess.1 j k) (memLp_piLp_iff.mp hu j)
      (memLp_piLp_iff.mpr fun k ↦ memLp_piLp_iff.mp hDu (j, k))).1
  have hDu_r : MemLp Du (ENNReal.ofReal r) μ := memLp_piLp_iff.mpr fun jk ↦
    (hsob (fun x ↦ Du x jk) (fun x ↦ WithLp.toLp 2 fun l : Fin 3 ↦ D2u x (jk.1, jk.2, l))
      (fun l ↦ (hhess.2 jk.1 jk.2 l).2) (memLp_piLp_iff.mp hDu jk)
      (memLp_piLp_iff.mpr fun l ↦ memLp_piLp_iff.mp hD2u (jk.1, jk.2, l))).1
  have hpi_r : MemLp pi (ENNReal.ofReal r) μ := (hsob pi Dpi hpgrad hpi hDpi).1
  exact ⟨hu_r, hDu_r, hpi_r⟩

private lemma isDirichletStokesResolventOn_real_smul {D : Set Euclid3} {R q s c : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hD_sub : D ⊆ ball 0 R) (hq : 1 ≤ q)
    {F u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    {pi : Euclid3 → ℂ} {Dpi : Euclid3 → Vec3C}
    (hsol : IsDirichletStokesResolventOn D q s F u Du D2u pi Dpi) :
    IsDirichletStokesResolventOn D q s ((c : ℂ) • F) ((c : ℂ) • u) ((c : ℂ) • Du)
      ((c : ℂ) • D2u) ((c : ℂ) • pi) ((c : ℂ) • Dpi) := by
  refine ⟨hsol.1.smul (c : ℂ), ?_, ?_, ?_⟩
  · have htr := hasZeroDirichletTraceOn_smul_smooth_of_subset_ball hD hR hD_sub hq
      (contDiff_const (c := c)) hsol.2.1
    refine htr.congr_ae (EventuallyEq.rfl) (Eventually.of_forall fun x ↦ ?_)
    ext jk
    simp
  · refine ⟨fun j k ↦ (hsol.2.2.1.1 j k).smul (c : ℂ), fun j k l ↦
      ⟨(hsol.2.2.1.2 j k l).1.smul (c : ℂ), (hsol.2.2.1.2 j k l).2.smul (c : ℂ)⟩⟩
  · exact fun k ↦ (hsol.2.2.2 k).smul (c : ℂ)

private lemma isZeroMeanOn_smul_ts {D : Set Euclid3} {c : ℂ} {pi : Euclid3 → ℂ}
    (hzm : IsZeroMeanOn D pi) : IsZeroMeanOn D (c • pi) :=
  ⟨hzm.1.const_mul c, by
    change ∫ x in D, c * pi x = 0
    rw [integral_const_mul, hzm.2, mul_zero]⟩

private lemma lpNorm_real_smul_eq_ts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {μ : Measure Euclid3} {p : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) (f : Euclid3 → E) :
    lpNorm ((c : ℂ) • f) p μ = c * lpNorm f p μ := by
  rw [lpNorm, lpNorm, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hc]

end BootstrapHelpers

section EllipticBootstrap

/-- Single-step elliptic regularity transfer on $\Omega_R$: for $1 < p \le r$ within the 3D
Sobolev exponent gap $p^{-1} < r^{-1} + 1/3$, any strong $L^p$ Dirichlet Stokes resolvent solution
with $F \in L^r(\Omega_R)$ lifts to $W^{2,r}(\Omega_R)^3 \cap W_0^{1,r}(\Omega_R)^3 \times
W^{1,r}(\Omega_R)$. -/
private lemma truncated_stokes_bootstrap_step {Ω : Set Euclid3} {R p r s : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hp : 1 < p) (hr : 1 < r) (hgap : p⁻¹ < r⁻¹ + 1 / 3)
    {F u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    {pi : Euclid3 → ℂ} {Dpi : Euclid3 → Vec3C}
    (hsol : IsDirichletStokesResolventOn (truncatedDomain Ω R) p s F u Du D2u pi Dpi)
    (hF_p : MemLp F (ENNReal.ofReal p) (volume.restrict (truncatedDomain Ω R)))
    (hF_r : MemLp F (ENNReal.ofReal r) (volume.restrict (truncatedDomain Ω R)))
    (hu_p : MemLp u (ENNReal.ofReal p) (volume.restrict (truncatedDomain Ω R)))
    (hDu_p : MemLp Du (ENNReal.ofReal p) (volume.restrict (truncatedDomain Ω R)))
    (hD2u_p : MemLp D2u (ENNReal.ofReal p) (volume.restrict (truncatedDomain Ω R)))
    (hpi_p : MemLp pi (ENNReal.ofReal p) (volume.restrict (truncatedDomain Ω R)))
    (hDpi_p : MemLp Dpi (ENNReal.ofReal p) (volume.restrict (truncatedDomain Ω R))) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    HasZeroDirichletTraceOn ΩR r u Du ∧
    MemLp u (ENNReal.ofReal r) μ ∧ MemLp Du (ENNReal.ofReal r) μ ∧
    MemLp D2u (ENNReal.ofReal r) μ ∧ MemLp pi (ENNReal.ofReal r) μ ∧
    MemLp Dpi (ENNReal.ofReal r) μ := by
  intro ΩR μ
  obtain ⟨r₀, M₀, hck⟩ := hasCkHolderBoundary_truncatedDomain hΩ hR hcompl
  have hΩR_open : IsOpen ΩR := hck.isOpen
  have hΩR_sub : ΩR ⊆ ball 0 R := truncatedDomain_subset_ball Ω R
  have hΩR_bdd : Bornology.IsBounded ΩR := isBounded_ball.subset hΩR_sub
  obtain ⟨hu_r, hDu_r, hpi_r⟩ :=
    sobolev_lift_vec_mat_pi_ts hΩ hR hcompl hp hr hgap hsol.2.2.1 hsol.2.2.2
      hu_p hDu_p hD2u_p hpi_p hDpi_p
  obtain ⟨_, _, hws_sol⟩ := exists_wholeSpace_stokes_resolvent hr
  obtain ⟨ε_res, _, hεres_pos, _, hbs_sol⟩ := exists_bentHalfSpace_stokes_resolvent hr
  obtain ⟨ε_cmp, hεcmp_pos, hbs_cmp⟩ := exists_bentHalfSpace_stokes_compat hp hr
  let ε_ch : ℝ := min (min ε_res ε_cmp) 1
  have hεch_pos : 0 < ε_ch := lt_min (lt_min hεres_pos hεcmp_pos) zero_lt_one
  have hεch_res : ε_ch ≤ ε_res := (min_le_left _ _).trans (min_le_left _ _)
  have hεch_cmp : ε_ch ≤ ε_cmp := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨N, z, Q, ρ, M_lip, ψ, η₀, η, hchart, ⟨hη₀, _⟩, hη_all, hpart⟩ :=
    exists_c11_partition_of_unity hck hΩR_bdd hεch_pos
  have hρ (i : Fin N) : 0 < ρ i := (hchart i).2.1
  have hM (i : Fin N) : 0 < M_lip i := (hchart i).2.2.1
  have hψ_cd (i : Fin N) : ContDiff ℝ 1 (ψ i) := (hchart i).2.2.2.2.2.1
  have hDψ_ε (i : Fin N) : ∀ y' : Euc2, ‖fderiv ℝ (ψ i) y'‖ ≤ ε_ch :=
    (hchart i).2.2.2.2.2.2.2.2.1
  have hDψ_1 (i : Fin N) : ∀ y' : Euc2, ‖fderiv ℝ (ψ i) y'‖ ≤ 1 := fun y' ↦
    (hDψ_ε i y').trans (min_le_right _ _)
  have hDψ_lip (i : Fin N) : ∀ a b : Euc2,
      ‖fderiv ℝ (ψ i) a - fderiv ℝ (ψ i) b‖ ≤ M_lip i * ‖a - b‖ :=
    (hchart i).2.2.2.2.2.2.2.2.2.1
  have hmatch (i : Fin N) := (hchart i).2.2.2.2.2.2.2.2.2.2
  have hη (i : Fin N) : IsSmoothCompactSupportedOn (ball (z i) (ρ i / 2)) (η i) := (hη_all i).1
  choose lam₀_res hlam_res_pos hbs_sol_i using fun i : Fin N ↦
    hbs_sol hεch_pos hεch_res (hM i)
  choose lam₀_cmp hlam_cmp_pos hbs_cmp_i using fun i : Fin N ↦
    hbs_cmp hεch_pos hεch_cmp (hM i)
  let lam₀ : ℝ := 1 + ∑ i : Fin N, max (lam₀_res i) (lam₀_cmp i)
  have hlam₀_pos : 0 < lam₀ := by
    have hnn : 0 ≤ ∑ i : Fin N, max (lam₀_res i) (lam₀_cmp i) :=
      Finset.sum_nonneg fun i _ ↦ le_max_of_le_left (hlam_res_pos i).le
    dsimp only [lam₀]; linarith
  have hlam_ge_res (i : Fin N) : lam₀_res i ≤ lam₀ := by
    have h1 : lam₀_res i ≤ max (lam₀_res i) (lam₀_cmp i) := le_max_left _ _
    have h2 : max (lam₀_res i) (lam₀_cmp i) ≤ ∑ j : Fin N, max (lam₀_res j) (lam₀_cmp j) :=
      Finset.single_le_sum (fun j _ ↦ le_max_of_le_left (hlam_res_pos j).le) (Finset.mem_univ i)
    dsimp only [lam₀]; linarith
  have hlam_ge_cmp (i : Fin N) : lam₀_cmp i ≤ lam₀ := by
    have h1 : lam₀_cmp i ≤ max (lam₀_res i) (lam₀_cmp i) := le_max_right _ _
    have h2 : max (lam₀_res i) (lam₀_cmp i) ≤ ∑ j : Fin N, max (lam₀_res j) (lam₀_cmp j) :=
      Finset.single_le_sum (fun j _ ↦ le_max_of_le_left (hlam_res_pos j).le) (Finset.mem_univ i)
    dsimp only [lam₀]; linarith
  let lam : ℂ := (lam₀ : ℂ) + Complex.I * (s : ℂ)
  have hlam_re : lam.re = lam₀ := by simp [lam]
  have hlam_pos : 0 < lam.re := by linarith
  have hpiece0 :
      MemLp (fun x ↦ (η₀ x : ℂ) • D2u x) (ENNReal.ofReal r) μ ∧
      MemLp (fun x ↦ (η₀ x : ℂ) • Dpi x) (ENNReal.ofReal r) μ ∧
      HasWeakSpatialGradVec ΩR (locVec η₀ u) (locGrad η₀ u Du) ∧
      HasZeroDirichletTraceOn ΩR r (locVec η₀ u) (locGrad η₀ u Du) := by
    have hη₀_u : IsSmoothCompactSupportedOn Set.univ η₀ := ⟨hη₀.1, hη₀.2.1, subset_univ _⟩
    obtain ⟨hhess0, hcurl0, hdivG0, hm_u0p, hm_Du0p, hm_D2u0p, hm_Dpi0p, hm_div0p, hm_divG0p,
      hm_rhs0p, _, _, _, _, _, _, _, hmom0, hdiv0, hsupp0, hint0⟩ :=
      interior_localized_stokes_wholeSpace (lam₀ := lam₀) hΩR_open hR hΩR_sub hp hη₀
        hsol hF_p hu_p hDu_p hD2u_p hpi_p hDpi_p
    obtain ⟨_, _, hd0_r⟩ := localized_data_bounds_on_domain (D := ΩR) hr hη₀_u
    obtain ⟨hm_rhsD_r, hm_divD_r, hm_divGD_r, _, _, _⟩ :=
      hd0_r lam₀ F u Du pi hF_r hu_r hDu_r hpi_r
    have hz0 (x : Euclid3) (hx : x ∉ tsupport η₀) :=
      loc_vanishes_outside_tsupport (lam₀ := lam₀) (F := F) (u := u) (Du := Du) (D2u := D2u)
        (pi := pi) (Dpi := Dpi) hx
    have hm_rhs0r : MemLp (locRhs η₀ lam₀ F u Du pi) (ENNReal.ofReal r) volume :=
      memLp_univ_of_vanish_ts hΩR_open hη₀.2.2 hm_rhsD_r fun x hx ↦ (hz0 x hx).2.2.2.2.2.2.2
    have hm_div0r : MemLp (locDiv η₀ u) (ENNReal.ofReal r) volume :=
      memLp_univ_of_vanish_ts hΩR_open hη₀.2.2 hm_divD_r fun x hx ↦ (hz0 x hx).2.2.2.2.2.1
    have hm_divG0r : MemLp (locDivGrad η₀ u Du) (ENNReal.ofReal r) volume :=
      memLp_univ_of_vanish_ts hΩR_open hη₀.2.2 hm_divGD_r fun x hx ↦ (hz0 x hx).2.2.2.2.2.2.1
    obtain ⟨_, _, hnp0_p⟩ := newtonDivPot_props_wholeSpace hp hR
    obtain ⟨_, _, hnp0_r⟩ := newtonDivPot_props_wholeSpace hr hR
    have hsupp_ball : ∀ x : Euclid3, x ∉ ball 0 R → locDiv η₀ u x = 0 := fun x hx ↦
      hsupp0 x fun hm ↦ hx (hΩR_sub (hη₀.2.2 hm))
    obtain ⟨hm_G0p, _, hdiv_G0⟩ := hnp0_p (locDiv η₀ u) hm_div0p hsupp_ball hint0
    obtain ⟨hm_G0r, _, _⟩ := hnp0_r (locDiv η₀ u) hm_div0r hsupp_ball hint0
    obtain ⟨vr, Dvr, D2vr, Dpr, hhess_r, hcurl_r, hm_vr, hm_Dvr, hm_D2vr, hm_Dpr, hmom_r, hdiv_r,
      _⟩ := hws_sol lam hlam_pos (locRhs η₀ lam₀ F u Du pi) (locDiv η₀ u)
        (locDivGrad η₀ u Du) (newtonDivPot (locDiv η₀ u)) hm_rhs0r hm_div0r hm_divG0r hm_G0r
        hdivG0 hdiv_G0
    obtain ⟨heu, heDu, heD2u, heDpi⟩ := wholeSpace_stokes_compat hp hr hlam_pos
      hm_rhs0p hm_rhs0r hm_div0p hm_divG0p hm_divG0r hm_G0p hm_G0r hdivG0 hdiv_G0
      hhess0 hhess_r hcurl0 hcurl_r hm_u0p hm_vr hm_Du0p hm_Dvr hm_D2u0p hm_D2vr hm_Dpi0p hm_Dpr
      hmom0 hmom_r hdiv0 hdiv_r
    obtain ⟨_, _, hm_D2u0, hm_Dpi0⟩ := loc_memLp_of_wholeSpace hη₀_u hu_r hDu_r hpi_r
      hm_vr hm_Dvr hm_D2vr hm_Dpr heu heDu heD2u heDpi
    have hgrad0_D : HasWeakSpatialGradVec ΩR (locVec η₀ u) (locGrad η₀ u Du) :=
      (localized_stokes_on_domain (lam₀ := lam₀) hΩR_open hR hΩR_sub hp hη₀_u
        hsol hF_p hu_p hDu_p hD2u_p hpi_p hDpi_p).1.1
    obtain ⟨hm_lu0, hm_lDu0⟩ := memLp_locVec_and_locGrad_ts hη₀_u hu_r hDu_r
    have htr0 := hasZeroDirichletTraceOn_of_tsupport_subset hΩR_open hR hΩR_sub hr hη₀
      hgrad0_D hm_lu0 hm_lDu0
    exact ⟨hm_D2u0, hm_Dpi0, hgrad0_D, htr0⟩
  have hpiece_i (i : Fin N) :
      MemLp (fun x ↦ (η i x : ℂ) • D2u x) (ENNReal.ofReal r) μ ∧
      MemLp (fun x ↦ (η i x : ℂ) • Dpi x) (ENNReal.ofReal r) μ ∧
      HasWeakSpatialGradVec ΩR (locVec (η i) u) (locGrad (η i) u Du) ∧
      HasZeroDirichletTraceOn ΩR r (locVec (η i) u) (locGrad (η i) u Du) := by
    have hηi_u : IsSmoothCompactSupportedOn Set.univ (η i) :=
      ⟨(hη i).1, (hη i).2.1, subset_univ _⟩
    let R_i : ℝ := ‖chartFinv (z i) (Q i) (ψ i) (z i)‖ + ρ i + 1
    have hR_i_pos : 0 < R_i := by
      have := norm_nonneg (chartFinv (z i) (Q i) (ψ i) (z i)); have := hρ i; dsimp only [R_i]
      linarith
    obtain ⟨hhess_D, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      localized_stokes_on_domain (lam₀ := lam₀) hΩR_open hR hΩR_sub hp hηi_u
        hsol hF_p hu_p hDu_p hD2u_p hpi_p hDpi_p
    obtain ⟨hhess_i, htr_ip, hcurl_i, hdivG_i, hm_vp, hm_Dvp, hm_D2vp, hm_Pp, hm_gp, hm_Dgp,
      hm_Fpp, hmom_i, hdiv_i, hsupp_i, hint_i⟩ :=
      boundary_chart_stokes_pullback (lam₀ := lam₀) hΩR_open hR hΩR_sub hp (hρ i) (hM i)
        (hψ_cd i) (hDψ_1 i) (hDψ_lip i) (hmatch i) (hη i) hsol hF_p hu_p hDu_p hD2u_p hpi_p hDpi_p
    obtain ⟨_, _, hdb_r⟩ :=
      boundary_chart_data_bounds hΩR_open hr (hρ i) (hψ_cd i) (hDψ_1 i) (hmatch i) (hη i)
    obtain ⟨hm_Fpr, hm_gr, hm_Dgr, _, _, _, _⟩ := hdb_r lam₀ F u Du pi hF_r hu_r hDu_r hpi_r
    obtain ⟨_, _, hnp_p⟩ := newtonDivPot_evenExtHs_props hp hR_i_pos
    obtain ⟨_, _, hnp_r⟩ := newtonDivPot_evenExtHs_props hr hR_i_pos
    set g := fun y ↦ locDiv (η i) u (chartF (z i) (Q i) (ψ i) y)
    obtain ⟨hm_Gp, _, hdiv_G⟩ := hnp_p g hm_gp (fun y _ hy ↦ hsupp_i y hy) hint_i
    obtain ⟨hm_Gr, _, _⟩ := hnp_r g hm_gr (fun y _ hy ↦ hsupp_i y hy) hint_i
    obtain ⟨vr, Dvr, D2vr, Pr, hhess_r, htr_r, hcurl_r, hm_vr, hm_Dvr, hm_D2vr, hm_Pr, hmom_r,
      hdiv_r, _⟩ := hbs_sol_i i lam (by rw [hlam_re]; exact hlam_ge_res i) (hDψ_ε i) (hDψ_lip i)
        (chartPullVec (z i) (Q i) (ψ i) (locRhs (η i) lam₀ F u Du pi)) g
        (chartPullCov (z i) (Q i) (ψ i) (locDivGrad (η i) u Du)) (newtonDivPot (evenExtHs g))
        hm_Fpr hm_gr hm_Dgr hm_Gr hdivG_i hdiv_G
    obtain ⟨heu, heDu, heD2u, heP⟩ :=
      hbs_cmp_i i lam (by rw [hlam_re]; exact hlam_ge_cmp i) (hDψ_ε i) (hDψ_lip i)
        (chartPullVec (z i) (Q i) (ψ i) (locRhs (η i) lam₀ F u Du pi))
        (chartPullVec (z i) (Q i) (ψ i) (locVec (η i) u)) vr
        (chartPullGrad (z i) (Q i) (ψ i) (locGrad (η i) u Du)) Dvr
        (chartPullHess (z i) (Q i) (ψ i) (locGrad (η i) u Du) (locHess (η i) u Du D2u)) D2vr
        (chartPullCov (z i) (Q i) (ψ i) (locPresGrad (η i) pi Dpi)) Pr
        g (chartPullCov (z i) (Q i) (ψ i) (locDivGrad (η i) u Du)) (newtonDivPot (evenExtHs g))
        hm_Fpp hm_Fpr hm_gp hm_gr hm_Dgp hm_Dgr hm_Gp hm_Gr hdivG_i hdiv_G
        hhess_i hhess_r htr_ip htr_r hcurl_i hcurl_r
        hm_vp hm_vr hm_Dvp hm_Dvr hm_D2vp hm_D2vr hm_Pp hm_Pr hmom_i hmom_r hdiv_i hdiv_r
    obtain ⟨_, _, hm_D2ui, hm_Dpii⟩ :=
      boundary_chart_lift_memLp hΩR_open (hρ i) (hM i) (hψ_cd i) (hDψ_1 i) (hDψ_lip i)
        (hmatch i) (hη i) hu_r hDu_r hpi_r hm_vr hm_Dvr hm_D2vr hm_Pr heu heDu heD2u heP
    obtain ⟨hm_lui, hm_lDui⟩ := memLp_locVec_and_locGrad_ts hηi_u hu_r hDu_r
    have htr_pull : HasZeroDirichletTraceOn halfSpace3 r
        (chartPullVec (z i) (Q i) (ψ i) (locVec (η i) u))
        (chartPullGrad (z i) (Q i) (ψ i) (locGrad (η i) u Du)) :=
      htr_r.congr_ae heu.symm heDu.symm
    have htr_loc := hasZeroDirichletTraceOn_of_chartPull_zeroTrace hΩR_open hR hΩR_sub hr
      (hρ i) (hψ_cd i) (hDψ_1 i) (hmatch i) (hη i) hhess_D.1 hm_lui hm_lDui htr_pull
    exact ⟨hm_D2ui, hm_Dpii, hhess_D.1, htr_loc⟩
  have hD2u_r : MemLp D2u (ENNReal.ofReal r) μ :=
    memLp_of_partition_sum_ts hΩR_open hpart hpiece0.1 fun i ↦ (hpiece_i i).1
  have hDpi_r : MemLp Dpi (ENNReal.ofReal r) μ :=
    memLp_of_partition_sum_ts hΩR_open hpart hpiece0.2.1 fun i ↦ (hpiece_i i).2.1
  have htr_r : HasZeroDirichletTraceOn ΩR r u Du :=
    hasZeroDirichletTraceOn_of_partition hΩR_open hR hΩR_sub hr hη₀.2.1 (fun i ↦ (hη i).2.1)
      (fun x hx ↦ hpart x (subset_closure hx)) hsol.2.2.1.1 hu_r hDu_r
      hpiece0.2.2.1 (fun i ↦ (hpiece_i i).2.2.1) hpiece0.2.2.2 (fun i ↦ (hpiece_i i).2.2.2)
  exact ⟨htr_r, hu_r, hDu_r, hD2u_r, hpi_r, hDpi_r⟩

/-- **Full $L^{q_0} \to W^{2,q}$ elliptic regularity bootstrap on $\Omega_R$** (Part B of
`bounded_truncated_stokes_resolvent_regularity`): lifts any zero-mean strong $L^{q_0}$ Dirichlet
Stokes resolvent solution with $F \in L^q(\Omega_R)$ to $W^{2,q}(\Omega_R)^3 \cap
W_0^{1,q}(\Omega_R)^3 \times W^{1,q}(\Omega_R)$ in at most four Sobolev-exponent steps. -/
theorem truncated_stokes_regularity_bootstrap {Ω : Set Euclid3} {R q q₀ s : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hq : 1 < q) (hq₀ : 1 < q₀)
    {F u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    {pi : Euclid3 → ℂ} {Dpi : Euclid3 → Vec3C}
    (hsol : IsDirichletStokesResolventOn (truncatedDomain Ω R) q₀ s F u Du D2u pi Dpi)
    (hzm : IsZeroMeanOn (truncatedDomain Ω R) pi)
    (hu₀ : MemLp u (ENNReal.ofReal q₀) (volume.restrict (truncatedDomain Ω R)))
    (hD2u₀ : MemLp D2u (ENNReal.ofReal q₀) (volume.restrict (truncatedDomain Ω R)))
    (hDpi₀ : MemLp Dpi (ENNReal.ofReal q₀) (volume.restrict (truncatedDomain Ω R)))
    (hF_q : MemLp F (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R))) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    HasZeroDirichletTraceOn ΩR q u Du ∧
    MemLp u (ENNReal.ofReal q) μ ∧ MemLp Du (ENNReal.ofReal q) μ ∧
    MemLp D2u (ENNReal.ofReal q) μ ∧ MemLp pi (ENNReal.ofReal q) μ ∧
    MemLp Dpi (ENNReal.ofReal q) μ := by
  intro ΩR μ
  have hΩR_open : IsOpen ΩR := isOpen_truncatedDomain hΩ.isOpen R
  have hΩR_sub : ΩR ⊆ ball 0 R := truncatedDomain_subset_ball Ω R
  have : IsFiniteMeasure μ := isFiniteMeasure_truncatedDomain_ts
  have hDu₀ : MemLp Du (ENNReal.ofReal q₀) μ :=
    (hasZeroDirichletTraceOn_approx_on_bounded hΩR_open hR hΩR_sub hsol.2.1).2.1
  have hpi₀ : MemLp pi (ENNReal.ofReal q₀) μ :=
    memLp_of_hasWeakGradScalarOn_integrable_truncatedDomain hΩ hR hcompl hq₀.le
      hsol.2.2.2 hzm.1 hDpi₀
  by_cases hle : q ≤ q₀
  · have hof : ENNReal.ofReal q ≤ ENNReal.ofReal q₀ := ENNReal.ofReal_le_ofReal hle
    exact ⟨hasZeroDirichletTraceOn_mono_exponent_of_subset_ball hΩR_open hR hΩR_sub hq.le hle
        hsol.2.1,
      hu₀.mono_exponent hof, hDu₀.mono_exponent hof, hD2u₀.mono_exponent hof,
      hpi₀.mono_exponent hof, hDpi₀.mono_exponent hof⟩
  · push Not at hle
    let next (p : ℝ) : ℝ := (max q⁻¹ (p⁻¹ - 1 / 4))⁻¹
    have hstep {p : ℝ} (hp1 : 1 < p) (hpq : p ≤ q)
        (htr : HasZeroDirichletTraceOn ΩR p u Du)
        (hu_p : MemLp u (ENNReal.ofReal p) μ) (hDu_p : MemLp Du (ENNReal.ofReal p) μ)
        (hD2u_p : MemLp D2u (ENNReal.ofReal p) μ) (hpi_p : MemLp pi (ENNReal.ofReal p) μ)
        (hDpi_p : MemLp Dpi (ENNReal.ofReal p) μ) :
        1 < next p ∧ next p ≤ q ∧
        HasZeroDirichletTraceOn ΩR (next p) u Du ∧
        MemLp u (ENNReal.ofReal (next p)) μ ∧ MemLp Du (ENNReal.ofReal (next p)) μ ∧
        MemLp D2u (ENNReal.ofReal (next p)) μ ∧ MemLp pi (ENNReal.ofReal (next p)) μ ∧
        MemLp Dpi (ENNReal.ofReal (next p)) μ := by
      have hq_pos : 0 < q := by linarith
      have hp_pos : 0 < p := by linarith
      have hqi_pos : 0 < q⁻¹ := inv_pos.mpr hq_pos
      have hm_pos : 0 < max q⁻¹ (p⁻¹ - 1 / 4) := lt_max_of_lt_left hqi_pos
      have hqi_le_pi : q⁻¹ ≤ p⁻¹ := (inv_le_inv₀ hq_pos hp_pos).mpr hpq
      have hpi_lt1 : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
      have hm_lt1 : max q⁻¹ (p⁻¹ - 1 / 4) < 1 := max_lt (inv_lt_one_of_one_lt₀ hq) (by linarith)
      have hn1 : 1 < next p := one_lt_inv₀ hm_pos |>.mpr hm_lt1
      have hnq : next p ≤ q := by
        rw [show next p = (max q⁻¹ (p⁻¹ - 1 / 4))⁻¹ from rfl,
          inv_le_comm₀ hm_pos hq_pos]
        exact le_max_left _ _
      have hgap : p⁻¹ < (next p)⁻¹ + 1 / 3 := by
        rw [show (next p)⁻¹ = max q⁻¹ (p⁻¹ - 1 / 4) from inv_inv _]
        have : p⁻¹ - 1 / 4 ≤ max q⁻¹ (p⁻¹ - 1 / 4) := le_max_right _ _
        linarith
      have hFp : MemLp F (ENNReal.ofReal p) μ := hF_q.mono_exponent (ENNReal.ofReal_le_ofReal hpq)
      have hFn : MemLp F (ENNReal.ofReal (next p)) μ :=
        hF_q.mono_exponent (ENNReal.ofReal_le_ofReal hnq)
      have hres := truncated_stokes_bootstrap_step hΩ hR hcompl hp1 hn1 hgap
        ⟨hsol.1, htr, hsol.2.2.1, hsol.2.2.2⟩ hFp hFn hu_p hDu_p hD2u_p hpi_p hDpi_p
      exact ⟨hn1, hnq, hres⟩
    obtain ⟨h1_1, h1_q, htr1, hu1, hDu1, hD2u1, hpi1, hDpi1⟩ :=
      hstep hq₀ hle.le hsol.2.1 hu₀ hDu₀ hD2u₀ hpi₀ hDpi₀
    obtain ⟨h2_1, h2_q, htr2, hu2, hDu2, hD2u2, hpi2, hDpi2⟩ :=
      hstep h1_1 h1_q htr1 hu1 hDu1 hD2u1 hpi1 hDpi1
    obtain ⟨h3_1, h3_q, htr3, hu3, hDu3, hD2u3, hpi3, hDpi3⟩ :=
      hstep h2_1 h2_q htr2 hu2 hDu2 hD2u2 hpi2 hDpi2
    obtain ⟨_, _, htr4, hu4, hDu4, hD2u4, hpi4, hDpi4⟩ :=
      hstep h3_1 h3_q htr3 hu3 hDu3 hD2u3 hpi3 hDpi3
    have h4_eq : next (next (next (next q₀))) = q := by
      have hinv (x : ℝ) : (next x)⁻¹ = max q⁻¹ (x⁻¹ - 1 / 4) := inv_inv _
      have hqi_pos : 0 < q⁻¹ := inv_pos.mpr (by linarith)
      have hq₀i_lt1 : q₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq₀
      have h4i : (next (next (next (next q₀))))⁻¹ = q⁻¹ := by
        rw [hinv, hinv, hinv, hinv]
        apply le_antisymm _ (le_max_left _ _)
        apply max_le le_rfl
        have h3_le : max q⁻¹ (max q⁻¹ (max q⁻¹ (q₀⁻¹ - 1 / 4) - 1 / 4) - 1 / 4) - 1 / 4 ≤ q⁻¹ := by
          apply sub_le_iff_le_add.mpr
          apply max_le (by linarith)
          apply sub_le_iff_le_add.mpr
          apply max_le (by linarith)
          apply sub_le_iff_le_add.mpr
          apply max_le (by linarith)
          linarith
        exact h3_le
      calc next (next (next (next q₀))) = ((next (next (next (next q₀))))⁻¹)⁻¹ := (inv_inv _).symm
        _ = (q⁻¹)⁻¹ := by rw [h4i]
        _ = q := inv_inv q
    rw [h4_eq] at htr4 hu4 hDu4 hD2u4 hpi4 hDpi4
    exact ⟨htr4, hu4, hDu4, hD2u4, hpi4, hDpi4⟩

end EllipticBootstrap

section MainTruncatedStokes

/-- **Bounded Truncated-Domain Dirichlet Stokes Resolvent Regularity**: core pure-proof in Lean with
standard axioms of
`TauCeti.PDE.bounded_truncated_stokes_resolvent_regularity` combining high-frequency absorption,
low-frequency compactness-contradiction elimination (with Part B bootstrap to $L^2$ for $q < 2$),
and the $L^{q_0} \to W^{2,q}$ elliptic regularity bootstrap. -/
theorem bounded_truncated_stokes_resolvent_regularity_core
    {Ω : Set Euclid3} {R q : ℝ} (hΩ : IsExteriorCkHolderDomain 1 1 Ω)
    (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 < q) :
    let ΩR := truncatedDomain Ω R
    ∃ C_ADN : ℝ, 0 < C_ADN ∧
      (∀ (s : ℝ) (F u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C)
          (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C),
        IsDirichletStokesResolventOn ΩR q s F u Du D2u pi Dpi →
        IsZeroMeanOn ΩR pi →
        MemLp F (ENNReal.ofReal q) (volume.restrict ΩR) →
        MemLp u (ENNReal.ofReal q) (volume.restrict ΩR) →
        MemLp Du (ENNReal.ofReal q) (volume.restrict ΩR) →
        MemLp D2u (ENNReal.ofReal q) (volume.restrict ΩR) →
        MemLp pi (ENNReal.ofReal q) (volume.restrict ΩR) →
        MemLp Dpi (ENNReal.ofReal q) (volume.restrict ΩR) →
        |s| * lpNorm u (ENNReal.ofReal q) (volume.restrict ΩR) +
          lpNorm u (ENNReal.ofReal q) (volume.restrict ΩR) +
          lpNorm Du (ENNReal.ofReal q) (volume.restrict ΩR) +
          lpNorm D2u (ENNReal.ofReal q) (volume.restrict ΩR) +
          lpNorm pi (ENNReal.ofReal q) (volume.restrict ΩR) +
          lpNorm Dpi (ENNReal.ofReal q) (volume.restrict ΩR) ≤
          C_ADN * lpNorm F (ENNReal.ofReal q) (volume.restrict ΩR)) ∧
      (∀ (q₀ s : ℝ) (F u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C)
          (D2u : Euclid3 → Hess3C) (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C),
        1 < q₀ →
        IsDirichletStokesResolventOn ΩR q₀ s F u Du D2u pi Dpi →
        IsZeroMeanOn ΩR pi →
        MemLp u (ENNReal.ofReal q₀) (volume.restrict ΩR) →
        MemLp D2u (ENNReal.ofReal q₀) (volume.restrict ΩR) →
        MemLp Dpi (ENNReal.ofReal q₀) (volume.restrict ΩR) →
        MemLp F (ENNReal.ofReal q) (volume.restrict ΩR) →
        HasZeroDirichletTraceOn ΩR q u Du ∧
        MemLp u (ENNReal.ofReal q) (volume.restrict ΩR) ∧
        MemLp Du (ENNReal.ofReal q) (volume.restrict ΩR) ∧
        MemLp D2u (ENNReal.ofReal q) (volume.restrict ΩR) ∧
        MemLp pi (ENNReal.ofReal q) (volume.restrict ΩR) ∧
        MemLp Dpi (ENNReal.ofReal q) (volume.restrict ΩR)) := by
  intro ΩR
  set μ := volume.restrict ΩR
  set p := ENNReal.ofReal q
  have hΩR_open : IsOpen ΩR := isOpen_truncatedDomain hΩ.isOpen R
  have hΩR_sub : ΩR ⊆ ball 0 R := truncatedDomain_subset_ball Ω R
  obtain ⟨C_low, hClow_pos, hlow⟩ := exists_truncated_stokes_apriori_lower hΩ hR hcompl hq
  obtain ⟨s₀, C_hi, hs₀_pos, hChi_pos, hhi⟩ :=
    exists_truncated_stokes_apriori_highFreq hΩ hR hcompl hq
  have hlo_exists : ∃ C_lo : ℝ, 0 < C_lo ∧ ∀ (s : ℝ), |s| ≤ s₀ →
      ∀ (F u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C)
        (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C),
        IsDirichletStokesResolventOn ΩR q s F u Du D2u pi Dpi →
        IsZeroMeanOn ΩR pi →
        MemLp F p μ → MemLp u p μ → MemLp Du p μ → MemLp D2u p μ → MemLp pi p μ → MemLp Dpi p μ →
        |s| * lpNorm u p μ + lpNorm u p μ + lpNorm Du p μ + lpNorm D2u p μ +
          lpNorm pi p μ + lpNorm Dpi p μ ≤ C_lo * lpNorm F p μ := by
    by_contra hno
    push Not at hno
    have hseq (n : ℕ) : ∃ (s : ℝ) (F u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C)
        (D2u : Euclid3 → Hess3C) (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C),
        |s| ≤ s₀ ∧
        IsDirichletStokesResolventOn ΩR q s F u Du D2u pi Dpi ∧
        IsZeroMeanOn ΩR pi ∧
        MemLp F p μ ∧ MemLp u p μ ∧ MemLp Du p μ ∧ MemLp D2u p μ ∧ MemLp pi p μ ∧ MemLp Dpi p μ ∧
        |s| * lpNorm u p μ + lpNorm u p μ + lpNorm Du p μ + lpNorm D2u p μ +
          lpNorm pi p μ + lpNorm Dpi p μ = 1 ∧
        lpNorm F p μ < ((n : ℝ) + 1)⁻¹ := by
      obtain ⟨s, hs, F, u, Du, D2u, pi, Dpi, hsol, hzm, hF, hu, hDu, hD2u, hpi, hDpi, hgt⟩ :=
        hno ((n : ℝ) + 1) (by positivity)
      set N_n : ℝ := |s| * lpNorm u p μ + lpNorm u p μ + lpNorm Du p μ + lpNorm D2u p μ +
        lpNorm pi p μ + lpNorm Dpi p μ
      have hN_pos : 0 < N_n := lt_of_le_of_lt (mul_nonneg (by positivity) ENNReal.toReal_nonneg) hgt
      set c : ℝ := N_n⁻¹
      have hc_pos : 0 < c := inv_pos.mpr hN_pos
      refine ⟨s, (c : ℂ) • F, (c : ℂ) • u, (c : ℂ) • Du, (c : ℂ) • D2u, (c : ℂ) • pi,
        (c : ℂ) • Dpi, hs,
        isDirichletStokesResolventOn_real_smul hΩR_open hR hΩR_sub hq.le hsol,
        isZeroMeanOn_smul_ts hzm, hF.const_smul _, hu.const_smul _, hDu.const_smul _,
        hD2u.const_smul _, hpi.const_smul _, hDpi.const_smul _, ?_, ?_⟩
      · simp_rw [lpNorm_real_smul_eq_ts hc_pos.le]
        have hfac : |s| * (c * lpNorm u p μ) + c * lpNorm u p μ + c * lpNorm Du p μ +
            c * lpNorm D2u p μ + c * lpNorm pi p μ + c * lpNorm Dpi p μ = c * N_n := by
          dsimp only [N_n]; ring
        rw [hfac, inv_mul_cancel₀ hN_pos.ne']
      · rw [lpNorm_real_smul_eq_ts hc_pos.le]
        have h1 : lpNorm F p μ < ((n : ℝ) + 1)⁻¹ * N_n := by
          rw [lt_inv_mul_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; exact hgt
        calc c * lpNorm F p μ < c * (((n : ℝ) + 1)⁻¹ * N_n) :=
              mul_lt_mul_of_pos_left h1 hc_pos
          _ = ((n : ℝ) + 1)⁻¹ * (c * N_n) := by ring
          _ = ((n : ℝ) + 1)⁻¹ := by rw [inv_mul_cancel₀ hN_pos.ne', mul_one]
    choose sn Fn un Dun D2un pin Dpin hsn hsoln hzmn hFn hun hDun hD2un hpin hDpin hnorm1 hFlt
      using hseq
    obtain ⟨s_inf, _, ψ, hψ_mono, hs_tend⟩ :=
      isCompact_Icc.tendsto_subseq (x := sn) fun n ↦ abs_le.mp (hsn n)
    have hF_tend : Tendsto (fun k ↦ lpNorm (fun x ↦ Fn (ψ k) x - (0 : Euclid3 → Vec3C) x) p μ)
        atTop (𝓝 0) := by
      have hinv_tend : Tendsto (fun k : ℕ ↦ ((ψ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
          tendsto_natCast_atTop_atTop)).comp hψ_mono.tendsto_atTop
      refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ ?_) hinv_tend
      simpa only [Pi.zero_apply, sub_zero] using (hFlt (ψ k)).le
    have hbd_sub (k : ℕ) :
        lpNorm (un (ψ k)) p μ + lpNorm (Dun (ψ k)) p μ + lpNorm (D2un (ψ k)) p μ +
          lpNorm (pin (ψ k)) p μ + lpNorm (Dpin (ψ k)) p μ ≤ 1 := by
      have hnn : 0 ≤ |sn (ψ k)| * lpNorm (un (ψ k)) p μ :=
        mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
      linarith [hnorm1 (ψ k)]
    obtain ⟨u_inf, Du_inf, D2u_inf, pi_inf, Dpi_inf, φ, hφ_mono, hsol_inf, hzm_inf,
      hu_inf, hDu_inf, hD2u_inf, hpi_inf, hDpi_inf, hu_lim, _, _⟩ :=
      weak_limit_isDirichletStokesResolventOn hΩ hR hcompl hq hs_tend (F₀ := 0) MemLp.zero
        (fun k ↦ hsoln (ψ k)) (fun k ↦ hzmn (ψ k)) (fun k ↦ hFn (ψ k)) (fun k ↦ hun (ψ k))
        (fun k ↦ hDun (ψ k)) (fun k ↦ hD2un (ψ k)) (fun k ↦ hpin (ψ k)) (fun k ↦ hDpin (ψ k))
        hF_tend hbd_sub
    have hu_inf_zero : u_inf =ᵐ[μ] 0 := by
      by_cases hq2 : 2 ≤ q
      · exact (ae_eq_zero_of_isDirichletStokesResolventOn_of_ge_two hΩ hR hcompl hq2
          hsol_inf hzm_inf hu_inf hDu_inf hD2u_inf hpi_inf hDpi_inf).1
      · have hF0_2 : MemLp (0 : Euclid3 → Vec3C) (ENNReal.ofReal 2) μ := MemLp.zero
        obtain ⟨htr2, hu2, hDu2, hD2u2, hpi2, hDpi2⟩ :=
          truncated_stokes_regularity_bootstrap hΩ hR hcompl (by norm_num : (1 : ℝ) < 2) hq
            hsol_inf hzm_inf hu_inf hD2u_inf hDpi_inf hF0_2
        exact (ae_eq_zero_of_isDirichletStokesResolventOn_L2 hΩ hR hcompl
          ⟨hsol_inf.1, htr2, hsol_inf.2.2.1, hsol_inf.2.2.2⟩ hzm_inf
          hu2 hDu2 hD2u2 hpi2 hDpi2).1
    have hu_sub_tend : Tendsto (fun k ↦ lpNorm (un (ψ (φ k))) p μ) atTop (𝓝 0) := by
      refine hu_lim.congr fun k ↦ ?_
      simp only [lpNorm]
      refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
      filter_upwards [hu_inf_zero] with x hx
      simp [hx]
    have hF_sub_tend : Tendsto (fun k ↦ lpNorm (Fn (ψ (φ k))) p μ) atTop (𝓝 0) := by
      have h1 := hF_tend.comp hφ_mono.tendsto_atTop
      exact h1.congr fun k ↦ by simp
    have hrhs_tend : Tendsto (fun k ↦
        C_low * (lpNorm (Fn (ψ (φ k))) p μ + lpNorm (un (ψ (φ k))) p μ)) atTop (𝓝 0) := by
      simpa using (hF_sub_tend.add hu_sub_tend).const_mul C_low
    have hle1 (k : ℕ) :
        1 ≤ C_low * (lpNorm (Fn (ψ (φ k))) p μ + lpNorm (un (ψ (φ k))) p μ) := by
      rw [← hnorm1 (ψ (φ k))]
      exact hlow (sn (ψ (φ k))) (Fn (ψ (φ k))) (un (ψ (φ k))) (Dun (ψ (φ k)))
        (D2un (ψ (φ k))) (pin (ψ (φ k))) (Dpin (ψ (φ k)))
        (hsoln (ψ (φ k))) (hzmn (ψ (φ k))) (hFn (ψ (φ k))) (hun (ψ (φ k)))
        (hDun (ψ (φ k))) (hD2un (ψ (φ k))) (hpin (ψ (φ k))) (hDpin (ψ (φ k)))
    have h1_le_0 : (1 : ℝ) ≤ 0 := ge_of_tendsto hrhs_tend (Eventually.of_forall hle1)
    linarith
  obtain ⟨C_lo, hClo_pos, hlo⟩ := hlo_exists
  refine ⟨max C_hi C_lo, lt_max_of_lt_left hChi_pos,
    fun s F u Du D2u pi Dpi hsol hzm hF hu hDu hD2u hpi hDpi ↦ ?_,
    fun q₀ s F u Du D2u pi Dpi hq₀ hsol hzm hu₀ hD2u₀ hDpi₀ hF_q ↦
      truncated_stokes_regularity_bootstrap hΩ hR hcompl hq hq₀ hsol hzm hu₀ hD2u₀ hDpi₀ hF_q⟩
  by_cases hs : s₀ ≤ |s|
  · exact (hhi s hs F u Du D2u pi Dpi hsol hzm hF hu hDu hD2u hpi hDpi).trans
      (mul_le_mul_of_nonneg_right (le_max_left C_hi C_lo) ENNReal.toReal_nonneg)
  · exact (hlo s (le_of_not_ge hs) F u Du D2u pi Dpi hsol hzm hF hu hDu hD2u hpi hDpi).trans
      (mul_le_mul_of_nonneg_right (le_max_right C_hi C_lo) ENNReal.toReal_nonneg)

end MainTruncatedStokes

end TauCeti.PDE

end

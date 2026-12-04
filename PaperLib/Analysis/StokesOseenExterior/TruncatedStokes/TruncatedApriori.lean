module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.ChartStokes
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.DualStokes
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.TruncatedNeumann
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.TruncatedCompactness
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.WholeSpaceStokes
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.BentStokes
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.RotatedChart

/-!
# Truncated-Domain Dirichlet Stokes Resolvent A Priori Estimates

This module combines the whole-space Stokes resolvent estimate (`WholeSpaceStokes`), the bent
half-space Stokes resolvent estimate (`BentStokes`), the interior and boundary-chart localizations
(`InteriorStokes`, `ChartStokes`), the dual divergence-potential bounds (`DualStokes`), the
truncated-domain Neumann pressure estimate (`TruncatedNeumann`), and $W^{2,q}$ gradient
interpolation (`TruncatedCompactness`) to establish:

1. `exists_truncated_stokes_apriori_lower`: the full $s$-uniform lower-order a priori estimate
   $$|s|\|u\|_q + \|u\|_q + \|Du\|_q + \|D^2 u\|_q + \|\pi\|_q + \|D\pi\|_q
     \le C (\|F\|_q + \|u\|_q)$$
   for zero-mean Dirichlet Stokes resolvent solutions on $\Omega_R$.
2. `exists_truncated_stokes_apriori_highFreq`: the pure high-frequency resolvent bound
   $$|s|\|u\|_q + \|u\|_q + \|Du\|_q + \|D^2 u\|_q + \|\pi\|_q + \|D\pi\|_q
     \le C \|F\|_q \quad (|s| \ge s_0).$$
-/

public section

noncomputable section

namespace TauCeti.PDE

open PaperLib.Analysis.StokesOseenExterior.TruncatedStokes
open PaperLib.Analysis.PDE
open _root_.MeasureTheory Metric Set Filter
open scoped ContDiff ENNReal NNReal Topology

section AprioriHelpers

private lemma memLp_real_smul_ap {α : Type*} [NormedAddCommGroup α] [NormedSpace ℂ α]
    {μ : Measure Euclid3} {q : ℝ} {χ : Euclid3 → ℝ} (hχ : Continuous χ)
    (hbd : ∀ x, |χ x| ≤ 1) {f : Euclid3 → α} (hf : MemLp f (ENNReal.ofReal q) μ) :
    MemLp (fun x ↦ (χ x : ℂ) • f x) (ENNReal.ofReal q) μ :=
  hf.norm.mono' ((Complex.ofRealCLM.continuous.comp hχ).aestronglyMeasurable.smul
    hf.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hbd x))

private lemma lpNorm_add_le_ap {α : Type*} [NormedAddCommGroup α] {μ : Measure Euclid3} {q : ℝ}
    (hq : 1 < q) {f g : Euclid3 → α} (hf : MemLp f (ENNReal.ofReal q) μ)
    (hg : MemLp g (ENNReal.ofReal q) μ) :
    lpNorm (fun x ↦ f x + g x) (ENNReal.ofReal q) μ ≤
      lpNorm f (ENNReal.ofReal q) μ + lpNorm g (ENNReal.ofReal q) μ := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm,
    ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (f := f) (g := g) hp1)

private lemma lpNorm_finset_sum_le_ap {ι α : Type*} [NormedAddCommGroup α] {μ : Measure Euclid3}
    {q : ℝ} (hq : 1 < q) (s : Finset ι) (f : ι → Euclid3 → α)
    (hf : ∀ i ∈ s, MemLp (f i) (ENNReal.ofReal q) μ) :
    lpNorm (fun x ↦ ∑ i ∈ s, f i x) (ENNReal.ofReal q) μ ≤
      ∑ i ∈ s, lpNorm (f i) (ENNReal.ofReal q) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lpNorm]
  | @insert a t ha ih =>
      have ha_m : MemLp (f a) (ENNReal.ofReal q) μ := hf a (Finset.mem_insert_self a t)
      have ht_m : MemLp (fun x ↦ ∑ i ∈ t, f i x) (ENNReal.ofReal q) μ :=
        memLp_finsetSum t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq, Finset.sum_insert ha]
      exact (lpNorm_add_le_ap hq ha_m ht_m).trans
        (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma lpNorm_le_partition_sum {α : Type*} [NormedAddCommGroup α] [NormedSpace ℂ α]
    {D : Set Euclid3} (hD : IsOpen D) {q : ℝ} (hq : 1 < q) {N : ℕ}
    {η₀ : Euclid3 → ℝ} {η : Fin N → Euclid3 → ℝ}
    (hη₀ : ContDiff ℝ ∞ η₀) (hη : ∀ i, ContDiff ℝ ∞ (η i))
    (hη₀_bd : ∀ x, 0 ≤ η₀ x ∧ η₀ x ≤ 1) (hη_bd : ∀ i x, 0 ≤ η i x ∧ η i x ≤ 1)
    (hpart : ∀ x ∈ closure D, η₀ x + ∑ i : Fin N, η i x = 1)
    {f : Euclid3 → α} (hf : MemLp f (ENNReal.ofReal q) (volume.restrict D)) :
    lpNorm f (ENNReal.ofReal q) (volume.restrict D) ≤
      lpNorm (fun x ↦ (η₀ x : ℂ) • f x) (ENNReal.ofReal q) (volume.restrict D) +
        ∑ i : Fin N, lpNorm (fun x ↦ (η i x : ℂ) • f x) (ENNReal.ofReal q) (volume.restrict D) := by
  have h0m : MemLp (fun x ↦ (η₀ x : ℂ) • f x) (ENNReal.ofReal q) (volume.restrict D) :=
    memLp_real_smul_ap hη₀.continuous
      (fun x ↦ by rw [abs_of_nonneg (hη₀_bd x).1]; exact (hη₀_bd x).2) hf
  have him (i : Fin N) :
      MemLp (fun x ↦ (η i x : ℂ) • f x) (ENNReal.ofReal q) (volume.restrict D) :=
    memLp_real_smul_ap (hη i).continuous
      (fun x ↦ by rw [abs_of_nonneg (hη_bd i x).1]; exact (hη_bd i x).2) hf
  have hsm : MemLp (fun x ↦ ∑ i : Fin N, (η i x : ℂ) • f x)
      (ENNReal.ofReal q) (volume.restrict D) := memLp_finsetSum Finset.univ fun i _ ↦ him i
  have hae : f =ᵐ[volume.restrict D]
      fun x ↦ (η₀ x : ℂ) • f x + ∑ i : Fin N, (η i x : ℂ) • f x :=
    (ae_restrict_mem hD.measurableSet).mono fun x hx ↦ by
      dsimp only
      rw [← Finset.sum_smul, ← add_smul, ← Complex.ofReal_sum, ← Complex.ofReal_add,
        hpart x (subset_closure hx), Complex.ofReal_one, one_smul]
  have hcongr : lpNorm f (ENNReal.ofReal q) (volume.restrict D) =
      lpNorm (fun x ↦ (η₀ x : ℂ) • f x + ∑ i : Fin N, (η i x : ℂ) • f x)
        (ENNReal.ofReal q) (volume.restrict D) := by
    simp only [lpNorm, eLpNorm_congr_ae hae]
  rw [hcongr]
  exact (lpNorm_add_le_ap hq h0m hsm).trans
    (add_le_add le_rfl (lpNorm_finset_sum_le_ap hq Finset.univ _ fun i _ ↦ him i))

private lemma complex_shift_norm_bounds {lam₀ s : ℝ} (hlam₀ : 1 ≤ lam₀) :
    let lam : ℂ := (lam₀ : ℂ) + Complex.I * (s : ℂ)
    lam.re = lam₀ ∧ 1 ≤ ‖lam‖ ∧ 1 ≤ Real.sqrt ‖lam‖ ∧ |s| ≤ ‖lam‖ ∧ ‖lam‖ ≤ lam₀ + |s| := by
  intro lam
  have hre : lam.re = lam₀ := by simp [lam]
  have him : lam.im = s := by simp [lam]
  have hlam₀_le : lam₀ ≤ ‖lam‖ :=
    (le_abs_self lam₀).trans (by rw [← hre]; exact Complex.abs_re_le_norm lam)
  have h1 : 1 ≤ ‖lam‖ := hlam₀.trans hlam₀_le
  have hsq : 1 ≤ Real.sqrt ‖lam‖ := by simpa [Real.sqrt_one] using Real.sqrt_le_sqrt h1
  have hs : |s| ≤ ‖lam‖ := by rw [← him]; exact Complex.abs_im_le_norm lam
  have hup : ‖lam‖ ≤ lam₀ + |s| := by
    calc ‖lam‖ ≤ ‖(lam₀ : ℂ)‖ + ‖Complex.I * (s : ℂ)‖ := norm_add_le _ _
      _ = lam₀ + |s| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith)]
  exact ⟨hre, h1, hsq, hs, hup⟩

private lemma inner_rhs_combine {lamN sN lam0 Cnp Cd Cdu Cdue eps1 F U Du D2u Pi Dpi rhs dg g : ℝ}
    (hlam0 : 0 < lam0) (hlam_up : lamN ≤ lam0 + sN)
    (hCnp : 0 < Cnp) (hCd : 0 < Cd) (hCdu : 0 < Cdu) (hCdue : 0 < Cdue)
    (hnnF : 0 ≤ F) (hnnU : 0 ≤ U) (hnnDu : 0 ≤ Du) (hnnPi : 0 ≤ Pi) (hnnG : 0 ≤ g)
    (hrhs : rhs ≤ Cd * (F + (1 + lam0) * U + Du + Pi))
    (hdg : dg ≤ Cd * (U + Du))
    (hg : g ≤ Cnp * (Cd * U))
    (hdu : sN * g ≤ Cdu * F + eps1 * (D2u + Dpi) + Cdue * (Du + Pi)) :
    rhs + dg + lamN * g ≤
      eps1 * (D2u + Dpi) +
        (Cd * (2 + lam0) + lam0 * Cnp * Cd + Cdu + Cdue) * (F + U + Du + Pi) := by
  have h1 : lamN * g ≤ lam0 * g + sN * g :=
    (mul_le_mul_of_nonneg_right hlam_up hnnG).trans_eq (add_mul _ _ _)
  have h2 : lam0 * g ≤ lam0 * Cnp * Cd * U :=
    (mul_le_mul_of_nonneg_left hg hlam0.le).trans_eq (by ring)
  have h3 : rhs + dg ≤
      Cd * F + Cd * (2 + lam0) * U + 2 * Cd * Du + Cd * Pi := by linarith
  have h4 : 0 ≤ Cd * (1 + lam0) * F + lam0 * Cnp * Cd * F + Cdue * F := by positivity
  have h5 : 0 ≤ Cdu * U + Cdue * U := by positivity
  have h6 : 0 ≤ Cd * lam0 * Du + lam0 * Cnp * Cd * Du + Cdu * Du := by positivity
  have h7 : 0 ≤ Cd * (1 + lam0) * Pi + lam0 * Cnp * Cd * Pi + Cdu * Pi := by positivity
  linarith

private lemma interior_piece_alg
    {lamN sN lam0 sqrtL Cws Cnp0 Cd0 Cdu0 Cdu0e Cr0 eps1
      F U Du D2u Pi Dpi u0 Du0 D2u0 Dpi0 rhs0 dg0 g0 eu eDu eD2u eDpi : ℝ}
    (hlam0 : 0 < lam0) (h1sq : 1 ≤ sqrtL) (hlam_up : lamN ≤ lam0 + sN)
    (hCws : 0 < Cws) (hCnp0 : 0 < Cnp0) (hCd0 : 0 < Cd0) (hCdu0 : 0 < Cdu0)
    (hCdu0e : 0 < Cdu0e) (hCr0 : 0 < Cr0)
    (hnnF : 0 ≤ F) (hnnU : 0 ≤ U) (hnnDu : 0 ≤ Du) (hnnPi : 0 ≤ Pi)
    (hnnDu0 : 0 ≤ Du0) (hnnG0 : 0 ≤ g0)
    (hws : lamN * u0 + sqrtL * Du0 + D2u0 + Dpi0 ≤ Cws * (rhs0 + dg0 + lamN * g0))
    (hrhs : rhs0 ≤ Cd0 * (F + (1 + lam0) * U + Du + Pi))
    (hdg : dg0 ≤ Cd0 * (U + Du))
    (hg : g0 ≤ Cnp0 * (Cd0 * U))
    (hdu : sN * g0 ≤ Cdu0 * F + eps1 * (D2u + Dpi) + Cdu0e * (Du + Pi))
    (heu : eu = u0) (heDu : eDu ≤ Du0 + Cr0 * U)
    (heD2u : eD2u ≤ D2u0 + Cr0 * (Du + U)) (heDpi : eDpi ≤ Dpi0 + Cr0 * Pi) :
    lamN * eu + eDu + eD2u + eDpi ≤
      Cws * eps1 * (D2u + Dpi) +
        (Cws * (Cd0 * (2 + lam0) + lam0 * Cnp0 * Cd0 + Cdu0 + Cdu0e) + 2 * Cr0) *
          (F + U + Du + Pi) := by
  have hinner := inner_rhs_combine hlam0 hlam_up hCnp0 hCd0 hCdu0 hCdu0e
    hnnF hnnU hnnDu hnnPi hnnG0 hrhs hdg hg hdu
  have hDu0 : Du0 ≤ sqrtL * Du0 := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right h1sq hnnDu0
  have hscaled := mul_le_mul_of_nonneg_left hinner hCws.le
  have hcr : 0 ≤ 2 * Cr0 * F + Cr0 * Du + Cr0 * Pi := by positivity
  rw [heu]
  linarith

private lemma boundary_piece_alg
    {lamN sN lam0 sqrtL Cpb Cbs Cnpb Cdb Cdub Cdube eps1
      F U Du D2u Pi Dpi v Dv D2v P Fp Dg G eu eDu eD2u eDpi : ℝ}
    (hlam0 : 0 < lam0) (hlam_nn : 0 ≤ lamN) (h1sq : 1 ≤ sqrtL) (hlam_up : lamN ≤ lam0 + sN)
    (hCpb : 0 < Cpb) (hCbs : 0 < Cbs) (hCnpb : 0 < Cnpb) (hCdb : 0 < Cdb)
    (hCdub : 0 < Cdub) (hCdube : 0 < Cdube)
    (hnnF : 0 ≤ F) (hnnU : 0 ≤ U) (hnnDu : 0 ≤ Du) (hnnPi : 0 ≤ Pi)
    (hnnv : 0 ≤ v) (hnnDv : 0 ≤ Dv) (hnnD2v : 0 ≤ D2v) (hnnP : 0 ≤ P) (hnnG : 0 ≤ G)
    (hbs : lamN * v + sqrtL * Dv + D2v + P ≤ Cbs * (Fp + Dg + lamN * G))
    (hFp : Fp ≤ Cdb * (F + (1 + lam0) * U + Du + Pi))
    (hDg : Dg ≤ Cdb * (U + Du))
    (hG : G ≤ Cnpb * (Cdb * U))
    (hdu : sN * G ≤ Cdub * F + eps1 * (D2u + Dpi) + Cdube * (Du + Pi))
    (heu : eu ≤ Cpb * v) (heDu : eDu ≤ Cpb * (Dv + U))
    (heD2u : eD2u ≤ Cpb * (D2v + Dv + Du + U)) (heDpi : eDpi ≤ Cpb * (P + Pi)) :
    lamN * eu + eDu + eD2u + eDpi ≤
      2 * Cpb * Cbs * eps1 * (D2u + Dpi) +
        (2 * Cpb * Cbs * (Cdb * (2 + lam0) + lam0 * Cnpb * Cdb + Cdub + Cdube) + 2 * Cpb) *
          (F + U + Du + Pi) := by
  have hinner := inner_rhs_combine hlam0 hlam_up hCnpb hCdb hCdub hCdube
    hnnF hnnU hnnDu hnnPi hnnG hFp hDg hG hdu
  have hDv : Dv ≤ sqrtL * Dv := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right h1sq hnnDv
  have hlam_eu : lamN * eu ≤ Cpb * (lamN * v) :=
    (mul_le_mul_of_nonneg_left heu hlam_nn).trans_eq (by ring)
  have h1 : 0 ≤ Cpb * (lamN * v) := by positivity
  have h2 : 0 ≤ Cpb * D2v := by positivity
  have h3 : 0 ≤ Cpb * P := by positivity
  have h4 : 0 ≤ 2 * Cpb * F + Cpb * Du + Cpb * Pi := by positivity
  have h5 : 2 * Cpb * Dv ≤ 2 * Cpb * (sqrtL * Dv) :=
    mul_le_mul_of_nonneg_left hDv (by positivity)
  have h6 := mul_le_mul_of_nonneg_left hbs (by positivity : (0 : ℝ) ≤ 2 * Cpb)
  have h7 := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ 2 * Cpb * Cbs)
  linarith

end AprioriHelpers

section MainApriori

/-- **Uniform lower-order a priori estimate for the truncated-domain Dirichlet Stokes resolvent**:
for any truncated exterior $C^{1,1}$ domain $\Omega_R$ and $q \in (1, \infty)$, there exists
$C > 0$ independent of $s \in \mathbb{R}$ such that every zero-mean strong $L^q$ resolvent solution
satisfies $|s|\|u\|_q + \|u\|_q + \|Du\|_q + \|D^2 u\|_q + \|\pi\|_q + \|D\pi\|_q \le
C (\|F\|_q + \|u\|_q)$. -/
theorem exists_truncated_stokes_apriori_lower {Ω : Set Euclid3} {R q : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 < q) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ) (F u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C)
      (D2u : Euclid3 → Hess3C) (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C),
      IsDirichletStokesResolventOn ΩR q s F u Du D2u pi Dpi →
      IsZeroMeanOn ΩR pi →
      MemLp F (ENNReal.ofReal q) μ →
      MemLp u (ENNReal.ofReal q) μ →
      MemLp Du (ENNReal.ofReal q) μ →
      MemLp D2u (ENNReal.ofReal q) μ →
      MemLp pi (ENNReal.ofReal q) μ →
      MemLp Dpi (ENNReal.ofReal q) μ →
      |s| * lpNorm u (ENNReal.ofReal q) μ +
        lpNorm u (ENNReal.ofReal q) μ +
        lpNorm Du (ENNReal.ofReal q) μ +
        lpNorm D2u (ENNReal.ofReal q) μ +
        lpNorm pi (ENNReal.ofReal q) μ +
        lpNorm Dpi (ENNReal.ofReal q) μ ≤
        C * (lpNorm F (ENNReal.ofReal q) μ + lpNorm u (ENNReal.ofReal q) μ) := by
  intro ΩR μ
  set p := ENNReal.ofReal q
  obtain ⟨r₀, M₀, hck⟩ := hasCkHolderBoundary_truncatedDomain hΩ hR hcompl
  have hΩR_open : IsOpen ΩR := hck.isOpen
  have hΩR_sub : ΩR ⊆ ball 0 R := truncatedDomain_subset_ball Ω R
  have hΩR_bdd : Bornology.IsBounded ΩR := isBounded_ball.subset hΩR_sub
  obtain ⟨C_ws, hCws_pos, hws_ap⟩ := exists_wholeSpace_stokes_apriori hq
  obtain ⟨ε₀, C_bs, hε₀_pos, hCbs_pos, hbs_ap⟩ := exists_bentHalfSpace_stokes_apriori hq
  let ε_ch : ℝ := min ε₀ 1
  have hεch_pos : 0 < ε_ch := lt_min hε₀_pos zero_lt_one
  obtain ⟨N, z, Q, ρ, M_lip, ψ, η₀, η, hchart, ⟨hη₀, hη₀_bd⟩, hη_all, hpart⟩ :=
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
  have hη_bd (i : Fin N) : ∀ x, 0 ≤ η i x ∧ η i x ≤ 1 := (hη_all i).2
  choose lam₀_b hlam₀_b_pos hbs_i using fun i : Fin N ↦
    hbs_ap hεch_pos (min_le_left _ _) (hM i)
  let lam₀ : ℝ := 1 + ∑ i : Fin N, lam₀_b i
  have hlam₀_ge1 : 1 ≤ lam₀ := by
    have hnn : 0 ≤ ∑ i : Fin N, lam₀_b i := Finset.sum_nonneg fun i _ ↦ (hlam₀_b_pos i).le
    dsimp only [lam₀]; linarith
  have hlam₀_pos : 0 < lam₀ := by linarith
  have hlam_ge_i (i : Fin N) : lam₀_b i ≤ lam₀ := by
    have hle : lam₀_b i ≤ ∑ j : Fin N, lam₀_b j :=
      Finset.single_le_sum (fun j _ ↦ (hlam₀_b_pos j).le) (Finset.mem_univ i)
    dsimp only [lam₀]; linarith
  have hη₀_u : IsSmoothCompactSupportedOn Set.univ η₀ := ⟨hη₀.1, hη₀.2.1, subset_univ _⟩
  obtain ⟨C_d0, hCd0_pos, hd0⟩ := localized_data_bounds_on_domain (D := ΩR) hq hη₀_u
  obtain ⟨C_r0, hCr0_pos, hr0⟩ := lpNorm_smul_eta_le_of_loc (D := ΩR) hq hη₀_u
  obtain ⟨C_np0, hCnp0_pos, hnp0⟩ := newtonDivPot_props_wholeSpace hq hR
  obtain ⟨C_du0, hCdu0_pos, hdu0⟩ := exists_interior_divPot_dual_bound hΩ hR hcompl hq hη₀
  let R_i (i : Fin N) : ℝ := ‖chartFinv (z i) (Q i) (ψ i) (z i)‖ + ρ i + 1
  have hR_i_pos (i : Fin N) : 0 < R_i i := by
    have := norm_nonneg (chartFinv (z i) (Q i) (ψ i) (z i)); have := hρ i; dsimp only [R_i]
    linarith
  choose C_db hCdb_pos hdb using fun i : Fin N ↦
    boundary_chart_data_bounds hΩR_open hq (hρ i) (hψ_cd i) (hDψ_1 i) (hmatch i) (hη i)
  choose C_pb hCpb_pos hpb using fun i : Fin N ↦
    boundary_chart_pushforward_bounds hΩR_open hq (hρ i) (hM i) (hψ_cd i) (hDψ_1 i)
      (hDψ_lip i) (hmatch i) (hη i)
  choose C_npb hCnpb_pos hnpb using fun i : Fin N ↦ newtonDivPot_evenExtHs_props hq (hR_i_pos i)
  choose C_dub hCdub_pos hdub using fun i : Fin N ↦
    exists_boundary_divPot_dual_bound hΩ hR hcompl hq (hρ i) (hψ_cd i) (hDψ_1 i) (hmatch i) (hη i)
  let M_top : ℝ := C_ws + ∑ i : Fin N, 2 * C_pb i * C_bs
  have hMtop_pos : 0 < M_top := by
    have hnn : 0 ≤ ∑ i : Fin N, 2 * C_pb i * C_bs :=
      Finset.sum_nonneg fun i _ ↦ by have := hCpb_pos i; positivity
    dsimp only [M_top]; linarith
  let ε₁ : ℝ := 1 / (4 * M_top)
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨C_du0_ε, hCdu0e_pos, hdu0_ε⟩ := hdu0 ε₁ hε₁_pos
  choose C_dub_ε hCdube_pos hdub_ε using fun i : Fin N ↦ hdub i ε₁ hε₁_pos
  let K₀ : ℝ := C_ws * (C_d0 * (2 + lam₀) + lam₀ * C_np0 * C_d0 + C_du0 + C_du0_ε) + 2 * C_r0
  have hK₀_pos : 0 < K₀ := by positivity
  let K_i (i : Fin N) : ℝ :=
    2 * C_pb i * C_bs * (C_db i * (2 + lam₀) + lam₀ * C_npb i * C_db i + C_dub i + C_dub_ε i) +
      2 * C_pb i
  have hKi_pos (i : Fin N) : 0 < K_i i := by
    have := hCpb_pos i; have := hCdb_pos i; have := hCnpb_pos i
    have := hCdub_pos i; have := hCdube_pos i; positivity
  let K_all : ℝ := K₀ + ∑ i : Fin N, K_i i
  have hKall_pos : 0 < K_all := by
    have hnn : 0 ≤ ∑ i : Fin N, K_i i := Finset.sum_nonneg fun i _ ↦ (hKi_pos i).le
    dsimp only [K_all]; linarith
  obtain ⟨C_p0, hCp0_pos, hp_est⟩ := exists_truncated_stokes_pressure_bound hΩ hR hcompl hq
  let ε_p : ℝ := 1 / (4 * (K_all + 1))
  have hεp_pos : 0 < ε_p := by positivity
  obtain ⟨C_pe, hCpe_pos, hp_ε⟩ := hp_est ε_p hεp_pos
  let K_1 : ℝ := K_all + (K_all + 1) * C_p0
  let K_2 : ℝ := K_all + (K_all + 1) * C_pe
  have hK1_pos : 0 < K_1 := by positivity
  have hK2_pos : 0 < K_2 := by positivity
  let ε_g : ℝ := 1 / (4 * K_2)
  have hεg_pos : 0 < ε_g := by positivity
  obtain ⟨C_ge, hCge_pos, hg_est⟩ :=
    exists_w2q_grad_interpolation_truncatedDomain hΩ hR hcompl hq.le hεg_pos
  let K_3 : ℝ := K_1 + K_2 * C_ge
  have hK3_pos : 0 < K_3 := by positivity
  refine ⟨4 * K_3, by positivity, fun s F u Du D2u pi Dpi hsol hzm hF hu hDu hD2u hpi hDpi ↦ ?_⟩
  let lam : ℂ := (lam₀ : ℂ) + Complex.I * (s : ℂ)
  obtain ⟨hlam_re, h1_lam, h1_sqrt, hs_lam, hlam_up⟩ := complex_shift_norm_bounds hlam₀_ge1
  have hlam_pos : 0 < lam.re := by linarith
  have hnnF : 0 ≤ lpNorm F p μ := ENNReal.toReal_nonneg
  have hnnU : 0 ≤ lpNorm u p μ := ENNReal.toReal_nonneg
  have hnnDu : 0 ≤ lpNorm Du p μ := ENNReal.toReal_nonneg
  have hnnD2u : 0 ≤ lpNorm D2u p μ := ENNReal.toReal_nonneg
  have hnnPi : 0 ≤ lpNorm pi p μ := ENNReal.toReal_nonneg
  have hnnDpi : 0 ≤ lpNorm Dpi p μ := ENNReal.toReal_nonneg
  have hpiece0 :
      ‖lam‖ * lpNorm (fun x ↦ (η₀ x : ℂ) • u x) p μ +
        lpNorm (fun x ↦ (η₀ x : ℂ) • Du x) p μ +
        lpNorm (fun x ↦ (η₀ x : ℂ) • D2u x) p μ +
        lpNorm (fun x ↦ (η₀ x : ℂ) • Dpi x) p μ ≤
      C_ws * ε₁ * (lpNorm D2u p μ + lpNorm Dpi p μ) +
        K₀ * (lpNorm F p μ + lpNorm u p μ + lpNorm Du p μ + lpNorm pi p μ) := by
    obtain ⟨hhess0, hcurl0, hdivG0, hm_u0, hm_Du0, hm_D2u0, hm_Dpi0, hm_div0, hm_divG0, hm_rhs0,
      hnu0, hnDu0, hnD2u0, hnDpi0, hndiv0, hndivG0, hnrhs0, hmom0, hdiv0, hsupp0, hint0⟩ :=
      interior_localized_stokes_wholeSpace (lam₀ := lam₀) hΩR_open hR hΩR_sub hq hη₀
        hsol hF hu hDu hD2u hpi hDpi
    obtain ⟨hm_G0, hG0_bd, hdiv_G0⟩ := hnp0 (locDiv η₀ u) hm_div0
      (fun x hx ↦ hsupp0 x fun hm ↦ hx (hΩR_sub (hη₀.2.2 hm))) hint0
    have hws := hws_ap lam hlam_pos (locRhs η₀ lam₀ F u Du pi) (locVec η₀ u)
      (locGrad η₀ u Du) (locHess η₀ u Du D2u) (locPresGrad η₀ pi Dpi)
      (locDiv η₀ u) (locDivGrad η₀ u Du) (newtonDivPot (locDiv η₀ u))
      hhess0 hcurl0 hm_rhs0 hm_u0 hm_Du0 hm_D2u0 hm_Dpi0 hm_div0 hm_divG0 hm_G0
      hdivG0 hdiv_G0 hmom0 hdiv0
    obtain ⟨_, _, _, hb_rhs0, hb_div0, hb_divG0⟩ := hd0 lam₀ F u Du pi hF hu hDu hpi
    obtain ⟨hsu0, hsDu0, hsD2u0, hsDpi0⟩ := hr0 u Du D2u pi Dpi hu hDu hD2u hpi hDpi
    have hdu := hdu0_ε s F u Du D2u pi Dpi hsol hF hu hDu hD2u hpi hDpi
    have hlam_abs : |lam₀| = lam₀ := abs_of_pos hlam₀_pos
    rw [hlam_abs] at hb_rhs0
    rw [hndiv0] at hG0_bd
    rw [hnrhs0, hndivG0] at hws
    rw [← hnDu0] at hsDu0
    rw [← hnD2u0] at hsD2u0
    rw [← hnDpi0] at hsDpi0
    have hG0 : lpNorm (newtonDivPot (locDiv η₀ u)) p volume ≤ C_np0 * (C_d0 * lpNorm u p μ) :=
      hG0_bd.trans (mul_le_mul_of_nonneg_left hb_div0 hCnp0_pos.le)
    exact interior_piece_alg hlam₀_pos h1_sqrt hlam_up hCws_pos hCnp0_pos hCd0_pos hCdu0_pos
      hCdu0e_pos hCr0_pos hnnF hnnU hnnDu hnnPi ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      hws hb_rhs0 hb_divG0 hG0 hdu (hsu0.trans hnu0.symm) hsDu0 hsD2u0 hsDpi0
  have hpiece_i (i : Fin N) :
      ‖lam‖ * lpNorm (fun x ↦ (η i x : ℂ) • u x) p μ +
        lpNorm (fun x ↦ (η i x : ℂ) • Du x) p μ +
        lpNorm (fun x ↦ (η i x : ℂ) • D2u x) p μ +
        lpNorm (fun x ↦ (η i x : ℂ) • Dpi x) p μ ≤
      2 * C_pb i * C_bs * ε₁ * (lpNorm D2u p μ + lpNorm Dpi p μ) +
        K_i i * (lpNorm F p μ + lpNorm u p μ + lpNorm Du p μ + lpNorm pi p μ) := by
    set μH := volume.restrict halfSpace3
    set v := chartPullVec (z i) (Q i) (ψ i) (locVec (η i) u)
    set Dv := chartPullGrad (z i) (Q i) (ψ i) (locGrad (η i) u Du)
    set D2v := chartPullHess (z i) (Q i) (ψ i) (locGrad (η i) u Du) (locHess (η i) u Du D2u)
    set P := chartPullCov (z i) (Q i) (ψ i) (locPresGrad (η i) pi Dpi)
    set g := fun y ↦ locDiv (η i) u (chartF (z i) (Q i) (ψ i) y)
    set Dg := chartPullCov (z i) (Q i) (ψ i) (locDivGrad (η i) u Du)
    set F_p := chartPullVec (z i) (Q i) (ψ i) (locRhs (η i) lam₀ F u Du pi)
    set G := newtonDivPot (evenExtHs g)
    obtain ⟨hhess_i, htr_i, hcurl_i, hdivG_i, hm_v, hm_Dv, hm_D2v, hm_P, hm_g, hm_Dg, hm_Fp,
      hmom_i, hdiv_i, hsupp_i, hint_i⟩ :=
      boundary_chart_stokes_pullback (lam₀ := lam₀) hΩR_open hR hΩR_sub hq (hρ i) (hM i)
        (hψ_cd i) (hDψ_1 i) (hDψ_lip i) (hmatch i) (hη i) hsol hF hu hDu hD2u hpi hDpi
    obtain ⟨hm_G, hG_bd, hdiv_G⟩ := hnpb i g hm_g (fun y _ hy ↦ hsupp_i y hy) hint_i
    have hbs := hbs_i i lam (by rw [hlam_re]; exact hlam_ge_i i) (hDψ_ε i) (hDψ_lip i)
      F_p v Dv D2v P g Dg G hhess_i htr_i hcurl_i hm_Fp hm_v hm_Dv hm_D2v hm_P hm_g hm_Dg hm_G
      hdivG_i hdiv_G hmom_i hdiv_i
    obtain ⟨_, _, _, hb_Fp, hb_g, hb_Dg, _⟩ := hdb i lam₀ F u Du pi hF hu hDu hpi
    obtain ⟨hsu, hsDu, hsD2u, hsDpi⟩ := hpb i u Du D2u pi Dpi hu hDu hD2u hpi hDpi
    have hdu := hdub_ε i s F u Du D2u pi Dpi hsol hF hu hDu hD2u hpi hDpi
    have hlam_abs : |lam₀| = lam₀ := abs_of_pos hlam₀_pos
    rw [hlam_abs] at hb_Fp
    have hG : lpNorm G p μH ≤ C_npb i * (C_db i * lpNorm u p μ) :=
      hG_bd.trans (mul_le_mul_of_nonneg_left hb_g (hCnpb_pos i).le)
    exact boundary_piece_alg hlam₀_pos (norm_nonneg lam) h1_sqrt hlam_up (hCpb_pos i) hCbs_pos
      (hCnpb_pos i) (hCdb_pos i) (hCdub_pos i) (hCdube_pos i)
      hnnF hnnU hnnDu hnnPi ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      hbs hb_Fp hb_Dg hG hdu hsu hsDu hsD2u hsDpi
  have hpart_u : lpNorm u p μ ≤
      lpNorm (fun x ↦ (η₀ x : ℂ) • u x) p μ + ∑ i : Fin N, lpNorm (fun x ↦ (η i x : ℂ) • u x) p μ :=
    lpNorm_le_partition_sum hΩR_open hq hη₀.2.1 (fun i ↦ (hη i).2.1) hη₀_bd hη_bd hpart hu
  have hpart_Du : lpNorm Du p μ ≤
      lpNorm (fun x ↦ (η₀ x : ℂ) • Du x) p μ +
        ∑ i : Fin N, lpNorm (fun x ↦ (η i x : ℂ) • Du x) p μ :=
    lpNorm_le_partition_sum hΩR_open hq hη₀.2.1 (fun i ↦ (hη i).2.1) hη₀_bd hη_bd hpart hDu
  have hpart_D2u : lpNorm D2u p μ ≤
      lpNorm (fun x ↦ (η₀ x : ℂ) • D2u x) p μ +
        ∑ i : Fin N, lpNorm (fun x ↦ (η i x : ℂ) • D2u x) p μ :=
    lpNorm_le_partition_sum hΩR_open hq hη₀.2.1 (fun i ↦ (hη i).2.1) hη₀_bd hη_bd hpart hD2u
  have hpart_Dpi : lpNorm Dpi p μ ≤
      lpNorm (fun x ↦ (η₀ x : ℂ) • Dpi x) p μ +
        ∑ i : Fin N, lpNorm (fun x ↦ (η i x : ℂ) • Dpi x) p μ :=
    lpNorm_le_partition_sum hΩR_open hq hη₀.2.1 (fun i ↦ (hη i).2.1) hη₀_bd hη_bd hpart hDpi
  have hsum_all :
      ‖lam‖ * lpNorm u p μ + lpNorm Du p μ + lpNorm D2u p μ + lpNorm Dpi p μ ≤
      (1 / 4) * (lpNorm D2u p μ + lpNorm Dpi p μ) +
        K_all * (lpNorm F p μ + lpNorm u p μ + lpNorm Du p μ + lpNorm pi p μ) := by
    have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpiece_i i
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum_i
    have hlam_u : ‖lam‖ * lpNorm u p μ ≤
        ‖lam‖ * lpNorm (fun x ↦ (η₀ x : ℂ) • u x) p μ +
          ‖lam‖ * ∑ i : Fin N, lpNorm (fun x ↦ (η i x : ℂ) • u x) p μ := by
      have := mul_le_mul_of_nonneg_left hpart_u (norm_nonneg lam)
      rwa [mul_add] at this
    have hMtop_eq : (C_ws + ∑ i : Fin N, 2 * C_pb i * C_bs) * ε₁ = 1 / 4 := by
      change M_top * (1 / (4 * M_top)) = 1 / 4
      field_simp [hMtop_pos.ne']
    have hsum_eps :
        C_ws * ε₁ * (lpNorm D2u p μ + lpNorm Dpi p μ) +
          (∑ i : Fin N, 2 * C_pb i * C_bs) * ε₁ * (lpNorm D2u p μ + lpNorm Dpi p μ) =
        (1 / 4) * (lpNorm D2u p μ + lpNorm Dpi p μ) := by
      rw [← add_mul, ← add_mul, hMtop_eq]
    have hsum_K :
        K₀ * (lpNorm F p μ + lpNorm u p μ + lpNorm Du p μ + lpNorm pi p μ) +
          (∑ i : Fin N, K_i i) * (lpNorm F p μ + lpNorm u p μ + lpNorm Du p μ + lpNorm pi p μ) =
        K_all * (lpNorm F p μ + lpNorm u p μ + lpNorm Du p μ + lpNorm pi p μ) := by
      rw [← add_mul]
    have h_rew :
        (2 * ∑ i : Fin N, C_pb i) * C_bs * ε₁ * (lpNorm D2u p μ + lpNorm Dpi p μ) =
        (∑ i : Fin N, 2 * C_pb i * C_bs) * ε₁ * (lpNorm D2u p μ + lpNorm Dpi p μ) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
    linarith only [hpiece0, hsum_i, hlam_u, hpart_Du, hpart_D2u, hpart_Dpi,
      hsum_eps, hsum_K, h_rew]
  have hpi_bd := hp_ε s F u Du D2u pi Dpi hsol hzm hF hu hDu hD2u hpi hDpi
  have hpi_scaled :
      (K_all + 1) * lpNorm pi p μ ≤
        (K_all + 1) * C_p0 * lpNorm F p μ + (1 / 4) * lpNorm D2u p μ +
          (K_all + 1) * C_pe * lpNorm Du p μ := by
    have h1 := mul_le_mul_of_nonneg_left hpi_bd (by positivity : (0 : ℝ) ≤ K_all + 1)
    have hcancel : (K_all + 1) * ε_p = 1 / 4 := by
      dsimp only [ε_p]; field_simp [show K_all + 1 ≠ 0 by positivity]
    calc (K_all + 1) * lpNorm pi p μ
        ≤ (K_all + 1) * (C_p0 * lpNorm F p μ + ε_p * lpNorm D2u p μ + C_pe * lpNorm Du p μ) := h1
      _ = (K_all + 1) * C_p0 * lpNorm F p μ + ((K_all + 1) * ε_p) * lpNorm D2u p μ +
          (K_all + 1) * C_pe * lpNorm Du p μ := by ring
      _ = _ := by rw [hcancel]
  have hDu_bd := hg_est u Du D2u hsol.2.2.1 hu hDu hD2u
  have hDu_scaled :
      K_2 * lpNorm Du p μ ≤ (1 / 4) * lpNorm D2u p μ + K_2 * C_ge * lpNorm u p μ := by
    have h1 := mul_le_mul_of_nonneg_left hDu_bd hK2_pos.le
    have hcancel : K_2 * ε_g = 1 / 4 := by
      dsimp only [ε_g]; field_simp [hK2_pos.ne']
    calc K_2 * lpNorm Du p μ
        ≤ K_2 * (ε_g * lpNorm D2u p μ + C_ge * lpNorm u p μ) := h1
      _ = (K_2 * ε_g) * lpNorm D2u p μ + K_2 * C_ge * lpNorm u p μ := by ring
      _ = _ := by rw [hcancel]
  have hlam_s : (1 / 2) * (|s| * lpNorm u p μ + lpNorm u p μ) ≤ ‖lam‖ * lpNorm u p μ := by
    have h1 := mul_le_mul_of_nonneg_right hs_lam hnnU
    have h2 := mul_le_mul_of_nonneg_right h1_lam hnnU
    linarith only [h1, h2]
  have hnnSU : 0 ≤ |s| * lpNorm u p μ := mul_nonneg (abs_nonneg s) hnnU
  have hK2_mul : K_2 * lpNorm Du p μ =
      K_all * lpNorm Du p μ + (K_all + 1) * C_pe * lpNorm Du p μ := by
    dsimp only [K_2]; ring
  have hK3_mul : 4 * K_3 * (lpNorm F p μ + lpNorm u p μ) =
      4 * (K_all * lpNorm F p μ + (K_all + 1) * C_p0 * lpNorm F p μ + K_2 * C_ge * lpNorm F p μ +
        K_all * lpNorm u p μ + (K_all + 1) * C_p0 * lpNorm u p μ + K_2 * C_ge * lpNorm u p μ) := by
    dsimp only [K_3, K_1]; ring
  have hnn_K2CgeF : 0 ≤ K_2 * C_ge * lpNorm F p μ := by positivity
  have hnn_KpU : 0 ≤ (K_all + 1) * C_p0 * lpNorm u p μ := by positivity
  linarith only [hsum_all, hpi_scaled, hDu_scaled, hlam_s, hK2_mul, hK3_mul,
    hnnSU, hnnU, hnnDu, hnnD2u, hnnPi, hnnDpi, hnn_K2CgeF, hnn_KpU]

/-- **High-frequency Dirichlet Stokes resolvent a priori estimate on $\Omega_R$**: for $|s| \ge s_0$
sufficiently large, the lower-order $\|u\|_q$ term absorbs into $|s|\|u\|_q$, yielding the pure
resolvent bound $|s|\|u\|_q + \|u\|_q + \|Du\|_q + \|D^2 u\|_q + \|\pi\|_q + \|D\pi\|_q \le
C \|F\|_q$. -/
theorem exists_truncated_stokes_apriori_highFreq {Ω : Set Euclid3} {R q : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 < q) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    ∃ (s₀ C : ℝ), 0 < s₀ ∧ 0 < C ∧ ∀ (s : ℝ), s₀ ≤ |s| →
      ∀ (F u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C)
        (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C),
        IsDirichletStokesResolventOn ΩR q s F u Du D2u pi Dpi →
        IsZeroMeanOn ΩR pi →
        MemLp F (ENNReal.ofReal q) μ →
        MemLp u (ENNReal.ofReal q) μ →
        MemLp Du (ENNReal.ofReal q) μ →
        MemLp D2u (ENNReal.ofReal q) μ →
        MemLp pi (ENNReal.ofReal q) μ →
        MemLp Dpi (ENNReal.ofReal q) μ →
        |s| * lpNorm u (ENNReal.ofReal q) μ +
          lpNorm u (ENNReal.ofReal q) μ +
          lpNorm Du (ENNReal.ofReal q) μ +
          lpNorm D2u (ENNReal.ofReal q) μ +
          lpNorm pi (ENNReal.ofReal q) μ +
          lpNorm Dpi (ENNReal.ofReal q) μ ≤
          C * lpNorm F (ENNReal.ofReal q) μ := by
  intro ΩR μ
  obtain ⟨C, hC_pos, hlow⟩ := exists_truncated_stokes_apriori_lower hΩ hR hcompl hq
  refine ⟨2 * C, 2 * C, by positivity, by positivity,
    fun s hs F u Du D2u pi Dpi hsol hzm hF hu hDu hD2u hpi hDpi ↦ ?_⟩
  have h1 := hlow s F u Du D2u pi Dpi hsol hzm hF hu hDu hD2u hpi hDpi
  have hnnU : 0 ≤ lpNorm u (ENNReal.ofReal q) μ := ENNReal.toReal_nonneg
  have hnnDu : 0 ≤ lpNorm Du (ENNReal.ofReal q) μ := ENNReal.toReal_nonneg
  have hnnD2u : 0 ≤ lpNorm D2u (ENNReal.ofReal q) μ := ENNReal.toReal_nonneg
  have hnnPi : 0 ≤ lpNorm pi (ENNReal.ofReal q) μ := ENNReal.toReal_nonneg
  have hnnDpi : 0 ≤ lpNorm Dpi (ENNReal.ofReal q) μ := ENNReal.toReal_nonneg
  have habs : C * lpNorm u (ENNReal.ofReal q) μ ≤
      (1 / 2) * (|s| * lpNorm u (ENNReal.ofReal q) μ) := by
    have hmul := mul_le_mul_of_nonneg_right hs hnnU
    linarith only [hmul]
  linarith only [h1, habs, hnnU, hnnDu, hnnD2u, hnnPi, hnnDpi]

end MainApriori

end TauCeti.PDE

end

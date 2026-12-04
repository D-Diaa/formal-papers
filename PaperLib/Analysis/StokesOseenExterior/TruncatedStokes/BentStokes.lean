module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.BentStokesOps

/-!
# Bent Half-Space $L^q$ Stokes Resolvent Theory

This module develops the strong $L^q$ ($1 < q < \infty$) resolvent theory for the bent
half-space Stokes system on $\mathbb{R}^3_+$ arising from flattening a $C^{1,1}$ boundary graph
$y_3 = \psi(y_1, y_2)$ via `chartF`.

When $\|\nabla' \psi\|_\infty \le \varepsilon \le \varepsilon_0(q)$ and
$\mathrm{Re}\,\lambda \ge \lambda_0(q, M)$ (for arbitrary imaginary part $\mathrm{Im}\,\lambda$),
the bent perturbation operators form a $1/2$-contraction with respect to the flat half-space
Stokes resolvent (`HalfSpaceStokes`). Picard iteration yields existence, uniqueness, a priori
estimates, and $L^q$–$L^r$ compatibility.
-/

@[expose] public section

open scoped ENNReal NNReal Topology
open MeasureTheory Filter Set

namespace TauCeti.PDE

open PaperLib.Analysis.PDE

/-! ### Section 4: A Priori Estimate, Picard Solver, and $L^q$–$L^r$ Compatibility -/

section BentStokesMain

private abbrev FlatStokesSolve (q C : ℝ) : Prop :=
  ∀ (lam : ℂ), 0 < lam.re →
    ∀ (F : Euclid3 → Vec3C) (g : Euclid3 → ℂ) (Dg G : Euclid3 → Vec3C),
      MemLp F (pQB q) μHsB → MemLp g (pQB q) μHsB → MemLp Dg (pQB q) μHsB →
      MemLp G (pQB q) μHsB →
      HasWeakGradScalarOn halfSpace3 g Dg → HasDivWithZeroNormalTraceOnHalfSpace G g →
      ∃ (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C)
          (Dp : Euclid3 → Vec3C),
        HasWeakSpatialHessVec halfSpace3 u Du D2u ∧
        HasZeroDirichletTraceOn halfSpace3 q u Du ∧ IsCurlFreeOn halfSpace3 Dp ∧
        MemLp u (pQB q) μHsB ∧ MemLp Du (pQB q) μHsB ∧
        MemLp D2u (pQB q) μHsB ∧ MemLp Dp (pQB q) μHsB ∧
        (fun x ↦ lam • u x - laplacianOfHess (D2u x) + Dp x) =ᵐ[μHsB] F ∧
        (fun x ↦ divOfGrad (Du x)) =ᵐ[μHsB] g ∧
        ‖lam‖ * lpNorm u (pQB q) μHsB + Real.sqrt ‖lam‖ * lpNorm Du (pQB q) μHsB +
          lpNorm D2u (pQB q) μHsB + lpNorm Dp (pQB q) μHsB ≤
          C * (lpNorm F (pQB q) μHsB + lpNorm Dg (pQB q) μHsB +
            ‖lam‖ * lpNorm G (pQB q) μHsB)

private abbrev FlatStokesApriori (q C : ℝ) : Prop :=
  ∀ (lam : ℂ), 0 < lam.re →
    ∀ (F u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C)
      (Dp : Euclid3 → Vec3C) (g : Euclid3 → ℂ) (Dg G : Euclid3 → Vec3C),
      HasWeakSpatialHessVec halfSpace3 u Du D2u →
      HasZeroDirichletTraceOn halfSpace3 q u Du → IsCurlFreeOn halfSpace3 Dp →
      MemLp F (pQB q) μHsB → MemLp u (pQB q) μHsB → MemLp Du (pQB q) μHsB →
      MemLp D2u (pQB q) μHsB → MemLp Dp (pQB q) μHsB → MemLp g (pQB q) μHsB →
      MemLp Dg (pQB q) μHsB → MemLp G (pQB q) μHsB →
      HasWeakGradScalarOn halfSpace3 g Dg → HasDivWithZeroNormalTraceOnHalfSpace G g →
      (fun x ↦ lam • u x - laplacianOfHess (D2u x) + Dp x) =ᵐ[μHsB] F →
      (fun x ↦ divOfGrad (Du x)) =ᵐ[μHsB] g →
      ‖lam‖ * lpNorm u (pQB q) μHsB + Real.sqrt ‖lam‖ * lpNorm Du (pQB q) μHsB +
        lpNorm D2u (pQB q) μHsB + lpNorm Dp (pQB q) μHsB ≤
        C * (lpNorm F (pQB q) μHsB + lpNorm Dg (pQB q) μHsB +
          ‖lam‖ * lpNorm G (pQB q) μHsB)

private lemma flatStokesSolve_mono {q C₁ C₂ : ℝ} (h : C₁ ≤ C₂)
    (hs : FlatStokesSolve q C₁) : FlatStokesSolve q C₂ := by
  intro lam hlam F g Dg G hF hg hDg hG hgrad hdiv
  obtain ⟨u, Du, D2u, Dp, h1, h2, h3, m1, m2, m3, m4, hm, hd, hb⟩ :=
    hs lam hlam F g Dg G hF hg hDg hG hgrad hdiv
  have hnn : 0 ≤ lpNorm F (pQB q) μHsB + lpNorm Dg (pQB q) μHsB +
      ‖lam‖ * lpNorm G (pQB q) μHsB :=
    add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)
  exact ⟨u, Du, D2u, Dp, h1, h2, h3, m1, m2, m3, m4, hm, hd,
    hb.trans (mul_le_mul_of_nonneg_right h hnn)⟩

private lemma flatStokesApriori_mono {q C₁ C₂ : ℝ} (h : C₁ ≤ C₂)
    (ha : FlatStokesApriori q C₁) : FlatStokesApriori q C₂ := by
  intro lam hlam F u Du D2u Dp g Dg G h1 h2 h3 mF mu mDu mD2u mDp mg mDg mG hgrad hdiv hm hd
  have hnn : 0 ≤ lpNorm F (pQB q) μHsB + lpNorm Dg (pQB q) μHsB +
      ‖lam‖ * lpNorm G (pQB q) μHsB :=
    add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)
  exact (ha lam hlam F u Du D2u Dp g Dg G h1 h2 h3 mF mu mDu mD2u mDp mg mDg mG
    hgrad hdiv hm hd).trans (mul_le_mul_of_nonneg_right h hnn)

private lemma hasDivWithZeroNormalTraceOnHalfSpace_add {q : ℝ} (hq : 1 < q)
    {G₁ G₂ : Euclid3 → Vec3C} {g₁ g₂ : Euclid3 → ℂ}
    (hG₁ : MemLp G₁ (pQB q) μHsB) (hG₂ : MemLp G₂ (pQB q) μHsB)
    (hg₁ : MemLp g₁ (pQB q) μHsB) (hg₂ : MemLp g₂ (pQB q) μHsB)
    (h₁ : HasDivWithZeroNormalTraceOnHalfSpace G₁ g₁)
    (h₂ : HasDivWithZeroNormalTraceOnHalfSpace G₂ g₂) :
    HasDivWithZeroNormalTraceOnHalfSpace (fun x ↦ G₁ x + G₂ x) (fun x ↦ g₁ x + g₂ x) := by
  intro φ hφ
  have hiG (G : Euclid3 → Vec3C) (hG : MemLp G (pQB q) μHsB) :
      Integrable (fun x ↦ ∑ j : Fin 3, G x j * (partialDerivReal j φ x : ℂ)) μHsB := by
    simp_rw [Fin.sum_univ_three]
    exact (((integrable_mul_cc_bs hq (memLp_coord_bs hG 0) (hφ.partialDerivReal 0)).1).add
      ((integrable_mul_cc_bs hq (memLp_coord_bs hG 1) (hφ.partialDerivReal 1)).1)).add
      ((integrable_mul_cc_bs hq (memLp_coord_bs hG 2) (hφ.partialDerivReal 2)).1)
  have hL : (∫ x in halfSpace3, ∑ j : Fin 3, (G₁ x + G₂ x) j * (partialDerivReal j φ x : ℂ)) =
      (∫ x in halfSpace3, ∑ j : Fin 3, G₁ x j * (partialDerivReal j φ x : ℂ)) +
      ∫ x in halfSpace3, ∑ j : Fin 3, G₂ x j * (partialDerivReal j φ x : ℂ) := by
    rw [← integral_add (hiG G₁ hG₁) (hiG G₂ hG₂)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      simp [PiLp.add_apply, add_mul, Finset.sum_add_distrib])
  have hR : (∫ x in halfSpace3, (g₁ x + g₂ x) * (φ x : ℂ)) =
      (∫ x in halfSpace3, g₁ x * (φ x : ℂ)) + ∫ x in halfSpace3, g₂ x * (φ x : ℂ) := by
    rw [← integral_add (integrable_mul_cc_bs hq hg₁ hφ).1 (integrable_mul_cc_bs hq hg₂ hφ).1]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  rw [hL, hR, h₁ φ hφ, h₂ φ hφ]; ring

private lemma bentHalfSpace_stokes_apriori_core {q C_hs ε M : ℝ} {lam : ℂ}
    (hq : 1 < q) (hC : 0 < C_hs) (hap : FlatStokesApriori q C_hs)
    (hε : 0 < ε) (hε_le : ε ≤ min 1 (1 / (48 * C_hs))) (hM : 0 < M)
    (hlam_ge : (24 * C_hs * M) ^ 2 + 1 ≤ lam.re) {ψ : Euc2 → ℝ}
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M * ‖a - b‖)
    {F u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    {Dp : Euclid3 → Vec3C} {g : Euclid3 → ℂ} {Dg G : Euclid3 → Vec3C}
    (hhess : HasWeakSpatialHessVec halfSpace3 u Du D2u)
    (htrace : HasZeroDirichletTraceOn halfSpace3 q u Du)
    (hcurl : IsCurlFreeOn halfSpace3 Dp)
    (hF : MemLp F (pQB q) μHsB) (hu : MemLp u (pQB q) μHsB) (hDu : MemLp Du (pQB q) μHsB)
    (hD2u : MemLp D2u (pQB q) μHsB) (hDp : MemLp Dp (pQB q) μHsB)
    (hg : MemLp g (pQB q) μHsB) (hDg : MemLp Dg (pQB q) μHsB) (hG : MemLp G (pQB q) μHsB)
    (hgrad_g : HasWeakGradScalarOn halfSpace3 g Dg)
    (hdiv_G : HasDivWithZeroNormalTraceOnHalfSpace G g)
    (hmom : (fun x ↦ lam • u x - laplacianOfHess (D2u x) + Dp x -
      bentStokesLap ψ Du D2u x + bentStokesPres ψ Dp x) =ᵐ[μHsB] F)
    (hdiv : (fun x ↦ divOfGrad (Du x) - bentStokesDiv ψ Du x) =ᵐ[μHsB] g) :
    ‖lam‖ * lpNorm u (pQB q) μHsB + Real.sqrt ‖lam‖ * lpNorm Du (pQB q) μHsB +
      lpNorm D2u (pQB q) μHsB + lpNorm Dp (pQB q) μHsB ≤
      2 * C_hs * (lpNorm F (pQB q) μHsB + lpNorm Dg (pQB q) μHsB +
        ‖lam‖ * lpNorm G (pQB q) μHsB) := by
  have hlam : 0 < lam.re := lt_of_lt_of_le (by positivity) hlam_ge
  have hε1 : ε ≤ 1 := hε_le.trans (min_le_left _ _)
  obtain ⟨hlap_m, hpres_m, hdiv_m, hdg_m, hpot_m, hgrad_b, hdiv_b, _, _, _, _⟩ :=
    bentStokesPerturb_props hq hε hε1 hM hDψ_bd hDψ_lip hu hDu hD2u hDp hhess htrace
  have hpert_m : MemLp (fun x ↦ bentStokesLap ψ Du D2u x - bentStokesPres ψ Dp x) (pQB q) μHsB :=
    hlap_m.sub hpres_m
  have hmom_flat : (fun x ↦ lam • u x - laplacianOfHess (D2u x) + Dp x) =ᵐ[μHsB]
      fun x ↦ F x + (bentStokesLap ψ Du D2u x - bentStokesPres ψ Dp x) := by
    filter_upwards [hmom] with x hx; rw [← hx]; abel
  have hdiv_flat : (fun x ↦ divOfGrad (Du x)) =ᵐ[μHsB]
      fun x ↦ g x + bentStokesDiv ψ Du x := by
    filter_upwards [hdiv] with x hx; rw [← hx]; ring
  have hflat := hap lam hlam
    (fun x ↦ F x + (bentStokesLap ψ Du D2u x - bentStokesPres ψ Dp x)) u Du D2u Dp
    (fun x ↦ g x + bentStokesDiv ψ Du x) (fun x ↦ Dg x + bentStokesDivGrad ψ Du D2u x)
    (fun x ↦ G x + bentStokesDivPot ψ u x) hhess htrace hcurl (hF.add hpert_m) hu hDu hD2u hDp
    (hg.add hdiv_m) (hDg.add hdg_m) (hG.add hpot_m)
    (fun k ↦ (hgrad_g k).add (hgrad_b k))
    (hasDivWithZeroNormalTraceOnHalfSpace_add hq hG hpot_m hg hdiv_m hdiv_G hdiv_b)
    hmom_flat hdiv_flat
  have htri1 := lpNorm_add_le_bs hq hF hpert_m
  have htri2 := lpNorm_add_le_bs hq hDg hdg_m
  have htri3 := mul_le_mul_of_nonneg_left (lpNorm_add_le_bs hq hG hpot_m) (norm_nonneg lam)
  have hsum : lpNorm (fun x ↦ F x + (bentStokesLap ψ Du D2u x - bentStokesPres ψ Dp x))
      (pQB q) μHsB +
      lpNorm (fun x ↦ Dg x + bentStokesDivGrad ψ Du D2u x) (pQB q) μHsB +
      ‖lam‖ * lpNorm (fun x ↦ G x + bentStokesDivPot ψ u x) (pQB q) μHsB ≤
      (lpNorm F (pQB q) μHsB + lpNorm Dg (pQB q) μHsB + ‖lam‖ * lpNorm G (pQB q) μHsB) +
      (lpNorm (fun x ↦ bentStokesLap ψ Du D2u x - bentStokesPres ψ Dp x) (pQB q) μHsB +
        lpNorm (bentStokesDivGrad ψ Du D2u) (pQB q) μHsB +
        ‖lam‖ * lpNorm (bentStokesDivPot ψ u) (pQB q) μHsB) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum hC.le
  have hcontr := bentStokes_contraction_bound hq hC hε hε_le hM hlam_ge hDψ_bd hDψ_lip
    hu hDu hD2u hDp hhess htrace
  linarith

/-- **Bent half-space Stokes a priori estimate**: for $\|\nabla' \psi\|_\infty \le \varepsilon_0(q)$
and $\mathrm{Re}\,\lambda \ge \lambda_0(q, M)$, every $W^{2,q}_0 \times \dot W^{1,q}$ solution of
the bent half-space Stokes resolvent system satisfies a $\lambda$-uniform $L^q$ estimate. -/
theorem exists_bentHalfSpace_stokes_apriori {q : ℝ} (hq : 1 < q) :
    ∃ (ε₀ C : ℝ), 0 < ε₀ ∧ 0 < C ∧ ∀ {ε M : ℝ}, 0 < ε → ε ≤ ε₀ → 0 < M →
      ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ (lam : ℂ), lam₀ ≤ lam.re →
        ∀ {ψ : Euc2 → ℝ},
          (∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε) →
          (∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M * ‖a - b‖) →
          ∀ (F u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C)
            (Dp : Euclid3 → Vec3C) (g : Euclid3 → ℂ) (Dg G : Euclid3 → Vec3C),
            HasWeakSpatialHessVec halfSpace3 u Du D2u →
            HasZeroDirichletTraceOn halfSpace3 q u Du →
            IsCurlFreeOn halfSpace3 Dp →
            MemLp F (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp u (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp Du (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp D2u (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp Dp (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp g (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp Dg (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp G (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            HasWeakGradScalarOn halfSpace3 g Dg →
            HasDivWithZeroNormalTraceOnHalfSpace G g →
            (fun x ↦ lam • u x - laplacianOfHess (D2u x) + Dp x -
              bentStokesLap ψ Du D2u x + bentStokesPres ψ Dp x) =ᵐ[volume.restrict halfSpace3] F →
            (fun x ↦ divOfGrad (Du x) - bentStokesDiv ψ Du x) =ᵐ[volume.restrict halfSpace3] g →
            ‖lam‖ * lpNorm u (ENNReal.ofReal q) (volume.restrict halfSpace3) +
              Real.sqrt ‖lam‖ * lpNorm Du (ENNReal.ofReal q) (volume.restrict halfSpace3) +
              lpNorm D2u (ENNReal.ofReal q) (volume.restrict halfSpace3) +
              lpNorm Dp (ENNReal.ofReal q) (volume.restrict halfSpace3) ≤
              C * (lpNorm F (ENNReal.ofReal q) (volume.restrict halfSpace3) +
                lpNorm Dg (ENNReal.ofReal q) (volume.restrict halfSpace3) +
                ‖lam‖ * lpNorm G (ENNReal.ofReal q) (volume.restrict halfSpace3)) := by
  obtain ⟨C_hs, hC, hap⟩ := exists_halfSpace_stokes_apriori hq
  exact ⟨min 1 (1 / (48 * C_hs)), 2 * C_hs, by positivity, by positivity,
    fun {ε M} hε hε_le hM ↦ ⟨(24 * C_hs * M) ^ 2 + 1, by positivity,
      fun lam hlam_ge {ψ} hDψ_bd hDψ_lip F u Du D2u Dp g Dg G hhess htrace hcurl
        hF hu hDu hD2u hDp hg hDg hG hgrad_g hdiv_G hmom hdiv ↦
      bentHalfSpace_stokes_apriori_core hq hC hap hε hε_le hM hlam_ge hDψ_bd hDψ_lip
        hhess htrace hcurl hF hu hDu hD2u hDp hg hDg hG hgrad_g hdiv_G hmom hdiv⟩⟩

private lemma ae_eq_zero_of_lpNorm_zero_bs {E : Type*} [NormedAddCommGroup E] {q : ℝ} (hq : 1 < q)
    {f : Euclid3 → E} (hf : MemLp f (pQB q) μHsB) (h0 : lpNorm f (pQB q) μHsB = 0) :
    f =ᵐ[μHsB] 0 := by
  have hp0 : pQB q ≠ 0 := (lt_trans zero_lt_one (ofReal_q_gt_one_bs hq)).ne'
  have he : eLpNorm f (pQB q) μHsB = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hf.eLpNorm_ne_top
  exact (eLpNorm_eq_zero_iff hp0).mp he

private lemma ae_eq_of_bentHalfSpace_stokes_pair_core {q C_hs ε M : ℝ} {lam : ℂ}
    (hq : 1 < q) (hC : 0 < C_hs) (hap : FlatStokesApriori q C_hs)
    (hε : 0 < ε) (hε_le : ε ≤ min 1 (1 / (48 * C_hs))) (hM : 0 < M)
    (hlam_ge : (24 * C_hs * M) ^ 2 + 1 ≤ lam.re) {ψ : Euc2 → ℝ}
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M * ‖a - b‖)
    {F u₁ u₂ : Euclid3 → Vec3C} {Du₁ Du₂ : Euclid3 → Mat3C}
    {D2u₁ D2u₂ : Euclid3 → Hess3C} {Dp₁ Dp₂ : Euclid3 → Vec3C} {g : Euclid3 → ℂ}
    (hhess₁ : HasWeakSpatialHessVec halfSpace3 u₁ Du₁ D2u₁)
    (hhess₂ : HasWeakSpatialHessVec halfSpace3 u₂ Du₂ D2u₂)
    (htr₁ : HasZeroDirichletTraceOn halfSpace3 q u₁ Du₁)
    (htr₂ : HasZeroDirichletTraceOn halfSpace3 q u₂ Du₂)
    (hcurl₁ : IsCurlFreeOn halfSpace3 Dp₁) (hcurl₂ : IsCurlFreeOn halfSpace3 Dp₂)
    (hu₁ : MemLp u₁ (pQB q) μHsB) (hu₂ : MemLp u₂ (pQB q) μHsB)
    (hDu₁ : MemLp Du₁ (pQB q) μHsB) (hDu₂ : MemLp Du₂ (pQB q) μHsB)
    (hD2u₁ : MemLp D2u₁ (pQB q) μHsB) (hD2u₂ : MemLp D2u₂ (pQB q) μHsB)
    (hDp₁ : MemLp Dp₁ (pQB q) μHsB) (hDp₂ : MemLp Dp₂ (pQB q) μHsB)
    (hmom₁ : (fun x ↦ lam • u₁ x - laplacianOfHess (D2u₁ x) + Dp₁ x -
      bentStokesLap ψ Du₁ D2u₁ x + bentStokesPres ψ Dp₁ x) =ᵐ[μHsB] F)
    (hmom₂ : (fun x ↦ lam • u₂ x - laplacianOfHess (D2u₂ x) + Dp₂ x -
      bentStokesLap ψ Du₂ D2u₂ x + bentStokesPres ψ Dp₂ x) =ᵐ[μHsB] F)
    (hdiv₁ : (fun x ↦ divOfGrad (Du₁ x) - bentStokesDiv ψ Du₁ x) =ᵐ[μHsB] g)
    (hdiv₂ : (fun x ↦ divOfGrad (Du₂ x) - bentStokesDiv ψ Du₂ x) =ᵐ[μHsB] g) :
    u₁ =ᵐ[μHsB] u₂ ∧ Du₁ =ᵐ[μHsB] Du₂ ∧ D2u₁ =ᵐ[μHsB] D2u₂ ∧ Dp₁ =ᵐ[μHsB] Dp₂ := by
  have hmom_d : (fun x ↦ lam • (u₁ x - u₂ x) - laplacianOfHess (D2u₁ x - D2u₂ x) +
      (Dp₁ x - Dp₂ x) - bentStokesLap ψ (fun x ↦ Du₁ x - Du₂ x) (fun x ↦ D2u₁ x - D2u₂ x) x +
      bentStokesPres ψ (fun x ↦ Dp₁ x - Dp₂ x) x) =ᵐ[μHsB] 0 := by
    filter_upwards [hmom₁, hmom₂] with x h1 h2
    simp only [bentStokesLap_sub, bentStokesPres_sub, Pi.zero_apply, smul_sub,
      laplacianOfHess_sub]
    have hsub := sub_eq_zero.mpr (h1.trans h2.symm)
    rw [← hsub]; abel
  have hdiv_d : (fun x ↦ divOfGrad (Du₁ x - Du₂ x) -
      bentStokesDiv ψ (fun x ↦ Du₁ x - Du₂ x) x) =ᵐ[μHsB] 0 := by
    filter_upwards [hdiv₁, hdiv₂] with x h1 h2
    simp only [bentStokesDiv_sub, Pi.zero_apply, divOfGrad_sub]
    have hsub := sub_eq_zero.mpr (h1.trans h2.symm)
    rw [← hsub]; ring
  have hbd := bentHalfSpace_stokes_apriori_core hq hC hap hε hε_le hM hlam_ge hDψ_bd hDψ_lip
    (u := fun x ↦ u₁ x - u₂ x) (Du := fun x ↦ Du₁ x - Du₂ x)
    (D2u := fun x ↦ D2u₁ x - D2u₂ x) (Dp := fun x ↦ Dp₁ x - Dp₂ x)
    (hhess₁.sub hhess₂) (hasZeroDirichletTraceOn_sub_bs hq hu₁ hu₂ hDu₁ hDu₂ hhess₁.1 hhess₂.1
      htr₁ htr₂)
    (isCurlFreeOn_sub_bs hq hDp₁ hDp₂ hcurl₁ hcurl₂)
    MemLp.zero (hu₁.sub hu₂) (hDu₁.sub hDu₂) (hD2u₁.sub hD2u₂) (hDp₁.sub hDp₂)
    MemLp.zero MemLp.zero MemLp.zero
    (fun _ ↦ ⟨hasMultiIndexWeakDeriv_zero_fun _ _, hasMultiIndexWeakDeriv_zero_fun _ _⟩)
    hasDivWithZeroNormalTraceOnHalfSpace_zero hmom_d hdiv_d
  simp only [lpNorm_zero_bs, mul_zero, add_zero] at hbd
  have hlam_re : 0 < lam.re := lt_of_lt_of_le (by positivity) hlam_ge
  have hlam_pos : 0 < ‖lam‖ := lt_of_lt_of_le hlam_re (Complex.re_le_norm lam)
  have hsqrt_pos : 0 < Real.sqrt ‖lam‖ := Real.sqrt_pos.mpr hlam_pos
  have hn1 : 0 ≤ ‖lam‖ * lpNorm (fun x ↦ u₁ x - u₂ x) (pQB q) μHsB :=
    mul_nonneg hlam_pos.le ENNReal.toReal_nonneg
  have hn2 : 0 ≤ Real.sqrt ‖lam‖ * lpNorm (fun x ↦ Du₁ x - Du₂ x) (pQB q) μHsB :=
    mul_nonneg hsqrt_pos.le ENNReal.toReal_nonneg
  have hn3 : 0 ≤ lpNorm (fun x ↦ D2u₁ x - D2u₂ x) (pQB q) μHsB := ENNReal.toReal_nonneg
  have hn4 : 0 ≤ lpNorm (fun x ↦ Dp₁ x - Dp₂ x) (pQB q) μHsB := ENNReal.toReal_nonneg
  have hz1 : lpNorm (fun x ↦ u₁ x - u₂ x) (pQB q) μHsB = 0 := by nlinarith
  have hz2 : lpNorm (fun x ↦ Du₁ x - Du₂ x) (pQB q) μHsB = 0 := by nlinarith
  have hz3 : lpNorm (fun x ↦ D2u₁ x - D2u₂ x) (pQB q) μHsB = 0 := by linarith
  have hz4 : lpNorm (fun x ↦ Dp₁ x - Dp₂ x) (pQB q) μHsB = 0 := by linarith
  refine ⟨(ae_eq_zero_of_lpNorm_zero_bs hq (hu₁.sub hu₂) hz1).mono fun _ h ↦ sub_eq_zero.mp h,
    (ae_eq_zero_of_lpNorm_zero_bs hq (hDu₁.sub hDu₂) hz2).mono fun _ h ↦ sub_eq_zero.mp h,
    (ae_eq_zero_of_lpNorm_zero_bs hq (hD2u₁.sub hD2u₂) hz3).mono fun _ h ↦ sub_eq_zero.mp h,
    (ae_eq_zero_of_lpNorm_zero_bs hq (hDp₁.sub hDp₂) hz4).mono fun _ h ↦ sub_eq_zero.mp h⟩

private lemma lpNorm_laplacian_le_bs {q : ℝ} (hq : 1 < q) {H : Euclid3 → Hess3C}
    (hH : MemLp H (pQB q) μHsB) :
    MemLp (fun x ↦ laplacianOfHess (H x)) (pQB q) μHsB ∧
      lpNorm (fun x ↦ laplacianOfHess (H x)) (pQB q) μHsB ≤ 9 * lpNorm H (pQB q) μHsB := by
  have hj (j : Fin 3) :
      MemLp (fun x ↦ laplacianOfHess (H x) j) (pQB q) μHsB ∧
        lpNorm (fun x ↦ laplacianOfHess (H x) j) (pQB q) μHsB ≤ 3 * lpNorm H (pQB q) μHsB := by
    have heq : (fun x ↦ laplacianOfHess (H x) j) =
        fun x ↦ (H x (j, 0, 0) + H x (j, 1, 1)) + H x (j, 2, 2) := by
      ext x
      change ∑ k : Fin 3, H x (j, k, k) = (H x (j, 0, 0) + H x (j, 1, 1)) + H x (j, 2, 2)
      simp [Fin.sum_univ_three]
    rw [heq]
    have h0 := memLp_coord_bs hH (j, 0, 0)
    have h1 := memLp_coord_bs hH (j, 1, 1)
    have h2 := memLp_coord_bs hH (j, 2, 2)
    have h01 : MemLp (fun x ↦ H x (j, 0, 0) + H x (j, 1, 1)) (pQB q) μHsB := h0.add h1
    refine ⟨h01.add h2, ?_⟩
    have b1 := lpNorm_add_le_bs hq h0 h1
    have b2 := lpNorm_add_le_bs hq h01 h2
    linarith [lpNorm_coord_le_bs hH (j, 0, 0), lpNorm_coord_le_bs hH (j, 1, 1),
      lpNorm_coord_le_bs hH (j, 2, 2)]
  refine ⟨memLp_toLp_fin3_bs fun j ↦ (hj j).1, ?_⟩
  have h := lpNorm_toLp_fin3_le_bs hq fun j ↦ (hj j).1
  simp only [Fin.sum_univ_three] at h
  have heq : (fun x ↦ laplacianOfHess (H x)) =
      fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ laplacianOfHess (H x) j := by ext x j; rfl
  rw [heq]; linarith [(hj 0).2, (hj 1).2, (hj 2).2]

private lemma lpNorm_divOfGrad_le_bs {q : ℝ} (hq : 1 < q) {D : Euclid3 → Mat3C}
    (hD : MemLp D (pQB q) μHsB) :
    MemLp (fun x ↦ divOfGrad (D x)) (pQB q) μHsB ∧
      lpNorm (fun x ↦ divOfGrad (D x)) (pQB q) μHsB ≤ 3 * lpNorm D (pQB q) μHsB := by
  have heq : (fun x ↦ divOfGrad (D x)) = fun x ↦ (D x (0, 0) + D x (1, 1)) + D x (2, 2) := by
    ext x
    change ∑ k : Fin 3, D x (k, k) = (D x (0, 0) + D x (1, 1)) + D x (2, 2)
    simp [Fin.sum_univ_three]
  rw [heq]
  have h0 := memLp_coord_bs hD (0, 0)
  have h1 := memLp_coord_bs hD (1, 1)
  have h2 := memLp_coord_bs hD (2, 2)
  have h01 : MemLp (fun x ↦ D x (0, 0) + D x (1, 1)) (pQB q) μHsB := h0.add h1
  refine ⟨h01.add h2, ?_⟩
  have b1 := lpNorm_add_le_bs hq h0 h1
  have b2 := lpNorm_add_le_bs hq h01 h2
  linarith [lpNorm_coord_le_bs hD (0, 0), lpNorm_coord_le_bs hD (1, 1),
    lpNorm_coord_le_bs hD (2, 2)]

private lemma lpNorm_smul_le_bs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {q : ℝ} (lam : ℂ) {f : Euclid3 → E} :
    lpNorm (fun x ↦ lam • f x) (pQB q) μHsB = ‖lam‖ * lpNorm f (pQB q) μHsB := by
  change (eLpNorm (fun x ↦ lam • f x) (pQB q) μHsB).toReal =
    ‖lam‖ * (eLpNorm f (pQB q) μHsB).toReal
  change (eLpNorm (lam • f) (pQB q) μHsB).toReal = ‖lam‖ * (eLpNorm f (pQB q) μHsB).toReal
  rw [eLpNorm_const_smul lam f (pQB q) μHsB, ENNReal.toReal_mul, ← ofReal_norm,
    ENNReal.toReal_ofReal (norm_nonneg lam)]

private lemma bentHalfSpace_stokes_picard_core {q C_hs ε M : ℝ} {lam : ℂ}
    (hq : 1 < q) (hC : 0 < C_hs) (hsolve : FlatStokesSolve q C_hs)
    (hap : FlatStokesApriori q C_hs)
    (hε : 0 < ε) (hε_le : ε ≤ min 1 (1 / (48 * C_hs))) (hM : 0 < M)
    (hlam_ge : (24 * C_hs * M) ^ 2 + 1 ≤ lam.re) {ψ : Euc2 → ℝ}
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M * ‖a - b‖)
    {F : Euclid3 → Vec3C} {g : Euclid3 → ℂ} {Dg G : Euclid3 → Vec3C}
    (hF : MemLp F (pQB q) μHsB) (hg : MemLp g (pQB q) μHsB)
    (hDg : MemLp Dg (pQB q) μHsB) (hG : MemLp G (pQB q) μHsB)
    (hgrad_g : HasWeakGradScalarOn halfSpace3 g Dg)
    (hdiv_G : HasDivWithZeroNormalTraceOnHalfSpace G g) :
    ∃ (un : ℕ → Euclid3 → Vec3C) (Dun : ℕ → Euclid3 → Mat3C) (D2un : ℕ → Euclid3 → Hess3C)
      (Dpn : ℕ → Euclid3 → Vec3C)
      (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C)
      (Dp : Euclid3 → Vec3C),
      un 0 = 0 ∧ Dun 0 = 0 ∧ D2un 0 = 0 ∧ Dpn 0 = 0 ∧
      (∀ n, HasWeakSpatialHessVec halfSpace3 (un n) (Dun n) (D2un n) ∧
        HasZeroDirichletTraceOn halfSpace3 q (un n) (Dun n) ∧
        IsCurlFreeOn halfSpace3 (Dpn n) ∧
        MemLp (un n) (pQB q) μHsB ∧ MemLp (Dun n) (pQB q) μHsB ∧
        MemLp (D2un n) (pQB q) μHsB ∧ MemLp (Dpn n) (pQB q) μHsB) ∧
      (∀ n, (fun x ↦ lam • un (n + 1) x - laplacianOfHess (D2un (n + 1) x) + Dpn (n + 1) x)
          =ᵐ[μHsB]
          (fun x ↦ F x + (bentStokesLap ψ (Dun n) (D2un n) x - bentStokesPres ψ (Dpn n) x)) ∧
        (fun x ↦ divOfGrad (Dun (n + 1) x)) =ᵐ[μHsB]
          fun x ↦ g x + bentStokesDiv ψ (Dun n) x) ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ un n x - u x) (pQB q) μHsB) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ Dun n x - Du x) (pQB q) μHsB) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ D2un n x - D2u x) (pQB q) μHsB) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ Dpn n x - Dp x) (pQB q) μHsB) atTop (𝓝 0) ∧
      HasWeakSpatialHessVec halfSpace3 u Du D2u ∧
      HasZeroDirichletTraceOn halfSpace3 q u Du ∧
      IsCurlFreeOn halfSpace3 Dp ∧
      MemLp u (pQB q) μHsB ∧ MemLp Du (pQB q) μHsB ∧
      MemLp D2u (pQB q) μHsB ∧ MemLp Dp (pQB q) μHsB ∧
      (fun x ↦ lam • u x - laplacianOfHess (D2u x) + Dp x -
        bentStokesLap ψ Du D2u x + bentStokesPres ψ Dp x) =ᵐ[μHsB] F ∧
      (fun x ↦ divOfGrad (Du x) - bentStokesDiv ψ Du x) =ᵐ[μHsB] g ∧
      ‖lam‖ * lpNorm u (pQB q) μHsB + Real.sqrt ‖lam‖ * lpNorm Du (pQB q) μHsB +
        lpNorm D2u (pQB q) μHsB + lpNorm Dp (pQB q) μHsB ≤
        2 * C_hs * (lpNorm F (pQB q) μHsB + lpNorm Dg (pQB q) μHsB +
          ‖lam‖ * lpNorm G (pQB q) μHsB) := by
  have hlam : 0 < lam.re := lt_of_lt_of_le (by positivity) hlam_ge
  have hlam_pos : 0 < ‖lam‖ := lt_of_lt_of_le hlam (Complex.re_le_norm lam)
  have hsqrt_pos : 0 < Real.sqrt ‖lam‖ := Real.sqrt_pos.mpr hlam_pos
  have hε1 : ε ≤ 1 := hε_le.trans (min_le_left _ _)
  let State := {t : (Euclid3 → Vec3C) × (Euclid3 → Mat3C) × (Euclid3 → Hess3C) ×
      (Euclid3 → Vec3C) //
    HasWeakSpatialHessVec halfSpace3 t.1 t.2.1 t.2.2.1 ∧
    HasZeroDirichletTraceOn halfSpace3 q t.1 t.2.1 ∧ IsCurlFreeOn halfSpace3 t.2.2.2 ∧
    MemLp t.1 (pQB q) μHsB ∧ MemLp t.2.1 (pQB q) μHsB ∧
    MemLp t.2.2.1 (pQB q) μHsB ∧ MemLp t.2.2.2 (pQB q) μHsB}
  let s0 : State := ⟨(0, 0, 0, 0), hasWeakSpatialHessVec_zero_bs halfSpace3,
    hasZeroDirichletTraceOn_zero_bs hq, isCurlFreeOn_zero halfSpace3,
    MemLp.zero, MemLp.zero, MemLp.zero, MemLp.zero⟩
  have hnext (s : State) : ∃ s' : State,
      (fun x ↦ lam • s'.1.1 x - laplacianOfHess (s'.1.2.2.1 x) + s'.1.2.2.2 x) =ᵐ[μHsB]
        (fun x ↦ F x + (bentStokesLap ψ s.1.2.1 s.1.2.2.1 x -
          bentStokesPres ψ s.1.2.2.2 x)) ∧
      (fun x ↦ divOfGrad (s'.1.2.1 x)) =ᵐ[μHsB] (fun x ↦ g x + bentStokesDiv ψ s.1.2.1 x) ∧
      ‖lam‖ * lpNorm s'.1.1 (pQB q) μHsB + Real.sqrt ‖lam‖ * lpNorm s'.1.2.1 (pQB q) μHsB +
        lpNorm s'.1.2.2.1 (pQB q) μHsB + lpNorm s'.1.2.2.2 (pQB q) μHsB ≤
        C_hs * (lpNorm (fun x ↦ F x + (bentStokesLap ψ s.1.2.1 s.1.2.2.1 x -
            bentStokesPres ψ s.1.2.2.2 x)) (pQB q) μHsB +
          lpNorm (fun x ↦ Dg x + bentStokesDivGrad ψ s.1.2.1 s.1.2.2.1 x) (pQB q) μHsB +
          ‖lam‖ * lpNorm (fun x ↦ G x + bentStokesDivPot ψ s.1.1 x) (pQB q) μHsB) := by
    obtain ⟨hlap_m, hpres_m, hdiv_m, hdg_m, hpot_m, hgrad_b, hdiv_b, _, _, _, _⟩ :=
      bentStokesPerturb_props hq hε hε1 hM hDψ_bd hDψ_lip
        s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2 s.2.1 s.2.2.1
    obtain ⟨u', Du', D2u', Dp', h1, h2, h3, m1, m2, m3, m4, hmom', hdiv', hbd'⟩ :=
      hsolve lam hlam _ _ _ _ (hF.add (hlap_m.sub hpres_m)) (hg.add hdiv_m)
        (hDg.add hdg_m) (hG.add hpot_m) (fun k ↦ (hgrad_g k).add (hgrad_b k))
        (hasDivWithZeroNormalTraceOnHalfSpace_add hq hG hpot_m hg hdiv_m hdiv_G hdiv_b)
    exact ⟨⟨(u', Du', D2u', Dp'), h1, h2, h3, m1, m2, m3, m4⟩, hmom', hdiv', hbd'⟩
  choose step hstep_mom hstep_div hstep_bd using hnext
  let seq (n : ℕ) : State := step^[n] s0
  let un (n : ℕ) := (seq n).1.1; let Dun (n : ℕ) := (seq n).1.2.1
  let D2un (n : ℕ) := (seq n).1.2.2.1; let Dpn (n : ℕ) := (seq n).1.2.2.2
  have hmom_n (n : ℕ) : (fun x ↦ lam • un (n + 1) x - laplacianOfHess (D2un (n + 1) x) +
      Dpn (n + 1) x) =ᵐ[μHsB]
      fun x ↦ F x + (bentStokesLap ψ (Dun n) (D2un n) x - bentStokesPres ψ (Dpn n) x) := by
    simpa only [un, Dun, D2un, Dpn, seq, Function.iterate_succ_apply'] using hstep_mom (seq n)
  have hdiv_n (n : ℕ) : (fun x ↦ divOfGrad (Dun (n + 1) x)) =ᵐ[μHsB]
      fun x ↦ g x + bentStokesDiv ψ (Dun n) x := by
    simpa only [un, Dun, D2un, Dpn, seq, Function.iterate_succ_apply'] using hstep_div (seq n)
  let N (v : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C) (D2v : Euclid3 → Hess3C)
      (P : Euclid3 → Vec3C) : ℝ :=
    ‖lam‖ * lpNorm v (pQB q) μHsB + Real.sqrt ‖lam‖ * lpNorm Dv (pQB q) μHsB +
      lpNorm D2v (pQB q) μHsB + lpNorm P (pQB q) μHsB
  let R₀ : ℝ := C_hs * (lpNorm F (pQB q) μHsB + lpNorm Dg (pQB q) μHsB +
    ‖lam‖ * lpNorm G (pQB q) μHsB)
  have hstep0 : N (fun x ↦ un 1 x - un 0 x) (fun x ↦ Dun 1 x - Dun 0 x)
      (fun x ↦ D2un 1 x - D2un 0 x) (fun x ↦ Dpn 1 x - Dpn 0 x) ≤ R₀ := by
    simpa only [N, R₀, un, Dun, D2un, Dpn, seq, s0, Function.iterate_zero_apply,
      Function.iterate_one, Pi.zero_apply, sub_zero, bentStokesLap_zero, bentStokesPres_zero,
      bentStokesDivGrad_zero, bentStokesDivPot_zero, add_zero] using hstep_bd s0
  have hstep_rec (n : ℕ) :
      N (fun x ↦ un (n + 2) x - un (n + 1) x) (fun x ↦ Dun (n + 2) x - Dun (n + 1) x)
        (fun x ↦ D2un (n + 2) x - D2un (n + 1) x) (fun x ↦ Dpn (n + 2) x - Dpn (n + 1) x) ≤
      (1 / 2 : ℝ) * N (fun x ↦ un (n + 1) x - un n x) (fun x ↦ Dun (n + 1) x - Dun n x)
        (fun x ↦ D2un (n + 1) x - D2un n x) (fun x ↦ Dpn (n + 1) x - Dpn n x) := by
    set du := fun x ↦ un (n + 1) x - un n x
    set dDu := fun x ↦ Dun (n + 1) x - Dun n x
    set dD2u := fun x ↦ D2un (n + 1) x - D2un n x
    set dDp := fun x ↦ Dpn (n + 1) x - Dpn n x
    have hdu_m : MemLp du (pQB q) μHsB := (seq (n + 1)).2.2.2.2.1.sub (seq n).2.2.2.2.1
    have hdDu_m : MemLp dDu (pQB q) μHsB := (seq (n + 1)).2.2.2.2.2.1.sub (seq n).2.2.2.2.2.1
    have hdD2u_m : MemLp dD2u (pQB q) μHsB :=
      (seq (n + 1)).2.2.2.2.2.2.1.sub (seq n).2.2.2.2.2.2.1
    have hdDp_m : MemLp dDp (pQB q) μHsB :=
      (seq (n + 1)).2.2.2.2.2.2.2.sub (seq n).2.2.2.2.2.2.2
    have hhess_d := (seq (n + 1)).2.1.sub (seq n).2.1
    have htr_d := hasZeroDirichletTraceOn_sub_bs hq (seq (n + 1)).2.2.2.2.1 (seq n).2.2.2.2.1
      (seq (n + 1)).2.2.2.2.2.1 (seq n).2.2.2.2.2.1 (seq (n + 1)).2.1.1 (seq n).2.1.1
      (seq (n + 1)).2.2.1 (seq n).2.2.1
    obtain ⟨hlap_m, hpres_m, hdiv_m, hdg_m, hpot_m, hgrad_b, hdiv_b, _, _, _, _⟩ :=
      bentStokesPerturb_props hq hε hε1 hM hDψ_bd hDψ_lip hdu_m hdDu_m hdD2u_m hdDp_m hhess_d htr_d
    have hmom_diff : (fun x ↦ lam • (un (n + 2) x - un (n + 1) x) -
        laplacianOfHess (D2un (n + 2) x - D2un (n + 1) x) + (Dpn (n + 2) x - Dpn (n + 1) x))
        =ᵐ[μHsB] fun x ↦ bentStokesLap ψ dDu dD2u x - bentStokesPres ψ dDp x := by
      filter_upwards [hmom_n (n + 1), hmom_n n] with x h1 h2
      have h1' : lam • un (n + 2) x - laplacianOfHess (D2un (n + 2) x) + Dpn (n + 2) x =
          F x + (bentStokesLap ψ (Dun (n + 1)) (D2un (n + 1)) x -
            bentStokesPres ψ (Dpn (n + 1)) x) := h1
      have h2' : lam • un (n + 1) x - laplacianOfHess (D2un (n + 1) x) + Dpn (n + 1) x =
          F x + (bentStokesLap ψ (Dun n) (D2un n) x - bentStokesPres ψ (Dpn n) x) := h2
      calc lam • (un (n + 2) x - un (n + 1) x) -
            laplacianOfHess (D2un (n + 2) x - D2un (n + 1) x) +
            (Dpn (n + 2) x - Dpn (n + 1) x)
          = (lam • un (n + 2) x - laplacianOfHess (D2un (n + 2) x) + Dpn (n + 2) x) -
            (lam • un (n + 1) x - laplacianOfHess (D2un (n + 1) x) + Dpn (n + 1) x) := by
            simp only [smul_sub, laplacianOfHess_sub]; abel
        _ = bentStokesLap ψ dDu dD2u x - bentStokesPres ψ dDp x := by
            rw [h1', h2']; simp only [dDu, dD2u, dDp, bentStokesLap_sub, bentStokesPres_sub]; abel
    have hdiv_diff : (fun x ↦ divOfGrad (Dun (n + 2) x - Dun (n + 1) x)) =ᵐ[μHsB]
        bentStokesDiv ψ dDu := by
      filter_upwards [hdiv_n (n + 1), hdiv_n n] with x h1 h2
      have h1' : divOfGrad (Dun (n + 2) x) = g x + bentStokesDiv ψ (Dun (n + 1)) x := h1
      have h2' : divOfGrad (Dun (n + 1) x) = g x + bentStokesDiv ψ (Dun n) x := h2
      simp only [dDu, bentStokesDiv_sub, divOfGrad_sub, h1', h2']; ring
    have hap_d := hap lam hlam _ _ _ _ _ _ _ _
      ((seq (n + 2)).2.1.sub (seq (n + 1)).2.1)
      (hasZeroDirichletTraceOn_sub_bs hq (seq (n + 2)).2.2.2.2.1 (seq (n + 1)).2.2.2.2.1
        (seq (n + 2)).2.2.2.2.2.1 (seq (n + 1)).2.2.2.2.2.1 (seq (n + 2)).2.1.1
        (seq (n + 1)).2.1.1 (seq (n + 2)).2.2.1 (seq (n + 1)).2.2.1)
      (isCurlFreeOn_sub_bs hq (seq (n + 2)).2.2.2.2.2.2.2 (seq (n + 1)).2.2.2.2.2.2.2
        (seq (n + 2)).2.2.2.1 (seq (n + 1)).2.2.2.1)
      (hlap_m.sub hpres_m)
      ((seq (n + 2)).2.2.2.2.1.sub (seq (n + 1)).2.2.2.2.1)
      ((seq (n + 2)).2.2.2.2.2.1.sub (seq (n + 1)).2.2.2.2.2.1)
      ((seq (n + 2)).2.2.2.2.2.2.1.sub (seq (n + 1)).2.2.2.2.2.2.1)
      ((seq (n + 2)).2.2.2.2.2.2.2.sub (seq (n + 1)).2.2.2.2.2.2.2)
      hdiv_m hdg_m hpot_m hgrad_b hdiv_b hmom_diff hdiv_diff
    exact hap_d.trans (bentStokes_contraction_bound hq hC hε hε_le hM hlam_ge hDψ_bd hDψ_lip
      hdu_m hdDu_m hdD2u_m hdDp_m hhess_d htr_d)
  have hgeom (n : ℕ) :
      N (fun x ↦ un (n + 1) x - un n x) (fun x ↦ Dun (n + 1) x - Dun n x)
        (fun x ↦ D2un (n + 1) x - D2un n x) (fun x ↦ Dpn (n + 1) x - Dpn n x) ≤
      R₀ * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simpa using hstep0
    | succ k ih =>
      calc N _ _ _ _ ≤ (1 / 2 : ℝ) * N _ _ _ _ := hstep_rec k
        _ ≤ (1 / 2 : ℝ) * (R₀ * (1 / 2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = R₀ * (1 / 2 : ℝ) ^ (k + 1) := by ring
  have hgeom_split (n : ℕ) :
      lpNorm (fun x ↦ un (n + 1) x - un n x) (pQB q) μHsB ≤ (R₀ / ‖lam‖) * (1 / 2 : ℝ) ^ n ∧
      lpNorm (fun x ↦ Dun (n + 1) x - Dun n x) (pQB q) μHsB ≤
        (R₀ / Real.sqrt ‖lam‖) * (1 / 2 : ℝ) ^ n ∧
      lpNorm (fun x ↦ D2un (n + 1) x - D2un n x) (pQB q) μHsB ≤ R₀ * (1 / 2 : ℝ) ^ n ∧
      lpNorm (fun x ↦ Dpn (n + 1) x - Dpn n x) (pQB q) μHsB ≤ R₀ * (1 / 2 : ℝ) ^ n := by
    have hnn1 : 0 ≤ ‖lam‖ * lpNorm (fun x ↦ un (n + 1) x - un n x) (pQB q) μHsB :=
      mul_nonneg hlam_pos.le ENNReal.toReal_nonneg
    have hnn2 : 0 ≤ Real.sqrt ‖lam‖ * lpNorm (fun x ↦ Dun (n + 1) x - Dun n x) (pQB q) μHsB :=
      mul_nonneg hsqrt_pos.le ENNReal.toReal_nonneg
    have hnn3 : 0 ≤ lpNorm (fun x ↦ D2un (n + 1) x - D2un n x) (pQB q) μHsB :=
      ENNReal.toReal_nonneg
    have hnn4 : 0 ≤ lpNorm (fun x ↦ Dpn (n + 1) x - Dpn n x) (pQB q) μHsB :=
      ENNReal.toReal_nonneg
    have hg_n := hgeom n
    refine ⟨?_, ?_, by linarith, by linarith⟩
    · rw [div_mul_eq_mul_div, le_div_iff₀' hlam_pos]; linarith
    · rw [div_mul_eq_mul_div, le_div_iff₀' hsqrt_pos]; linarith
  obtain ⟨u, hu_m, htu, _⟩ :=
    exists_limit_of_geom_bs hq (fun n ↦ (seq n).2.2.2.2.1) (fun n ↦ (hgeom_split n).1)
  obtain ⟨Du, hDu_m, htDu, _⟩ :=
    exists_limit_of_geom_bs hq (fun n ↦ (seq n).2.2.2.2.2.1) (fun n ↦ (hgeom_split n).2.1)
  obtain ⟨D2u, hD2u_m, htD2u, _⟩ :=
    exists_limit_of_geom_bs hq (fun n ↦ (seq n).2.2.2.2.2.2.1) (fun n ↦ (hgeom_split n).2.2.1)
  obtain ⟨Dp, hDp_m, htDp, _⟩ :=
    exists_limit_of_geom_bs hq (fun n ↦ (seq n).2.2.2.2.2.2.2) (fun n ↦ (hgeom_split n).2.2.2)
  have htu_c (j : Fin 3) :
      Tendsto (fun n ↦ lpNorm (fun x ↦ un n x j - u x j) (pQB q) μHsB) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
      (fun n ↦ lpNorm_coord_le_bs ((seq n).2.2.2.2.1.sub hu_m) j) htu
  have htDu_c (j k : Fin 3) :
      Tendsto (fun n ↦ lpNorm (fun x ↦ Dun n x (j, k) - Du x (j, k)) (pQB q) μHsB) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
      (fun n ↦ lpNorm_coord_le_bs ((seq n).2.2.2.2.2.1.sub hDu_m) (j, k)) htDu
  have htD2u_c (j k l : Fin 3) :
      Tendsto (fun n ↦ lpNorm (fun x ↦ D2un n x (j, k, l) - D2u x (j, k, l)) (pQB q) μHsB)
        atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
      (fun n ↦ lpNorm_coord_le_bs ((seq n).2.2.2.2.2.2.1.sub hD2u_m) (j, k, l)) htD2u
  have hhess : HasWeakSpatialHessVec halfSpace3 u Du D2u := by
    refine ⟨fun j k ↦ hasComplexWeakDeriv_of_tendsto_bs hq
        (fun n ↦ memLp_coord_bs (seq n).2.2.2.2.1 j)
        (fun n ↦ memLp_coord_bs (seq n).2.2.2.2.2.1 (j, k))
        (memLp_coord_bs hu_m j) (memLp_coord_bs hDu_m (j, k))
        (fun n ↦ (seq n).2.1.1 j k) (htu_c j) (htDu_c j k),
      fun j k l ↦ ⟨hasComplexWeakDeriv_of_tendsto_bs hq
        (fun n ↦ memLp_coord_bs (seq n).2.2.2.2.1 j)
        (fun n ↦ memLp_coord_bs (seq n).2.2.2.2.2.2.1 (j, k, l))
        (memLp_coord_bs hu_m j) (memLp_coord_bs hD2u_m (j, k, l))
        (fun n ↦ ((seq n).2.1.2 j k l).1) (htu_c j) (htD2u_c j k l),
      hasComplexWeakDeriv_of_tendsto_bs hq
        (fun n ↦ memLp_coord_bs (seq n).2.2.2.2.2.1 (j, k))
        (fun n ↦ memLp_coord_bs (seq n).2.2.2.2.2.2.1 (j, k, l))
        (memLp_coord_bs hDu_m (j, k)) (memLp_coord_bs hD2u_m (j, k, l))
        (fun n ↦ ((seq n).2.1.2 j k l).2) (htDu_c j k) (htD2u_c j k l)⟩⟩
  have htrace : HasZeroDirichletTraceOn halfSpace3 q u Du :=
    hasZeroDirichletTraceOn_of_tendsto_bs hq (fun n ↦ (seq n).2.2.2.2.1)
      (fun n ↦ (seq n).2.2.2.2.2.1) hu_m hDu_m hhess.1 (fun n ↦ (seq n).2.2.1) htu htDu
  have hcurl : IsCurlFreeOn halfSpace3 Dp :=
    isCurlFreeOn_of_tendsto_bs hq (fun n ↦ (seq n).2.2.2.2.2.2.2) hDp_m
      (fun n ↦ (seq n).2.2.2.1) htDp
  obtain ⟨hlap_m, hpres_m, hdiv_m, _, _, _, _, _, _, _, _⟩ :=
    bentStokesPerturb_props hq hε hε1 hM hDψ_bd hDψ_lip hu_m hDu_m hD2u_m hDp_m hhess htrace
  have hmom_lim : (fun x ↦ lam • u x - laplacianOfHess (D2u x) + Dp x -
      bentStokesLap ψ Du D2u x + bentStokesPres ψ Dp x) =ᵐ[μHsB] F := by
    let lhsN (n : ℕ) := fun x ↦ lam • un (n + 1) x - laplacianOfHess (D2un (n + 1) x) +
      Dpn (n + 1) x
    let rhsN (n : ℕ) := fun x ↦ F x + (bentStokesLap ψ (Dun n) (D2un n) x -
      bentStokesPres ψ (Dpn n) x)
    let lhsL := fun x ↦ lam • u x - laplacianOfHess (D2u x) + Dp x
    let rhsL := fun x ↦ F x + (bentStokesLap ψ Du D2u x - bentStokesPres ψ Dp x)
    have hlhs_m (n : ℕ) : MemLp (lhsN n) (pQB q) μHsB :=
      (((seq (n + 1)).2.2.2.2.1.const_smul lam).sub
        (lpNorm_laplacian_le_bs hq (seq (n + 1)).2.2.2.2.2.2.1).1).add
        (seq (n + 1)).2.2.2.2.2.2.2
    have hlhsL_m : MemLp lhsL (pQB q) μHsB :=
      ((hu_m.const_smul lam).sub (lpNorm_laplacian_le_bs hq hD2u_m).1).add hDp_m
    have hrhs_m (n : ℕ) : MemLp (rhsN n) (pQB q) μHsB := by
      obtain ⟨h1, h2, _, _, _, _, _, _, _, _, _⟩ := bentStokesPerturb_props hq hε hε1 hM
        hDψ_bd hDψ_lip (seq n).2.2.2.2.1 (seq n).2.2.2.2.2.1 (seq n).2.2.2.2.2.2.1
        (seq n).2.2.2.2.2.2.2 (seq n).2.1 (seq n).2.2.1
      exact hF.add (h1.sub h2)
    have ht_lhs : Tendsto (fun n ↦ lpNorm (fun x ↦ lhsN n x - lhsL x) (pQB q) μHsB)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) (by
        simpa using (((htu.comp (tendsto_add_atTop_nat 1)).const_mul ‖lam‖).add
          ((htD2u.comp (tendsto_add_atTop_nat 1)).const_mul 9)).add
          (htDp.comp (tendsto_add_atTop_nat 1)))
      have hdiff : (fun x ↦ lhsN n x - lhsL x) =
          fun x ↦ (lam • (un (n + 1) x - u x) -
            laplacianOfHess (D2un (n + 1) x - D2u x)) + (Dpn (n + 1) x - Dp x) := by
        ext x; simp only [lhsN, lhsL, smul_sub, laplacianOfHess_sub]; abel_nf
      rw [hdiff]
      have hdu_n : MemLp (fun x ↦ un (n + 1) x - u x) (pQB q) μHsB :=
        (seq (n + 1)).2.2.2.2.1.sub hu_m
      have hd2_n : MemLp (fun x ↦ D2un (n + 1) x - D2u x) (pQB q) μHsB :=
        (seq (n + 1)).2.2.2.2.2.2.1.sub hD2u_m
      have hdp_n : MemLp (fun x ↦ Dpn (n + 1) x - Dp x) (pQB q) μHsB :=
        (seq (n + 1)).2.2.2.2.2.2.2.sub hDp_m
      have hm1 : MemLp (fun x ↦ lam • (un (n + 1) x - u x)) (pQB q) μHsB := hdu_n.const_smul lam
      have hm2 := lpNorm_laplacian_le_bs hq hd2_n
      have hm12 : MemLp (fun x ↦ lam • (un (n + 1) x - u x) -
          laplacianOfHess (D2un (n + 1) x - D2u x)) (pQB q) μHsB := hm1.sub hm2.1
      have b1 := lpNorm_add_le_bs hq hm12 hdp_n
      have b2 := lpNorm_sub_le_bs hq hm1 hm2.1
      rw [lpNorm_smul_le_bs lam] at b2; linarith [hm2.2]
    have ht_rhs : Tendsto (fun n ↦ lpNorm (fun x ↦ rhsN n x - rhsL x) (pQB q) μHsB)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) (by
        simpa using ((htD2u.const_mul (18 * ε)).add (htDu.const_mul (6 * M))).add
          (htDp.const_mul (2 * ε)))
      have hdiff : (fun x ↦ rhsN n x - rhsL x) =
          fun x ↦ bentStokesLap ψ (fun x ↦ Dun n x - Du x) (fun x ↦ D2un n x - D2u x) x -
            bentStokesPres ψ (fun x ↦ Dpn n x - Dp x) x := by
        ext x; simp only [rhsN, rhsL, bentStokesLap_sub, bentStokesPres_sub]; abel_nf
      rw [hdiff]
      have hdu_n : MemLp (fun x ↦ un n x - u x) (pQB q) μHsB := (seq n).2.2.2.2.1.sub hu_m
      have hdDu_n : MemLp (fun x ↦ Dun n x - Du x) (pQB q) μHsB := (seq n).2.2.2.2.2.1.sub hDu_m
      have hdD2_n : MemLp (fun x ↦ D2un n x - D2u x) (pQB q) μHsB :=
        (seq n).2.2.2.2.2.2.1.sub hD2u_m
      have hdDp_n : MemLp (fun x ↦ Dpn n x - Dp x) (pQB q) μHsB :=
        (seq n).2.2.2.2.2.2.2.sub hDp_m
      obtain ⟨h1, h2, _, _, _, _, _, b1, b2, _, _⟩ := bentStokesPerturb_props hq hε hε1 hM
        hDψ_bd hDψ_lip hdu_n hdDu_n hdD2_n hdDp_n ((seq n).2.1.sub hhess)
        (hasZeroDirichletTraceOn_sub_bs hq (seq n).2.2.2.2.1 hu_m (seq n).2.2.2.2.2.1 hDu_m
          (seq n).2.1.1 hhess.1 (seq n).2.2.1 htrace)
      linarith [lpNorm_sub_le_bs hq h1 h2]
    filter_upwards [ae_eq_of_tendsto_bs hq hq hlhs_m hrhs_m hlhsL_m
      (hF.add (hlap_m.sub hpres_m)) hmom_n ht_lhs ht_rhs] with x hx
    change lam • u x - laplacianOfHess (D2u x) + Dp x =
      F x + (bentStokesLap ψ Du D2u x - bentStokesPres ψ Dp x) at hx
    rw [hx]; abel
  have hdiv_lim : (fun x ↦ divOfGrad (Du x) - bentStokesDiv ψ Du x) =ᵐ[μHsB] g := by
    let lhsN (n : ℕ) := fun x ↦ divOfGrad (Dun (n + 1) x)
    let rhsN (n : ℕ) := fun x ↦ g x + bentStokesDiv ψ (Dun n) x
    let lhsL := fun x ↦ divOfGrad (Du x)
    let rhsL := fun x ↦ g x + bentStokesDiv ψ Du x
    have hlhs_m (n : ℕ) : MemLp (lhsN n) (pQB q) μHsB :=
      (lpNorm_divOfGrad_le_bs hq (seq (n + 1)).2.2.2.2.2.1).1
    have hrhs_m (n : ℕ) : MemLp (rhsN n) (pQB q) μHsB := by
      obtain ⟨_, _, h3, _, _, _, _, _, _, _, _⟩ := bentStokesPerturb_props hq hε hε1 hM
        hDψ_bd hDψ_lip (seq n).2.2.2.2.1 (seq n).2.2.2.2.2.1 (seq n).2.2.2.2.2.2.1
        (seq n).2.2.2.2.2.2.2 (seq n).2.1 (seq n).2.2.1
      exact hg.add h3
    have ht_lhs : Tendsto (fun n ↦ lpNorm (fun x ↦ lhsN n x - lhsL x) (pQB q) μHsB)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
        (by simpa using (htDu.comp (tendsto_add_atTop_nat 1)).const_mul 3)
      have hdiff : (fun x ↦ lhsN n x - lhsL x) = fun x ↦ divOfGrad (Dun (n + 1) x - Du x) := by
        ext x; simp [lhsN, lhsL, divOfGrad_sub]
      rw [hdiff]; exact (lpNorm_divOfGrad_le_bs hq ((seq (n + 1)).2.2.2.2.2.1.sub hDu_m)).2
    have ht_rhs : Tendsto (fun n ↦ lpNorm (fun x ↦ rhsN n x - rhsL x) (pQB q) μHsB)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
        (by simpa using htDu.const_mul (2 * ε))
      have hdiff : (fun x ↦ rhsN n x - rhsL x) = bentStokesDiv ψ (fun x ↦ Dun n x - Du x) := by
        ext x; simp only [rhsN, rhsL, bentStokesDiv_sub]; ring
      rw [hdiff]
      have hsm (α : Fin 2) : AEStronglyMeasurable (bentSlope ψ α) μHsB :=
        (bentSlope_lipschitz hM hDψ_lip α).continuous.aestronglyMeasurable
      have hdDu : MemLp (fun x ↦ Dun n x - Du x) (pQB q) μHsB := (seq n).2.2.2.2.2.1.sub hDu_m
      have h0 := lpNorm_real_mul_le_bs hε.le (hsm 0) (bentSlope_abs_le_bs hDψ_bd 0)
        (memLp_coord_bs hdDu (0, 2))
      have h1 := lpNorm_real_mul_le_bs hε.le (hsm 1) (bentSlope_abs_le_bs hDψ_bd 1)
        (memLp_coord_bs hdDu (1, 2))
      have hb : lpNorm (bentStokesDiv ψ (fun x ↦ Dun n x - Du x)) (pQB q) μHsB ≤
          lpNorm (fun x ↦ (bentSlope ψ 0 x : ℂ) * (Dun n x - Du x) (0, 2)) (pQB q) μHsB +
          lpNorm (fun x ↦ (bentSlope ψ 1 x : ℂ) * (Dun n x - Du x) (1, 2)) (pQB q) μHsB :=
        lpNorm_add_le_bs hq h0.1 h1.1
      have hc0 := mul_le_mul_of_nonneg_left (lpNorm_coord_le_bs hdDu (0, 2)) hε.le
      have hc1 := mul_le_mul_of_nonneg_left (lpNorm_coord_le_bs hdDu (1, 2)) hε.le
      linarith [h0.2, h1.2]
    filter_upwards [ae_eq_of_tendsto_bs hq hq hlhs_m hrhs_m (lpNorm_divOfGrad_le_bs hq hDu_m).1
      (hg.add hdiv_m) hdiv_n ht_lhs ht_rhs] with x hx
    change divOfGrad (Du x) = g x + bentStokesDiv ψ Du x at hx; rw [hx]; ring
  have hbd_lim := bentHalfSpace_stokes_apriori_core hq hC hap hε hε_le hM hlam_ge hDψ_bd hDψ_lip
    hhess htrace hcurl hF hu_m hDu_m hD2u_m hDp_m hg hDg hG hgrad_g hdiv_G hmom_lim hdiv_lim
  exact ⟨un, Dun, D2un, Dpn, u, Du, D2u, Dp, rfl, rfl, rfl, rfl,
    fun n ↦ ⟨(seq n).2.1, (seq n).2.2.1, (seq n).2.2.2.1, (seq n).2.2.2.2.1,
      (seq n).2.2.2.2.2.1, (seq n).2.2.2.2.2.2.1, (seq n).2.2.2.2.2.2.2⟩,
    fun n ↦ ⟨hmom_n n, hdiv_n n⟩,
    htu, htDu, htD2u, htDp, hhess, htrace, hcurl, hu_m, hDu_m, hD2u_m, hDp_m,
    hmom_lim, hdiv_lim, hbd_lim⟩

/-- **Bent half-space Stokes resolvent existence**: for $\|\nabla' \psi\|_\infty \le
\varepsilon_0(q)$ and $\mathrm{Re}\,\lambda \ge \lambda_0(q, M)$, the bent half-space Stokes
system admits a $W^{2,q}_0 \times \dot W^{1,q}$ solution satisfying the $\lambda$-uniform $L^q$
resolvent estimate. -/
theorem exists_bentHalfSpace_stokes_resolvent {q : ℝ} (hq : 1 < q) :
    ∃ (ε₀ C : ℝ), 0 < ε₀ ∧ 0 < C ∧ ∀ {ε M : ℝ}, 0 < ε → ε ≤ ε₀ → 0 < M →
      ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ (lam : ℂ), lam₀ ≤ lam.re →
        ∀ {ψ : Euc2 → ℝ},
          (∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε) →
          (∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M * ‖a - b‖) →
          ∀ (F : Euclid3 → Vec3C) (g : Euclid3 → ℂ) (Dg G : Euclid3 → Vec3C),
            MemLp F (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp g (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp Dg (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp G (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            HasWeakGradScalarOn halfSpace3 g Dg →
            HasDivWithZeroNormalTraceOnHalfSpace G g →
            ∃ (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C)
                (Dp : Euclid3 → Vec3C),
              HasWeakSpatialHessVec halfSpace3 u Du D2u ∧
              HasZeroDirichletTraceOn halfSpace3 q u Du ∧
              IsCurlFreeOn halfSpace3 Dp ∧
              MemLp u (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
              MemLp Du (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
              MemLp D2u (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
              MemLp Dp (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
              (fun x ↦ lam • u x - laplacianOfHess (D2u x) + Dp x -
                bentStokesLap ψ Du D2u x + bentStokesPres ψ Dp x)
                =ᵐ[volume.restrict halfSpace3] F ∧
              (fun x ↦ divOfGrad (Du x) - bentStokesDiv ψ Du x)
                =ᵐ[volume.restrict halfSpace3] g ∧
              ‖lam‖ * lpNorm u (ENNReal.ofReal q) (volume.restrict halfSpace3) +
                Real.sqrt ‖lam‖ * lpNorm Du (ENNReal.ofReal q) (volume.restrict halfSpace3) +
                lpNorm D2u (ENNReal.ofReal q) (volume.restrict halfSpace3) +
                lpNorm Dp (ENNReal.ofReal q) (volume.restrict halfSpace3) ≤
                C * (lpNorm F (ENNReal.ofReal q) (volume.restrict halfSpace3) +
                  lpNorm Dg (ENNReal.ofReal q) (volume.restrict halfSpace3) +
                  ‖lam‖ * lpNorm G (ENNReal.ofReal q) (volume.restrict halfSpace3)) := by
  obtain ⟨C₁, hC₁, hsolve⟩ := exists_halfSpace_stokes_resolvent hq
  obtain ⟨C₂, _, hap⟩ := exists_halfSpace_stokes_apriori hq
  set C_hs := max C₁ C₂
  have hC : 0 < C_hs := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨min 1 (1 / (48 * C_hs)), 2 * C_hs, by positivity, by positivity,
    fun {ε M} hε hε_le hM ↦ ⟨(24 * C_hs * M) ^ 2 + 1, by positivity,
      fun lam hlam_ge {ψ} hDψ_bd hDψ_lip F g Dg G hF hg hDg hG hgrad_g hdiv_G ↦ ?_⟩⟩
  obtain ⟨_, _, _, _, u, Du, D2u, Dp, _, _, _, _, _, _, _, _, _, _,
      hhess, htrace, hcurl, hu, hDu, hD2u, hDp, hmom, hdiv, hbd⟩ :=
    bentHalfSpace_stokes_picard_core hq hC (flatStokesSolve_mono (le_max_left _ _) hsolve)
      (flatStokesApriori_mono (le_max_right _ _) hap)
      hε hε_le hM hlam_ge hDψ_bd hDψ_lip hF hg hDg hG hgrad_g hdiv_G
  exact ⟨u, Du, D2u, Dp, hhess, htrace, hcurl, hu, hDu, hD2u, hDp, hmom, hdiv, hbd⟩

/-- **Bent half-space Stokes $L^q$–$L^r$ compatibility**: for sufficiently small
$\|\nabla' \psi\|_\infty \le \varepsilon_0(q, r)$ and large $\mathrm{Re}\,\lambda \ge
\lambda_0(q, r, M)$, any $W^{2,q}_0$ solution and any $W^{2,r}_0$ solution for the same data
$(F, g, Dg, G) \in L^q \cap L^r$ agree almost everywhere on $\mathbb{R}^3_+$. -/
theorem exists_bentHalfSpace_stokes_compat {q r : ℝ} (hq : 1 < q) (hr : 1 < r) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε M : ℝ}, 0 < ε → ε ≤ ε₀ → 0 < M →
      ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ (lam : ℂ), lam₀ ≤ lam.re →
        ∀ {ψ : Euc2 → ℝ},
          (∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε) →
          (∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M * ‖a - b‖) →
          ∀ (F u₁ u₂ : Euclid3 → Vec3C) (Du₁ Du₂ : Euclid3 → Mat3C)
            (D2u₁ D2u₂ : Euclid3 → Hess3C) (Dp₁ Dp₂ : Euclid3 → Vec3C)
            (g : Euclid3 → ℂ) (Dg G : Euclid3 → Vec3C),
            MemLp F (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp F (ENNReal.ofReal r) (volume.restrict halfSpace3) →
            MemLp g (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp g (ENNReal.ofReal r) (volume.restrict halfSpace3) →
            MemLp Dg (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp Dg (ENNReal.ofReal r) (volume.restrict halfSpace3) →
            MemLp G (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp G (ENNReal.ofReal r) (volume.restrict halfSpace3) →
            HasWeakGradScalarOn halfSpace3 g Dg →
            HasDivWithZeroNormalTraceOnHalfSpace G g →
            HasWeakSpatialHessVec halfSpace3 u₁ Du₁ D2u₁ →
            HasWeakSpatialHessVec halfSpace3 u₂ Du₂ D2u₂ →
            HasZeroDirichletTraceOn halfSpace3 q u₁ Du₁ →
            HasZeroDirichletTraceOn halfSpace3 r u₂ Du₂ →
            IsCurlFreeOn halfSpace3 Dp₁ → IsCurlFreeOn halfSpace3 Dp₂ →
            MemLp u₁ (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp u₂ (ENNReal.ofReal r) (volume.restrict halfSpace3) →
            MemLp Du₁ (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp Du₂ (ENNReal.ofReal r) (volume.restrict halfSpace3) →
            MemLp D2u₁ (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp D2u₂ (ENNReal.ofReal r) (volume.restrict halfSpace3) →
            MemLp Dp₁ (ENNReal.ofReal q) (volume.restrict halfSpace3) →
            MemLp Dp₂ (ENNReal.ofReal r) (volume.restrict halfSpace3) →
            (fun x ↦ lam • u₁ x - laplacianOfHess (D2u₁ x) + Dp₁ x -
              bentStokesLap ψ Du₁ D2u₁ x + bentStokesPres ψ Dp₁ x)
              =ᵐ[volume.restrict halfSpace3] F →
            (fun x ↦ lam • u₂ x - laplacianOfHess (D2u₂ x) + Dp₂ x -
              bentStokesLap ψ Du₂ D2u₂ x + bentStokesPres ψ Dp₂ x)
              =ᵐ[volume.restrict halfSpace3] F →
            (fun x ↦ divOfGrad (Du₁ x) - bentStokesDiv ψ Du₁ x)
              =ᵐ[volume.restrict halfSpace3] g →
            (fun x ↦ divOfGrad (Du₂ x) - bentStokesDiv ψ Du₂ x)
              =ᵐ[volume.restrict halfSpace3] g →
            u₁ =ᵐ[volume.restrict halfSpace3] u₂ ∧
            Du₁ =ᵐ[volume.restrict halfSpace3] Du₂ ∧
            D2u₁ =ᵐ[volume.restrict halfSpace3] D2u₂ ∧
            Dp₁ =ᵐ[volume.restrict halfSpace3] Dp₂ := by
  obtain ⟨Cq1, hCq1, hsq⟩ := exists_halfSpace_stokes_resolvent hq
  obtain ⟨Cq2, _, hapq⟩ := exists_halfSpace_stokes_apriori hq
  obtain ⟨Cr1, _, hsr⟩ := exists_halfSpace_stokes_resolvent hr
  obtain ⟨Cr2, _, hapr⟩ := exists_halfSpace_stokes_apriori hr
  set C_hs := max (max Cq1 Cq2) (max Cr1 Cr2)
  have hC : 0 < C_hs := lt_of_lt_of_le hCq1 ((le_max_left _ _).trans (le_max_left _ _))
  have hsq' := flatStokesSolve_mono (C₂ := C_hs)
    ((le_max_left Cq1 Cq2).trans (le_max_left _ _)) hsq
  have hapq' := flatStokesApriori_mono (C₂ := C_hs)
    ((le_max_right Cq1 Cq2).trans (le_max_left _ _)) hapq
  have hsr' := flatStokesSolve_mono (C₂ := C_hs)
    ((le_max_left Cr1 Cr2).trans (le_max_right _ _)) hsr
  have hapr' := flatStokesApriori_mono (C₂ := C_hs)
    ((le_max_right Cr1 Cr2).trans (le_max_right _ _)) hapr
  refine ⟨min 1 (1 / (48 * C_hs)), by positivity,
    fun {ε M} hε hε_le hM ↦ ⟨(24 * C_hs * M) ^ 2 + 1, by positivity,
      fun lam hlam_ge {ψ} hDψ_bd hDψ_lip F u₁ u₂ Du₁ Du₂ D2u₁ D2u₂ Dp₁ Dp₂ g Dg G
        hFq hFr hgq hgr hDgq hDgr hGq hGr hgrad_g hdiv_G hhess₁ hhess₂ htr₁ htr₂ hcurl₁ hcurl₂
        hu₁ hu₂ hDu₁ hDu₂ hD2u₁ hD2u₂ hDp₁ hDp₂ hmom₁ hmom₂ hdiv₁ hdiv₂ ↦ ?_⟩⟩
  have hlam : 0 < lam.re := lt_of_lt_of_le (by positivity) hlam_ge
  have hε1 : ε ≤ 1 := hε_le.trans (min_le_left _ _)
  obtain ⟨unq, Dunq, D2unq, Dpnq, uq, Duq, D2uq, Dpq, huq0, hDuq0, hD2uq0, hDpq0,
      hregq, hstepq, htuq, htDuq, htD2uq, htDpq, hhess_q, htr_q, hcurl_q,
      huq_m, hDuq_m, hD2uq_m, hDpq_m, hmom_q, hdiv_q, _⟩ :=
    bentHalfSpace_stokes_picard_core hq hC hsq' hapq' hε hε_le hM hlam_ge hDψ_bd hDψ_lip
      hFq hgq hDgq hGq hgrad_g hdiv_G
  obtain ⟨unr, Dunr, D2unr, Dpnr, ur, Dur, D2ur, Dpr, hur0, hDur0, hD2ur0, hDpr0,
      hregr, hstepr, htur, htDur, htD2ur, htDpr, hhess_r, htr_r, hcurl_r,
      hur_m, hDur_m, hD2ur_m, hDpr_m, hmom_r, hdiv_r, _⟩ :=
    bentHalfSpace_stokes_picard_core hr hC hsr' hapr' hε hε_le hM hlam_ge hDψ_bd hDψ_lip
      hFr hgr hDgr hGr hgrad_g hdiv_G
  have hind (n : ℕ) :
      unq n =ᵐ[μHsB] unr n ∧ Dunq n =ᵐ[μHsB] Dunr n ∧
      D2unq n =ᵐ[μHsB] D2unr n ∧ Dpnq n =ᵐ[μHsB] Dpnr n := by
    induction n with
    | zero =>
      rw [huq0, hur0, hDuq0, hDur0, hD2uq0, hD2ur0, hDpq0, hDpr0]
      exact ⟨EventuallyEq.rfl, EventuallyEq.rfl, EventuallyEq.rfl, EventuallyEq.rfl⟩
    | succ k ih =>
      obtain ⟨hu_k, hDu_k, hD2u_k, hDp_k⟩ := ih
      obtain ⟨h1q, h2q, h3q, h4q, h5q, hgrad_bq, hdivq, _, _, _, _⟩ :=
        bentStokesPerturb_props hq hε hε1 hM hDψ_bd hDψ_lip (hregq k).2.2.2.1
          (hregq k).2.2.2.2.1 (hregq k).2.2.2.2.2.1 (hregq k).2.2.2.2.2.2
          (hregq k).1 (hregq k).2.1
      obtain ⟨h1r, h2r, h3r, h4r, h5r, _, _, _, _, _, _⟩ :=
        bentStokesPerturb_props hr hε hε1 hM hDψ_bd hDψ_lip (hregr k).2.2.2.1
          (hregr k).2.2.2.2.1 (hregr k).2.2.2.2.2.1 (hregr k).2.2.2.2.2.2
          (hregr k).1 (hregr k).2.1
      have hFeq : (fun x ↦ F x + (bentStokesLap ψ (Dunq k) (D2unq k) x -
          bentStokesPres ψ (Dpnq k) x)) =ᵐ[μHsB]
          fun x ↦ F x + (bentStokesLap ψ (Dunr k) (D2unr k) x - bentStokesPres ψ (Dpnr k) x) := by
        filter_upwards [hDu_k, hD2u_k, hDp_k] with x h1 h2 h3
        congr 1; congr 1
        · ext j; simp [bentStokesLap_apply, h1, h2]
        · ext j; fin_cases j <;> simp [bentStokesPres_apply, h3]
      have hgeq : (fun x ↦ g x + bentStokesDiv ψ (Dunq k) x) =ᵐ[μHsB]
          fun x ↦ g x + bentStokesDiv ψ (Dunr k) x := by
        filter_upwards [hDu_k] with x h1; simp [bentStokesDiv_apply, h1]
      have hDgeq : (fun x ↦ Dg x + bentStokesDivGrad ψ (Dunq k) (D2unq k) x) =ᵐ[μHsB]
          fun x ↦ Dg x + bentStokesDivGrad ψ (Dunr k) (D2unr k) x := by
        filter_upwards [hDu_k, hD2u_k] with x h1 h2
        congr 1; ext m; simp [bentStokesDivGrad_apply, h1, h2]
      have hGeq : (fun x ↦ G x + bentStokesDivPot ψ (unq k) x) =ᵐ[μHsB]
          fun x ↦ G x + bentStokesDivPot ψ (unr k) x := by
        filter_upwards [hu_k] with x h1
        congr 1; ext j; fin_cases j <;> simp [bentStokesDivPot_apply, h1]
      exact halfSpace_stokes_compat hq hr hlam
        (hFq.add (h1q.sub h2q)) ((hFr.add (h1r.sub h2r)).ae_eq hFeq.symm)
        (hgq.add h3q) ((hgr.add h3r).ae_eq hgeq.symm)
        (hDgq.add h4q) ((hDgr.add h4r).ae_eq hDgeq.symm)
        (hGq.add h5q) ((hGr.add h5r).ae_eq hGeq.symm)
        (fun m ↦ (hgrad_g m).add (hgrad_bq m))
        (hasDivWithZeroNormalTraceOnHalfSpace_add hq hGq h5q hgq h3q hdiv_G hdivq)
        (hregq (k + 1)).1 (hregr (k + 1)).1 (hregq (k + 1)).2.1 (hregr (k + 1)).2.1
        (hregq (k + 1)).2.2.1 (hregr (k + 1)).2.2.1
        (hregq (k + 1)).2.2.2.1 (hregr (k + 1)).2.2.2.1
        (hregq (k + 1)).2.2.2.2.1 (hregr (k + 1)).2.2.2.2.1
        (hregq (k + 1)).2.2.2.2.2.1 (hregr (k + 1)).2.2.2.2.2.1
        (hregq (k + 1)).2.2.2.2.2.2 (hregr (k + 1)).2.2.2.2.2.2
        (hstepq k).1 ((hstepr k).1.trans hFeq.symm)
        (hstepq k).2 ((hstepr k).2.trans hgeq.symm)
  have hu_qr : uq =ᵐ[μHsB] ur := ae_eq_of_tendsto_bs hq hr
    (fun n ↦ (hregq n).2.2.2.1) (fun n ↦ (hregr n).2.2.2.1) huq_m hur_m
    (fun n ↦ (hind n).1) htuq htur
  have hDu_qr : Duq =ᵐ[μHsB] Dur := ae_eq_of_tendsto_bs hq hr
    (fun n ↦ (hregq n).2.2.2.2.1) (fun n ↦ (hregr n).2.2.2.2.1) hDuq_m hDur_m
    (fun n ↦ (hind n).2.1) htDuq htDur
  have hD2u_qr : D2uq =ᵐ[μHsB] D2ur := ae_eq_of_tendsto_bs hq hr
    (fun n ↦ (hregq n).2.2.2.2.2.1) (fun n ↦ (hregr n).2.2.2.2.2.1) hD2uq_m hD2ur_m
    (fun n ↦ (hind n).2.2.1) htD2uq htD2ur
  have hDp_qr : Dpq =ᵐ[μHsB] Dpr := ae_eq_of_tendsto_bs hq hr
    (fun n ↦ (hregq n).2.2.2.2.2.2) (fun n ↦ (hregr n).2.2.2.2.2.2) hDpq_m hDpr_m
    (fun n ↦ (hind n).2.2.2) htDpq htDpr
  obtain ⟨h1u, h1Du, h1D2u, h1Dp⟩ := ae_eq_of_bentHalfSpace_stokes_pair_core hq hC hapq'
    hε hε_le hM hlam_ge hDψ_bd hDψ_lip hhess₁ hhess_q htr₁ htr_q hcurl₁ hcurl_q
    hu₁ huq_m hDu₁ hDuq_m hD2u₁ hD2uq_m hDp₁ hDpq_m hmom₁ hmom_q hdiv₁ hdiv_q
  obtain ⟨h2u, h2Du, h2D2u, h2Dp⟩ := ae_eq_of_bentHalfSpace_stokes_pair_core hr hC hapr'
    hε hε_le hM hlam_ge hDψ_bd hDψ_lip hhess_r hhess₂ htr_r htr₂ hcurl_r hcurl₂
    hur_m hu₂ hDur_m hDu₂ hD2ur_m hD2u₂ hDpr_m hDp₂ hmom_r hmom₂ hdiv_r hdiv₂
  exact ⟨h1u.trans (hu_qr.trans h2u), h1Du.trans (hDu_qr.trans h2Du),
    h1D2u.trans (hD2u_qr.trans h2D2u), h1Dp.trans (hDp_qr.trans h2Dp)⟩

end BentStokesMain

end TauCeti.PDE

end

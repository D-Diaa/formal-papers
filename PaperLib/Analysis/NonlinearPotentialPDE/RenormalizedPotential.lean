/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPotential.Witnesses
public import PaperLib.Analysis.PDE.RenormalizedPotential.Basic

import PaperLib.Analysis.NonlinearPotentialPDE.CapacityDecomp
import PaperLib.Analysis.NonlinearPotentialPDE.LaneEmdenTFAE
import PaperLib.Analysis.NonlinearPotentialPDE.MonotoneComparison
import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedStability

/-!
# Renormalized $p$-Laplace Potential Theory: Main Theorems and Corollaries

Main theorems (zero `sorry`, zero `axiom`) and standard corollaries for quasilinear renormalized
$p$-Laplace potential theory ($1 < p \le N$) on bounded open domains
$\Omega \subseteq \mathbb{R}^N$. Capacity helpers and zero-measure uniqueness live in
`PaperLib.Analysis.PDE.RenormalizedPotential.Basic`, while hypothesis-sharpness counterexamples
live in `PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPotential.Witnesses` and are
re-exported here:

1. **Five main theorems**:
   - `TauCeti.PDE.boccardoGallouetOrsina_capacityDecomp` — Boccardo–Gallouët–Orsina (1996) /
     Dal Maso–Murat–Orsina–Prignet (1999) diffuse–singular capacity decomposition.
   - `TauCeti.PDE.dalMasoMurat_renormalizedStability` — Dal Maso–Murat–Orsina–Prignet (1999)
     renormalized compactness and stability theorem (with strong $W_0^{1,p}(\Omega)$ truncation
     convergence).
   - `TauCeti.PDE.kilpelainenMaly_phucVerbitsky_wolffEstimate` — Kilpeläinen–Malý (1994) /
     Phuc–Verbitsky (2008) bilateral truncated Wolff potential estimates.
   - `TauCeti.PDE.phucVerbitsky_monotoneComparison` — Phuc–Verbitsky (2008, with printed
     $\mu \ge \nu$ corrected to $\mu|_\Omega \le \nu|_\Omega$) monotone comparison.
   - `TauCeti.PDE.phucVerbitsky_laneEmden_tfae` — Phuc–Verbitsky (2008) four-way `List.TFAE`
     Lane–Emden characterization for compactly supported finite Radon measures.
2. **Corollaries and nonlinear monotone iteration**:
   decomposition selectors, monotone-envelope $L^1$-stability, pointwise/a.e./ambient Wolff bounds
   (`kilpelainenMalyWolffConstOf` through `ae_le_truncatedWolffPotential_of_kilpelainenMaly`), base
   existence, pointwise/a.e. monotone comparison, nonlinear monotone-iteration and subadditive
   Wolff barrier existence ($2 \le p \le N$), Lane–Emden equivalences, Dirac non-solvability /
   Bessel non-domination, positive-measure solvability on balls, and the unit-ball refutation of
   the reversed-order comparison erratum.
3. **Capacity helpers and hypothesis-sharpness counterexamples**
   (re-exported from `PaperLib.Analysis.PDE.RenormalizedPotential.Basic` and
   `PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPotential.Witnesses`): capacity
   decomposition perturbation and divergence bounds, radial torsion Wolff estimates, unconditional
   zero-measure uniqueness (`ae_eq_zero_of_isRenormalizedPLaplaceSol_zero`), and sharpness
   counterexamples including the refutation of the reversed-order comparison erratum.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open PaperLib.Analysis.NonlinearPotentialPDE (phucVerbitsky_comparison_sharp_reversed_order)
open PaperLib.Analysis.PDE.RenormalizedPotential
  (abs_setIntegral_fderiv_g_le_of_isSignedCapacityDecomp isCapacityDecomp_addDensity_left)
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### 1. standard Lean axioms Main Theorems -/

section MainTheorems

/-- **Boccardo–Gallouët–Orsina / Dal Maso–Murat–Orsina–Prignet capacity decomposition.** Every
nonnegative finite Radon measure $\mu$ on a bounded open domain $\Omega \subseteq \mathbb{R}^N$
($N \ge 1$, $1 < p \le N$) admits a decomposition $\mu|_\Omega = \mu_0|_\Omega + \mu_s|_\Omega$
with finite $p$-capacity diffuse $\mu_0 = f - \mathrm{div}\,g$ ($f \in L^1(\Omega)$,
$g \in L^{p/(p-1)}(\Omega; \mathbb{R}^N)$) and finite $p$-capacity concentrated $\mu_s$.

References: L. Boccardo, T. Gallouët & L. Orsina, *Existence and uniqueness of entropy solutions
for nonlinear elliptic equations with measure data*, Ann. Inst. H. Poincaré Anal. Non Linéaire
13 (1996), 539–551; G. Dal Maso, F. Murat, L. Orsina & A. Prignet, *Renormalized solutions of
elliptic equations with general measure data*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 28 (1999),
741–808. -/
theorem boccardoGallouetOrsina_capacityDecomp {N : ℕ} [NeZero N] {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hμ : μ Ω < ⊤) :
    ∃ (μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))) (f : EuclideanSpace ℝ (Fin N) → ℝ)
      (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      IsCapacityDecomp p Ω μ μ₀ μs f g :=
  boccardoGallouetOrsina_capacityDecomp_proof hp1 hpN hΩ hΩb hμ

/-- **Dal Maso–Murat–Orsina–Prignet renormalized stability theorem.** Given signed capacity
decompositions converging in weak $L^1(\Omega)$ for the density part, strong $L^{p'}(\Omega)$
with uniform Radon divergence bound for the vector-field part, and narrowly for the singular
measures $\mu_s^\pm$, any sequence of signed renormalized $p$-Laplace solutions ($1 < p \le N$)
on a bounded open domain $\Omega \subseteq \mathbb{R}^N$ admits a subsequence converging a.e. on
$\Omega$ (with truncations converging strongly in $W_0^{1,p}(\Omega)$, i.e. both
$T_k(u_{\varphi(n)}) \to T_k(u)$ and their weak Dirichlet gradients
$\nabla T_k(u_{\varphi(n)}) \to \nabla T_k(u)$ in $L^p(\Omega)$, and a.e. for every finite
$p$-capacity diffuse measure) to a signed renormalized $p$-Laplace solution for the limit data.

Reference: G. Dal Maso, F. Murat, L. Orsina & A. Prignet, *Renormalized solutions of elliptic
equations with general measure data*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 28 (1999),
741–808. -/
theorem dalMasoMurat_renormalizedStability {N : ℕ} [NeZero N] {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hdSeq : ∀ n, IsSignedCapacityDecomp p Ω
      (μ₀PosSeq n) (μ₀NegSeq n) (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n))
    (hdLim : IsSignedCapacityDecomp p Ω μ₀Pos μ₀Neg μsPos μsNeg f g)
    (huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω
      (μ₀PosSeq n) (μ₀NegSeq n) (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n))
    (hf_weak : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x in Ω, fSeq n x * ψ x ∂volume) atTop
        (𝓝 (∫ x in Ω, f x * ψ x ∂volume)))
    (hg_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0))
    (hg_bdd : ∃ C : ℝ, ∀ n, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω → (∀ x, |φ x| ≤ 1) →
      |∫ x in Ω, (fderiv ℝ φ x) (gSeq n x) ∂volume| ≤ C)
    (hμsPos : TendstoNarrowOn Ω atTop μsPosSeq μsPos)
    (hμsNeg : TendstoNarrowOn Ω atTop μsNegSeq μsNeg) :
    ∃ (φ : ℕ → ℕ) (u : EuclideanSpace ℝ (Fin N) → EReal),
      StrictMono φ ∧ IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u ∧
      (∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ uSeq (φ n) x) atTop (𝓝 (u x))) ∧
      ∀ k : ℝ, 0 < k →
        Tendsto (fun n ↦ eLpNorm (fun x ↦ symmTruncEReal k (uSeq (φ n) x) -
          symmTruncEReal k (u x)) (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) ∧
        (∃ (gradTruncSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
            (gradTruncLim : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
          (∀ n, HasWeakDirichletGrad p Ω (fun x ↦ symmTruncEReal k (uSeq (φ n) x))
            (gradTruncSeq n)) ∧
          HasWeakDirichletGrad p Ω (fun x ↦ symmTruncEReal k (u x)) gradTruncLim ∧
          Tendsto (fun n ↦ eLpNorm (fun x ↦ gradTruncSeq n x - gradTruncLim x)
            (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0)) ∧
        ∀ ν : Measure (EuclideanSpace ℝ (Fin N)), IsFiniteMeasure (ν.restrict Ω) →
          IsPCapDiffuseOn p Ω ν →
          ∀ᵐ x ∂(ν.restrict Ω),
            Tendsto (fun n ↦ symmTruncEReal k (uSeq (φ n) x)) atTop (𝓝 (symmTruncEReal k (u x))) :=
  dalMasoMurat_renormalizedStability_proof hp1 hpN hΩ hΩb hdSeq hdLim huSeq hf_weak hg_conv
    hg_bdd hμsPos hμsNeg

/-- **Kilpeläinen–Malý / Phuc–Verbitsky bilateral Wolff potential estimate.** For $N \ge 1$ and
$1 < p \le N$, there exists a constant $K_1(N, p) > 0$ such that every renormalized $p$-Laplace
solution $u$ of $-\Delta_p u = \mu$ on a bounded open domain $\Omega \subseteq \mathbb{R}^N$ with
$\mu(\Omega) < \infty$ agrees a.e. on $\Omega$ with its essential l.s.c. regularization
`essLiminfOn Ω u` and satisfies the pointwise bilateral truncated Wolff estimate with radii
$\mathrm{dist}(x, \Omega^c) / 3$ and $2\,\mathrm{diam}(\Omega)$.

References: T. Kilpeläinen & J. Malý, *The Wiener test and potential estimates for quasilinear
elliptic equations*, Acta Math. 172 (1994), 137–161; N. C. Phuc & I. E. Verbitsky, *Quasilinear
and Hessian equations of Lane–Emden type*, Ann. of Math. (2) 168 (2008), 859–914. -/
theorem kilpelainenMaly_phucVerbitsky_wolffEstimate {N : ℕ} [NeZero N] {p : ℝ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    ∃ K₁ : ℝ, 0 < K₁ ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin N))), IsOpen Ω → Bornology.IsBounded Ω →
        ∀ (μ : Measure (EuclideanSpace ℝ (Fin N))), μ Ω < ⊤ →
          ∀ (u : EuclideanSpace ℝ (Fin N) → EReal), IsRenormalizedPLaplaceSol p Ω μ u →
            u =ᵐ[volume.restrict Ω] essLiminfOn Ω u ∧
            ∀ x ∈ Ω,
              ((ENNReal.ofReal K₁⁻¹ * TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ)
                (Metric.infDist x Ωᶜ / 3) x : ℝ≥0∞) : EReal) ≤ essLiminfOn Ω u x ∧
              essLiminfOn Ω u x ≤
                ((ENNReal.ofReal K₁ * TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ)
                  (2 * Metric.diam Ω) x : ℝ≥0∞) : EReal) :=
  kilpelainenMaly_phucVerbitsky_wolffEstimate_proved hp1 hpN

/-- **Phuc–Verbitsky monotone comparison and existence theorem.** For $N \ge 1$, $1 < p \le N$,
bounded open $\Omega \subseteq \mathbb{R}^N$, and finite nonnegative measures satisfying
$\mu|_\Omega \le \nu|_\Omega$, every renormalized $p$-Laplace solution $u$ for $\mu$ is dominated
pointwise on $\Omega$ (via `essLiminfOn Ω u`) by an essentially lower semicontinuous renormalized
$p$-Laplace solution $v$ for $\nu$. (Corrects the printed sign-reversal erratum $\mu \ge \nu$ in
Phuc–Verbitsky 2008.)

Reference: N. C. Phuc & I. E. Verbitsky, *Quasilinear and Hessian equations of Lane–Emden type*,
Ann. of Math. (2) 168 (2008), 859–914. -/
theorem phucVerbitsky_monotoneComparison {N : ℕ} [NeZero N] {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {μ ν : Measure (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hμ : μ Ω < ⊤) (hν : ν Ω < ⊤) (hle : μ.restrict Ω ≤ ν.restrict Ω)
    (hu : IsRenormalizedPLaplaceSol p Ω μ u) :
    ∃ v : EuclideanSpace ℝ (Fin N) → EReal,
      IsRenormalizedPLaplaceSol p Ω ν v ∧ IsEssLowerSemicontinuousOn Ω v ∧
      ∀ x ∈ Ω, essLiminfOn Ω u x ≤ v x :=
  phucVerbitsky_monotoneComparison_proved hp1 hpN hΩ hΩb hμ hν hle hu

/-- **Phuc–Verbitsky four-way Lane–Emden equivalence.** For $N \ge 1$, $1 < p \le N$,
$q > p - 1$, bounded open $\Omega \subseteq \mathbb{R}^N$, and a finite Borel measure $\mu$
compactly supported inside $\Omega$, the four conditions — power-source renormalized solvability,
Bessel capacity domination, localized Wolff testing, and the iterated Wolff bound — are pairwise
equivalent.

Reference: N. C. Phuc & I. E. Verbitsky, *Quasilinear and Hessian equations of Lane–Emden type*,
Ann. of Math. (2) 168 (2008), 859–914. -/
theorem phucVerbitsky_laneEmden_tfae {N : ℕ} [NeZero N] {p q : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (hq : p - 1 < q)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤)
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ K ⊆ Ω ∧ μ (Ω \ K) = 0) :
    List.TFAE [
      HasPowerSourceRenormalizedSol p q Ω μ,
      SatisfiesBesselCapacityCond p q Ω μ,
      SatisfiesWolffTestingCond p q Ω μ,
      SatisfiesIteratedWolffCond p q Ω μ
    ] :=
  phucVerbitsky_laneEmden_tfae_proved hp1 hpN hq hΩ hΩb hμ hsupp

end MainTheorems

/-! ### 2. Corollaries (under standard Lean axioms) and Nonlinear Monotone Iteration -/

section Corollaries

section Helpers

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {μ : Measure (EuclideanSpace ℝ (Fin N))}

private lemma isFiniteMeasure_withDensity_restrict (hΩm : MeasurableSet Ω)
    {h : EuclideanSpace ℝ (Fin N) → ℝ} (hh_int : IntegrableOn h Ω volume)
    (hh_nn : 0 ≤ᵐ[volume.restrict Ω] h) :
    IsFiniteMeasure ((volume.withDensity fun x ↦ ENNReal.ofReal (h x)).restrict Ω) := ⟨by
  rw [Measure.restrict_apply_univ, withDensity_apply _ hΩm]
  exact (ofReal_integral_eq_lintegral_ofReal hh_int hh_nn).symm.trans_lt ENNReal.ofReal_lt_top⟩

private lemma measure_add_withDensity_restrict_lt_top (hΩm : MeasurableSet Ω)
    (hμ : μ Ω < ⊤) {h : EuclideanSpace ℝ (Fin N) → ℝ} (hh_int : IntegrableOn h Ω volume)
    (hh_nn : 0 ≤ᵐ[volume.restrict Ω] h) :
    ((volume.withDensity fun x ↦ ENNReal.ofReal (h x)).restrict Ω + μ) Ω < ⊤ := by
  have hfin := isFiniteMeasure_withDensity_restrict hΩm hh_int hh_nn
  rw [add_apply, Measure.restrict_apply hΩm, inter_self]
  exact ENNReal.add_lt_top.mpr ⟨by
    simpa [Measure.restrict_apply_univ] using hfin.measure_univ_lt_top, hμ⟩

private lemma ae_comp_toReal_nonneg (hΩm : MeasurableSet Ω) {Φ : ℝ → ℝ}
    (hΦ_nn : ∀ t, 0 ≤ t → 0 ≤ Φ t) {v : EuclideanSpace ℝ (Fin N) → EReal}
    (hv0 : ∀ x ∈ Ω, (0 : EReal) ≤ v x) :
    0 ≤ᵐ[volume.restrict Ω] fun x ↦ Φ (v x).toReal :=
  (ae_restrict_iff' hΩm).mpr
    (Eventually.of_forall fun x hx ↦ hΦ_nn _ (EReal.toReal_nonneg (hv0 x hx)))

private lemma ae_comp_toReal_le_of_le_barrier (hΩm : MeasurableSet Ω) {Φ : ℝ → ℝ}
    (hΦ_mono : MonotoneOn Φ (Ici 0)) {B : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    {G : EuclideanSpace ℝ (Fin N) → ℝ} (hB_fin : ∀ᵐ x ∂(volume.restrict Ω), B x < ⊤)
    (hΦB_le : ∀ᵐ x ∂(volume.restrict Ω), Φ (B x).toReal ≤ G x)
    {v : EuclideanSpace ℝ (Fin N) → EReal} (hv0 : ∀ x ∈ Ω, (0 : EReal) ≤ v x)
    (hvB : ∀ x ∈ Ω, v x ≤ (B x : EReal)) :
    ∀ᵐ x ∂(volume.restrict Ω), Φ (v x).toReal ≤ G x := by
  filter_upwards [hB_fin, hΦB_le, ae_restrict_mem hΩm] with x hBx hΦBx hxΩ
  rw [← EReal.toReal_coe_ennreal] at hΦBx
  exact (hΦ_mono (EReal.toReal_nonneg (hv0 x hxΩ))
    (EReal.toReal_nonneg (EReal.coe_ennreal_nonneg (x := B x)))
    (toReal_le_toReal_of_nonneg (hv0 x hxΩ) (hvB x hxΩ)
      (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hBx))).trans hΦBx

private lemma integrableOn_comp_toReal_of_le_barrier (hΩm : MeasurableSet Ω) {Φ : ℝ → ℝ}
    (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ t, 0 ≤ t → 0 ≤ Φ t) (hΦ_mono : MonotoneOn Φ (Ici 0))
    {B : EuclideanSpace ℝ (Fin N) → ℝ≥0∞} {G : EuclideanSpace ℝ (Fin N) → ℝ}
    (hB_fin : ∀ᵐ x ∂(volume.restrict Ω), B x < ⊤) (hG_int : IntegrableOn G Ω volume)
    (hΦB_le : ∀ᵐ x ∂(volume.restrict Ω), Φ (B x).toReal ≤ G x)
    {v : EuclideanSpace ℝ (Fin N) → EReal} (hv_m : Measurable v)
    (hv0 : ∀ x ∈ Ω, (0 : EReal) ≤ v x) (hvB : ∀ x ∈ Ω, v x ≤ (B x : EReal)) :
    IntegrableOn (fun x ↦ Φ (v x).toReal) Ω volume := by
  refine hG_int.mono' (hΦ_cont.comp_aestronglyMeasurable hv_m.ereal_toReal.aestronglyMeasurable) ?_
  filter_upwards [ae_comp_toReal_le_of_le_barrier hΩm hΦ_mono hB_fin hΦB_le hv0 hvB,
    ae_comp_toReal_nonneg hΩm hΦ_nn hv0] with x hle hnn
  rwa [Real.norm_eq_abs, abs_of_nonneg hnn]

private lemma measurable_of_sol {N : ℕ} {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μ : Measure (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hu : IsRenormalizedPLaplaceSol p Ω μ u) : Measurable u := by
  rcases isRenormalizedPLaplaceSol_iff.mp hu with ⟨_, _, _, _, _, hm, _⟩
  exact hm

end Helpers

variable {N : ℕ} [NeZero N] {p q : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {μ ν : Measure (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → EReal}

/-- Choice witness $(\mu_0, \mu_s, f, g)$ from `boccardoGallouetOrsina_capacityDecomp`. -/
def dalMasoMuratDecompOf (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤) :
    Measure (EuclideanSpace ℝ (Fin N)) × Measure (EuclideanSpace ℝ (Fin N)) ×
      (EuclideanSpace ℝ (Fin N) → ℝ) × (EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :=
  let h := boccardoGallouetOrsina_capacityDecomp hp1 hpN hΩ hΩb hμ
  (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose)

/-- Capacity decomposition specification for `dalMasoMuratDecompOf`. -/
theorem isCapacityDecomp_dalMasoMuratDecompOf (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤) :
    let d := dalMasoMuratDecompOf hp1 hpN hΩ hΩb hμ
    IsCapacityDecomp p Ω μ d.1 d.2.1 d.2.2.1 d.2.2.2 :=
  (boccardoGallouetOrsina_capacityDecomp hp1 hpN hΩ hΩb
    hμ).choose_spec.choose_spec.choose_spec.choose_spec

/-- Diffuse–singular restriction identity on $\Omega$ for `dalMasoMuratDecompOf`. -/
theorem restrict_add_eq_of_dalMasoMuratDecompOf (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤) :
    let d := dalMasoMuratDecompOf hp1 hpN hΩ hΩb hμ
    d.1.restrict Ω + d.2.1.restrict Ω = μ.restrict Ω :=
  (isCapacityDecomp_iff.mp (isCapacityDecomp_dalMasoMuratDecompOf hp1 hpN hΩ hΩb hμ)).1.symm

/-- Renormalized $L^1$-stability limit for `monotoneEnvelopeOn` via Dal Maso–Murat–Orsina–Prignet.
-/
theorem isRenormalizedPLaplaceSol_monotoneEnvelopeOn_of_dalMasoMurat (hp1 : 1 < p)
    (hpN : p ≤ (N : ℝ)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤)
    {hSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} {h : EuclideanSpace ℝ (Fin N) → ℝ}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (hhSeq_int : ∀ n, IntegrableOn (hSeq n) Ω volume)
    (hhSeq_nn : ∀ n, 0 ≤ᵐ[volume.restrict Ω] hSeq n)
    (hh_int : IntegrableOn h Ω volume) (hh_nn : 0 ≤ᵐ[volume.restrict Ω] h)
    (hl1 : Tendsto (fun n ↦ ∫ x in Ω, |hSeq n x - h x| ∂volume) atTop (𝓝 0))
    (huSeq : ∀ n, IsRenormalizedPLaplaceSol p Ω
      ((volume.withDensity fun x ↦ ENNReal.ofReal (hSeq n x)).restrict Ω + μ) (uSeq n))
    (hmono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, uSeq m x ≤ uSeq n x) :
    IsRenormalizedPLaplaceSol p Ω
      ((volume.withDensity fun x ↦ ENNReal.ofReal (h x)).restrict Ω + μ)
      (monotoneEnvelopeOn Ω uSeq) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  obtain ⟨μ₀, μs, f, g, hdμ⟩ := boccardoGallouetOrsina_capacityDecomp hp1 hpN hΩ hΩb hμ
  have hf_int : IntegrableOn f Ω volume :=
    (hasDivergenceRepOn_iff.mp (isCapacityDecomp_iff.mp hdμ).2.2.2.2.1).1
  have hdLim := isCapacityDecomp_addDensity_left hp1.le hΩm hΩb hdμ hh_int hh_nn
  have hdSeq : ∀ n, IsCapacityDecomp p Ω
      ((volume.withDensity fun x ↦ ENNReal.ofReal (hSeq n x)).restrict Ω + μ)
      (μ₀ + (volume.withDensity fun x ↦ ENNReal.ofReal (hSeq n x)).restrict Ω) μs
      (f + hSeq n) g := fun n ↦
    isCapacityDecomp_addDensity_left hp1.le hΩm hΩb hdμ (hhSeq_int n) (hhSeq_nn n)
  have hf_weak : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x in Ω, (f + hSeq n) x * ψ x ∂volume) atTop
        (𝓝 (∫ x in Ω, (f + h) x * ψ x ∂volume)) := by
    rintro ψ hψ_m ⟨M, hM⟩
    have hmul : ∀ {k : EuclideanSpace ℝ (Fin N) → ℝ}, IntegrableOn k Ω volume →
        IntegrableOn (fun x ↦ k x * ψ x) Ω volume := fun hk ↦
      (hk.norm.const_mul (max M 0)).mono'
        (hk.aestronglyMeasurable.mul hψ_m.aestronglyMeasurable.restrict)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left M 0)) (abs_nonneg _))
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hM1 : 0 < max M 0 + 1 := by positivity
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hl1) (ε / (max M 0 + 1)) (div_pos hε hM1)
    refine ⟨K, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hdiff : (∫ x in Ω, (f + hSeq n) x * ψ x ∂volume) -
        (∫ x in Ω, (f + h) x * ψ x ∂volume) =
        ∫ x in Ω, (hSeq n x - h x) * ψ x ∂volume := by
      rw [← integral_sub (hmul (hf_int.add (hhSeq_int n))) (hmul (hf_int.add hh_int))]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.add_apply]; ring
    rw [hdiff]
    have hbd : |∫ x in Ω, (hSeq n x - h x) * ψ x ∂volume| ≤
        (max M 0 + 1) * ∫ x in Ω, |hSeq n x - h x| ∂volume := by
      calc |∫ x in Ω, (hSeq n x - h x) * ψ x ∂volume|
          ≤ ∫ x in Ω, |(hSeq n x - h x) * ψ x| ∂volume := abs_integral_le_integral_abs
        _ ≤ ∫ x in Ω, (max M 0 + 1) * |hSeq n x - h x| ∂volume :=
            integral_mono (hmul ((hhSeq_int n).sub hh_int)).abs
              (((hhSeq_int n).sub hh_int).abs.const_mul _) fun x ↦ by
              rw [abs_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right
                ((hM x).trans ((le_max_left M 0).trans (le_add_of_nonneg_right zero_le_one)))
                (abs_nonneg _)
        _ = (max M 0 + 1) * ∫ x in Ω, |hSeq n x - h x| ∂volume := integral_const_mul _ _
    have hKn := hK n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hKn
    exact hbd.trans_lt ((mul_lt_mul_of_pos_left hKn hM1).trans_eq (mul_div_cancel₀ ε hM1.ne'))
  have hg_conv : Tendsto (fun _ : ℕ ↦ eLpNorm (fun x ↦ g x - g x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun _ ↦ by
      rw [show (fun x ↦ g x - g x) = 0 from funext fun _ ↦ sub_self _, eLpNorm_zero]
  have hg_bdd : ∃ C : ℝ, ∀ (_ : ℕ), ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω → (∀ x, |φ x| ≤ 1) →
      |∫ x in Ω, (fderiv ℝ φ x) (g x) ∂volume| ≤ C :=
    ⟨(μ₀.restrict Ω).real univ + ((0 : Measure _).restrict Ω).real univ + ∫ x in Ω, |f x| ∂volume,
      fun _ _ hφ_cd hφ_supp hφ_tsub hφ_le ↦
        abs_setIntegral_fderiv_g_le_of_isSignedCapacityDecomp (hdμ.toSigned hp_pos)
          hφ_cd hφ_supp hφ_tsub hφ_le⟩
  obtain ⟨φ, u, hφ_mono, hu_sol, _, hqe⟩ := dalMasoMurat_renormalizedStability hp1 hpN hΩ hΩb
    (fun n ↦ (hdSeq n).toSigned hp_pos) (hdLim.toSigned hp_pos)
    (fun n ↦ isSignedRenormalizedPLaplaceSol_of_decomp hp_pos hΩm (hdSeq n) (huSeq n))
    hf_weak hg_conv hg_bdd (tendstoNarrowOn_const Ω atTop μs) (tendstoNarrowOn_const Ω atTop 0)
  refine isRenormalizedPLaplaceSol_congr_qe hp1.le hΩm hΩb
    (measurable_monotoneEnvelopeOn hΩm fun n ↦ measurable_of_sol (huSeq n))
    (fun _ hx ↦ monotoneEnvelopeOn_of_notMem hx) (fun ν hν_fin hν_diff ↦ ?_)
    (isRenormalizedPLaplaceSol_iff.mpr ⟨_, _, _, _, hdLim, hu_sol⟩)
  filter_upwards [ae_all_iff.mpr fun m : ℕ ↦
      (hqe ((m : ℝ) + 1) (by positivity)).2.2 ν hν_fin hν_diff,
    ae_restrict_mem hΩm] with x hx_all hxΩ
  refine forall_symmTruncEReal_nat_eq_iff.mp fun m ↦ tendsto_nhds_unique (hx_all m) ?_
  exact ((continuous_symmTruncEReal (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)).tendsto _).comp
    ((tendsto_monotoneEnvelopeOn_of_monotone hmono hxΩ).comp hφ_mono.tendsto_atTop)

/-- Dimensional Wolff constant $K_1(N, p) > 0$ from `kilpelainenMaly_phucVerbitsky_wolffEstimate`.
-/
def kilpelainenMalyWolffConstOf (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) : ℝ :=
  (kilpelainenMaly_phucVerbitsky_wolffEstimate (N := N) hp1 hpN).choose

/-- Strict positivity of `kilpelainenMalyWolffConstOf`. -/
theorem kilpelainenMalyWolffConstOf_pos (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    0 < kilpelainenMalyWolffConstOf (N := N) hp1 hpN :=
  (kilpelainenMaly_phucVerbitsky_wolffEstimate (N := N) hp1 hpN).choose_spec.1

/-- Almost-everywhere identification $u = u_*^\Omega$ on $\Omega$ from Kilpeläinen–Malý. -/
theorem ae_eq_essLiminfOn_of_kilpelainenMaly (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤) (hsol : IsRenormalizedPLaplaceSol p Ω μ u) :
    u =ᵐ[volume.restrict Ω] essLiminfOn Ω u :=
  ((kilpelainenMaly_phucVerbitsky_wolffEstimate (N := N) hp1 hpN).choose_spec.2
    Ω hΩ hΩb μ hμ u hsol).1

/-- Almost-everywhere nonnegativity of renormalized solutions for nonnegative measures. -/
theorem ae_nonneg_of_kilpelainenMaly (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤) (hsol : IsRenormalizedPLaplaceSol p Ω μ u) :
    ∀ᵐ x ∂(volume.restrict Ω), (0 : EReal) ≤ u x := by
  rcases (kilpelainenMaly_phucVerbitsky_wolffEstimate (N := N) hp1 hpN).choose_spec.2
    Ω hΩ hΩb μ hμ u hsol with ⟨hae, hpt⟩
  filter_upwards [hae, ae_restrict_mem hΩ.measurableSet] with x heq hxΩ
  exact heq ▸ (EReal.coe_ennreal_nonneg _).trans (hpt x hxΩ).1

/-- Pointwise interior Wolff lower bound from Kilpeläinen–Malý–Phuc–Verbitsky. -/
theorem truncatedWolffPotential_le_of_kilpelainenMaly (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤)
    (hsol : IsRenormalizedPLaplaceSol p Ω μ u) (hlsc : IsEssLowerSemicontinuousOn Ω u)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    ((ENNReal.ofReal (kilpelainenMalyWolffConstOf (N := N) hp1 hpN)⁻¹ *
      TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ)
        (Metric.infDist x Ωᶜ / 3) x : ℝ≥0∞) : EReal) ≤ u x :=
  (((kilpelainenMaly_phucVerbitsky_wolffEstimate (N := N) hp1 hpN).choose_spec.2
    Ω hΩ hΩb μ hμ u hsol).2 x hx).1.trans_eq (isEssLowerSemicontinuousOn_iff.mp hlsc x hx).symm

/-- Pointwise global Wolff upper bound from Kilpeläinen–Malý–Phuc–Verbitsky. -/
theorem le_truncatedWolffPotential_of_kilpelainenMaly (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤)
    (hsol : IsRenormalizedPLaplaceSol p Ω μ u) (hlsc : IsEssLowerSemicontinuousOn Ω u)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    u x ≤ ((ENNReal.ofReal (kilpelainenMalyWolffConstOf (N := N) hp1 hpN) *
      TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ)
        (2 * Metric.diam Ω) x : ℝ≥0∞) : EReal) :=
  (isEssLowerSemicontinuousOn_iff.mp hlsc x hx).trans_le
    (((kilpelainenMaly_phucVerbitsky_wolffEstimate (N := N) hp1 hpN).choose_spec.2
      Ω hΩ hΩb μ hμ u hsol).2 x hx).2

/-- Ambient-measure pointwise Wolff upper bound from Kilpeläinen–Malý–Phuc–Verbitsky. -/
theorem le_ambient_truncatedWolffPotential_of_kilpelainenMaly (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤)
    (hsol : IsRenormalizedPLaplaceSol p Ω μ u) (hlsc : IsEssLowerSemicontinuousOn Ω u)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    u x ≤ ((ENNReal.ofReal (kilpelainenMalyWolffConstOf (N := N) hp1 hpN) *
      TauCeti.truncatedWolffPotential μ 1 p (N : ℝ) (2 * Metric.diam Ω) x : ℝ≥0∞) : EReal) :=
  (le_truncatedWolffPotential_of_kilpelainenMaly hp1 hpN hΩ hΩb hμ hsol hlsc hx).trans
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (mul_le_mul_of_nonneg_left
      (TauCeti.truncatedWolffPotential_mono Measure.restrict_le_self 1 hp1 (N : ℝ)
        (2 * Metric.diam Ω) x) zero_le))

/-- Almost-everywhere interior Wolff lower bound from Kilpeläinen–Malý–Phuc–Verbitsky. -/
theorem ae_truncatedWolffPotential_le_of_kilpelainenMaly (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤)
    (hsol : IsRenormalizedPLaplaceSol p Ω μ u) :
    ∀ᵐ x ∂(volume.restrict Ω),
      ((ENNReal.ofReal (kilpelainenMalyWolffConstOf (N := N) hp1 hpN)⁻¹ *
        TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ)
          (Metric.infDist x Ωᶜ / 3) x : ℝ≥0∞) : EReal) ≤ u x := by
  rcases (kilpelainenMaly_phucVerbitsky_wolffEstimate (N := N) hp1 hpN).choose_spec.2
    Ω hΩ hΩb μ hμ u hsol with ⟨hae, hpt⟩
  filter_upwards [hae, ae_restrict_mem hΩ.measurableSet] with x heq hxΩ
  exact heq ▸ (hpt x hxΩ).1

/-- Almost-everywhere global Wolff upper bound from Kilpeläinen–Malý–Phuc–Verbitsky. -/
theorem ae_le_truncatedWolffPotential_of_kilpelainenMaly (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤)
    (hsol : IsRenormalizedPLaplaceSol p Ω μ u) :
    ∀ᵐ x ∂(volume.restrict Ω),
      u x ≤ ((ENNReal.ofReal (kilpelainenMalyWolffConstOf (N := N) hp1 hpN) *
        TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ)
          (2 * Metric.diam Ω) x : ℝ≥0∞) : EReal) := by
  rcases (kilpelainenMaly_phucVerbitsky_wolffEstimate (N := N) hp1 hpN).choose_spec.2
    Ω hΩ hΩb μ hμ u hsol with ⟨hae, hpt⟩
  filter_upwards [hae, ae_restrict_mem hΩ.measurableSet] with x heq hxΩ
  exact heq ▸ (hpt x hxΩ).2

/-- Base renormalized existence for every finite Borel measure on $\Omega$ via Phuc–Verbitsky
comparison against $(0, 0)$. -/
theorem exists_isRenormalizedPLaplaceSol_of_phucVerbitsky (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hν : ν Ω < ⊤) :
    ∃ v : EuclideanSpace ℝ (Fin N) → EReal,
      IsRenormalizedPLaplaceSol p Ω ν v ∧ (∀ x ∈ Ω, (0 : EReal) ≤ v x) ∧
      IsEssLowerSemicontinuousOn Ω v := by
  obtain ⟨v, hv_sol, hv_lsc, hv_ge⟩ := phucVerbitsky_monotoneComparison hp1 hpN hΩ hΩb
    (μ := 0) (by simp) hν (fun _ ↦ by simp)
    (isRenormalizedPLaplaceSol_zero (zero_lt_one.trans hp1) Ω)
  exact ⟨v, hv_sol, fun x hx ↦
    (isEssLowerSemicontinuousOn_iff.mp (isEssLowerSemicontinuousOn_zero hΩ) x hx).trans_le
      (hv_ge x hx), hv_lsc⟩

/-- Pointwise comparison $u \le v$ under `IsEssLowerSemicontinuousOn`. -/
theorem exists_ge_of_isEssLowerSemicontinuousOn_of_phucVerbitsky (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤) (hν : ν Ω < ⊤)
    (hle : μ.restrict Ω ≤ ν.restrict Ω) (hu_sol : IsRenormalizedPLaplaceSol p Ω μ u)
    (hu_lsc : IsEssLowerSemicontinuousOn Ω u) :
    ∃ v : EuclideanSpace ℝ (Fin N) → EReal,
      IsRenormalizedPLaplaceSol p Ω ν v ∧ (∀ x ∈ Ω, (0 : EReal) ≤ v x) ∧
      IsEssLowerSemicontinuousOn Ω v ∧ ∀ x ∈ Ω, u x ≤ v x := by
  obtain ⟨v, hv_sol, hv_lsc, hv_ge⟩ :=
    phucVerbitsky_monotoneComparison hp1 hpN hΩ hΩb hμ hν hle hu_sol
  have hu_nn := ae_nonneg_of_kilpelainenMaly hp1 hpN hΩ hΩb hμ hu_sol
  exact ⟨v, hv_sol, fun x hx ↦ (essLiminfOn_nonneg_of_ae hu_nn x).trans (hv_ge x hx), hv_lsc,
    fun x hx ↦ (isEssLowerSemicontinuousOn_iff.mp hu_lsc x hx).trans_le (hv_ge x hx)⟩

/-- Almost-everywhere monotone comparison $u \le v$ on $\Omega$ without semicontinuity on $u$. -/
theorem exists_ae_ge_of_phucVerbitsky (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤) (hν : ν Ω < ⊤)
    (hle : μ.restrict Ω ≤ ν.restrict Ω) (hu_sol : IsRenormalizedPLaplaceSol p Ω μ u) :
    ∃ v : EuclideanSpace ℝ (Fin N) → EReal,
      IsRenormalizedPLaplaceSol p Ω ν v ∧ (∀ x ∈ Ω, (0 : EReal) ≤ v x) ∧
      IsEssLowerSemicontinuousOn Ω v ∧ u ≤ᵐ[volume.restrict Ω] v := by
  obtain ⟨v, hv_sol, hv_lsc, hv_ge⟩ :=
    phucVerbitsky_monotoneComparison hp1 hpN hΩ hΩb hμ hν hle hu_sol
  have hu_nn := ae_nonneg_of_kilpelainenMaly hp1 hpN hΩ hΩb hμ hu_sol
  refine ⟨v, hv_sol, fun x hx ↦ (essLiminfOn_nonneg_of_ae hu_nn x).trans (hv_ge x hx), hv_lsc, ?_⟩
  filter_upwards [ae_eq_essLiminfOn_of_kilpelainenMaly hp1 hpN hΩ hΩb hμ hu_sol,
    ae_restrict_mem hΩ.measurableSet] with x heq hxΩ
  exact heq.trans_le (hv_ge x hxΩ)

/-- Monotone barrier iteration sequence for
$-\Delta_p u_{m+1} = \Phi((u_m)_{\mathbb{R}})\,dx|_\Omega + \mu$ on $\Omega$. -/
theorem exists_monotone_barrier_seq_of_phucVerbitsky_kilpelainenMaly (hp1 : 1 < p)
    (hpN : p ≤ (N : ℝ)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤)
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ t, 0 ≤ t → 0 ≤ Φ t)
    (hΦ_mono : MonotoneOn Φ (Ici 0)) {B : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    {G : EuclideanSpace ℝ (Fin N) → ℝ} (hB_fin : ∀ᵐ x ∂(volume.restrict Ω), B x < ⊤)
    (hG_int : IntegrableOn G Ω volume)
    (hΦB_le : ∀ᵐ x ∂(volume.restrict Ω), Φ (B x).toReal ≤ G x)
    (hB_step : ∀ x ∈ Ω, ENNReal.ofReal (kilpelainenMalyWolffConstOf (N := N) hp1 hpN) *
      TauCeti.truncatedWolffPotential
        (((volume.withDensity fun y ↦ ENNReal.ofReal (G y)).restrict Ω + μ).restrict Ω)
        1 p (N : ℝ) (2 * Metric.diam Ω) x ≤ B x) :
    ∃ uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal,
      IsRenormalizedPLaplaceSol p Ω μ (uSeq 0) ∧
      (∀ m, IsRenormalizedPLaplaceSol p Ω
        ((volume.withDensity fun x ↦ ENNReal.ofReal (Φ (uSeq m x).toReal)).restrict Ω + μ)
        (uSeq (m + 1))) ∧
      (∀ m, (∀ x ∈ Ω, (0 : EReal) ≤ uSeq m x) ∧ IsEssLowerSemicontinuousOn Ω (uSeq m)) ∧
      (∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, uSeq m x ≤ uSeq n x) ∧
      ∀ m, ∀ x ∈ Ω, uSeq m x ≤ (B x : EReal) := by
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  let densM (g : EuclideanSpace ℝ (Fin N) → ℝ) : Measure (EuclideanSpace ℝ (Fin N)) :=
    (volume.withDensity fun x ↦ ENNReal.ofReal (g x)).restrict Ω + μ
  have hle_d : ∀ {g₁ g₂ : EuclideanSpace ℝ (Fin N) → ℝ},
      (∀ᵐ x ∂(volume.restrict Ω), g₁ x ≤ g₂ x) → (densM g₁).restrict Ω ≤ (densM g₂).restrict Ω :=
    fun h12 ↦ by
      dsimp only [densM]
      rw [Measure.restrict_add, Measure.restrict_add, Measure.restrict_restrict hΩm,
        Measure.restrict_restrict hΩm, inter_self, restrict_withDensity hΩm,
        restrict_withDensity hΩm]
      exact add_le_add_left (withDensity_mono (h12.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)) _
  have hbound_of_le : ∀ {η : Measure (EuclideanSpace ℝ (Fin N))}
      {v : EuclideanSpace ℝ (Fin N) → EReal}, η Ω < ⊤ → η.restrict Ω ≤ (densM G).restrict Ω →
      IsRenormalizedPLaplaceSol p Ω η v → IsEssLowerSemicontinuousOn Ω v →
      ∀ x ∈ Ω, v x ≤ (B x : EReal) := fun hη hη_le hv_sol hv_lsc x hx ↦
    (le_truncatedWolffPotential_of_kilpelainenMaly hp1 hpN hΩ hΩb hη hv_sol hv_lsc hx).trans
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr ((mul_le_mul_of_nonneg_left
        (TauCeti.truncatedWolffPotential_mono hη_le 1 hp1 (N : ℝ) (2 * Metric.diam Ω) x)
        zero_le).trans (hB_step x hx)))
  obtain ⟨u₀, hu₀_sol, hu₀_nn, hu₀_lsc⟩ :=
    exists_isRenormalizedPLaplaceSol_of_phucVerbitsky hp1 hpN hΩ hΩb hμ
  have hu₀_B := hbound_of_le hμ (fun _ ↦ by simp [densM]) hu₀_sol hu₀_lsc
  have hu₀_z : IsRenormalizedPLaplaceSol p Ω (densM 0) u₀ :=
    (isRenormalizedPLaplaceSol_congr_restrict (by
      dsimp only [densM]
      simp only [Pi.zero_apply, ENNReal.ofReal_zero,
        show (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ≥0∞)) = 0 from rfl,
        withDensity_zero, Measure.restrict_zero, zero_add])).mpr hu₀_sol
  let State := {st : (EuclideanSpace ℝ (Fin N) → ℝ) × (EuclideanSpace ℝ (Fin N) → EReal) //
    (∀ x ∈ Ω, 0 ≤ st.1 x) ∧ IntegrableOn st.1 Ω volume ∧
    IsRenormalizedPLaplaceSol p Ω (densM st.1) st.2 ∧ (∀ x ∈ Ω, (0 : EReal) ≤ st.2 x) ∧
    IsEssLowerSemicontinuousOn Ω st.2 ∧
    (∀ᵐ x ∂(volume.restrict Ω), st.1 x ≤ Φ (st.2 x).toReal) ∧
    ∀ x ∈ Ω, st.2 x ≤ (B x : EReal)}
  let s₀ : State := ⟨(0, u₀), fun _ _ ↦ le_rfl, integrableOn_zero, hu₀_z, hu₀_nn, hu₀_lsc,
    ae_comp_toReal_nonneg hΩm hΦ_nn hu₀_nn, hu₀_B⟩
  have hstep : ∀ st : State, ∃ nx : State,
      nx.1.1 = (fun x ↦ Φ (st.1.2 x).toReal) ∧ ∀ x ∈ Ω, st.1.2 x ≤ nx.1.2 x := by
    rintro ⟨⟨gP, vP⟩, hg_nn, hg_int, hv_sol, hv_nn, hv_lsc, hg_le, hv_B⟩
    have hv_m : Measurable vP := measurable_of_sol hv_sol
    have hΦ_int := integrableOn_comp_toReal_of_le_barrier hΩm hΦ_cont hΦ_nn hΦ_mono hB_fin hG_int
      hΦB_le hv_m hv_nn hv_B
    have hΦ_nn_ae := ae_comp_toReal_nonneg hΩm hΦ_nn hv_nn
    have hΦ_le_G := ae_comp_toReal_le_of_le_barrier hΩm hΦ_mono hB_fin hΦB_le hv_nn hv_B
    have hfinP := measure_add_withDensity_restrict_lt_top hΩm hμ hg_int
      ((ae_restrict_iff' hΩm).mpr (Eventually.of_forall hg_nn))
    have hfinN := measure_add_withDensity_restrict_lt_top hΩm hμ hΦ_int hΦ_nn_ae
    obtain ⟨vN, hvN_sol, hvN_nn, hvN_lsc, hvN_ge⟩ :=
      exists_ge_of_isEssLowerSemicontinuousOn_of_phucVerbitsky hp1 hpN hΩ hΩb hfinP hfinN
        (hle_d hg_le) hv_sol hv_lsc
    have hvN_B := hbound_of_le hfinN (hle_d hΦ_le_G) hvN_sol hvN_lsc
    have hmono_ae : ∀ᵐ x ∂(volume.restrict Ω), Φ (vP x).toReal ≤ Φ (vN x).toReal := by
      filter_upwards [hB_fin, ae_restrict_mem hΩm] with x hBx hxΩ
      exact hΦ_mono (EReal.toReal_nonneg (hv_nn x hxΩ)) (EReal.toReal_nonneg (hvN_nn x hxΩ))
        (toReal_le_toReal_of_nonneg (hv_nn x hxΩ) (hvN_ge x hxΩ)
          ((hvN_B x hxΩ).trans_lt (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hBx)))
    exact ⟨⟨(fun x ↦ Φ (vP x).toReal, vN), fun x hx ↦ hΦ_nn _ (EReal.toReal_nonneg (hv_nn x hx)),
      hΦ_int, hvN_sol, hvN_nn, hvN_lsc, hmono_ae, hvN_B⟩, rfl, hvN_ge⟩
  choose next hnext_eq hnext_le using hstep
  let seq : ℕ → State := Nat.rec s₀ fun _ st ↦ next st
  refine ⟨fun m ↦ (seq m).1.2, hu₀_sol, fun m ↦ ?_,
    fun m ↦ ⟨(seq m).2.2.2.2.1, (seq m).2.2.2.2.2.1⟩, fun m n hmn x hx ↦ ?_,
    fun m ↦ (seq m).2.2.2.2.2.2.2⟩
  · simpa only [seq, hnext_eq (seq m)] using (next (seq m)).2.2.2.1
  · induction hmn with
    | refl => exact le_rfl
    | @step k _ ih => exact ih.trans (hnext_le (seq k) x hx)

/-- Nonlinear monotone-iteration renormalized existence with lower Wolff bound and upper barrier
bound $0 \le u \le B$. -/
theorem exists_nonlinear_sol_of_phucVerbitsky_dalMasoMurat (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤)
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ t, 0 ≤ t → 0 ≤ Φ t)
    (hΦ_mono : MonotoneOn Φ (Ici 0)) {B : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    {G : EuclideanSpace ℝ (Fin N) → ℝ} (hB_fin : ∀ᵐ x ∂(volume.restrict Ω), B x < ⊤)
    (hG_int : IntegrableOn G Ω volume)
    (hΦB_le : ∀ᵐ x ∂(volume.restrict Ω), Φ (B x).toReal ≤ G x)
    (hB_step : ∀ x ∈ Ω, ENNReal.ofReal (kilpelainenMalyWolffConstOf (N := N) hp1 hpN) *
      TauCeti.truncatedWolffPotential
        (((volume.withDensity fun y ↦ ENNReal.ofReal (G y)).restrict Ω + μ).restrict Ω)
        1 p (N : ℝ) (2 * Metric.diam Ω) x ≤ B x) :
    ∃ u : EuclideanSpace ℝ (Fin N) → EReal,
      IsRenormalizedPLaplaceSol p Ω
        ((volume.withDensity fun x ↦ ENNReal.ofReal (Φ (u x).toReal)).restrict Ω + μ) u ∧
      (∀ x ∈ Ω, (0 : EReal) ≤ u x) ∧
      (∀ x ∈ Ω, ((ENNReal.ofReal (kilpelainenMalyWolffConstOf (N := N) hp1 hpN)⁻¹ *
        TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ)
          (Metric.infDist x Ωᶜ / 3) x : ℝ≥0∞) : EReal) ≤ u x) ∧
      ∀ x ∈ Ω, u x ≤ (B x : EReal) := by
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  obtain ⟨uSeq, hu₀, hu_succ, hu_reg, hmono, hu_B⟩ :=
    exists_monotone_barrier_seq_of_phucVerbitsky_kilpelainenMaly hp1 hpN hΩ hΩb hμ
      hΦ_cont hΦ_nn hΦ_mono hB_fin hG_int hΦB_le hB_step
  let uSh : ℕ → EuclideanSpace ℝ (Fin N) → EReal := fun m ↦ uSeq (m + 1)
  have hmono_sh : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, uSh m x ≤ uSh n x := fun _ _ hmn x hx ↦
    hmono (Nat.add_le_add_right hmn 1) x hx
  let u : EuclideanSpace ℝ (Fin N) → EReal := monotoneEnvelopeOn Ω uSh
  have hu_eq_all : ∀ x ∈ Ω, u x = ⨆ m, uSeq m x := fun x hx ↦ by
    simp only [u, monotoneEnvelopeOn_of_mem hx]
    refine le_antisymm (iSup_le fun m ↦ le_iSup (fun n ↦ uSeq n x) (m + 1)) (iSup_le ?_)
    rintro (_ | m)
    · exact (hmono (Nat.zero_le 1) x hx).trans (le_iSup (fun n ↦ uSh n x) 0)
    · exact le_iSup (fun n ↦ uSh n x) m
  have hu_le_B : ∀ x ∈ Ω, u x ≤ (B x : EReal) := fun x hx ↦ hu_eq_all x hx ▸ iSup_le (hu_B · x hx)
  have hu_nn : ∀ x ∈ Ω, (0 : EReal) ≤ u x := fun x hx ↦
    hu_eq_all x hx ▸ ((hu_reg 0).1 x hx).trans (le_iSup (fun m ↦ uSeq m x) 0)
  have huSeq_m : ∀ m, Measurable (uSeq m) := fun m ↦ by
    cases m with
    | zero => exact measurable_of_sol hu₀
    | succ k => exact measurable_of_sol (hu_succ k)
  let hSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun m x ↦ Φ (uSeq m x).toReal
  let hLim : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ Φ (u x).toReal
  have hhSeq_int : ∀ m, IntegrableOn (hSeq m) Ω volume := fun m ↦
    integrableOn_comp_toReal_of_le_barrier hΩm hΦ_cont hΦ_nn hΦ_mono hB_fin hG_int hΦB_le
      (huSeq_m m) (hu_reg m).1 (hu_B m)
  have hhSeq_nn : ∀ m, 0 ≤ᵐ[volume.restrict Ω] hSeq m := fun m ↦
    ae_comp_toReal_nonneg hΩm hΦ_nn (hu_reg m).1
  have hhSeq_le : ∀ m, ∀ᵐ x ∂(volume.restrict Ω), hSeq m x ≤ G x := fun m ↦
    ae_comp_toReal_le_of_le_barrier hΩm hΦ_mono hB_fin hΦB_le (hu_reg m).1 (hu_B m)
  have hhLim_int := integrableOn_comp_toReal_of_le_barrier hΩm hΦ_cont hΦ_nn hΦ_mono hB_fin hG_int
    hΦB_le (measurable_monotoneEnvelopeOn hΩm fun m ↦ huSeq_m (m + 1)) hu_nn hu_le_B
  have hhLim_nn := ae_comp_toReal_nonneg hΩm hΦ_nn hu_nn
  have hhLim_le := ae_comp_toReal_le_of_le_barrier hΩm hΦ_mono hB_fin hΦB_le hu_nn hu_le_B
  have hl1 : Tendsto (fun m ↦ ∫ x in Ω, |hSeq m x - hLim x| ∂volume) atTop (𝓝 0) := by
    have hae_tend : ∀ᵐ x ∂(volume.restrict Ω),
        Tendsto (fun m ↦ |hSeq m x - hLim x|) atTop (𝓝 0) := by
      filter_upwards [hB_fin, ae_restrict_mem hΩm] with x hBx hxΩ
      have hu_lt : u x < ⊤ :=
        (hu_le_B x hxΩ).trans_lt (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hBx)
      have ht_real := (EReal.tendsto_toReal hu_lt.ne (ne_bot_of_gt
        (lt_of_lt_of_le EReal.bot_lt_zero (hu_nn x hxΩ)))).comp
        (hu_eq_all x hxΩ ▸ tendsto_atTop_iSup fun _ _ hab ↦ hmono hab x hxΩ)
      simpa [hSeq, hLim, sub_self] using (((hΦ_cont.tendsto _).comp ht_real).sub_const (hLim x)).abs
    have hdom : ∀ m, ∀ᵐ x ∂(volume.restrict Ω), ‖|hSeq m x - hLim x|‖ ≤ 2 * G x := fun m ↦ by
      filter_upwards [hhSeq_nn m, hhSeq_le m, hhLim_nn, hhLim_le] with x h1 h2 h3 h4
      dsimp only [Pi.zero_apply, hLim] at h1 h3 ⊢
      rw [Real.norm_eq_abs, abs_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    simpa using tendsto_integral_of_dominated_convergence (fun x ↦ 2 * G x)
      (fun m ↦ ((hhSeq_int m).sub hhLim_int).abs.aestronglyMeasurable) (hG_int.const_mul 2)
      hdom hae_tend
  refine ⟨u, isRenormalizedPLaplaceSol_monotoneEnvelopeOn_of_dalMasoMurat hp1 hpN hΩ hΩb hμ
    hhSeq_int hhSeq_nn hhLim_int hhLim_nn hl1 hu_succ hmono_sh, hu_nn, fun x hx ↦ ?_, hu_le_B⟩
  exact hu_eq_all x hx ▸
    (truncatedWolffPotential_le_of_kilpelainenMaly hp1 hpN hΩ hΩb hμ hu₀ (hu_reg 0).2 hx).trans
      (le_iSup (fun m ↦ uSeq m x) 0)

/-- Subadditive Wolff barrier existence ($2 \le p \le N$) via
$\mathcal{W}_{1, p}^{2\,\mathrm{diam}(\Omega)}[\bar\mu]$. -/
theorem exists_wolff_barrier_sol_of_phucVerbitsky_dalMasoMurat (hp2 : 2 ≤ p) (hpN : p ≤ (N : ℝ))
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤)
    {μBar : Measure (EuclideanSpace ℝ (Fin N))} (hμ_le : μ.restrict Ω ≤ μBar)
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ t, 0 ≤ t → 0 ≤ Φ t)
    (hΦ_mono : MonotoneOn Φ (Ici 0)) {G : EuclideanSpace ℝ (Fin N) → ℝ}
    (hG_int : IntegrableOn G Ω volume)
    (hW_fin : ∀ᵐ x ∂(volume.restrict Ω),
      TauCeti.truncatedWolffPotential μBar 1 p (N : ℝ) (2 * Metric.diam Ω) x < ⊤)
    (hΦW_le : ∀ᵐ x ∂(volume.restrict Ω),
      Φ (2 * kilpelainenMalyWolffConstOf (N := N) (by linarith) hpN *
        (TauCeti.truncatedWolffPotential μBar 1 p (N : ℝ) (2 * Metric.diam Ω) x).toReal) ≤ G x)
    (hW_iter : ∀ x ∈ Ω,
      TauCeti.truncatedWolffPotential
        ((volume.withDensity fun y ↦ ENNReal.ofReal (G y)).restrict Ω) 1 p (N : ℝ)
        (2 * Metric.diam Ω) x ≤
      TauCeti.truncatedWolffPotential μBar 1 p (N : ℝ) (2 * Metric.diam Ω) x) :
    ∃ u : EuclideanSpace ℝ (Fin N) → EReal,
      IsRenormalizedPLaplaceSol p Ω
        ((volume.withDensity fun x ↦ ENNReal.ofReal (Φ (u x).toReal)).restrict Ω + μ) u ∧
      (∀ x ∈ Ω, (0 : EReal) ≤ u x) ∧
      ∀ x ∈ Ω, u x ≤
        ((ENNReal.ofReal (2 * kilpelainenMalyWolffConstOf (N := N) (by linarith) hpN) *
          TauCeti.truncatedWolffPotential μBar 1 p (N : ℝ)
            (2 * Metric.diam Ω) x : ℝ≥0∞) : EReal) := by
  have hp1 : 1 < p := by linarith
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  set K₁ : ℝ := kilpelainenMalyWolffConstOf (N := N) hp1 hpN
  have hK₁ : 0 < K₁ := kilpelainenMalyWolffConstOf_pos (N := N) hp1 hpN
  let B : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (2 * K₁) * TauCeti.truncatedWolffPotential μBar 1 p (N : ℝ) (2 * Metric.diam Ω) x
  have hΦB_le : ∀ᵐ x ∂(volume.restrict Ω), Φ (B x).toReal ≤ G x := hΦW_le.mono fun x hx ↦ by
    simpa [B, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * K₁),
      ENNReal.toReal_ofReal hK₁.le, mul_assoc] using hx
  set νG := (volume.withDensity fun y ↦ ENNReal.ofReal (G y)).restrict Ω
  obtain ⟨u, hu_sol, hu_nn, _, hu_le⟩ :=
    exists_nonlinear_sol_of_phucVerbitsky_dalMasoMurat hp1 hpN hΩ hΩb hμ
      hΦ_cont hΦ_nn hΦ_mono (hW_fin.mono fun _ hx ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx)
      hG_int hΦB_le fun x hx ↦ by
        have hdom : (νG + μ).restrict Ω ≤ νG + μBar := by
          rw [Measure.restrict_add, Measure.restrict_restrict hΩm, inter_self]
          exact add_le_add_right hμ_le νG
        have h3 : TauCeti.truncatedWolffPotential ((νG + μ).restrict Ω) 1 p (N : ℝ)
              (2 * Metric.diam Ω) x ≤
            ENNReal.ofReal 2 *
              TauCeti.truncatedWolffPotential μBar 1 p (N : ℝ) (2 * Metric.diam Ω) x := by
          refine (TauCeti.truncatedWolffPotential_mono hdom 1 hp1 (N : ℝ)
              (2 * Metric.diam Ω) x).trans
            ((truncatedWolffPotential_add_le νG μBar 1 hp2 (N : ℝ) (2 * Metric.diam Ω) x).trans
              ((add_le_add_left (hW_iter x hx) _).trans_eq ?_))
          rw [← two_mul, show ENNReal.ofReal 2 = 2 by norm_num]
        refine (mul_le_mul_of_nonneg_left h3 zero_le).trans_eq ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul hK₁.le, mul_comm K₁ 2]
  exact ⟨u, hu_sol, hu_nn, hu_le⟩

/-- Equivalence of power-source solvability and the iterated Wolff condition via Phuc–Verbitsky.
-/
theorem hasPowerSourceRenormalizedSol_iff_iteratedWolff_of_phucVerbitsky (hp1 : 1 < p)
    (hpN : p ≤ (N : ℝ)) (hq : p - 1 < q) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hμ : μ Ω < ⊤)
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ K ⊆ Ω ∧ μ (Ω \ K) = 0) :
    HasPowerSourceRenormalizedSol p q Ω μ ↔ SatisfiesIteratedWolffCond p q Ω μ :=
  (phucVerbitsky_laneEmden_tfae hp1 hpN hq hΩ hΩb hμ hsupp).out 1 4

private lemma dirac_zero_compact_support_unitBallR3 :
    ∃ K : Set (EuclideanSpace ℝ (Fin 3)),
      IsCompact K ∧ K ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin 3)))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ K) = 0 :=
  ⟨{0}, isCompact_singleton, singleton_subset_iff.mpr (Metric.mem_ball_self one_pos), by
    rw [Measure.dirac_apply' 0 (measurableSet_ball.diff (measurableSet_singleton 0)),
      indicator_of_notMem (show (0 : EuclideanSpace ℝ (Fin 3)) ∉ Metric.ball 0 1 \ {0} from
        fun h ↦ h.2 (mem_singleton 0))]⟩

/-- By Phuc–Verbitsky, $\delta_0$ on $B_1(0) \subseteq \mathbb{R}^3$ has no $(2, 4)$
power-source renormalized solution. -/
theorem not_hasPowerSourceRenormalizedSol_dirac_ball_of_phucVerbitsky :
    ¬ HasPowerSourceRenormalizedSol (N := 3) 2 4
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (Measure.dirac 0) :=
  fun h ↦ not_satisfiesWolffTestingCond_dirac_ball
    (((phucVerbitsky_laneEmden_tfae (N := 3) (p := 2) (q := 4) (by norm_num) (by norm_num)
      (by norm_num) Metric.isOpen_ball Metric.isBounded_ball (measure_lt_top _ _)
      dirac_zero_compact_support_unitBallR3).out 1 3).mp h)

/-- By Phuc–Verbitsky, $\delta_0$ on $B_1(0) \subseteq \mathbb{R}^3$ fails $(2, 4)$ Bessel
capacity domination. -/
theorem not_satisfiesBesselCapacityCond_dirac_ball_of_phucVerbitsky :
    ¬ SatisfiesBesselCapacityCond (N := 3) 2 4
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (Measure.dirac 0) :=
  fun h ↦ not_satisfiesWolffTestingCond_dirac_ball
    (((phucVerbitsky_laneEmden_tfae (N := 3) (p := 2) (q := 4) (by norm_num) (by norm_num)
      (by norm_num) Metric.isOpen_ball Metric.isBounded_ball (measure_lt_top _ _)
      dirac_zero_compact_support_unitBallR3).out 2 3).mp h)

/-- Nontrivial positive finite measure on $B_1(0) \subseteq \mathbb{R}^N$ satisfying
`HasPowerSourceRenormalizedSol` for every $1 < p \le N$ and $q > p - 1$. -/
theorem exists_pos_measure_hasPowerSourceRenormalizedSol_ball (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    (hq : p - 1 < q) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin N)),
      μ (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) ≠ 0 ∧
      μ (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) < ⊤ ∧
      HasPowerSourceRenormalizedSol p q (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) μ := by
  set B₁ : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 1
  set K : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 (1 / 2)
  set μ : Measure (EuclideanSpace ℝ (Fin N)) :=
    volume.withDensity fun x ↦ ENNReal.ofReal (K.indicator (fun _ ↦ (1 : ℝ)) x)
  have hK_sub : K ⊆ B₁ := Metric.closedBall_subset_ball (by norm_num)
  have hμ_eq : μ = volume.restrict K := by
    refine Measure.ext fun A hAm ↦ ?_
    rw [withDensity_apply _ hAm, Measure.restrict_apply hAm]
    have hfun : (fun x ↦ ENNReal.ofReal (K.indicator (fun _ ↦ (1 : ℝ)) x)) =
        K.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x; by_cases hx : x ∈ K <;> simp [hx]
    rw [hfun, lintegral_indicator measurableSet_closedBall, setLIntegral_const, one_mul,
      Measure.restrict_apply measurableSet_closedBall, inter_comm]
  have hμ_pos : μ B₁ ≠ 0 := by
    rw [hμ_eq, Measure.restrict_apply measurableSet_ball, inter_eq_right.mpr hK_sub]
    exact ((Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin N))
      (by norm_num : (0 : ℝ) < 1 / 2)).trans_le (measure_mono Metric.ball_subset_closedBall)).ne'
  have hμ_fin : μ B₁ < ⊤ := by
    rw [hμ_eq, Measure.restrict_apply measurableSet_ball, inter_eq_right.mpr hK_sub]
    exact measure_closedBall_lt_top
  have hsupp : ∃ K' : Set (EuclideanSpace ℝ (Fin N)), IsCompact K' ∧ K' ⊆ B₁ ∧ μ (B₁ \ K') = 0 :=
    ⟨K, isCompact_closedBall 0 (1 / 2), hK_sub, by
      rw [hμ_eq, Measure.restrict_apply (measurableSet_ball.diff measurableSet_closedBall),
        sdiff_inter_self, measure_empty]⟩
  have hbes : SatisfiesBesselCapacityCond p q B₁ μ :=
    satisfiesBesselCapacityCond_withDensity_of_le hp1 hq zero_le_one fun x _ ↦ by
      by_cases hx : x ∈ K <;> simp [hx]
  exact ⟨μ, hμ_pos, hμ_fin,
    ((phucVerbitsky_laneEmden_tfae hp1 hpN hq Metric.isOpen_ball Metric.isBounded_ball
      hμ_fin hsupp).out 1 2).mpr hbes⟩

end Corollaries

/-- Unit-ball instantiation of the Phuc–Verbitsky (2008) reversed-order comparison erratum: for
$\mu = \delta_0$ and $\nu = 0$ on $B_1(0) \subseteq \mathbb{R}^N$ ($1 < p \le N$),
$\nu|_{B_1} \le \mu|_{B_1}$ holds, yet the renormalized solution for $\mu$ is not dominated by any
essentially lower semicontinuous renormalized solution for $\nu = 0$. -/
theorem not_monotoneComparison_reversed_ball_of_phucVerbitsky {N : ℕ} [NeZero N] {p : ℝ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    let B₁ : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 1
    (0 : Measure (EuclideanSpace ℝ (Fin N))).restrict B₁ ≤ (Measure.dirac 0).restrict B₁ ∧
    ∃ u : EuclideanSpace ℝ (Fin N) → EReal,
      IsRenormalizedPLaplaceSol p B₁ (Measure.dirac 0) u ∧
      ¬ ∃ v : EuclideanSpace ℝ (Fin N) → EReal,
          IsRenormalizedPLaplaceSol p B₁ 0 v ∧ IsEssLowerSemicontinuousOn B₁ v ∧
          ∀ x ∈ B₁, essLiminfOn B₁ u x ≤ v x := by
  intro B₁
  have hμ : (Measure.dirac (0 : EuclideanSpace ℝ (Fin N))) B₁ < ⊤ := measure_lt_top _ _
  obtain ⟨u, hu_sol, _, hu_lsc⟩ := exists_isRenormalizedPLaplaceSol_of_phucVerbitsky
    hp1 hpN Metric.isOpen_ball Metric.isBounded_ball hμ
  have hdist_pos : 0 < Metric.infDist (0 : EuclideanSpace ℝ (Fin N)) B₁ᶜ / 3 := by
    have hne : B₁ᶜ.Nonempty := ⟨EuclideanSpace.single ⟨0, NeZero.pos N⟩ 1, by simp [B₁]⟩
    have hpos : 0 < Metric.infDist (0 : EuclideanSpace ℝ (Fin N)) B₁ᶜ :=
      ((isClosed_compl_iff.mpr Metric.isOpen_ball).notMem_iff_infDist_pos hne).mp
        (notMem_compl_iff.mpr (Metric.mem_ball_self one_pos))
    positivity
  have hdirac_rest : (Measure.dirac (0 : EuclideanSpace ℝ (Fin N))).restrict B₁ = Measure.dirac 0 :=
    Measure.restrict_eq_self_of_ae_mem (by simp [B₁])
  have hW_top : TauCeti.truncatedWolffPotential
      ((Measure.dirac (0 : EuclideanSpace ℝ (Fin N))).restrict B₁) 1 p (N : ℝ)
      (Metric.infDist 0 B₁ᶜ / 3) 0 = (⊤ : ℝ≥0∞) := by
    rw [hdirac_rest]
    exact TauCeti.truncatedWolffPotential_dirac_self 0 (α := 1) (s := (N : ℝ)) hp1
      (by linarith) hdist_pos
  have hu_pos : (0 : EReal) < essLiminfOn B₁ u 0 := by
    have hlb := truncatedWolffPotential_le_of_kilpelainenMaly hp1 hpN Metric.isOpen_ball
      Metric.isBounded_ball hμ hu_sol hu_lsc (Metric.mem_ball_self one_pos)
    rw [hW_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (inv_pos.mpr (kilpelainenMalyWolffConstOf_pos (N := N) hp1 hpN))).ne',
      isEssLowerSemicontinuousOn_iff.mp hu_lsc 0 (Metric.mem_ball_self one_pos)] at hlb
    exact EReal.zero_lt_top.trans_le hlb
  exact ⟨fun _ ↦ by simp, u, hu_sol, phucVerbitsky_comparison_sharp_reversed_order hp1
    Metric.isOpen_ball Metric.isBounded_ball (Metric.mem_ball_self one_pos) hu_pos⟩

end TauCeti.PDE

end

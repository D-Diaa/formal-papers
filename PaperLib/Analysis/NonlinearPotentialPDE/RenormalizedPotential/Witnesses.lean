/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.BesselWolff

import PaperLib.Analysis.PDE.RenormalizedPotential.Basic

/-!
# Renormalized $p$-Laplace Potential Theory: Hypothesis-Sharpness Counterexamples

Hypothesis-sharpness counterexamples showing the necessity of finite total mass, uniform data
bounds, and corrected measure ordering in quasilinear renormalized $p$-Laplace potential theory
($1 < p \le N$) on bounded open domains $\Omega \subseteq \mathbb{R}^N$.

## Main declarations

* `PaperLib.Analysis.NonlinearPotentialPDE.boccardoGallouetOrsina_sharp_infinite_measure`:
  necessity of finite mass $\mu(\Omega) < \infty$ for $p$-capacity decomposition.
* `PaperLib.Analysis.NonlinearPotentialPDE.dalMasoMurat_stability_sharp_unbounded_seq`:
  failure of renormalized stability without uniform data bounds ($u_n = n\,\mathbf{1}_\Omega$).
* `PaperLib.Analysis.NonlinearPotentialPDE.phucVerbitsky_comparison_sharp_infinite_measure`:
  necessity of finite total mass $\nu(\Omega) < \infty$ for monotone comparison.
* `PaperLib.Analysis.NonlinearPotentialPDE.phucVerbitsky_comparison_sharp_reversed_order`:
  counterexample to reversed-order monotone comparison $\nu|_\Omega \le \mu|_\Omega$.
* `PaperLib.Analysis.NonlinearPotentialPDE.phucVerbitsky_laneEmden_sharp_infinite_dirac`:
  failure of the four-way Lane–Emden equivalence for $(+\infty) \cdot \delta_0$ on $B_1(0)$.

## References

* L. Boccardo, T. Gallouët & L. Orsina, *Existence and uniqueness of entropy solutions for
  nonlinear elliptic equations with measure data*, Ann. Inst. H. Poincaré C Anal. Non Linéaire 13
  (1996), 539–551.
* G. Dal Maso, F. Murat, L. Orsina & A. Prignet, *Renormalized solutions of elliptic equations
  with general measure data*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 28 (1999), 741–808.
* N. C. Phuc & I. E. Verbitsky, *Quasilinear and Hessian equations of Lane–Emden type*, Ann. of
  Math. (2) 168 (2008), 859–914.
-/

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti.PDE
open scoped ENNReal NNReal Topology

namespace PaperLib.Analysis.NonlinearPotentialPDE

variable {N : ℕ} {p q : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

/-- Sharpness counterexample for capacity decomposition: dropping the finiteness hypothesis
$\mu(\Omega) < \infty$ fails on every nonempty open $\Omega \subseteq \mathbb{R}^N$. -/
public theorem boccardoGallouetOrsina_sharp_infinite_measure (hΩ : IsOpen Ω)
    (hΩne : Ω.Nonempty) :
    ¬ ∃ (μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))) (f : EuclideanSpace ℝ (Fin N) → ℝ)
        (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
        IsCapacityDecomp p Ω ((⊤ : ℝ≥0∞) • volume) μ₀ μs f g := by
  rintro ⟨μ₀, μs, f, g, hd⟩
  rcases isCapacityDecomp_iff.mp hd with ⟨heq, hfin₀, hfins, _⟩
  have hlt : (μ₀.restrict Ω + μs.restrict Ω) univ < ⊤ := measure_lt_top _ _
  rw [← heq, Measure.restrict_apply_univ, smul_apply, smul_eq_mul,
    ENNReal.top_mul (hΩ.measure_pos volume hΩne).ne'] at hlt
  exact lt_irrefl ⊤ hlt

/-- Sharpness counterexample for renormalized stability: without uniform data bounds, the
unbounded sequence $u_n = n\,\mathbf{1}_\Omega$ admits no subsequence converging a.e. to any
signed renormalized solution (since any a.e. limit equals $+\infty$ on $\Omega$). -/
public theorem dalMasoMurat_stability_sharp_unbounded_seq (hΩ : IsOpen Ω)
    (hΩne : Ω.Nonempty) {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} :
    ¬ ∃ (φ : ℕ → ℕ) (u : EuclideanSpace ℝ (Fin N) → EReal),
        StrictMono φ ∧ IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u ∧
        ∀ᵐ x ∂(volume.restrict Ω),
          Tendsto (fun n ↦ Ω.indicator (fun _ ↦ ((φ n : ℝ) : EReal)) x) atTop (𝓝 (u x)) := by
  rintro ⟨φ, u, hφ, hu_sol, hae⟩
  have hu_fin : ∀ᵐ x ∂(volume.restrict Ω), u x ≠ ⊥ ∧ u x ≠ ⊤ := hu_sol.2.2.2.1
  have hpos : 0 < volume Ω := hΩ.measure_pos volume hΩne
  have hnb : (ae (volume.restrict Ω)).NeBot :=
    ae_neBot.mpr fun h0 ↦ hpos.ne' (by simpa using congrArg (· univ) h0)
  have ht_top : Tendsto (fun n : ℕ ↦ ((φ n : ℝ) : EReal)) atTop (𝓝 (⊤ : EReal)) :=
    EReal.tendsto_coe_nhds_top_iff.mpr (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have hcomb : ∀ᵐ x ∂(volume.restrict Ω), False := by
    filter_upwards [hae, hu_fin, ae_restrict_mem hΩ.measurableSet] with x hlim hfin hxΩ
    have hlim' : Tendsto (fun n ↦ ((φ n : ℝ) : EReal)) atTop (𝓝 (u x)) := by
      simpa [indicator_of_mem hxΩ] using hlim
    exact hfin.2 (tendsto_nhds_unique hlim' ht_top)
  exact hcomb.exists.choose_spec

/-- Sharpness counterexample for monotone comparison: dropping $\nu(\Omega) < \infty$ fails
unconditionally on every nonempty open $\Omega \subseteq \mathbb{R}^N$ ($\mu = 0$, $u = 0$,
$\nu = (+\infty) \cdot \mathrm{vol}$). -/
public theorem phucVerbitsky_comparison_sharp_infinite_measure (hΩ : IsOpen Ω)
    (hΩne : Ω.Nonempty) :
    ¬ ∃ v : EuclideanSpace ℝ (Fin N) → EReal,
        IsRenormalizedPLaplaceSol p Ω ((⊤ : ℝ≥0∞) • volume) v ∧
        IsEssLowerSemicontinuousOn Ω v ∧ ∀ x ∈ Ω, essLiminfOn Ω 0 x ≤ v x := by
  rintro ⟨v, hv, _, _⟩
  rcases isRenormalizedPLaplaceSol_iff.mp hv with ⟨μ₀, μs, f, g, hd, _⟩
  exact boccardoGallouetOrsina_sharp_infinite_measure hΩ hΩne ⟨μ₀, μs, f, g, hd⟩

/-- Counterexample refuting reversed-order monotone comparison $\nu|_\Omega \le \mu|_\Omega$:
on a bounded open $\Omega \subseteq \mathbb{R}^N$ ($N \ge 1$, $p > 1$), for any $u$ with
$u_*^\Omega(x_0) > 0$ at some $x_0 \in \Omega$, taking $\nu = 0$ satisfies
$\nu|_\Omega \le \mu|_\Omega$, yet no essentially lower semicontinuous renormalized solution $v$
for $\nu = 0$ satisfies $u_*^\Omega \le v$ on $\Omega$. -/
public theorem phucVerbitsky_comparison_sharp_reversed_order [NeZero N] (hp1 : 1 < p)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {u : EuclideanSpace ℝ (Fin N) → EReal}
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ Ω) (hpos : (0 : EReal) < essLiminfOn Ω u x₀) :
    ¬ ∃ v : EuclideanSpace ℝ (Fin N) → EReal,
        IsRenormalizedPLaplaceSol p Ω 0 v ∧ IsEssLowerSemicontinuousOn Ω v ∧
        ∀ x ∈ Ω, essLiminfOn Ω u x ≤ v x := by
  rintro ⟨v, hv_sol, hv_lsc, hge⟩
  have hv0 : v =ᵐ[volume.restrict Ω] 0 :=
    PaperLib.Analysis.PDE.RenormalizedPotential.ae_eq_zero_of_isRenormalizedPLaplaceSol_zero
      hp1 hΩ hΩb hv_sol
  have hv_x₀ : v x₀ = 0 := by
    rw [isEssLowerSemicontinuousOn_iff.mp hv_lsc x₀ hx₀, essLiminfOn_congr_ae hv0 x₀,
      ← isEssLowerSemicontinuousOn_iff.mp (isEssLowerSemicontinuousOn_zero hΩ) x₀ hx₀]; rfl
  exact not_le_of_gt hpos (hv_x₀ ▸ hge x₀ hx₀)

/-- Sharpness counterexample for the Lane–Emden equivalence: dropping $\mu(\Omega) < \infty$
breaks `List.TFAE` for $\mu = (+\infty) \cdot \delta_0$ on $B_1(0)$. -/
public theorem phucVerbitsky_laneEmden_sharp_infinite_dirac (hp1 : 1 < p) (hq : 0 < q) :
    let B₁ : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 1
    let μ : Measure (EuclideanSpace ℝ (Fin N)) := (⊤ : ℝ≥0∞) • Measure.dirac 0
    SatisfiesWolffTestingCond p q B₁ μ ∧ ¬ HasPowerSourceRenormalizedSol p q B₁ μ ∧
    ¬ List.TFAE [HasPowerSourceRenormalizedSol p q B₁ μ, SatisfiesBesselCapacityCond p q B₁ μ,
      SatisfiesWolffTestingCond p q B₁ μ, SatisfiesIteratedWolffCond p q B₁ μ] := by
  intro B₁ μ
  have hwt : SatisfiesWolffTestingCond p q B₁ μ := by
    refine satisfiesWolffTestingCond_iff.mpr ⟨1, zero_le_one, fun x₀ r _ ↦ ?_⟩
    by_cases h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ Metric.ball x₀ r ∩ B₁
    · have htop : μ (Metric.ball x₀ r ∩ B₁) = ⊤ := by
        rw [smul_apply, Measure.dirac_apply' 0 (measurableSet_ball.inter measurableSet_ball),
          indicator_of_mem h0, Pi.one_apply, smul_eq_mul, mul_one]
      rw [htop, ENNReal.ofReal_one, one_mul]; exact le_top
    · have hzero : μ.restrict (Metric.ball x₀ r ∩ B₁) = 0 := by
        refine Measure.ext fun A hAm ↦ ?_
        have hnot : (0 : EuclideanSpace ℝ (Fin N)) ∉ A ∩ (Metric.ball x₀ r ∩ B₁) := fun h ↦ h0 h.2
        simp [μ, Measure.restrict_apply hAm, hnot]
      rw [hzero]; simp [TauCeti.truncatedWolffPotential_zero 1 hp1, ENNReal.zero_rpow_of_pos hq]
  have hnsol : ¬ HasPowerSourceRenormalizedSol p q B₁ μ :=
    not_hasPowerSourceRenormalizedSol_top_dirac p q (Metric.mem_ball_self one_pos)
  exact ⟨hwt, hnsol, fun htfae ↦ hnsol ((htfae.out 1 3).mpr hwt)⟩

end PaperLib.Analysis.NonlinearPotentialPDE

end

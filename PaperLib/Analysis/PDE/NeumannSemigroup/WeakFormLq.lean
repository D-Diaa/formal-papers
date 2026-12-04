module

public import PaperLib.Analysis.PDE.NeumannSemigroup.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Weak Neumann Formulation in $W^{1,2}(\Omega)$ for $L^q$-Data

Establishes the $W^{1,2}(\Omega)$-valued weak Neumann resolvent for $L^q$-forcing on nonempty
bounded Lipschitz domains $\Omega \subset \mathbb{R}^d$ ($d \ge 1$) whenever $1 < q < \infty$
satisfies $2d < (d + 2)q$ (equivalently, $q > 2d/(d + 2)$).

Using the subcritical Lipschitz Sobolev embedding $W^{1,2}(\Omega) \hookrightarrow L^{q'}(\Omega)$,
every $f \in L^q(\Omega)$ defines a continuous linear functional $v \mapsto \int_\Omega f v$ on
$W^{1,2}(\Omega)$. By Lax--Milgram coercivity of the shifted Neumann form $a_\lambda$, this
produces a bounded linear resolvent $R_q(\lambda) : L^q(\Omega) \to W^{1,2}(\Omega)$ satisfying the
weak Neumann identity and coinciding almost everywhere with the $L^q$-semigroup resolvent
constructed by Markov extrapolation in `PaperLib.Analysis.PDE.NeumannSemigroup.Basic`.

All results in this module are proved under standard Lean axioms.

## Main declarations

* `PaperLib.Analysis.PDE.NeumannSemigroup.neumannResolventLpToW1p`: continuous linear weak Neumann
  resolvent $L^q(\Omega) \to W^{1,2}(\Omega)$ for $1 < q < \infty$ with $2d < (d + 2)q$ and
  $\lambda > 0$.
* `PaperLib.Analysis.PDE.NeumannSemigroup.neumannForm_neumannResolventLpToW1p`: weak Neumann
  variational identity $a_\lambda(R_q(\lambda) f, v) = \int_\Omega f v$.
* `PaperLib.Analysis.PDE.NeumannSemigroup.eq_neumannResolventLpToW1p`: uniqueness of the
  $W^{1,2}(\Omega)$ weak Neumann solution for $L^q$-data.
* `PaperLib.Analysis.PDE.NeumannSemigroup.value_neumannResolventLpToW1p_ae`: almost-everywhere
  consistency of `neumannResolventLpToW1p` with the extrapolated $L^q$-semigroup resolvent.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010, DOI: `10.1007/978-0-387-70914-7`.
* R. Nittka, *Regularity of solutions of linear second order elliptic and parabolic boundary value
  problems on Lipschitz domains*, J. Differential Equations **251** (2011), 860--880,
  DOI: `10.1016/j.jde.2011.05.019`.
* E.-M. Ouhabaz, *Analysis of Heat Equations on Domains*, Princeton University Press, 2004,
  DOI: `10.1515/9781400826483`.
* G. Stampacchia, *Le problème de Dirichlet pour les équations elliptiques du second ordre à
  coefficients discontinus*, Ann. Inst. Fourier **15** (1965), 189--257,
  DOI: `10.5802/aif.204`.
-/

public section
noncomputable section

namespace PaperLib.Analysis.PDE.NeumannSemigroup

open Bornology Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open TauCeti TauCeti.PDE TauCeti.Semigroups
open scoped ENNReal InnerProductSpace NNReal Topology

section WeakFormLq

variable {ι E : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A nonempty bounded open subset of a nontrivial normed space has nonempty frontier. -/
private theorem frontier_nonempty_of_isOpen_isBounded {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] {Ω : Opens X} (hne : (Ω : Set X).Nonempty)
    (hbd : IsBounded (Ω : Set X)) : (frontier (Ω : Set X)).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hcl : IsClosed (Ω : Set X) := by
    rw [← closure_subset_iff_isClosed, closure_eq_self_union_frontier, h, union_empty]
  have hclopen : IsClopen (Ω : Set X) := ⟨hcl, Ω.isOpen⟩
  rcases isClopen_iff.mp hclopen with hbot | htop
  · exact hne.ne_empty hbot
  · rw [htop] at hbd
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    obtain ⟨C, hC⟩ := hbd.subset_ball 0
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hmem : ((max C 0 + 1) / ‖x‖) • x ∈ ball (0 : X) C := hC (mem_univ _)
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hnorm.ne'] at hmem
    linarith [le_max_left C 0]

/-- Subcritical Lipschitz Sobolev embedding `W^{1,2}(Ω) ↪ L^{q'}(Ω)` on a nonempty bounded
Lipschitz domain `Ω ⊆ ℝ^d` whenever `1 < q < ∞` and `2d < (d + 2)q`. -/
private theorem exists_w1p_lp_embedding_conj
    {Ω : Opens (EuclideanSpace ℝ ι)} (hne : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (hlip : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    {q : ℝ≥0} (hq1 : 1 < q)
    (hdq : (2 : ℝ) * Fintype.card ι < (Fintype.card ι + 2 : ℝ) * q) :
    let q' : ℝ≥0∞ := (1 - ((q : ℝ≥0∞)⁻¹))⁻¹
    have : Fact (1 ≤ q') := ⟨by
      rw [ENNReal.one_le_inv]
      exact tsub_le_self⟩
    ∃ S : W1p volume Ω 2 →L[ℝ] Lp ℝ q' (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))),
      ∀ u, S u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ ι))] W1p.value u := by
  intro q'
  have : Fact (1 ≤ q') := ⟨by rw [ENNReal.one_le_inv]; exact tsub_le_self⟩
  obtain ⟨x₀, hx₀⟩ := frontier_nonempty_of_isOpen_isBounded hne hbd
  obtain ⟨e, -, -, -, -, -, -⟩ :=
    Set.isLipschitzDomain_iff_exists_mem_normalCylinder.mp hlip x₀ hx₀
  let Ω' : Opens (WithLp 2 (ℝ × E)) := ⟨e.symm ⁻¹' Ω, Ω.isOpen.preimage e.symm.continuous⟩
  have hΩ'_eq : (Ω' : Set (WithLp 2 (ℝ × E))) = e '' (Ω : Set (EuclideanSpace ℝ ι)) := by
    ext z
    exact ⟨fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩,
      fun ⟨x, hx, hxz⟩ ↦ by simpa [Ω', ← hxz] using hx⟩
  have hΩ'_lip : (Ω' : Set (WithLp 2 (ℝ × E))).IsLipschitzDomain E := by
    rw [hΩ'_eq]; exact hlip.image e
  have hΩ'_bd : IsBounded (Ω' : Set (WithLp 2 (ℝ × E))) := by
    rw [hΩ'_eq]; exact e.lipschitzWith.isBounded_image hbd
  obtain ⟨L, hΩ'_lipW⟩ := hΩ'_lip.exists_isLipschitzDomainWith
    (isCompact_of_isClosed_isBounded isClosed_frontier
      (hΩ'_bd.closure.subset frontier_subset_closure))
  have hdim : finrank ℝ (WithLp 2 (ℝ × E)) = Fintype.card ι := by
    rw [← e.linearIsometryEquiv.toLinearEquiv.finrank_eq, finrank_euclideanSpace]
  have hqgt : (1 : ℝ≥0∞) < q := by exact_mod_cast hq1
  have hq'_ne_top : q' ≠ ∞ := by
    simp only [q', ne_eq, ENNReal.inv_eq_top]
    exact (tsub_pos_of_lt (ENNReal.inv_lt_one.mpr hqgt)).ne'
  have hgap : (2 : ℝ≥0∞)⁻¹ < q'⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹ := by
    rw [hdim]
    have hq'_inv : q'⁻¹ = 1 - (q : ℝ≥0∞)⁻¹ := inv_inv _
    rw [hq'_inv]
    have hq0 : (0 : ℝ) < q := by exact_mod_cast zero_lt_one.trans hq1
    have hd0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hreal : (2 : ℝ)⁻¹ < (1 - (q : ℝ)⁻¹) + (Fintype.card ι : ℝ)⁻¹ := by
      have hmul : (2 : ℝ) * Fintype.card ι * q * (2 : ℝ)⁻¹ <
          (2 : ℝ) * Fintype.card ι * q * ((1 - (q : ℝ)⁻¹) + (Fintype.card ι : ℝ)⁻¹) := by
        have hlhs : (2 : ℝ) * Fintype.card ι * q * (2 : ℝ)⁻¹ = (Fintype.card ι : ℝ) * q := by
          field_simp
        have hrhs :
            (2 : ℝ) * Fintype.card ι * q * ((1 - (q : ℝ)⁻¹) + (Fintype.card ι : ℝ)⁻¹) =
              2 * (Fintype.card ι : ℝ) * q - 2 * Fintype.card ι + 2 * q := by
          field_simp
        linarith
      exact lt_of_mul_lt_mul_left hmul (by positivity)
    have hq_inv_le : (q : ℝ≥0∞)⁻¹ ≤ 1 := (ENNReal.inv_lt_one.mpr hqgt).le
    rw [← ENNReal.ofReal_toReal (show (2 : ℝ≥0∞)⁻¹ ≠ ∞ by simp),
      ← ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr
        ⟨ENNReal.sub_ne_top ENNReal.one_ne_top,
          ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)⟩)]
    have hrhs_pos : 0 < ((1 - (q : ℝ≥0∞)⁻¹) + (Fintype.card ι : ℝ≥0∞)⁻¹).toReal := by
      rw [ENNReal.toReal_add (ENNReal.sub_ne_top ENNReal.one_ne_top)
        (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),
        ENNReal.toReal_sub_of_le hq_inv_le ENNReal.one_ne_top]
      have : (0 : ℝ) < (2 : ℝ)⁻¹ := by positivity
      simpa [ENNReal.toReal_inv] using this.trans hreal
    refine (ENNReal.ofReal_lt_ofReal_iff hrhs_pos).mpr ?_
    rw [ENNReal.toReal_add (ENNReal.sub_ne_top ENNReal.one_ne_top)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),
      ENNReal.toReal_sub_of_le hq_inv_le ENNReal.one_ne_top]
    simpa [ENNReal.toReal_inv] using hreal
  obtain ⟨C, hC⟩ :=
    W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith
      (p := 2) hq'_ne_top hgap hΩ'_lipW hΩ'_bd
  have hcomp : ∀ u : W1p volume Ω 2,
      eLpNorm (W1p.value u) q' (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) ≤ C * ‖u‖ₑ := by
    intro u
    let u' := W1p.compAffineIsometryEquivL e.symm (U := Ω') rfl u
    have hmp : MeasurePreserving e.symm (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E))))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
      e.symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
    have hval : eLpNorm (W1p.value u) q' (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) =
        eLpNorm (W1p.value u') q' (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))) := by
      rw [eLpNorm_congr_ae (W1p.value_compAffineIsometryEquivL_ae e.symm (U := Ω') rfl u)]
      exact (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmp).symm
    rw [hval]
    refine (hC u').trans ?_
    gcongr
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (W1p.norm_compAffineIsometryEquivL_le e.symm rfl u)
  exact W1p.exists_lpEmbeddingL_of_eLpNorm_value_le subset_rfl ⟨C, hcomp⟩

/-- For `1 < q < ∞` with `2d < (d + 2)q`, every `f ∈ L^q(Ω)` defines a continuous linear
functional `v ↦ ∫_Ω f v` on `W^{1,2}(Ω)`. -/
private def w1pForcingL
    {Ω : Opens (EuclideanSpace ℝ ι)} (hne : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (hlip : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq1 : 1 < q)
    (hdq : (2 : ℝ) * Fintype.card ι < (Fintype.card ι + 2 : ℝ) * q) :
    Lp ℝ (q : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) →L[ℝ]
      StrongDual ℝ (W1p volume Ω 2) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ ι))
  let q' : ℝ≥0∞ := (1 - ((q : ℝ≥0∞)⁻¹))⁻¹
  have hqgt : (1 : ℝ≥0∞) < q := by exact_mod_cast hq1
  have : (q : ℝ≥0∞).HolderConjugate q' := by
    refine ⟨?_⟩
    have hle : (q : ℝ≥0∞)⁻¹ ≤ 1 := (ENNReal.inv_lt_one.mpr hqgt).le
    rw [show q'⁻¹ = 1 - (q : ℝ≥0∞)⁻¹ from inv_inv _, add_tsub_cancel_of_le hle, inv_one]
  have : Fact (1 ≤ q') := ⟨by rw [ENNReal.one_le_inv]; exact tsub_le_self⟩
  let S : W1p volume Ω 2 →L[ℝ] Lp ℝ q' μ :=
    Classical.choose (exists_w1p_lp_embedding_conj hne hbd hlip hq1 hdq)
  exact (ContinuousLinearMap.precomp ℝ S).comp
    (Lp.toDual ℝ μ (q : ℝ≥0∞) q').toContinuousLinearMap

/-- Integral formula for `w1pForcingL`. -/
private theorem w1pForcingL_apply
    {Ω : Opens (EuclideanSpace ℝ ι)} (hne : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (hlip : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq1 : 1 < q)
    (hdq : (2 : ℝ) * Fintype.card ι < (Fintype.card ι + 2 : ℝ) * q)
    (f : Lp ℝ (q : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))))
    (v : W1p volume Ω 2) :
    w1pForcingL hne hbd hlip hq1 hdq f v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ ι)), f x * W1p.value v x := by
  dsimp only [w1pForcingL]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    LinearIsometry.coe_toContinuousLinearMap, Lp.toDual_apply]
  exact integral_congr_ae
    ((Classical.choose_spec (exists_w1p_lp_embedding_conj hne hbd hlip hq1 hdq) v).mono
      fun x hx ↦ congrArg (f x * ·) hx)

/-- **Weak Neumann resolvent from $L^q(\Omega)$ into $W^{1,2}(\Omega)$** for a nonempty bounded
Lipschitz domain $\Omega \subset \mathbb{R}^d$ and $1 < q < \infty$ with $2d < (d + 2)q$. -/
def neumannResolventLpToW1p {Ω : Opens (EuclideanSpace ℝ ι)}
    (hne : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (hlip : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq1 : 1 < q)
    (hdq : (2 : ℝ) * Fintype.card ι < (Fintype.card ι + 2 : ℝ) * q)
    {lam : ℝ} (hlam : 0 < lam) :
    Lp ℝ (q : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) →L[ℝ] W1p volume Ω 2 :=
  (isCoercive_neumannForm Ω hlam).solutionOfFunctional.comp
    (w1pForcingL hne hbd hlip hq1 hdq)

/-- Variational weak Neumann equation for `neumannResolventLpToW1p`: for every `f ∈ L^q(Ω)` and
`v ∈ W^{1,2}(Ω)`, `a_λ(R_q(λ) f, v) = ∫_Ω f v`. -/
theorem neumannForm_neumannResolventLpToW1p {Ω : Opens (EuclideanSpace ℝ ι)}
    (hne : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (hlip : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq1 : 1 < q)
    (hdq : (2 : ℝ) * Fintype.card ι < (Fintype.card ι + 2 : ℝ) * q)
    {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ (q : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))))
    (v : W1p volume Ω 2) :
    neumannForm Ω lam (neumannResolventLpToW1p hne hbd hlip hq1 hdq hlam f) v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ ι)), f x * W1p.value v x := by
  rw [neumannResolventLpToW1p, ContinuousLinearMap.comp_apply,
    IsCoercive.apply_solutionOfFunctional_eq]
  exact w1pForcingL_apply hne hbd hlip hq1 hdq f v

/-- Uniqueness of the `W^{1,2}(Ω)` weak Neumann solution for `L^q`-forcing (`1 < q < ∞`,
`2d < (d + 2)q`). -/
theorem eq_neumannResolventLpToW1p {Ω : Opens (EuclideanSpace ℝ ι)}
    (hne : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (hlip : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq1 : 1 < q)
    (hdq : (2 : ℝ) * Fintype.card ι < (Fintype.card ι + 2 : ℝ) * q)
    {lam : ℝ} (hlam : 0 < lam)
    {f : Lp ℝ (q : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))}
    {u : W1p volume Ω 2}
    (hu : ∀ v : W1p volume Ω 2,
      neumannForm Ω lam u v = ∫ x in (Ω : Set (EuclideanSpace ℝ ι)), f x * W1p.value v x) :
    u = neumannResolventLpToW1p hne hbd hlip hq1 hdq hlam f :=
  (isCoercive_neumannForm Ω hlam).eq_solutionOfFunctional fun v ↦
    (hu v).trans (w1pForcingL_apply hne hbd hlip hq1 hdq f v).symm

/-- Consistency of `neumannResolventLpToW1p` with the `L^q`-semigroup resolvent
`(neumannSemigroupLp Ω ...).resolvent lam hlam`. -/
theorem value_neumannResolventLpToW1p_ae {Ω : Opens (EuclideanSpace ℝ ι)}
    (hne : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (hlip : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq1 : 1 < q)
    (hdq : (2 : ℝ) * Fintype.card ι < (Fintype.card ι + 2 : ℝ) * q)
    {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ (q : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))) :
    (W1p.value (neumannResolventLpToW1p hne hbd hlip hq1 hdq hlam f) : EuclideanSpace ℝ ι → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ ι))]
    (neumannSemigroupLp Ω hbd.measure_lt_top.ne (q : ℝ≥0∞) ENNReal.coe_ne_top).resolvent
      lam hlam f := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ ι))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne
  have h1 : ∀ g : Lp ℝ (q : ℝ≥0∞) μ, MemLp g 2 μ →
      (W1p.value (neumannResolventLpToW1p hne hbd hlip hq1 hdq hlam g) : EuclideanSpace ℝ ι → ℝ)
        =ᵐ[μ]
      (neumannSemigroupLp Ω hbd.measure_lt_top.ne (q : ℝ≥0∞) ENNReal.coe_ne_top).resolvent
        lam hlam g := by
    intro g hg2
    set g2 : Lp ℝ 2 μ := hg2.toLp g
    have hg2q : MemLp g2 (q : ℝ≥0∞) μ := (Lp.memLp g).ae_eq hg2.coeFn_toLp.symm
    have hW : neumannResolventLpToW1p hne hbd hlip hq1 hdq hlam g =
        neumannResolventW1p Ω hlam g2 := by
      refine eq_neumannResolventW1p Ω hlam fun v ↦ ?_
      rw [neumannForm_neumannResolventLpToW1p, L2.inner_def]
      exact integral_congr_ae (hg2.coeFn_toLp.mono fun x hx ↦ by
        simp [g2, RCLike.inner_apply, hx, mul_comm])
    have hcons := neumannSemigroupLp_resolvent_apply_of_memLp Ω hbd.measure_lt_top.ne
      (q : ℝ≥0∞) ENNReal.coe_ne_top hlam g2 hg2q
    have hgeq : hg2q.toLp g2 = g := Lp.ext (hg2q.coeFn_toLp.trans hg2.coeFn_toLp)
    rw [hgeq] at hcons
    rw [hW, ← neumannResolventL2_apply]
    exact hcons.symm
  -- Extend from the dense subspace `L² ∩ L^q` to all of `L^q` via set integrals on `μ`.
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp _).integrable one_le_two) ((Lp.memLp _).integrable Fact.out) fun s _ hs ↦ ?_
  set i2 := Set.setIntegralLp (𝕜 := ℝ) (F := ℝ) (p := 2) (μ := μ) s hs
  set iq := Set.setIntegralLp (𝕜 := ℝ) (F := ℝ) (p := (q : ℝ≥0∞)) (μ := μ) s hs
  let L : Lp ℝ (q : ℝ≥0∞) μ →L[ℝ] ℝ :=
    i2.comp (W1p.valueL.comp (neumannResolventLpToW1p hne hbd hlip hq1 hdq hlam))
  let R : Lp ℝ (q : ℝ≥0∞) μ →L[ℝ] ℝ :=
    iq.comp ((neumannSemigroupLp Ω hbd.measure_lt_top.ne (q : ℝ≥0∞) ENNReal.coe_ne_top).resolvent
      lam hlam)
  have hLR : L f = R f := by
    refine (isClosed_eq L.continuous R.continuous).closure_subset_iff.mpr (fun g hg2 ↦ ?_)
      (dense_lpTwoSubmodule (E := ℝ) (p := (q : ℝ≥0∞)) (μ := μ) ENNReal.coe_ne_top f)
    simp only [Set.mem_ofPred_eq, L, R, ContinuousLinearMap.comp_apply, W1p.valueL_apply,
      i2, iq, Set.setIntegralLp_apply]
    exact integral_congr_ae (ae_restrict_of_ae (h1 g ((mem_lpTwoSubmodule g).mp hg2)))
  simpa only [L, R, ContinuousLinearMap.comp_apply, W1p.valueL_apply,
    i2, iq, Set.setIntegralLp_apply] using hLR

end WeakFormLq

end PaperLib.Analysis.PDE.NeumannSemigroup
end

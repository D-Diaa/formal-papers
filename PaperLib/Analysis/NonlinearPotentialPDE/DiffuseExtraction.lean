/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.DirichletCapacity

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.L1Space.Dual
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.FiniteDimensional

/-!
# Capacity Diffuse–Singular Decomposition and Hahn–Banach Divergence Extraction

Under standard Lean axioms, measure-theoretic and functional-analytic core for the
Boccardo–Gallouët–Orsina (1996) /
Dal Maso–Murat–Orsina–Prignet (1999, Lemma 2.1) capacity decomposition of finite Borel measures on
open domains $\Omega \subseteq \mathbb{R}^N$:

1. `TauCeti.PDE.exists_diffuse_singular_decomp`: maximal outer-capacity-null exhaustion splitting
   any finite Borel measure $\mu$ on a measurable set $\Omega$ as
   $\mu|_\Omega = \mu_0|_\Omega + \mu_s|_\Omega$ with $\mu_0$ $p$-capacity diffuse and $\mu_s$
   $p$-capacity concentrated.
2. `TauCeti.PDE.exists_diffuse_density_divergence_rep`: Feyel–de La Pradelle / Hahn–Banach
   extraction on $L^p(\Omega; \mathbb{R}^N) \times L^1(\Omega, \nu)$ producing a nonzero
   $[0, 1]$-valued measurable density $w$ with $w\,\mathrm{d}\nu = -\mathrm{div}\,g$ against
   $\mathcal{D}(\Omega, \mathbb{R})$ for some $g \in L^{p/(p-1)}(\Omega; \mathbb{R}^N)$.
3. `TauCeti.PDE.exists_diffuse_divergence_series`: greedy exhaustion of any finite $p$-capacity
   diffuse measure $\nu$ on $\Omega$ into a nonnegative measurable partition of unity
   $\sum_{n=0}^\infty u_n = 1$ ($\nu|_\Omega$-a.e.) with each $u_n\,\mathrm{d}\nu =
   -\mathrm{div}\,g_n$ ($g_n \in L^{p/(p-1)}(\Omega; \mathbb{R}^N)$).
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Diffuse–Singular Capacity Decomposition -/

section DiffuseSingular

/-- Every finite Borel measure `μ` on a measurable set `Ω ⊆ ℝ^N` (`0 < p`) splits as
`μ.restrict Ω = μ₀.restrict Ω + μs.restrict Ω` with finite `p`-capacity diffuse `μ₀` and finite
`p`-capacity concentrated `μs`. -/
theorem exists_diffuse_singular_decomp {N : ℕ} {p : ℝ} (hp : 0 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩm : MeasurableSet Ω)
    {μ : Measure (EuclideanSpace ℝ (Fin N))} (hμ : μ Ω < ⊤) :
    ∃ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N)),
      μ.restrict Ω = μ₀.restrict Ω + μs.restrict Ω ∧
      IsFiniteMeasure (μ₀.restrict Ω) ∧
      IsFiniteMeasure (μs.restrict Ω) ∧
      IsPCapDiffuseOn p Ω μ₀ ∧
      IsPCapConcentratedOn p Ω μs := by
  let C : Set (Set (EuclideanSpace ℝ (Fin N))) :=
    {E | MeasurableSet E ∧ E ⊆ Ω ∧
      MeasureTheory.relSobolevOuterCapacity volume p E (Opens.interior Ω) = 0}
  have hEmptyC : (∅ : Set (EuclideanSpace ℝ (Fin N))) ∈ C :=
    ⟨MeasurableSet.empty, empty_subset Ω, MeasureTheory.relSobolevOuterCapacity_empty volume hp _⟩
  let S : ℝ≥0∞ := ⨆ E : C, μ E.1
  have hS_le : S ≤ μ Ω := iSup_le fun E ↦ measure_mono E.2.2.1
  have hS_lt_top : S < ⊤ := hS_le.trans_lt hμ
  have hS_ne_top : S ≠ ⊤ := hS_lt_top.ne
  have hexE : ∃ E : Set (EuclideanSpace ℝ (Fin N)), E ∈ C ∧ μ E = S := by
    by_cases hS0 : S = 0
    · exact ⟨∅, hEmptyC, by simp [hS0]⟩
    · have hS_pos : 0 < S := pos_iff_ne_zero.mpr hS0
      have hSr_pos : 0 < S.toReal := ENNReal.toReal_pos hS0 hS_ne_top
      have hstep : ∀ n : ℕ, ∃ E : C,
          ENNReal.ofReal (S.toReal - 1 / ((n : ℝ) + 1)) < μ E.1 := fun n ↦ by
        have hlt : ENNReal.ofReal (S.toReal - 1 / ((n : ℝ) + 1)) < S := by
          conv_rhs => rw [← ENNReal.ofReal_toReal hS_ne_top]
          exact (ENNReal.ofReal_lt_ofReal_iff hSr_pos).mpr
            (sub_lt_self S.toReal (by positivity))
        exact lt_iSup_iff.mp hlt
      choose Eseq hEseq using hstep
      let Estar : Set (EuclideanSpace ℝ (Fin N)) := ⋃ n, (Eseq n).1
      have hEstarC : Estar ∈ C :=
        ⟨MeasurableSet.iUnion fun n ↦ (Eseq n).2.1,
          iUnion_subset fun n ↦ (Eseq n).2.2.1,
          MeasureTheory.relSobolevOuterCapacity_iUnion_eq_zero volume hp fun n ↦ (Eseq n).2.2.2⟩
      have hle : μ Estar ≤ S := le_iSup (fun E : C ↦ μ E.1) ⟨Estar, hEstarC⟩
      have hEstar_ne_top : μ Estar ≠ ⊤ := (hle.trans_lt hS_lt_top).ne
      have hge : S ≤ μ Estar := by
        rw [← ENNReal.ofReal_toReal hS_ne_top, ← ENNReal.ofReal_toReal hEstar_ne_top]
        refine ENNReal.ofReal_le_ofReal ?_
        have hbound : ∀ n : ℕ, S.toReal - 1 / ((n : ℝ) + 1) ≤ (μ Estar).toReal := fun n ↦ by
          have h1 : ENNReal.ofReal (S.toReal - 1 / ((n : ℝ) + 1)) ≤ μ Estar :=
            (hEseq n).le.trans (measure_mono (subset_iUnion (fun k ↦ (Eseq k).1) n))
          by_cases hnn : 0 ≤ S.toReal - 1 / ((n : ℝ) + 1)
          · exact (ENNReal.ofReal_le_iff_le_toReal hEstar_ne_top).mp h1
          · linarith [ENNReal.toReal_nonneg (a := μ Estar)]
        have hlim : Tendsto (fun n : ℕ ↦ S.toReal - 1 / ((n : ℝ) + 1)) atTop (𝓝 S.toReal) := by
          conv_rhs => rw [← sub_zero S.toReal]
          exact tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact le_of_tendsto hlim (Eventually.of_forall hbound)
      exact ⟨Estar, hEstarC, le_antisymm hle hge⟩
  rcases hexE with ⟨E, ⟨hEm, hEΩ, hEcap⟩, hμE⟩
  let μ₀ : Measure (EuclideanSpace ℝ (Fin N)) := μ.restrict (Ω \ E)
  let μs : Measure (EuclideanSpace ℝ (Fin N)) := μ.restrict E
  have hsplit : μ.restrict Ω = μ₀.restrict Ω + μs.restrict Ω := by
    refine Measure.ext fun A hAm ↦ ?_
    rw [add_apply, Measure.restrict_apply hAm, Measure.restrict_apply hAm,
      Measure.restrict_apply hAm]
    dsimp only [μ₀, μs]
    rw [Measure.restrict_apply (hAm.inter hΩm), Measure.restrict_apply (hAm.inter hΩm),
      show (A ∩ Ω) ∩ (Ω \ E) = (A ∩ Ω) \ E by ext x; simp; tauto,
      show (A ∩ Ω) ∩ E = (A ∩ Ω) ∩ E from rfl,
      add_comm, measure_inter_add_sdiff (A ∩ Ω) hEm]
  have hfin₀ : IsFiniteMeasure (μ₀.restrict Ω) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (Measure.restrict_apply_le _ _).trans_lt hμ⟩
  have hfins : IsFiniteMeasure (μs.restrict Ω) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (Measure.restrict_apply_le _ _).trans_lt hμ⟩
  have hdiff : IsPCapDiffuseOn p Ω μ₀ := isPCapDiffuseOn_iff.mpr fun F hFm hFΩ hFcap ↦ by
    have hUnionC : E ∪ F ∈ C :=
      ⟨hEm.union hFm, union_subset hEΩ hFΩ,
        MeasureTheory.relSobolevOuterCapacity_union_eq_zero volume hp hEcap hFcap⟩
    have hle : μ (E ∪ F) ≤ μ E := by
      rw [hμE]
      exact le_iSup (fun G : C ↦ μ G.1) ⟨E ∪ F, hUnionC⟩
    have hadd : μ E + μ (F \ E) ≤ μ E + 0 := by
      rw [add_zero, ← measure_union disjoint_sdiff_self_right (hFm.diff hEm), union_sdiff_self]
      exact hle
    have hμE_ne : μ E ≠ ⊤ := (hμE.trans_le hS_le |>.trans_lt hμ).ne
    have hzero : μ (F \ E) = 0 :=
      nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left hμE_ne).mp hadd)
    dsimp only [μ₀]
    rw [Measure.restrict_apply hFm, show F ∩ (Ω \ E) = F \ E by
      ext x; exact ⟨fun ⟨hxF, _, hxE⟩ ↦ ⟨hxF, hxE⟩, fun ⟨hxF, hxE⟩ ↦ ⟨hxF, hFΩ hxF, hxE⟩⟩]
    exact hzero
  have hconc : IsPCapConcentratedOn p Ω μs := isPCapConcentratedOn_iff.mpr
    ⟨E, hEm, hEΩ, hEcap, by
      dsimp only [μs]
      rw [Measure.restrict_apply (hΩm.diff hEm), sdiff_inter_self, measure_empty]⟩
  exact ⟨μ₀, μs, hsplit, hfin₀, hfins, hdiff, hconc⟩

end DiffuseSingular

/-! ### 2. Coordinatewise `Lᵖ` Duality and Fast Gradient-Decay Vanishing -/

section DualityHelpers

variable {N : ℕ}

/-- Riesz–Lebesgue integral representation on `L^p(ν; ℝ^N)` for `1 < p < ∞` and `σ`-finite `ν`. -/
private lemma exists_lp_inner_eq {ν : Measure (EuclideanSpace ℝ (Fin N))} [SigmaFinite ν]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (Λ : StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin N)) p ν)) :
    ∃ G : Lp (EuclideanSpace ℝ (Fin N)) q ν,
      ∀ W : Lp (EuclideanSpace ℝ (Fin N)) p ν, Λ W = ∫ x, ⟪G x, W x⟫_ℝ ∂ν := by
  have hqp : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N))
  let ι := fun i ↦ (ContinuousLinearMap.toSpanSingleton ℝ (b.toBasis i)).compLpL p ν
  let h : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) → Lp ℝ q ν :=
    fun i ↦ (Lp.dualEquiv ℝ ν q p hp hp_top).symm (Λ.comp (ι i))
  let G : Lp (EuclideanSpace ℝ (Fin N)) q ν :=
    ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (b.toBasis i)).compLpL q ν (h i)
  refine ⟨G, fun W ↦ ?_⟩
  conv_lhs => rw [TauCeti.eq_sum_basis_compLpL b.toBasis W]
  rw [map_sum]
  have hsum : ∑ i, Λ ((ContinuousLinearMap.toSpanSingleton ℝ (b.toBasis i)).compLpL p ν
      ((b.toBasis.coord i).toContinuousLinearMap.compLpL p ν W)) =
      ∑ i, ∫ x, h i x * ((b.toBasis.coord i).toContinuousLinearMap.compLpL p ν W) x ∂ν :=
    Finset.sum_congr rfl fun i _ ↦
      (Lp.integral_dualEquiv_symm_mul hp hp_top (Λ.comp (ι i)) _).symm
  rw [hsum]
  have hint : ∀ i, Integrable (fun x ↦
      h i x * ((b.toBasis.coord i).toContinuousLinearMap.compLpL p ν W) x) ν := fun i ↦
    (Lp.memLp (h i)).integrable_mul (Lp.memLp _)
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun i ↦ (ContinuousLinearMap.toSpanSingleton ℝ (b.toBasis i)).compLpL q ν (h i)),
    ae_all_iff.mpr (fun i ↦
      (ContinuousLinearMap.toSpanSingleton ℝ (b.toBasis i)).coeFn_compLpL (h i)),
    ae_all_iff.mpr (fun i ↦ (b.toBasis.coord i).toContinuousLinearMap.coeFn_compLpL W)]
    with x hG hvec hcoord
  rw [hG, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hvec i, hcoord i, ContinuousLinearMap.toSpanSingleton_apply, real_inner_smul_left]
  congr 1
  rw [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]

/-- A test-function sequence in `𝓓(Ω, ℝ)` whose `L^p(Ω)` gradient norms decay at rate `16^{-n}`
converges to `0` almost everywhere with respect to every finite `p`-capacity diffuse measure. -/
private lemma ae_tendsto_zero_of_testFunctionSeq_grad_fast {p : ℝ} (hp : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {ν : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasure (ν.restrict Ω)]
    (hν : IsPCapDiffuseOn p Ω ν) {φSeq : ℕ → 𝓓(⟨Ω, hΩ⟩, ℝ)}
    (hfast : ∀ n, (eLpNorm (gradient (φSeq n : EuclideanSpace ℝ (Fin N) → ℝ))
      (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤ (1 / 16 : ℝ) ^ n) :
    ∀ᵐ x ∂(ν.restrict Ω),
      Tendsto (fun n ↦ (φSeq n : EuclideanSpace ℝ (Fin N) → ℝ) x) atTop (𝓝 0) := by
  let ψSeq : ℕ → 𝓓(⟨Ω, hΩ⟩, ℝ) := fun k ↦ if Even k then φSeq (k / 2) else 0
  have hψ_fast : ∀ k, (eLpNorm (fun x ↦
      gradient (ψSeq (k + 1) : EuclideanSpace ℝ (Fin N) → ℝ) x -
      gradient (ψSeq k : EuclideanSpace ℝ (Fin N) → ℝ) x)
      (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤ 1 * (1 / 4 : ℝ) ^ k := fun k ↦ by
    rw [one_mul]
    by_cases hk : Even k
    · rcases hk with ⟨m, hm⟩
      have hke : k = 2 * m := by omega
      have hnot : ¬ Even (k + 1) := by rw [hke]; intro ⟨j, hj⟩; omega
      have hψ1 : ψSeq (k + 1) = 0 := by simp [ψSeq, hnot]
      have hψ0 : ψSeq k = φSeq m := by simp [ψSeq, hke]
      have hfun : (fun x ↦ gradient (ψSeq (k + 1) : EuclideanSpace ℝ (Fin N) → ℝ) x -
          gradient (ψSeq k : EuclideanSpace ℝ (Fin N) → ℝ) x) =
          -(gradient (φSeq m : EuclideanSpace ℝ (Fin N) → ℝ)) := by
        ext x
        simp [hψ1, hψ0, gradient]
      rw [hfun, eLpNorm_neg]
      calc (eLpNorm (gradient (φSeq m : EuclideanSpace ℝ (Fin N) → ℝ))
              (ENNReal.ofReal p) (volume.restrict Ω)).toReal
          ≤ (1 / 16 : ℝ) ^ m := hfast m
        _ = (1 / 4 : ℝ) ^ k := by
            rw [hke, pow_mul]; norm_num
    · have hk1 : Even (k + 1) := by
        rcases Nat.even_or_odd k with he | ⟨m, hm⟩
        · exact absurd he hk
        · exact ⟨m + 1, by omega⟩
      rcases hk1 with ⟨m, hm⟩
      have hke1 : k + 1 = 2 * m := by omega
      have hψ1 : ψSeq (k + 1) = φSeq m := by simp [ψSeq, hke1]
      have hψ0 : ψSeq k = 0 := by simp [ψSeq, hk]
      have hfun : (fun x ↦ gradient (ψSeq (k + 1) : EuclideanSpace ℝ (Fin N) → ℝ) x -
          gradient (ψSeq k : EuclideanSpace ℝ (Fin N) → ℝ) x) =
          gradient (φSeq m : EuclideanSpace ℝ (Fin N) → ℝ) := by
        ext x
        simp [hψ1, hψ0, gradient]
      rw [hfun]
      calc (eLpNorm (gradient (φSeq m : EuclideanSpace ℝ (Fin N) → ℝ))
              (ENNReal.ofReal p) (volume.restrict Ω)).toReal
          ≤ (1 / 16 : ℝ) ^ m := hfast m
        _ = (1 / 4 : ℝ) ^ (k + 1) := by rw [hke1, pow_mul]; norm_num
        _ ≤ (1 / 4 : ℝ) ^ k := by
            rw [pow_succ]
            exact mul_le_of_le_one_right (by positivity) (by norm_num)
  obtain ⟨B, hBm, hBΩ, hBcap, hBcauchy⟩ :=
    ae_cauchy_of_testFunctionSeq_fast hp hΩ zero_le_one hψ_fast
  have hνB : ν B = 0 :=
    measure_eq_zero_of_forall_compact_relSobolevCapacity_zero hΩ hν hBm hBΩ hBcap
  rw [ae_iff, Measure.restrict_apply' hΩ.measurableSet]
  refine measure_mono_null (fun x hx ↦ ?_) hνB
  by_contra hxB
  have hc : CauchySeq (fun k ↦ (ψSeq k : EuclideanSpace ℝ (Fin N) → ℝ) x) :=
    hBcauchy x ⟨hx.2, hxB⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  have hodd : Tendsto (fun m ↦ (ψSeq (2 * m + 1) : EuclideanSpace ℝ (Fin N) → ℝ) x)
      atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_mono (fun m ↦ show m ≤ 2 * m + 1 by omega) tendsto_id)
  have hodd0 : (fun m ↦ (ψSeq (2 * m + 1) : EuclideanSpace ℝ (Fin N) → ℝ) x) = fun _ ↦ 0 := by
    ext m
    have hnot : ¬ Even (2 * m + 1) := fun ⟨j, hj⟩ ↦ by omega
    simp [ψSeq, hnot]
  rw [hodd0] at hodd
  have hL0 : L = 0 := tendsto_nhds_unique hodd tendsto_const_nhds
  have heven : Tendsto (fun m ↦ (ψSeq (2 * m) : EuclideanSpace ℝ (Fin N) → ℝ) x)
      atTop (𝓝 0) :=
    hL0 ▸ hL.comp (tendsto_atTop_mono (fun m ↦ show m ≤ 2 * m by omega) tendsto_id)
  have heven_eq : (fun m ↦ (ψSeq (2 * m) : EuclideanSpace ℝ (Fin N) → ℝ) x) =
      fun m ↦ (φSeq m : EuclideanSpace ℝ (Fin N) → ℝ) x := by
    ext m
    have hev : Even (2 * m) := ⟨m, by omega⟩
    simp [ψSeq, hev]
  rw [heven_eq] at heven
  exact hx.1 heven

end DualityHelpers

/-! ### 3. Hahn–Banach Atomic Divergence Extraction -/

section HahnBanachExtraction

variable {N : ℕ}

/-- **Feyel–de La Pradelle / Boccardo–Gallouët–Orsina atomic extraction:** for any nonzero finite
`p`-capacity diffuse Borel measure `ν` on an open set `Ω ⊆ ℝ^N` (`1 < p`), there exist a
measurable function `w : ℝ^N → [0, 1]` with `∫ x in Ω, w x ∂ν > 0` and a vector field
`g ∈ L^{p/(p-1)}(Ω; ℝ^N)` such that `w dν = -div g` against `𝓓(Ω, ℝ)`. -/
theorem exists_diffuse_density_divergence_rep {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {ν : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasure (ν.restrict Ω)]
    (hν : IsPCapDiffuseOn p Ω ν) (hν_pos : 0 < ν Ω) :
    ∃ (w : EuclideanSpace ℝ (Fin N) → ℝ)
      (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      Measurable w ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
      0 < ∫ x in Ω, w x ∂ν ∧
      MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ∧
      ∀ φ : 𝓓(⟨Ω, hΩ⟩, ℝ),
        ∫ x in Ω, w x * φ x ∂ν =
          ∫ x in Ω, (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) (g x) ∂volume := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  let pE : ℝ≥0∞ := ENNReal.ofReal p
  let q : ℝ := p / (p - 1)
  let qE : ℝ≥0∞ := ENNReal.ofReal q
  have hpE_gt1 : 1 < pE := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hp_pos).mpr hp1
  have hpE_ne_top : pE ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hpE_ge1 : Fact (1 ≤ pE) := ⟨hpE_gt1.le⟩
  have hq1 : 1 < q := by
    dsimp only [q]
    rw [one_lt_div (sub_pos.mpr hp1)]
    linarith
  have hqE_ge1 : Fact (1 ≤ qE) := ⟨ENNReal.one_le_ofReal.mpr hq1.le⟩
  have hconjR : Real.HolderConjugate p q :=
    Real.holderConjugate_iff.mpr ⟨hp1, by
      dsimp only [q]; field_simp [(sub_pos.mpr hp1).ne']; ring⟩
  have hconjE : pE.HolderConjugate qE := hconjR.ennrealOfReal
  let μV : Measure (EuclideanSpace ℝ (Fin N)) := volume.restrict Ω
  let νΩ : Measure (EuclideanSpace ℝ (Fin N)) := ν.restrict Ω
  let X := Lp (EuclideanSpace ℝ (Fin N)) pE μV × Lp ℝ 1 νΩ
  have hgrad_mem : ∀ φ : 𝓓(⟨Ω, hΩ⟩, ℝ),
      MemLp (gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ)) pE μV := fun φ ↦
    (((φ.contDiff.continuous_gradient (by simp)).memLp_of_hasCompactSupport
      (((φ.hasCompactSupport.fderiv ℝ).comp_left (map_zero _)))).restrict Ω)
  have hφ_mem : ∀ φ : 𝓓(⟨Ω, hΩ⟩, ℝ),
      MemLp (φ : EuclideanSpace ℝ (Fin N) → ℝ) 1 νΩ := fun φ ↦ by
    obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.contDiff.continuous
    exact MemLp.of_bound φ.contDiff.continuous.aestronglyMeasurable C (Eventually.of_forall hC)
  let C : Set X :=
    {z | ∃ φ : 𝓓(⟨Ω, hΩ⟩, ℝ),
      z.1 = (hgrad_mem φ).toLp (gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ)) ∧
      ∀ᵐ x ∂νΩ, z.2 x ≤ φ x}
  have hgrad_lin : ∀ (a b : ℝ) (φ₁ φ₂ : 𝓓(⟨Ω, hΩ⟩, ℝ)),
      gradient ((a • φ₁ + b • φ₂ : 𝓓(⟨Ω, hΩ⟩, ℝ)) : EuclideanSpace ℝ (Fin N) → ℝ) =
      a • gradient (φ₁ : EuclideanSpace ℝ (Fin N) → ℝ) +
      b • gradient (φ₂ : EuclideanSpace ℝ (Fin N) → ℝ) := fun a b φ₁ φ₂ ↦ by
    funext x
    have hd1 := ((φ₁.contDiff.differentiable (by simp) x).hasFDerivAt).const_smul a
    have hd2 := ((φ₂.contDiff.differentiable (by simp) x).hasFDerivAt).const_smul b
    have hd := hd1.add hd2
    change (InnerProductSpace.toDual ℝ _).symm
      (fderiv ℝ (a • (φ₁ : EuclideanSpace ℝ (Fin N) → ℝ) +
        b • (φ₂ : EuclideanSpace ℝ (Fin N) → ℝ)) x) = _
    rw [hd.fderiv, map_add, map_smul, map_smul]
    rfl
  have hC_zero : (0 : X) ∈ C := by
    refine ⟨0, ?_, ?_⟩
    · refine Lp.ext ?_
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) pE μV,
        (hgrad_mem 0).coeFn_toLp] with x hx0 hxt
      change (0 : Lp (EuclideanSpace ℝ (Fin N)) pE μV) x = _
      rw [hx0, hxt]; simp [gradient]
    · filter_upwards [Lp.coeFn_zero ℝ 1 νΩ] with x hx0
      change (0 : Lp ℝ 1 νΩ) x ≤ (0 : 𝓓(⟨Ω, hΩ⟩, ℝ)) x
      rw [hx0]; simp
  have hC_cone : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → ∀ {z₁ z₂ : X}, z₁ ∈ C → z₂ ∈ C →
      a • z₁ + b • z₂ ∈ C := by
    rintro a b ha hb z₁ z₂ ⟨φ₁, h1g, h1le⟩ ⟨φ₂, h2g, h2le⟩
    refine ⟨a • φ₁ + b • φ₂, ?_, ?_⟩
    · refine Lp.ext ?_
      filter_upwards [Lp.coeFn_add (a • z₁.1) (b • z₂.1), Lp.coeFn_smul a z₁.1,
        Lp.coeFn_smul b z₂.1, (hgrad_mem φ₁).coeFn_toLp, (hgrad_mem φ₂).coeFn_toLp,
        (hgrad_mem (a • φ₁ + b • φ₂)).coeFn_toLp] with x hadd hs1 hs2 hg1 hg2 hg12
      change (a • z₁.1 + b • z₂.1) x = _
      rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, h1g, h2g, hg1, hg2, hg12,
        hgrad_lin a b φ₁ φ₂]
      rfl
    · filter_upwards [Lp.coeFn_add (a • z₁.2) (b • z₂.2), Lp.coeFn_smul a z₁.2,
        Lp.coeFn_smul b z₂.2, h1le, h2le] with x hadd hs1 hs2 hle1 hle2
      change (a • z₁.2 + b • z₂.2) x ≤ a * φ₁ x + b * φ₂ x
      rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hle1 ha) (mul_le_mul_of_nonneg_left hle2 hb)
  have hC_conv : Convex ℝ C := fun _ hz₁ _ hz₂ a b ha hb _ ↦ hC_cone ha hb hz₁ hz₂
  have h1_mem : MemLp (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) 1 νΩ := memLp_const (1 : ℝ)
  let z₀ : X := (0, h1_mem.toLp (fun _ ↦ (1 : ℝ)))
  have hz₀_not : z₀ ∉ closure C := by
    intro hmem
    have happrox : ∀ n : ℕ, ∃ z ∈ C, dist z₀ z < (1 / 16 : ℝ) ^ n := fun n ↦
      Metric.mem_closure_iff.mp hmem ((1 / 16 : ℝ) ^ n) (by positivity)
    choose zSeq hzSeqC hzSeq_dist using happrox
    choose φSeq hφSeq_g hφSeq_le using hzSeqC
    have hgrad_fast : ∀ n, (eLpNorm (gradient (φSeq n : EuclideanSpace ℝ (Fin N) → ℝ))
        (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤ (1 / 16 : ℝ) ^ n := fun n ↦ by
      have h1 : ‖(zSeq n).1‖ ≤ dist z₀ (zSeq n) := by
        rw [← dist_zero_left, Prod.dist_eq]
        exact le_max_left _ _
      have hnorm : (eLpNorm (gradient (φSeq n : EuclideanSpace ℝ (Fin N) → ℝ))
          pE μV).toReal = ‖(zSeq n).1‖ := by
        rw [Lp.norm_def, hφSeq_g n, eLpNorm_congr_ae (hgrad_mem (φSeq n)).coeFn_toLp]
      exact hnorm.le.trans (h1.trans (hzSeq_dist n).le)
    have hφ_zero : ∀ᵐ x ∂νΩ,
        Tendsto (fun n ↦ (φSeq n : EuclideanSpace ℝ (Fin N) → ℝ) x) atTop (𝓝 0) :=
      ae_tendsto_zero_of_testFunctionSeq_grad_fast hp1.le hΩ hν hgrad_fast
    have hdist2 : ∀ n, ‖(zSeq n).2 - z₀.2‖ ≤ (1 / 16 : ℝ) ^ n := fun n ↦ by
      rw [← dist_eq_norm, dist_comm]
      have hle : dist z₀.2 (zSeq n).2 ≤ dist z₀ (zSeq n) := by
        rw [Prod.dist_eq]; exact le_max_right _ _
      exact hle.trans (hzSeq_dist n).le
    have hterm_meas : ∀ n, AEMeasurable (fun x ↦ ‖(zSeq n).2 x - z₀.2 x‖ₑ) νΩ := fun n ↦
      ((Lp.aestronglyMeasurable (zSeq n).2).sub (Lp.aestronglyMeasurable z₀.2)).eNorm
    have hlint_lt : ∫⁻ x, (∑' n, ‖(zSeq n).2 x - z₀.2 x‖ₑ) ∂νΩ ≠ (∞ : ℝ≥0∞) := by
      rw [lintegral_tsum hterm_meas]
      have hterm : ∀ n, ∫⁻ x, ‖(zSeq n).2 x - z₀.2 x‖ₑ ∂νΩ ≤ ENNReal.ofReal ((1 / 16 : ℝ) ^ n) :=
        fun n ↦ by
          have heq : ∫⁻ x, ‖(zSeq n).2 x - z₀.2 x‖ₑ ∂νΩ = ‖(zSeq n).2 - z₀.2‖ₑ := by
            rw [Lp.eNorm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
            exact lintegral_congr_ae ((Lp.coeFn_sub (zSeq n).2 z₀.2).symm.mono fun x hx ↦ by
              dsimp only
              rw [← Pi.sub_apply, hx])
          rw [heq, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hdist2 n)
      have hsum_fin : (∑' n : ℕ, ENNReal.ofReal ((1 / 16 : ℝ) ^ n)) < (∞ : ℝ≥0∞) := by
        have hgeom : Summable (fun n : ℕ ↦ (1 / 16 : ℝ) ^ n) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hgeom]
        exact ENNReal.ofReal_lt_top
      exact ((tsum_le_tsum hterm).trans_lt hsum_fin).ne
    have hz2_ae : ∀ᵐ x ∂νΩ, Tendsto (fun n ↦ (zSeq n).2 x) atTop (𝓝 (z₀.2 x)) := by
      have hae_fin : ∀ᵐ x ∂νΩ, (∑' n, ‖(zSeq n).2 x - z₀.2 x‖ₑ) ≠ (∞ : ℝ≥0∞) :=
        ae_lt_top' (AEMeasurable.tsum hterm_meas) hlint_lt |>.mono fun _ hx ↦ hx.ne
      filter_upwards [hae_fin] with x hx
      have hsumm : Summable (fun n ↦ ‖(zSeq n).2 x - z₀.2 x‖) := by
        have htsum : (∑' n, ENNReal.ofReal ‖(zSeq n).2 x - z₀.2 x‖) ≠ (∞ : ℝ≥0∞) := by
          simpa only [ofReal_norm] using hx
        exact ENNReal.summable_toReal htsum |>.congr fun n ↦
          ENNReal.toReal_ofReal (norm_nonneg _)
      exact tendsto_iff_norm_sub_tendsto_zero.mpr hsumm.tendsto_atTop_zero
    have hcontra_ae : ∀ᵐ x ∂νΩ, False := by
      filter_upwards [hz2_ae, hφ_zero, ae_all_iff.mpr hφSeq_le, h1_mem.coeFn_toLp] with
        x hx2 hxφ hxle hx1
      have hx2' : Tendsto (fun n ↦ (zSeq n).2 x) atTop (𝓝 (1 : ℝ)) := by
        have hz0x : z₀.2 x = 1 := hx1
        rwa [hz0x] at hx2
      have hle0 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto hx2' hxφ (Eventually.of_forall hxle)
      linarith
    have hνΩ_zero : νΩ univ = 0 := by
      have h1 : νΩ {x | ¬ False} = 0 := ae_iff.mp hcontra_ae
      simpa using h1
    rw [Measure.restrict_apply_univ] at hνΩ_zero
    exact hν_pos.ne' hνΩ_zero
  obtain ⟨Λ, u, hC_lt, hu_lt⟩ :=
    geometric_hahn_banach_closed_point hC_conv.closure isClosed_closure hz₀_not
  have hu_pos : 0 < u := by
    have h0 := hC_lt 0 (subset_closure hC_zero)
    simpa using h0
  have hΛ_z₀ : 0 < Λ z₀ := hu_pos.trans hu_lt
  have hΛ_C : ∀ z ∈ C, Λ z ≤ 0 := fun z hz ↦ by
    by_contra hpos
    push Not at hpos
    set t : ℝ := (u + 1) / Λ z
    have ht : 0 ≤ t := by positivity
    have htz : t • z ∈ C := by
      simpa using hC_cone ht le_rfl hz hC_zero
    have hlt := hC_lt (t • z) (subset_closure htz)
    rw [map_smul, smul_eq_mul, show t * Λ z = u + 1 by dsimp only [t]; field_simp [hpos.ne']] at hlt
    linarith
  let Λ₁ : StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin N)) pE μV) :=
    Λ.comp (ContinuousLinearMap.inl ℝ _ _)
  let Λ₂ : StrongDual ℝ (Lp ℝ 1 νΩ) :=
    Λ.comp (ContinuousLinearMap.inr ℝ _ _)
  have hΛ_split : ∀ (a : Lp (EuclideanSpace ℝ (Fin N)) pE μV) (b : Lp ℝ 1 νΩ),
      Λ (a, b) = Λ₁ a + Λ₂ b := fun a b ↦ by
    change Λ (a, b) = Λ (a, 0) + Λ (0, b)
    rw [← map_add]
    congr 1
    rw [Prod.mk_add_mk, add_zero, zero_add]
  obtain ⟨G, hG⟩ := exists_lp_inner_eq (q := qE) hpE_gt1 hpE_ne_top Λ₁
  let W : Lp ℝ ∞ νΩ := (Lp.dualOneEquiv ℝ νΩ).symm Λ₂
  have hW : ∀ f : Lp ℝ 1 νΩ, Λ₂ f = ∫ x, W x * f x ∂νΩ := fun f ↦
    (Lp.integral_dualOneEquiv_symm_mul Λ₂ f).symm
  have hW_int : Integrable (W : EuclideanSpace ℝ (Fin N) → ℝ) νΩ :=
    (Lp.memLp W).integrable le_top
  have hW_set_nn : ∀ A : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet A →
      0 ≤ ∫ x in A, W x ∂νΩ := fun A hAm ↦ by
    let fA : Lp ℝ 1 νΩ := -indicatorConstLp 1 hAm (measure_ne_top νΩ A) (1 : ℝ)
    have hfA_C : ((0 : Lp (EuclideanSpace ℝ (Fin N)) pE μV), fA) ∈ C := by
      refine ⟨0, ?_, ?_⟩
      · refine Lp.ext ?_
        filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) pE μV,
          (hgrad_mem 0).coeFn_toLp] with x hx0 hxt
        rw [hx0, hxt]; simp [gradient]
      · filter_upwards [Lp.coeFn_neg (indicatorConstLp 1 hAm (measure_ne_top νΩ A) (1 : ℝ)),
          indicatorConstLp_coeFn (p := 1) (hs := hAm) (hμs := measure_ne_top νΩ A) (c := (1 : ℝ))]
          with x hneg hind
        rw [hneg, Pi.neg_apply, hind]
        change -(A.indicator (fun _ ↦ (1 : ℝ)) x) ≤ 0
        by_cases hxA : x ∈ A <;> simp [hxA]
    have hle : Λ₂ fA ≤ 0 := by
      have h0 := hΛ_C (0, fA) hfA_C
      rw [hΛ_split, map_zero, zero_add] at h0
      exact h0
    rw [hW fA] at hle
    have heq : ∫ x, W x * fA x ∂νΩ = -∫ x in A, W x ∂νΩ := by
      rw [← integral_neg, ← integral_indicator hAm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg (indicatorConstLp 1 hAm (measure_ne_top νΩ A) (1 : ℝ)),
        indicatorConstLp_coeFn (p := 1) (hs := hAm) (hμs := measure_ne_top νΩ A) (c := (1 : ℝ))]
        with x hneg hind
      rw [hneg, Pi.neg_apply, hind]
      by_cases hxA : x ∈ A <;> simp [hxA]
    linarith
  let wRaw : EuclideanSpace ℝ (Fin N) → ℝ := (Lp.aestronglyMeasurable W).mk W
  have hwRaw_meas : Measurable wRaw := (Lp.aestronglyMeasurable W).stronglyMeasurable_mk.measurable
  have hwRaw_ae : (W : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[νΩ] wRaw :=
    (Lp.aestronglyMeasurable W).ae_eq_mk
  have hwRaw_nn : ∀ᵐ x ∂νΩ, 0 ≤ wRaw x := by
    let A : Set (EuclideanSpace ℝ (Fin N)) := {x | wRaw x < 0}
    have hAm : MeasurableSet A := measurableSet_lt hwRaw_meas measurable_const
    have hA_int_nn : 0 ≤ ∫ x in A, wRaw x ∂νΩ := by
      have hcongr : ∫ x in A, wRaw x ∂νΩ = ∫ x in A, W x ∂νΩ :=
        setIntegral_congr_ae hAm (hwRaw_ae.symm.mono fun x hx _ ↦ hx)
      rw [hcongr]
      exact hW_set_nn A hAm
    have hneg_zero : ∫ x in A, (-wRaw x) ∂νΩ = 0 := by
      have hnn : 0 ≤ᵐ[νΩ.restrict A] fun x ↦ -wRaw x :=
        (ae_restrict_mem hAm).mono fun x hx ↦ neg_nonneg.mpr (le_of_lt hx)
      have h1 : 0 ≤ ∫ x in A, (-wRaw x) ∂νΩ := integral_nonneg_of_ae hnn
      rw [integral_neg] at h1 ⊢
      linarith
    have hintA : IntegrableOn (fun x ↦ -wRaw x) A νΩ :=
      (hW_int.congr hwRaw_ae).neg.integrableOn
    have hzero_ae := (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem hAm).mono fun x hx ↦ neg_nonneg.mpr (le_of_lt hx)) hintA).mp hneg_zero
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' hAm] at hzero_ae
    have hA_zero : νΩ A = 0 := by
      have hsub : A ⊆ {x | ¬ (-wRaw x = 0)} ∩ A := fun x hxA ↦
        ⟨fun h0 ↦ by have hlt : wRaw x < 0 := hxA; linarith, hxA⟩
      exact measure_mono_null hsub hzero_ae
    rw [ae_iff]
    exact measure_mono_null (fun x hx ↦ not_le.mp hx) hA_zero
  set M : ℝ := ‖W‖ + 1
  have hM_pos : 0 < M := by positivity
  have hwRaw_le : ∀ᵐ x ∂νΩ, wRaw x ≤ M := by
    filter_upwards [hwRaw_ae, ae_le_eLpNormEssSup (f := (W : EuclideanSpace ℝ (Fin N) → ℝ))
      (μ := νΩ)] with x hxeq hbd
    have hne : eLpNormEssSup (W : EuclideanSpace ℝ (Fin N) → ℝ) νΩ ≠ (∞ : ℝ≥0∞) := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable W)]
      exact (Lp.eLpNorm_lt_top W).ne
    have hnorm_le : ‖W x‖ ≤ ‖W‖ := by
      rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable W)]
      rw [← ofReal_norm] at hbd
      exact (ENNReal.ofReal_le_iff_le_toReal hne).mp hbd
    rw [← hxeq]
    exact (le_abs_self (W x)).trans (hnorm_le.trans (by linarith))
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ max 0 (min 1 (M⁻¹ * wRaw x))
  have hw_meas : Measurable w :=
    measurable_const.max (measurable_const.min (measurable_const.mul hwRaw_meas))
  have hw_bounds : ∀ x, 0 ≤ w x ∧ w x ≤ 1 := fun x ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  have hw_ae : ∀ᵐ x ∂νΩ, w x = M⁻¹ * W x := by
    filter_upwards [hwRaw_ae, hwRaw_nn, hwRaw_le] with x hxeq hnn hle
    have h0 : 0 ≤ M⁻¹ * wRaw x := mul_nonneg (inv_nonneg.mpr hM_pos.le) hnn
    have h1 : M⁻¹ * wRaw x ≤ 1 := by
      rw [inv_mul_le_iff₀ hM_pos, mul_one]; exact hle
    dsimp only [w]
    rw [min_eq_right h1, max_eq_right h0, hxeq]
  have hint_W_pos : 0 < ∫ x, W x ∂νΩ := by
    have hz0_eq : Λ z₀ = ∫ x, W x ∂νΩ := by
      dsimp only [z₀]
      rw [hΛ_split, map_zero, zero_add, hW]
      refine integral_congr_ae ?_
      filter_upwards [h1_mem.coeFn_toLp] with x hx1
      rw [hx1, mul_one]
    linarith
  have hw_pos : 0 < ∫ x in Ω, w x ∂ν := by
    have heq : ∫ x in Ω, w x ∂ν = M⁻¹ * ∫ x, W x ∂νΩ := by
      rw [← integral_const_mul]
      exact integral_congr_ae hw_ae
    rw [heq]
    exact mul_pos (inv_pos.mpr hM_pos) hint_W_pos
  let g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦ -(M⁻¹ • G x)
  have hg_mem : MemLp g qE μV := ((Lp.memLp G).const_smul M⁻¹).neg
  refine ⟨w, g, hw_meas, hw_bounds, hw_pos, hg_mem, fun φ ↦ ?_⟩
  let Vφ : Lp (EuclideanSpace ℝ (Fin N)) pE μV :=
    (hgrad_mem φ).toLp (gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ))
  let hφ : Lp ℝ 1 νΩ := (hφ_mem φ).toLp (φ : EuclideanSpace ℝ (Fin N) → ℝ)
  have hmem_pos : (Vφ, hφ) ∈ C :=
    ⟨φ, rfl, (hφ_mem φ).coeFn_toLp.mono fun _ hx ↦ hx.le⟩
  have hmem_neg : (-Vφ, -hφ) ∈ C := by
    refine ⟨-φ, ?_, ?_⟩
    · refine Lp.ext ?_
      filter_upwards [Lp.coeFn_neg Vφ, (hgrad_mem φ).coeFn_toLp,
        (hgrad_mem (-φ)).coeFn_toLp] with x hneg hg hgn
      rw [hneg, Pi.neg_apply, hg, hgn]
      have hd := (φ.contDiff.differentiable (by simp) x).hasFDerivAt.neg
      change -gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ) x =
        (InnerProductSpace.toDual ℝ _).symm
          (fderiv ℝ (-(φ : EuclideanSpace ℝ (Fin N) → ℝ)) x)
      rw [hd.fderiv, map_neg]; rfl
    · filter_upwards [Lp.coeFn_neg hφ, (hφ_mem φ).coeFn_toLp] with x hneg hfv
      rw [hneg, Pi.neg_apply, hfv]; exact le_rfl
  have hΛ_zero : Λ (Vφ, hφ) = 0 := by
    have hle1 : Λ (Vφ, hφ) ≤ 0 := hΛ_C (Vφ, hφ) hmem_pos
    have hle2 : -Λ (Vφ, hφ) ≤ 0 := by
      have hneg := hΛ_C (-Vφ, -hφ) hmem_neg
      rw [show (-Vφ, -hφ) = -(Vφ, hφ) from rfl, map_neg] at hneg
      exact hneg
    linarith
  rw [hΛ_split, hG Vφ, hW hφ] at hΛ_zero
  have h1 : ∫ x, W x * hφ x ∂νΩ = ∫ x in Ω, W x * φ x ∂ν :=
    integral_congr_ae ((hφ_mem φ).coeFn_toLp.mono fun x hx ↦ by dsimp only [hφ]; rw [hx])
  have h2 : ∫ x, ⟪G x, Vφ x⟫_ℝ ∂μV =
      ∫ x in Ω, ⟪G x, gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ ∂volume :=
    integral_congr_ae ((hgrad_mem φ).coeFn_toLp.mono fun x hx ↦ by dsimp only [Vφ]; rw [hx])
  rw [h1, h2] at hΛ_zero
  have hw_int_eq : ∫ x in Ω, w x * φ x ∂ν = M⁻¹ * ∫ x in Ω, W x * φ x ∂ν := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hw_ae.mono fun x hx ↦ by dsimp only; rw [hx, mul_assoc])
  have hg_int_eq : ∫ x in Ω, (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) (g x) ∂volume =
      -(M⁻¹ * ∫ x in Ω, ⟪G x, gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ ∂volume) := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hgrad_inner : (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) (g x) =
        ⟪gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ) x, g x⟫_ℝ := by
      simp [gradient]
    dsimp only
    rw [hgrad_inner, real_inner_comm]
    dsimp only [g]
    rw [inner_neg_left, real_inner_smul_left]
  rw [hw_int_eq, hg_int_eq]
  have hW_neg : ∫ x in Ω, W x * φ x ∂ν =
      -(∫ x in Ω, ⟪G x, gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ ∂volume) := by
    linarith
  rw [hW_neg, mul_neg]

end HahnBanachExtraction

/-! ### 4. Density Exhaustion into a Divergence-Represented Partition of Unity -/

section DensityExhaustion

variable {N : ℕ}

/-- Every finite `p`-capacity diffuse Borel measure `ν` on an open set `Ω ⊆ ℝ^N` (`1 < p`) admits
a nonnegative measurable partition of unity `∑' n, u n x = 1` (`ν.restrict Ω`-a.e.) with each
`u n dν = -div (g n)` against `𝓓(Ω, ℝ)` for some `g n ∈ L^{p/(p-1)}(Ω; ℝ^N)`. -/
theorem exists_diffuse_divergence_series {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {ν : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasure (ν.restrict Ω)]
    (hν : IsPCapDiffuseOn p Ω ν) :
    ∃ (u : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
      (g : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      (∀ n, Measurable (u n)) ∧
      (∀ n x, 0 ≤ u n x) ∧
      (∀ x, (∑' n, u n x) ≤ 1) ∧
      (∀ᵐ x ∂(ν.restrict Ω), HasSum (fun n ↦ u n x) 1) ∧
      (∀ n, MemLp (g n) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) ∧
      (∀ n (φ : 𝓓(⟨Ω, hΩ⟩, ℝ)),
        ∫ x in Ω, u n x * φ x ∂ν =
          ∫ x in Ω, (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) (g n x) ∂volume) := by
  let νΩ : Measure (EuclideanSpace ℝ (Fin N)) := ν.restrict Ω
  let qE : ℝ≥0∞ := ENNReal.ofReal (p / (p - 1))
  let IsDivRep : (EuclideanSpace ℝ (Fin N) → ℝ) → Prop := fun v ↦
    Measurable v ∧ (∀ x, 0 ≤ v x) ∧
    ∃ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
      MemLp g qE (volume.restrict Ω) ∧
      ∀ φ : 𝓓(⟨Ω, hΩ⟩, ℝ),
        ∫ x in Ω, v x * φ x ∂ν =
          ∫ x in Ω, (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) (g x) ∂volume
  have hzero_rep : IsDivRep 0 :=
    ⟨measurable_const, fun _ ↦ le_rfl, 0, MemLp.zero, fun _ ↦ by simp⟩
  let Rem : Type :=
    {r : EuclideanSpace ℝ (Fin N) → ℝ // Measurable r ∧ ∀ x, 0 ≤ r x ∧ r x ≤ 1}
  let admSet : Rem → Set ℝ := fun r ↦
    {c : ℝ | ∃ v, IsDivRep v ∧ (∀ x, v x ≤ r.1 x) ∧ c = ∫ x in Ω, v x ∂ν}
  have hadm_ne : ∀ r : Rem, (admSet r).Nonempty := fun r ↦
    ⟨0, 0, hzero_rep, fun x ↦ (r.2.2 x).1, by simp⟩
  have hadm_bdd : ∀ r : Rem, BddAbove (admSet r) := fun r ↦ by
    refine ⟨ν.real Ω, ?_⟩
    rintro c ⟨v, ⟨hvm, hvnn, _⟩, hvr, rfl⟩
    have hv_int : IntegrableOn v Ω ν :=
      Integrable.of_bound hvm.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hvnn x)]
        exact (hvr x).trans (r.2.2 x).2)
    calc ∫ x in Ω, v x ∂ν ≤ ∫ _ in Ω, (1 : ℝ) ∂ν :=
          integral_mono hv_int (integrable_const 1) fun x ↦ (hvr x).trans (r.2.2 x).2
      _ = ν.real Ω := by simp [Measure.real]
  let supVal : Rem → ℝ := fun r ↦ sSup (admSet r)
  have hsup_nn : ∀ r : Rem, 0 ≤ supVal r := fun r ↦
    le_csSup (hadm_bdd r) ⟨0, hzero_rep, fun x ↦ (r.2.2 x).1, by simp⟩
  have hstep : ∀ r : Rem, ∃ v : EuclideanSpace ℝ (Fin N) → ℝ,
      IsDivRep v ∧ (∀ x, v x ≤ r.1 x) ∧ (1 / 2 : ℝ) * supVal r ≤ ∫ x in Ω, v x ∂ν := fun r ↦ by
    by_cases h0 : supVal r = 0
    · exact ⟨0, hzero_rep, fun x ↦ (r.2.2 x).1, by simp [h0]⟩
    · have hpos : 0 < supVal r := lt_of_le_of_ne (hsup_nn r) (Ne.symm h0)
      have hlt : (1 / 2 : ℝ) * supVal r < supVal r := by linarith
      obtain ⟨c, ⟨v, hvrep, hvr, rfl⟩, hgt⟩ := (lt_csSup_iff (hadm_bdd r) (hadm_ne r)).mp hlt
      exact ⟨v, hvrep, hvr, hgt.le⟩
  choose pickV hpickV_rep hpickV_le hpickV_int using hstep
  let nextRem : Rem → Rem := fun r ↦
    ⟨fun x ↦ r.1 x - pickV r x,
      r.2.1.sub (hpickV_rep r).1,
      fun x ↦ ⟨sub_nonneg.mpr (hpickV_le r x), by linarith [(r.2.2 x).2, (hpickV_rep r).2.1 x]⟩⟩
  let r0 : Rem := ⟨fun _ ↦ 1, measurable_const, fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩
  let rSeq : ℕ → Rem := fun n ↦ Nat.rec r0 (fun _ acc ↦ nextRem acc) n
  let u : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n ↦ pickV (rSeq n)
  have hu_rep : ∀ n, IsDivRep (u n) := fun n ↦ hpickV_rep (rSeq n)
  have hu_meas : ∀ n, Measurable (u n) := fun n ↦ (hu_rep n).1
  have hu_nn : ∀ n x, 0 ≤ u n x := fun n x ↦ (hu_rep n).2.1 x
  have hr_succ : ∀ n x, (rSeq (n + 1)).1 x = (rSeq n).1 x - u n x := fun _ _ ↦ rfl
  have hsum_rem : ∀ n x, (∑ k ∈ Finset.range n, u k x) + (rSeq n).1 x = 1 := fun n x ↦ by
    induction n with
    | zero => simp [rSeq, r0]
    | succ n ih =>
      rw [Finset.sum_range_succ, hr_succ]
      linarith
  have hu_summ : ∀ x, Summable (fun n ↦ u n x) := fun x ↦
    summable_of_sum_range_le (fun n ↦ hu_nn n x) fun n ↦ by
      linarith [hsum_rem n x, ((rSeq n).2.2 x).1]
  have hu_tsum_le : ∀ x, (∑' n, u n x) ≤ 1 := fun x ↦
    (hu_summ x).tsum_le_of_sum_range_le fun n ↦ by
      linarith [hsum_rem n x, ((rSeq n).2.2 x).1]
  let rInf : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ 1 - ∑' n, u n x
  have hrInf_meas : Measurable rInf :=
    measurable_const.sub (measurable_of_tendsto_metrizable
      (fun n ↦ Finset.measurable_sum _ fun k _ ↦ hu_meas k)
      (tendsto_pi_nhds.mpr fun x ↦ (hu_summ x).hasSum.tendsto_sum_nat))
  have hrInf_nn : ∀ x, 0 ≤ rInf x := fun x ↦ sub_nonneg.mpr (hu_tsum_le x)
  have hrInf_le_one : ∀ x, rInf x ≤ 1 := fun x ↦
    sub_le_self 1 (tsum_nonneg fun n ↦ hu_nn n x)
  have hrInf_le_rSeq : ∀ n x, rInf x ≤ (rSeq n).1 x := fun n x ↦ by
    have hle : ∑ k ∈ Finset.range n, u k x ≤ ∑' k, u k x :=
      (hu_summ x).sum_le_tsum (Finset.range n) (fun k _ ↦ hu_nn k x)
    linarith [hsum_rem n x]
  have hu_int : ∀ n, IntegrableOn (u n) Ω ν := fun n ↦
    Integrable.of_bound (hu_meas n).aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hu_nn n x)]
      exact (hpickV_le (rSeq n) x).trans ((rSeq n).2.2 x).2)
  have hint_summ : Summable (fun n ↦ ∫ x in Ω, u n x ∂ν) := by
    refine summable_of_sum_range_le (c := ν.real Ω)
      (fun n ↦ integral_nonneg fun x ↦ hu_nn n x) fun n ↦ ?_
    rw [← integral_finsetSum (Finset.range n) fun k _ ↦ hu_int k]
    calc ∫ x in Ω, (∑ k ∈ Finset.range n, u k x) ∂ν
        ≤ ∫ _ in Ω, (1 : ℝ) ∂ν :=
          integral_mono (integrable_finsetSum _ fun k _ ↦ hu_int k) (integrable_const 1) fun x ↦ by
            linarith [hsum_rem n x, ((rSeq n).2.2 x).1]
      _ = ν.real Ω := by simp [Measure.real]
  have hsup_zero : Tendsto (fun n ↦ supVal (rSeq n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ hsup_nn (rSeq n))
      (fun n ↦ show supVal (rSeq n) ≤ 2 * ∫ x in Ω, u n x ∂ν by linarith [hpickV_int (rSeq n)]) ?_
    simpa using hint_summ.tendsto_atTop_zero.const_mul (2 : ℝ)
  have hrInf_int : IntegrableOn rInf Ω ν :=
    Integrable.of_bound hrInf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hrInf_nn x)]
      exact hrInf_le_one x)
  have hrInf_int_zero : ∫ x in Ω, rInf x ∂ν = 0 := by
    by_contra hne
    have hpos : 0 < ∫ x in Ω, rInf x ∂ν :=
      lt_of_le_of_ne (integral_nonneg hrInf_nn) (Ne.symm hne)
    let ρ : Measure (EuclideanSpace ℝ (Fin N)) :=
      ν.withDensity (fun x ↦ ENNReal.ofReal (rInf x))
    have hρ_restrict : ρ.restrict Ω = νΩ.withDensity (fun x ↦ ENNReal.ofReal (rInf x)) :=
      restrict_withDensity hΩ.measurableSet _
    have hρ_le_ν : ρ Ω ≤ ν Ω := by
      dsimp only [ρ]
      rw [withDensity_apply _ hΩ.measurableSet]
      calc ∫⁻ x in Ω, ENNReal.ofReal (rInf x) ∂ν
          ≤ ∫⁻ _ in Ω, (1 : ℝ≥0∞) ∂ν :=
            lintegral_mono fun x ↦ ENNReal.ofReal_le_one.mpr (hrInf_le_one x)
        _ = ν Ω := by simp
    have hρ_fin : IsFiniteMeasure (ρ.restrict Ω) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact hρ_le_ν.trans_lt (by simpa [νΩ] using measure_lt_top νΩ univ)⟩
    have hρ_diff : IsPCapDiffuseOn p Ω ρ := isPCapDiffuseOn_withDensity hν _
    have hρ_pos : 0 < ρ Ω := by
      dsimp only [ρ]
      rw [withDensity_apply _ hΩ.measurableSet,
        ← ofReal_integral_eq_lintegral_ofReal hrInf_int (Eventually.of_forall hrInf_nn)]
      exact ENNReal.ofReal_pos.mpr hpos
    obtain ⟨w, gStar, hw_meas, hw_bd, hw_pos, hgStar_mem, hgStar_eq⟩ :=
      exists_diffuse_density_divergence_rep hp1 hΩ hρ_diff hρ_pos
    let vStar : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ rInf x * w x
    have hvStar_meas : Measurable vStar := hrInf_meas.mul hw_meas
    have hvStar_nn : ∀ x, 0 ≤ vStar x := fun x ↦ mul_nonneg (hrInf_nn x) (hw_bd x).1
    have hvStar_le : ∀ n x, vStar x ≤ (rSeq n).1 x := fun n x ↦
      (mul_le_of_le_one_right (hrInf_nn x) (hw_bd x).2).trans (hrInf_le_rSeq n x)
    have hρ_int : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
        ∫ x in Ω, ψ x ∂ρ = ∫ x in Ω, rInf x * ψ x ∂ν := fun ψ ↦ by
      rw [hρ_restrict, integral_withDensity_eq_integral_toReal_smul
        hrInf_meas.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hrInf_nn x), smul_eq_mul]
    have hvStar_rep : IsDivRep vStar :=
      ⟨hvStar_meas, hvStar_nn, gStar, hgStar_mem, fun φ ↦ by
        have h1 := hρ_int (fun x ↦ w x * φ x)
        have h2 : (fun x ↦ rInf x * (w x * φ x)) = fun x ↦ vStar x * φ x := by
          ext x; dsimp only [vStar]; ring
        rw [← h2, ← h1]
        exact hgStar_eq φ⟩
    have hvStar_pos : 0 < ∫ x in Ω, vStar x ∂ν := by
      have h1 := hρ_int w
      rw [← h1]
      exact hw_pos
    have hvStar_le_sup : ∀ n, ∫ x in Ω, vStar x ∂ν ≤ supVal (rSeq n) := fun n ↦
      le_csSup (hadm_bdd (rSeq n)) ⟨vStar, hvStar_rep, hvStar_le n, rfl⟩
    have hle0 : ∫ x in Ω, vStar x ∂ν ≤ 0 :=
      ge_of_tendsto hsup_zero (Eventually.of_forall hvStar_le_sup)
    linarith
  have hrInf_ae_zero : rInf =ᵐ[νΩ] 0 :=
    (integral_eq_zero_iff_of_nonneg hrInf_nn hrInf_int).mp hrInf_int_zero
  choose g hg_mem hg_eq using fun n ↦ (hu_rep n).2.2
  refine ⟨u, g, hu_meas, hu_nn, hu_tsum_le, ?_, hg_mem, hg_eq⟩
  filter_upwards [hrInf_ae_zero] with x hx
  have h1 : ∑' n, u n x = 1 := by
    have hx' : 1 - ∑' n, u n x = 0 := hx
    linarith
  exact h1 ▸ (hu_summ x).hasSum

end DensityExhaustion

end TauCeti.PDE

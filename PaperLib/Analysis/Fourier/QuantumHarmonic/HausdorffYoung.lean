/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.QuantumHarmonic.ReverseHausdorffYoung

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Forward Operator Hausdorff--Young Inequality

For a strongly continuous, topologically irreducible, square-integrable unitary projective
representation $U : G \to \mathcal{U}(H)$ of a locally compact abelian group $G$ with regular Haar
measure $\mu$ on a nontrivial separable complex Hilbert space $H$ and Heisenberg multiplier $m$,
let $\nu_U = (\Phi_\sigma)_*(d_U\mu)$ be the canonical Plancherel--Weyl dual Haar measure on
$\widehat{G}$. For Hölder conjugate exponents $1 < p \le 2$ and $2 \le q < \infty$
($1/p + 1/q = 1$), Hadamard three-lines interpolation together with $L^q$--$L^p$ simple-function
duality and continuous linear extension from finite-rank operators yields the forward operator
Hausdorff--Young contraction
$$
  \|\mathcal{F}_U(T)\|_{L^q(\widehat{G}, \nu_U)} \le \|T\|_{S_p(H)},
$$
agreeing $\nu_U$-almost everywhere with the Plancherel transform on $S_p(H) \subseteq S_2(H)$. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.QuantumHarmonic.quantumFourierLp`: the forward operator Hausdorff--Young
  contraction $S_p(H) \to L^q(\widehat{G}, \nu_U)$ for $1 < p \le 2$ and $1/p + 1/q = 1$.

## Main results

* `PaperLib.QuantumHarmonic.norm_quantumFourierLp_le`: the operator norm bound
  $\|\mathcal{F}_U\|_{S_p \to L^q} \le 1$.
* `PaperLib.QuantumHarmonic.quantumFourierLp_ofLe_eq`: almost-everywhere agreement of
  `PaperLib.QuantumHarmonic.quantumFourierLp` with the Plancherel transform on
  $S_p(H) \subseteq S_2(H)$.

## References

* R. Werner, *Quantum harmonic analysis on phase space*, J. Math. Phys. 25 (1984), 1404--1411,
  `doi:10.1063/1.526310`.
* F. Luef and E. Skrettingland, *Mixed-state localization operators: Cohen's class and trace
  class operators*, J. Fourier Anal. Appl. 25 (2019), 2064--2108,
  `doi:10.1007/s00041-019-09663-3`.
* K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser, 2001,
  `doi:10.1007/978-1-4612-0003-1`.
-/

public section
noncomputable section

open MeasureTheory Complex QuantumHarmonic
open TauCeti (IsSchatten SchattenEnd SchattenSpace)
open scoped ENNReal NNReal InnerProductSpace QuantumHarmonic Topology

namespace PaperLib.QuantumHarmonic

/-! ### Finite-Rank Schatten Decomposition and Simple-Function $L^p$ Norm -/

universe u

section FiniteRankSVD

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma integrable_finset_sum {α ι E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ j ∈ s, Integrable (f j) ν) :
    Integrable (fun ξ ↦ ∑ j ∈ s, f j ξ) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun ξ ↦ ∑ j ∈ insert a t, f j ξ) = fun ξ ↦ f a ξ + ∑ j ∈ t, f j ξ := by
      ext ξ; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_fun {α ι E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ j ∈ s, Integrable (f j) ν) :
    ∫ ξ, (∑ j ∈ s, f j ξ) ∂ν = ∑ j ∈ s, ∫ ξ, f j ξ ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun ξ ↦ ∑ j ∈ insert a t, f j ξ) = fun ξ ↦ f a ξ + ∑ j ∈ t, f j ξ := by
      ext ξ; simp [Finset.sum_insert ha]
    rw [heq, integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum t fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert ha, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma exists_fintype_orthonormal_svd {p : ℝ} (hp : 1 ≤ p)
    {R : SchattenEnd ℂ H p hp}
    (hR : Module.Finite ℂ (LinearMap.range (R.toContinuousLinearMap : H →ₗ[ℂ] H))) :
    ∃ (κ : Type u) (e v : κ → H) (σ : κ → ℝ),
      Nonempty (Fintype κ) ∧ Orthonormal ℂ e ∧ Orthonormal ℂ v ∧ (∀ k, 0 < σ k) ∧
      ∀ [Fintype κ],
        R.toContinuousLinearMap =
          ∑ k : κ, (σ k : ℂ) • InnerProductSpace.rankOne ℂ (v k) (e k) ∧
        ∑ k : κ, σ k ^ p = ‖R‖ ^ p := by
  classical
  have hRc : IsCompactOperator R.toContinuousLinearMap :=
    LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hR)
  obtain ⟨κ, e, v, σ, _, he, hv, hσ_pos, _, hsum, _⟩ :=
    IsCompactOperator.exists_orthonormal_hasSum_rankOne hRc
  have hκ_fin : Finite κ := by
    let f' : κ → LinearMap.range (R.toContinuousLinearMap : H →ₗ[ℂ] H) := fun k ↦
      ⟨v k, ⟨((σ k)⁻¹ : ℂ) • e k, by
        have hRe : R.toContinuousLinearMap (e k) = (σ k : ℂ) • v k :=
          (hsum.mapL (ContinuousLinearMap.apply ℂ H (e k))).unique <| by
            convert hasSum_ite_eq k ((σ k : ℂ) • v k) with j
            by_cases hjk : j = k
            · subst hjk
              rw [ContinuousLinearMap.apply_apply, smul_apply,
                InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, he.1 j]
              simp
            · simp [InnerProductSpace.rankOne_apply, he.2 hjk, hjk]
        change R.toContinuousLinearMap (((σ k)⁻¹ : ℂ) • e k) = v k
        rw [map_smul, hRe, smul_smul,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (hσ_pos k).ne'), one_smul]⟩⟩
    exact (LinearIndependent.of_comp (v := f')
      (LinearMap.range (R.toContinuousLinearMap : H →ₗ[ℂ] H)).subtype
      hv.linearIndependent).finite
  obtain ⟨_⟩ : Nonempty (Fintype κ) := ⟨Fintype.ofFinite κ⟩
  refine ⟨κ, e, v, σ, ⟨inferInstance⟩, he, hv, hσ_pos, ?_⟩
  have hclm : R.toContinuousLinearMap =
      ∑ k : κ, (σ k : ℂ) • InnerProductSpace.rankOne ℂ (v k) (e k) :=
    hsum.unique (hasSum_fintype _)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hnorm_pow : ∑ k : κ, σ k ^ p = ‖R‖ ^ p := by
    have hgauge :
        ((TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge R.toContinuousLinearMap).toReal =
          (∑ k : κ, σ k ^ p) ^ (1 / p) := by
      rw [hclm, TauCeti.gauge_schatten_sum_rankOne p hp he hv (fun k ↦ (σ k : ℂ)),
        ← ENNReal.toReal_rpow, ENNReal.toReal_sum (fun k _ ↦
          ENNReal.rpow_ne_top_of_nonneg hp_pos.le (eNorm_ne_top))]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← ENNReal.toReal_rpow, eNorm_eq_nnNorm, ENNReal.coe_toReal, Complex.nnNorm_real,
        Real.nnNorm_of_nonneg (hσ_pos k).le, NNReal.coe_mk]
    rw [SchattenSpace.norm_def, hgauge, ← Real.rpow_mul
      (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hσ_pos k).le p),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  intro inst
  convert And.intro hclm hnorm_pow

private lemma eLpNorm_simpleFunc_ofReal_pow {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {p : ℝ} (hp1 : 1 < p) (s : SimpleFunc α ℂ) (hs : MemLp s (ENNReal.ofReal p) ν) :
    (eLpNorm s (ENNReal.ofReal p) ν).toReal ^ p =
      ∑ c ∈ s.range.filter (· ≠ 0), ‖c‖ ^ p * (ν (s ⁻¹' {c})).toReal := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hfib := SimpleFunc.measure_preimage_lt_top_of_memLp
    (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top s hs
  have hint_eq : ∫ ξ, ‖s ξ‖ ^ p ∂ν =
      ∑ c ∈ s.range.filter (· ≠ 0), ‖c‖ ^ p * (ν (s ⁻¹' {c})).toReal := by
    have hpt : ∀ ξ, ‖s ξ‖ ^ p =
        ∑ c ∈ s.range.filter (· ≠ 0), (s ⁻¹' {c}).indicator (fun _ ↦ ‖c‖ ^ p) ξ := by
      intro ξ
      by_cases hs0 : s ξ = 0
      · rw [hs0, norm_zero, Real.zero_rpow hp0.ne']
        symm
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
        simp [show s ξ ≠ c by rw [hs0]; exact hc0.symm]
      · have hmem : s ξ ∈ s.range.filter (· ≠ 0) :=
          Finset.mem_filter.mpr ⟨s.mem_range_self ξ, hs0⟩
        rw [Finset.sum_eq_single (s ξ)]
        · simp
        · intro c _ hne; simp [hne.symm]
        · intro hnot; exact (hnot hmem).elim
    simp_rw [hpt]
    have hint_c : ∀ c ∈ s.range.filter (· ≠ 0),
        Integrable (fun ξ ↦ (s ⁻¹' {c}).indicator (fun _ ↦ ‖c‖ ^ p) ξ) ν := by
      intro c hc
      have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
      exact (integrableOn_const (hs := (hfib c hc0).ne)).integrable_indicator
        (s.measurableSet_fiber c)
    rw [integral_finset_sum_fun (s.range.filter (· ≠ 0)) hint_c]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_indicator (s.measurableSet_fiber c), setIntegral_const, Measure.real,
      smul_eq_mul, mul_comm]
  have hnorm_pow : (eLpNorm s (ENNReal.ofReal p) ν).toReal ^ p = ∫ ξ, ‖s ξ‖ ^ p ∂ν := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hs.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.toReal_rpow, one_div,
      ← Real.rpow_mul ENNReal.toReal_nonneg, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
    have hint_norm : Integrable (fun ξ ↦ ‖s ξ‖ ^ p) ν := by
      simpa only [ENNReal.toReal_ofReal hp0.le] using
        hs.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hint_norm.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [hnorm_pow, hint_eq]

private def finiteRankSchattenSubmodule (p : ℝ) (hp : 1 ≤ p) :
    Submodule ℂ (SchattenEnd ℂ H p hp) where
  carrier := {T | Module.Finite ℂ (LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℂ] H))}
  zero_mem' := by
    change Module.Finite ℂ
      (LinearMap.range ((0 : SchattenEnd ℂ H p hp).toContinuousLinearMap : H →ₗ[ℂ] H))
    rw [show LinearMap.range
      ((0 : SchattenEnd ℂ H p hp).toContinuousLinearMap : H →ₗ[ℂ] H) = ⊥ by ext x; simp]
    infer_instance
  add_mem' {A B} hA hB := by
    classical
    let rA : Submodule ℂ H := LinearMap.range (A.toContinuousLinearMap : H →ₗ[ℂ] H)
    let rB : Submodule ℂ H := LinearMap.range (B.toContinuousLinearMap : H →ₗ[ℂ] H)
    have : FiniteDimensional ℂ rA := hA
    have : FiniteDimensional ℂ rB := hB
    have hfg : (rA ⊔ rB).FG := by
      rcases Module.Finite.iff_fg.mp hA with ⟨sA, hsA⟩
      rcases Module.Finite.iff_fg.mp hB with ⟨sB, hsB⟩
      refine ⟨sA ∪ sB, ?_⟩
      rw [Finset.coe_union, Submodule.span_union, hsA, hsB]
    have : FiniteDimensional ℂ ↥(rA ⊔ rB) := Module.Finite.iff_fg.mpr hfg
    change FiniteDimensional ℂ
      (LinearMap.range ((A + B).toContinuousLinearMap : H →ₗ[ℂ] H))
    refine Submodule.finiteDimensional_of_le (S₂ := rA ⊔ rB) ?_
    rintro _ ⟨x, rfl⟩
    change A.toContinuousLinearMap x + B.toContinuousLinearMap x ∈ rA ⊔ rB
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  smul_mem' c {A} hA := by
    let rA : Submodule ℂ H := LinearMap.range (A.toContinuousLinearMap : H →ₗ[ℂ] H)
    have : FiniteDimensional ℂ rA := hA
    change FiniteDimensional ℂ
      (LinearMap.range ((c • A).toContinuousLinearMap : H →ₗ[ℂ] H))
    refine Submodule.finiteDimensional_of_le (S₂ := rA) ?_
    rintro _ ⟨x, rfl⟩
    change c • A.toContinuousLinearMap x ∈ rA
    exact Submodule.smul_mem _ c ⟨x, rfl⟩

private lemma denseRange_finiteRankSchattenSubmodule (p : ℝ) (hp : 1 ≤ p) :
    DenseRange (Submodule.subtypeL (finiteRankSchattenSubmodule (H := H) p hp)) := by
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
  intro T
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨R, hR_fin, hR_lt⟩ := T.exists_finiteRank_norm_sub_lt hε
  refine ⟨R, ⟨⟨R, hR_fin⟩, rfl⟩, ?_⟩
  simpa [dist_eq_norm, norm_sub_rev] using hR_lt

end FiniteRankSVD

/-! ### Forward Operator Hausdorff--Young Inequality ($S_p \to L^q$) -/

section ForwardHY

variable {G : Type*} {H : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

private lemma memLp_quantumFourier_finiteRank {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : p.HolderConjugate q)
    (B : finiteRankSchattenSubmodule (H := H) p hp1.le) :
    MemLp (quantumFourierPlancherel hm hirr hsq
      (B.1.ofLe one_le_two hp2) : PontryaginDual G → ℂ)
      (ENNReal.ofReal q) (hm.plancherelMeasure hirr hsq) := by
  let ν := hm.plancherelMeasure hirr hsq
  have hq2 : 2 ≤ q := two_le_of_le_two_holderConjugate hp1 hp2 hpq
  have hq_pos : 0 < q := hpq.symm.pos
  have hB_s1 : IsSchatten 1 le_rfl B.1.toContinuousLinearMap :=
    TauCeti.mem_schatten_of_finiteRank 1 le_rfl B.2
  let B₁ : SchattenEnd ℂ H 1 le_rfl := ⟨B.1.toContinuousLinearMap, hB_s1⟩
  have hB_ofLe : B.1.ofLe one_le_two hp2 = B₁.ofLe one_le_two one_le_two := by
    ext v; simp [TauCeti.SchattenSpace.toContinuousLinearMap_ofLe, B₁]
  let F_B := quantumFourierPlancherel hm hirr hsq (B.1.ofLe one_le_two hp2)
  have hae : (F_B : PontryaginDual G → ℂ) =ᵐ[ν] quantumFourierOfTraceClass hm B₁ := by
    dsimp only [F_B]
    rw [hB_ofLe]
    exact quantumFourierPlancherel_ofLe_ae_eq hm hirr hsq B₁
  have hbd : ∀ᵐ ξ ∂ν, ‖(F_B : PontryaginDual G → ℂ) ξ‖ ≤ ‖B₁‖ := by
    filter_upwards [hae] with ξ hξ
    rw [hξ]
    exact norm_quantumFourierOfTraceClass_le hm B₁ ξ
  have hint_sq : Integrable (fun ξ ↦ ‖(F_B : PontryaginDual G → ℂ) ξ‖ ^ (2 : ℝ)) ν :=
    (Lp.memLp F_B).integrable_norm_rpow (by norm_num) (by norm_num)
  have hint_q : Integrable (fun ξ ↦ ‖(F_B : PontryaginDual G → ℂ) ξ‖ ^ q) ν := by
    refine (hint_sq.const_mul (‖B₁‖ ^ (q - 2))).mono'
      ((Lp.stronglyMeasurable F_B).norm.aemeasurable.pow_const q).aestronglyMeasurable ?_
    filter_upwards [hbd] with ξ hξ
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
    rcases eq_or_ne ‖(F_B : PontryaginDual G → ℂ) ξ‖ 0 with h0 | hne
    · rw [h0, Real.zero_rpow hq_pos.ne']
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg B₁) (q - 2))
        (Real.rpow_nonneg (le_refl 0) (2 : ℝ))
    · have hpos : 0 < ‖(F_B : PontryaginDual G → ℂ) ξ‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have hsplit : ‖(F_B : PontryaginDual G → ℂ) ξ‖ ^ q =
          ‖(F_B : PontryaginDual G → ℂ) ξ‖ ^ (q - 2) *
          ‖(F_B : PontryaginDual G → ℂ) ξ‖ ^ (2 : ℝ) := by
        rw [← Real.rpow_add hpos, sub_add_cancel]
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) hξ (sub_nonneg.mpr hq2))
        (Real.rpow_nonneg (norm_nonneg ((F_B : PontryaginDual G → ℂ) ξ)) (2 : ℝ))
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top]
  · rw [ENNReal.toReal_ofReal hq_pos.le]
    have hlin : (∫⁻ ξ, ‖(F_B : PontryaginDual G → ℂ) ξ‖ₑ ^ q ∂ν) =
        ENNReal.ofReal (∫ ξ, ‖(F_B : PontryaginDual G → ℂ) ξ‖ ^ q ∂ν) := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hint_q.aestronglyMeasurable,
        ENNReal.ofReal_toReal]
      · refine lintegral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
      · have h2 : ∫⁻ ξ, ‖‖(F_B : PontryaginDual G → ℂ) ξ‖ ^ q‖ₑ ∂ν < ∞ :=
          hint_q.hasFiniteIntegral
        simpa only [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)] using h2.ne
    rw [hlin]
    exact ENNReal.ofReal_lt_top
  · exact (Lp.stronglyMeasurable F_B).aestronglyMeasurable

private def quantumFourierFiniteRank {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : p.HolderConjugate q)
    (B : finiteRankSchattenSubmodule (H := H) p hp1.le) :
    Lp ℂ (ENNReal.ofReal q) (hm.plancherelMeasure hirr hsq) :=
  (memLp_quantumFourier_finiteRank hm hirr hsq hp1 hp2 hpq B).toLp
    (quantumFourierPlancherel hm hirr hsq
      (B.1.ofLe one_le_two hp2) : PontryaginDual G → ℂ)

private lemma quantumFourierPlancherel_finiteRank_ae_eq {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {B : finiteRankSchattenSubmodule (H := H) p hp1.le}
    {κ : Type u} [Fintype κ] {eB vB : κ → H} {σB : κ → ℝ}
    (hB_clm : B.1.toContinuousLinearMap =
      ∑ k : κ, (σB k : ℂ) • InnerProductSpace.rankOne ℂ (vB k) (eB k)) :
    (quantumFourierPlancherel hm hirr hsq (B.1.ofLe one_le_two hp2) : PontryaginDual G → ℂ)
      =ᵐ[hm.plancherelMeasure hirr hsq]
      fun ξ ↦ ∑ k : κ, (σB k : ℂ) * ⟪hm.dualOp ξ (eB k), vB k⟫_ℂ := by
  classical
  let ν := hm.plancherelMeasure hirr hsq
  have hB2_eq : B.1.ofLe one_le_two hp2 =
      ∑ k : κ, (σB k : ℂ) • SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two (eB k) (vB k) := by
    ext v
    have hsum_clm :
        (∑ k : κ, (σB k : ℂ) •
          SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two (eB k) (vB k)).toContinuousLinearMap =
        ∑ k : κ, (σB k : ℂ) • InnerProductSpace.rankOne ℂ (vB k) (eB k) := by
      induction (Finset.univ : Finset κ) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha,
          TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
          TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
          SchattenSpace.toContinuousLinearMap_rankOne,
          ← InnerProductSpace.rankOne_def] at ih ⊢
        rw [ih]
    change (B.1.ofLe one_le_two hp2).toContinuousLinearMap v = _
    rw [TauCeti.SchattenSpace.toContinuousLinearMap_ofLe, hsum_clm, hB_clm]
  rw [hB2_eq, map_sum]
  have hae_k : ∀ k : κ, (quantumFourierPlancherel hm hirr hsq
      ((σB k : ℂ) • SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two (eB k) (vB k)) :
      PontryaginDual G → ℂ) =ᵐ[ν]
      fun ξ ↦ (σB k : ℂ) * ⟪hm.dualOp ξ (eB k), vB k⟫_ℂ := by
    intro k
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (σB k : ℂ)
      (quantumFourierPlancherel hm hirr hsq
        (SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two (eB k) (vB k))),
      quantumFourierPlancherel_rankOne_ae_eq hm hirr hsq (eB k) (vB k)] with ξ h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  have hae_all : ∀ᵐ ξ ∂ν, ∀ k : κ, (quantumFourierPlancherel hm hirr hsq
      ((σB k : ℂ) • SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two (eB k) (vB k)) :
      PontryaginDual G → ℂ) ξ =
      (σB k : ℂ) * ⟪hm.dualOp ξ (eB k), vB k⟫_ℂ :=
    ae_all_iff.mpr hae_k
  have hae_sum : ∀ s : Finset κ,
      ((∑ k ∈ s, quantumFourierPlancherel hm hirr hsq
        ((σB k : ℂ) • SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two (eB k) (vB k)) :
        Lp ℂ 2 ν) : PontryaginDual G → ℂ) =ᵐ[ν]
      fun ξ ↦ ∑ k ∈ s, (quantumFourierPlancherel hm hirr hsq
        ((σB k : ℂ) • SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two (eB k) (vB k)) :
        PontryaginDual G → ℂ) ξ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℂ 2 ν] with ξ _
      simp
    | insert a s ha ih =>
      filter_upwards [Lp.coeFn_add (quantumFourierPlancherel hm hirr hsq
        ((σB a : ℂ) • SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two (eB a) (vB a)))
        (∑ k ∈ s, quantumFourierPlancherel hm hirr hsq
          ((σB k : ℂ) • SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two (eB k) (vB k))),
        ih] with ξ hadd hs_ih
      simp only [Finset.sum_insert ha, hadd, Pi.add_apply, hs_ih]
  filter_upwards [hae_sum Finset.univ, hae_all] with ξ h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun k _ ↦ h2 k

private lemma norm_integral_quantumFourierPlancherel_mul_simpleFunc_le
    {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {p q : ℝ} (hp1 : 1 < p) (hp_lt : p < 2)
    (hpq : p.HolderConjugate q)
    {B : finiteRankSchattenSubmodule (H := H) p hp1.le} (hB_ne : B.1 ≠ 0)
    {g : SimpleFunc (PontryaginDual G) ℂ}
    (hg : MemLp g (ENNReal.ofReal p) (hm.plancherelMeasure hirr hsq))
    (hg_pos : 0 < (eLpNorm g (ENNReal.ofReal p) (hm.plancherelMeasure hirr hsq)).toReal) :
    ‖∫ ξ, (quantumFourierPlancherel hm hirr hsq (B.1.ofLe one_le_two hp_lt.le) :
        PontryaginDual G → ℂ) ξ * g ξ ∂(hm.plancherelMeasure hirr hsq)‖ ≤
      ‖B.1‖ * (eLpNorm g (ENNReal.ofReal p) (hm.plancherelMeasure hirr hsq)).toReal := by
  classical
  let ν := hm.plancherelMeasure hirr hsq
  have hB_pos : 0 < ‖B.1‖ := norm_pos_iff.mpr hB_ne
  obtain ⟨κ, eB, vB, σB, ⟨hfin_κ⟩, heB, hvB, hσB_pos, hB_svd⟩ :=
    exists_fintype_orthonormal_svd hp1.le B.2
  obtain ⟨hB_clm, hB_norm_pow⟩ := hB_svd
  let sI : Finset ℂ := g.range.filter (· ≠ 0)
  set Ng : ℝ := (eLpNorm g (ENNReal.ofReal p) ν).toReal
  let cI : ℂ → ℂ := fun j ↦ j / (Ng : ℂ)
  let E_fib : ℂ → Set (PontryaginDual G) := fun j ↦ g ⁻¹' {j}
  have hfib := SimpleFunc.measure_preimage_lt_top_of_memLp
    (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp1)).ne' ENNReal.ofReal_ne_top g hg
  have hc_norm : ∑ j ∈ sI, ‖cI j‖ ^ p * (ν (E_fib j)).toReal = 1 := by
    have hsum_eq : ∑ j ∈ sI, ‖cI j‖ ^ p * (ν (E_fib j)).toReal =
        (∑ j ∈ sI, ‖j‖ ^ p * (ν (E_fib j)).toReal) / Ng ^ p := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [cI]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hg_pos.le,
        Real.div_rpow (norm_nonneg j) hg_pos.le, div_mul_eq_mul_div]
    rw [hsum_eq, ← eLpNorm_simpleFunc_ofReal_pow hp1 g hg,
      div_self (Real.rpow_pos_of_pos hg_pos p).ne']
  let σ' : κ → ℝ := fun k ↦ σB k / ‖B.1‖
  have hσ'_norm : ∑ k : κ, σ' k ^ p = 1 := by
    have hsum_eq : ∑ k : κ, σ' k ^ p = (∑ k : κ, σB k ^ p) / ‖B.1‖ ^ p := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [σ']
      rw [Real.div_rpow (hσB_pos k).le hB_pos.le]
    rw [hsum_eq, hB_norm_pow, div_self (Real.rpow_pos_of_pos hB_pos p).ne']
  have hinterp := norm_quantumFourier_simple_rankOne_pairing_le hm hirr hsq hp1 hp_lt hpq
    sI Finset.univ (c := cI)
    (fun j hj ↦ div_ne_zero (Finset.mem_filter.mp hj).2
      (Complex.ofReal_ne_zero.mpr hg_pos.ne'))
    (fun j _ ↦ g.measurableSet_fiber j)
    (fun j hj ↦ (hfib j (Finset.mem_filter.mp hj).2).ne)
    (fun j₁ _ j₂ _ hne ↦ Set.disjoint_left.mpr fun a ha1 ha2 ↦
      hne ((Set.mem_singleton_iff.mp ha1).symm.trans (Set.mem_singleton_iff.mp ha2)))
    hc_norm (σ := σ') (fun k _ ↦ div_pos (hσB_pos k) hB_pos)
    hvB heB hσ'_norm
  have hae_FB := quantumFourierPlancherel_finiteRank_ae_eq hm hirr hsq hp1 hp_lt.le hB_clm
  have hae_prod : (fun ξ ↦ (quantumFourierPlancherel hm hirr hsq (B.1.ofLe one_le_two hp_lt.le) :
      PontryaginDual G → ℂ) ξ * g ξ) =ᵐ[ν]
      fun ξ ↦ ∑ j ∈ sI, ∑ k : κ, (E_fib j).indicator
        (fun ξ' ↦ j * (σB k : ℂ) * ⟪hm.dualOp ξ' (eB k), vB k⟫_ℂ) ξ := by
    filter_upwards [hae_FB] with ξ hξ
    rw [hξ, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hg0 : g ξ = 0
    · rw [hg0, mul_zero]
      symm
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj0 : j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hnot : ξ ∉ E_fib j := by simp [E_fib, hg0, hj0.symm]
      simp [hnot]
    · have hmem : g ξ ∈ sI := Finset.mem_filter.mpr ⟨g.mem_range_self ξ, hg0⟩
      rw [Finset.sum_eq_single (g ξ)]
      · simp [E_fib]; ring
      · intro j _ hne
        have hnot : ξ ∉ E_fib j := by simp [E_fib, hne.symm]
        simp [hnot]
      · intro hnot; exact (hnot hmem).elim
  have hint_jk : ∀ j ∈ sI, ∀ k : κ,
      Integrable (fun ξ ↦ (E_fib j).indicator
        (fun ξ' ↦ j * (σB k : ℂ) * ⟪hm.dualOp ξ' (eB k), vB k⟫_ℂ) ξ) ν := by
    intro j hj k
    have hj0 : j ≠ 0 := (Finset.mem_filter.mp hj).2
    refine IntegrableOn.integrable_indicator ?_ (g.measurableSet_fiber j)
    exact Measure.integrableOn_of_bounded (hfib j hj0).ne
      (((hm.continuous_dualOp_apply (eB k)).inner continuous_const).const_mul
        _).aestronglyMeasurable
      (ae_restrict_of_ae (Filter.Eventually.of_forall fun ξ ↦ by
        calc ‖j * (σB k : ℂ) * ⟪hm.dualOp ξ (eB k), vB k⟫_ℂ‖
            = ‖j‖ * σB k * ‖⟪hm.dualOp ξ (eB k), vB k⟫_ℂ‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (hσB_pos k).le]
          _ ≤ ‖j‖ * σB k * (‖hm.dualOp ξ (eB k)‖ * ‖vB k‖) :=
              mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _)
                (mul_nonneg (norm_nonneg _) (hσB_pos k).le)
          _ = ‖j‖ * σB k := by
              rw [hm.norm_dualOp_apply, heB.1 k, hvB.1 k, mul_one, mul_one]))
  have hint_eq : ∫ ξ, (quantumFourierPlancherel hm hirr hsq (B.1.ofLe one_le_two hp_lt.le) :
      PontryaginDual G → ℂ) ξ * g ξ ∂ν =
      ((‖B.1‖ * Ng : ℝ) : ℂ) *
        ∑ j ∈ sI, ∑ k ∈ (Finset.univ : Finset κ),
          cI j * (σ' k : ℂ) * ∫ ξ in E_fib j, ⟪hm.dualOp ξ (eB k), vB k⟫_ℂ ∂ν := by
    rw [integral_congr_ae hae_prod,
      integral_finset_sum_fun sI fun j hj ↦ integrable_finset_sum _ fun k _ ↦ hint_jk j hj k]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_finset_sum_fun _ fun k _ ↦ hint_jk j hj k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator (g.measurableSet_fiber j), integral_const_mul]
    dsimp only [cI, σ', E_fib]
    push_cast
    have hB_c : (‖B.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB_pos.ne'
    have hN_c : (Ng : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg_pos.ne'
    field_simp [hB_c, hN_c]
  rw [hint_eq, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hg_pos.le)]
  exact (mul_le_mul_of_nonneg_left hinterp
    (mul_nonneg (norm_nonneg _) hg_pos.le)).trans_eq (mul_one _)

private lemma norm_quantumFourierFiniteRank_le {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : p.HolderConjugate q)
    (B : finiteRankSchattenSubmodule (H := H) p hp1.le) :
    ‖quantumFourierFiniteRank hm hirr hsq hp1 hp2 hpq B‖ ≤ ‖B.1‖ := by
  have : Fact (1 ≤ ENNReal.ofReal q) :=
    fact_one_le_ofReal (one_le_of_le_two_holderConjugate hp1 hp2 hpq)
  let ν := hm.plancherelMeasure hirr hsq
  -- Step 1: At `p = 2`, reduce directly to the Plancherel isometry and `S_p ↪ S_2`.
  rcases eq_or_lt_of_le hp2 with rfl | hp_lt
  · have hq2 : q = 2 := by
      have h1 : (2 : ℝ)⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
      have hq_inv : q⁻¹ = (2 : ℝ)⁻¹ := by linarith
      exact inv_injective hq_inv
    subst hq2
    dsimp only [quantumFourierFiniteRank]
    rw [Lp.norm_toLp]
    have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    rw [h2, ← Lp.norm_def, LinearIsometryEquiv.norm_map]
    exact SchattenSpace.norm_le_of_le one_le_two le_rfl (B.1 : SchattenEnd ℂ H 2 hp1.le)
  -- Step 2: Handle `B = 0`, where the Fourier transform vanishes almost everywhere.
  · rcases eq_or_ne B.1 0 with hB0 | hB_ne
    · have hzero : quantumFourierFiniteRank hm hirr hsq hp1 hp2 hpq B = 0 := by
        apply Lp.ext
        filter_upwards [(memLp_quantumFourier_finiteRank hm hirr hsq hp1 hp2 hpq B).coeFn_toLp,
          Lp.coeFn_zero ℂ (ENNReal.ofReal q) ν] with ξ h1 h2
        have hofLe : B.1.ofLe one_le_two hp2 = 0 := by ext v; simp [hB0]
        dsimp only [quantumFourierFiniteRank]
        rw [h1, hofLe, map_zero, h2]
        exact h2
      rw [hzero, norm_zero]
      exact norm_nonneg _
    -- Step 3: For `1 < p < 2` and `B ≠ 0`, apply `L^q`–`L^p` simple-function duality.
    · have : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p) :=
        ENNReal.holderConjugate_iff.mpr (by
          rw [← ENNReal.ofReal_inv_of_pos hpq.symm.pos, ← ENNReal.ofReal_inv_of_pos hpq.pos,
            ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.symm.pos.le) (inv_nonneg.mpr hpq.pos.le),
            hpq.symm.inv_add_inv_eq_one, ENNReal.ofReal_one])
      dsimp only [quantumFourierFiniteRank]
      rw [Lp.norm_toLp]
      suffices hel : eLpNorm (quantumFourierPlancherel hm hirr hsq (B.1.ofLe one_le_two hp2) :
          PontryaginDual G → ℂ) (ENNReal.ofReal q) ν ≤ ENNReal.ofReal ‖B.1‖ from
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hel).trans_eq
          (ENNReal.toReal_ofReal (norm_nonneg _))
      refine (memLp_quantumFourier_finiteRank hm hirr hsq hp1 hp2 hpq
        B).eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top
        (q' := ENNReal.ofReal p) ENNReal.ofReal_ne_top
        fun g hg ↦ ?_
      have hg_norm_nn : 0 ≤ (eLpNorm g (ENNReal.ofReal p) ν).toReal := ENNReal.toReal_nonneg
      rcases eq_or_ne (eLpNorm g (ENNReal.ofReal p) ν).toReal 0 with hg0 | hg_ne
      · have hg_el0 : eLpNorm g (ENNReal.ofReal p) ν = 0 :=
          ((ENNReal.toReal_eq_zero_iff (eLpNorm g (ENNReal.ofReal p) ν)).mp hg0).resolve_right
            hg.eLpNorm_lt_top.ne
        have : AEStronglyMeasurable (g : PontryaginDual G → ℂ) ν := g.aestronglyMeasurable
        have hg_ae : (g : PontryaginDual G → ℂ) =ᵐ[ν] 0 :=
          (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp1)).ne').mp hg_el0
        have hint0 : ∫ ξ, (quantumFourierPlancherel hm hirr hsq (B.1.ofLe one_le_two hp2) :
            PontryaginDual G → ℂ) ξ * g ξ ∂ν = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hg_ae] with ξ hξ
          simp [hξ]
        rw [hint0, eNorm_zero]
        exact bot_le
      · have hg_pos : 0 < (eLpNorm g (ENNReal.ofReal p) ν).toReal :=
          lt_of_le_of_ne hg_norm_nn (Ne.symm hg_ne)
        have hnorm_le := norm_integral_quantumFourierPlancherel_mul_simpleFunc_le
          hm hirr hsq hp1 hp_lt hpq hB_ne hg hg_pos
        rw [← ofReal_norm, ← ENNReal.ofReal_toReal hg.eLpNorm_lt_top.ne,
          ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hnorm_le

private def quantumFourierFiniteRankCLM {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : p.HolderConjugate q) (hfact : Fact (1 ≤ ENNReal.ofReal q)) :
    finiteRankSchattenSubmodule (H := H) p hp1.le →L[ℂ]
      Lp ℂ (ENNReal.ofReal q) (hm.plancherelMeasure hirr hsq) :=
  LinearMap.mkContinuous
    { toFun := quantumFourierFiniteRank hm hirr hsq hp1 hp2 hpq
      map_add' := fun A B ↦ by
        apply Lp.ext
        have hofLe :
            (A.1 + B.1).ofLe one_le_two hp2 =
              A.1.ofLe one_le_two hp2 + B.1.ofLe one_le_two hp2 := by
          ext v; simp [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add]
        filter_upwards
          [(memLp_quantumFourier_finiteRank hm hirr hsq hp1 hp2 hpq (A + B)).coeFn_toLp,
          Lp.coeFn_add (quantumFourierFiniteRank hm hirr hsq hp1 hp2 hpq A)
            (quantumFourierFiniteRank hm hirr hsq hp1 hp2 hpq B),
          (memLp_quantumFourier_finiteRank hm hirr hsq hp1 hp2 hpq A).coeFn_toLp,
          (memLp_quantumFourier_finiteRank hm hirr hsq hp1 hp2 hpq B).coeFn_toLp,
          Lp.coeFn_add (quantumFourierPlancherel hm hirr hsq (A.1.ofLe one_le_two hp2))
            (quantumFourierPlancherel hm hirr hsq (B.1.ofLe one_le_two hp2))] with
          ξ h1 h2 h3 h4 h5
        change (quantumFourierFiniteRank hm hirr hsq hp1 hp2 hpq (A + B) :
          PontryaginDual G → ℂ) ξ = _
        rw [h2, Pi.add_apply]
        dsimp only [quantumFourierFiniteRank]
        rw [h1, h3, h4, Submodule.coe_add, hofLe, map_add, h5, Pi.add_apply]
      map_smul' := fun c A ↦ by
        apply Lp.ext
        have hofLe : (c • A.1).ofLe one_le_two hp2 = c • A.1.ofLe one_le_two hp2 := by
          ext v; simp [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul]
        filter_upwards
          [(memLp_quantumFourier_finiteRank hm hirr hsq hp1 hp2 hpq (c • A)).coeFn_toLp,
          Lp.coeFn_smul c (quantumFourierFiniteRank hm hirr hsq hp1 hp2 hpq A),
          (memLp_quantumFourier_finiteRank hm hirr hsq hp1 hp2 hpq A).coeFn_toLp,
          Lp.coeFn_smul c (quantumFourierPlancherel hm hirr hsq (A.1.ofLe one_le_two hp2))] with
          ξ h1 h2 h3 h4
        change (quantumFourierFiniteRank hm hirr hsq hp1 hp2 hpq (c • A) :
          PontryaginDual G → ℂ) ξ = _
        rw [RingHom.id_apply, h2, Pi.smul_apply]
        dsimp only [quantumFourierFiniteRank]
        rw [h1, h3, Submodule.coe_smul, hofLe, map_smul, h4, Pi.smul_apply] }
    1
    fun B ↦ by
      rw [one_mul]
      exact norm_quantumFourierFiniteRank_le hm hirr hsq hp1 hp2 hpq B

/-- **Forward Operator Hausdorff--Young Contraction**
$\mathcal{F}_U : S_p(H) \to L^q(\widehat{G}, \nu_U)$ for $1 < p \le 2$ and
$1/p + 1/q = 1$, obtained by continuous linear extension from finite-rank operators. -/
def quantumFourierLp {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : p.HolderConjugate q) :
    have : Fact (1 ≤ ENNReal.ofReal q) :=
      fact_one_le_ofReal (one_le_of_le_two_holderConjugate hp1 hp2 hpq)
    SchattenEnd ℂ H p hp1.le →L[ℂ]
      Lp ℂ (ENNReal.ofReal q) (hm.plancherelMeasure hirr hsq) :=
  have : Fact (1 ≤ ENNReal.ofReal q) :=
    fact_one_le_ofReal (one_le_of_le_two_holderConjugate hp1 hp2 hpq)
  (quantumFourierFiniteRankCLM hm hirr hsq hp1 hp2 hpq
    (fact_one_le_ofReal (one_le_of_le_two_holderConjugate hp1 hp2 hpq))).extend
    (Submodule.subtypeL (finiteRankSchattenSubmodule (H := H) p hp1.le))

/-- The forward operator Hausdorff--Young operator
$\mathcal{F}_U : S_p(H) \to L^q(\widehat{G}, \nu_U)$ is a contraction
($\|\mathcal{F}_U\| \le 1$). -/
theorem norm_quantumFourierLp_le {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : p.HolderConjugate q) :
    have : Fact (1 ≤ ENNReal.ofReal q) :=
      fact_one_le_ofReal (one_le_of_le_two_holderConjugate hp1 hp2 hpq)
    ‖quantumFourierLp hm hirr hsq hp1 hp2 hpq‖ ≤ 1 := by
  have hfact : Fact (1 ≤ ENNReal.ofReal q) :=
    fact_one_le_ofReal (one_le_of_le_two_holderConjugate hp1 hp2 hpq)
  let hp : 1 ≤ p := hp1.le
  have h_le : ‖quantumFourierLp hm hirr hsq hp1 hp2 hpq‖ ≤
      (1 : ℝ≥0) * ‖quantumFourierFiniteRankCLM hm hirr hsq hp1 hp2 hpq hfact‖ :=
    ContinuousLinearMap.opNorm_extend_le
      (quantumFourierFiniteRankCLM hm hirr hsq hp1 hp2 hpq hfact)
      (denseRange_finiteRankSchattenSubmodule (H := H) p hp)
      fun B ↦ by simp
  rw [NNReal.coe_one, one_mul] at h_le
  exact h_le.trans (LinearMap.mkContinuous_norm_le _ zero_le_one _)

/-- Compatibility of `quantumFourierLp` with the Plancherel transform on $S_p(H) \subseteq S_2(H)$:
for every $T \in S_p(H)$, $\mathcal{F}_U(T) \in L^q(\widehat{G}, \nu_U)$ agrees
$\nu_U$-almost everywhere with $\mathcal{F}_U(T) \in L^2(\widehat{G}, \nu_U)$. -/
theorem quantumFourierLp_ofLe_eq {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : p.HolderConjugate q)
    (T : SchattenEnd ℂ H p hp1.le) :
    (quantumFourierLp hm hirr hsq hp1 hp2 hpq T : PontryaginDual G → ℂ)
      =ᵐ[hm.plancherelMeasure hirr hsq]
      (quantumFourierPlancherel hm hirr hsq
        (T.ofLe one_le_two hp2) : PontryaginDual G → ℂ) := by
  have hfact : Fact (1 ≤ ENNReal.ofReal q) :=
    fact_one_le_ofReal (one_le_of_le_two_holderConjugate hp1 hp2 hpq)
  let ν := hm.plancherelMeasure hirr hsq
  let hp : 1 ≤ p := hp1.le
  have h_fin : ∀ B : finiteRankSchattenSubmodule (H := H) p hp,
      (quantumFourierLp hm hirr hsq hp1 hp2 hpq B.1 : PontryaginDual G → ℂ) =ᵐ[ν]
        (quantumFourierPlancherel hm hirr hsq
          (B.1.ofLe one_le_two hp2) : PontryaginDual G → ℂ) := by
    intro B
    have hext : quantumFourierLp hm hirr hsq hp1 hp2 hpq B.1 =
        quantumFourierFiniteRankCLM hm hirr hsq hp1 hp2 hpq hfact B :=
      ContinuousLinearMap.extend_eq
        (quantumFourierFiniteRankCLM hm hirr hsq hp1 hp2 hpq hfact)
        (denseRange_finiteRankSchattenSubmodule (H := H) p hp)
        (Submodule.subtypeₗᵢ
          (finiteRankSchattenSubmodule (H := H) p hp)).isometry.isUniformInducing B
    rw [hext]
    exact (memLp_quantumFourier_finiteRank hm hirr hsq hp1 hp2 hpq B).coeFn_toLp
  have hex_seq : ∀ n : ℕ, ∃ B : finiteRankSchattenSubmodule (H := H) p hp,
      ‖T - B.1‖ < (1 : ℝ) / (n + 1) := by
    intro n
    obtain ⟨R, hR_fin, hR_lt⟩ :=
      T.exists_finiteRank_norm_sub_lt (by positivity : (0 : ℝ) < 1 / (n + 1))
    exact ⟨⟨R, hR_fin⟩, hR_lt⟩
  choose B hB_lt using hex_seq
  have hB_tend : Filter.Tendsto (fun n ↦ (B n).1) Filter.atTop (𝓝 T) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    refine (hB_lt n).trans ?_
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
    have h1 : 1 / ε < (n : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
    calc 1 = ε * (1 / ε) := (mul_one_div_cancel hε.ne').symm
      _ < ε * ((n : ℝ) + 1) := mul_lt_mul_of_pos_left h1 hε
  have hB2_tend : Filter.Tendsto (fun n ↦ (B n).1.ofLe one_le_two hp2)
      Filter.atTop (𝓝 (T.ofLe one_le_two hp2)) := by
    rw [Metric.tendsto_atTop] at hB_tend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hB_tend ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hNn := hN n hn
    rw [dist_eq_norm] at hNn ⊢
    have hsub : (B n).1.ofLe one_le_two hp2 - T.ofLe one_le_two hp2 =
        ((B n).1 - T).ofLe one_le_two hp2 := by
      ext v; simp [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub]
    rw [hsub]
    exact (SchattenSpace.norm_le_of_le one_le_two hp2 _).trans_lt hNn
  have hF_q_tend : Filter.Tendsto
      (fun n ↦ quantumFourierLp hm hirr hsq hp1 hp2 hpq (B n).1)
      Filter.atTop (𝓝 (quantumFourierLp hm hirr hsq hp1 hp2 hpq T)) :=
    (quantumFourierLp hm hirr hsq hp1 hp2 hpq).continuous.tendsto T |>.comp hB_tend
  have hF_2_tend : Filter.Tendsto
      (fun n ↦ quantumFourierPlancherel hm hirr hsq ((B n).1.ofLe one_le_two hp2))
      Filter.atTop (𝓝 (quantumFourierPlancherel hm hirr hsq (T.ofLe one_le_two hp2))) :=
    (quantumFourierPlancherel hm hirr hsq).continuous.tendsto _ |>.comp hB2_tend
  obtain ⟨ns, hns_mono, hns_q_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hF_q_tend).exists_seq_tendsto_ae
  have hF_2_sub : Filter.Tendsto
      (fun k ↦ quantumFourierPlancherel hm hirr hsq ((B (ns k)).1.ofLe one_le_two hp2))
      Filter.atTop (𝓝 (quantumFourierPlancherel hm hirr hsq (T.ofLe one_le_two hp2))) :=
    hF_2_tend.comp hns_mono.tendsto_atTop
  obtain ⟨ks, hks_mono, hks_2_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hF_2_sub).exists_seq_tendsto_ae
  filter_upwards [hns_q_ae, hks_2_ae, ae_all_iff.mpr fun j ↦ h_fin (B (ns (ks j)))] with
    ξ hq_lim h2_lim h_eq
  have hq_sub : Filter.Tendsto
      (fun j ↦ (quantumFourierLp hm hirr hsq hp1 hp2 hpq (B (ns (ks j))).1 :
        PontryaginDual G → ℂ) ξ)
      Filter.atTop (𝓝 ((quantumFourierLp hm hirr hsq hp1 hp2 hpq T : PontryaginDual G → ℂ) ξ)) :=
    hq_lim.comp hks_mono.tendsto_atTop
  exact tendsto_nhds_unique (hq_sub.congr h_eq) h2_lim

end ForwardHY

end PaperLib.QuantumHarmonic

module

public import PaperLib.Probability.SPDE.RdL2Bridge

import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.CylindricalGirsanovKL
import PaperLib.Probability.VariationalSPDE.CylindricalElem
import PaperLib.Probability.VariationalSPDE.CylindricalIntegral
import PaperLib.Probability.VariationalSPDE.CylindricalNoise
import PaperLib.Probability.VariationalSPDE.CylindricalWiener
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Reaction–Diffusion $L^2$ Cylindrical Brownian and Stochastic Convolution Transport

Flattens `Fin r × ℕ`-indexed cylindrical Brownian motion along `rdIdxEquiv` and transports 1D
Dirichlet reaction–diffusion mild stochastic convolutions from `RDStateSpace r` into
`RDL2Space r` under `rdEmbedL2 r`, proved under standard Lean axioms.

## Main declarations

- `PaperLib.ProbabilityTheory.rdFlatBrownian`,
  `PaperLib.ProbabilityTheory.isNormalCylindricalBrownian_rdFlatBrownian`,
  `PaperLib.ProbabilityTheory.isMildStochasticConv_rdEmbedL2`

## References

- S. Cerrai, "Stochastic reaction-diffusion systems with multiplicative noise and non-Lipschitz
  reaction term", *Probab. Theory Relat. Fields* 125(2), 271–304 (2003), DOI
  `10.1007/s00440-002-0230-6`.
- G. Da Prato & J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge
  University Press, 2014, Ch. 4 & 7, DOI `10.1017/CBO9781107295513`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology lp

namespace PaperLib.ProbabilityTheory

/-! ### 1. Flattened Brownian Motion and Cylindrical Wiener Block Embedding -/

section CylindricalBlockTransport

/-- Canonical Hilbert basis of $\ell^2(\mathbb{N}, \mathbb{R})$. -/
private abbrev l2NatBasis : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))

/-- Flatten a `Fin r × ℕ`-indexed cylindrical Brownian motion along `rdIdxEquiv hr`. -/
def rdFlatBrownian {Ω : Type*} {r : ℕ} (hr : 0 < r)
    (W : Fin r → ℕ → ℝ≥0 → Ω → ℝ) (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  W (rdIdxEquiv hr n).1 (rdIdxEquiv hr n).2

/-- Flattening a normal `Fin r × ℕ`-indexed cylindrical Brownian motion yields a normal
`ℕ`-indexed cylindrical Brownian motion. -/
theorem isNormalCylindricalBrownian_rdFlatBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {r : ℕ} (hr : 0 < r)
    {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ (fun q : Fin r × ℕ ↦ W q.1 q.2) P) :
    IsNormalCylindricalBrownian ℱ (rdFlatBrownian hr W) P :=
  ⟨hW.isProbabilityMeasure,
    hW.isCylindricalPreBrownian.comp_injective (rdIdxEquiv hr).injective,
    fun n ω ↦ hW.continuous_path (rdIdxEquiv hr n) ω,
    hW.iIndepFun.precomp (rdIdxEquiv hr).injective,
    fun _ h1 h2 ↦ hW.measurableSet_zero_of_null h1 h2,
    hW.isRightContinuous⟩

private lemma summable_sq_of_memℓp {f : ℕ → ℝ} (hf : Memℓp f 2) :
    Summable fun k : ℕ ↦ ‖f k‖ ^ 2 := by
  have h := hf.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  simpa using h

private lemma memℓp_of_summable_sq {f : ℕ → ℝ} (hf : Summable fun k : ℕ ↦ ‖f k‖ ^ 2) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa using hf

private lemma norm_sq_lp_eq_tsum (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖x‖ ^ 2 = ∑' k : ℕ, ‖(x : ℕ → ℝ) k‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
  simpa using h

/-- Orthogonal projection of `RDL2Space r` onto the `i₀`-th Dirichlet block in
$\ell^2(\mathbb{N})$. -/
private def rdBlockProj {r : ℕ} (hr : 0 < r) (i₀ : Fin r) :
    RDL2Space r →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  let b := rdDirichletBasis hr
  let idx : ℕ → ℕ := fun j ↦ (rdIdxEquiv hr).symm (i₀, j)
  have hidx_inj : Function.Injective idx := fun j₁ j₂ h ↦
    (Prod.mk.inj ((rdIdxEquiv hr).symm.injective h)).2
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨fun j ↦ b.repr u (idx j),
          memℓp_of_summable_sq
            ((summable_sq_of_memℓp (b.repr u).2).comp_injective hidx_inj)⟩
      map_add' := fun u v ↦ by ext j; simp only [map_add, lp.coeFn_add, Pi.add_apply]
      map_smul' := fun c u ↦ by
        ext j; simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply] }
    1 (fun u ↦ by
      rw [one_mul]
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg u) ?_
      rw [norm_sq_lp_eq_tsum]
      have hsum : Summable fun m : ℕ ↦ ‖(b.repr u : ℕ → ℝ) m‖ ^ 2 :=
        summable_sq_of_memℓp (b.repr u).2
      have hsum_idx : Summable fun j : ℕ ↦ ‖(b.repr u : ℕ → ℝ) (idx j)‖ ^ 2 :=
        hsum.comp_injective hidx_inj
      have hle : (∑' j : ℕ, ‖(b.repr u : ℕ → ℝ) (idx j)‖ ^ 2) ≤
          ∑' m : ℕ, ‖(b.repr u : ℕ → ℝ) m‖ ^ 2 := by
        refine hsum_idx.tsum_le_of_sum_le fun s ↦ ?_
        rw [← Finset.sum_image (f := fun m ↦ ‖(b.repr u : ℕ → ℝ) m‖ ^ 2)
          (g := idx) (fun _ _ _ _ h ↦ hidx_inj h)]
        exact hsum.sum_le_tsum (s.image idx) fun _ _ ↦ sq_nonneg _
      calc ∑' j : ℕ, ‖(b.repr u : ℕ → ℝ) (idx j)‖ ^ 2
          ≤ ∑' m : ℕ, ‖(b.repr u : ℕ → ℝ) m‖ ^ 2 := hle
        _ = ‖b.repr u‖ ^ 2 := (norm_sq_lp_eq_tsum (b.repr u)).symm
        _ = ‖u‖ ^ 2 := by rw [b.repr.norm_map])

/-- Isometric block embedding of $\ell^2(\mathbb{N})$ into the `i₀`-th Dirichlet block of
`RDL2Space r`. -/
private def rdBlockEmb {r : ℕ} (hr : 0 < r) (i₀ : Fin r) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] RDL2Space r :=
  let b := rdDirichletBasis hr
  let f : lp (fun _ : ℕ ↦ ℝ) 2 → ℕ → ℝ := fun x n ↦
    if (rdIdxEquiv hr n).1 = i₀ then (x : ℕ → ℝ) (rdIdxEquiv hr n).2 else 0
  have hf_sum : ∀ x : lp (fun _ : ℕ ↦ ℝ) 2,
      Summable (fun n : ℕ ↦ ‖f x n‖ ^ 2) ∧
        (∑' n : ℕ, ‖f x n‖ ^ 2) = ∑' k : ℕ, ‖(x : ℕ → ℝ) k‖ ^ 2 := fun x ↦ by
    have h1 : Summable fun k : ℕ ↦ ‖(x : ℕ → ℝ) k‖ ^ 2 := summable_sq_of_memℓp x.2
    have h2 : Summable fun p : Fin r × ℕ ↦
        ‖if p.1 = i₀ then (x : ℕ → ℝ) p.2 else 0‖ ^ 2 := by
      rw [summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)]
      refine ⟨fun i ↦ ?_, ?_⟩
      · by_cases hi : i = i₀
        · subst hi; simpa using h1
        · simp [hi]
      · exact (hasSum_fintype _).summable
    have h3 : Summable fun n : ℕ ↦ ‖f x n‖ ^ 2 :=
      h2.comp_injective (rdIdxEquiv hr).injective
    refine ⟨h3, ?_⟩
    rw [show (∑' n : ℕ, ‖f x n‖ ^ 2) =
        ∑' p : Fin r × ℕ, ‖if p.1 = i₀ then (x : ℕ → ℝ) p.2 else 0‖ ^ 2 from
      (rdIdxEquiv hr).tsum_eq fun p ↦ ‖if p.1 = i₀ then (x : ℕ → ℝ) p.2 else 0‖ ^ 2]
    rw [h2.tsum_prod' (fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simpa using h1
      · simp [hi]), tsum_fintype,
      Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  LinearMap.mkContinuous
    { toFun := fun x ↦ b.repr.symm ⟨f x, memℓp_of_summable_sq (hf_sum x).1⟩
      map_add' := fun x y ↦ by
        apply b.repr.injective; ext n
        simp only [LinearIsometryEquiv.apply_symm_apply, map_add, lp.coeFn_add, Pi.add_apply, f]
        split_ifs <;> simp
      map_smul' := fun c x ↦ by
        apply b.repr.injective; ext n
        simp only [LinearIsometryEquiv.apply_symm_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
          RingHom.id_apply, smul_eq_mul, f]
        split_ifs <;> simp }
    1 (fun x ↦ by
      rw [one_mul]
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) ?_
      rw [LinearMap.coe_mk, AddHom.coe_mk, b.repr.symm.norm_map, norm_sq_lp_eq_tsum,
        (hf_sum x).2, ← norm_sq_lp_eq_tsum])

private lemma rdBlockProj_apply_basis {r : ℕ} (hr : 0 < r) (i₀ : Fin r) (n : ℕ) :
    rdBlockProj hr i₀ (rdDirichletBasis hr n) =
      if (rdIdxEquiv hr n).1 = i₀ then l2NatBasis (rdIdxEquiv hr n).2 else 0 := by
  ext j
  change (rdDirichletBasis hr).repr (rdDirichletBasis hr n) ((rdIdxEquiv hr).symm (i₀, j)) = _
  rw [HilbertBasis.repr_self, lp.single_apply]
  by_cases hi : (rdIdxEquiv hr n).1 = i₀
  · simp only [hi, ↓reduceIte]
    have hl : (l2NatBasis (rdIdxEquiv hr n).2 : ℕ → ℝ) j =
        if j = (rdIdxEquiv hr n).2 then 1 else 0 := by
      change (l2NatBasis.repr (l2NatBasis (rdIdxEquiv hr n).2) : ℕ → ℝ) j = _
      rw [HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
    rw [hl]
    by_cases hj : j = (rdIdxEquiv hr n).2
    · subst hj
      have hsymm : (rdIdxEquiv hr).symm ((rdIdxEquiv hr n).1, (rdIdxEquiv hr n).2) = n := by
        simp
      rw [← hi, hsymm]; simp
    · have hne : (rdIdxEquiv hr).symm (i₀, j) ≠ n := fun h ↦ by
        have := congrArg (rdIdxEquiv hr) h
        simp only [Equiv.apply_symm_apply] at this
        exact hj (Prod.mk.inj this).2
      simp [hne, hj]
  · simp only [hi, ↓reduceIte, lp.coeFn_zero, Pi.zero_apply]
    have hne : (rdIdxEquiv hr).symm (i₀, j) ≠ n := fun h ↦ by
      have := congrArg (rdIdxEquiv hr) h
      simp only [Equiv.apply_symm_apply] at this
      exact hi (Prod.mk.inj this).1.symm
    simp [hne]

private lemma rdBlockEmb_apply_basis {r : ℕ} (hr : 0 < r) (i₀ : Fin r) (k : ℕ) :
    rdBlockEmb hr i₀ (l2NatBasis k) = rdDirichletBasis hr ((rdIdxEquiv hr).symm (i₀, k)) := by
  apply (rdDirichletBasis hr).repr.injective
  ext n
  simp only [rdBlockEmb, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    LinearIsometryEquiv.apply_symm_apply, HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
  have hl : ∀ j : ℕ, (l2NatBasis k : ℕ → ℝ) j = if j = k then 1 else 0 := fun j ↦ by
    change (l2NatBasis.repr (l2NatBasis k) : ℕ → ℝ) j = _
    rw [HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
  by_cases hn : n = (rdIdxEquiv hr).symm (i₀, k)
  · subst hn; simp [hl]
  · simp only [hn, ↓reduceIte]
    by_cases hi : (rdIdxEquiv hr n).1 = i₀
    · simp only [hi, ↓reduceIte, hl]
      have hne : (rdIdxEquiv hr n).2 ≠ k := fun hk ↦ hn <| by
        apply (rdIdxEquiv hr).injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext hi hk
      simp [hne]
    · simp [hi]

private lemma isHilbertSchmidt_comp_rdBlockProj {r : ℕ} (hr : 0 < r) (i₀ : Fin r)
    {T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ} (hT : T.IsHilbertSchmidt) :
    (T.comp (rdBlockProj hr i₀)).IsHilbertSchmidt ∧
      (T.comp (rdBlockProj hr i₀)).hilbertSchmidtNorm = T.hilbertSchmidtNorm := by
  let b := rdDirichletBasis hr
  have hTsum : Summable fun k : ℕ ↦ ‖T (l2NatBasis k)‖ ^ 2 := by
    rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ l2NatBasis,
      ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable] at hT
    exact hT
  have hprod : Summable fun p : Fin r × ℕ ↦
      ‖if p.1 = i₀ then T (l2NatBasis p.2) else 0‖ ^ 2 := by
    rw [summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)]
    refine ⟨fun i ↦ ?_, (hasSum_fintype _).summable⟩
    by_cases hi : i = i₀
    · subst hi; simpa using hTsum
    · simp [hi]
  have hcomp_eq : ∀ n : ℕ, (T.comp (rdBlockProj hr i₀)) (b n) =
      if (rdIdxEquiv hr n).1 = i₀ then T (l2NatBasis (rdIdxEquiv hr n).2) else 0 := fun n ↦ by
    rw [ContinuousLinearMap.comp_apply, rdBlockProj_apply_basis]
    split_ifs <;> simp
  have hHS : (T.comp (rdBlockProj hr i₀)).IsHilbertSchmidt := by
    rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
      ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
    have hsub : Summable fun n : ℕ ↦
        ‖if (rdIdxEquiv hr n).1 = i₀ then T (l2NatBasis (rdIdxEquiv hr n).2) else 0‖ ^ 2 :=
      hprod.comp_injective (rdIdxEquiv hr).injective
    exact hsub.congr fun n ↦ by rw [hcomp_eq]
  have hsq : (T.comp (rdBlockProj hr i₀)).hilbertSchmidtNorm ^ 2 = T.hilbertSchmidtNorm ^ 2 := by
    rw [← hHS.tsum_norm_sq_apply b, ← hT.tsum_norm_sq_apply l2NatBasis]
    simp_rw [hcomp_eq]
    rw [show (∑' n : ℕ, ‖if (rdIdxEquiv hr n).1 = i₀ then T (l2NatBasis (rdIdxEquiv hr n).2)
        else 0‖ ^ 2) =
        ∑' p : Fin r × ℕ, ‖if p.1 = i₀ then T (l2NatBasis p.2) else 0‖ ^ 2 from
      (rdIdxEquiv hr).tsum_eq fun p ↦ ‖if p.1 = i₀ then T (l2NatBasis p.2) else 0‖ ^ 2]
    rw [hprod.tsum_prod' (fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simpa using hTsum
      · simp [hi]), tsum_fintype,
      Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  refine ⟨hHS, ?_⟩
  have h1 := ContinuousLinearMap.hilbertSchmidtNorm_nonneg (T.comp (rdBlockProj hr i₀))
  have h2 := ContinuousLinearMap.hilbertSchmidtNorm_nonneg T
  nlinarith

private lemma hsStepApprox_apply_basis {Ω κ U H : Type*} [DecidableEq κ]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis κ ℝ U) (F : Finset κ) (τ : ℕ → ℝ≥0)
    (Ψ : ℕ → Ω → (U →L[ℝ] H)) (n : ℕ) (s : ℝ) (ω : Ω) (k : κ) :
    hsStepApprox e F τ Ψ n s ω (e k) =
      ∑ i ∈ Finset.range n,
        (Set.Ioc (τ i : ℝ) (τ (i + 1) : ℝ)).indicator
          (fun _ ↦ if k ∈ F then Ψ i ω (e k) else 0) s := by
  rw [hsStepApprox_def, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hs : s ∈ Set.Ioc (τ i : ℝ) (τ (i + 1) : ℝ)
  · simp only [Set.indicator_of_mem hs, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    have horth : ∀ j : κ, ⟪e j, e k⟫_ℝ = if j = k then 1 else 0 := fun j ↦
      orthonormal_iff_ite.mp e.orthonormal j k
    simp_rw [horth]
    by_cases hk : k ∈ F
    · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (fun h ↦ absurd hk h)]
      simp [hk]
    · rw [Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ k from fun h ↦ hk (h ▸ hj)]]
      simp [hk]
  · simp [Set.indicator_of_notMem hs]

/-- **Isometric block transport for cylindrical Hilbert–Schmidt Wiener integrals**: any
$\ell^2(\mathbb{N})$-driven cylindrical Wiener integral against the `i₀`-th Brownian block `W i₀`
lifts via `rdBlockProj hr i₀` to a `rdFlatBrownian hr W`-driven cylindrical Wiener integral on
`RDL2Space r`. -/
private lemma isCylindricalHSWienerIntegral_rdBlock {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {r : ℕ} (hr : 0 < r) (i₀ : Fin r)
    {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ (fun q : Fin r × ℕ ↦ W q.1 q.2) P)
    {T : ℝ≥0} {Φ : ℝ≥0 → Ω → (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ)} {J : ℝ≥0 → Ω → ℝ}
    (hJ : IsCylindricalHSWienerIntegral ℱ P (W i₀) l2NatBasis T Φ J) :
    IsCylindricalHSWienerIntegral ℱ P (rdFlatBrownian hr W) (rdDirichletBasis hr) T
      (fun s ω ↦ (Φ s ω).comp (rdBlockProj hr i₀)) J := by
  classical
  let b := rdDirichletBasis hr
  have hβ : IsNormalCylindricalBrownian ℱ (rdFlatBrownian hr W) P :=
    isNormalCylindricalBrownian_rdFlatBrownian hr hW
  have hcomp_hs : ∀ s ≤ T, ∀ ω,
      ((Φ s ω).comp (rdBlockProj hr i₀)).IsHilbertSchmidt ∧
        ((Φ s ω).comp (rdBlockProj hr i₀)).hilbertSchmidtNorm = (Φ s ω).hilbertSchmidtNorm :=
    fun s hs ω ↦ isHilbertSchmidt_comp_rdBlockProj hr i₀ (hJ.isHilbertSchmidt hs ω)
  have hcomp_norm_eq : ∀ s : ℝ, ∀ hs : s ∈ Icc (0 : ℝ) T, ∀ ω,
      ((Φ s.toNNReal ω).comp (rdBlockProj hr i₀)).hilbertSchmidtNorm ^ 2 =
        (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := fun s hs ω ↦ by
    rw [(hcomp_hs s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω).2]
  have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ (Φ s ω).comp (rdBlockProj hr i₀)) := by
    intro t ht
    have hclm : Continuous fun L : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ ↦
        L.comp (rdBlockProj hr i₀) :=
      (ContinuousLinearMap.compL ℝ (RDL2Space r) (lp (fun _ : ℕ ↦ ℝ) 2) ℝ).flip
        (rdBlockProj hr i₀) |>.continuous
    exact hclm.comp_stronglyMeasurable (hJ.isStronglyProgressiveOn t ht)
  refine ⟨hprog, fun t ht ω ↦ (hcomp_hs t ht ω).1, ?_, ?_, hJ.hasContinuousSupMoment,
    hJ.eval_zero, fun t ht ↦ hJ.integral_eq_zero ht, fun t ht ↦ ?_, ?_⟩
  · filter_upwards [hJ.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
    exact hω.congr_fun (fun s hs ↦ (hcomp_norm_eq s hs ω).symm) measurableSet_Icc
  · refine hJ.integrable_integral_hilbertSchmidtNorm_sq.congr (Eventually.of_forall fun ω ↦ ?_)
    exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ (hcomp_norm_eq s hs ω).symm
  · rw [hJ.integral_norm_sq_eq ht]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦
      (hcomp_norm_eq s ⟨hs.1, hs.2.trans (NNReal.coe_le_coe.mpr ht)⟩ ω).symm
  · -- Field 9: L^2 convergence of elementary cylindrical approximations
    intro t ht n F τ Ψ hτ hΨm hΨ₂ hlim
    let F_in : ℕ → Finset ℕ := fun m ↦ (F m).filter fun k ↦ (rdIdxEquiv hr k).1 = i₀
    let F_out : ℕ → Finset ℕ := fun m ↦ (F m).filter fun k ↦ (rdIdxEquiv hr k).1 ≠ i₀
    let F_ℓ : ℕ → Finset ℕ := fun m ↦ (F_in m).image fun k ↦ (rdIdxEquiv hr k).2
    let Ψ_ℓ : ℕ → ℕ → Ω → (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ) := fun m i ω ↦
      (Ψ m i ω).comp (rdBlockEmb hr i₀)
    have hmem_Fℓ : ∀ m k, k ∈ F_ℓ m ↔ (rdIdxEquiv hr).symm (i₀, k) ∈ F m := fun m k ↦ by
      simp only [F_ℓ, F_in, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨a, ⟨haF, hai⟩, rfl⟩
        have ha_eq : (rdIdxEquiv hr).symm (i₀, (rdIdxEquiv hr a).2) = a := by
          rw [← hai]; simp
        rwa [ha_eq]
      · intro h
        exact ⟨(rdIdxEquiv hr).symm (i₀, k), ⟨h, by simp⟩, by simp⟩
    have hΨℓ_m : ∀ m, ∀ i < n m, ∀ k ∈ F_ℓ m,
        StronglyMeasurable[ℱ (τ m i)] (fun ω ↦ Ψ_ℓ m i ω (l2NatBasis k)) := by
      intro m i hi k hk
      have harg : (fun ω ↦ Ψ_ℓ m i ω (l2NatBasis k)) =
          fun ω ↦ Ψ m i ω (b ((rdIdxEquiv hr).symm (i₀, k))) := by
        ext ω; simp [Ψ_ℓ, b, rdBlockEmb_apply_basis]
      rw [harg]
      exact hΨm m i hi _ ((hmem_Fℓ m k).mp hk)
    have hΨℓ_2 : ∀ m, ∀ i < n m, ∀ k ∈ F_ℓ m,
        MemLp (fun ω ↦ Ψ_ℓ m i ω (l2NatBasis k)) 2 P := by
      intro m i hi k hk
      have harg : (fun ω ↦ Ψ_ℓ m i ω (l2NatBasis k)) =
          fun ω ↦ Ψ m i ω (b ((rdIdxEquiv hr).symm (i₀, k))) := by
        ext ω; simp [Ψ_ℓ, b, rdBlockEmb_apply_basis]
      rw [harg]
      exact hΨ₂ m i hi _ ((hmem_Fℓ m k).mp hk)
    -- Pointwise Pythagoras split of the HS-norm squared of Φ_L2 - hsStepApprox
    have hhs_split : ∀ m, ∀ s ∈ Icc (0 : ℝ) t, ∀ ω,
        ((Φ s.toNNReal ω).comp (rdBlockProj hr i₀) -
            hsStepApprox b (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2 =
          (Φ s.toNNReal ω - hsStepApprox l2NatBasis (F_ℓ m) (τ m) (Ψ_ℓ m) (n m) s ω
            ).hilbertSchmidtNorm ^ 2 +
          (hsStepApprox b (F_out m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2 := by
      intro m s hs ω
      have hsT : s.toNNReal ≤ T :=
        (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans (NNReal.coe_le_coe.mpr ht)))
      have hHS_tot : ((Φ s.toNNReal ω).comp (rdBlockProj hr i₀) -
          hsStepApprox b (F m) (τ m) (Ψ m) (n m) s ω).IsHilbertSchmidt :=
        (hcomp_hs s.toNNReal hsT ω).1.sub (hsStepApprox_isHilbertSchmidt b _ _ _ _ _ _)
      have hHS_in : (Φ s.toNNReal ω -
          hsStepApprox l2NatBasis (F_ℓ m) (τ m) (Ψ_ℓ m) (n m) s ω).IsHilbertSchmidt :=
        (hJ.isHilbertSchmidt hsT ω).sub (hsStepApprox_isHilbertSchmidt l2NatBasis _ _ _ _ _ _)
      have hHS_out : (hsStepApprox b (F_out m) (τ m) (Ψ m) (n m) s ω).IsHilbertSchmidt :=
        hsStepApprox_isHilbertSchmidt b _ _ _ _ _ _
      rw [← hHS_tot.tsum_norm_sq_apply b, ← hHS_in.tsum_norm_sq_apply l2NatBasis,
        ← hHS_out.tsum_norm_sq_apply b]
      have hsum_tot : Summable fun a : ℕ ↦
          ‖((Φ s.toNNReal ω).comp (rdBlockProj hr i₀) -
              hsStepApprox b (F m) (τ m) (Ψ m) (n m) s ω) (b a)‖ ^ 2 := by
        rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
          ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable] at hHS_tot
        exact hHS_tot
      have hterm_in : ∀ a : ℕ, (rdIdxEquiv hr a).1 = i₀ →
          ‖((Φ s.toNNReal ω).comp (rdBlockProj hr i₀) -
              hsStepApprox b (F m) (τ m) (Ψ m) (n m) s ω) (b a)‖ ^ 2 =
            ‖(Φ s.toNNReal ω - hsStepApprox l2NatBasis (F_ℓ m) (τ m) (Ψ_ℓ m) (n m) s ω)
              (l2NatBasis (rdIdxEquiv hr a).2)‖ ^ 2 := fun a ha ↦ by
        simp only [b, sub_apply, ContinuousLinearMap.comp_apply,
          rdBlockProj_apply_basis, ha, ↓reduceIte, hsStepApprox_apply_basis]
        congr 3
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hsi : s ∈ Ioc (τ m i : ℝ) (τ m (i + 1) : ℝ)
        · simp only [Set.indicator_of_mem hsi]
          have ha_symm : (rdIdxEquiv hr).symm (i₀, (rdIdxEquiv hr a).2) = a := by
            rw [← ha]; simp
          have hmem : (rdIdxEquiv hr a).2 ∈ F_ℓ m ↔ a ∈ F m := by
            rw [hmem_Fℓ, ha_symm]
          by_cases haF : a ∈ F m
          · simp only [haF, hmem.mpr haF, ↓reduceIte, Ψ_ℓ, ContinuousLinearMap.comp_apply,
              rdBlockEmb_apply_basis, ha_symm]
          · simp [haF, mt hmem.mp haF]
        · simp [Set.indicator_of_notMem hsi]
      have hterm_out : ∀ a : ℕ, (rdIdxEquiv hr a).1 ≠ i₀ →
          ‖((Φ s.toNNReal ω).comp (rdBlockProj hr i₀) -
              hsStepApprox b (F m) (τ m) (Ψ m) (n m) s ω) (b a)‖ ^ 2 =
            ‖hsStepApprox b (F_out m) (τ m) (Ψ m) (n m) s ω (b a)‖ ^ 2 := fun a ha ↦ by
        simp only [b, sub_apply, ContinuousLinearMap.comp_apply,
          rdBlockProj_apply_basis, ha, ↓reduceIte, map_zero, zero_sub, norm_neg,
          hsStepApprox_apply_basis]
        congr 2
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hsi : s ∈ Ioc (τ m i : ℝ) (τ m (i + 1) : ℝ)
        · simp only [Set.indicator_of_mem hsi, F_out, Finset.mem_filter]
          by_cases haF : a ∈ F m
          · simp [haF, ha]
          · simp [haF]
        · simp [Set.indicator_of_notMem hsi]
      have h1_sum : Summable fun a : ℕ ↦
          if (rdIdxEquiv hr a).1 = i₀ then
            ‖((Φ s.toNNReal ω).comp (rdBlockProj hr i₀) -
                hsStepApprox b (F m) (τ m) (Ψ m) (n m) s ω) (b a)‖ ^ 2
          else 0 :=
        hsum_tot.of_nonneg_of_le (fun a ↦ by split_ifs <;> positivity)
          (fun a ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
      have h2_sum : Summable fun a : ℕ ↦
          if (rdIdxEquiv hr a).1 ≠ i₀ then
            ‖((Φ s.toNNReal ω).comp (rdBlockProj hr i₀) -
                hsStepApprox b (F m) (τ m) (Ψ m) (n m) s ω) (b a)‖ ^ 2
          else 0 :=
        hsum_tot.of_nonneg_of_le (fun a ↦ by split_ifs <;> positivity)
          (fun a ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
      have hsplit_a : (∑' a : ℕ, ‖((Φ s.toNNReal ω).comp (rdBlockProj hr i₀) -
            hsStepApprox b (F m) (τ m) (Ψ m) (n m) s ω) (b a)‖ ^ 2) =
          (∑' a : ℕ, if (rdIdxEquiv hr a).1 = i₀ then
            ‖((Φ s.toNNReal ω).comp (rdBlockProj hr i₀) -
                hsStepApprox b (F m) (τ m) (Ψ m) (n m) s ω) (b a)‖ ^ 2 else 0) +
          (∑' a : ℕ, if (rdIdxEquiv hr a).1 ≠ i₀ then
            ‖((Φ s.toNNReal ω).comp (rdBlockProj hr i₀) -
                hsStepApprox b (F m) (τ m) (Ψ m) (n m) s ω) (b a)‖ ^ 2 else 0) := by
        rw [← h1_sum.tsum_add h2_sum]
        refine tsum_congr fun a ↦ ?_
        by_cases ha : (rdIdxEquiv hr a).1 = i₀ <;> simp [ha]
      rw [hsplit_a]
      congr 1
      · have heq1 : (fun a : ℕ ↦ if (rdIdxEquiv hr a).1 = i₀ then
            ‖((Φ s.toNNReal ω).comp (rdBlockProj hr i₀) -
                hsStepApprox b (F m) (τ m) (Ψ m) (n m) s ω) (b a)‖ ^ 2 else 0) =
            fun a : ℕ ↦ if (rdIdxEquiv hr a).1 = i₀ then
              ‖(Φ s.toNNReal ω - hsStepApprox l2NatBasis (F_ℓ m) (τ m) (Ψ_ℓ m) (n m) s ω)
                (l2NatBasis (rdIdxEquiv hr a).2)‖ ^ 2 else 0 := by
          ext a
          by_cases ha : (rdIdxEquiv hr a).1 = i₀
          · simp only [ha, ↓reduceIte, hterm_in a ha]
          · simp only [ha, ↓reduceIte]
        rw [heq1]
        have hprod1 : Summable fun p : Fin r × ℕ ↦
            if p.1 = i₀ then
              ‖(Φ s.toNNReal ω - hsStepApprox l2NatBasis (F_ℓ m) (τ m) (Ψ_ℓ m) (n m) s ω)
                (l2NatBasis p.2)‖ ^ 2
            else 0 := by
          have hsum_in : Summable fun k : ℕ ↦
              ‖(Φ s.toNNReal ω - hsStepApprox l2NatBasis (F_ℓ m) (τ m) (Ψ_ℓ m) (n m) s ω)
                (l2NatBasis k)‖ ^ 2 := by
            rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ l2NatBasis,
              ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable] at hHS_in
            exact hHS_in
          rw [summable_prod_of_nonneg (fun _ ↦ by split_ifs <;> positivity)]
          refine ⟨fun i ↦ ?_, (hasSum_fintype _).summable⟩
          by_cases hi : i = i₀
          · subst hi; simpa using hsum_in
          · simp [hi]
        have htsum_eq : (∑' a : ℕ, if (rdIdxEquiv hr a).1 = i₀ then
            ‖(Φ s.toNNReal ω - hsStepApprox l2NatBasis (F_ℓ m) (τ m) (Ψ_ℓ m) (n m) s ω)
              (l2NatBasis (rdIdxEquiv hr a).2)‖ ^ 2 else 0) =
            ∑' p : Fin r × ℕ, if p.1 = i₀ then
              ‖(Φ s.toNNReal ω - hsStepApprox l2NatBasis (F_ℓ m) (τ m) (Ψ_ℓ m) (n m) s ω)
                (l2NatBasis p.2)‖ ^ 2 else 0 :=
          (rdIdxEquiv hr).tsum_eq (fun p : Fin r × ℕ ↦ if p.1 = i₀ then
              ‖(Φ s.toNNReal ω - hsStepApprox l2NatBasis (F_ℓ m) (τ m) (Ψ_ℓ m) (n m) s ω)
                (l2NatBasis p.2)‖ ^ 2 else 0)
        rw [htsum_eq]
        rw [hprod1.tsum_prod' (fun i ↦ by
          by_cases hi : i = i₀
          · subst hi
            rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ l2NatBasis,
              ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable] at hHS_in
            simpa using hHS_in
          · simp [hi]), tsum_fintype,
          Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      · refine tsum_congr fun a ↦ ?_
        by_cases ha : (rdIdxEquiv hr a).1 = i₀
        · simp only [ha, ne_eq, not_true_eq_false, ↓reduceIte]
          have hna : a ∉ F_out m := by simp [F_out, ha]
          rw [hsStepApprox_apply_of_notMem b (F_out m) _ _ _ _ _ hna]; simp
        · simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte]
          exact hterm_out a ha
    -- Integrability of the two split pieces in s and ω
    have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
      lp.separableSpace (by norm_num)
    have hint_out_s : ∀ m ω, IntegrableOn
        (fun s : ℝ ↦ (hsStepApprox b (F_out m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2)
        (Icc (0 : ℝ) t) volume := fun m ω ↦
      integrableOn_hilbertSchmidtNorm_sq_hsStepApprox b (F_out m) (τ m) (Ψ m) (n m) t ω
    have hint_fsum : ∀ (S : Finset ℕ) (f : ℕ → Ω → ℝ),
        (∀ i ∈ S, Integrable (f i) P) → Integrable (fun ω ↦ ∑ i ∈ S, f i ω) P := by
      intro S f hf
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        simp_rw [Finset.sum_cons]
        exact (hf a (Finset.mem_cons_self a s)).add
          (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    have hint_fsum_eq : ∀ (S : Finset ℕ) (f : ℕ → Ω → ℝ),
        (∀ i ∈ S, Integrable (f i) P) →
          (∫ ω, ∑ i ∈ S, f i ω ∂P) = ∑ i ∈ S, ∫ ω, f i ω ∂P := by
      intro S f hf
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        simp_rw [Finset.sum_cons]
        rw [integral_add (hf a (Finset.mem_cons_self a s))
          (hint_fsum s f fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
          ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]
    have hint_out_ω : ∀ m, Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) t,
        (hsStepApprox b (F_out m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2) P := fun m ↦ by
      simp_rw [integral_hilbertSchmidtNorm_sq_hsStepApprox b (F_out m) (hτ m) (Ψ m) t]
      refine hint_fsum _ _ fun i hi ↦ Integrable.const_mul ?_ _
      refine hint_fsum _ _ fun k hk ↦ ?_
      exact (hΨ₂ m i (Finset.mem_range.mp hi) k (Finset.mem_filter.mp hk).1).norm.integrable_sq
    have hint_in : ∀ m,
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
          (Φ s.toNNReal ω -
            hsStepApprox l2NatBasis (F_ℓ m) (τ m) (Ψ_ℓ m) (n m) s ω).hilbertSchmidtNorm ^ 2)
          (Icc (0 : ℝ) t) volume) ∧
        Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) t,
          (Φ s.toNNReal ω -
            hsStepApprox l2NatBasis (F_ℓ m) (τ m) (Ψ_ℓ m) (n m) s ω).hilbertSchmidtNorm ^ 2) P :=
      fun m ↦ integrable_hs_sub_stepApprox l2NatBasis ht hJ.isStronglyProgressiveOn
        (fun s hs ω ↦ hJ.isHilbertSchmidt hs ω) hJ.ae_integrableOn_hilbertSchmidtNorm_sq
        hJ.integrable_integral_hilbertSchmidtNorm_sq (hτ m) (hΨℓ_m m) (hΨℓ_2 m)
    have htot_eq : ∀ m,
        (∫ ω, (∫ s in Icc (0 : ℝ) t,
          ((Φ s.toNNReal ω).comp (rdBlockProj hr i₀) -
            hsStepApprox b (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P) =
        (∫ ω, (∫ s in Icc (0 : ℝ) t,
          (Φ s.toNNReal ω -
            hsStepApprox l2NatBasis (F_ℓ m) (τ m) (Ψ_ℓ m) (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P) +
        (∫ ω, (∫ s in Icc (0 : ℝ) t,
          (hsStepApprox b (F_out m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P) := by
      intro m
      rw [← integral_add (hint_in m).2 (hint_out_ω m)]
      refine integral_congr_ae ((hint_in m).1.mono fun ω hω_in ↦ ?_)
      dsimp only
      rw [← integral_add hω_in (hint_out_s m ω)]
      exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ hhs_split m s hs ω
    have hnn_in : ∀ m, 0 ≤ ∫ ω, (∫ s in Icc (0 : ℝ) t,
        (Φ s.toNNReal ω -
          hsStepApprox l2NatBasis (F_ℓ m) (τ m) (Ψ_ℓ m) (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P :=
      fun _ ↦ integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    have hnn_out : ∀ m, 0 ≤ ∫ ω, (∫ s in Icc (0 : ℝ) t,
        (hsStepApprox b (F_out m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P :=
      fun _ ↦ integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    have hlim_in : Tendsto (fun m ↦ ∫ ω, (∫ s in Icc (0 : ℝ) t,
        (Φ s.toNNReal ω -
          hsStepApprox l2NatBasis (F_ℓ m) (τ m) (Ψ_ℓ m) (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P)
        atTop (𝓝 0) :=
      squeeze_zero hnn_in (fun m ↦ by linarith [htot_eq m, hnn_out m]) hlim
    have hlim_out : Tendsto (fun m ↦ ∫ ω, (∫ s in Icc (0 : ℝ) t,
        (hsStepApprox b (F_out m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P)
        atTop (𝓝 0) :=
      squeeze_zero hnn_out (fun m ↦ by linarith [htot_eq m, hnn_in m]) hlim
    have helem_in := hJ.tendsto_elemIntegral ht hτ hΨℓ_m hΨℓ_2 hlim_in
    -- Finite-mode Itô isometry identifies ∫ ‖elem_{F_out}‖² with ∫ ∫ ‖hsStepApprox_{F_out}‖_HS²
    have helem_out_eq : ∀ m,
        (∫ ω, ‖cylindricalElemIntegral b (rdFlatBrownian hr W)
          (fun i ↦ min (τ m i) t) (Ψ m) (F_out m) (n m) ω‖ ^ 2 ∂P) =
        ∫ ω, (∫ s in Icc (0 : ℝ) t,
          (hsStepApprox b (F_out m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P := by
      intro m
      let τ' : ℕ → ℝ≥0 := fun i ↦ min (τ m i) t
      let Ψ' : ℕ → Ω → (RDL2Space r →L[ℝ] ℝ) := fun i ω ↦ if τ m i ≤ t then Ψ m i ω else 0
      have hτ' : MonotoneOn τ' (Set.Iic (n m)) := fun a ha b' hb hab ↦
        min_le_min_right t (hτ m ha hb hab)
      have hΨ'm : ∀ i < n m, ∀ k ∈ F_out m,
          StronglyMeasurable[ℱ (τ' i)] (fun ω ↦ Ψ' i ω (b k)) := fun i hi k hk ↦ by
        by_cases hle : τ m i ≤ t
        · rw [show τ' i = τ m i from min_eq_left hle]
          simpa [Ψ', hle] using hΨm m i hi k (Finset.mem_filter.mp hk).1
        · have h0 : (fun ω ↦ Ψ' i ω (b k)) = 0 := by ext ω; simp [Ψ', hle]
          rw [h0]; exact stronglyMeasurable_zero
      have hΨ'₂ : ∀ i < n m, ∀ k ∈ F_out m, MemLp (fun ω ↦ Ψ' i ω (b k)) 2 P := fun i hi k hk ↦ by
        by_cases hle : τ m i ≤ t
        · simpa [Ψ', hle] using hΨ₂ m i hi k (Finset.mem_filter.mp hk).1
        · simp [Ψ', hle]
      have helem_eq : cylindricalElemIntegral b (rdFlatBrownian hr W) τ' (Ψ m) (F_out m) (n m) =
          cylindricalElemIntegral b (rdFlatBrownian hr W) τ' Ψ' (F_out m) (n m) := by
        ext ω; simp only [cylindricalElemIntegral_apply]
        refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hle : τ m i ≤ t
        · simp [Ψ', τ', hle]
        · have hgt : t ≤ τ m i := le_of_not_ge hle
          have hi' := Finset.mem_range.mp hi
          have hgt1 : t ≤ τ m (i + 1) := hgt.trans
            (hτ m (mem_Iic.mpr hi'.le) (mem_Iic.mpr (Nat.succ_le_of_lt hi')) (Nat.le_succ i))
          simp [τ', min_eq_right hgt, min_eq_right hgt1]
      rw [helem_eq, hβ.isCylindricalPreBrownian.integral_norm_sq_cylindricalElemIntegral b
        hτ' hΨ'm hΨ'₂]
      simp_rw [integral_hilbertSchmidtNorm_sq_hsStepApprox b (F_out m) (hτ m) (Ψ m) t]
      rw [hint_fsum_eq _ _ fun i hi ↦ (hint_fsum _ _ fun k hk ↦
        (hΨ₂ m i (Finset.mem_range.mp hi) k
          (Finset.mem_filter.mp hk).1).norm.integrable_sq).const_mul _]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [integral_const_mul]
      by_cases hle : τ m i ≤ t
      · simp [Ψ', τ', hle, b, F_out]
      · have hgt : t ≤ τ m i := le_of_not_ge hle
        have hi' := Finset.mem_range.mp hi
        have hgt1 : t ≤ τ m (i + 1) := hgt.trans
          (hτ m (mem_Iic.mpr hi'.le) (mem_Iic.mpr (Nat.succ_le_of_lt hi')) (Nat.le_succ i))
        simp [τ', min_eq_right (NNReal.coe_le_coe.mpr hgt),
          min_eq_right (NNReal.coe_le_coe.mpr hgt1)]
    have helem_out_lim : Tendsto (fun m ↦ ∫ ω, ‖cylindricalElemIntegral b (rdFlatBrownian hr W)
        (fun i ↦ min (τ m i) t) (Ψ m) (F_out m) (n m) ω‖ ^ 2 ∂P) atTop (𝓝 0) :=
      hlim_out.congr fun m ↦ (helem_out_eq m).symm
    -- Split cylindricalElemIntegral over F = F_in ⊔ F_out, identifying F_in with F_ℓ
    have helem_split : ∀ m ω,
        cylindricalElemIntegral b (rdFlatBrownian hr W)
            (fun i ↦ min (τ m i) t) (Ψ m) (F m) (n m) ω =
          cylindricalElemIntegral l2NatBasis (W i₀)
            (fun i ↦ min (τ m i) t) (Ψ_ℓ m) (F_ℓ m) (n m) ω +
          cylindricalElemIntegral b (rdFlatBrownian hr W)
            (fun i ↦ min (τ m i) t) (Ψ m) (F_out m) (n m) ω := by
      intro m ω
      simp only [cylindricalElemIntegral_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter_add_sum_filter_not (F m) (fun k ↦ (rdIdxEquiv hr k).1 = i₀)]
      congr 1
      change ∑ k ∈ F_in m, _ = ∑ k ∈ (F_in m).image (fun k ↦ (rdIdxEquiv hr k).2), _
      rw [Finset.sum_image (fun a ha b' hb hab ↦ by
        apply (rdIdxEquiv hr).injective
        exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab)]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hai : (rdIdxEquiv hr a).1 = i₀ := (Finset.mem_filter.mp ha).2
      have ha_symm : (rdIdxEquiv hr).symm (i₀, (rdIdxEquiv hr a).2) = a := by rw [← hai]; simp
      simp only [rdFlatBrownian, hai, Ψ_ℓ, ContinuousLinearMap.comp_apply,
        rdBlockEmb_apply_basis, ha_symm]; rfl
    -- Bound ‖A + B - J‖² ≤ 2‖A - J‖² + 2‖B‖² and squeeze to 0
    have hbound : ∀ m,
        ∫ ω, ‖cylindricalElemIntegral b (rdFlatBrownian hr W)
            (fun i ↦ min (τ m i) t) (Ψ m) (F m) (n m) ω - J t ω‖ ^ 2 ∂P ≤
          2 * ∫ ω, ‖cylindricalElemIntegral l2NatBasis (W i₀)
              (fun i ↦ min (τ m i) t) (Ψ_ℓ m) (F_ℓ m) (n m) ω - J t ω‖ ^ 2 ∂P +
          2 * ∫ ω, ‖cylindricalElemIntegral b (rdFlatBrownian hr W)
              (fun i ↦ min (τ m i) t) (Ψ m) (F_out m) (n m) ω‖ ^ 2 ∂P := by
      intro m
      have hW_i₀ : IsCylindricalPreBrownian ℱ (W i₀) P :=
        hW.isCylindricalPreBrownian.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2
      have hA_lp : MemLp (cylindricalElemIntegral l2NatBasis (W i₀)
          (fun i ↦ min (τ m i) t) (Ψ_ℓ m) (F_ℓ m) (n m)) 2 P :=
        (hW_i₀.memLp_and_integral_cylindricalElemIntegral_min l2NatBasis t (hτ m)
          (hΨℓ_m m) (hΨℓ_2 m)).1
      have hB_lp : MemLp (cylindricalElemIntegral b (rdFlatBrownian hr W)
          (fun i ↦ min (τ m i) t) (Ψ m) (F_out m) (n m)) 2 P :=
        (hβ.isCylindricalPreBrownian.memLp_and_integral_cylindricalElemIntegral_min b t (hτ m)
          (fun i hi k hk ↦ hΨm m i hi k (Finset.mem_filter.mp hk).1)
          (fun i hi k hk ↦ hΨ₂ m i hi k (Finset.mem_filter.mp hk).1)).1
      have hF_lp : MemLp (cylindricalElemIntegral b (rdFlatBrownian hr W)
          (fun i ↦ min (τ m i) t) (Ψ m) (F m) (n m)) 2 P :=
        (hβ.isCylindricalPreBrownian.memLp_and_integral_cylindricalElemIntegral_min b t (hτ m)
          (hΨm m) (hΨ₂ m)).1
      have hJ_lp : MemLp (J t) 2 P := by
        have hsup := hJ.hasContinuousSupMoment
        refine MemLp.mono' hsup.2.2 ((hsup.1 t ht).mono (ℱ.le t)).aestronglyMeasurable ?_
        have hcomp : IsCompact (Set.Iic T) := by
          rw [show Set.Iic T = Set.Icc (0 : ℝ≥0) T from by ext x; simp]
          exact isCompact_Icc
        exact Eventually.of_forall fun ω ↦
          le_csSup (hcomp.image_of_continuousOn (hsup.2.1 ω).norm).bddAbove ⟨t, ht, rfl⟩
      have hint_lhs : Integrable (fun ω ↦ ‖cylindricalElemIntegral b (rdFlatBrownian hr W)
          (fun i ↦ min (τ m i) t) (Ψ m) (F m) (n m) ω - J t ω‖ ^ 2) P :=
        (hF_lp.sub hJ_lp).norm.integrable_sq
      have hint_A : Integrable (fun ω ↦ ‖cylindricalElemIntegral l2NatBasis (W i₀)
          (fun i ↦ min (τ m i) t) (Ψ_ℓ m) (F_ℓ m) (n m) ω - J t ω‖ ^ 2) P :=
        (hA_lp.sub hJ_lp).norm.integrable_sq
      have hint_B : Integrable (fun ω ↦ ‖cylindricalElemIntegral b (rdFlatBrownian hr W)
          (fun i ↦ min (τ m i) t) (Ψ m) (F_out m) (n m) ω‖ ^ 2) P :=
        hB_lp.norm.integrable_sq
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hint_A.const_mul 2) (hint_B.const_mul 2)]
      refine integral_mono hint_lhs ((hint_A.const_mul 2).add (hint_B.const_mul 2)) fun ω ↦ ?_
      rw [helem_split m ω]
      have h1 : ‖cylindricalElemIntegral l2NatBasis (W i₀) (fun i ↦ min (τ m i) t) (Ψ_ℓ m)
            (F_ℓ m) (n m) ω +
          cylindricalElemIntegral b (rdFlatBrownian hr W) (fun i ↦ min (τ m i) t) (Ψ m)
            (F_out m) (n m) ω - J t ω‖ ≤
          ‖cylindricalElemIntegral l2NatBasis (W i₀) (fun i ↦ min (τ m i) t) (Ψ_ℓ m)
            (F_ℓ m) (n m) ω - J t ω‖ +
          ‖cylindricalElemIntegral b (rdFlatBrownian hr W) (fun i ↦ min (τ m i) t) (Ψ m)
            (F_out m) (n m) ω‖ := by
        have hrew : ∀ x y z : ℝ, x + y - z = (x - z) + y := fun _ _ _ ↦ by ring
        rw [hrew]; exact norm_add_le _ _
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖cylindricalElemIntegral l2NatBasis (W i₀) (fun i ↦ min (τ m i) t)
          (Ψ_ℓ m) (F_ℓ m) (n m) ω - J t ω‖ -
          ‖cylindricalElemIntegral b (rdFlatBrownian hr W) (fun i ↦ min (τ m i) t) (Ψ m)
          (F_out m) (n m) ω‖)]
    have hlim_rhs : Tendsto (fun m ↦
        2 * ∫ ω, ‖cylindricalElemIntegral l2NatBasis (W i₀)
            (fun i ↦ min (τ m i) t) (Ψ_ℓ m) (F_ℓ m) (n m) ω - J t ω‖ ^ 2 ∂P +
        2 * ∫ ω, ‖cylindricalElemIntegral b (rdFlatBrownian hr W)
            (fun i ↦ min (τ m i) t) (Ψ m) (F_out m) (n m) ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
      simpa using (helem_in.const_mul 2).add (helem_out_lim.const_mul 2)
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbound hlim_rhs

/-- Transport of a reaction–diffusion mild stochastic convolution in `RDStateSpace r` to an
`IsMildStochasticConv` in `RDL2Space r` driven by `rdL2Diff g`. -/
theorem isMildStochasticConv_rdEmbedL2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {r : ℕ}
    {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdisp : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs f g L)
    (hW : IsNormalCylindricalBrownian ℱ (fun q : Fin r × ℕ ↦ W q.1 q.2) P)
    {X G_proc Γ : ℝ≥0 → Ω → RDStateSpace r}
    (hX_ad : StronglyAdapted ℱ X)
    (hX_cont : ∀ ω, Continuous fun t : ℝ≥0 ↦ rdEmbedL2 r (X t ω))
    (hG_eq : ∀ (s : ℝ≥0) ω i ξ, 0 < (s : ℝ) →
      (G_proc s ω).ofLp i ξ = rdNemytskiiEval g (s : ℝ) (X s ω) i ξ)
    (hΓ : IsReactionDiffusionMildConv ℱ P W 0 G_proc Γ) :
    IsMildStochasticConv ℱ P (rdFlatBrownian (isDissipativePolyRDCoeffs_iff.mp hdisp).1 W)
      (rdDirichletBasis (isDissipativePolyRDCoeffs_iff.mp hdisp).1)
      (rdDirichletEigenvalue (isDissipativePolyRDCoeffs_iff.mp hdisp).1)
      (rdDirichletMode (isDissipativePolyRDCoeffs_iff.mp hdisp).1) 0
      (fun s ω ↦ rdL2Diff g (s : ℝ) (rdEmbedL2 r (X s ω)))
      (fun t ω ↦ rdEmbedL2 r (Γ t ω)) := by
  have hr : 0 < r := (isDissipativePolyRDCoeffs_iff.mp hdisp).1
  let b := rdDirichletBasis hr
  have hΓ_iff := isReactionDiffusionMildConv_iff.mp hΓ
  rw [isMildStochasticConv_iff]
  refine ⟨fun t ↦ (rdEmbedL2 r).continuous.comp_stronglyMeasurable (hΓ_iff.1 t),
    fun ω ↦ (rdEmbedL2 r).continuous.comp (hΓ_iff.2.1 ω),
    fun ω ↦ by rw [hΓ_iff.2.2.1 ω, map_zero], fun t n ↦ ?_⟩
  let i₀ : Fin r := (rdIdxEquiv hr n).1
  let k₀ : ℕ := (rdIdxEquiv hr n).2
  obtain ⟨J, hae_J, hJ⟩ := hΓ_iff.2.2.2 i₀ t k₀
  refine ⟨J, ?_, ?_⟩
  · -- Lift hJ via rdBlockProj hr i₀, then switch integrand on s > 0 via congr_integrand_ae
    have hJ_block := isCylindricalHSWienerIntegral_rdBlock hr i₀ hW hJ
    -- Target integrand Φ₂
    let Φ₂ : ℝ≥0 → Ω → (RDL2Space r →L[ℝ] ℝ) := fun s ω ↦
      Real.exp (-(rdDirichletEigenvalue hr n + 0) * ((t : ℝ) - (s : ℝ))) •
        innerSL ℝ (rdL2Diff g (s : ℝ) (rdEmbedL2 r (X s ω)) (rdDirichletMode hr n))
    have hΦ₂_hs : ∀ s ≤ t, ∀ ω, (Φ₂ s ω).IsHilbertSchmidt := fun s _ ω ↦
      (isHilbertSchmidt_innerSL _).smul _
    have hΦ₂_prog : IsStronglyProgressiveOn ℱ t Φ₂ := by
      let mH : MeasurableSpace (RDL2Space r) := borel (RDL2Space r)
      have : BorelSpace (RDL2Space r) := ⟨rfl⟩
      have : SecondCountableTopology (RDL2Space r) := secondCountableTopology_of_hilbertBasis b
      have hX_ad' : StronglyAdapted ℱ (fun s ω ↦ rdEmbedL2 r (X s ω)) :=
        fun s ↦ (rdEmbedL2 r).continuous.comp_stronglyMeasurable (hX_ad s)
      have hX_prog : IsStronglyProgressiveOn ℱ t (fun s ω ↦ rdEmbedL2 r (X s ω)) :=
        IsStronglyProgressiveOn.of_isStronglyProgressive
          (hX_ad'.isStronglyProgressive_of_continuous hX_cont)
      have hdiff_meas : Measurable fun p : ℝ × RDL2Space r ↦
          rdL2Diff g p.1 p.2 (rdDirichletMode hr n) :=
        measurable_rdL2Diff_apply hdisp hlip (rdDirichletMode hr n)
      intro u hu
      have harg : StronglyMeasurable[(inferInstance : MeasurableSpace (Iic u)).prod (ℱ u)]
          (fun p : Iic u × Ω ↦ ((p.1 : ℝ≥0) : ℝ)) :=
        (NNReal.continuous_coe.comp continuous_subtype_val).stronglyMeasurable.comp_measurable
          measurable_fst
      have hpair : @Measurable (Iic u × Ω) (ℝ × RDL2Space r)
          ((inferInstance : MeasurableSpace (Iic u)).prod (ℱ u)) inferInstance
          (fun p ↦ (((p.1 : ℝ≥0) : ℝ), rdEmbedL2 r (X p.1.1 p.2))) :=
        harg.measurable.prodMk (hX_prog u hu).measurable
      have hvec : StronglyMeasurable[(inferInstance : MeasurableSpace (Iic u)).prod (ℱ u)]
          (fun p : Iic u × Ω ↦
            rdL2Diff g (p.1.1 : ℝ) (rdEmbedL2 r (X p.1.1 p.2)) (rdDirichletMode hr n)) :=
        (hdiff_meas.comp hpair).stronglyMeasurable
      have hscalar : StronglyMeasurable[(inferInstance : MeasurableSpace (Iic u)).prod (ℱ u)]
          (fun p : Iic u × Ω ↦
            Real.exp (-(rdDirichletEigenvalue hr n + 0) * ((t : ℝ) - (p.1.1 : ℝ)))) :=
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub (NNReal.continuous_coe.comp continuous_subtype_val))))
          |>.stronglyMeasurable).comp_measurable measurable_fst
      have hinner_clm : Continuous fun v : RDL2Space r ↦ innerSL ℝ v :=
        (innerSL ℝ : RDL2Space r →L[ℝ] (RDL2Space r →L[ℝ] ℝ)).continuous
      exact hscalar.smul (hinner_clm.comp_stronglyMeasurable hvec)
    refine hJ_block.congr_integrand_ae hΦ₂_prog hΦ₂_hs (Eventually.of_forall fun ω ↦ ?_)
    have hpos_ae : ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) t), 0 < s := by
      have h0 : volume ({(0 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
      rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
      refine measure_mono_null (fun s hs ↦ ?_) h0
      simp only [mem_ofPred_eq, not_imp, not_lt] at hs
      exact le_antisymm hs.2 hs.1.1
    filter_upwards [hpos_ae] with s hs
    have hs_nn : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.le
    have hs_pos : 0 < (s.toNNReal : ℝ) := by rw [hs_nn]; exact hs
    have hcoeff : rdDirichletEigenvalue hr n = dirichletEigenvalue k₀ :=
      rdDirichletEigenvalue_apply hr n
    change (Real.exp (-(dirichletEigenvalue k₀ + 0) * ((t : ℝ) - (s.toNNReal : ℝ))) •
        innerSL ℝ (rdSineCouplingVec (G_proc s.toNNReal ω) i₀ k₀)).comp (rdBlockProj hr i₀) =
      Real.exp (-(rdDirichletEigenvalue hr n + 0) * ((t : ℝ) - (s.toNNReal : ℝ))) •
        innerSL ℝ (rdL2Diff g (s.toNNReal : ℝ) (rdEmbedL2 r (X s.toNNReal ω))
          (rdDirichletMode hr n))
    rw [hcoeff]
    have hlin_basis : ∀ m : ℕ,
        ((innerSL ℝ (rdSineCouplingVec (G_proc s.toNNReal ω) i₀ k₀)).comp
          (rdBlockProj hr i₀)) (b m) =
        innerSL ℝ (rdL2Diff g (s.toNNReal : ℝ) (rdEmbedL2 r (X s.toNNReal ω))
          (rdDirichletMode hr n)) (b m) := fun m ↦ by
      rw [ContinuousLinearMap.comp_apply, rdBlockProj_apply_basis, innerSL_apply_apply,
        innerSL_apply_apply, rdDirichletBasis_apply, inner_rdEmbedL2_rdDirichletMode]
      have hae_diff := rdL2Diff_ae_eq hdisp hs_pos (rdEmbedL2 r (X s.toNNReal ω))
        (rdDirichletMode hr n)
      have hae_X := rdEmbedL2_ae_eq r (X s.toNNReal ω)
      have hint_eq : (∫ ξ in Ioo (0 : ℝ) 1,
          ((rdL2Diff g (s.toNNReal : ℝ) (rdEmbedL2 r (X s.toNNReal ω))
              (rdDirichletMode hr n) : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp (rdIdxEquiv hr m).1 *
            dirichletSineMode (rdIdxEquiv hr m).2 (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)) =
          if (rdIdxEquiv hr m).1 = i₀ then
            ∫ ξ in Ioo (0 : ℝ) 1,
              (G_proc s.toNNReal ω).ofLp i₀ (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
                dirichletSineMode k₀ (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
                dirichletSineMode (rdIdxEquiv hr m).2 (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)
          else 0 := by
        by_cases hm : (rdIdxEquiv hr m).1 = i₀
        · simp only [hm, ↓reduceIte]
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hae_diff,
            ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hae_X] with ξ h1 h2
          rw [h1, h2]
          change g i₀ (s.toNNReal : ℝ) (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)
              (WithLp.toLp 2 fun j : Fin r ↦
                (X s.toNNReal ω).ofLp j (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)) *
              (rdDirichletMode hr n).ofLp i₀
                (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
              dirichletSineMode (rdIdxEquiv hr m).2 (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) = _
          rw [rdDirichletMode_apply, hG_eq s.toNNReal ω i₀ _ hs_pos, rdNemytskiiEval_apply]
          simp only [↓reduceIte, i₀, k₀]
        · simp only [hm, ↓reduceIte]
          have h0 : (fun ξ : ℝ ↦
              ((rdL2Diff g (s.toNNReal : ℝ) (rdEmbedL2 r (X s.toNNReal ω))
                (rdDirichletMode hr n) : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp
                  (rdIdxEquiv hr m).1 *
                dirichletSineMode (rdIdxEquiv hr m).2 (Set.projIcc (0 : ℝ) 1 zero_le_one ξ))
              =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
            filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hae_diff]
              with ξ h1
            rw [h1]
            change g (rdIdxEquiv hr m).1 _ _ _ *
              ((rdDirichletMode hr n).ofLp (rdIdxEquiv hr m).1 _) * _ = 0
            rw [rdDirichletMode_apply]
            simp only [hm, ↓reduceIte, i₀, mul_zero, zero_mul]
          rw [integral_congr_ae h0]; simp
      rw [hint_eq]
      by_cases hm : (rdIdxEquiv hr m).1 = i₀
      · simp only [hm, ↓reduceIte]
        have hl_inner : ⟪rdSineCouplingVec (G_proc s.toNNReal ω) i₀ k₀,
            l2NatBasis (rdIdxEquiv hr m).2⟫_ℝ =
            (rdSineCouplingVec (G_proc s.toNNReal ω) i₀ k₀ : ℕ → ℝ) (rdIdxEquiv hr m).2 := by
          rw [real_inner_comm, ← l2NatBasis.repr_apply_apply]; rfl
        rw [hl_inner, rdSineCouplingVec_apply]
      · simp [hm]
    have hlin : ∀ v : RDL2Space r,
        ((innerSL ℝ (rdSineCouplingVec (G_proc s.toNNReal ω) i₀ k₀)).comp
          (rdBlockProj hr i₀)) v =
        innerSL ℝ (rdL2Diff g (s.toNNReal : ℝ) (rdEmbedL2 r (X s.toNNReal ω))
          (rdDirichletMode hr n)) v := fun v ↦ by
      let T₁ : RDL2Space r →L[ℝ] ℝ :=
        (innerSL ℝ (rdSineCouplingVec (G_proc s.toNNReal ω) i₀ k₀)).comp (rdBlockProj hr i₀)
      let T₂ : RDL2Space r →L[ℝ] ℝ :=
        innerSL ℝ (rdL2Diff g (s.toNNReal : ℝ) (rdEmbedL2 r (X s.toNNReal ω))
          (rdDirichletMode hr n))
      have h1 : HasSum (fun m ↦ (b.repr v m) • T₁ (b m)) (T₁ v) := by
        simpa only [Function.comp_def, map_smul] using (b.hasSum_repr v).map T₁ T₁.continuous
      have h2 : HasSum (fun m ↦ (b.repr v m) • T₂ (b m)) (T₂ v) := by
        simpa only [Function.comp_def, map_smul] using (b.hasSum_repr v).map T₂ T₂.continuous
      have h12 : (fun m ↦ (b.repr v m) • T₁ (b m)) = fun m ↦ (b.repr v m) • T₂ (b m) :=
        funext fun m ↦ congrArg ((b.repr v m) • ·) (hlin_basis m)
      rw [h12] at h1
      exact h1.unique h2
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply]
    exact congrArg (Real.exp (-(dirichletEigenvalue k₀ + 0) * ((t : ℝ) - (s.toNNReal : ℝ))) • ·)
      (hlin v)
  · -- Match inner product ⟪rdEmbedL2 r (Γ t ω), b n⟫_ℝ with J t ω
    filter_upwards [hae_J] with ω hω
    rw [rdDirichletBasis_apply, inner_rdEmbedL2_rdDirichletMode]
    refine (integral_congr_ae ?_).trans hω
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (rdEmbedL2_ae_eq r (Γ t ω))] with ξ hξ
    rw [hξ]

end CylindricalBlockTransport

end PaperLib.ProbabilityTheory

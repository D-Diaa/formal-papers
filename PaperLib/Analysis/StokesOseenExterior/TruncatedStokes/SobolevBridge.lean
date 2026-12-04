module

public import PaperLib.Analysis.StokesOseenExterior.ResolventSpaces
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.DomainBridge
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Sobolev Bridge on Bounded and Truncated Domains

This module bridges the project's multi-index weak derivative and zero Dirichlet trace predicates
(`HasMultiIndexWeakDeriv`, `HasWeakGradScalarOn`, `HasWeakSpatialGradVec`,
`HasWeakSpatialHessVec`, `HasZeroDirichletTraceOn`) with `TauCeti.W1p` and `TauCeti.W1p0`, and
establishes smooth-cutoff stability, Poincaré inequality, and exponent monotonicity for zero
Dirichlet traces on bounded domains.
-/

public section

noncomputable section

namespace TauCeti.PDE

open _root_.MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Topology InnerProductSpace

/-! ### Helper Bounds for $L^q$ Norms and Weak Derivatives -/

section WeakDerivBridge

private lemma fact_one_le_ofReal {q : ℝ} (hq : 1 ≤ q) : Fact (1 ≤ ENNReal.ofReal q) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq⟩

private lemma lpNorm_congr_ae {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    {p : ℝ≥0∞} {f g : Euclid3 → E} (h : f =ᵐ[μ] g) :
    lpNorm f p μ = lpNorm g p μ := by
  rw [lpNorm, lpNorm, eLpNorm_congr_ae h]

private lemma lpNorm_norm_eq {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    {p : ℝ≥0∞} {f : Euclid3 → E} (hf : AEStronglyMeasurable f μ) :
    lpNorm (fun x ↦ ‖f x‖) p μ = lpNorm f p μ := by
  rw [lpNorm, lpNorm, eLpNorm_norm f hf]

private lemma lpNorm_add_le_of_memLp {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : Euclid3 → E} (hf : MemLp f p μ) (hg : MemLp g p μ) :
    lpNorm (f + g) p μ ≤ lpNorm f p μ + lpNorm g p μ := by
  rw [lpNorm, lpNorm, lpNorm, ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hp)

private lemma lpNorm_const_smul_eq {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {μ : Measure Euclid3} {p : ℝ≥0∞} (c : 𝕜) (f : Euclid3 → E) :
    lpNorm (fun x ↦ c • f x) p μ = ‖c‖ * lpNorm f p μ := by
  rw [lpNorm, lpNorm, show (fun x ↦ c • f x) = c • f from rfl, eLpNorm_const_smul,
    ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg c)]

private lemma lpNorm_mono_of_ae_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure Euclid3} {p : ℝ≥0∞} {f : Euclid3 → E} {g : Euclid3 → F}
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g p μ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) :
    lpNorm f p μ ≤ lpNorm g p μ :=
  ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hf h)

private lemma piLp_norm_le_sum {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    (v : EuclideanSpace 𝕜 ι) : ‖v‖ ≤ ∑ i : ι, ‖v i‖ := by
  have hsq : ∀ s : Finset ι, ∑ i ∈ s, ‖v i‖ ^ 2 ≤ (∑ i ∈ s, ‖v i‖) ^ 2 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, add_sq]
      have hcross : 0 ≤ 2 * ‖v a‖ * ∑ i ∈ s, ‖v i‖ :=
        mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      linarith
  rw [← sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    EuclideanSpace.norm_sq_eq]
  exact hsq Finset.univ

private lemma aestronglyMeasurable_piLp {ι : Type*} [Finite ι] {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure Euclid3} {f : Euclid3 → EuclideanSpace 𝕜 ι}
    (h : ∀ i : ι, AEStronglyMeasurable (fun x ↦ f x i) μ) :
    AEStronglyMeasurable f μ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hsum : ∀ s : Finset ι,
      AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, f x i • PiLp.single 2 i (1 : 𝕜)) μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [aestronglyMeasurable_const]
    | insert a s ha ih =>
      rw [show (fun x ↦ ∑ i ∈ insert a s, f x i • PiLp.single 2 i (1 : 𝕜)) =
        (fun x ↦ f x a • PiLp.single 2 a (1 : 𝕜)) +
        (fun x ↦ ∑ i ∈ s, f x i • PiLp.single 2 i (1 : 𝕜)) by
          ext x; simp [Finset.sum_insert ha]]
      exact ((h a).smul_const _).add ih
  have heq : f = fun x ↦ ∑ i : ι, f x i • PiLp.single 2 i (1 : 𝕜) := by
    ext x j; simp [Pi.single_apply]
  rw [heq]
  exact hsum Finset.univ

private lemma memLp_re_im_iff {μ : Measure Euclid3} {p : ℝ≥0∞} {f : Euclid3 → ℂ} :
    MemLp f p μ ↔
      MemLp (fun x ↦ (f x).re) p μ ∧ MemLp (fun x ↦ (f x).im) p μ := by
  constructor
  · intro hf
    exact ⟨Complex.reCLM.comp_memLp' hf, Complex.imCLM.comp_memLp' hf⟩
  · rintro ⟨hr, hi⟩
    have heq : f = fun x ↦ ((f x).re : ℂ) + Complex.I • ((f x).im : ℂ) := by
      ext x; rw [smul_eq_mul, mul_comm]; exact (Complex.re_add_im (f x)).symm
    rw [heq]
    exact (Complex.ofRealCLM.comp_memLp' hr).add
      ((Complex.ofRealCLM.comp_memLp' hi).const_smul Complex.I)

private lemma lpNorm_complex_le_re_add_im {μ : Measure Euclid3} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : Euclid3 → ℂ} (hf : MemLp f p μ) :
    lpNorm f p μ ≤ lpNorm (fun x ↦ (f x).re) p μ + lpNorm (fun x ↦ (f x).im) p μ := by
  have ⟨hr, hi⟩ := memLp_re_im_iff.mp hf
  have h1 : MemLp (fun x ↦ ((f x).re : ℂ)) p μ := Complex.ofRealCLM.comp_memLp' hr
  have h2i : MemLp (fun x ↦ ((f x).im : ℂ)) p μ := Complex.ofRealCLM.comp_memLp' hi
  have h2 : MemLp (fun x ↦ Complex.I • ((f x).im : ℂ)) p μ := h2i.const_smul Complex.I
  have heq : f = (fun x ↦ ((f x).re : ℂ)) + (fun x ↦ Complex.I • ((f x).im : ℂ)) := by
    ext x; rw [Pi.add_apply, smul_eq_mul, mul_comm]; exact (Complex.re_add_im (f x)).symm
  conv_lhs => rw [heq]
  refine (lpNorm_add_le_of_memLp hp h1 h2).trans ?_
  have hn1 : lpNorm (fun x ↦ ((f x).re : ℂ)) p μ = lpNorm (fun x ↦ (f x).re) p μ := by
    rw [← lpNorm_norm_eq h1.aestronglyMeasurable, ← lpNorm_norm_eq hr.aestronglyMeasurable]
    congr 1; ext x; simp
  have hn2 : lpNorm (fun x ↦ Complex.I • ((f x).im : ℂ)) p μ =
      lpNorm (fun x ↦ (f x).im) p μ := by
    rw [lpNorm_const_smul_eq, Complex.norm_I, one_mul, ← lpNorm_norm_eq h2i.aestronglyMeasurable,
      ← lpNorm_norm_eq hi.aestronglyMeasurable]
    congr 1; ext x; simp
  rw [hn1, hn2]

private lemma memLp_piLp_apply {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure Euclid3} {p : ℝ≥0∞} {f : Euclid3 → EuclideanSpace 𝕜 ι}
    (hf : MemLp f p μ) (i : ι) :
    MemLp (fun x ↦ f x i) p μ :=
  hf.norm.mono' ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ PiLp.norm_apply_le (f x) i)

private lemma memLp_piLp_iff {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure Euclid3} {p : ℝ≥0∞} {f : Euclid3 → EuclideanSpace 𝕜 ι} :
    MemLp f p μ ↔ ∀ i : ι, MemLp (fun x ↦ f x i) p μ := by
  constructor
  · intro hf i
    exact memLp_piLp_apply hf i
  · intro h
    classical
    have hsum : ∀ s : Finset ι,
        MemLp (fun x ↦ ∑ i ∈ s, f x i • (PiLp.single 2 i (1 : 𝕜) : EuclideanSpace 𝕜 ι)) p μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        let e : EuclideanSpace 𝕜 ι := PiLp.single 2 a (1 : 𝕜)
        have hterm : MemLp (fun x ↦ f x a • e) p μ :=
          ((h a).norm.const_smul ‖e‖).mono'
            ((h a).aestronglyMeasurable.smul_const e) (Eventually.of_forall fun x ↦ by
              rw [norm_smul, Pi.smul_apply, smul_eq_mul, mul_comm])
        rw [show (fun x ↦ ∑ i ∈ insert a s,
              f x i • (PiLp.single 2 i (1 : 𝕜) : EuclideanSpace 𝕜 ι)) =
          (fun x ↦ f x a • e) +
          (fun x ↦ ∑ i ∈ s, f x i • (PiLp.single 2 i (1 : 𝕜) : EuclideanSpace 𝕜 ι)) by
            ext x; simp [Finset.sum_insert ha, e]]
        exact hterm.add ih
    have heq : f = fun x ↦ ∑ i : ι, f x i • (PiLp.single 2 i (1 : 𝕜) : EuclideanSpace 𝕜 ι) := by
      ext x j; simp [Pi.single_apply]
    rw [heq]
    exact hsum Finset.univ

private lemma lpNorm_piLp_le_sum {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure Euclid3} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Euclid3 → EuclideanSpace 𝕜 ι}
    (hf : MemLp f p μ) :
    lpNorm f p μ ≤ ∑ i : ι, lpNorm (fun x ↦ f x i) p μ := by
  have hcomp := memLp_piLp_iff.mp hf
  have hle : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖∑ i : ι, ‖f x i‖‖ := Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact piLp_norm_le_sum (f x)
  have hsum_mem : MemLp (fun x ↦ ∑ i : ι, ‖f x i‖) p μ := by
    classical
    have hs : ∀ s : Finset ι, MemLp (fun x ↦ ∑ i ∈ s, ‖f x i‖) p μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [show (fun x ↦ ∑ i ∈ insert a s, ‖f x i‖) =
          (fun x ↦ ‖f x a‖) + (fun x ↦ ∑ i ∈ s, ‖f x i‖) by
            ext x; simp [Finset.sum_insert ha]]
        exact (hcomp a).norm.add ih
    exact hs Finset.univ
  refine (lpNorm_mono_of_ae_le hf.aestronglyMeasurable hsum_mem hle).trans ?_
  rw [lpNorm]
  have heq : (fun x ↦ ∑ i : ι, ‖f x i‖) = ∑ i : ι, (fun x ↦ ‖f x i‖) := by ext x; simp
  rw [heq]
  have htri := eLpNorm_sum_le (μ := μ) (s := Finset.univ) (f := fun i x ↦ ‖f x i‖) hp
  have hfin : ∑ i : ι, eLpNorm (fun x ↦ ‖f x i‖) p μ ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ (hcomp i).norm.eLpNorm_ne_top
  refine (ENNReal.toReal_mono hfin htri).trans_eq ?_
  rw [ENNReal.toReal_sum fun i _ ↦ (hcomp i).norm.eLpNorm_ne_top]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [lpNorm, eLpNorm_norm _ (hcomp i).aestronglyMeasurable]

private lemma lpNorm_piLp_apply_le {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure Euclid3} {p : ℝ≥0∞} {f : Euclid3 → EuclideanSpace 𝕜 ι}
    (hf : MemLp f p μ) (i : ι) :
    lpNorm (fun x ↦ f x i) p μ ≤ lpNorm f p μ :=
  lpNorm_mono_of_ae_le (memLp_piLp_apply hf i).aestronglyMeasurable hf
    (Eventually.of_forall fun x ↦ PiLp.norm_apply_le (f x) i)

/-- Equivalence between entrywise `HasMultiIndexWeakDeriv` and `TauCeti.HasWeakFDerivOn` on an
open subset $U \subseteq \mathbb{R}^3$. -/
theorem hasWeakFDerivOn_iff_hasMultiIndexWeakDeriv (U : Opens Euclid3)
    {u : Euclid3 → ℝ} {g : Euclid3 → Euclid3} :
    (∀ k : Fin 3, HasMultiIndexWeakDeriv (U : Set Euclid3) (unitMultiIndex k) u (fun x ↦ g x k)) ↔
      TauCeti.HasWeakFDerivOn volume U u (fun x ↦ innerSL ℝ (g x)) := by
  have hline (φ : 𝓓(U, ℝ)) (k : Fin 3) (x : Euclid3) :
      lineDeriv ℝ (φ : Euclid3 → ℝ) x (EuclideanSpace.single k 1) =
        multiIndexPartialDeriv (unitMultiIndex k) (φ : Euclid3 → ℝ) x := by
    have hdiff : DifferentiableAt ℝ (φ : Euclid3 → ℝ) x :=
      (φ.contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable one_ne_zero x
    rw [hdiff.lineDeriv_eq_fderiv, multiIndexPartialDeriv_unitMultiIndex, partialDerivReal_apply]
  have hset_eq {S : Set Euclid3} {h : Euclid3 → ℝ} {ψ : Euclid3 → ℝ}
      (hsupp : tsupport ψ ⊆ S) :
      (∫ x, ψ x * h x) = ∫ x in S, h x * ψ x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport (f := ψ) fun hm ↦ hx (hsupp hm)]]
    congr 1; ext x; ring
  constructor
  · intro h
    have hu_loc : LocallyIntegrableOn u U volume := (h 0).1
    refine (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.hasWeakFDerivOn_of_forall hu_loc fun k ↦ ?_
    have hk := h k
    have hsingle : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis k = EuclideanSpace.single k 1 := by
      simp [EuclideanSpace.basisFun_apply]
    rw [hsingle]
    have hinner : (fun x ↦ (innerSL ℝ (g x)) (EuclideanSpace.single k 1)) = fun x ↦ g x k := by
      ext x
      simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
    rw [hinner, TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, hk.1, hk.2.1, fun φ ↦ ?_⟩
    have hφ : IsSmoothCompactSupportedOn (U : Set Euclid3) (φ : Euclid3 → ℝ) :=
      ⟨φ.hasCompactSupport, φ.contDiff, φ.tsupport_subset⟩
    have hφk := hφ.multiIndexPartialDeriv (unitMultiIndex k)
    simp only [smul_eq_mul, hline φ k]
    rw [hset_eq hφk.2.2, hset_eq φ.tsupport_subset, hk.2.2 φ hφ]
    simp [multiIndexAbs_unitMultiIndex]
  · intro h k
    have hk := TauCeti.hasWeakFDerivOn_iff.mp h (EuclideanSpace.single k 1)
    have hinner : (fun x ↦ (innerSL ℝ (g x)) (EuclideanSpace.single k 1)) = fun x ↦ g x k := by
      ext x
      simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
    rw [hinner] at hk
    refine ⟨hk.locallyIntegrableOn, hk.locallyIntegrableOn_deriv, fun φ hφ ↦ ?_⟩
    let ψ : 𝓓(U, ℝ) := ⟨φ, hφ.2.1, hφ.1, hφ.2.2⟩
    have hψk := hφ.multiIndexPartialDeriv (unitMultiIndex k)
    have heq := hk.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    simp only [smul_eq_mul, hline ψ k] at heq
    change (∫ x, multiIndexPartialDeriv (unitMultiIndex k) φ x * u x) =
      -∫ x, φ x * g x k at heq
    rw [hset_eq hψk.2.2, hset_eq hφ.2.2] at heq
    simpa [multiIndexAbs_unitMultiIndex] using heq

/-- Construct an element of `TauCeti.W1p volume U p` from a real function and its entrywise weak
gradient in $L^p(U)$. -/
theorem ts_exists_w1p_of_hasMultiIdxWD (U : Opens Euclid3) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : Euclid3 → ℝ} {g : Euclid3 → Euclid3}
    (hu : MemLp u p (volume.restrict (U : Set Euclid3)))
    (hg : MemLp g p (volume.restrict (U : Set Euclid3)))
    (hweak : ∀ k : Fin 3, HasMultiIndexWeakDeriv (U : Set Euclid3) (unitMultiIndex k) u
      (fun x ↦ g x k)) :
    ∃ w : TauCeti.W1p volume U p,
      TauCeti.W1p.value w =ᵐ[volume.restrict (U : Set Euclid3)] u ∧
      TauCeti.W1p.gradient w =ᵐ[volume.restrict (U : Set Euclid3)] g := by
  have hfd := (hasWeakFDerivOn_iff_hasMultiIndexWeakDeriv U).mp hweak
  have hfd' : TauCeti.HasWeakFDerivOn volume U (hu.toLp u)
      (fun x ↦ innerSL ℝ (hg.toLp g x)) := by
    refine (hfd.congr_ae hu.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
  exact ⟨TauCeti.W1p.mk (hu.toLp u) (hg.toLp g) hfd',
    by rw [TauCeti.W1p.value_mk]; exact hu.coeFn_toLp,
    by rw [TauCeti.W1p.gradient_mk]; exact hg.coeFn_toLp⟩

/-- Transport `TauCeti.HasWeakFDerivOn` along the linear isometry equivalence `tsEuc3ToProd`. -/
theorem hasWeakFDerivOn_comp_euclid3ToProd_symm (U : Opens Euclid3)
    {u : Euclid3 → ℝ} {g : Euclid3 → Euclid3}
    (h : TauCeti.HasWeakFDerivOn volume U u (fun x ↦ innerSL ℝ (g x))) :
    let U_prod : Opens (WithLp 2 (ℝ × Euc2)) :=
      ⟨tsEuc3ToProd '' (U : Set Euclid3),
        tsEuc3ToProd.toHomeomorph.isOpenMap _ U.isOpen⟩
    TauCeti.HasWeakFDerivOn volume U_prod (u ∘ tsEuc3ToProd.symm)
      (fun y ↦ innerSL ℝ (tsEuc3ToProd (g (tsEuc3ToProd.symm y)))) := by
  intro U_prod
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro v
  have hpre : tsEuc3ToProd.symm ⁻¹' (U : Set Euclid3) =
      (U_prod : Set (WithLp 2 (ℝ × Euc2))) := by
    ext y
    constructor
    · intro hy; exact ⟨tsEuc3ToProd.symm y, hy, tsEuc3ToProd.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩; simpa using hx
  have hloc_u : LocallyIntegrableOn (u ∘ tsEuc3ToProd.symm) U_prod volume := by
    intro y hy
    have hmem : tsEuc3ToProd.symm y ∈ (U : Set Euclid3) := by
      rwa [← Set.mem_preimage, hpre]
    obtain ⟨s, hs, hint⟩ := h.locallyIntegrableOn (tsEuc3ToProd.symm y) hmem
    refine ⟨tsEuc3ToProd.symm ⁻¹' s, ?_, ?_⟩
    · rw [U_prod.isOpen.nhdsWithin_eq hy]
      exact tsEuc3ToProd.symm.continuous.continuousAt.preimage_mem_nhds
        (by rwa [U.isOpen.nhdsWithin_eq hmem] at hs)
    · exact (measurePreserving_euclid3ToProd_symm.integrableOn_comp_preimage
        tsEuc3ToProd.symm.toHomeomorph.measurableEmbedding).mpr hint
  have hinner_eq : (fun y ↦ (innerSL ℝ (tsEuc3ToProd (g (tsEuc3ToProd.symm y)))) v) =
      (fun x ↦ (innerSL ℝ (g x)) (tsEuc3ToProd.symm v)) ∘ tsEuc3ToProd.symm := by
    ext y
    simp only [Function.comp_apply, innerSL_apply_apply]
    conv_lhs => rw [← tsEuc3ToProd.apply_symm_apply v]
    exact tsEuc3ToProd.inner_map_map (g (tsEuc3ToProd.symm y)) (tsEuc3ToProd.symm v)
  have hv := TauCeti.hasWeakFDerivOn_iff.mp h (tsEuc3ToProd.symm v)
  have hloc_g : LocallyIntegrableOn
      (fun y ↦ (innerSL ℝ (tsEuc3ToProd (g (tsEuc3ToProd.symm y)))) v) U_prod volume := by
    rw [hinner_eq]
    intro y hy
    have hmem : tsEuc3ToProd.symm y ∈ (U : Set Euclid3) := by
      rwa [← Set.mem_preimage, hpre]
    obtain ⟨s, hs, hint⟩ := hv.locallyIntegrableOn_deriv (tsEuc3ToProd.symm y) hmem
    refine ⟨tsEuc3ToProd.symm ⁻¹' s, ?_, ?_⟩
    · rw [U_prod.isOpen.nhdsWithin_eq hy]
      exact tsEuc3ToProd.symm.continuous.continuousAt.preimage_mem_nhds
        (by rwa [U.isOpen.nhdsWithin_eq hmem] at hs)
    · exact (measurePreserving_euclid3ToProd_symm.integrableOn_comp_preimage
        tsEuc3ToProd.symm.toHomeomorph.measurableEmbedding).mpr hint
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, hloc_u, hloc_g, fun φ ↦ ?_⟩
  have hψ_cd : ContDiff ℝ ∞ ((φ : WithLp 2 (ℝ × Euc2) → ℝ) ∘ tsEuc3ToProd) :=
    φ.contDiff.comp tsEuc3ToProd.contDiff
  have hψ_cs : HasCompactSupport ((φ : WithLp 2 (ℝ × Euc2) → ℝ) ∘ tsEuc3ToProd) :=
    φ.hasCompactSupport.comp_homeomorph tsEuc3ToProd.toHomeomorph
  have hψ_sub : tsupport ((φ : WithLp 2 (ℝ × Euc2) → ℝ) ∘ tsEuc3ToProd) ⊆
      (U : Set Euclid3) := by
    change tsupport ((φ : WithLp 2 (ℝ × Euc2) → ℝ) ∘ tsEuc3ToProd.toHomeomorph) ⊆
      (U : Set Euclid3)
    rw [tsupport_comp_eq_preimage _ tsEuc3ToProd.toHomeomorph]
    intro x hx
    obtain ⟨z, hz, hzx⟩ := φ.tsupport_subset hx
    simpa [tsEuc3ToProd.injective hzx] using hz
  let ψ : 𝓓(U, ℝ) := ⟨(φ : WithLp 2 (ℝ × Euc2) → ℝ) ∘ tsEuc3ToProd, hψ_cd, hψ_cs, hψ_sub⟩
  have hline : ∀ y : WithLp 2 (ℝ × Euc2),
      lineDeriv ℝ (φ : WithLp 2 (ℝ × Euc2) → ℝ) y v =
        lineDeriv ℝ (ψ : Euclid3 → ℝ) (tsEuc3ToProd.symm y) (tsEuc3ToProd.symm v) := by
    intro y
    have h1 := (φ.contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable
      one_ne_zero y
    have h2 := (ψ.contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable
      one_ne_zero (tsEuc3ToProd.symm y)
    rw [h1.lineDeriv_eq_fderiv, h2.lineDeriv_eq_fderiv]
    have h1' : HasFDerivAt (φ : WithLp 2 (ℝ × Euc2) → ℝ)
        (fderiv ℝ (φ : WithLp 2 (ℝ × Euc2) → ℝ) y)
        (tsEuc3ToProd (tsEuc3ToProd.symm y)) := by
      rw [tsEuc3ToProd.apply_symm_apply]
      exact h1.hasFDerivAt
    have hcomp := (h1'.comp (tsEuc3ToProd.symm y)
      (tsEuc3ToProd.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
        (x := tsEuc3ToProd.symm y))).fderiv
    have heq_f : (ψ : Euclid3 → ℝ) = (φ : WithLp 2 (ℝ × Euc2) → ℝ) ∘ tsEuc3ToProd := rfl
    rw [heq_f, show fderiv ℝ ((φ : WithLp 2 (ℝ × Euc2) → ℝ) ∘ tsEuc3ToProd)
        (tsEuc3ToProd.symm y) =
      (fderiv ℝ (φ : WithLp 2 (ℝ × Euc2) → ℝ) y).comp
        tsEuc3ToProd.toContinuousLinearEquiv.toContinuousLinearMap from hcomp]
    rw [ContinuousLinearMap.comp_apply]
    change (fderiv ℝ (φ : WithLp 2 (ℝ × Euc2) → ℝ) y) v =
      (fderiv ℝ (φ : WithLp 2 (ℝ × Euc2) → ℝ) y) (tsEuc3ToProd (tsEuc3ToProd.symm v))
    rw [tsEuc3ToProd.apply_symm_apply]
  have hL : (∫ y, lineDeriv ℝ (φ : WithLp 2 (ℝ × Euc2) → ℝ) y v •
        (u ∘ tsEuc3ToProd.symm) y) =
      ∫ x, lineDeriv ℝ (ψ : Euclid3 → ℝ) x (tsEuc3ToProd.symm v) • u x := by
    have hcongr : (fun y ↦ lineDeriv ℝ (φ : WithLp 2 (ℝ × Euc2) → ℝ) y v •
          (u ∘ tsEuc3ToProd.symm) y) =
        fun y ↦ (fun x ↦ lineDeriv ℝ (ψ : Euclid3 → ℝ) x (tsEuc3ToProd.symm v) • u x)
          (tsEuc3ToProd.symm y) := by
      ext y; exact congrArg (· • u (tsEuc3ToProd.symm y)) (hline y)
    rw [hcongr]
    exact measurePreserving_euclid3ToProd_symm.integral_comp
      tsEuc3ToProd.symm.toHomeomorph.measurableEmbedding
      (fun x ↦ lineDeriv ℝ (ψ : Euclid3 → ℝ) x (tsEuc3ToProd.symm v) • u x)
  have hR : (∫ y, (φ : WithLp 2 (ℝ × Euc2) → ℝ) y •
        (innerSL ℝ (tsEuc3ToProd (g (tsEuc3ToProd.symm y)))) v) =
      ∫ x, (ψ : Euclid3 → ℝ) x • (innerSL ℝ (g x)) (tsEuc3ToProd.symm v) := by
    have hcongr : (fun y ↦ (φ : WithLp 2 (ℝ × Euc2) → ℝ) y •
          (innerSL ℝ (tsEuc3ToProd (g (tsEuc3ToProd.symm y)))) v) =
        fun y ↦ (fun x ↦ (ψ : Euclid3 → ℝ) x • (innerSL ℝ (g x)) (tsEuc3ToProd.symm v))
          (tsEuc3ToProd.symm y) := by
      ext y
      simp only [ψ, innerSL_apply_apply, smul_eq_mul]
      change (φ : WithLp 2 (ℝ × Euc2) → ℝ) y *
          ⟪tsEuc3ToProd (g (tsEuc3ToProd.symm y)), v⟫_ℝ =
        (φ : WithLp 2 (ℝ × Euc2) → ℝ) (tsEuc3ToProd (tsEuc3ToProd.symm y)) *
          ⟪g (tsEuc3ToProd.symm y), tsEuc3ToProd.symm v⟫_ℝ
      rw [tsEuc3ToProd.apply_symm_apply y]
      congr 1
      conv_lhs => rw [← tsEuc3ToProd.apply_symm_apply v]
      exact tsEuc3ToProd.inner_map_map (g (tsEuc3ToProd.symm y)) (tsEuc3ToProd.symm v)
    rw [hcongr]
    exact measurePreserving_euclid3ToProd_symm.integral_comp
      tsEuc3ToProd.symm.toHomeomorph.measurableEmbedding
      (fun x ↦ (ψ : Euclid3 → ℝ) x • (innerSL ℝ (g x)) (tsEuc3ToProd.symm v))
  rw [hL, hR]
  exact hv.integral_lineDeriv_smul_eq_neg_integral_smul ψ

/-- Transport a `W1p` element from an open subset $U \subseteq \mathbb{R}^3$ to
$U_{\mathrm{prod}} = \mathrm{tsEuc3ToProd}'' U \subseteq \mathbb{R} \times \mathbb{R}^2$
preserving both value and gradient $L^p$ norms. -/
theorem exists_w1p_prod_of_hasMultiIndexWeakDeriv (U : Opens Euclid3) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : Euclid3 → ℝ} {g : Euclid3 → Euclid3}
    (hu : MemLp u p (volume.restrict (U : Set Euclid3)))
    (hg : MemLp g p (volume.restrict (U : Set Euclid3)))
    (hweak : ∀ k : Fin 3, HasMultiIndexWeakDeriv (U : Set Euclid3) (unitMultiIndex k) u
      (fun x ↦ g x k)) :
    let U_prod : Opens (WithLp 2 (ℝ × Euc2)) :=
      ⟨tsEuc3ToProd '' (U : Set Euclid3), tsEuc3ToProd.toHomeomorph.isOpenMap _ U.isOpen⟩
    ∃ w : TauCeti.W1p volume U_prod p,
      TauCeti.W1p.value w =ᵐ[volume.restrict (U_prod : Set (WithLp 2 (ℝ × Euc2)))]
        (u ∘ tsEuc3ToProd.symm) ∧
      TauCeti.W1p.gradient w =ᵐ[volume.restrict (U_prod : Set (WithLp 2 (ℝ × Euc2)))]
        (fun y ↦ tsEuc3ToProd (g (tsEuc3ToProd.symm y))) ∧
      ‖TauCeti.W1p.value w‖ = lpNorm u p (volume.restrict (U : Set Euclid3)) ∧
      ‖TauCeti.W1p.gradient w‖ = lpNorm g p (volume.restrict (U : Set Euclid3)) := by
  intro U_prod
  have hmp_res : MeasurePreserving tsEuc3ToProd.symm
      (volume.restrict (U_prod : Set (WithLp 2 (ℝ × Euc2))))
      (volume.restrict (U : Set Euclid3)) := by
    have hpre : tsEuc3ToProd.symm ⁻¹' (U : Set Euclid3) =
        (U_prod : Set (WithLp 2 (ℝ × Euc2))) := by
      ext y
      constructor
      · intro hy; exact ⟨tsEuc3ToProd.symm y, hy, tsEuc3ToProd.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
    rw [← hpre]
    exact measurePreserving_euclid3ToProd_symm.restrict_preimage U.isOpen.measurableSet
  have hu' : MemLp (u ∘ tsEuc3ToProd.symm) p
      (volume.restrict (U_prod : Set (WithLp 2 (ℝ × Euc2)))) :=
    hu.comp_measurePreserving hmp_res
  have hg' : MemLp (fun y ↦ tsEuc3ToProd (g (tsEuc3ToProd.symm y))) p
      (volume.restrict (U_prod : Set (WithLp 2 (ℝ × Euc2)))) :=
    tsEuc3ToProd.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      (hg.comp_measurePreserving hmp_res)
  have hfd := hasWeakFDerivOn_comp_euclid3ToProd_symm U
    ((hasWeakFDerivOn_iff_hasMultiIndexWeakDeriv U).mp hweak)
  have hfd' : TauCeti.HasWeakFDerivOn volume U_prod (hu'.toLp (u ∘ tsEuc3ToProd.symm))
      (fun y ↦ innerSL ℝ (hg'.toLp (fun y ↦ tsEuc3ToProd (g (tsEuc3ToProd.symm y))) y)) := by
    refine (hfd.congr_ae hu'.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg'.coeFn_toLp] with y hy
    rw [hy]
  refine ⟨TauCeti.W1p.mk (hu'.toLp _) (hg'.toLp _) hfd',
    by rw [TauCeti.W1p.value_mk]; exact hu'.coeFn_toLp,
    by rw [TauCeti.W1p.gradient_mk]; exact hg'.coeFn_toLp, ?_, ?_⟩
  · rw [TauCeti.W1p.value_mk, Lp.norm_def, lpNorm, eLpNorm_congr_ae hu'.coeFn_toLp,
      eLpNorm_comp_measurePreserving hu.aestronglyMeasurable hmp_res]
  · rw [TauCeti.W1p.gradient_mk, Lp.norm_def, lpNorm, eLpNorm_congr_ae hg'.coeFn_toLp]
    have hnorm : eLpNorm (fun y ↦ tsEuc3ToProd (g (tsEuc3ToProd.symm y))) p
        (volume.restrict (U_prod : Set (WithLp 2 (ℝ × Euc2)))) =
        eLpNorm (g ∘ tsEuc3ToProd.symm) p
        (volume.restrict (U_prod : Set (WithLp 2 (ℝ × Euc2)))) := by
      rw [← eLpNorm_norm _ hg'.aestronglyMeasurable,
        ← eLpNorm_norm _ (hg.comp_measurePreserving hmp_res).aestronglyMeasurable]
      congr 1; ext y; simp
    rw [hnorm, eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hmp_res]

end WeakDerivBridge

/-! ### Zero Dirichlet Trace and `TauCeti.W1p0` on Bounded Domains -/

section ZeroTraceBridge

/-- On a bounded open set $D \subseteq B(0, R)$, `HasZeroDirichletTraceOn D q u Du` yields a
sequence of test fields $\Phi_n \in C_c^\infty(D; \mathbb{C}^3)$ converging to $(u, Du)$ in
$W^{1,q}(D)$. -/
theorem hasZeroDirichletTraceOn_approx_on_bounded {D : Set Euclid3} {R q : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hD_sub : D ⊆ ball 0 R)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (htrace : HasZeroDirichletTraceOn D q u Du) :
    MemLp u (ENNReal.ofReal q) (volume.restrict D) ∧
    MemLp Du (ENNReal.ofReal q) (volume.restrict D) ∧
    ∃ Φseq : ℕ → Euclid3 → Vec3C,
      (∀ n : ℕ, IsSmoothCompactVec3TestOn D (Φseq n)) ∧
      Tendsto (fun n : ℕ ↦ sobolevW1qNormOn q D
        (fun x ↦ u x - Φseq n x)
        (fun x ↦ Du x - classicalGradVec3C (Φseq n) x)) atTop (𝓝 0) := by
  have hR1 : 0 < R + 1 := by linarith
  have htrunc : truncatedDomain D (R + 1) = D := by
    rw [truncatedDomain_def, inter_eq_left]
    exact hD_sub.trans (ball_subset_ball (by linarith))
  obtain ⟨hu_m, hDu_m, happrox⟩ := htrace (R + 1) hR1
  rw [htrunc] at hu_m hDu_m
  let bump : ContDiffBump (0 : Euclid3) := ⟨R, R + 1 / 2, hR, by linarith⟩
  have hψ : IsSmoothCompactSupportedOn (ball 0 (R + 1)) (bump : Euclid3 → ℝ) :=
    ⟨bump.hasCompactSupport, bump.contDiff, by
      rw [bump.tsupport_eq]; exact closedBall_subset_ball (by dsimp [bump]; linarith)⟩
  obtain ⟨Φseq, hΦ, htend⟩ := happrox bump hψ
  rw [htrunc] at hΦ htend
  refine ⟨hu_m, hDu_m, Φseq, hΦ, htend.congr fun n ↦ ?_⟩
  have hbump_one : ∀ x ∈ D, bump x = 1 := fun x hx ↦
    bump.one_of_mem_closedBall (ball_subset_closedBall (hD_sub hx))
  have hbump_df : ∀ x ∈ D, ∀ k : Fin 3, partialDerivReal k (bump : Euclid3 → ℝ) x = 0 := by
    intro x hx k
    have hev : (bump : Euclid3 → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (hD_sub hx)] with y hy
      exact bump.one_of_mem_closedBall (ball_subset_closedBall hy)
    rw [partialDerivReal_apply, hev.fderiv_eq, fderiv_const_apply]; simp
  have h1 : (fun x ↦ (bump x : ℂ) • u x - Φseq n x) =ᵐ[volume.restrict D]
      fun x ↦ u x - Φseq n x :=
    (ae_restrict_iff' hD.measurableSet).mpr (Eventually.of_forall fun x hx ↦ by
      simp [hbump_one x hx])
  have h2 : (fun x ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
        u x p.1 * (partialDerivReal p.2 (bump : Euclid3 → ℝ) x : ℂ) +
          (bump x : ℂ) * Du x p - classicalGradVec3C (Φseq n) x p)) =ᵐ[volume.restrict D]
      fun x ↦ Du x - classicalGradVec3C (Φseq n) x :=
    (ae_restrict_iff' hD.measurableSet).mpr (Eventually.of_forall fun x hx ↦ by
      ext ⟨j, k⟩
      change u x j * (partialDerivReal k (bump : Euclid3 → ℝ) x : ℂ) +
        (bump x : ℂ) * Du x (j, k) - classicalGradVec3C (Φseq n) x (j, k) =
        Du x (j, k) - classicalGradVec3C (Φseq n) x (j, k)
      rw [hbump_one x hx, hbump_df x hx k]
      simp)
  rw [sobolevW1qNormOn_def, sobolevW1qNormOn_def, lpNorm_congr_ae h1, lpNorm_congr_ae h2]

private lemma tendsto_sobolevW1qNormOn_smul_smooth {D D' : Set Euclid3} {q M : ℝ}
    (hq : 1 ≤ q) (hsub : D' ⊆ D) (hM : 0 < M)
    {χ : Euclid3 → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_bd : ∀ᵐ x ∂volume.restrict D', |χ x| ≤ M)
    (hdχ_bd : ∀ k : Fin 3, ∀ᵐ x ∂volume.restrict D', |partialDerivReal k χ x| ≤ M)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict D))
    (hDu : MemLp Du (ENNReal.ofReal q) (volume.restrict D))
    {Φseq : ℕ → Euclid3 → Vec3C} (hΦ : ∀ n : ℕ, IsSmoothCompactVec3TestOn D (Φseq n))
    (htend : Tendsto (fun n : ℕ ↦ sobolevW1qNormOn q D
      (fun x ↦ u x - Φseq n x)
      (fun x ↦ Du x - classicalGradVec3C (Φseq n) x)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ sobolevW1qNormOn q D'
      (fun x ↦ (χ x : ℂ) • u x - (χ x : ℂ) • Φseq n x)
      (fun x ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
        u x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Du x p -
          classicalGradVec3C (fun y ↦ (χ y : ℂ) • Φseq n y) x p))) atTop (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := (fact_one_le_ofReal hq).out
  have hres : volume.restrict D' ≤ volume.restrict D := Measure.restrict_mono hsub le_rfl
  have hcd_pd (k : Fin 3) : ContDiff ℝ ∞ (partialDerivReal k χ) := by
    have hfd : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ χ x (EuclideanSpace.single k 1)) :=
      (hχ_cd.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const
    have hfun : partialDerivReal k χ = fun x ↦ fderiv ℝ χ x (EuclideanSpace.single k 1) := by
      ext x; exact partialDerivReal_apply k χ x
    rw [hfun]; exact hfd
  have hle : ∀ n : ℕ, sobolevW1qNormOn q D'
      (fun x ↦ (χ x : ℂ) • u x - (χ x : ℂ) • Φseq n x)
      (fun x ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
        u x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Du x p -
          classicalGradVec3C (fun y ↦ (χ y : ℂ) • Φseq n y) x p)) ≤
      (10 * M) * sobolevW1qNormOn q D
        (fun x ↦ u x - Φseq n x) (fun x ↦ Du x - classicalGradVec3C (Φseq n) x) := by
    intro n
    obtain ⟨hΦ_m, hdΦ_m, _⟩ := memLp_of_isSmoothCompactVec3TestOn_lp (hΦ n) (ENNReal.ofReal q)
      (U := D)
    have hdiff_u : MemLp (fun x ↦ u x - Φseq n x) (ENNReal.ofReal q) (volume.restrict D) :=
      hu.sub hΦ_m
    have hdiff_Du : MemLp (fun x ↦ Du x - classicalGradVec3C (Φseq n) x) (ENNReal.ofReal q)
        (volume.restrict D) := hDu.sub hdΦ_m
    have hprod_grad (x : Euclid3) (p : Fin 3 × Fin 3) :
        classicalGradVec3C (fun y ↦ (χ y : ℂ) • Φseq n y) x p =
          Φseq n x p.1 * (partialDerivReal p.2 χ x : ℂ) +
            (χ x : ℂ) * classicalGradVec3C (Φseq n) x p := by
      have hd (g : Euclid3 → ℝ) (hg : ContDiff ℝ ∞ g) :
          partialDerivReal p.2 (fun y ↦ χ y * g y) x =
            g x * partialDerivReal p.2 χ x + χ x * partialDerivReal p.2 g x := by
        rw [partialDerivReal_apply, partialDerivReal_apply, partialDerivReal_apply,
          fderiv_fun_mul (hχ_cd.differentiable (by simp) x) (hg.differentiable (by simp) x)]
        simp; ring
      simp only [classicalGradVec3C_apply,
        show (fun y ↦ (((χ y : ℂ) • Φseq n y) p.1).re) =
            fun y ↦ χ y * (Φseq n y p.1).re by ext; simp,
        show (fun y ↦ (((χ y : ℂ) • Φseq n y) p.1).im) =
            fun y ↦ χ y * (Φseq n y p.1).im by ext; simp,
        hd _ (hΦ n p.1).1.2.1, hd _ (hΦ n p.1).2.2.1]
      rw [← Complex.re_add_im (Φseq n x p.1)]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero, zero_add]
      push_cast; ring
    have hsum_mem : MemLp (fun x ↦ (9 * M) • (‖u x - Φseq n x‖ +
        ‖Du x - classicalGradVec3C (Φseq n) x‖)) (ENNReal.ofReal q) (volume.restrict D) :=
      (hdiff_u.norm.add hdiff_Du.norm).const_smul (9 * M)
    have hχc_sm : AEStronglyMeasurable (fun x ↦ (χ x : ℂ)) (volume.restrict D') :=
      (Complex.continuous_ofReal.comp hχ_cd.continuous).aestronglyMeasurable
    have hn1 : lpNorm (fun x ↦ (χ x : ℂ) • u x - (χ x : ℂ) • Φseq n x) (ENNReal.ofReal q)
        (volume.restrict D') ≤
        M * lpNorm (fun x ↦ u x - Φseq n x) (ENNReal.ofReal q) (volume.restrict D) := by
      have hsm1 : AEStronglyMeasurable (fun x ↦ (χ x : ℂ) • u x - (χ x : ℂ) • Φseq n x)
          (volume.restrict D') :=
        (hχc_sm.smul (hu.mono_measure hres).aestronglyMeasurable).sub
          (hχc_sm.smul (hΦ_m.mono_measure hres).aestronglyMeasurable)
      have hmono : lpNorm (fun x ↦ (χ x : ℂ) • u x - (χ x : ℂ) • Φseq n x) (ENNReal.ofReal q)
          (volume.restrict D') ≤
          lpNorm (fun x ↦ M • ‖u x - Φseq n x‖) (ENNReal.ofReal q) (volume.restrict D') :=
        lpNorm_mono_of_ae_le hsm1 ((hdiff_u.norm.const_smul M).mono_measure hres)
          (hχ_bd.mono fun x hx ↦ by
            rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg hM.le (norm_nonneg _)), ← smul_sub,
              norm_smul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      refine hmono.trans ?_
      rw [lpNorm_const_smul_eq, Real.norm_of_nonneg hM.le,
        lpNorm_norm_eq (hdiff_u.mono_measure hres).aestronglyMeasurable]
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hdiff_u.eLpNorm_ne_top
        (eLpNorm_mono_measure _ hres)) hM.le
    have hn2 : lpNorm (fun x ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
          u x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Du x p -
            classicalGradVec3C (fun y ↦ (χ y : ℂ) • Φseq n y) x p)) (ENNReal.ofReal q)
          (volume.restrict D') ≤
        (9 * M) * (lpNorm (fun x ↦ u x - Φseq n x) (ENNReal.ofReal q) (volume.restrict D) +
          lpNorm (fun x ↦ Du x - classicalGradVec3C (Φseq n) x) (ENNReal.ofReal q)
            (volume.restrict D)) := by
      have hae_all : ∀ᵐ x ∂volume.restrict D',
          |χ x| ≤ M ∧ ∀ k : Fin 3, |partialDerivReal k χ x| ≤ M :=
        hχ_bd.and (ae_all_iff.mpr hdχ_bd)
      have hsm2 : AEStronglyMeasurable (fun x ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
          u x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Du x p -
            classicalGradVec3C (fun y ↦ (χ y : ℂ) • Φseq n y) x p)) (volume.restrict D') := by
        refine aestronglyMeasurable_piLp fun p ↦ ?_
        have heq_p : (fun x ↦ u x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Du x p -
            classicalGradVec3C (fun y ↦ (χ y : ℂ) • Φseq n y) x p) =
            fun x ↦ (u x - Φseq n x) p.1 * (partialDerivReal p.2 χ x : ℂ) +
              (χ x : ℂ) * (Du x - classicalGradVec3C (Φseq n) x) p := by
          ext x; rw [hprod_grad x p]; simp only [PiLp.sub_apply]; ring
        change AEStronglyMeasurable (fun x ↦ u x p.1 * (partialDerivReal p.2 χ x : ℂ) +
          (χ x : ℂ) * Du x p - classicalGradVec3C (fun y ↦ (χ y : ℂ) • Φseq n y) x p)
          (volume.restrict D')
        rw [heq_p]
        have h1sm := (memLp_piLp_apply (hdiff_u.mono_measure hres) p.1).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp (hcd_pd p.2).continuous).aestronglyMeasurable
        have h2sm := hχc_sm.mul
          (memLp_piLp_apply (hdiff_Du.mono_measure hres) p).aestronglyMeasurable
        exact h1sm.add h2sm
      have hmono : lpNorm (fun x ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
          u x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Du x p -
            classicalGradVec3C (fun y ↦ (χ y : ℂ) • Φseq n y) x p)) (ENNReal.ofReal q)
          (volume.restrict D') ≤
          lpNorm (fun x ↦ (9 * M) • (‖u x - Φseq n x‖ +
            ‖Du x - classicalGradVec3C (Φseq n) x‖)) (ENNReal.ofReal q) (volume.restrict D) := by
        have hm1 := lpNorm_mono_of_ae_le hsm2 (hsum_mem.mono_measure hres)
          (hae_all.mono fun x ⟨hx, hdx⟩ ↦ by
            rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (by positivity)
              (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
            have hcomp_bd (p : Fin 3 × Fin 3) :
                ‖u x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Du x p -
                    classicalGradVec3C (fun y ↦ (χ y : ℂ) • Φseq n y) x p‖ ≤
                  M * (‖u x - Φseq n x‖ + ‖Du x - classicalGradVec3C (Φseq n) x‖) := by
              rw [hprod_grad x p]
              have hrew : u x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Du x p -
                  (Φseq n x p.1 * (partialDerivReal p.2 χ x : ℂ) +
                    (χ x : ℂ) * classicalGradVec3C (Φseq n) x p) =
                  (u x - Φseq n x) p.1 * (partialDerivReal p.2 χ x : ℂ) +
                    (χ x : ℂ) * (Du x - classicalGradVec3C (Φseq n) x) p := by
                simp only [PiLp.sub_apply]; ring
              rw [hrew]
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs]
              have ha : ‖(u x - Φseq n x) p.1‖ * |partialDerivReal p.2 χ x| ≤
                  M * ‖u x - Φseq n x‖ := by
                rw [mul_comm]
                exact mul_le_mul (hdx p.2) (PiLp.norm_apply_le _ p.1) (norm_nonneg _) hM.le
              have hb : |χ x| * ‖(Du x - classicalGradVec3C (Φseq n) x) p‖ ≤
                  M * ‖Du x - classicalGradVec3C (Φseq n) x‖ :=
                mul_le_mul hx (PiLp.norm_apply_le _ p) (norm_nonneg _) hM.le
              linarith
            refine (piLp_norm_le_sum _).trans ?_
            have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3 × Fin 3)))
              fun p _ ↦ hcomp_bd p
            simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc] using hsum)
        exact hm1.trans (ENNReal.toReal_mono hsum_mem.eLpNorm_ne_top
          (eLpNorm_mono_measure _ hres))
      refine hmono.trans ?_
      rw [lpNorm_const_smul_eq, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have htri := lpNorm_add_le_of_memLp hp1 hdiff_u.norm hdiff_Du.norm
      rw [lpNorm_norm_eq hdiff_u.aestronglyMeasurable,
        lpNorm_norm_eq hdiff_Du.aestronglyMeasurable] at htri
      exact htri
    rw [sobolevW1qNormOn_def, sobolevW1qNormOn_def]
    have hnn1 : 0 ≤ lpNorm (fun x ↦ u x - Φseq n x) (ENNReal.ofReal q) (volume.restrict D) :=
      ENNReal.toReal_nonneg
    have hnn2 : 0 ≤ lpNorm (fun x ↦ Du x - classicalGradVec3C (Φseq n) x) (ENNReal.ofReal q)
        (volume.restrict D) := ENNReal.toReal_nonneg
    nlinarith
  refine squeeze_zero (fun n ↦ sobolevW1qNormOn_nonneg _ _ _ _) hle ?_
  simpa using htend.const_mul (10 * M)

/-- Conversely, approximation by $C_c^\infty(D; \mathbb{C}^3)$ in $W^{1,q}(D)$ implies
`HasZeroDirichletTraceOn D q u Du` for any $1 \le q$ and open $D \subseteq \mathbb{R}^3$. -/
theorem hasZeroDirichletTraceOn_of_approx {D : Set Euclid3} {q : ℝ}
    (hq : 1 ≤ q) {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict D))
    (hDu : MemLp Du (ENNReal.ofReal q) (volume.restrict D))
    (Φseq : ℕ → Euclid3 → Vec3C)
    (hΦ : ∀ n : ℕ, IsSmoothCompactVec3TestOn D (Φseq n))
    (htend : Tendsto (fun n : ℕ ↦ sobolevW1qNormOn q D
      (fun x ↦ u x - Φseq n x)
      (fun x ↦ Du x - classicalGradVec3C (Φseq n) x)) atTop (𝓝 0)) :
    HasZeroDirichletTraceOn D q u Du := by
  intro R hR
  have hsub : truncatedDomain D R ⊆ D := truncatedDomain_subset D R
  have hres : volume.restrict (truncatedDomain D R) ≤ volume.restrict D :=
    Measure.restrict_mono hsub le_rfl
  refine ⟨hu.mono_measure hres, hDu.mono_measure hres, fun ψ hψ ↦ ?_⟩
  refine ⟨fun n x ↦ (ψ x : ℂ) • Φseq n x, fun n j ↦ ?_, ?_⟩
  · rw [isSmoothCompactComplexTestOn_iff,
      show (fun x ↦ (((ψ x : ℂ) • Φseq n x) j).re) = fun x ↦ ψ x * (Φseq n x j).re by
        ext; simp,
      show (fun x ↦ (((ψ x : ℂ) • Φseq n x) j).im) = fun x ↦ ψ x * (Φseq n x j).im by
        ext; simp]
    refine ⟨⟨hψ.1.mul_right, hψ.2.1.mul (hΦ n j).1.2.1, ?_⟩,
      ⟨hψ.1.mul_right, hψ.2.1.mul (hΦ n j).2.2.1, ?_⟩⟩ <;> rw [truncatedDomain_def]
    · exact subset_inter (tsupport_mul_subset_right.trans (hΦ n j).1.2.2)
        (tsupport_mul_subset_left.trans hψ.2.2)
    · exact subset_inter (tsupport_mul_subset_right.trans (hΦ n j).2.2.2)
        (tsupport_mul_subset_left.trans hψ.2.2)
  · obtain ⟨M₀, hM₀⟩ := hψ.1.exists_bound_of_continuous hψ.2.1.continuous
    have hM1_ex : ∀ k : Fin 3, ∃ M : ℝ, ∀ x : Euclid3, ‖partialDerivReal k ψ x‖ ≤ M := fun k ↦
      (hψ.partialDerivReal k).1.exists_bound_of_continuous (hψ.partialDerivReal k).2.1.continuous
    choose M1 hM1 using hM1_ex
    let M : ℝ := max (max M₀ 0) (∑ k : Fin 3, max (M1 k) 0) + 1
    have hψ_bd (x : Euclid3) : |ψ x| ≤ M := by
      have h0 := hM₀ x; rw [Real.norm_eq_abs] at h0
      have h1 : M₀ ≤ max M₀ 0 := le_max_left _ _
      have h2 : max M₀ 0 ≤ max (max M₀ 0) (∑ k : Fin 3, max (M1 k) 0) := le_max_left _ _
      linarith
    have hdψ_bd (k : Fin 3) (x : Euclid3) : |partialDerivReal k ψ x| ≤ M := by
      have h0 := hM1 k x; rw [Real.norm_eq_abs] at h0
      have h1 : M1 k ≤ max (M1 k) 0 := le_max_left _ _
      have h2 : max (M1 k) 0 ≤ ∑ l : Fin 3, max (M1 l) 0 :=
        Finset.single_le_sum (fun l _ ↦ le_max_right (M1 l) 0) (Finset.mem_univ k)
      have h3 : ∑ l : Fin 3, max (M1 l) 0 ≤ max (max M₀ 0) (∑ l : Fin 3, max (M1 l) 0) :=
        le_max_right _ _
      linarith
    exact tendsto_sobolevW1qNormOn_smul_smooth hq hsub (by positivity) hψ.2.1
      (Eventually.of_forall hψ_bd) (fun k ↦ Eventually.of_forall (hdψ_bd k)) hu hDu hΦ htend

private lemma testFun_gradient_apply {U : Opens Euclid3} (φ : 𝓓(U, ℝ)) (x : Euclid3) (k : Fin 3) :
    (_root_.gradient (φ : Euclid3 → ℝ) x) k = partialDerivReal k (φ : Euclid3 → ℝ) x := by
  have hdiff := (φ.contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable one_ne_zero x
  have h1 : fderiv ℝ (φ : Euclid3 → ℝ) x (EuclideanSpace.single k 1) =
      ⟪_root_.gradient (φ : Euclid3 → ℝ) x, EuclideanSpace.single k 1⟫_ℝ := by
    rw [hdiff.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
  rw [partialDerivReal_apply, h1, EuclideanSpace.inner_single_right]
  simp

private lemma w1p0_of_hasZeroDirichletTraceOn {D : Set Euclid3} {R q : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hD_sub : D ⊆ ball 0 R) (hq : 1 ≤ q)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (hgrad : HasWeakSpatialGradVec D u Du)
    (htrace : HasZeroDirichletTraceOn D q u Du) :
    have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hq
    MemLp u (ENNReal.ofReal q) (volume.restrict D) ∧
    MemLp Du (ENNReal.ofReal q) (volume.restrict D) ∧
    ∀ j : Fin 3,
      (∃ w : TauCeti.W1p volume ⟨D, hD⟩ (ENNReal.ofReal q),
        w ∈ TauCeti.w1p0Submodule volume ⟨D, hD⟩ (ENNReal.ofReal q) ∧
        TauCeti.W1p.value w =ᵐ[volume.restrict D] (fun x ↦ (u x j).re) ∧
        TauCeti.W1p.gradient w =ᵐ[volume.restrict D]
          (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Du x (j, k)).re)) ∧
      (∃ w : TauCeti.W1p volume ⟨D, hD⟩ (ENNReal.ofReal q),
        w ∈ TauCeti.w1p0Submodule volume ⟨D, hD⟩ (ENNReal.ofReal q) ∧
        TauCeti.W1p.value w =ᵐ[volume.restrict D] (fun x ↦ (u x j).im) ∧
        TauCeti.W1p.gradient w =ᵐ[volume.restrict D]
          (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Du x (j, k)).im)) := by
  have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hq
  let U : Opens Euclid3 := ⟨D, hD⟩
  obtain ⟨hu, hDu, Φseq, hΦ, htend⟩ :=
    hasZeroDirichletTraceOn_approx_on_bounded hD hR hD_sub htrace
  refine ⟨hu, hDu, fun j ↦ ?_⟩
  have mk_part : ∀ (part : ℂ →L[ℝ] ℝ),
      (∀ k, HasMultiIndexWeakDeriv D (unitMultiIndex k)
        (fun y ↦ part (u y j)) (fun y ↦ part (Du y (j, k)))) →
      (∀ n, IsSmoothCompactSupportedOn D (fun y ↦ part (Φseq n y j))) →
      (∀ n x k, partialDerivReal k (fun y ↦ part (Φseq n y j)) x =
        part (classicalGradVec3C (Φseq n) x (j, k))) →
      (∀ z : ℂ, |part z| ≤ ‖z‖) →
      ∃ w : TauCeti.W1p volume U (ENNReal.ofReal q),
        w ∈ TauCeti.w1p0Submodule volume U (ENNReal.ofReal q) ∧
        TauCeti.W1p.value w =ᵐ[volume.restrict D] (fun x ↦ part (u x j)) ∧
        TauCeti.W1p.gradient w =ᵐ[volume.restrict D]
          (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ part (Du x (j, k))) := by
    intro part hwk hΦ_p hgrad_p hpart_bd
    have hu_p : MemLp (fun x ↦ part (u x j)) (ENNReal.ofReal q) (volume.restrict D) :=
      part.comp_memLp' (memLp_piLp_apply hu j)
    have hDu_p : MemLp (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ part (Du x (j, k)))
        (ENNReal.ofReal q) (volume.restrict D) :=
      memLp_piLp_iff.mpr fun k ↦
        part.comp_memLp' (memLp_piLp_apply hDu (j, k))
    obtain ⟨w, hw_v, hw_g⟩ :=
      ts_exists_w1p_of_hasMultiIdxWD U hu_p hDu_p fun k ↦ hwk k
    refine ⟨w, ?_, hw_v, hw_g⟩
    rw [← SetLike.mem_coe, TauCeti.coe_w1p0Submodule, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (ε / 4) (by positivity)
    let φ : 𝓓(U, ℝ) := ⟨fun y ↦ part (Φseq N y j), (hΦ_p N).2.1, (hΦ_p N).1, (hΦ_p N).2.2⟩
    refine ⟨TauCeti.W1p.ofTestFunctionₗ volume U (ENNReal.ofReal q) φ, ⟨φ, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖w - TauCeti.W1p.ofTestFunctionₗ volume U (ENNReal.ofReal q) φ‖ ≤
        ‖TauCeti.W1p.value (w - TauCeti.W1p.ofTestFunctionₗ volume U (ENNReal.ofReal q) φ)‖ +
        ‖TauCeti.W1p.gradient
          (w - TauCeti.W1p.ofTestFunctionₗ volume U (ENNReal.ofReal q) φ)‖ :=
      TauCeti.W1p.norm_le_norm_value_add_norm_gradient _
    obtain ⟨hΦ_m, hdΦ_m, _⟩ :=
      memLp_of_isSmoothCompactVec3TestOn_lp (hΦ N) (ENNReal.ofReal q) (U := D)
    have hval_le :
        ‖TauCeti.W1p.value (w - TauCeti.W1p.ofTestFunctionₗ volume U (ENNReal.ofReal q) φ)‖ ≤
        lpNorm (fun x ↦ u x - Φseq N x) (ENNReal.ofReal q) (volume.restrict D) := by
      rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply, Lp.norm_def]
      have hae : (TauCeti.W1p.value w -
            TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume U (ENNReal.ofReal q) φ))
          =ᵐ[volume.restrict D] fun x ↦ part ((u x - Φseq N x) j) := by
        filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value w)
            (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume U (ENNReal.ofReal q) φ)),
          hw_v, TauCeti.W1p.value_ofTestFunctionₗ_ae (p := ENNReal.ofReal q) φ] with x hs hv hφv
        rw [hs, Pi.sub_apply, hv, hφv]; simp [φ, PiLp.sub_apply]
      dsimp only [U, Opens.coe_mk]
      rw [← lpNorm, lpNorm_congr_ae hae]
      have hsm_v : AEStronglyMeasurable (fun x ↦ part ((u x - Φseq N x) j))
          (volume.restrict D) :=
        (part.comp_memLp' (memLp_piLp_apply (hu.sub hΦ_m) j)).aestronglyMeasurable
      exact lpNorm_mono_of_ae_le hsm_v (hu.sub hΦ_m) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (hpart_bd _).trans (PiLp.norm_apply_le _ j))
    have hgrad_le :
        ‖TauCeti.W1p.gradient
          (w - TauCeti.W1p.ofTestFunctionₗ volume U (ENNReal.ofReal q) φ)‖ ≤
        3 * lpNorm (fun x ↦ Du x - classicalGradVec3C (Φseq N) x)
          (ENNReal.ofReal q) (volume.restrict D) := by
      rw [TauCeti.W1p.gradient_sub, Lp.norm_def]
      have hae : (TauCeti.W1p.gradient w -
            TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume U (ENNReal.ofReal q) φ))
          =ᵐ[volume.restrict D]
            fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
              part ((Du x - classicalGradVec3C (Φseq N) x) (j, k)) := by
        filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient w)
            (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume U (ENNReal.ofReal q) φ)),
          hw_g, TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := U)
            (ENNReal.ofReal q) φ] with x hs hg hφg
        rw [hs, Pi.sub_apply, hg, TauCeti.W1p.gradient_ofTestFunctionₗ, hφg]
        ext k
        simp only [PiLp.sub_apply, testFun_gradient_apply, map_sub]
        change part (Du x (j, k)) - partialDerivReal k (fun y ↦ part (Φseq N y j)) x =
          part (Du x (j, k)) - part (classicalGradVec3C (Φseq N) x (j, k))
        rw [hgrad_p N x k]
      dsimp only [U, Opens.coe_mk]
      rw [← lpNorm, lpNorm_congr_ae hae]
      have hsm_g : AEStronglyMeasurable (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
          part ((Du x - classicalGradVec3C (Φseq N) x) (j, k))) (volume.restrict D) :=
        aestronglyMeasurable_piLp fun k ↦
          (part.comp_memLp' (memLp_piLp_apply (hDu.sub hdΦ_m) (j, k))).aestronglyMeasurable
      have hbd : ∀ᵐ x ∂volume.restrict D,
          ‖WithLp.toLp 2 fun k : Fin 3 ↦
            part ((Du x - classicalGradVec3C (Φseq N) x) (j, k))‖ ≤
          ‖(3 : ℝ) • ‖Du x - classicalGradVec3C (Φseq N) x‖‖ :=
        Eventually.of_forall fun x ↦ by
          rw [smul_eq_mul, Real.norm_of_nonneg (by positivity)]
          refine (piLp_norm_le_sum _).trans ?_
          have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun k _ ↦ by
            change |part ((Du x - classicalGradVec3C (Φseq N) x) (j, k))| ≤
              ‖Du x - classicalGradVec3C (Φseq N) x‖
            exact (hpart_bd _).trans (PiLp.norm_apply_le _ (j, k))
          simpa [Finset.sum_const, nsmul_eq_mul] using hsum
      refine (lpNorm_mono_of_ae_le hsm_g ((hDu.sub hdΦ_m).norm.const_smul (3 : ℝ)) hbd).trans ?_
      have hsm_diff : AEStronglyMeasurable (fun x ↦ Du x - classicalGradVec3C (Φseq N) x)
          (volume.restrict D) := (hDu.sub hdΦ_m).aestronglyMeasurable
      change lpNorm (fun x ↦ (3 : ℝ) • ‖Du x - classicalGradVec3C (Φseq N) x‖)
          (ENNReal.ofReal q) (volume.restrict D) ≤ _
      rw [lpNorm_const_smul_eq, Real.norm_of_nonneg (by norm_num), lpNorm_norm_eq hsm_diff]
    have hN_lt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sobolevW1qNormOn_nonneg _ _ _ _),
      sobolevW1qNormOn_def] at hN_lt
    have hnn1 : 0 ≤ lpNorm (fun x ↦ u x - Φseq N x) (ENNReal.ofReal q) (volume.restrict D) :=
      ENNReal.toReal_nonneg
    linarith
  refine ⟨mk_part Complex.reCLM (fun k ↦ (hgrad j k).1) (fun n ↦ (hΦ n j).1)
      (fun n x k ↦ by simp [classicalGradVec3C_apply]) Complex.abs_re_le_norm,
    mk_part Complex.imCLM (fun k ↦ (hgrad j k).2) (fun n ↦ (hΦ n j).2)
      (fun n x k ↦ by simp [classicalGradVec3C_apply]) Complex.abs_im_le_norm⟩

private lemma hasZeroDirichletTraceOn_of_w1p0 {D : Set Euclid3} {q : ℝ}
    (hD : IsOpen D) (hq : 1 ≤ q)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict D))
    (hDu : MemLp Du (ENNReal.ofReal q) (volume.restrict D))
    (hw : have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hq
      ∀ j : Fin 3,
        (∃ w : TauCeti.W1p volume ⟨D, hD⟩ (ENNReal.ofReal q),
          w ∈ TauCeti.w1p0Submodule volume ⟨D, hD⟩ (ENNReal.ofReal q) ∧
          TauCeti.W1p.value w =ᵐ[volume.restrict D] (fun x ↦ (u x j).re) ∧
          TauCeti.W1p.gradient w =ᵐ[volume.restrict D]
            (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Du x (j, k)).re)) ∧
        (∃ w : TauCeti.W1p volume ⟨D, hD⟩ (ENNReal.ofReal q),
          w ∈ TauCeti.w1p0Submodule volume ⟨D, hD⟩ (ENNReal.ofReal q) ∧
          TauCeti.W1p.value w =ᵐ[volume.restrict D] (fun x ↦ (u x j).im) ∧
          TauCeti.W1p.gradient w =ᵐ[volume.restrict D]
            (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Du x (j, k)).im))) :
    HasZeroDirichletTraceOn D q u Du := by
  have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hq
  let U : Opens Euclid3 := ⟨D, hD⟩
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := this.out
  choose w_re hw_re_mem hw_re_v hw_re_g using fun j ↦ (hw j).1
  choose w_im hw_im_mem hw_im_v hw_im_g using fun j ↦ (hw j).2
  have hseq (w : TauCeti.W1p volume U (ENNReal.ofReal q))
      (hm : w ∈ TauCeti.w1p0Submodule volume U (ENNReal.ofReal q)) (n : ℕ) :
      ∃ φ : 𝓓(U, ℝ), ‖w - TauCeti.W1p.ofTestFunctionₗ volume U (ENNReal.ofReal q) φ‖ <
        1 / ((n : ℝ) + 1) := by
    rw [← SetLike.mem_coe, TauCeti.coe_w1p0Submodule, Metric.mem_closure_iff] at hm
    obtain ⟨_, ⟨φ, rfl⟩, hlt⟩ := hm (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨φ, by rwa [← dist_eq_norm]⟩
  choose φ_re hφ_re using fun j n ↦ hseq (w_re j) (hw_re_mem j) n
  choose φ_im hφ_im using fun j n ↦ hseq (w_im j) (hw_im_mem j) n
  let Φseq : ℕ → Euclid3 → Vec3C := fun n x ↦
    WithLp.toLp 2 fun j : Fin 3 ↦ ((φ_re j n : Euclid3 → ℝ) x : ℂ) +
      Complex.I * ((φ_im j n : Euclid3 → ℝ) x : ℂ)
  have hΦ_re (n : ℕ) (j : Fin 3) (x : Euclid3) :
      (Φseq n x j).re = (φ_re j n : Euclid3 → ℝ) x := by
    simp only [Φseq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  have hΦ_im (n : ℕ) (j : Fin 3) (x : Euclid3) :
      (Φseq n x j).im = (φ_im j n : Euclid3 → ℝ) x := by
    simp only [Φseq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
  have hΦ (n : ℕ) : IsSmoothCompactVec3TestOn D (Φseq n) := fun j ↦ by
    rw [isSmoothCompactComplexTestOn_iff]
    have hre : (fun x ↦ (Φseq n x j).re) = (φ_re j n : Euclid3 → ℝ) := funext (hΦ_re n j)
    have him : (fun x ↦ (Φseq n x j).im) = (φ_im j n : Euclid3 → ℝ) := funext (hΦ_im n j)
    rw [hre, him]
    exact ⟨⟨(φ_re j n).hasCompactSupport, (φ_re j n).contDiff, (φ_re j n).tsupport_subset⟩,
      ⟨(φ_im j n).hasCompactSupport, (φ_im j n).contDiff, (φ_im j n).tsupport_subset⟩⟩
  refine hasZeroDirichletTraceOn_of_approx hq hu hDu Φseq hΦ ?_
  have hv_norm (z : TauCeti.W1p volume U (ENNReal.ofReal q)) :
      lpNorm (TauCeti.W1p.value z) (ENNReal.ofReal q) (volume.restrict D) =
        ‖TauCeti.W1p.value z‖ := by
    rw [Lp.norm_def, lpNorm]; dsimp only [U, Opens.coe_mk]
  have hg_norm (z : TauCeti.W1p volume U (ENNReal.ofReal q)) :
      lpNorm (TauCeti.W1p.gradient z) (ENNReal.ofReal q) (volume.restrict D) =
        ‖TauCeti.W1p.gradient z‖ := by
    rw [Lp.norm_def, lpNorm]; dsimp only [U, Opens.coe_mk]
  have hg_mem (z : TauCeti.W1p volume U (ENNReal.ofReal q)) :
      MemLp (TauCeti.W1p.gradient z) (ENNReal.ofReal q) (volume.restrict D) := by
    simpa only [U, Opens.coe_mk] using Lp.memLp (TauCeti.W1p.gradient z)
  have hle : ∀ n : ℕ, sobolevW1qNormOn q D (fun x ↦ u x - Φseq n x)
      (fun x ↦ Du x - classicalGradVec3C (Φseq n) x) ≤ 24 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨hΦ_m, hdΦ_m, _⟩ :=
      memLp_of_isSmoothCompactVec3TestOn_lp (hΦ n) (ENNReal.ofReal q) (U := D)
    have h1 : lpNorm (fun x ↦ u x - Φseq n x) (ENNReal.ofReal q) (volume.restrict D) ≤
        6 / ((n : ℝ) + 1) := by
      refine (lpNorm_piLp_le_sum hp1 (hu.sub hΦ_m)).trans ?_
      have hterm (j : Fin 3) :
          lpNorm (fun x ↦ (u x - Φseq n x) j) (ENNReal.ofReal q) (volume.restrict D) ≤
            2 / ((n : ℝ) + 1) := by
        refine (lpNorm_complex_le_re_add_im hp1 (memLp_piLp_apply (hu.sub hΦ_m) j)).trans ?_
        have hre_ae : (fun x ↦ ((u x - Φseq n x) j).re) =ᵐ[volume.restrict D]
            (TauCeti.W1p.value (w_re j -
              TauCeti.W1p.ofTestFunctionₗ volume U (ENNReal.ofReal q) (φ_re j n)) :
              Euclid3 → ℝ) := by
          filter_upwards [hw_re_v j, TauCeti.W1p.value_ofTestFunctionₗ_ae
              (p := ENNReal.ofReal q) (φ_re j n),
            TauCeti.W1p.value_sub_ae (w_re j)
              (TauCeti.W1p.ofTestFunctionₗ volume U (ENNReal.ofReal q) (φ_re j n))]
            with x hv hφv hsub
          rw [hsub, Pi.sub_apply, hv, hφv, PiLp.sub_apply, Complex.sub_re, hΦ_re]
        have him_ae : (fun x ↦ ((u x - Φseq n x) j).im) =ᵐ[volume.restrict D]
            (TauCeti.W1p.value (w_im j -
              TauCeti.W1p.ofTestFunctionₗ volume U (ENNReal.ofReal q) (φ_im j n)) :
              Euclid3 → ℝ) := by
          filter_upwards [hw_im_v j, TauCeti.W1p.value_ofTestFunctionₗ_ae
              (p := ENNReal.ofReal q) (φ_im j n),
            TauCeti.W1p.value_sub_ae (w_im j)
              (TauCeti.W1p.ofTestFunctionₗ volume U (ENNReal.ofReal q) (φ_im j n))]
            with x hv hφv hsub
          rw [hsub, Pi.sub_apply, hv, hφv, PiLp.sub_apply, Complex.sub_im, hΦ_im]
        change lpNorm (fun x ↦ ((u x - Φseq n x) j).re) (ENNReal.ofReal q) (volume.restrict D) +
            lpNorm (fun x ↦ ((u x - Φseq n x) j).im) (ENNReal.ofReal q) (volume.restrict D) ≤
          2 / ((n : ℝ) + 1)
        rw [lpNorm_congr_ae hre_ae, lpNorm_congr_ae him_ae, hv_norm, hv_norm]
        have ha := (TauCeti.W1p.norm_value_le _).trans (hφ_re j n).le
        have hb := (TauCeti.W1p.norm_value_le _).trans (hφ_im j n).le
        exact (add_le_add ha hb).trans_eq (by ring)
      calc ∑ j : Fin 3, lpNorm (fun x ↦ (u x - Φseq n x) j) (ENNReal.ofReal q)
            (volume.restrict D)
          ≤ ∑ _j : Fin 3, (2 / ((n : ℝ) + 1)) := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = 6 / ((n : ℝ) + 1) := by simp; ring
    have h2 : lpNorm (fun x ↦ Du x - classicalGradVec3C (Φseq n) x) (ENNReal.ofReal q)
        (volume.restrict D) ≤ 18 / ((n : ℝ) + 1) := by
      refine (lpNorm_piLp_le_sum hp1 (hDu.sub hdΦ_m)).trans ?_
      have hterm (p : Fin 3 × Fin 3) :
          lpNorm (fun x ↦ (Du x - classicalGradVec3C (Φseq n) x) p) (ENNReal.ofReal q)
            (volume.restrict D) ≤ 2 / ((n : ℝ) + 1) := by
        refine (lpNorm_complex_le_re_add_im hp1 (memLp_piLp_apply (hDu.sub hdΦ_m) p)).trans ?_
        have hre_f : (fun y ↦ (Φseq n y p.1).re) = (φ_re p.1 n : Euclid3 → ℝ) :=
          funext (hΦ_re n p.1)
        have him_f : (fun y ↦ (Φseq n y p.1).im) = (φ_im p.1 n : Euclid3 → ℝ) :=
          funext (hΦ_im n p.1)
        have hre_ae : (fun x ↦ ((Du x - classicalGradVec3C (Φseq n) x) p).re)
            =ᵐ[volume.restrict D]
            fun x ↦ (TauCeti.W1p.gradient (w_re p.1 -
              TauCeti.W1p.ofTestFunctionₗ volume U (ENNReal.ofReal q) (φ_re p.1 n)) x) p.2 := by
          filter_upwards [hw_re_g p.1, TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
              (Omega := U) (ENNReal.ofReal q) (φ_re p.1 n),
            Lp.coeFn_sub (TauCeti.W1p.gradient (w_re p.1))
              (TauCeti.W1p.gradient
                (TauCeti.W1p.ofTestFunctionₗ volume U (ENNReal.ofReal q) (φ_re p.1 n)))]
            with x hg hφg hsub
          rw [TauCeti.W1p.gradient_sub, hsub, Pi.sub_apply, hg,
            TauCeti.W1p.gradient_ofTestFunctionₗ, hφg, PiLp.sub_apply, PiLp.sub_apply,
            testFun_gradient_apply, Complex.sub_re, classicalGradVec3C_apply, hre_f]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
        have him_ae : (fun x ↦ ((Du x - classicalGradVec3C (Φseq n) x) p).im)
            =ᵐ[volume.restrict D]
            fun x ↦ (TauCeti.W1p.gradient (w_im p.1 -
              TauCeti.W1p.ofTestFunctionₗ volume U (ENNReal.ofReal q) (φ_im p.1 n)) x) p.2 := by
          filter_upwards [hw_im_g p.1, TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
              (Omega := U) (ENNReal.ofReal q) (φ_im p.1 n),
            Lp.coeFn_sub (TauCeti.W1p.gradient (w_im p.1))
              (TauCeti.W1p.gradient
                (TauCeti.W1p.ofTestFunctionₗ volume U (ENNReal.ofReal q) (φ_im p.1 n)))]
            with x hg hφg hsub
          rw [TauCeti.W1p.gradient_sub, hsub, Pi.sub_apply, hg,
            TauCeti.W1p.gradient_ofTestFunctionₗ, hφg, PiLp.sub_apply, PiLp.sub_apply,
            testFun_gradient_apply, Complex.sub_im, classicalGradVec3C_apply, him_f]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
        change lpNorm (fun x ↦ ((Du x - classicalGradVec3C (Φseq n) x) p).re)
              (ENNReal.ofReal q) (volume.restrict D) +
            lpNorm (fun x ↦ ((Du x - classicalGradVec3C (Φseq n) x) p).im)
              (ENNReal.ofReal q) (volume.restrict D) ≤
          2 / ((n : ℝ) + 1)
        rw [lpNorm_congr_ae hre_ae, lpNorm_congr_ae him_ae]
        have ha : lpNorm (fun x ↦ (TauCeti.W1p.gradient (w_re p.1 -
            TauCeti.W1p.ofTestFunctionₗ volume U (ENNReal.ofReal q) (φ_re p.1 n)) x) p.2)
            (ENNReal.ofReal q) (volume.restrict D) ≤ 1 / ((n : ℝ) + 1) :=
          (lpNorm_piLp_apply_le (hg_mem _) p.2).trans (by
            rw [hg_norm]
            exact (TauCeti.W1p.norm_gradient_le _).trans (hφ_re p.1 n).le)
        have hb : lpNorm (fun x ↦ (TauCeti.W1p.gradient (w_im p.1 -
            TauCeti.W1p.ofTestFunctionₗ volume U (ENNReal.ofReal q) (φ_im p.1 n)) x) p.2)
            (ENNReal.ofReal q) (volume.restrict D) ≤ 1 / ((n : ℝ) + 1) :=
          (lpNorm_piLp_apply_le (hg_mem _) p.2).trans (by
            rw [hg_norm]
            exact (TauCeti.W1p.norm_gradient_le _).trans (hφ_im p.1 n).le)
        exact (add_le_add ha hb).trans_eq (by ring)
      calc ∑ p : Fin 3 × Fin 3, lpNorm (fun x ↦ (Du x - classicalGradVec3C (Φseq n) x) p)
            (ENNReal.ofReal q) (volume.restrict D)
          ≤ ∑ _p : Fin 3 × Fin 3, (2 / ((n : ℝ) + 1)) := Finset.sum_le_sum fun p _ ↦ hterm p
        _ = 18 / ((n : ℝ) + 1) := by simp; ring
    rw [sobolevW1qNormOn_def]
    have hadd_f : (6 : ℝ) / ((n : ℝ) + 1) + 18 / ((n : ℝ) + 1) = 24 / ((n : ℝ) + 1) := by ring
    linarith
  refine squeeze_zero (fun n ↦ sobolevW1qNormOn_nonneg _ _ _ _) hle ?_
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa [div_eq_mul_inv] using h0.const_mul (24 : ℝ)

/-- Equivalence between `HasZeroDirichletTraceOn` and membership of all 6 real/imaginary scalar
components in `TauCeti.w1p0Submodule` on any bounded open set $D \subseteq B(0, R)$. -/
theorem hasZeroDirichletTraceOn_iff_w1p0_of_subset_ball {D : Set Euclid3} {R q : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hD_sub : D ⊆ ball 0 R) (hq : 1 ≤ q)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (hgrad : HasWeakSpatialGradVec D u Du) :
    have : Fact (1 ≤ ENNReal.ofReal q) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq⟩
    HasZeroDirichletTraceOn D q u Du ↔
      MemLp u (ENNReal.ofReal q) (volume.restrict D) ∧
      MemLp Du (ENNReal.ofReal q) (volume.restrict D) ∧
      ∀ j : Fin 3,
        (∃ w : TauCeti.W1p volume ⟨D, hD⟩ (ENNReal.ofReal q),
          w ∈ TauCeti.w1p0Submodule volume ⟨D, hD⟩ (ENNReal.ofReal q) ∧
          TauCeti.W1p.value w =ᵐ[volume.restrict D] (fun x ↦ (u x j).re) ∧
          TauCeti.W1p.gradient w =ᵐ[volume.restrict D]
            (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Du x (j, k)).re)) ∧
        (∃ w : TauCeti.W1p volume ⟨D, hD⟩ (ENNReal.ofReal q),
          w ∈ TauCeti.w1p0Submodule volume ⟨D, hD⟩ (ENNReal.ofReal q) ∧
          TauCeti.W1p.value w =ᵐ[volume.restrict D] (fun x ↦ (u x j).im) ∧
          TauCeti.W1p.gradient w =ᵐ[volume.restrict D]
            (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Du x (j, k)).im)) :=
  ⟨w1p0_of_hasZeroDirichletTraceOn hD hR hD_sub hq hgrad,
    fun ⟨hu, hDu, hw⟩ ↦ hasZeroDirichletTraceOn_of_w1p0 hD hq hu hDu hw⟩

/-- Poincaré inequality on bounded open domains $D \subseteq B(0, R)$ for vector fields with zero
Dirichlet trace (`HasZeroDirichletTraceOn`). -/
theorem poincare_zero_trace_of_subset_ball {D : Set Euclid3} {R q : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hD_sub : D ⊆ ball 0 R) (hq : 1 ≤ q)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (hgrad : HasWeakSpatialGradVec D u Du) (htrace : HasZeroDirichletTraceOn D q u Du) :
    lpNorm u (ENNReal.ofReal q) (volume.restrict D) ≤
      12 * R * lpNorm Du (ENNReal.ofReal q) (volume.restrict D) := by
  have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hq
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := this.out
  obtain ⟨hu, hDu, hw⟩ := (hasZeroDirichletTraceOn_iff_w1p0_of_subset_ball hD hR hD_sub hq hgrad).mp
    htrace
  refine (lpNorm_piLp_le_sum hp1 hu).trans ?_
  have hterm (j : Fin 3) :
      lpNorm (fun x ↦ u x j) (ENNReal.ofReal q) (volume.restrict D) ≤
        4 * R * lpNorm Du (ENNReal.ofReal q) (volume.restrict D) := by
    obtain ⟨⟨w_re, hre_m, hre_v, hre_g⟩, ⟨w_im, him_m, him_v, him_g⟩⟩ := hw j
    have hpoin_re := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball
      (Omega := ⟨D, hD⟩) hD_sub hre_m
    have hpoin_im := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball
      (Omega := ⟨D, hD⟩) hD_sub him_m
    have hre_le : lpNorm (fun x ↦ (u x j).re) (ENNReal.ofReal q) (volume.restrict D) ≤
        2 * R * lpNorm Du (ENNReal.ofReal q) (volume.restrict D) := by
      rw [← lpNorm_congr_ae hre_v]
      have hval_eq : lpNorm (TauCeti.W1p.value w_re) (ENNReal.ofReal q) (volume.restrict D) =
          ‖TauCeti.W1p.value w_re‖ := by
        rw [Lp.norm_def, lpNorm]; dsimp only [Opens.coe_mk]
      rw [hval_eq]
      refine hpoin_re.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [Lp.norm_def, ← lpNorm]
      dsimp only [Opens.coe_mk]
      rw [lpNorm_congr_ae hre_g]
      have hsm_re : AEStronglyMeasurable
          (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Du x (j, k)).re) (volume.restrict D) :=
        aestronglyMeasurable_piLp fun k ↦
          (Complex.reCLM.comp_memLp' (memLp_piLp_apply hDu (j, k))).aestronglyMeasurable
      exact lpNorm_mono_of_ae_le hsm_re hDu (Eventually.of_forall fun x ↦ by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
          (Finset.single_le_sum (f := fun j' : Fin 3 ↦ ∑ k : Fin 3, ‖Du x (j', k)‖ ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
        have hab := Complex.abs_re_le_norm (Du x (j, k))
        simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2)
    have him_le : lpNorm (fun x ↦ (u x j).im) (ENNReal.ofReal q) (volume.restrict D) ≤
        2 * R * lpNorm Du (ENNReal.ofReal q) (volume.restrict D) := by
      rw [← lpNorm_congr_ae him_v]
      have hval_eq : lpNorm (TauCeti.W1p.value w_im) (ENNReal.ofReal q) (volume.restrict D) =
          ‖TauCeti.W1p.value w_im‖ := by
        rw [Lp.norm_def, lpNorm]; dsimp only [Opens.coe_mk]
      rw [hval_eq]
      refine hpoin_im.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [Lp.norm_def, ← lpNorm]
      dsimp only [Opens.coe_mk]
      rw [lpNorm_congr_ae him_g]
      have hsm_im : AEStronglyMeasurable
          (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Du x (j, k)).im) (volume.restrict D) :=
        aestronglyMeasurable_piLp fun k ↦
          (Complex.imCLM.comp_memLp' (memLp_piLp_apply hDu (j, k))).aestronglyMeasurable
      exact lpNorm_mono_of_ae_le hsm_im hDu (Eventually.of_forall fun x ↦ by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
          (Finset.single_le_sum (f := fun j' : Fin 3 ↦ ∑ k : Fin 3, ‖Du x (j', k)‖ ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
        have hab := Complex.abs_im_le_norm (Du x (j, k))
        simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2)
    have hj_m := memLp_piLp_apply hu j
    linarith [lpNorm_complex_le_re_add_im hp1 hj_m]
  calc ∑ j : Fin 3, lpNorm (fun x ↦ u x j) (ENNReal.ofReal q) (volume.restrict D)
      ≤ ∑ _j : Fin 3, (4 * R * lpNorm Du (ENNReal.ofReal q) (volume.restrict D)) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = 12 * R * lpNorm Du (ENNReal.ofReal q) (volume.restrict D) := by simp; ring

/-- Exponent monotonicity of `HasZeroDirichletTraceOn` on bounded open sets $D \subseteq B(0, R)$:
zero Dirichlet trace in $W^{1,q_2}(D)$ implies zero Dirichlet trace in $W^{1,q_1}(D)$ for
$1 \le q_1 \le q_2$. -/
theorem hasZeroDirichletTraceOn_mono_exponent_of_subset_ball {D : Set Euclid3} {R q₁ q₂ : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hD_sub : D ⊆ ball 0 R) (hq₁ : 1 ≤ q₁) (hq₁₂ : q₁ ≤ q₂)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (htrace : HasZeroDirichletTraceOn D q₂ u Du) :
    HasZeroDirichletTraceOn D q₁ u Du := by
  have hfin : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hD_sub).trans_lt measure_ball_lt_top).ne
  have hle_p : ENNReal.ofReal q₁ ≤ ENNReal.ofReal q₂ := ENNReal.ofReal_le_ofReal hq₁₂
  obtain ⟨hu2, hDu2, Φseq, hΦ, htend2⟩ :=
    hasZeroDirichletTraceOn_approx_on_bounded hD hR hD_sub htrace
  refine hasZeroDirichletTraceOn_of_approx hq₁ (hu2.mono_exponent hle_p)
    (hDu2.mono_exponent hle_p) Φseq hΦ ?_
  let C : ℝ := ((volume D) ^
    (1 / (ENNReal.ofReal q₁).toReal - 1 / (ENNReal.ofReal q₂).toReal)).toReal
  have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
  have hbound : ∀ n : ℕ, sobolevW1qNormOn q₁ D (fun x ↦ u x - Φseq n x)
      (fun x ↦ Du x - classicalGradVec3C (Φseq n) x) ≤
      C * sobolevW1qNormOn q₂ D (fun x ↦ u x - Φseq n x)
        (fun x ↦ Du x - classicalGradVec3C (Φseq n) x) := by
    intro n
    obtain ⟨hΦ_m, hdΦ_m, _⟩ :=
      memLp_of_isSmoothCompactVec3TestOn_lp (hΦ n) (ENNReal.ofReal q₂) (U := D)
    have hvol_ne : volume D ≠ ⊤ := ((measure_mono hD_sub).trans_lt measure_ball_lt_top).ne
    have hpow_ne : (volume D) ^
        (1 / (ENNReal.ofReal q₁).toReal - 1 / (ENNReal.ofReal q₂).toReal) ≠
        ⊤ := ENNReal.rpow_ne_top_of_nonneg (by
      rw [sub_nonneg, one_div, one_div, ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_ofReal (by linarith)]
      exact inv_anti₀ (by linarith) hq₁₂) hvol_ne
    have hstep {E : Type} [NormedAddCommGroup E] {f : Euclid3 → E}
        (hf : MemLp f (ENNReal.ofReal q₂) (volume.restrict D)) :
        lpNorm f (ENNReal.ofReal q₁) (volume.restrict D) ≤
          C * lpNorm f (ENNReal.ofReal q₂) (volume.restrict D) := by
      have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hle_p hf.aestronglyMeasurable
      simp only [Measure.restrict_apply_univ] at h
      rw [lpNorm, lpNorm, mul_comm, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hpow_ne) h
    rw [sobolevW1qNormOn_def, sobolevW1qNormOn_def, mul_add]
    exact add_le_add (hstep (hu2.sub hΦ_m)) (hstep (hDu2.sub hdΦ_m))
  refine squeeze_zero (fun n ↦ sobolevW1qNormOn_nonneg _ _ _ _) hbound ?_
  simpa using htend2.const_mul C

/-- Multiplying a zero-trace vector field on a bounded open set $D \subseteq B(0, R)$ by a smooth
real cutoff function $\chi \in C^\infty(\mathbb{R}^3)$ preserves `HasZeroDirichletTraceOn D q`. -/
theorem hasZeroDirichletTraceOn_smul_smooth_of_subset_ball {D : Set Euclid3} {R q : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hD_sub : D ⊆ ball 0 R) (hq : 1 ≤ q)
    {χ : Euclid3 → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (htrace : HasZeroDirichletTraceOn D q u Du) :
    HasZeroDirichletTraceOn D q (fun x ↦ (χ x : ℂ) • u x)
      (fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
        u x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Du x p) := by
  obtain ⟨hu, hDu, Φseq, hΦ, htend⟩ :=
    hasZeroDirichletTraceOn_approx_on_bounded hD hR hD_sub htrace
  have hcb : IsCompact (closedBall (0 : Euclid3) R) := isCompact_closedBall 0 R
  obtain ⟨M₀, hM₀⟩ := hcb.exists_bound_of_continuousOn hχ.continuous.continuousOn
  have hcd_pd (k : Fin 3) : ContDiff ℝ ∞ (partialDerivReal k χ) := by
    have hfd : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ χ x (EuclideanSpace.single k 1)) :=
      (hχ.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const
    have hfun : partialDerivReal k χ = fun x ↦ fderiv ℝ χ x (EuclideanSpace.single k 1) := by
      ext x; exact partialDerivReal_apply k χ x
    rw [hfun]; exact hfd
  have hM1_ex : ∀ k : Fin 3, ∃ M : ℝ, ∀ x ∈ closedBall (0 : Euclid3) R,
      ‖partialDerivReal k χ x‖ ≤ M := fun k ↦
    hcb.exists_bound_of_continuousOn (hcd_pd k).continuous.continuousOn
  choose M1 hM1 using hM1_ex
  let M : ℝ := max (max M₀ 0) (∑ k : Fin 3, max (M1 k) 0) + 1
  have hM_pos : 0 < M := by positivity
  have hχ_bd : ∀ x ∈ D, |χ x| ≤ M := fun x hx ↦ by
    have h0 := hM₀ x (ball_subset_closedBall (hD_sub hx))
    rw [Real.norm_eq_abs] at h0
    have h1 : M₀ ≤ max M₀ 0 := le_max_left _ _
    have h2 : max M₀ 0 ≤ max (max M₀ 0) (∑ k : Fin 3, max (M1 k) 0) := le_max_left _ _
    linarith
  have hdχ_bd : ∀ k : Fin 3, ∀ x ∈ D, |partialDerivReal k χ x| ≤ M := fun k x hx ↦ by
    have h0 := hM1 k x (ball_subset_closedBall (hD_sub hx))
    rw [Real.norm_eq_abs] at h0
    have h1 : M1 k ≤ max (M1 k) 0 := le_max_left _ _
    have h2 : max (M1 k) 0 ≤ ∑ l : Fin 3, max (M1 l) 0 :=
      Finset.single_le_sum (fun l _ ↦ le_max_right (M1 l) 0) (Finset.mem_univ k)
    have h3 : ∑ l : Fin 3, max (M1 l) 0 ≤ max (max M₀ 0) (∑ l : Fin 3, max (M1 l) 0) :=
      le_max_right _ _
    linarith
  have hχ_ae : ∀ᵐ x ∂volume.restrict D, |χ x| ≤ M :=
    (ae_restrict_iff' hD.measurableSet).mpr (Eventually.of_forall hχ_bd)
  have hdχ_ae (k : Fin 3) : ∀ᵐ x ∂volume.restrict D, |partialDerivReal k χ x| ≤ M :=
    (ae_restrict_iff' hD.measurableSet).mpr (Eventually.of_forall (hdχ_bd k))
  have hχu_m : MemLp (fun x ↦ (χ x : ℂ) • u x) (ENNReal.ofReal q) (volume.restrict D) := by
    have hsm : AEStronglyMeasurable (fun x ↦ (χ x : ℂ) • u x) (volume.restrict D) :=
      (Complex.continuous_ofReal.comp hχ.continuous).aestronglyMeasurable.smul
        hu.aestronglyMeasurable
    refine (hu.norm.const_smul M).mono' hsm (hχ_ae.mono fun x hx ↦ ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hDχu_m : MemLp (fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
      u x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Du x p)
      (ENNReal.ofReal q) (volume.restrict D) := by
    refine memLp_piLp_iff.mpr fun p ↦ ?_
    have ht1 : MemLp (fun x ↦ u x p.1 * (partialDerivReal p.2 χ x : ℂ))
        (ENNReal.ofReal q) (volume.restrict D) := by
      have hsm := (memLp_piLp_apply hu p.1).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp (hcd_pd p.2).continuous).aestronglyMeasurable
      refine ((memLp_piLp_apply hu p.1).norm.const_smul M).mono' hsm
        ((hdχ_ae p.2).mono fun x hx ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have ht2 : MemLp (fun x ↦ (χ x : ℂ) * Du x p) (ENNReal.ofReal q) (volume.restrict D) := by
      have hsm := (Complex.continuous_ofReal.comp hχ.continuous).aestronglyMeasurable.mul
        (memLp_piLp_apply hDu p).aestronglyMeasurable
      refine ((memLp_piLp_apply hDu p).norm.const_smul M).mono'
        hsm (hχ_ae.mono fun x hx ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    exact ht1.add ht2
  have hΦχ (n : ℕ) : IsSmoothCompactVec3TestOn D (fun x ↦ (χ x : ℂ) • Φseq n x) := fun j ↦ by
    rw [isSmoothCompactComplexTestOn_iff,
      show (fun x ↦ (((χ x : ℂ) • Φseq n x) j).re) = fun x ↦ χ x * (Φseq n x j).re by ext; simp,
      show (fun x ↦ (((χ x : ℂ) • Φseq n x) j).im) = fun x ↦ χ x * (Φseq n x j).im by ext; simp]
    exact ⟨⟨(hΦ n j).1.1.mul_left, hχ.mul (hΦ n j).1.2.1,
        tsupport_mul_subset_right.trans (hΦ n j).1.2.2⟩,
      ⟨(hΦ n j).2.1.mul_left, hχ.mul (hΦ n j).2.2.1,
        tsupport_mul_subset_right.trans (hΦ n j).2.2.2⟩⟩
  exact hasZeroDirichletTraceOn_of_approx hq hχu_m hDχu_m (fun n x ↦ (χ x : ℂ) • Φseq n x) hΦχ
    (tendsto_sobolevW1qNormOn_smul_smooth hq subset_rfl hM_pos hχ hχ_ae hdχ_ae hu hDu hΦ htend)

end ZeroTraceBridge

end TauCeti.PDE

end

module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.WholeSpaceSolver

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.L2Multiplier

/-!
# Whole-Space 3D Stokes Resolvent in $L^q(\mathbb{R}^3)$

Provides the $\lambda$-uniform ($\mathrm{Re}\,\lambda > 0$) $L^q(\mathbb{R}^3)$ ($1 < q < \infty$)
theory for the whole-space 3D Stokes resolvent system
$$(\lambda - \Delta) u + \nabla p = F, \qquad \mathrm{div}\, u = g = \mathrm{div}\, G,$$
including:
1. $L^q$–$L^r$ compatibility and Fourier distributional identities for `wholeSpaceRieszHess`.
2. Explicit Fourier-multiplier solver with $\lambda$-uniform $L^q$ estimates and $L^q$–$L^r$
   compatibility.
3. Uniqueness and $\lambda$-uniform $L^q$ a priori estimates for arbitrary $W^{2,q}(\mathbb{R}^3)$
   solutions with curl-free pressure gradient $Dp \in L^q(\mathbb{R}^3; \mathbb{C}^3)$.
-/
public section
noncomputable section
namespace TauCeti.PDE
open _root_.MeasureTheory Metric Set Filter TopologicalSpace ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace SchwartzMap FourierTransform

/-! ### Section 1: Distributional Divergence, Curl-Free Fields, and Coordinate Norms -/

section DistributionalPredicates

/-- Distributional divergence $\mathrm{div}\, G = g$ on $\Omega \subseteq \mathbb{R}^3$:
$\int_\Omega \sum_j G_j \partial_j \varphi = -\int_\Omega g \varphi$ for all
$\varphi \in C_c^\infty(\Omega; \mathbb{R})$. -/
def HasDistributionalDiv (Ω : Set Euclid3) (G : Euclid3 → Vec3C) (g : Euclid3 → ℂ) : Prop :=
  ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Ω φ →
    ∫ x in Ω, (∑ j : Fin 3, G x j * (partialDerivReal j φ x : ℂ)) =
      -∫ x in Ω, g x * (φ x : ℂ)

@[simp] lemma hasDistributionalDiv_zero (Ω : Set Euclid3) :
    HasDistributionalDiv Ω 0 0 := fun _ _ ↦ by simp

/-- Distributional curl-free condition on $q : \mathbb{R}^3 \to \mathbb{C}^3$ on $\Omega$:
$\int_\Omega q_k \partial_l \varphi = \int_\Omega q_l \partial_k \varphi$ for all
$\varphi \in C_c^\infty(\Omega; \mathbb{R})$ and $k, l \in \mathrm{Fin}\, 3$. -/
def IsCurlFreeOn (Ω : Set Euclid3) (q : Euclid3 → Vec3C) : Prop :=
  ∀ k l : Fin 3, ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Ω φ →
    ∫ x in Ω, q x k * (partialDerivReal l φ x : ℂ) =
      ∫ x in Ω, q x l * (partialDerivReal k φ x : ℂ)

lemma isCurlFreeOn_iff (Ω : Set Euclid3) (q : Euclid3 → Vec3C) :
    IsCurlFreeOn Ω q ↔ ∀ k l : Fin 3, ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Ω φ →
      ∫ x in Ω, q x k * (partialDerivReal l φ x : ℂ) =
        ∫ x in Ω, q x l * (partialDerivReal k φ x : ℂ) := Iff.rfl

@[simp] lemma isCurlFreeOn_zero (Ω : Set Euclid3) : IsCurlFreeOn Ω 0 := fun _ _ _ _ ↦ by simp

/-- Every weak scalar gradient `Dp` of `p` on $\Omega$ is distributionally curl-free on $\Omega$. -/
theorem isCurlFreeOn_of_hasWeakGradScalarOn {Ω : Set Euclid3} {p : Euclid3 → ℂ}
    {Dp : Euclid3 → Vec3C} (h : HasWeakGradScalarOn Ω p Dp) : IsCurlFreeOn Ω Dp := by
  intro k l φ hφ
  have h1 := (h k).setIntegral_mul_eq (hφ.partialDerivReal l)
  have h2 := (h l).setIntegral_mul_eq (hφ.partialDerivReal k)
  have hcomm : multiIndexPartialDeriv (unitMultiIndex k) (partialDerivReal l φ) =
      multiIndexPartialDeriv (unitMultiIndex l) (partialDerivReal k φ) := by
    rw [← multiIndexPartialDeriv_unitMultiIndex l φ,
      ← multiIndexPartialDeriv_unitMultiIndex k φ,
      ← multiIndexPartialDeriv_add _ _ hφ.2.1, ← multiIndexPartialDeriv_add _ _ hφ.2.1,
      add_comm (unitMultiIndex k) (unitMultiIndex l)]
  have habs (j : Fin 3) : multiIndexAbs (unitMultiIndex j) = 1 := by
    simp [multiIndexAbs, unitMultiIndex]
  simp only [habs, pow_one, neg_one_mul] at h1 h2
  exact neg_injective (by rw [← h1, ← h2, hcomm])

lemma isCurlFreeOn_sub {Ω : Set Euclid3} {q₁ q₂ : Euclid3 → Vec3C}
    (hq₁ : IsCurlFreeOn Ω q₁) (hq₂ : IsCurlFreeOn Ω q₂)
    (hi₁ : ∀ k l, ∀ φ, IsSmoothCompactSupportedOn Ω φ →
      IntegrableOn (fun x ↦ q₁ x k * (partialDerivReal l φ x : ℂ)) Ω volume)
    (hi₂ : ∀ k l, ∀ φ, IsSmoothCompactSupportedOn Ω φ →
      IntegrableOn (fun x ↦ q₂ x k * (partialDerivReal l φ x : ℂ)) Ω volume) :
    IsCurlFreeOn Ω (fun x ↦ q₁ x - q₂ x) := by
  intro k l φ hφ
  have hsub (a b : Fin 3) :
      (fun x ↦ (q₁ x - q₂ x) a * (partialDerivReal b φ x : ℂ)) =
        fun x ↦ q₁ x a * (partialDerivReal b φ x : ℂ) -
          q₂ x a * (partialDerivReal b φ x : ℂ) := by ext x; simp [sub_mul]
  rw [hsub k l, hsub l k, integral_sub (hi₁ k l φ hφ) (hi₂ k l φ hφ),
    integral_sub (hi₁ l k φ hφ) (hi₂ l k φ hφ), hq₁ k l φ hφ, hq₂ k l φ hφ]

private lemma ofReal_q_gt_one {q : ℝ} (hq : 1 < q) : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
  rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq

private def realTestToSchwartz {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Set.univ φ) : 𝓢(Euclid3, ℂ) :=
  (hφ.1.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ.2.1)

private lemma realTestToSchwartz_apply {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Set.univ φ) (x : Euclid3) :
    realTestToSchwartz hφ x = (φ x : ℂ) := rfl

private lemma memLp_ofReal_test {q : ℝ} {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    MemLp (fun x : Euclid3 ↦ (φ x : ℂ)) (ENNReal.ofReal (q / (q - 1))) volume :=
  (realTestToSchwartz hφ).memLp _ volume

private lemma lineDerivOp_realTestToSchwartz {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Set.univ φ) (k : Fin 3) (x : Euclid3) :
    LineDeriv.lineDerivOp (EuclideanSpace.single k (1 : ℝ)) (realTestToSchwartz hφ) x =
      (partialDerivReal k φ x : ℂ) := by
  change fderiv ℝ (Complex.ofRealCLM ∘ φ) x (EuclideanSpace.single k (1 : ℝ)) = _
  rw [fderiv_comp x Complex.ofRealCLM.differentiableAt
    (hφ.2.1.differentiable (by simp)).differentiableAt]
  simp only [ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  rfl

private lemma memLp_coord {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {μ : Measure Euclid3}
    {f : Euclid3 → EuclideanSpace ℂ ι} (hf : MemLp f p μ) (i : ι) :
    MemLp (fun x ↦ f x i) p μ :=
  hf.norm.mono'
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) i).comp_aestronglyMeasurable
      hf.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using PiLp.norm_apply_le (f x) i)

private lemma lpNorm_coord_le {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {μ : Measure Euclid3}
    {f : Euclid3 → EuclideanSpace ℂ ι} (hf : MemLp f p μ) (i : ι) :
    lpNorm (fun x ↦ f x i) p μ ≤ lpNorm f p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_lt_top.ne
    (eLpNorm_mono (memLp_coord hf i).aestronglyMeasurable fun x ↦ PiLp.norm_apply_le (f x) i)

private lemma lpNorm_add_le' {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : Euclid3 → E} (hf : MemLp f p μ) (hg : MemLp g p μ) :
    lpNorm (fun x ↦ f x + g x) p μ ≤ lpNorm f p μ + lpNorm g p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm,
    ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (f := f) (g := g) hp)

private lemma lpNorm_sub_le' {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : Euclid3 → E} (hf : MemLp f p μ) (hg : MemLp g p μ) :
    lpNorm (fun x ↦ f x - g x) p μ ≤ lpNorm f p μ + lpNorm g p μ := by
  have h := lpNorm_add_le' hp hf hg.neg
  simpa only [sub_eq_add_neg, Pi.neg_apply, lpNorm, eLpNorm_neg] using h

private lemma lpNorm_const_mul_eq {μ : Measure Euclid3} {p : ℝ≥0∞} (c : ℂ)
    (f : Euclid3 → ℂ) :
    lpNorm (fun x ↦ c * f x) p μ = ‖c‖ * lpNorm f p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm,
    show (fun x ↦ c * f x) = c • f from rfl, eLpNorm_const_smul, ENNReal.toReal_mul,
    ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg c)]

private lemma norm_toLp_le_sum {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ‖WithLp.toLp 2 v‖ ≤ ∑ i : ι, ‖v i‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
  simpa only [Real.norm_eq_abs, sq_abs] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i : ι ↦ ‖v i‖)
      (fun _ _ ↦ norm_nonneg _)

private lemma aestronglyMeasurable_toLp {ι : Type*} [Finite ι] {μ : Measure Euclid3}
    {g : ι → Euclid3 → ℂ} (hg : ∀ i, AEStronglyMeasurable (g i) μ) :
    AEStronglyMeasurable (fun x ↦ WithLp.toLp 2 fun i ↦ g i x) μ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let e (i : ι) : EuclideanSpace ℂ ι :=
    PiLp.single (p := 2) (β := fun _ : ι ↦ ℂ) i (1 : ℂ)
  have hsum : ∀ s : Finset ι,
      AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, g i x • e i) μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [aestronglyMeasurable_const]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((hg a).smul_const (e a)).add ih
  refine (hsum Finset.univ).congr (Eventually.of_forall fun x ↦ ?_)
  ext j
  simp [e, Pi.single_apply]

private lemma memLp_toLp_of_coord {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    {μ : Measure Euclid3} {g : ι → Euclid3 → ℂ} (hg : ∀ i, MemLp (g i) p μ) :
    MemLp (fun x ↦ WithLp.toLp 2 fun i ↦ g i x) p μ := by
  have hmeas := aestronglyMeasurable_toLp fun i ↦ (hg i).aestronglyMeasurable
  have hsum : MemLp (fun x ↦ ∑ i : ι, ‖g i x‖) p μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hg i).norm
  exact hsum.mono' hmeas (Eventually.of_forall fun x ↦ norm_toLp_le_sum (fun i ↦ g i x))

private lemma lpNorm_toLp_le_sum {ι : Type*} [Fintype ι] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {μ : Measure Euclid3} {g : ι → Euclid3 → ℂ} (hg : ∀ i, MemLp (g i) p μ) :
    lpNorm (fun x ↦ WithLp.toLp 2 fun i ↦ g i x) p μ ≤ ∑ i : ι, lpNorm (g i) p μ := by
  have h1 : eLpNorm (fun x ↦ WithLp.toLp 2 fun i ↦ g i x) p μ ≤
      ∑ i : ι, eLpNorm (g i) p μ := by
    calc eLpNorm (fun x ↦ WithLp.toLp 2 fun i ↦ g i x) p μ
        ≤ eLpNorm (fun x ↦ ∑ i : ι, ‖g i x‖) p μ :=
          eLpNorm_mono (memLp_toLp_of_coord hg).aestronglyMeasurable fun x ↦ by
            rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
            exact norm_toLp_le_sum (fun i ↦ g i x)
      _ ≤ ∑ i : ι, eLpNorm (fun x ↦ ‖g i x‖) p μ := by
          have hfun : (fun x ↦ ∑ i : ι, ‖g i x‖) = ∑ i : ι, fun x ↦ ‖g i x‖ :=
            funext fun x ↦ (Finset.sum_apply x Finset.univ (fun i x ↦ ‖g i x‖)).symm
          rw [hfun]
          exact eLpNorm_sum_le hp
      _ = ∑ i : ι, eLpNorm (g i) p μ := by
          refine Finset.sum_congr rfl fun i _ ↦ eLpNorm_norm (g i) (hg i).aestronglyMeasurable
  rw [← toReal_eLpNorm]
  calc (eLpNorm (fun x ↦ WithLp.toLp 2 fun i ↦ g i x) p μ).toReal
      ≤ (∑ i : ι, eLpNorm (g i) p μ).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun i _ ↦ (hg i).eLpNorm_lt_top).ne h1
    _ = ∑ i : ι, lpNorm (g i) p μ := by
        rw [ENNReal.toReal_sum fun i _ ↦ (hg i).eLpNorm_lt_top.ne]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [toReal_eLpNorm]

end DistributionalPredicates

/-! ### Section 2: Riesz–Hessian Compatibility and Distributional Fourier Identities -/

section RieszHessianIdentities

private lemma star_rieszHessSym_toLp (k l : Fin 3) :
    star ((memLp_top_rieszHessSym k l).toLp (rieszHessSym k l)) =
      (memLp_top_rieszHessSym k l).toLp (rieszHessSym k l) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star ((memLp_top_rieszHessSym k l).toLp (rieszHessSym k l)),
    (memLp_top_rieszHessSym k l).coeFn_toLp] with ξ h1 h2
  rw [h1, Pi.star_apply, h2, rieszHessSym_apply]
  simp [Complex.conj_ofReal]

/-- Sesquilinear duality for `wholeSpaceRieszHess` on $L^q(\mathbb{R}^3)$ against Schwartz test
functions. -/
theorem integral_wholeSpaceRieszHess_mul_schwartz {q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] (k l : Fin 3)
    (f : Lp ℂ (ENNReal.ofReal q) (volume : Measure Euclid3)) (ψ : 𝓢(Euclid3, ℂ)) :
    let hp : (1 : ℝ≥0∞) < ENNReal.ofReal q :=
      ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hq)).mpr hq
    ∫ x : Euclid3,
        wholeSpaceRieszHess hp ENNReal.ofReal_ne_top k l f x * star (ψ x) =
      ∫ x : Euclid3,
        f x * star (Lp.fourierMultiplierCLM ℂ
          ((memLp_top_rieszHessSym k l).toLp (rieszHessSym k l)) (ψ.toLp 2 volume) x) := by
  intro hp
  let p := ENNReal.ofReal q
  let q' : ℝ := q / (q - 1)
  have hq' : 1 < q' := by
    have hqm : 0 < q - 1 := by linarith
    rw [one_lt_div hqm]; linarith
  let p' := ENNReal.ofReal q'
  have : Fact (1 ≤ p') := ⟨(ofReal_q_gt_one hq').le⟩
  have hp' : (1 : ℝ≥0∞) < p' := ofReal_q_gt_one hq'
  let T := wholeSpaceRieszHess hp ENNReal.ofReal_ne_top k l
  let T' := wholeSpaceRieszHess hp' ENNReal.ofReal_ne_top k l
  let m := (memLp_top_rieszHessSym k l).toLp (rieszHessSym k l)
  have hT'_ae :
      T' (ψ.toLp p' volume) =ᵐ[volume] Lp.fourierMultiplierCLM ℂ m (ψ.toLp 2 volume) :=
    wholeSpaceRieszHess_schwartz hp' ENNReal.ofReal_ne_top k l ψ
  have hmem_rhs :
      MemLp (fun x : Euclid3 ↦ star (Lp.fourierMultiplierCLM ℂ m (ψ.toLp 2 volume) x))
        p' volume := by
    have h1 : MemLp (fun x : Euclid3 ↦ star (T' (ψ.toLp p' volume) x)) p' volume :=
      (Lp.memLp (T' (ψ.toLp p' volume))).star
    exact h1.ae_eq (hT'_ae.mono fun _ hx ↦ congrArg star hx)
  have hcontL : Continuous (fun g : Lp ℂ p (volume : Measure Euclid3) ↦
      ∫ x : Euclid3, T g x * star (ψ x)) :=
    (continuous_integral_mul_lp hq (ψ.memLp p' volume).star).comp T.continuous
  have hcontR : Continuous (fun g : Lp ℂ p (volume : Measure Euclid3) ↦
      ∫ x : Euclid3, g x * star (Lp.fourierMultiplierCLM ℂ m (ψ.toLp 2 volume) x)) :=
    continuous_integral_mul_lp hq hmem_rhs
  have hd : DenseRange (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure Euclid3)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofReal_ne_top
  have heq : (fun g : Lp ℂ p (volume : Measure Euclid3) ↦
      ∫ x : Euclid3, T g x * star (ψ x)) =
      fun g : Lp ℂ p (volume : Measure Euclid3) ↦
        ∫ x : Euclid3, g x * star (Lp.fourierMultiplierCLM ℂ m (ψ.toLp 2 volume) x) :=
    hd.equalizer hcontL hcontR (funext fun φ ↦ by
      dsimp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
      have hdual := integral_inner_lpMultiplierCLM_schwartz (p := p) (p' := p') m
        (wholeSpaceRieszHess_schwartz hp ENNReal.ofReal_ne_top k l)
        (fun η ↦ by
          rw [star_rieszHessSym_toLp]
          exact wholeSpaceRieszHess_schwartz hp' ENNReal.ofReal_ne_top k l η) φ ψ
      have hconj := congrArg (starRingEnd ℂ) hdual
      rw [← Complex.conjCLE_apply, ← Complex.conjCLE_apply,
        ← Complex.conjCLE.integral_comp_comm, ← Complex.conjCLE.integral_comp_comm] at hconj
      refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans
        (hconj.trans (integral_congr_ae ?_))
      · dsimp only [T]
        simp [RCLike.inner_apply, mul_comm]
      · filter_upwards [φ.coeFn_toLp p volume, hT'_ae] with x hφx hTx
        rw [hφx, hTx]
        simp [RCLike.inner_apply, mul_comm])
  exact congrFun heq f

/-- Unconditional $L^q$–$L^r$ compatibility of `wholeSpaceRieszHess`. -/
theorem wholeSpaceRieszHess_compat {q r : ℝ} (hq : 1 < q) (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal r)] (k l : Fin 3)
    {f : Euclid3 → ℂ}
    (hfq : MemLp f (ENNReal.ofReal q) (volume : Measure Euclid3))
    (hfr : MemLp f (ENNReal.ofReal r) (volume : Measure Euclid3)) :
    let hpq : (1 : ℝ≥0∞) < ENNReal.ofReal q :=
      ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hq)).mpr hq
    let hpr : (1 : ℝ≥0∞) < ENNReal.ofReal r :=
      ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hr)).mpr hr
    wholeSpaceRieszHess hpq ENNReal.ofReal_ne_top k l (hfq.toLp f) =ᵐ[volume]
      wholeSpaceRieszHess hpr ENNReal.ofReal_ne_top k l (hfr.toLp f) := by
  intro hpq hpr
  let vq := wholeSpaceRieszHess hpq ENNReal.ofReal_ne_top k l (hfq.toLp f)
  let vr := wholeSpaceRieszHess hpr ENNReal.ofReal_ne_top k l (hfr.toLp f)
  have hloc : LocallyIntegrable (fun x : Euclid3 ↦ vq x - vr x) (volume : Measure Euclid3) :=
    ((Lp.memLp vq).locallyIntegrable hpq.le).sub ((Lp.memLp vr).locallyIntegrable hpr.le)
  have hzero := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hloc.locallyIntegrableOn Set.univ) fun φ hφ_cd hφ_cs _ ↦ by
      have hφ : IsSmoothCompactSupportedOn Set.univ φ := ⟨hφ_cs, hφ_cd, subset_univ _⟩
      set ψ := realTestToSchwartz hφ
      have hstar (x : Euclid3) : star (ψ x) = ψ x := by
        simp [ψ, realTestToSchwartz_apply, Complex.conj_ofReal]
      have hq_id := integral_wholeSpaceRieszHess_mul_schwartz hq k l (hfq.toLp f) ψ
      have hr_id := integral_wholeSpaceRieszHess_mul_schwartz hr k l (hfr.toLp f) ψ
      have hiq := (norm_integral_mul_le_lpNorm_mul hq (Lp.memLp vq) (ψ.memLp _ volume)).1
      have hir := (norm_integral_mul_le_lpNorm_mul hr (Lp.memLp vr) (ψ.memLp _ volume)).1
      have hsmul : (fun x : Euclid3 ↦ φ x • (vq x - vr x)) =
          fun x ↦ vq x * ψ x - vr x * ψ x := by
        ext x; simp [ψ, realTestToSchwartz_apply, Complex.real_smul]; ring
      rw [hsmul, integral_sub hiq hir]
      have heq_q : ∫ x : Euclid3, vq x * ψ x = ∫ x : Euclid3, vq x * star (ψ x) :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hstar x])
      have heq_r : ∫ x : Euclid3, vr x * ψ x = ∫ x : Euclid3, vr x * star (ψ x) :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hstar x])
      rw [heq_q, heq_r, hq_id, hr_id]
      have hf_eq : ∫ x : Euclid3, (hfq.toLp f) x *
            star (Lp.fourierMultiplierCLM ℂ
              ((memLp_top_rieszHessSym k l).toLp (rieszHessSym k l)) (ψ.toLp 2 volume) x) =
          ∫ x : Euclid3, (hfr.toLp f) x *
            star (Lp.fourierMultiplierCLM ℂ
              ((memLp_top_rieszHessSym k l).toLp (rieszHessSym k l)) (ψ.toLp 2 volume) x) :=
        integral_congr_ae <| by
          filter_upwards [hfq.coeFn_toLp, hfr.coeFn_toLp] with x h1 h2; rw [h1, h2]
      rw [hf_eq, sub_self]
  exact hzero.mono fun x hx ↦ sub_eq_zero.mp (hx (mem_univ x))

private lemma integral_rieszHess_schwartz_eq_fourier {q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] (a m b : Fin 3)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ)
    (ψ : 𝓢(Euclid3, ℂ)) :
    let hp : (1 : ℝ≥0∞) < ENNReal.ofReal q :=
      ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hq)).mpr hq
    let dΦ : 𝓢(Euclid3, ℂ) :=
      LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) (realTestToSchwartz hφ)
    ∫ x : Euclid3,
        wholeSpaceRieszHess hp ENNReal.ofReal_ne_top a m (ψ.toLp (ENNReal.ofReal q) volume) x *
          (partialDerivReal b φ x : ℂ) =
      ∫ ξ : Euclid3,
        rieszHessSym a m ξ * ⟪𝓕 dΦ ξ, 𝓕 (ψ.toLp 2 volume) ξ⟫_ℂ := by
  intro hp dΦ
  have hlhs :
      ∫ x : Euclid3,
        wholeSpaceRieszHess hp ENNReal.ofReal_ne_top a m (ψ.toLp (ENNReal.ofReal q) volume) x *
          (partialDerivReal b φ x : ℂ) =
        ⟪dΦ.toLp 2 volume,
          Lp.fourierMultiplierCLM ℂ ((memLp_top_rieszHessSym a m).toLp (rieszHessSym a m))
            (ψ.toLp 2 volume)⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [wholeSpaceRieszHess_schwartz hp ENNReal.ofReal_ne_top a m ψ,
      dΦ.coeFn_toLp 2 volume] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, lineDerivOp_realTestToSchwartz hφ b x, Complex.conj_ofReal,
      mul_comm]
  rw [hlhs, Lp.inner_fourierMultiplierCLM_apply]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_top_rieszHessSym a m).coeFn_toLp,
    (SchwartzMap.toLp_fourier_eq (f := dΦ) ▸ (𝓕 dΦ).coeFn_toLp 2 volume)] with ξ hm hfd
  rw [hfd, hm]

private lemma norm_rieszHessSym_le_one (k l : Fin 3) (ξ : Euclid3) :
    ‖rieszHessSym k l ξ‖ ≤ 1 := by
  rw [rieszHessSym_apply, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  by_cases h0 : ‖ξ‖ = 0
  · simp [h0]
  · rw [div_le_one (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))), sq]
    exact mul_le_mul (PiLp.norm_apply_le ξ k) (PiLp.norm_apply_le ξ l) (norm_nonneg _)
      (norm_nonneg _)

/-- Divergence-projection Fourier identity for `wholeSpaceRieszHess`:
$\sum_j \int (R_{j,m} f)(x) \partial_j \varphi(x) \, dx = \int f(x) \partial_m \varphi(x) \, dx$. -/
theorem integral_sum_wholeSpaceRieszHess_mul_partialDeriv {q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] (m : Fin 3)
    (f : Lp ℂ (ENNReal.ofReal q) (volume : Measure Euclid3))
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    let hp : (1 : ℝ≥0∞) < ENNReal.ofReal q :=
      ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hq)).mpr hq
    ∑ j : Fin 3, ∫ x : Euclid3,
        wholeSpaceRieszHess hp ENNReal.ofReal_ne_top j m f x * (partialDerivReal j φ x : ℂ) =
      ∫ x : Euclid3, f x * (partialDerivReal m φ x : ℂ) := by
  intro hp
  let p := ENNReal.ofReal q
  let dΦ (j : Fin 3) : 𝓢(Euclid3, ℂ) :=
    LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) (realTestToSchwartz hφ)
  have hdΦ_eq (j : Fin 3) (x : Euclid3) : dΦ j x = (partialDerivReal j φ x : ℂ) :=
    lineDerivOp_realTestToSchwartz hφ j x
  have hcont_j (j : Fin 3) : Continuous (fun g : Lp ℂ p (volume : Measure Euclid3) ↦
      ∫ x : Euclid3,
        wholeSpaceRieszHess hp ENNReal.ofReal_ne_top j m g x * (partialDerivReal j φ x : ℂ)) :=
    (continuous_integral_mul_lp hq
      ((dΦ j).memLp _ volume |>.ae_eq (Eventually.of_forall (hdΦ_eq j)))).comp
      (wholeSpaceRieszHess hp ENNReal.ofReal_ne_top j m).continuous
  have hcontL : Continuous (fun g : Lp ℂ p (volume : Measure Euclid3) ↦
      ∑ j : Fin 3, ∫ x : Euclid3,
        wholeSpaceRieszHess hp ENNReal.ofReal_ne_top j m g x *
          (partialDerivReal j φ x : ℂ)) := by
    simp_rw [Fin.sum_univ_three]
    exact ((hcont_j 0).add (hcont_j 1)).add (hcont_j 2)
  have hcontR : Continuous (fun g : Lp ℂ p (volume : Measure Euclid3) ↦
      ∫ x : Euclid3, g x * (partialDerivReal m φ x : ℂ)) :=
    continuous_integral_mul_lp hq
      ((dΦ m).memLp _ volume |>.ae_eq (Eventually.of_forall (hdΦ_eq m)))
  have hd : DenseRange (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure Euclid3)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofReal_ne_top
  have heq : (fun g : Lp ℂ p (volume : Measure Euclid3) ↦
      ∑ j : Fin 3, ∫ x : Euclid3,
        wholeSpaceRieszHess hp ENNReal.ofReal_ne_top j m g x * (partialDerivReal j φ x : ℂ)) =
      fun g : Lp ℂ p (volume : Measure Euclid3) ↦
        ∫ x : Euclid3, g x * (partialDerivReal m φ x : ℂ) :=
    hd.equalizer hcontL hcontR (funext fun ψ ↦ by
      dsimp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
      have hrhs :
          ∫ x : Euclid3, (ψ.toLp p volume) x * (partialDerivReal m φ x : ℂ) =
            ∫ ξ : Euclid3, ⟪𝓕 (dΦ m) ξ, 𝓕 (ψ.toLp 2 volume) ξ⟫_ℂ := by
        have h1 : ∫ x : Euclid3, (ψ.toLp p volume) x * (partialDerivReal m φ x : ℂ) =
            ⟪(dΦ m).toLp 2 volume, ψ.toLp 2 volume⟫_ℂ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [ψ.coeFn_toLp p volume, ψ.coeFn_toLp 2 volume,
            (dΦ m).coeFn_toLp 2 volume] with x h1 h2 h3
          rw [h1, h2, h3, RCLike.inner_apply, hdΦ_eq m x, Complex.conj_ofReal, mul_comm]
        rw [h1, ← Lp.inner_fourier_eq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards
          [(SchwartzMap.toLp_fourier_eq (f := dΦ m) ▸ (𝓕 (dΦ m)).coeFn_toLp 2 volume)]
          with ξ hfd
        rw [hfd]
      have hint_j (j : Fin 3) :
          Integrable (fun ξ : Euclid3 ↦ rieszHessSym j m ξ *
            ⟪𝓕 (dΦ j) ξ, 𝓕 (ψ.toLp 2 volume) ξ⟫_ℂ) volume := by
        have h1 : MemLp (fun ξ : Euclid3 ↦ 𝓕 (dΦ j) ξ) 2 volume :=
          (𝓕 (dΦ j)).memLp 2 volume
        have h2 : MemLp (fun ξ : Euclid3 ↦
            rieszHessSym j m ξ * 𝓕 (ψ.toLp 2 volume) ξ) 2 volume :=
          (Lp.memLp (𝓕 (ψ.toLp 2 volume))).norm.mono'
            ((memLp_top_rieszHessSym j m).aestronglyMeasurable.mul
              (Lp.memLp (𝓕 (ψ.toLp 2 volume))).aestronglyMeasurable)
            (Eventually.of_forall fun ξ ↦ by
              rw [norm_mul]
              exact mul_le_of_le_one_left (norm_nonneg _) (norm_rieszHessSym_le_one j m ξ))
        exact (L2.integrable_inner (h1.toLp _) (h2.toLp _)).congr <| by
          filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with ξ ha hb
          rw [ha, hb, ← smul_eq_mul, inner_smul_right]
      have hsum_f :
          (∑ j : Fin 3, ∫ x : Euclid3,
              wholeSpaceRieszHess hp ENNReal.ofReal_ne_top j m (ψ.toLp p volume) x *
                (partialDerivReal j φ x : ℂ)) =
            ∑ j : Fin 3, ∫ ξ : Euclid3,
              rieszHessSym j m ξ * ⟪𝓕 (dΦ j) ξ, 𝓕 (ψ.toLp 2 volume) ξ⟫_ℂ :=
        Finset.sum_congr rfl fun j _ ↦ integral_rieszHess_schwartz_eq_fourier hq j m j hφ ψ
      rw [hsum_f, ← integral_finsetSum Finset.univ fun j _ ↦ hint_j j, hrhs]
      refine integral_congr_ae ?_
      have hne0 : ∀ᵐ ξ : Euclid3 ∂volume, ξ ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hne0] with ξ hξ_ne
      have hnorm_ne : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ_ne))
      have hsum_sq : ∑ j : Fin 3, (ξ j : ℂ) * (ξ j : ℂ) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        push_cast
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hf_d (j : Fin 3) : 𝓕 (dΦ j) ξ =
          (2 * Real.pi * Complex.I * (ξ j : ℂ)) • 𝓕 (realTestToSchwartz hφ) ξ := by
        dsimp only [dΦ]
        rw [SchwartzMap.fourier_lineDerivOp_apply, EuclideanSpace.inner_single_right, one_mul]
        congr 1
      simp_rw [hf_d, inner_smul_left, rieszHessSym_apply]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      have hcoeff :
          (∑ j : Fin 3,
              ((ξ j : ℂ) * (ξ m : ℂ) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)) *
                (2 * (Real.pi : ℂ) * -Complex.I * (ξ j : ℂ))) =
            2 * (Real.pi : ℂ) * -Complex.I * (ξ m : ℂ) := by
        calc (∑ j : Fin 3,
                ((ξ j : ℂ) * (ξ m : ℂ) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)) *
                  (2 * (Real.pi : ℂ) * -Complex.I * (ξ j : ℂ)))
            = (2 * (Real.pi : ℂ) * -Complex.I * (ξ m : ℂ) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)) *
                (∑ j : Fin 3, (ξ j : ℂ) * (ξ j : ℂ)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = _ := by rw [hsum_sq]; field_simp [hnorm_ne]
      have hfactor :
          (∑ j : Fin 3,
              ((ξ j : ℂ) * (ξ m : ℂ) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)) *
                (2 * (Real.pi : ℂ) * -Complex.I * (ξ j : ℂ) *
                  ⟪𝓕 (realTestToSchwartz hφ) ξ, 𝓕 (ψ.toLp 2 volume) ξ⟫_ℂ)) =
            (∑ j : Fin 3,
              ((ξ j : ℂ) * (ξ m : ℂ) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)) *
                (2 * (Real.pi : ℂ) * -Complex.I * (ξ j : ℂ))) *
              ⟪𝓕 (realTestToSchwartz hφ) ξ, 𝓕 (ψ.toLp 2 volume) ξ⟫_ℂ := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfactor, hcoeff])
  exact congrFun heq f

/-- Curl-free Fourier identity for `wholeSpaceRieszHess`:
$\int (R_{k,m} f)(x) \partial_l \varphi(x) \, dx =
\int (R_{l,m} f)(x) \partial_k \varphi(x) \, dx$. -/
theorem integral_wholeSpaceRieszHess_curl_eq {q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] (k l m : Fin 3)
    (f : Lp ℂ (ENNReal.ofReal q) (volume : Measure Euclid3))
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    let hp : (1 : ℝ≥0∞) < ENNReal.ofReal q :=
      ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hq)).mpr hq
    ∫ x : Euclid3,
        wholeSpaceRieszHess hp ENNReal.ofReal_ne_top k m f x * (partialDerivReal l φ x : ℂ) =
      ∫ x : Euclid3,
        wholeSpaceRieszHess hp ENNReal.ofReal_ne_top l m f x * (partialDerivReal k φ x : ℂ) := by
  intro hp
  let p := ENNReal.ofReal q
  let dΦ (j : Fin 3) : 𝓢(Euclid3, ℂ) :=
    LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) (realTestToSchwartz hφ)
  have hdΦ_eq (j : Fin 3) (x : Euclid3) : dΦ j x = (partialDerivReal j φ x : ℂ) :=
    lineDerivOp_realTestToSchwartz hφ j x
  have hcont (a b : Fin 3) : Continuous (fun g : Lp ℂ p (volume : Measure Euclid3) ↦
      ∫ x : Euclid3,
        wholeSpaceRieszHess hp ENNReal.ofReal_ne_top a m g x * (partialDerivReal b φ x : ℂ)) :=
    (continuous_integral_mul_lp hq
      ((dΦ b).memLp _ volume |>.ae_eq (Eventually.of_forall (hdΦ_eq b)))).comp
      (wholeSpaceRieszHess hp ENNReal.ofReal_ne_top a m).continuous
  have hd : DenseRange (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure Euclid3)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofReal_ne_top
  have heq : (fun g : Lp ℂ p (volume : Measure Euclid3) ↦
      ∫ x : Euclid3,
        wholeSpaceRieszHess hp ENNReal.ofReal_ne_top k m g x * (partialDerivReal l φ x : ℂ)) =
      fun g : Lp ℂ p (volume : Measure Euclid3) ↦
        ∫ x : Euclid3,
          wholeSpaceRieszHess hp ENNReal.ofReal_ne_top l m g x * (partialDerivReal k φ x : ℂ) :=
    hd.equalizer (hcont k l) (hcont l k) (funext fun ψ ↦ by
      dsimp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
      rw [integral_rieszHess_schwartz_eq_fourier hq k m l hφ ψ,
        integral_rieszHess_schwartz_eq_fourier hq l m k hφ ψ]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      have hf_d (j : Fin 3) : 𝓕 (dΦ j) ξ =
          (2 * Real.pi * Complex.I * (ξ j : ℂ)) • 𝓕 (realTestToSchwartz hφ) ξ := by
        dsimp only [dΦ]
        rw [SchwartzMap.fourier_lineDerivOp_apply, EuclideanSpace.inner_single_right, one_mul]
        congr 1
      change rieszHessSym k m ξ * ⟪𝓕 (dΦ l) ξ, 𝓕 (ψ.toLp 2 volume) ξ⟫_ℂ =
        rieszHessSym l m ξ * ⟪𝓕 (dΦ k) ξ, 𝓕 (ψ.toLp 2 volume) ξ⟫_ℂ
      rw [hf_d l, hf_d k, inner_smul_left, inner_smul_left]
      simp only [rieszHessSym_apply, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      ring)
  exact congrFun heq f

end RieszHessianIdentities

/-! ### Section 3: Whole-Space Stokes Resolvent Uniqueness, Solver, and A Priori Estimate -/

section WholeSpaceStokesResolvent

/-- **Whole-space 3D Stokes resolvent uniqueness**: any $W^{2,q}(\mathbb{R}^3)$ velocity field $u$
and curl-free $Dp \in L^q(\mathbb{R}^3; \mathbb{C}^3)$ ($1 < q < \infty$, $\mathrm{Re}\,\lambda>0$)
solving $(\lambda - \Delta) u + Dp = 0$ and $\mathrm{div}\, u = 0$ vanishes almost everywhere. -/
theorem ae_eq_zero_of_wholeSpace_stokes {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    {Dp : Euclid3 → Vec3C}
    (hhess : HasWeakSpatialHessVec Set.univ u Du D2u) (hcurl : IsCurlFreeOn Set.univ Dp)
    (hu : MemLp u (ENNReal.ofReal q) (volume : Measure Euclid3))
    (hDu : MemLp Du (ENNReal.ofReal q) (volume : Measure Euclid3))
    (hD2u : MemLp D2u (ENNReal.ofReal q) (volume : Measure Euclid3))
    (hDp : MemLp Dp (ENNReal.ofReal q) (volume : Measure Euclid3))
    (hmom : (fun x ↦ lam • u x - laplacianOfHess (D2u x) + Dp x) =ᵐ[volume] 0)
    (hdiv : (fun x ↦ divOfGrad (Du x)) =ᵐ[volume] 0) :
    u =ᵐ[volume] 0 ∧ Du =ᵐ[volume] 0 ∧ D2u =ᵐ[volume] 0 ∧ Dp =ᵐ[volume] 0 := by
  have hDp_zero : ∀ k : Fin 3, (fun x ↦ Dp x k) =ᵐ[volume] 0 := fun k ↦ by
    refine ae_eq_zero_of_harmonic_memLp hq (memLp_coord hDp k) fun φ hφ ↦ ?_
    have hint_Dp (a : Fin 3) (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn Set.univ ψ) :
        Integrable (fun x : Euclid3 ↦ Dp x a * (ψ x : ℂ)) volume :=
      (norm_integral_mul_le_lpNorm_mul hq (memLp_coord hDp a) (memLp_ofReal_test (q := q) hψ)).1
    have hsplit : (fun x : Euclid3 ↦ Dp x k *
          ∑ l : Fin 3,
            (multiIndexPartialDeriv (unitMultiIndex l + unitMultiIndex l) φ x : ℂ)) =
        fun x ↦ ∑ l : Fin 3,
          Dp x k * (partialDerivReal l (partialDerivReal l φ) x : ℂ) := by
      ext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      congr 2
      rw [multiIndexPartialDeriv_add _ _ hφ.2.1, multiIndexPartialDeriv_unitMultiIndex,
        multiIndexPartialDeriv_unitMultiIndex]
    rw [hsplit, integral_finsetSum Finset.univ fun l _ ↦
      hint_Dp k _ ((hφ.partialDerivReal l).partialDerivReal l)]
    have hstep1 (l : Fin 3) :
        ∫ x : Euclid3, Dp x k * (partialDerivReal l (partialDerivReal l φ) x : ℂ) =
          ∫ x : Euclid3, Dp x l * (partialDerivReal l (partialDerivReal k φ) x : ℂ) := by
      have hc := hcurl k l (partialDerivReal l φ) (hφ.partialDerivReal l)
      rw [Measure.restrict_univ] at hc
      rw [hc]
      congr 1; ext x; congr 2
      rw [← multiIndexPartialDeriv_unitMultiIndex k,
        ← multiIndexPartialDeriv_unitMultiIndex l φ,
        ← multiIndexPartialDeriv_add _ _ hφ.2.1, add_comm (unitMultiIndex k) (unitMultiIndex l),
        multiIndexPartialDeriv_add _ _ hφ.2.1, multiIndexPartialDeriv_unitMultiIndex,
        multiIndexPartialDeriv_unitMultiIndex]
    simp_rw [hstep1]
    set ψ := partialDerivReal k φ
    have hψ : IsSmoothCompactSupportedOn Set.univ ψ := hφ.partialDerivReal k
    have hDp_eq (l : Fin 3) :
        (fun x : Euclid3 ↦ Dp x l) =ᵐ[volume]
          fun x ↦ -(lam * u x l - ∑ m : Fin 3, D2u x (l, m, m)) := by
      filter_upwards [hmom] with x hx
      have hxl : (lam • u x - laplacianOfHess (D2u x) + Dp x) l = 0 := by rw [hx]; rfl
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        laplacianOfHess_apply] at hxl
      linear_combination hxl
    have hint_u (l : Fin 3) (η : Euclid3 → ℝ) (hη : IsSmoothCompactSupportedOn Set.univ η) :
        Integrable (fun x : Euclid3 ↦ u x l * (η x : ℂ)) volume :=
      (norm_integral_mul_le_lpNorm_mul hq (memLp_coord hu l) (memLp_ofReal_test (q := q) hη)).1
    have hint_Du (l : Fin 3) (η : Euclid3 → ℝ) (hη : IsSmoothCompactSupportedOn Set.univ η) :
        Integrable (fun x : Euclid3 ↦ Du x (l, l) * (η x : ℂ)) volume :=
      (norm_integral_mul_le_lpNorm_mul hq (memLp_coord hDu (l, l))
        (memLp_ofReal_test (q := q) hη)).1
    have hint_D2u (l m : Fin 3) (η : Euclid3 → ℝ)
        (hη : IsSmoothCompactSupportedOn Set.univ η) :
        Integrable (fun x : Euclid3 ↦ D2u x (l, m, m) * (η x : ℂ)) volume :=
      (norm_integral_mul_le_lpNorm_mul hq (memLp_coord hD2u (l, m, m))
        (memLp_ofReal_test (q := q) hη)).1
    have hterm_l (l : Fin 3) :
        ∫ x : Euclid3, Dp x l * (partialDerivReal l ψ x : ℂ) =
          lam * (∫ x : Euclid3, Du x (l, l) * (ψ x : ℂ)) -
            ∑ m : Fin 3, ∫ x : Euclid3, Du x (l, l) *
              (multiIndexPartialDeriv (unitMultiIndex m + unitMultiIndex m) ψ x : ℂ) := by
      have heq1 : ∫ x : Euclid3, Dp x l * (partialDerivReal l ψ x : ℂ) =
          -lam * (∫ x : Euclid3, u x l * (partialDerivReal l ψ x : ℂ)) +
            ∑ m : Fin 3, ∫ x : Euclid3, D2u x (l, m, m) * (partialDerivReal l ψ x : ℂ) := by
        have hcongr : ∫ x : Euclid3, Dp x l * (partialDerivReal l ψ x : ℂ) =
            ∫ x : Euclid3, (-(lam * (u x l * (partialDerivReal l ψ x : ℂ))) +
              ∑ m : Fin 3, D2u x (l, m, m) * (partialDerivReal l ψ x : ℂ)) :=
          integral_congr_ae <| by
            filter_upwards [hDp_eq l] with x hx
            rw [hx]; simp only [neg_sub, sub_mul, Finset.sum_mul]; ring
        have hneg_int : Integrable (fun x : Euclid3 ↦
            -(lam * (u x l * (partialDerivReal l ψ x : ℂ)))) volume :=
          ((hint_u l _ (hψ.partialDerivReal l)).const_mul lam).neg
        rw [hcongr, integral_add hneg_int
          (integrable_finsetSum Finset.univ fun m _ ↦ hint_D2u l m _ (hψ.partialDerivReal l)),
          integral_neg, integral_const_mul,
          integral_finsetSum Finset.univ fun m _ ↦ hint_D2u l m _ (hψ.partialDerivReal l)]
        ring
      have hibp_u : ∫ x : Euclid3, u x l * (partialDerivReal l ψ x : ℂ) =
          -(∫ x : Euclid3, Du x (l, l) * (ψ x : ℂ)) := by
        have h1 := (hhess.1 l l).setIntegral_mul_eq hψ
        have habs : multiIndexAbs (unitMultiIndex l) = 1 := by
          simp [multiIndexAbs, unitMultiIndex]
        simp only [Measure.restrict_univ, multiIndexPartialDeriv_unitMultiIndex, habs, pow_one,
          neg_one_mul] at h1
        exact h1
      have hibp_D2 (m : Fin 3) :
          ∫ x : Euclid3, D2u x (l, m, m) * (partialDerivReal l ψ x : ℂ) =
            -(∫ x : Euclid3, Du x (l, l) *
              (multiIndexPartialDeriv (unitMultiIndex m + unitMultiIndex m) ψ x : ℂ)) := by
        have h1 := (hhess.2 l m m).1.setIntegral_mul_eq (hψ.partialDerivReal l)
        have habs2 : multiIndexAbs (unitMultiIndex m + unitMultiIndex m) = 2 := by
          simp [multiIndexAbs, Finset.sum_add_distrib, unitMultiIndex]
        simp only [Measure.restrict_univ, habs2, neg_one_sq, one_mul] at h1
        have hcomm :
            multiIndexPartialDeriv (unitMultiIndex m + unitMultiIndex m) (partialDerivReal l ψ) =
              partialDerivReal l
                (multiIndexPartialDeriv (unitMultiIndex m + unitMultiIndex m) ψ) := by
          rw [← multiIndexPartialDeriv_unitMultiIndex l ψ,
            ← multiIndexPartialDeriv_add _ _ hψ.2.1,
            add_comm (unitMultiIndex m + unitMultiIndex m) (unitMultiIndex l),
            multiIndexPartialDeriv_add _ _ hψ.2.1, multiIndexPartialDeriv_unitMultiIndex]
        rw [← h1, hcomm]
        have h2 := (hhess.1 l l).setIntegral_mul_eq
          (hψ.multiIndexPartialDeriv (unitMultiIndex m + unitMultiIndex m))
        have habs1 : multiIndexAbs (unitMultiIndex l) = 1 := by
          simp [multiIndexAbs, unitMultiIndex]
        simp only [Measure.restrict_univ, multiIndexPartialDeriv_unitMultiIndex, habs1, pow_one,
          neg_one_mul] at h2
        exact h2
      rw [heq1, hibp_u]
      simp_rw [hibp_D2, Finset.sum_neg_distrib]
      ring
    simp_rw [hterm_l, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hdiv_int (η : Euclid3 → ℝ) (hη : IsSmoothCompactSupportedOn Set.univ η) :
        ∑ l : Fin 3, ∫ x : Euclid3, Du x (l, l) * (η x : ℂ) = 0 := by
      rw [← integral_finsetSum Finset.univ fun l _ ↦ hint_Du l η hη]
      refine (integral_congr_ae ?_).trans (MeasureTheory.integral_zero Euclid3 ℂ)
      filter_upwards [hdiv] with x hx
      have hdx : ∑ l : Fin 3, Du x (l, l) = 0 := by simpa [divOfGrad_def] using hx
      rw [← Finset.sum_mul, hdx, zero_mul]
    rw [hdiv_int ψ hψ, mul_zero, zero_sub, Finset.sum_comm]
    simp_rw [hdiv_int _ (hψ.multiIndexPartialDeriv _), Finset.sum_const_zero, neg_zero]
  have hDp_ae : Dp =ᵐ[volume] 0 :=
    (ae_all_iff.mpr hDp_zero).mono fun x hx ↦ by ext k; exact hx k
  have hu_zero : ∀ j : Fin 3, (fun x ↦ u x j) =ᵐ[volume] 0 := fun j ↦ by
    have : Fact (1 ≤ ENNReal.ofReal q) := ⟨(ofReal_q_gt_one hq).le⟩
    obtain ⟨_, _, hrep⟩ := exists_wholeSpace_scalar_apriori hq
    have hf0 : (0 : Euclid3 → ℂ) =ᵐ[volume]
        (fun x ↦ lam * u x j - ∑ k : Fin 3, D2u x (j, k, k)) := by
      filter_upwards [hmom, hDp_ae] with x hmx hpx
      have hxl : (lam • u x - laplacianOfHess (D2u x) + Dp x) j = 0 := by rw [hmx]; rfl
      have hdpj : Dp x j = 0 := by rw [hpx]; rfl
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        laplacianOfHess_apply, hdpj, add_zero] at hxl
      exact hxl.symm
    have hsol := hrep lam hlam (fun x ↦ u x j) (fun k x ↦ Du x (j, k))
      (fun k l x ↦ D2u x (j, k, l)) 0 MemLp.zero (fun k ↦ hhess.1 j k)
      (fun k l ↦ (hhess.2 j k l).1) (memLp_coord hu j) (fun k ↦ memLp_coord hDu (j, k))
      (fun k l ↦ memLp_coord hD2u (j, k, l)) hf0
    have hzero_lp : ((MemLp.zero (p := ENNReal.ofReal q) (μ := (volume : Measure Euclid3))).toLp
        (0 : Euclid3 → ℂ)) = 0 := by
      apply Lp.ext; exact (MemLp.zero.coeFn_toLp).trans (Lp.coeFn_zero ℂ _ _).symm
    have hbase := hsol.1
    rw [hzero_lp, map_zero] at hbase
    exact hbase.trans (Lp.coeFn_zero ℂ _ _)
  have hu_ae : u =ᵐ[volume] 0 :=
    (ae_all_iff.mpr hu_zero).mono fun x hx ↦ by ext j; exact hx j
  have h0 : HasWeakSpatialHessVec Set.univ u 0 0 :=
    (hasWeakSpatialHessVec_zero Set.univ).congr_ae
      (by simpa [Measure.restrict_univ] using hu_ae.symm) EventuallyEq.rfl EventuallyEq.rfl
  obtain ⟨hDu_ae, hD2u_ae⟩ := hhess.ae_eq isOpen_univ h0
  exact ⟨hu_ae, by simpa [Measure.restrict_univ] using hDu_ae,
    by simpa [Measure.restrict_univ] using hD2u_ae, hDp_ae⟩

private lemma ae_eq_of_wholeSpace_stokes {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {F u₁ u₂ : Euclid3 → Vec3C} {Du₁ Du₂ : Euclid3 → Mat3C}
    {D2u₁ D2u₂ : Euclid3 → Hess3C} {Dp₁ Dp₂ : Euclid3 → Vec3C} {g : Euclid3 → ℂ}
    (hhess₁ : HasWeakSpatialHessVec Set.univ u₁ Du₁ D2u₁)
    (hhess₂ : HasWeakSpatialHessVec Set.univ u₂ Du₂ D2u₂)
    (hcurl₁ : IsCurlFreeOn Set.univ Dp₁) (hcurl₂ : IsCurlFreeOn Set.univ Dp₂)
    (hu₁ : MemLp u₁ (ENNReal.ofReal q) volume) (hu₂ : MemLp u₂ (ENNReal.ofReal q) volume)
    (hDu₁ : MemLp Du₁ (ENNReal.ofReal q) volume)
    (hDu₂ : MemLp Du₂ (ENNReal.ofReal q) volume)
    (hD2u₁ : MemLp D2u₁ (ENNReal.ofReal q) volume)
    (hD2u₂ : MemLp D2u₂ (ENNReal.ofReal q) volume)
    (hDp₁ : MemLp Dp₁ (ENNReal.ofReal q) volume)
    (hDp₂ : MemLp Dp₂ (ENNReal.ofReal q) volume)
    (hmom₁ : (fun x ↦ lam • u₁ x - laplacianOfHess (D2u₁ x) + Dp₁ x) =ᵐ[volume] F)
    (hmom₂ : (fun x ↦ lam • u₂ x - laplacianOfHess (D2u₂ x) + Dp₂ x) =ᵐ[volume] F)
    (hdiv₁ : (fun x ↦ divOfGrad (Du₁ x)) =ᵐ[volume] g)
    (hdiv₂ : (fun x ↦ divOfGrad (Du₂ x)) =ᵐ[volume] g) :
    u₁ =ᵐ[volume] u₂ ∧ Du₁ =ᵐ[volume] Du₂ ∧
      D2u₁ =ᵐ[volume] D2u₂ ∧ Dp₁ =ᵐ[volume] Dp₂ := by
  have hcurl_diff : IsCurlFreeOn Set.univ (fun x ↦ Dp₁ x - Dp₂ x) :=
    isCurlFreeOn_sub hcurl₁ hcurl₂
      (fun k l φ hφ ↦ ((norm_integral_mul_le_lpNorm_mul hq (memLp_coord hDp₁ k)
        (memLp_ofReal_test (q := q) (hφ.partialDerivReal l))).1).integrableOn)
      (fun k l φ hφ ↦ ((norm_integral_mul_le_lpNorm_mul hq (memLp_coord hDp₂ k)
        (memLp_ofReal_test (q := q) (hφ.partialDerivReal l))).1).integrableOn)
  have hmom_diff : (fun x ↦ lam • (u₁ x - u₂ x) - laplacianOfHess (D2u₁ x - D2u₂ x) +
      (Dp₁ x - Dp₂ x)) =ᵐ[volume] 0 := by
    filter_upwards [hmom₁, hmom₂] with x h1 h2
    have hsub : (lam • u₁ x - laplacianOfHess (D2u₁ x) + Dp₁ x) -
        (lam • u₂ x - laplacianOfHess (D2u₂ x) + Dp₂ x) = 0 := by rw [h1, h2, sub_self]
    simpa only [Pi.zero_apply, smul_sub, laplacianOfHess_sub, sub_sub_sub_comm,
      add_sub_add_comm] using hsub
  have hdiv_diff : (fun x ↦ divOfGrad (Du₁ x - Du₂ x)) =ᵐ[volume] 0 := by
    filter_upwards [hdiv₁, hdiv₂] with x h1 h2
    rw [Pi.zero_apply, divOfGrad_sub, h1, h2, sub_self]
  obtain ⟨a, b, c, d⟩ := ae_eq_zero_of_wholeSpace_stokes hq hlam
    (hhess₁.sub hhess₂) hcurl_diff (hu₁.sub hu₂) (hDu₁.sub hDu₂)
    (hD2u₁.sub hD2u₂) (hDp₁.sub hDp₂) hmom_diff hdiv_diff
  exact ⟨a.mono fun _ hx ↦ sub_eq_zero.mp hx, b.mono fun _ hx ↦ sub_eq_zero.mp hx,
    c.mono fun _ hx ↦ sub_eq_zero.mp hx, d.mono fun _ hx ↦ sub_eq_zero.mp hx⟩

private lemma wholeSpace_stokes_explicit {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {lam : ℂ} (hlam : 0 < lam.re)
    {F : Euclid3 → Vec3C} {g : Euclid3 → ℂ} {Dg G : Euclid3 → Vec3C}
    (hF : MemLp F (ENNReal.ofReal q) (volume : Measure Euclid3))
    (hg : MemLp g (ENNReal.ofReal q) (volume : Measure Euclid3))
    (hDg : MemLp Dg (ENNReal.ofReal q) (volume : Measure Euclid3))
    (hG : MemLp G (ENNReal.ofReal q) (volume : Measure Euclid3))
    (hgrad_g : HasWeakGradScalarOn Set.univ g Dg)
    (hdiv_G : HasDistributionalDiv Set.univ G g) :
    let hp : (1 : ℝ≥0∞) < ENNReal.ofReal q := ofReal_q_gt_one hq
    let h_lp (m : Fin 3) := ((memLp_coord hF m).sub ((memLp_coord hG m).const_smul lam)).toLp
      (fun x ↦ F x m - lam * G x m)
    let Dp_c (k : Fin 3) : Euclid3 → ℂ := fun x ↦
      (∑ m : Fin 3, wholeSpaceRieszHess hp ENNReal.ofReal_ne_top k m (h_lp m) x) + Dg x k
    let hDp_c (k : Fin 3) : MemLp (Dp_c k) (ENNReal.ofReal q) volume :=
      (memLp_finsetSum Finset.univ fun _ _ ↦ Lp.memLp _).add (memLp_coord hDg k)
    let rhs_lp (j : Fin 3) := ((memLp_coord hF j).sub (hDp_c j)).toLp (fun x ↦ F x j - Dp_c j x)
    let u : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun j ↦
      wholeSpaceResBase hp ENNReal.ofReal_ne_top hlam (rhs_lp j) x
    let Du : Euclid3 → Mat3C := fun x ↦ WithLp.toLp 2 fun jk ↦
      wholeSpaceResGrad hp ENNReal.ofReal_ne_top hlam jk.2 (rhs_lp jk.1) x
    let D2u : Euclid3 → Hess3C := fun x ↦ WithLp.toLp 2 fun jkl ↦
      wholeSpaceResHess hp ENNReal.ofReal_ne_top hlam jkl.2.1 jkl.2.2 (rhs_lp jkl.1) x
    let Dp : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k ↦ Dp_c k x
    HasWeakSpatialHessVec Set.univ u Du D2u ∧
    IsCurlFreeOn Set.univ Dp ∧
    MemLp u (ENNReal.ofReal q) volume ∧
    MemLp Du (ENNReal.ofReal q) volume ∧
    MemLp D2u (ENNReal.ofReal q) volume ∧
    MemLp Dp (ENNReal.ofReal q) volume ∧
    (fun x ↦ lam • u x - laplacianOfHess (D2u x) + Dp x) =ᵐ[volume] F ∧
    (fun x ↦ divOfGrad (Du x)) =ᵐ[volume] g := by
  intro hp h_lp Dp_c hDp_c rhs_lp u Du D2u Dp
  let p := ENNReal.ofReal q
  have hu_mem : MemLp u p volume := memLp_toLp_of_coord fun _ ↦ Lp.memLp _
  have hDu_mem : MemLp Du p volume := memLp_toLp_of_coord fun _ ↦ Lp.memLp _
  have hD2u_mem : MemLp D2u p volume := memLp_toLp_of_coord fun _ ↦ Lp.memLp _
  have hDp_mem : MemLp Dp p volume := memLp_toLp_of_coord hDp_c
  have hu_c (j : Fin 3) (x : Euclid3) :
      u x j = wholeSpaceResBase hp ENNReal.ofReal_ne_top hlam (rhs_lp j) x := by
    simp [u]
  have hDu_c (j k : Fin 3) (x : Euclid3) :
      Du x (j, k) = wholeSpaceResGrad hp ENNReal.ofReal_ne_top hlam k (rhs_lp j) x := by
    simp [Du]
  have hD2u_c (j k l : Fin 3) (x : Euclid3) :
      D2u x (j, k, l) = wholeSpaceResHess hp ENNReal.ofReal_ne_top hlam k l (rhs_lp j) x := by
    simp [D2u]
  have hDp_cc (k : Fin 3) (x : Euclid3) : Dp x k = Dp_c k x := by
    simp [Dp]
  have hhess : HasWeakSpatialHessVec Set.univ u Du D2u := by
    refine ⟨fun j k ↦ ?_, fun j k l ↦ ⟨?_, ?_⟩⟩
    · simpa only [hu_c, hDu_c] using (wholeSpaceRes_weak_derivs hq hlam (rhs_lp j)).1 k
    · simpa only [hu_c, hD2u_c] using (wholeSpaceRes_weak_derivs hq hlam (rhs_lp j)).2.1 k l
    · simpa only [hDu_c, hD2u_c] using (wholeSpaceRes_weak_derivs hq hlam (rhs_lp j)).2.2 k l
  have hcurl : IsCurlFreeOn Set.univ Dp := by
    intro k l φ hφ
    simp only [Measure.restrict_univ]
    have hint_R (a m b : Fin 3) : Integrable (fun x : Euclid3 ↦
        wholeSpaceRieszHess hp ENNReal.ofReal_ne_top a m (h_lp m) x *
          (partialDerivReal b φ x : ℂ)) volume :=
      (norm_integral_mul_le_lpNorm_mul hq (Lp.memLp _)
        (memLp_ofReal_test (q := q) (hφ.partialDerivReal b))).1
    have hint_Dg (a b : Fin 3) : Integrable (fun x : Euclid3 ↦
        Dg x a * (partialDerivReal b φ x : ℂ)) volume :=
      (norm_integral_mul_le_lpNorm_mul hq (memLp_coord hDg a)
        (memLp_ofReal_test (q := q) (hφ.partialDerivReal b))).1
    have hexp (a b : Fin 3) :
        ∫ x : Euclid3, Dp x a * (partialDerivReal b φ x : ℂ) =
          (∑ m : Fin 3, ∫ x : Euclid3,
            wholeSpaceRieszHess hp ENNReal.ofReal_ne_top a m (h_lp m) x *
              (partialDerivReal b φ x : ℂ)) +
            ∫ x : Euclid3, Dg x a * (partialDerivReal b φ x : ℂ) := by
      have h1 : (fun x : Euclid3 ↦ Dp x a * (partialDerivReal b φ x : ℂ)) =
          fun x ↦ (∑ m : Fin 3,
            wholeSpaceRieszHess hp ENNReal.ofReal_ne_top a m (h_lp m) x *
              (partialDerivReal b φ x : ℂ)) +
            Dg x a * (partialDerivReal b φ x : ℂ) := by
        ext x; rw [hDp_cc a x]; simp only [Dp_c, add_mul, Finset.sum_mul]
      rw [h1,
        integral_add (integrable_finsetSum Finset.univ fun m _ ↦ hint_R a m b) (hint_Dg a b),
        integral_finsetSum Finset.univ fun m _ ↦ hint_R a m b]
    rw [hexp k l, hexp l k]
    have hDg_curl := isCurlFreeOn_of_hasWeakGradScalarOn hgrad_g k l φ hφ
    simp only [Measure.restrict_univ] at hDg_curl
    rw [hDg_curl]
    congr 1
    exact Finset.sum_congr rfl fun m _ ↦
      integral_wholeSpaceRieszHess_curl_eq hq k l m (h_lp m) hφ
  have hmom : (fun x ↦ lam • u x - laplacianOfHess (D2u x) + Dp x) =ᵐ[volume] F := by
    have hcoord (j : Fin 3) :
        (fun x : Euclid3 ↦ lam * u x j - ∑ k : Fin 3, D2u x (j, k, k) + Dp x j) =ᵐ[volume]
          fun x ↦ F x j := by
      have hop := congrArg (fun T ↦ T (rhs_lp j))
        (wholeSpaceRes_pde_op hp ENNReal.ofReal_ne_top hlam)
      simp only [sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.id_apply] at hop
      let v := wholeSpaceResBase hp ENNReal.ofReal_ne_top hlam (rhs_lp j)
      let hh (k : Fin 3) := wholeSpaceResHess hp ENNReal.ofReal_ne_top hlam k k (rhs_lp j)
      have hsum : (hh 0 + hh 1 + hh 2 : Lp ℂ p volume) = ∑ k : Fin 3, hh k := by
        rw [Fin.sum_univ_three]
      filter_upwards [Lp.coeFn_sub (lam • v) (∑ k : Fin 3, hh k), Lp.coeFn_smul lam v,
        Lp.coeFn_add (hh 0 + hh 1) (hh 2), Lp.coeFn_add (hh 0) (hh 1),
        (MemLp.coeFn_toLp ((memLp_coord hF j).sub (hDp_c j)))] with x hsub hsm ha1 ha0 hrhs
      have hfx : (rhs_lp j) x = (lam • v - ∑ k : Fin 3, hh k) x :=
        congrArg (fun f : Lp ℂ p volume ↦ f x) hop.symm
      rw [hu_c j x, hDp_cc j x]
      simp_rw [hD2u_c j _ _ x]
      have hrhs' : (rhs_lp j) x = F x j - Dp_c j x := hrhs
      rw [hfx, hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, ← hsum, ha1, Pi.add_apply,
        ha0, Pi.add_apply] at hrhs'
      rw [Fin.sum_univ_three]
      linear_combination hrhs'
    exact (ae_all_iff.mpr hcoord).mono fun x hx ↦ by
      ext j
      simpa only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        laplacianOfHess_apply] using hx j
  have hdiv : (fun x ↦ divOfGrad (Du x)) =ᵐ[volume] g := by
    have hdiv_mem : MemLp (fun x ↦ divOfGrad (Du x)) p volume :=
      memLp_finsetSum Finset.univ fun j _ ↦ memLp_coord hDu_mem (j, j)
    have hdiff_zero : (fun x ↦ divOfGrad (Du x) - g x) =ᵐ[volume] 0 := by
      refine ae_eq_zero_of_distributional_resolvent_univ hq hlam (hdiv_mem.sub hg) fun φ hφ ↦ ?_
      set ψ : Euclid3 → ℂ := fun x ↦ lam * (φ x : ℂ) -
        ∑ k : Fin 3, (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)
      have hψ_mem : MemLp ψ (ENNReal.ofReal (q / (q - 1))) volume :=
        ((memLp_ofReal_test (q := q) hφ).const_mul lam).sub
          (memLp_finsetSum Finset.univ fun k _ ↦
            memLp_ofReal_test (q := q) (hφ.multiIndexPartialDeriv _))
      have hint_div : Integrable (fun x : Euclid3 ↦ divOfGrad (Du x) * ψ x) volume :=
        (norm_integral_mul_le_lpNorm_mul hq hdiv_mem hψ_mem).1
      have hint_g : Integrable (fun x : Euclid3 ↦ g x * ψ x) volume :=
        (norm_integral_mul_le_lpNorm_mul hq hg hψ_mem).1
      have hint_Dj (j : Fin 3) : Integrable (fun x : Euclid3 ↦ Du x (j, j) * ψ x) volume :=
        (norm_integral_mul_le_lpNorm_mul hq (memLp_coord hDu_mem (j, j)) hψ_mem).1
      have hsub_int : ∫ x : Euclid3, (divOfGrad (Du x) - g x) * ψ x =
          (∑ j : Fin 3, ∫ x : Euclid3, Du x (j, j) * ψ x) - ∫ x : Euclid3, g x * ψ x := by
        have h1 : (fun x : Euclid3 ↦ (divOfGrad (Du x) - g x) * ψ x) =
            fun x ↦ divOfGrad (Du x) * ψ x - g x * ψ x := by ext x; ring
        rw [h1, integral_sub hint_div hint_g]
        congr 1
        have h2 : (fun x : Euclid3 ↦ divOfGrad (Du x) * ψ x) =
            fun x ↦ ∑ j : Fin 3, Du x (j, j) * ψ x := by
          ext x; simp [divOfGrad_def, Finset.sum_mul]
        rw [h2, integral_finsetSum Finset.univ fun j _ ↦ hint_Dj j]
      rw [hsub_int]
      have hDj_eq (j : Fin 3) :
          ∫ x : Euclid3, Du x (j, j) * ψ x =
            -(∫ x : Euclid3, (rhs_lp j) x * (partialDerivReal j φ x : ℂ)) := by
        have h1 : ∫ x : Euclid3, Du x (j, j) * ψ x =
            -(∫ x : Euclid3, u x j * (lam * (partialDerivReal j φ x : ℂ) -
              ∑ k : Fin 3, (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)
                (partialDerivReal j φ) x : ℂ))) := by
          have hint_Du_η (η : Euclid3 → ℝ) (hη : IsSmoothCompactSupportedOn Set.univ η) :
              Integrable (fun x : Euclid3 ↦ Du x (j, j) * (η x : ℂ)) volume :=
            (norm_integral_mul_le_lpNorm_mul hq (memLp_coord hDu_mem (j, j))
              (memLp_ofReal_test (q := q) hη)).1
          have hint_u_η (η : Euclid3 → ℝ) (hη : IsSmoothCompactSupportedOn Set.univ η) :
              Integrable (fun x : Euclid3 ↦ u x j * (η x : ℂ)) volume :=
            (norm_integral_mul_le_lpNorm_mul hq (memLp_coord hu_mem j)
              (memLp_ofReal_test (q := q) hη)).1
          have hibp (η : Euclid3 → ℝ) (hη : IsSmoothCompactSupportedOn Set.univ η) :
              ∫ x : Euclid3, Du x (j, j) * (η x : ℂ) =
                -(∫ x : Euclid3, u x j * (partialDerivReal j η x : ℂ)) := by
            have h := (hhess.1 j j).setIntegral_mul_eq hη
            have habs : multiIndexAbs (unitMultiIndex j) = 1 := by
              simp [multiIndexAbs, unitMultiIndex]
            simp only [Measure.restrict_univ, multiIndexPartialDeriv_unitMultiIndex, habs, pow_one,
              neg_one_mul] at h
            linear_combination h
          have hL : (fun x : Euclid3 ↦ Du x (j, j) * ψ x) =
              fun x ↦ lam * (Du x (j, j) * (φ x : ℂ)) -
                ∑ k : Fin 3, Du x (j, j) *
                  (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ) := by
            ext x; simp only [ψ, mul_sub, Finset.mul_sum]; ring
          have hR : (fun x : Euclid3 ↦ u x j * (lam * (partialDerivReal j φ x : ℂ) -
                ∑ k : Fin 3, (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)
                  (partialDerivReal j φ) x : ℂ))) =
              fun x ↦ lam * (u x j * (partialDerivReal j φ x : ℂ)) -
                ∑ k : Fin 3, u x j * (partialDerivReal j
                  (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ) x : ℂ) := by
            ext x; simp only [mul_sub, Finset.mul_sum]; congr 1
            · ring
            · refine Finset.sum_congr rfl fun k _ ↦ ?_
              congr 2
              rw [← multiIndexPartialDeriv_unitMultiIndex j φ,
                ← multiIndexPartialDeriv_add _ _ hφ.2.1,
                add_comm (unitMultiIndex k + unitMultiIndex k) (unitMultiIndex j),
                multiIndexPartialDeriv_add _ _ hφ.2.1, multiIndexPartialDeriv_unitMultiIndex]
          rw [hL, integral_sub ((hint_Du_η φ hφ).const_mul lam)
              (integrable_finsetSum Finset.univ fun k _ ↦
                hint_Du_η _ (hφ.multiIndexPartialDeriv _)),
            integral_const_mul,
            integral_finsetSum Finset.univ fun k _ ↦ hint_Du_η _ (hφ.multiIndexPartialDeriv _),
            hR, integral_sub ((hint_u_η _ (hφ.partialDerivReal j)).const_mul lam)
              (integrable_finsetSum Finset.univ fun k _ ↦
                hint_u_η _ ((hφ.multiIndexPartialDeriv _).partialDerivReal j)),
            integral_const_mul,
            integral_finsetSum Finset.univ fun k _ ↦
              hint_u_η _ ((hφ.multiIndexPartialDeriv _).partialDerivReal j)]
          rw [hibp φ hφ]
          simp_rw [hibp _ (hφ.multiIndexPartialDeriv _), Finset.sum_neg_distrib]
          ring
        rw [h1]
        simp_rw [hu_c j]
        rw [wholeSpaceResBase_distributional_pde hq hlam (rhs_lp j) (hφ.partialDerivReal j)]
      simp_rw [hDj_eq]
      have hrhs_sum :
          ∑ j : Fin 3, -(∫ x : Euclid3, (rhs_lp j) x * (partialDerivReal j φ x : ℂ)) =
            lam * (∫ x : Euclid3, g x * (φ x : ℂ)) +
              ∑ j : Fin 3, ∫ x : Euclid3, Dg x j * (partialDerivReal j φ x : ℂ) := by
        have hint_F (j : Fin 3) : Integrable (fun x : Euclid3 ↦
            F x j * (partialDerivReal j φ x : ℂ)) volume :=
          (norm_integral_mul_le_lpNorm_mul hq (memLp_coord hF j)
            (memLp_ofReal_test (q := q) (hφ.partialDerivReal j))).1
        have hint_G (j : Fin 3) : Integrable (fun x : Euclid3 ↦
            G x j * (partialDerivReal j φ x : ℂ)) volume :=
          (norm_integral_mul_le_lpNorm_mul hq (memLp_coord hG j)
            (memLp_ofReal_test (q := q) (hφ.partialDerivReal j))).1
        have hint_R (j m : Fin 3) : Integrable (fun x : Euclid3 ↦
            wholeSpaceRieszHess hp ENNReal.ofReal_ne_top j m (h_lp m) x *
              (partialDerivReal j φ x : ℂ)) volume :=
          (norm_integral_mul_le_lpNorm_mul hq (Lp.memLp _)
            (memLp_ofReal_test (q := q) (hφ.partialDerivReal j))).1
        have hint_Dg (j : Fin 3) : Integrable (fun x : Euclid3 ↦
            Dg x j * (partialDerivReal j φ x : ℂ)) volume :=
          (norm_integral_mul_le_lpNorm_mul hq (memLp_coord hDg j)
            (memLp_ofReal_test (q := q) (hφ.partialDerivReal j))).1
        have hterm (j : Fin 3) :
            -(∫ x : Euclid3, (rhs_lp j) x * (partialDerivReal j φ x : ℂ)) =
              -(∫ x : Euclid3, F x j * (partialDerivReal j φ x : ℂ)) +
                (∑ m : Fin 3, ∫ x : Euclid3,
                  wholeSpaceRieszHess hp ENNReal.ofReal_ne_top j m (h_lp m) x *
                    (partialDerivReal j φ x : ℂ)) +
                ∫ x : Euclid3, Dg x j * (partialDerivReal j φ x : ℂ) := by
          have hint_R_sum : Integrable (fun x : Euclid3 ↦
              (∑ m : Fin 3, wholeSpaceRieszHess hp ENNReal.ofReal_ne_top j m (h_lp m) x *
                (partialDerivReal j φ x : ℂ)) +
                Dg x j * (partialDerivReal j φ x : ℂ)) volume :=
            (integrable_finsetSum Finset.univ fun m _ ↦ hint_R j m).add (hint_Dg j)
          have hcongr : ∫ x : Euclid3, (rhs_lp j) x * (partialDerivReal j φ x : ℂ) =
              ∫ x : Euclid3, (F x j * (partialDerivReal j φ x : ℂ) -
                ((∑ m : Fin 3, wholeSpaceRieszHess hp ENNReal.ofReal_ne_top j m (h_lp m) x *
                  (partialDerivReal j φ x : ℂ)) +
                  Dg x j * (partialDerivReal j φ x : ℂ))) :=
            integral_congr_ae <| by
              filter_upwards [MemLp.coeFn_toLp ((memLp_coord hF j).sub (hDp_c j))] with x hx
              have hx' : (rhs_lp j) x = F x j - Dp_c j x := hx
              rw [hx']; simp only [Dp_c, sub_mul, add_mul, Finset.sum_mul]
          rw [hcongr, integral_sub (hint_F j) hint_R_sum,
            integral_add (integrable_finsetSum Finset.univ fun m _ ↦ hint_R j m) (hint_Dg j),
            integral_finsetSum Finset.univ fun m _ ↦ hint_R j m]
          ring
        simp_rw [hterm, Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        have hproj (m : Fin 3) :
            ∑ j : Fin 3, ∫ x : Euclid3,
              wholeSpaceRieszHess hp ENNReal.ofReal_ne_top j m (h_lp m) x *
                (partialDerivReal j φ x : ℂ) =
              (∫ x : Euclid3, F x m * (partialDerivReal m φ x : ℂ)) -
                lam * ∫ x : Euclid3, G x m * (partialDerivReal m φ x : ℂ) := by
          rw [integral_sum_wholeSpaceRieszHess_mul_partialDeriv hq m (h_lp m) hφ]
          have hcongr : ∫ x : Euclid3, (h_lp m) x * (partialDerivReal m φ x : ℂ) =
              ∫ x : Euclid3, (F x m * (partialDerivReal m φ x : ℂ) -
                lam * (G x m * (partialDerivReal m φ x : ℂ))) :=
            integral_congr_ae <| by
              filter_upwards [MemLp.coeFn_toLp
                ((memLp_coord hF m).sub ((memLp_coord hG m).const_smul lam))] with x hx
              have hx' : (h_lp m) x = F x m - lam * G x m := hx
              rw [hx']; ring
          rw [hcongr, integral_sub (hint_F m) ((hint_G m).const_mul lam), integral_const_mul]
        simp_rw [hproj, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
        have hdivG := hdiv_G φ hφ
        rw [Measure.restrict_univ, integral_finsetSum Finset.univ fun m _ ↦ hint_G m] at hdivG
        rw [hdivG]; ring
      rw [hrhs_sum]
      have hint_g_η (η : Euclid3 → ℝ) (hη : IsSmoothCompactSupportedOn Set.univ η) :
          Integrable (fun x : Euclid3 ↦ g x * (η x : ℂ)) volume :=
        (norm_integral_mul_le_lpNorm_mul hq hg (memLp_ofReal_test (q := q) hη)).1
      have hg_psi : ∫ x : Euclid3, g x * ψ x =
          lam * (∫ x : Euclid3, g x * (φ x : ℂ)) -
            ∑ k : Fin 3, ∫ x : Euclid3, g x *
              (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ) := by
        have h1 : (fun x : Euclid3 ↦ g x * ψ x) =
            fun x ↦ lam * (g x * (φ x : ℂ)) -
              ∑ k : Fin 3, g x *
                (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ) := by
          ext x; simp only [ψ, mul_sub, Finset.mul_sum]; ring
        rw [h1, integral_sub ((hint_g_η φ hφ).const_mul lam)
            (integrable_finsetSum Finset.univ fun k _ ↦
              hint_g_η _ (hφ.multiIndexPartialDeriv _)),
          integral_const_mul,
          integral_finsetSum Finset.univ fun k _ ↦ hint_g_η _ (hφ.multiIndexPartialDeriv _)]
      have hDg_ibp (k : Fin 3) :
          ∫ x : Euclid3, Dg x k * (partialDerivReal k φ x : ℂ) =
            -(∫ x : Euclid3, g x *
              (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) := by
        have h1 := (hgrad_g k).setIntegral_mul_eq (hφ.partialDerivReal k)
        have habs : multiIndexAbs (unitMultiIndex k) = 1 := by
          simp [multiIndexAbs, unitMultiIndex]
        simp only [Measure.restrict_univ, habs, pow_one, neg_one_mul] at h1
        have h2 : ∫ x : Euclid3,
              g x * (multiIndexPartialDeriv (unitMultiIndex k) (partialDerivReal k φ) x : ℂ) =
            ∫ x : Euclid3,
              g x * (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ) := by
          congr 1; ext x; congr 2
          rw [← multiIndexPartialDeriv_unitMultiIndex k φ,
            ← multiIndexPartialDeriv_add _ _ hφ.2.1]
        rw [h2] at h1
        linear_combination h1
      rw [hg_psi]
      simp_rw [hDg_ibp, Finset.sum_neg_distrib]
      ring
    exact hdiff_zero.mono fun _ hx ↦ sub_eq_zero.mp hx
  exact ⟨hhess, hcurl, hu_mem, hDu_mem, hD2u_mem, hDp_mem, hmom, hdiv⟩

/-- **Whole-space 3D Stokes resolvent existence and $\lambda$-uniform $L^q$ estimate**: for every
$q > 1$, there is $C_q > 0$ independent of $\lambda$ ($\mathrm{Re}\,\lambda > 0$) such that for all
$F, Dg, G \in L^q(\mathbb{R}^3; \mathbb{C}^3)$ and $g \in L^q(\mathbb{R}^3; \mathbb{C})$ with
$\nabla g = Dg$ and $\mathrm{div}\, G = g$, there exists a $W^{2,q} \times L^q_{\mathrm{curl}=0}$
solution $(u, Du, D^2 u, Dp)$ satisfying the $\lambda$-uniform bound
$\|\lambda\|\|u\|_q + \|\lambda\|^{1/2}\|Du\|_q + \|D^2 u\|_q + \|Dp\|_q
  \le C_q (\|F\|_q + \|Dg\|_q + \|\lambda\|\|G\|_q)$. -/
theorem exists_wholeSpace_stokes_resolvent {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℂ), 0 < lam.re →
      ∀ (F : Euclid3 → Vec3C) (g : Euclid3 → ℂ) (Dg G : Euclid3 → Vec3C),
        MemLp F (ENNReal.ofReal q) (volume : Measure Euclid3) →
        MemLp g (ENNReal.ofReal q) (volume : Measure Euclid3) →
        MemLp Dg (ENNReal.ofReal q) (volume : Measure Euclid3) →
        MemLp G (ENNReal.ofReal q) (volume : Measure Euclid3) →
        HasWeakGradScalarOn Set.univ g Dg →
        HasDistributionalDiv Set.univ G g →
        ∃ (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C)
            (Dp : Euclid3 → Vec3C),
          HasWeakSpatialHessVec Set.univ u Du D2u ∧
          IsCurlFreeOn Set.univ Dp ∧
          MemLp u (ENNReal.ofReal q) (volume : Measure Euclid3) ∧
          MemLp Du (ENNReal.ofReal q) (volume : Measure Euclid3) ∧
          MemLp D2u (ENNReal.ofReal q) (volume : Measure Euclid3) ∧
          MemLp Dp (ENNReal.ofReal q) (volume : Measure Euclid3) ∧
          (fun x ↦ lam • u x - laplacianOfHess (D2u x) + Dp x) =ᵐ[volume] F ∧
          (fun x ↦ divOfGrad (Du x)) =ᵐ[volume] g ∧
          ‖lam‖ * lpNorm u (ENNReal.ofReal q) volume +
            Real.sqrt ‖lam‖ * lpNorm Du (ENNReal.ofReal q) volume +
            lpNorm D2u (ENNReal.ofReal q) volume +
            lpNorm Dp (ENNReal.ofReal q) volume ≤
            C * (lpNorm F (ENNReal.ofReal q) volume +
              lpNorm Dg (ENNReal.ofReal q) volume +
              ‖lam‖ * lpNorm G (ENNReal.ofReal q) volume) := by
  have hp : (1 : ℝ≥0∞) < ENNReal.ofReal q := ofReal_q_gt_one hq
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨hp.le⟩
  obtain ⟨C₀, hC₀pos, hRes, hRiesz⟩ :=
    exists_wholeSpaceRes_opNorm_le hp ENNReal.ofReal_ne_top
  refine ⟨(1 + 39 * C₀) * (3 + 9 * C₀), by positivity,
    fun lam hlam F g Dg G hF hg hDg hG hgrad_g hdiv_G ↦ ?_⟩
  set p := ENNReal.ofReal q
  let h_lp (m : Fin 3) : Lp ℂ p (volume : Measure Euclid3) :=
    ((memLp_coord hF m).sub ((memLp_coord hG m).const_smul lam)).toLp
      (fun x ↦ F x m - lam * G x m)
  let Dp_c (k : Fin 3) : Euclid3 → ℂ := fun x ↦
    (∑ m : Fin 3, wholeSpaceRieszHess hp ENNReal.ofReal_ne_top k m (h_lp m) x) + Dg x k
  have hDp_c (k : Fin 3) : MemLp (Dp_c k) p (volume : Measure Euclid3) :=
    (memLp_finsetSum Finset.univ fun _ _ ↦ Lp.memLp _).add (memLp_coord hDg k)
  let rhs_lp (j : Fin 3) : Lp ℂ p (volume : Measure Euclid3) :=
    ((memLp_coord hF j).sub (hDp_c j)).toLp (fun x ↦ F x j - Dp_c j x)
  let u : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun j ↦
    wholeSpaceResBase hp ENNReal.ofReal_ne_top hlam (rhs_lp j) x
  let Du : Euclid3 → Mat3C := fun x ↦ WithLp.toLp 2 fun jk ↦
    wholeSpaceResGrad hp ENNReal.ofReal_ne_top hlam jk.2 (rhs_lp jk.1) x
  let D2u : Euclid3 → Hess3C := fun x ↦ WithLp.toLp 2 fun jkl ↦
    wholeSpaceResHess hp ENNReal.ofReal_ne_top hlam jkl.2.1 jkl.2.2 (rhs_lp jkl.1) x
  let Dp : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k ↦ Dp_c k x
  obtain ⟨hhess, hcurl, hu_mem, hDu_mem, hD2u_mem, hDp_mem, hmom, hdiv⟩ :=
    wholeSpace_stokes_explicit hq hlam hF hg hDg hG hgrad_g hdiv_G
  have hnorm_lp (f : Lp ℂ p (volume : Measure Euclid3)) : lpNorm f p volume = ‖f‖ := by
    rw [← toReal_eLpNorm, Lp.norm_def]
  have hh_bd (m : Fin 3) : ‖h_lp m‖ ≤ lpNorm F p volume + ‖lam‖ * lpNorm G p volume := by
    have h1 : ‖h_lp m‖ = lpNorm (fun x ↦ F x m - lam * G x m) p volume := by
      dsimp only [h_lp]
      rw [Lp.norm_def, ← toReal_eLpNorm, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
    rw [h1]
    calc lpNorm (fun x ↦ F x m - lam * G x m) p volume
        ≤ lpNorm (fun x ↦ F x m) p volume + lpNorm (fun x ↦ lam * G x m) p volume :=
          lpNorm_sub_le' hp.le (memLp_coord hF m) ((memLp_coord hG m).const_smul lam)
      _ = lpNorm (fun x ↦ F x m) p volume + ‖lam‖ * lpNorm (fun x ↦ G x m) p volume := by
          rw [lpNorm_const_mul_eq]
      _ ≤ lpNorm F p volume + ‖lam‖ * lpNorm G p volume :=
          add_le_add (lpNorm_coord_le hF m)
            (mul_le_mul_of_nonneg_left (lpNorm_coord_le hG m) (norm_nonneg _))
  have hDp_c_bd (k : Fin 3) :
      lpNorm (Dp_c k) p volume ≤
        3 * C₀ * (lpNorm F p volume + ‖lam‖ * lpNorm G p volume) + lpNorm Dg p volume := by
    have hsum_le : lpNorm (fun x ↦ ∑ m : Fin 3,
          wholeSpaceRieszHess hp ENNReal.ofReal_ne_top k m (h_lp m) x) p volume ≤
        ∑ m : Fin 3, ‖wholeSpaceRieszHess hp ENNReal.ofReal_ne_top k m (h_lp m)‖ := by
      have h1 := lpNorm_sum_le (s := Finset.univ)
        (f := fun m x ↦ wholeSpaceRieszHess hp ENNReal.ofReal_ne_top k m (h_lp m) x)
        (fun m _ ↦ Lp.memLp _) hp.le
      exact h1.trans_eq (Finset.sum_congr rfl fun m _ ↦ hnorm_lp _)
    calc lpNorm (Dp_c k) p volume
        ≤ lpNorm (fun x ↦ ∑ m : Fin 3,
            wholeSpaceRieszHess hp ENNReal.ofReal_ne_top k m (h_lp m) x) p volume +
          lpNorm (fun x ↦ Dg x k) p volume :=
          lpNorm_add_le' hp.le (memLp_finsetSum Finset.univ fun _ _ ↦ Lp.memLp _)
            (memLp_coord hDg k)
      _ ≤ (∑ m : Fin 3, C₀ * (lpNorm F p volume + ‖lam‖ * lpNorm G p volume)) +
          lpNorm Dg p volume := by
          refine add_le_add (hsum_le.trans (Finset.sum_le_sum fun m _ ↦ ?_))
            (lpNorm_coord_le hDg k)
          calc ‖wholeSpaceRieszHess hp ENNReal.ofReal_ne_top k m (h_lp m)‖
              ≤ ‖wholeSpaceRieszHess hp ENNReal.ofReal_ne_top k m‖ * ‖h_lp m‖ :=
                le_opNorm _ _
            _ ≤ C₀ * (lpNorm F p volume + ‖lam‖ * lpNorm G p volume) :=
                mul_le_mul (hRiesz k m) (hh_bd m) (norm_nonneg _) hC₀pos.le
      _ = _ := by simp; ring
  set M := (3 + 9 * C₀) * (lpNorm F p volume + lpNorm Dg p volume + ‖lam‖ * lpNorm G p volume)
  have hnnF : 0 ≤ lpNorm F p volume := ENNReal.toReal_nonneg
  have hnnDg : 0 ≤ lpNorm Dg p volume := ENNReal.toReal_nonneg
  have hnnG : 0 ≤ ‖lam‖ * lpNorm G p volume :=
    mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
  have hDp_bd : lpNorm Dp p volume ≤ M := by
    refine (lpNorm_toLp_le_sum hp.le hDp_c).trans ?_
    calc ∑ k : Fin 3, lpNorm (Dp_c k) p volume
        ≤ ∑ _k : Fin 3,
            (3 * C₀ * (lpNorm F p volume + ‖lam‖ * lpNorm G p volume) + lpNorm Dg p volume) :=
          Finset.sum_le_sum fun k _ ↦ hDp_c_bd k
      _ = 9 * C₀ * (lpNorm F p volume + ‖lam‖ * lpNorm G p volume) +
            3 * lpNorm Dg p volume := by
          simp; ring
      _ ≤ M := by dsimp only [M]; nlinarith
  have hrhs_bd (j : Fin 3) : ‖rhs_lp j‖ ≤ M := by
    have h1 : ‖rhs_lp j‖ = lpNorm (fun x ↦ F x j - Dp_c j x) p volume := by
      dsimp only [rhs_lp]
      rw [Lp.norm_def, ← toReal_eLpNorm, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
    rw [h1]
    calc lpNorm (fun x ↦ F x j - Dp_c j x) p volume
        ≤ lpNorm (fun x ↦ F x j) p volume + lpNorm (Dp_c j) p volume :=
          lpNorm_sub_le' hp.le (memLp_coord hF j) (hDp_c j)
      _ ≤ lpNorm F p volume +
            (3 * C₀ * (lpNorm F p volume + ‖lam‖ * lpNorm G p volume) + lpNorm Dg p volume) :=
          add_le_add (lpNorm_coord_le hF j) (hDp_c_bd j)
      _ ≤ M := by dsimp only [M]; nlinarith
  have hu_bd : ‖lam‖ * lpNorm u p volume ≤ 3 * C₀ * M := by
    calc ‖lam‖ * lpNorm u p volume
        ≤ ‖lam‖ * ∑ j : Fin 3,
            lpNorm (wholeSpaceResBase hp ENNReal.ofReal_ne_top hlam (rhs_lp j)) p volume :=
          mul_le_mul_of_nonneg_left (lpNorm_toLp_le_sum hp.le fun _ ↦ Lp.memLp _) (norm_nonneg _)
      _ = ∑ j : Fin 3,
            ‖lam‖ * ‖wholeSpaceResBase hp ENNReal.ofReal_ne_top hlam (rhs_lp j)‖ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [hnorm_lp]
      _ ≤ ∑ _j : Fin 3, C₀ * M := Finset.sum_le_sum fun j _ ↦ by
          calc ‖lam‖ * ‖wholeSpaceResBase hp ENNReal.ofReal_ne_top hlam (rhs_lp j)‖
              ≤ ‖lam‖ *
                  (‖wholeSpaceResBase hp ENNReal.ofReal_ne_top hlam‖ * ‖rhs_lp j‖) :=
                mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)
            _ = (‖lam‖ * ‖wholeSpaceResBase hp ENNReal.ofReal_ne_top hlam‖) *
                  ‖rhs_lp j‖ := by ring
            _ ≤ C₀ * M := mul_le_mul (hRes lam hlam).1 (hrhs_bd j) (norm_nonneg _) hC₀pos.le
      _ = 3 * C₀ * M := by simp; ring
  have hDu_bd : Real.sqrt ‖lam‖ * lpNorm Du p volume ≤ 9 * C₀ * M := by
    calc Real.sqrt ‖lam‖ * lpNorm Du p volume
        ≤ Real.sqrt ‖lam‖ * ∑ jk : Fin 3 × Fin 3,
            lpNorm (wholeSpaceResGrad hp ENNReal.ofReal_ne_top hlam jk.2 (rhs_lp jk.1)) p volume :=
          mul_le_mul_of_nonneg_left (lpNorm_toLp_le_sum hp.le fun _ ↦ Lp.memLp _)
            (Real.sqrt_nonneg _)
      _ = ∑ jk : Fin 3 × Fin 3,
            Real.sqrt ‖lam‖ *
              ‖wholeSpaceResGrad hp ENNReal.ofReal_ne_top hlam jk.2 (rhs_lp jk.1)‖ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by rw [hnorm_lp]
      _ ≤ ∑ _jk : Fin 3 × Fin 3, C₀ * M := Finset.sum_le_sum fun jk _ ↦ by
          calc Real.sqrt ‖lam‖ *
                ‖wholeSpaceResGrad hp ENNReal.ofReal_ne_top hlam jk.2 (rhs_lp jk.1)‖
              ≤ Real.sqrt ‖lam‖ *
                  (‖wholeSpaceResGrad hp ENNReal.ofReal_ne_top hlam jk.2‖ *
                    ‖rhs_lp jk.1‖) :=
                mul_le_mul_of_nonneg_left (le_opNorm _ _) (Real.sqrt_nonneg _)
            _ = (Real.sqrt ‖lam‖ * ‖wholeSpaceResGrad hp ENNReal.ofReal_ne_top hlam jk.2‖) *
                  ‖rhs_lp jk.1‖ := by ring
            _ ≤ C₀ * M := mul_le_mul ((hRes lam hlam).2.1 jk.2) (hrhs_bd jk.1)
                  (norm_nonneg _) hC₀pos.le
      _ = 9 * C₀ * M := by simp; ring
  have hD2u_bd : lpNorm D2u p volume ≤ 27 * C₀ * M := by
    calc lpNorm D2u p volume
        ≤ ∑ jkl : Fin 3 × Fin 3 × Fin 3,
            lpNorm (wholeSpaceResHess hp ENNReal.ofReal_ne_top hlam jkl.2.1 jkl.2.2
              (rhs_lp jkl.1)) p volume :=
          lpNorm_toLp_le_sum hp.le fun _ ↦ Lp.memLp _
      _ = ∑ jkl : Fin 3 × Fin 3 × Fin 3,
            ‖wholeSpaceResHess hp ENNReal.ofReal_ne_top hlam jkl.2.1 jkl.2.2 (rhs_lp jkl.1)‖ :=
          Finset.sum_congr rfl fun _ _ ↦ hnorm_lp _
      _ ≤ ∑ _jkl : Fin 3 × Fin 3 × Fin 3, C₀ * M := Finset.sum_le_sum fun jkl _ ↦ by
          calc ‖wholeSpaceResHess hp ENNReal.ofReal_ne_top hlam jkl.2.1 jkl.2.2 (rhs_lp jkl.1)‖
              ≤ ‖wholeSpaceResHess hp ENNReal.ofReal_ne_top hlam jkl.2.1 jkl.2.2‖ *
                  ‖rhs_lp jkl.1‖ := le_opNorm _ _
            _ ≤ C₀ * M := mul_le_mul ((hRes lam hlam).2.2 jkl.2.1 jkl.2.2) (hrhs_bd jkl.1)
                  (norm_nonneg _) hC₀pos.le
      _ = 27 * C₀ * M := by simp; ring
  refine ⟨u, Du, D2u, Dp, hhess, hcurl, hu_mem, hDu_mem, hD2u_mem, hDp_mem, hmom, hdiv, ?_⟩
  dsimp only [M] at hDp_bd hu_bd hDu_bd hD2u_bd
  linarith

/-- **Whole-space 3D Stokes resolvent $\lambda$-uniform $L^q$ a priori estimate**: any $W^{2,q}$
velocity field $u$ and curl-free pressure gradient $Dp \in L^q$ solving
$(\lambda - \Delta) u + Dp = F$, $\mathrm{div}\, u = g = \mathrm{div}\, G$ satisfies the uniform
estimate. -/
theorem exists_wholeSpace_stokes_apriori {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℂ), 0 < lam.re →
      ∀ (F u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C)
        (Dp : Euclid3 → Vec3C) (g : Euclid3 → ℂ) (Dg G : Euclid3 → Vec3C),
        HasWeakSpatialHessVec Set.univ u Du D2u →
        IsCurlFreeOn Set.univ Dp →
        MemLp F (ENNReal.ofReal q) (volume : Measure Euclid3) →
        MemLp u (ENNReal.ofReal q) (volume : Measure Euclid3) →
        MemLp Du (ENNReal.ofReal q) (volume : Measure Euclid3) →
        MemLp D2u (ENNReal.ofReal q) (volume : Measure Euclid3) →
        MemLp Dp (ENNReal.ofReal q) (volume : Measure Euclid3) →
        MemLp g (ENNReal.ofReal q) (volume : Measure Euclid3) →
        MemLp Dg (ENNReal.ofReal q) (volume : Measure Euclid3) →
        MemLp G (ENNReal.ofReal q) (volume : Measure Euclid3) →
        HasWeakGradScalarOn Set.univ g Dg →
        HasDistributionalDiv Set.univ G g →
        (fun x ↦ lam • u x - laplacianOfHess (D2u x) + Dp x) =ᵐ[volume] F →
        (fun x ↦ divOfGrad (Du x)) =ᵐ[volume] g →
        ‖lam‖ * lpNorm u (ENNReal.ofReal q) volume +
          Real.sqrt ‖lam‖ * lpNorm Du (ENNReal.ofReal q) volume +
          lpNorm D2u (ENNReal.ofReal q) volume +
          lpNorm Dp (ENNReal.ofReal q) volume ≤
          C * (lpNorm F (ENNReal.ofReal q) volume +
            lpNorm Dg (ENNReal.ofReal q) volume +
            ‖lam‖ * lpNorm G (ENNReal.ofReal q) volume) := by
  obtain ⟨C, hCpos, hsolve⟩ := exists_wholeSpace_stokes_resolvent hq
  refine ⟨C, hCpos, fun lam hlam F u Du D2u Dp g Dg G hhess hcurl hF hu hDu hD2u hDp hg hDg hG
      hgrad_g hdiv_G hmom hdiv ↦ ?_⟩
  obtain ⟨u', Du', D2u', Dp', hhess', hcurl', hu', hDu', hD2u', hDp', hmom', hdiv', hbd⟩ :=
    hsolve lam hlam F g Dg G hF hg hDg hG hgrad_g hdiv_G
  obtain ⟨heq_u, heq_Du, heq_D2u, heq_Dp⟩ := ae_eq_of_wholeSpace_stokes hq hlam
    hhess hhess' hcurl hcurl' hu hu' hDu hDu' hD2u hD2u' hDp hDp' hmom hmom' hdiv hdiv'
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm,
    eLpNorm_congr_ae heq_u, eLpNorm_congr_ae heq_Du, eLpNorm_congr_ae heq_D2u,
    eLpNorm_congr_ae heq_Dp, toReal_eLpNorm, toReal_eLpNorm, toReal_eLpNorm, toReal_eLpNorm]
  exact hbd

/-- **Whole-space 3D Stokes resolvent $L^q$–$L^r$ compatibility**: any $W^{2,q}$ solution and any
$W^{2,r}$ solution ($1 < q, r < \infty$) for the same data $(F, g, Dg, G) \in L^q \cap L^r$ agree
almost everywhere. -/
theorem wholeSpace_stokes_compat {q r : ℝ} (hq : 1 < q) (hr : 1 < r) {lam : ℂ}
    (hlam : 0 < lam.re)
    {F u₁ u₂ : Euclid3 → Vec3C} {Du₁ Du₂ : Euclid3 → Mat3C}
    {D2u₁ D2u₂ : Euclid3 → Hess3C} {Dp₁ Dp₂ : Euclid3 → Vec3C}
    {g : Euclid3 → ℂ} {Dg G : Euclid3 → Vec3C}
    (hF₁ : MemLp F (ENNReal.ofReal q) (volume : Measure Euclid3))
    (hF₂ : MemLp F (ENNReal.ofReal r) (volume : Measure Euclid3))
    (hg₁ : MemLp g (ENNReal.ofReal q) (volume : Measure Euclid3))
    (hDg₁ : MemLp Dg (ENNReal.ofReal q) (volume : Measure Euclid3))
    (hDg₂ : MemLp Dg (ENNReal.ofReal r) (volume : Measure Euclid3))
    (hG₁ : MemLp G (ENNReal.ofReal q) (volume : Measure Euclid3))
    (hG₂ : MemLp G (ENNReal.ofReal r) (volume : Measure Euclid3))
    (hgrad_g : HasWeakGradScalarOn Set.univ g Dg)
    (hdiv_G : HasDistributionalDiv Set.univ G g)
    (hhess₁ : HasWeakSpatialHessVec Set.univ u₁ Du₁ D2u₁)
    (hhess₂ : HasWeakSpatialHessVec Set.univ u₂ Du₂ D2u₂)
    (hcurl₁ : IsCurlFreeOn Set.univ Dp₁) (hcurl₂ : IsCurlFreeOn Set.univ Dp₂)
    (hu₁ : MemLp u₁ (ENNReal.ofReal q) volume) (hu₂ : MemLp u₂ (ENNReal.ofReal r) volume)
    (hDu₁ : MemLp Du₁ (ENNReal.ofReal q) volume)
    (hDu₂ : MemLp Du₂ (ENNReal.ofReal r) volume)
    (hD2u₁ : MemLp D2u₁ (ENNReal.ofReal q) volume)
    (hD2u₂ : MemLp D2u₂ (ENNReal.ofReal r) volume)
    (hDp₁ : MemLp Dp₁ (ENNReal.ofReal q) volume)
    (hDp₂ : MemLp Dp₂ (ENNReal.ofReal r) volume)
    (hmom₁ : (fun x ↦ lam • u₁ x - laplacianOfHess (D2u₁ x) + Dp₁ x) =ᵐ[volume] F)
    (hmom₂ : (fun x ↦ lam • u₂ x - laplacianOfHess (D2u₂ x) + Dp₂ x) =ᵐ[volume] F)
    (hdiv₁ : (fun x ↦ divOfGrad (Du₁ x)) =ᵐ[volume] g)
    (hdiv₂ : (fun x ↦ divOfGrad (Du₂ x)) =ᵐ[volume] g) :
    u₁ =ᵐ[volume] u₂ ∧ Du₁ =ᵐ[volume] Du₂ ∧
      D2u₁ =ᵐ[volume] D2u₂ ∧ Dp₁ =ᵐ[volume] Dp₂ := by
  have hpq : (1 : ℝ≥0∞) < ENNReal.ofReal q := ofReal_q_gt_one hq
  have hpr : (1 : ℝ≥0∞) < ENNReal.ofReal r := ofReal_q_gt_one hr
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨hpq.le⟩
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨hpr.le⟩
  let hq_lp (m : Fin 3) := ((memLp_coord hF₁ m).sub ((memLp_coord hG₁ m).const_smul lam)).toLp
    (fun x ↦ F x m - lam * G x m)
  let hr_lp (m : Fin 3) := ((memLp_coord hF₂ m).sub ((memLp_coord hG₂ m).const_smul lam)).toLp
    (fun x ↦ F x m - lam * G x m)
  let Dp_c_q (k : Fin 3) : Euclid3 → ℂ := fun x ↦
    (∑ m : Fin 3, wholeSpaceRieszHess hpq ENNReal.ofReal_ne_top k m (hq_lp m) x) + Dg x k
  let Dp_c_r (k : Fin 3) : Euclid3 → ℂ := fun x ↦
    (∑ m : Fin 3, wholeSpaceRieszHess hpr ENNReal.ofReal_ne_top k m (hr_lp m) x) + Dg x k
  have hDp_c_eq (k : Fin 3) : Dp_c_q k =ᵐ[volume] Dp_c_r k := by
    have hcomp (m : Fin 3) :
        wholeSpaceRieszHess hpq ENNReal.ofReal_ne_top k m (hq_lp m) =ᵐ[volume]
          wholeSpaceRieszHess hpr ENNReal.ofReal_ne_top k m (hr_lp m) :=
      wholeSpaceRieszHess_compat hq hr k m
        ((memLp_coord hF₁ m).sub ((memLp_coord hG₁ m).const_smul lam))
        ((memLp_coord hF₂ m).sub ((memLp_coord hG₂ m).const_smul lam))
    filter_upwards [ae_all_iff.mpr hcomp] with x hx
    simp only [Dp_c_q, Dp_c_r, hx]
  have hDp_q_mem (k : Fin 3) : MemLp (Dp_c_q k) (ENNReal.ofReal q) volume :=
    (memLp_finsetSum Finset.univ fun _ _ ↦ Lp.memLp _).add (memLp_coord hDg₁ k)
  have hDp_r_mem (k : Fin 3) : MemLp (Dp_c_r k) (ENNReal.ofReal r) volume :=
    (memLp_finsetSum Finset.univ fun _ _ ↦ Lp.memLp _).add (memLp_coord hDg₂ k)
  have hDp_q_mem_r (k : Fin 3) : MemLp (Dp_c_q k) (ENNReal.ofReal r) volume :=
    (hDp_r_mem k).ae_eq (hDp_c_eq k).symm
  have hrhs_q (j : Fin 3) : MemLp (fun x ↦ F x j - Dp_c_q j x) (ENNReal.ofReal q) volume :=
    (memLp_coord hF₁ j).sub (hDp_q_mem j)
  have hrhs_r (j : Fin 3) : MemLp (fun x ↦ F x j - Dp_c_q j x) (ENNReal.ofReal r) volume :=
    (memLp_coord hF₂ j).sub (hDp_q_mem_r j)
  let u_s : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun j ↦
    wholeSpaceResBase hpq ENNReal.ofReal_ne_top hlam ((hrhs_q j).toLp _) x
  let Du_s : Euclid3 → Mat3C := fun x ↦ WithLp.toLp 2 fun jk ↦
    wholeSpaceResGrad hpq ENNReal.ofReal_ne_top hlam jk.2 ((hrhs_q jk.1).toLp _) x
  let D2u_s : Euclid3 → Hess3C := fun x ↦ WithLp.toLp 2 fun jkl ↦
    wholeSpaceResHess hpq ENNReal.ofReal_ne_top hlam jkl.2.1 jkl.2.2 ((hrhs_q jkl.1).toLp _) x
  let Dp_s : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k ↦ Dp_c_q k x
  obtain ⟨hhess_s, hcurl_s, hu_sq, hDu_sq, hD2u_sq, hDp_sq, hmom_s, hdiv_s⟩ :=
    wholeSpace_stokes_explicit hq hlam hF₁ hg₁ hDg₁ hG₁ hgrad_g hdiv_G
  have hres_comp (j : Fin 3) := wholeSpaceRes_compat hq hr hlam (hrhs_q j) (hrhs_r j)
  have hu_sr : MemLp u_s (ENNReal.ofReal r) volume :=
    memLp_toLp_of_coord fun j ↦ (Lp.memLp _).ae_eq (hres_comp j).1.symm
  have hDu_sr : MemLp Du_s (ENNReal.ofReal r) volume :=
    memLp_toLp_of_coord fun jk ↦ (Lp.memLp _).ae_eq ((hres_comp jk.1).2.1 jk.2).symm
  have hD2u_sr : MemLp D2u_s (ENNReal.ofReal r) volume :=
    memLp_toLp_of_coord fun jkl ↦
      (Lp.memLp _).ae_eq ((hres_comp jkl.1).2.2 jkl.2.1 jkl.2.2).symm
  have hDp_sr : MemLp Dp_s (ENNReal.ofReal r) volume := memLp_toLp_of_coord hDp_q_mem_r
  obtain ⟨a1, b1, c1, d1⟩ := ae_eq_of_wholeSpace_stokes hq hlam
    hhess₁ hhess_s hcurl₁ hcurl_s hu₁ hu_sq hDu₁ hDu_sq hD2u₁ hD2u_sq hDp₁ hDp_sq
    hmom₁ hmom_s hdiv₁ hdiv_s
  obtain ⟨a2, b2, c2, d2⟩ := ae_eq_of_wholeSpace_stokes hr hlam
    hhess_s hhess₂ hcurl_s hcurl₂ hu_sr hu₂ hDu_sr hDu₂ hD2u_sr hD2u₂ hDp_sr hDp₂
    hmom_s hmom₂ hdiv_s hdiv₂
  exact ⟨a1.trans a2, b1.trans b2, c1.trans c2, d1.trans d2⟩

end WholeSpaceStokesResolvent

end TauCeti.PDE

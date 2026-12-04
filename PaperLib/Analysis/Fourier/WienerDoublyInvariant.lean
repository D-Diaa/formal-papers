module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication
import PaperLib.Analysis.Fourier.BochnerPlancherel
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Wiener's Doubly Invariant Subspace Theorem on $L^2(\mathbb{R})$

This module formalizes the unitary modulation group $(\mathcal{S}_t f)(x) = e^{i t x} f(x)$ on
$L^2(\mathbb{R})$, almost-everywhere unimodular multipliers in $L^\infty(\mathbb{R})$, and
Wiener's classification of doubly invariant closed subspaces of $L^2(\mathbb{R})$ (N. Wiener,
*The Fourier Integral and Certain of Its Applications*, Cambridge Univ. Press, 1933; H. Helson,
*Lectures on Invariant Subspaces*, Academic Press, 1964, Lecture V), proved under standard Lean
axioms.

A closed subspace $N \subseteq L^2(\mathbb{R})$ satisfying $\mathcal{S}_t N \subseteq N$ for
all $t \in \mathbb{R}$ is necessarily of the form
$$N = \{f \in L^2(\mathbb{R}) : f = 0 \text{ a.e. on } \mathbb{R} \setminus A\}$$
for a Lebesgue measurable set $A \subseteq \mathbb{R}$.

## Main declarations

* `MeasureTheory.modulationSymbol`, `MeasureTheory.modulationOp`: the bounded unimodular symbol
  $x \mapsto e^{i t x}$ in $L^\infty(\mathbb{R})$ and the unitary modulation group
  $(\mathcal{S}_t f)(x) = e^{i t x} f(x)$ on $L^2(\mathbb{R})$.
* `MeasureTheory.IsUnimodularAE`, `MeasureTheory.IsUnimodularAE.toLpLinf`: predicate for
  almost-everywhere strongly measurable functions $q : \mathbb{R} \to \mathbb{C}$ with
  $|q(x)| = 1$ a.e. and their canonical embedding into $L^\infty(\mathbb{R})$.
* `MeasureTheory.doublyInvariantSubspace_classification`: Wiener's theorem characterizing closed
  subspaces of $L^2(\mathbb{R})$ invariant under $\{\mathcal{S}_t : t \in \mathbb{R}\}$.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal InnerProductSpace FourierTransform ComplexConjugate

namespace MeasureTheory

section ModulationSemigroup

private def modulationFun (t x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))

private theorem norm_modulationFun (t x : ℝ) : ‖modulationFun t x‖ = 1 := by
  have heq : Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  unfold modulationFun; rw [heq, Complex.norm_exp_ofReal_mul_I]

private theorem memLp_modulationFun (t : ℝ) :
    MemLp (modulationFun t) ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound
    (by unfold modulationFun; fun_prop : Continuous (modulationFun t)).aestronglyMeasurable 1
    (.of_forall fun x ↦ (norm_modulationFun t x).le)

/-- The bounded unimodular symbol `x ↦ exp (i t x)` in `L∞(ℝ)`. -/
def modulationSymbol (t : ℝ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_modulationFun t).toLp (modulationFun t)

/-- Almost-everywhere evaluation of `modulationSymbol t`. -/
theorem modulationSymbol_ae (t : ℝ) :
    (modulationSymbol t : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) :=
  (memLp_modulationFun t).coeFn_toLp

/-- The unitary modulation operator `(S_t f)(x) = exp (i t x) * f x` on `L²(ℝ)`. -/
@[expose]
def modulationOp (t : ℝ) : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.multiplicationOperator (modulationSymbol t)

/-- Definitional unfolding of `modulationOp`. -/
theorem modulationOp_def (t : ℝ) :
    modulationOp t = Lp.multiplicationOperator (modulationSymbol t) :=
  rfl

/-- Almost-everywhere action of `modulationOp t` on `L²(ℝ)`. -/
theorem modulationOp_ae (t : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (modulationOp t f : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * f x := by
  rw [modulationOp_def]
  filter_upwards [Lp.multiplicationOperator_ae (modulationSymbol t) f, modulationSymbol_ae t] with
    x hx hs
  rw [hx, hs, smul_eq_mul]

/-- Modulation at parameter `0` is the identity operator on `L²(ℝ)`. -/
@[simp]
theorem modulationOp_zero :
    modulationOp 0 = ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)) := by
  ext f; filter_upwards [modulationOp_ae 0 f] with x hx; simp [hx]

/-- Composition of modulation operators adds the frequency parameters. -/
theorem modulationOp_add (s t : ℝ) :
    modulationOp (s + t) = modulationOp s ∘L modulationOp t := by
  ext f
  filter_upwards [modulationOp_ae (s + t) f, modulationOp_ae s (modulationOp t f),
    modulationOp_ae t f] with x hst hs ht
  simp only [ContinuousLinearMap.comp_apply, hst, hs, ht]
  have hexp : Complex.I * ((s + t : ℝ) : ℂ) * (x : ℂ) =
      Complex.I * (s : ℂ) * (x : ℂ) + Complex.I * (t : ℂ) * (x : ℂ) := by push_cast; ring
  rw [hexp, Complex.exp_add, mul_assoc]

/-- The Hilbert-space adjoint of `modulationOp t` is `modulationOp (-t)`. -/
@[simp]
theorem adjoint_modulationOp (t : ℝ) :
    ContinuousLinearMap.adjoint (modulationOp t) = modulationOp (-t) := by
  rw [modulationOp_def, Lp.adjoint_multiplicationOperator, modulationOp_def]
  congr 1; apply Lp.ext
  filter_upwards [Lp.coeFn_star (modulationSymbol t), modulationSymbol_ae t,
    modulationSymbol_ae (-t)] with x hs ht hneg
  rw [hs, Pi.star_apply, ht, hneg, RCLike.star_def, ← Complex.exp_conj]
  congr 1; simp [mul_assoc]

/-- Each `modulationOp t` preserves the `L²` norm. -/
@[simp]
theorem norm_modulationOp_apply (t : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖modulationOp t f‖ = ‖f‖ := by
  rw [modulationOp_def]
  refine Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one ?_ f
  filter_upwards [modulationSymbol_ae t] with x hx; rw [hx]; exact norm_modulationFun t x

end ModulationSemigroup

section Unimodular

/-- A function `q : ℝ → ℂ` is almost everywhere unimodular if it is `AEStronglyMeasurable` with
respect to Lebesgue measure and `‖q x‖ = 1` for almost every `x : ℝ`. -/
@[expose]
def IsUnimodularAE (q : ℝ → ℂ) : Prop :=
  AEStronglyMeasurable q volume ∧ ∀ᵐ x ∂volume, ‖q x‖ = 1

/-- Definitional unfolding of `IsUnimodularAE`. -/
theorem isUnimodularAE_def (q : ℝ → ℂ) :
    IsUnimodularAE q = (AEStronglyMeasurable q volume ∧ ∀ᵐ x ∂volume, ‖q x‖ = 1) :=
  rfl

/-- Characterization of `IsUnimodularAE`. -/
theorem isUnimodularAE_iff (q : ℝ → ℂ) :
    IsUnimodularAE q ↔ AEStronglyMeasurable q volume ∧ ∀ᵐ x ∂volume, ‖q x‖ = 1 :=
  Iff.rfl

private theorem IsUnimodularAE.memLp_top {q : ℝ → ℂ} (hq : IsUnimodularAE q) :
    MemLp q ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound hq.1 1 (hq.2.mono fun _ hx ↦ hx.le)

/-- Canonical embedding of an almost-everywhere unimodular function `q : ℝ → ℂ` into `L∞(ℝ)`. -/
def IsUnimodularAE.toLpLinf {q : ℝ → ℂ} (hq : IsUnimodularAE q) :
    Lp ℂ ∞ (volume : Measure ℝ) :=
  hq.memLp_top.toLp q

/-- Almost-everywhere evaluation of `IsUnimodularAE.toLpLinf`. -/
theorem IsUnimodularAE.coeFn_toLpLinf {q : ℝ → ℂ} (hq : IsUnimodularAE q) :
    (hq.toLpLinf : ℝ → ℂ) =ᵐ[volume] q :=
  hq.memLp_top.coeFn_toLp

end Unimodular

section DoublyInvariant

private def gaussianWeightFun (x : ℝ) : ℂ :=
  ((Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ)

private theorem integrable_gaussianWeightFun :
    Integrable gaussianWeightFun (volume : Measure ℝ) :=
  ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / 2)).ofReal).congr
    (.of_forall fun x ↦ by dsimp [gaussianWeightFun]; congr 2; ring)

private theorem memLp_gaussianWeightFun_two :
    MemLp gaussianWeightFun 2 (volume : Measure ℝ) := by
  refine (memLp_two_iff_integrable_sq_norm
    integrable_gaussianWeightFun.aestronglyMeasurable).mpr ?_
  refine (integrable_exp_neg_mul_sq zero_lt_one).congr (.of_forall fun x ↦ ?_)
  dsimp only [gaussianWeightFun]
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_nat_mul]
  congr 1; ring

private theorem memLp_gaussianWeightFun_top :
    MemLp gaussianWeightFun ∞ (volume : Measure ℝ) := by
  refine memLp_top_of_bound integrable_gaussianWeightFun.aestronglyMeasurable 1
    (.of_forall fun x ↦ ?_)
  dsimp only [gaussianWeightFun]
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  nlinarith [sq_nonneg x]

private def gaussianWeightLp : Lp ℂ 2 (volume : Measure ℝ) :=
  memLp_gaussianWeightFun_two.toLp gaussianWeightFun

private theorem coeFn_gaussianWeightLp :
    (gaussianWeightLp : ℝ → ℂ) =ᵐ[volume] gaussianWeightFun :=
  memLp_gaussianWeightFun_two.coeFn_toLp

private def gaussianWeightLinf : Lp ℂ ∞ (volume : Measure ℝ) :=
  memLp_gaussianWeightFun_top.toLp gaussianWeightFun

private theorem coeFn_gaussianWeightLinf :
    (gaussianWeightLinf : ℝ → ℂ) =ᵐ[volume] gaussianWeightFun :=
  memLp_gaussianWeightFun_top.coeFn_toLp

private theorem starProjection_eq_zero_of_mem_orthogonal
    (N : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))) [N.HasOrthogonalProjection]
    {y : Lp ℂ 2 (volume : Measure ℝ)} (hy : y ∈ Nᗮ) :
    N.starProjection y = 0 := by
  refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
  have h1 := Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem N y) hy
  have h2 := Submodule.inner_left_of_mem_orthogonal
    (Submodule.starProjection_apply_mem N y) (Submodule.sub_starProjection_mem_orthogonal y)
  rw [inner_sub_left, h1, zero_sub, neg_eq_zero] at h2; exact h2

private theorem inner_starProjection_comm
    (N : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))) [N.HasOrthogonalProjection]
    (g h : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪N.starProjection g, h⟫_ℂ = ⟪g, N.starProjection h⟫_ℂ := by
  have h1 : ⟪N.starProjection g, h - N.starProjection h⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem N g)
      (Submodule.sub_starProjection_mem_orthogonal h)
  have h2 : ⟪g - N.starProjection g, N.starProjection h⟫_ℂ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem N h)
      (Submodule.sub_starProjection_mem_orthogonal g)
  rw [inner_sub_right, sub_eq_zero] at h1; rw [inner_sub_left, sub_eq_zero] at h2
  exact h1.trans h2.symm

private theorem commute_starProjection_of_inv
    (N : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))) [N.HasOrthogonalProjection]
    (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hT : N.map T.toLinearMap ≤ N)
    (hTadj : N.map (ContinuousLinearMap.adjoint T).toLinearMap ≤ N) :
    Commute N.starProjection T := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [mul_apply_eq_comp]
  have h1 : N.starProjection (T (N.starProjection f)) = T (N.starProjection f) :=
    Submodule.starProjection_eq_self_iff.mpr
      (hT ⟨N.starProjection f, Submodule.starProjection_apply_mem N f, rfl⟩)
  have h2 : N.starProjection (T (f - N.starProjection f)) = 0 := by
    refine starProjection_eq_zero_of_mem_orthogonal N
      ((Submodule.mem_orthogonal N _).mpr fun y hy ↦ ?_)
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact Submodule.inner_right_of_mem_orthogonal (hTadj ⟨y, hy, rfl⟩)
      (Submodule.sub_starProjection_mem_orthogonal f)
  calc N.starProjection (T f)
      = N.starProjection (T (N.starProjection f + (f - N.starProjection f))) := by
          rw [add_sub_cancel]
    _ = T (N.starProjection f) := by rw [map_add, map_add, h1, h2, add_zero]

private theorem inner_schwartz_mul_gaussian (φ : SchwartzMap ℝ ℂ)
    (g u : Lp ℂ 2 (volume : Measure ℝ)) :
    let ψ : ℝ → ℂ :=
      fun t ↦ ((2 * Real.pi) ^ (-1 / 2 : ℝ) : ℝ) • bochnerFourier (φ : ℝ → ℂ) (-t)
    ⟪g, (φ.toLp ∞ (volume : Measure ℝ)) • u⟫_ℂ =
      ∫ t : ℝ, ψ t * ⟪g, modulationOp (-t) u⟫_ℂ := by
  intro ψ
  have hψ_int : Integrable ψ (volume : Measure ℝ) := by
    have hc : -(2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by
      linarith [show (0 : ℝ) < (2 * Real.pi)⁻¹ by positivity]
    let c₀ : ℝ := ((2 * Real.pi) ^ (-1 / 2 : ℝ) : ℝ) * ((2 * Real.pi) ^ (-1 / 2 : ℝ) : ℝ)
    have heq : ψ = c₀ • fun t : ℝ ↦ (𝓕 (φ : ℝ → ℂ)) ((-(2 * Real.pi)⁻¹) * t) := by
      ext t; dsimp only [ψ, c₀, Pi.smul_apply]
      rw [bochnerFourier_eq_smul_fourier, Module.finrank_self ℝ, smul_smul]
      simp only [Nat.cast_one, smul_eq_mul, div_eq_mul_inv]; congr 2; ring_nf
    rw [heq]; exact ((𝓕 φ).integrable.comp_mul_left' hc).smul c₀
  have hgu_int : Integrable (fun x : ℝ ↦ ‖g x‖ * ‖u x‖) (volume : Measure ℝ) :=
    (L2.integrable_inner (𝕜 := ℂ) g u).norm.congr
      (.of_forall fun x ↦ by simp [RCLike.inner_apply, mul_comm])
  let F : ℝ × ℝ → ℂ := fun p ↦
    star (g p.1) * (Complex.exp (-Complex.I * (p.2 : ℂ) * (p.1 : ℂ)) * ψ p.2 * u p.1)
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
    ((Lp.aestronglyMeasurable g).star.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      (((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (-Complex.I * (p.2 : ℂ) * (p.1 : ℂ))).aestronglyMeasurable.mul
        (hψ_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)).mul
        ((Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst))
  have hF_int : Integrable F (volume.prod volume) := by
    refine Integrable.mono' (hgu_int.mul_prod hψ_int.norm) hF_meas (.of_forall fun p ↦ ?_)
    dsimp only [F]
    have hnorm_exp : ‖Complex.exp (-Complex.I * (p.2 : ℂ) * (p.1 : ℂ))‖ = 1 := by
      rw [show -Complex.I * (p.2 : ℂ) * (p.1 : ℂ) = ((-(p.2 * p.1) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, norm_mul, hnorm_exp, norm_star, one_mul]
    linarith [mul_nonneg (norm_nonneg (g p.1))
      (mul_nonneg (norm_nonneg (u p.1)) (norm_nonneg (ψ p.2)))]
  have hLHS : ⟪g, (φ.toLp ∞ (volume : Measure ℝ)) • u⟫_ℂ = ∫ x : ℝ, ∫ t : ℝ, F (x, t) := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (φ.toLp ∞ (volume : Measure ℝ)) u,
      φ.coeFn_toLp ∞ (volume : Measure ℝ)] with x hsmul hφx
    rw [hsmul, Pi.smul_apply', hφx, smul_eq_mul, RCLike.inner_apply]
    have hinv : φ x = ∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * ψ t := by
      have h0 := Lp.bochnerFourier_bochnerFourier_neg_schwartz φ x
      rw [bochnerFourier_def, Module.finrank_self ℝ] at h0; simp only [Nat.cast_one] at h0
      rw [← h0, ← integral_smul]; refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [ψ]; rw [RCLike.inner_apply t x, conj_trivial, Complex.real_smul,
        Complex.real_smul, smul_eq_mul, show (-(1 : ℝ) / 2 : ℝ) = -1 / 2 by norm_num,
        show -(((x * t : ℝ) : ℂ)) * Complex.I = -Complex.I * (t : ℂ) * (x : ℂ) by
          push_cast; ring]; ring
    rw [hinv, ← integral_mul_const, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun t ↦ by dsimp only [F, RCLike.star_def]; ring)
  have hRHS : ∫ t : ℝ, ∫ x : ℝ, F (x, t) = ∫ t : ℝ, ψ t * ⟪g, modulationOp (-t) u⟫_ℂ := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; rw [L2.inner_def, ← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [modulationOp_ae (-t) u] with x hx
    dsimp only [F, RCLike.star_def]; rw [hx, RCLike.inner_apply,
      show Complex.I * ((-t : ℝ) : ℂ) * (x : ℂ) = -Complex.I * (t : ℂ) * (x : ℂ) by
        push_cast; ring]; ring
  rw [hLHS, integral_integral_swap hF_int, hRHS]

private theorem dense_schwartz_smul_gaussian :
    DenseRange (fun φ : SchwartzMap ℝ ℂ ↦
      (φ.toLp ∞ (volume : Measure ℝ)) • gaussianWeightLp) := by
  let T : SchwartzMap ℝ ℂ →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    { toFun := fun φ ↦ (φ.toLp ∞ (volume : Measure ℝ)) • gaussianWeightLp
      map_add' := fun φ₁ φ₂ ↦ Lp.ext <| by
        filter_upwards [Lp.coeFn_lpSMul (r := 2) ((φ₁ + φ₂).toLp ∞ (volume : Measure ℝ))
            gaussianWeightLp, (φ₁ + φ₂).coeFn_toLp ∞ (volume : Measure ℝ),
          Lp.coeFn_add ((φ₁.toLp ∞ (volume : Measure ℝ)) • gaussianWeightLp)
            ((φ₂.toLp ∞ (volume : Measure ℝ)) • gaussianWeightLp),
          Lp.coeFn_lpSMul (r := 2) (φ₁.toLp ∞ (volume : Measure ℝ)) gaussianWeightLp,
          Lp.coeFn_lpSMul (r := 2) (φ₂.toLp ∞ (volume : Measure ℝ)) gaussianWeightLp,
          φ₁.coeFn_toLp ∞ (volume : Measure ℝ), φ₂.coeFn_toLp ∞ (volume : Measure ℝ)] with
          x h1 h2 h3 h4 h5 h6 h7
        simp only [h1, h2, h3, h4, h5, h6, h7, Pi.smul_apply', Pi.add_apply, add_apply,
          smul_eq_mul]; ring
      map_smul' := fun c φ ↦ Lp.ext <| by
        filter_upwards [Lp.coeFn_lpSMul (r := 2) ((c • φ).toLp ∞ (volume : Measure ℝ))
            gaussianWeightLp, (c • φ).coeFn_toLp ∞ (volume : Measure ℝ),
          Lp.coeFn_smul c ((φ.toLp ∞ (volume : Measure ℝ)) • gaussianWeightLp),
          Lp.coeFn_lpSMul (r := 2) (φ.toLp ∞ (volume : Measure ℝ)) gaussianWeightLp,
          φ.coeFn_toLp ∞ (volume : Measure ℝ)] with x h1 h2 h3 h4 h5
        simp only [RingHom.id_apply, h1, h2, h3, h4, h5, Pi.smul_apply', Pi.smul_apply, smul_apply,
          smul_eq_mul]; ring }
  have hS_top : (LinearMap.range T).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]; intro g hg
    rw [Submodule.mem_orthogonal] at hg
    have hg_schwartz : ∀ φ : SchwartzMap ℝ ℂ,
        ⟪gaussianWeightLinf • g, φ.toLp 2 (volume : Measure ℝ)⟫_ℂ = 0 := fun φ ↦ by
      have h0' : ⟪g, T φ⟫_ℂ = 0 := by
        rw [← inner_conj_symm, hg (T φ) (Submodule.le_topologicalClosure _ ⟨φ, rfl⟩), map_zero]
      rw [L2.inner_def] at h0' ⊢; refine (integral_congr_ae ?_).trans h0'
      filter_upwards [Lp.coeFn_lpSMul (r := 2) gaussianWeightLinf g, coeFn_gaussianWeightLinf,
        Lp.coeFn_lpSMul (r := 2) (φ.toLp ∞ (volume : Measure ℝ)) gaussianWeightLp,
        coeFn_gaussianWeightLp, φ.coeFn_toLp 2 (volume : Measure ℝ),
        φ.coeFn_toLp ∞ (volume : Measure ℝ)] with x h1 h2 h3 h4 h5 h6
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, h1, h2, h3, h4, h5, h6, Pi.smul_apply',
        smul_eq_mul, RCLike.inner_apply, map_mul, gaussianWeightFun, Complex.conj_ofReal]; ring
    have hwg_zero : gaussianWeightLinf • g = 0 := by
      refine ext_inner_right ℂ fun h ↦ ?_
      simpa using DenseRange.induction_on (p := fun v ↦ ⟪gaussianWeightLinf • g, v⟫_ℂ = 0)
        (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) h
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hg_schwartz
    apply Lp.ext
    filter_upwards [Lp.coeFn_lpSMul (r := 2) gaussianWeightLinf g, coeFn_gaussianWeightLinf,
      Lp.coeFn_zero ℂ 2 (volume : Measure ℝ), Lp.ext_iff.mp hwg_zero] with x h1 h2 hz h0
    rw [h1, Pi.smul_apply', h2, smul_eq_mul, hz] at h0
    rw [hz]; exact (mul_eq_zero.mp h0).resolve_left (by simp [gaussianWeightFun])
  intro f; change f ∈ closure (LinearMap.range T : Set (Lp ℂ 2 (volume : Measure ℝ)))
  rw [← Submodule.topologicalClosure_coe, hS_top]; trivial

private theorem starProjection_schwartz_smul_gaussian
    (N : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))) [N.HasOrthogonalProjection]
    (hN_inv : ∀ t : ℝ, N.map (modulationOp t).toLinearMap ≤ N)
    (φ : SchwartzMap ℝ ℂ) :
    N.starProjection ((φ.toLp ∞ (volume : Measure ℝ)) • gaussianWeightLp) =
      (φ.toLp ∞ (volume : Measure ℝ)) • (N.starProjection gaussianWeightLp) := by
  have hcomm : ∀ t : ℝ, Commute N.starProjection (modulationOp t) := fun t ↦
    commute_starProjection_of_inv N (modulationOp t) (hN_inv t)
      (by rw [adjoint_modulationOp]; exact hN_inv (-t))
  refine ext_inner_left ℂ fun g ↦ ?_
  rw [← inner_starProjection_comm N g,
    inner_schwartz_mul_gaussian φ (N.starProjection g) gaussianWeightLp,
    inner_schwartz_mul_gaussian φ g (N.starProjection gaussianWeightLp)]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only; congr 1
  have hcomm_apply := DFunLike.congr_fun (hcomm (-t)).eq gaussianWeightLp
  simp only [mul_apply_eq_comp] at hcomm_apply; rw [inner_starProjection_comm N g, hcomm_apply]

/-- **Wiener's Classification of Doubly Invariant Subspaces on $L^2(\mathbb{R})$**: every closed
subspace $N \subseteq L^2(\mathbb{R})$ invariant under the full modulation group
$\{\mathcal{S}_t : t \in \mathbb{R}\}$ consists of all $L^2(\mathbb{R})$ functions vanishing
almost everywhere outside a measurable set $A \subseteq \mathbb{R}$. -/
theorem doublyInvariantSubspace_classification
    (N : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    (hN_closed : IsClosed (N : Set (Lp ℂ 2 (volume : Measure ℝ))))
    (hN_inv : ∀ t : ℝ, N.map (modulationOp t).toLinearMap ≤ N) :
    ∃ A : Set ℝ, MeasurableSet A ∧
      (N : Set (Lp ℂ 2 (volume : Measure ℝ))) =
        {f : Lp ℂ 2 (volume : Measure ℝ) | ∀ᵐ x ∂volume, x ∉ A → f x = 0} := by
  have : N.HasOrthogonalProjection :=
    (Submodule.hasOrthogonalProjection_iff_isClosed).mpr hN_closed
  let P := N.starProjection; let χ := P gaussianWeightLp
  let χ_meas : ℝ → ℂ := (Lp.aestronglyMeasurable χ).mk χ
  have hχ_meas : Measurable χ_meas := (Lp.aestronglyMeasurable χ).stronglyMeasurable_mk.measurable
  have hχ_ae : (χ : ℝ → ℂ) =ᵐ[volume] χ_meas := (Lp.aestronglyMeasurable χ).ae_eq_mk
  let m : ℝ → ℂ := fun x ↦ χ_meas x / gaussianWeightFun x
  have hm_meas : Measurable m :=
    hχ_meas.div (by unfold gaussianWeightFun; fun_prop : Continuous gaussianWeightFun).measurable
  have hP_schwartz : ∀ φ : SchwartzMap ℝ ℂ,
      (P ((φ.toLp ∞ (volume : Measure ℝ)) • gaussianWeightLp) : ℝ → ℂ) =ᵐ[volume]
        fun x ↦ m x * ((φ.toLp ∞ (volume : Measure ℝ)) • gaussianWeightLp) x := fun φ ↦ by
    filter_upwards [Lp.ext_iff.mp (starProjection_schwartz_smul_gaussian N hN_inv φ),
      Lp.coeFn_lpSMul (r := 2) (φ.toLp ∞ (volume : Measure ℝ)) χ,
      Lp.coeFn_lpSMul (r := 2) (φ.toLp ∞ (volume : Measure ℝ)) gaussianWeightLp,
      coeFn_gaussianWeightLp, hχ_ae] with x hx hsmul1 hsmul2 hw hχx
    rw [hx, hsmul1, Pi.smul_apply', hsmul2, Pi.smul_apply', hw, hχx, smul_eq_mul, smul_eq_mul]
    have hne : gaussianWeightFun x ≠ 0 := by simp [gaussianWeightFun]
    dsimp only [m]; field_simp [hne]
  have hm_bound : ∀ᵐ x ∂volume, ‖m x‖ ≤ 1 := by
    rw [ae_iff]; by_contra hpos
    have hex_n : ∃ n : ℕ, volume {x : ℝ | 1 + 1 / ((n : ℝ) + 1) < ‖m x‖} ≠ 0 := by
      by_contra hall; push Not at hall
      refine hpos (measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hall))
      simp only [Set.mem_ofPred_eq, not_le, Set.mem_iUnion] at hx ⊢
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (‖m x‖ - 1)); refine ⟨n, ?_⟩
      have hdiff : 0 < ‖m x‖ - 1 := by linarith
      have hn1 : 1 / (‖m x‖ - 1) < (n : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ hdiff] at hn1
      have hdiv : 1 / ((n : ℝ) + 1) < ‖m x‖ - 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
      linarith
    obtain ⟨n, hn_pos⟩ := hex_n
    obtain ⟨E, hE_meas, hETn, hE_pos, hE_top⟩ := Measure.exists_subset_measure_lt_top
      (measurableSet_lt measurable_const hm_meas.norm) (pos_iff_ne_zero.mpr hn_pos)
    let f₀ := indicatorConstLp 2 hE_meas hE_top.ne (1 : ℂ)
    have hf₀_pos : 0 < ‖f₀‖ := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
      simp only [norm_one, one_mul, ENNReal.toReal_ofNat]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hE_pos.ne' hE_top.ne) _
    let χE_fun : ℝ → ℂ := E.indicator 1
    have hχE_mem : MemLp χE_fun ∞ (volume : Measure ℝ) :=
      memLp_top_of_bound (measurable_const.indicator hE_meas).aestronglyMeasurable 1
        (.of_forall fun x ↦ by by_cases hx : x ∈ E <;> simp [χE_fun, hx])
    let M_E : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
      Lp.multiplicationOperator (hχE_mem.toLp χE_fun)
    have hME_f₀ : M_E f₀ = f₀ := Lp.ext <| by
      filter_upwards [Lp.multiplicationOperator_ae (hχE_mem.toLp χE_fun) f₀,
        hχE_mem.coeFn_toLp, indicatorConstLp_coeFn (p := 2) (s := E) (c := (1 : ℂ))] with x h1 h2 h3
      rw [h1, h2, h3, smul_eq_mul]; by_cases hx : x ∈ E <;> simp [χE_fun, hx]
    obtain ⟨v_seq, hv_in, hv_tendsto⟩ :=
      mem_closure_iff_seq_limit.mp (dense_schwartz_smul_gaussian f₀)
    choose u_seq hu_eq using hv_in
    let c : ℝ := 1 + 1 / ((n : ℝ) + 1)
    have hc_gt1 : 1 < c := by dsimp [c]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hstep : ∀ k : ℕ, c * ‖M_E (v_seq k)‖ ≤ ‖v_seq k‖ := fun k ↦ by
      have hae : ∀ᵐ x ∂volume, ‖((c : ℂ) • M_E (v_seq k)) x‖ ≤ ‖(P (v_seq k)) x‖ := by
        filter_upwards [Lp.coeFn_smul (c : ℂ) (M_E (v_seq k)),
          Lp.multiplicationOperator_ae (hχE_mem.toLp χE_fun) (v_seq k),
          hχE_mem.coeFn_toLp, hP_schwartz (u_seq k)] with x h1 h2 h3 h4
        rw [h1, Pi.smul_apply, h2, h3, smul_eq_mul, smul_eq_mul, ← hu_eq k, h4,
          norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ c)]
        by_cases hx : x ∈ E
        · simp only [χE_fun, Set.indicator_of_mem hx, Pi.one_apply, norm_one, one_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right (hETn hx).le (norm_nonneg _)
        · simp only [χE_fun, Set.indicator_of_notMem hx, norm_zero, zero_mul, mul_zero]; positivity
      have hnorm_le := Lp.norm_le_norm_of_ae_le hae
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ c)] at hnorm_le
      exact hnorm_le.trans (Submodule.norm_starProjection_apply_le N (v_seq k))
    have hcontra : c * ‖f₀‖ ≤ ‖f₀‖ := by
      have h1 : Tendsto (fun k ↦ c * ‖M_E (v_seq k)‖) atTop (𝓝 (c * ‖M_E f₀‖)) :=
        tendsto_const_nhds.mul
          ((continuous_norm.tendsto _).comp ((M_E.continuous.tendsto f₀).comp hv_tendsto))
      rw [hME_f₀] at h1
      exact le_of_tendsto_of_tendsto' h1 ((continuous_norm.tendsto f₀).comp hv_tendsto) hstep
    nlinarith
  have hm_memLp : MemLp m ∞ (volume : Measure ℝ) :=
    memLp_top_of_bound hm_meas.aestronglyMeasurable 1 hm_bound
  let mLp := hm_memLp.toLp m
  have hP_eq_mul : P = Lp.multiplicationOperator mLp := by
    refine ContinuousLinearMap.ext fun f ↦ DenseRange.induction_on
      (p := fun g ↦ P g = Lp.multiplicationOperator mLp g) dense_schwartz_smul_gaussian f
      (isClosed_eq P.continuous (Lp.multiplicationOperator mLp).continuous) fun φ ↦ Lp.ext ?_
    filter_upwards [hP_schwartz φ,
      Lp.multiplicationOperator_ae mLp ((φ.toLp ∞ (volume : Measure ℝ)) • gaussianWeightLp),
      hm_memLp.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3, smul_eq_mul]
  have hm_bit : ∀ᵐ x ∂volume, m x = 0 ∨ m x = 1 := by
    have hidem := Submodule.starProjection_eq_self_iff.mpr
      (Submodule.starProjection_apply_mem N gaussianWeightLp)
    change P (P gaussianWeightLp) = P gaussianWeightLp at hidem
    rw [hP_eq_mul] at hidem
    filter_upwards [Lp.ext_iff.mp hidem,
      Lp.multiplicationOperator_ae mLp (Lp.multiplicationOperator mLp gaussianWeightLp),
      Lp.multiplicationOperator_ae mLp gaussianWeightLp,
      hm_memLp.coeFn_toLp, coeFn_gaussianWeightLp] with x h1 h2 h3 h4 h5
    rw [h2, h3, h4, h5, smul_eq_mul, smul_eq_mul] at h1
    have hne : gaussianWeightFun x ≠ 0 := by simp [gaussianWeightFun]
    have hsq : m x * m x = m x := mul_right_cancel₀ hne (by linear_combination h1)
    rcases mul_eq_zero.mp (show m x * (m x - 1) = 0 by linear_combination hsq) with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1')
  let A : Set ℝ := {x : ℝ | (1 / 2 : ℝ) < (m x).re}
  refine ⟨A, measurableSet_lt measurable_const (Complex.measurable_re.comp hm_meas), ?_⟩
  ext f; simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  rw [← Submodule.starProjection_eq_self_iff]
  change P f = f ↔ ∀ᵐ x ∂volume, x ∉ A → f x = 0
  rw [hP_eq_mul, Lp.ext_iff]; constructor
  · intro hf
    filter_upwards [hf, Lp.multiplicationOperator_ae mLp f, hm_memLp.coeFn_toLp,
      hm_bit] with x hfx hmul hm0 hbit hxA
    rw [hmul, hm0, smul_eq_mul] at hfx
    rcases hbit with h0 | h1
    · rw [h0, zero_mul] at hfx; exact hfx.symm
    · exfalso; apply hxA; simp only [A, Set.mem_ofPred_eq, h1, Complex.one_re]; norm_num
  · intro hf
    filter_upwards [hf, Lp.multiplicationOperator_ae mLp f, hm_memLp.coeFn_toLp,
      hm_bit] with x hfx hmul hm0 hbit
    rw [hmul, hm0, smul_eq_mul]
    rcases hbit with h0 | h1
    · rw [h0, hfx (by simp only [A, Set.mem_ofPred_eq, h0, Complex.zero_re]; norm_num), mul_zero]
    · rw [h1, one_mul]

end DoublyInvariant

end MeasureTheory

module

public import PaperLib.Analysis.PDE.AvellanedaLin.CorrectedAffine
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Avellaneda–Lin One-Step Excess Decay by Compactness

This module establishes the core compactness / one-step excess decay lemma
(`PaperLib.AvellanedaLin.oneStep_excess_decay`) in the Avellaneda–Lin (1987) regularity theory for
second-order divergence-form elliptic systems with rapidly oscillating `ℤᵈ`-periodic
coefficients.

## Main Result

* `PaperLib.AvellanedaLin.oneStep_excess_decay`: given a `ℤᵈ`-periodic, symmetric, continuous,
  uniformly elliptic matrix field `A : ℝᵈ → M_{d×d}(ℝ)` and a Campanato exponent `μ ∈ (0, 1)`,
  there exist universal constants `θ ∈ (0, 1/4]`, `ε₀ > 0`, and `C_step > 0` such that whenever
  `0 < ε < ε₀`, `z ∈ ℝᵈ`, and `u ∈ W^{1,2}(B(0, 1))` solves `-div (A (ε⁻¹ • x + z) ∇u) = 0`
  weakly with `⨍_{B(0, 1)} |u|² ≤ 1`, there exist `a ∈ ℝ` and `p ∈ ℝᵈ` with `|a| + ‖p‖ ≤ C_step`
  such that `⨍_{B(0, θ)} |u(x) - (a + ⟪p, x⟫ + ε ∑_j p_j χ_j(ε⁻¹ x + z))|² ≤ θ ^ (2 + 2 * μ)`,
  proved under standard Lean axioms.

## Proof Architecture

We argue by contradiction along a sequence `(ε_k, z_k, u_k)` with `ε_k → 0`:
1. Interior Caccioppoli (`ball_caccioppoli`) gives uniform `W^{1,2}(B(0, 7/8))` bounds.
2. Local Rellich–Kondrachov (`W1p.isCompactOperator_valueL_restrictL`) gives strong
   `L²(B(0, 3/4))` convergence `u_k → v₀`, while reflexivity / Šmulian weak sequential
   compactness yields weak `L²(B(0, 3/4); ℝᵈ)` limits `∇u_k ⇀ g₀` and
   `A_k ∇u_k ⇀ ξ₀`.
3. Tartar's method of oscillating test functions, testing `u_k` against `ψ • w_{j,k}` and the
   corrected affine solutions `w_{j,k}` against `ψ • u_k` (and using symmetry of `A`), identifies
   `ξ₀ = A_hom ∇u₀` a.e. on `B(0, 3/4)`, showing `u₀` is `A_hom`-harmonic.
4. Applying `constantCoeff_quadratic_approx` to `u₀` and comparing on `B(0, θ)` yields a
   contradiction for large `k`.

## References

* M. Avellaneda and F.-H. Lin, *Compactness methods in the theory of homogenization*,
  Comm. Pure Appl. Math. **40** (1987), no. 6, 803–847.
  DOI: `10.1002/cpa.3160400607`.
* L. Tartar, *The General Theory of Homogenization: A Personalized Introduction*,
  Lecture Notes of the Unione Matematica Italiana **7**, Springer, Berlin, 2009.
  ISBN: `978-3-642-05194-4`.
* Z. Shen, *Periodic Homogenization of Elliptic Systems*, Operator Theory: Advances and
  Applications **269**, Birkhäuser/Springer, Cham, 2018, Chapter 3.
  DOI: `10.1007/978-3-319-91214-1`.
-/

open scoped BigOperators ENNReal NNReal InnerProductSpace ContDiff Distributions Gradient Matrix
open MeasureTheory TopologicalSpace Filter Topology TauCeti

namespace PaperLib
namespace AvellanedaLin

/-! ### 1. Hilbert-Space Weak Compactness & Strong-Weak Pairing -/

private lemma matrixBilinearForm_eq_inner {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v w : EuclideanSpace ℝ (Fin d)) :
    TauCeti.PDE.matrixBilinearForm M v w = ⟪Matrix.toEuclideanLin M w, v⟫_ℝ := by
  rw [TauCeti.PDE.matrixBilinearForm_apply, PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change v.ofLp i * (M.mulVec w.ofLp) i = v.ofLp i * (M.mulVec w.ofLp) i
  rfl

private lemma norm_toEuclideanLin_le_of_elliptic {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    (y ξ : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin (A y) ξ‖ ≤ Lam * ‖ξ‖ := by
  set η := Matrix.toEuclideanLin (A y) ξ
  have hLam : 0 ≤ Lam := hEll.upper_nonneg
  by_cases hη : ‖η‖ = 0
  · rw [hη]; positivity
  · have hη_pos : 0 < ‖η‖ := lt_of_le_of_ne (norm_nonneg η) (Ne.symm hη)
    have hsq : ‖η‖ * ‖η‖ ≤ Lam * ‖η‖ * ‖ξ‖ := by
      calc ‖η‖ * ‖η‖ = ⟪η, η⟫_ℝ := by rw [real_inner_self_eq_norm_sq, sq]
        _ = TauCeti.PDE.matrixBilinearForm (A y) η ξ :=
            (matrixBilinearForm_eq_inner (A y) η ξ).symm
        _ ≤ |TauCeti.PDE.matrixBilinearForm (A y) η ξ| := le_abs_self _
        _ ≤ Lam * ‖η‖ * ‖ξ‖ := by
            simpa [mul_assoc] using hEll.upper_bound (Set.mem_univ y) η ξ
    have hsq' : ‖η‖ * ‖η‖ ≤ ‖η‖ * (Lam * ‖ξ‖) := by linarith
    exact le_of_mul_le_mul_left hsq' hη_pos

private lemma memLp_of_continuous_compact {α F : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ] [NormedAddCommGroup F]
    [SecondCountableTopologyEither α F]
    {f : α → F} (hf : Continuous f) {K : Set α} (hK : IsCompact K)
    (hμK : ∀ᵐ x ∂μ, x ∈ K) : MemLp f 2 μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (hμK.mono fun x hx ↦ hC x hx)

private lemma memLp_integrable_inner {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : α → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ := by
  have hprod : Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ :=
    hf.norm.integrable_mul hg.norm
  exact hprod.mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm (f x) (g x))

private lemma tendsto_inner_of_tendsto_weak_strong {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F h : ℕ → H} {F₀ h₀ : H} {C : ℝ} (hC : ∀ k, ‖F k‖ ≤ C)
    (hF : ∀ g : H, Tendsto (fun k ↦ ⟪F k, g⟫_ℝ) atTop (𝓝 ⟪F₀, g⟫_ℝ))
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (fun k ↦ ⟪F k, h k⟫_ℝ) atTop (𝓝 ⟪F₀, h₀⟫_ℝ) := by
  have h1 : Tendsto (fun k ↦ ⟪F k, h k - h₀⟫_ℝ) atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun k ↦ max C 0 * ‖h k - h₀‖) atTop (𝓝 0) := by
      have hsub : Tendsto (fun k ↦ ‖h k - h₀‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hh
      simpa [mul_zero] using hsub.const_mul (max C 0)
    refine squeeze_zero_norm (fun k ↦ ?_) hlim0
    rw [Real.norm_eq_abs]
    calc |⟪F k, h k - h₀⟫_ℝ| ≤ ‖F k‖ * ‖h k - h₀‖ := abs_real_inner_le_norm _ _
      _ ≤ max C 0 * ‖h k - h₀‖ :=
          mul_le_mul_of_nonneg_right ((hC k).trans (le_max_left C 0)) (norm_nonneg _)
  have h2 := h1.add (hF h₀)
  rw [zero_add] at h2
  refine h2.congr fun k ↦ ?_
  rw [inner_sub_right, sub_add_cancel]

private lemma exists_subseq_weak_tendsto_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : ℕ → H} {R : ℝ} (hf : ∀ k, ‖f k‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (f₀ : H), StrictMono φ ∧
      ∀ g : H, Tendsto (fun k ↦ ⟪f (φ k), g⟫_ℝ) atTop (𝓝 ⟪f₀, g⟫_ℝ) := by
  have hK : IsCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R) :=
    TauCeti.isCompact_toWeakSpace_closedBall
      (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (𝕜 := ℝ) (E := H)) 0 R
  have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hK
  have hmem : ∀ k, toWeakSpace ℝ H (f k) ∈ toWeakSpace ℝ H '' Metric.closedBall (0 : H) R :=
    fun k ↦ ⟨f k, by simpa [Metric.mem_closedBall, dist_zero_right] using hf k, rfl⟩
  obtain ⟨w₀, ⟨f₀, _, rfl⟩, φ, hφ, hlim⟩ := hseq hmem
  refine ⟨φ, f₀, hφ, fun g ↦ ?_⟩
  have hdual := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim)
    ((InnerProductSpace.toDual ℝ H) g)
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm] at hdual
  exact hdual.congr fun k ↦ by
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]

private lemma exists_fluxL2 {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ε : ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (u : W1p volume Ω 2) :
    ∃ F : Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        (fun x ↦ Matrix.toEuclideanLin (A (ε⁻¹ • x + z)) (W1p.gradient u x)) ∧
      ‖F‖ ≤ Lam * ‖W1p.gradient u‖ := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hLam : 0 ≤ Lam := hEll.upper_nonneg
  let toCLM : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun M ↦ (Matrix.toEuclideanLin M).toContinuousLinearMap
      map_add' := fun M N ↦ by ext v; simp
      map_smul' := fun c M ↦ by ext v; simp }
  have hmap_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      toCLM (A (ε⁻¹ • x + z))) :=
    toCLM.continuous_of_finiteDimensional.comp
      (hA_cont.comp ((continuous_const_smul ε⁻¹).add continuous_const))
  have haesm : AEStronglyMeasurable
      (fun x ↦ Matrix.toEuclideanLin (A (ε⁻¹ • x + z)) (W1p.gradient u x)) μ :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin d)) (F := EuclideanSpace ℝ (Fin d))).continuous
        |>.comp_aestronglyMeasurable
          (hmap_cont.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable (W1p.gradient u)))
  have hmem : MemLp
      (fun x ↦ Matrix.toEuclideanLin (A (ε⁻¹ • x + z)) (W1p.gradient u x)) 2 μ := by
    refine MemLp.of_le_mul (c := Lam) (Lp.memLp (W1p.gradient u)) haesm ?_
    filter_upwards with x
    exact norm_toEuclideanLin_le_of_elliptic hEll (ε⁻¹ • x + z) (W1p.gradient u x)
  refine ⟨hmem.toLp _, hmem.coeFn_toLp, ?_⟩
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp]
  have hle : eLpNorm
      (fun x ↦ Matrix.toEuclideanLin (A (ε⁻¹ • x + z)) (W1p.gradient u x)) 2 μ ≤
      ENNReal.ofReal Lam * eLpNorm (W1p.gradient u) 2 μ := by
    calc eLpNorm (fun x ↦ Matrix.toEuclideanLin (A (ε⁻¹ • x + z)) (W1p.gradient u x)) 2 μ
        ≤ eLpNorm (Lam • fun x ↦ ‖W1p.gradient u x‖) 2 μ :=
          eLpNorm_mono_ae haesm (Eventually.of_forall fun x ↦ by
            simpa [Real.norm_eq_abs, abs_of_nonneg hLam, Pi.smul_apply, smul_eq_mul] using
              norm_toEuclideanLin_le_of_elliptic hEll (ε⁻¹ • x + z) (W1p.gradient u x))
      _ = ENNReal.ofReal Lam * eLpNorm (fun x ↦ ‖W1p.gradient u x‖) 2 μ := by
          simpa [Real.eNorm_eq_ofReal hLam] using
            eLpNorm_const_smul Lam (fun x ↦ ‖W1p.gradient u x‖) (p := 2) (μ := μ)
      _ = ENNReal.ofReal Lam * eLpNorm (W1p.gradient u) 2 μ := by
          rw [eLpNorm_norm]
          exact Lp.aestronglyMeasurable _
  calc (eLpNorm
        (fun x ↦ Matrix.toEuclideanLin (A (ε⁻¹ • x + z)) (W1p.gradient u x)) 2 μ).toReal
      ≤ (ENNReal.ofReal Lam * eLpNorm (W1p.gradient u) 2 μ).toReal :=
        ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top (W1p.gradient u))) hle
    _ = Lam * (eLpNorm (W1p.gradient u) 2 μ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hLam]

private lemma memLp_smul_bounded_continuous {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} (hf : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hg : Continuous g) (hgM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖g x‖ ≤ M) :
    MemLp (fun x ↦ f x • g x) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine MemLp.of_le_mul (c := M) hf (hf.aestronglyMeasurable.smul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hgM x hx) (abs_nonneg _)

private lemma tendsto_smul_toLp_of_tendsto {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {f₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : Tendsto f atTop (𝓝 f₀))
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} (hM : 0 ≤ M) (hg : Continuous g)
    (hgM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖g x‖ ≤ M) :
    Tendsto
      (fun k ↦ (memLp_smul_bounded_continuous (Lp.memLp (f k)) hg hgM).toLp
        (fun x ↦ f k x • g x))
      atTop
      (𝓝 ((memLp_smul_bounded_continuous (Lp.memLp f₀) hg hgM).toLp
        (fun x ↦ f₀ x • g x))) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun k ↦ M * ‖f k - f₀‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ ‖f k - f₀‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hf
    simpa [mul_zero] using h0.const_mul M
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim
  have hmk := memLp_smul_bounded_continuous (Lp.memLp (f k)) hg hgM
  have hm0 := memLp_smul_bounded_continuous (Lp.memLp f₀) hg hgM
  let Lk := hmk.toLp (fun x ↦ f k x • g x)
  let L0 := hm0.toLp (fun x ↦ f₀ x • g x)
  have hsub_ae : ((Lk - L0 : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[μ] fun x ↦ (f k - f₀) x • g x := by
    filter_upwards [Lp.coeFn_sub Lk L0, hmk.coeFn_toLp, hm0.coeFn_toLp,
      Lp.coeFn_sub (f k) f₀] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply, sub_smul]
  change ‖Lk - L0‖ ≤ M * ‖f k - f₀‖
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hsub_ae]
  have hle : eLpNorm (fun x ↦ (f k - f₀) x • g x) 2 μ ≤
      ENNReal.ofReal M * eLpNorm (f k - f₀) 2 μ := by
    calc eLpNorm (fun x ↦ (f k - f₀) x • g x) 2 μ
        ≤ eLpNorm (M • fun x ↦ ‖(f k - f₀) x‖) 2 μ := by
          refine eLpNorm_mono_ae
            ((Lp.aestronglyMeasurable (f k - f₀)).smul hg.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
          rw [norm_smul, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hM (abs_nonneg _)), mul_comm]
          exact mul_le_mul_of_nonneg_right (hgM x hx) (abs_nonneg _)
      _ = ENNReal.ofReal M * eLpNorm (fun x ↦ ‖(f k - f₀) x‖) 2 μ := by
          simpa [Real.eNorm_eq_ofReal hM] using
            eLpNorm_const_smul M (fun x ↦ ‖(f k - f₀) x‖) (p := 2) (μ := μ)
      _ = ENNReal.ofReal M * eLpNorm (f k - f₀) 2 μ := by
          rw [eLpNorm_norm]
          exact Lp.aestronglyMeasurable _
  calc (eLpNorm (fun x ↦ (f k - f₀) x • g x) 2 μ).toReal
      ≤ (ENNReal.ofReal M * eLpNorm (f k - f₀) 2 μ).toReal :=
        ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top (f k - f₀))) hle
    _ = M * (eLpNorm (f k - f₀) 2 μ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]

/-! ### 2. Weak Limit Sobolev Structure & Tartar Div-Curl Identification -/

private lemma hasWeakFDerivOn_of_weak_limit {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : ℕ → W1p volume Ω 2}
    {v₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {g₀ : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hv : Tendsto (fun k ↦ W1p.value (u k)) atTop (𝓝 v₀))
    (hg : ∀ h : Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      Tendsto (fun k ↦ ⟪W1p.gradient (u k), h⟫_ℝ) atTop (𝓝 ⟪g₀, h⟫_ℝ)) :
    HasWeakFDerivOn volume Ω (v₀ : EuclideanSpace ℝ (Fin d) → ℝ)
      (fun x ↦ innerSL ℝ (g₀ x)) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  rw [hasWeakFDerivOn_iff]
  intro v
  rw [hasWeakLineDerivOn_iff_testFunction]
  have hv₀_int : IntegrableOn (v₀ : EuclideanSpace ℝ (Fin d) → ℝ) (Ω : Set _) volume :=
    (Lp.memLp v₀).integrable one_le_two
  have hgv_int : IntegrableOn (fun x ↦ ⟪g₀ x, v⟫_ℝ) (Ω : Set _) volume :=
    memLp_integrable_inner (Lp.memLp g₀) (memLp_const v)
  refine ⟨inferInstance, hv₀_int.locallyIntegrableOn, hgv_int.locallyIntegrableOn, ?_⟩
  intro φ
  have hsupp_ld : ∀ x ∉ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v = 0 := fun x hx ↦ by
    have hnb : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
      fun h ↦ hx (φ.tsupport_subset h)
    have h0 : (φ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hnb
    rw [h0.lineDeriv_eq]
    simp [lineDeriv]
  have hsupp_φ : ∀ x ∉ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h))
  have hld_cont :
      Continuous (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v) := by
    have hEq : (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v) =
        fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v := funext fun x ↦
      (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
    rw [hEq]
    exact (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hld_mem :
      MemLp (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v) 2 μ :=
    memLp_of_continuous_compact hld_cont hΩ.isCompact_closure
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hx ↦ subset_closure hx)
  have hφv_mem : MemLp (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • v) 2 μ :=
    memLp_of_continuous_compact (φ.continuous.smul continuous_const) hΩ.isCompact_closure
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hx ↦ subset_closure hx)
  have hlhs_eq : ∀ f : Lp ℝ 2 μ,
      (∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v • f x) =
        ⟪hld_mem.toLp _, f⟫_ℝ := fun f ↦ by
    rw [L2.inner_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set _))
      (fun x hx ↦ by rw [hsupp_ld x hx, zero_smul])]
    refine integral_congr_ae ?_
    filter_upwards [hld_mem.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
  have hrhs_eq : ∀ g : Lp (EuclideanSpace ℝ (Fin d)) 2 μ,
      (∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • ⟪g x, v⟫_ℝ) =
        ⟪g, hφv_mem.toLp _⟫_ℝ := fun g ↦ by
    rw [L2.inner_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set _))
      (fun x hx ↦ by rw [hsupp_φ x hx, zero_smul])]
    refine integral_congr_ae ?_
    filter_upwards [hφv_mem.coeFn_toLp] with x hx
    rw [hx, inner_smul_right, smul_eq_mul]
  have hstep : ∀ k, ⟪hld_mem.toLp _, W1p.value (u k)⟫_ℝ =
      -⟪W1p.gradient (u k), hφv_mem.toLp _⟫_ℝ := fun k ↦ by
    rw [← hlhs_eq (W1p.value (u k)), ← hrhs_eq (W1p.gradient (u k))]
    exact ((hasWeakFDerivOn_iff.mp
      (W1p.hasWeakFDerivOn (u k))) v).integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hlimL : Tendsto (fun k ↦ ⟪hld_mem.toLp _, W1p.value (u k)⟫_ℝ) atTop
      (𝓝 ⟪hld_mem.toLp _, v₀⟫_ℝ) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp hv
  have hlimR : Tendsto (fun k ↦ -⟪W1p.gradient (u k), hφv_mem.toLp _⟫_ℝ) atTop
      (𝓝 (-⟪g₀, hφv_mem.toLp _⟫_ℝ)) := (hg (hφv_mem.toLp _)).neg
  simp only [innerSL_apply_apply]
  rw [hlhs_eq v₀, hrhs_eq g₀]
  exact tendsto_nhds_unique hlimL (hlimR.congr fun k ↦ (hstep k).symm)

private theorem tartar_flux_test_eq_zero {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = A x)
    (hA_symm : ∀ x, (A x).IsSymm)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    (z : ℕ → EuclideanSpace ℝ (Fin d))
    (u : ℕ → W1p volume
      (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4), Metric.isOpen_ball⟩) 2)
    (hu : ∀ k (v : W1p0 volume
      (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4), Metric.isOpen_ball⟩) 2),
      TauCeti.PDE.energyFormH1 (fun x ↦ A ((ε k)⁻¹ • x + z k)) 0 0 (u k) v.1 = 0)
    {v₀ : Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4)))}
    {g₀ ξ₀ : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4)))}
    {F : ℕ → Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4)))}
    {R_F : ℝ} (hF_norm : ∀ k, ‖F k‖ ≤ R_F)
    (hF_ae : ∀ k, (F k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4))]
      fun x ↦ Matrix.toEuclideanLin (A ((ε k)⁻¹ • x + z k)) (W1p.gradient (u k) x))
    (hv : Tendsto (fun k ↦ W1p.value (u k)) atTop (𝓝 v₀))
    (hF_weak : ∀ h, Tendsto (fun k ↦ ⟪F k, h⟫_ℝ) atTop (𝓝 ⟪ξ₀, h⟫_ℝ))
    (hweak : HasWeakFDerivOn volume
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4), Metric.isOpen_ball⟩
      (v₀ : EuclideanSpace ℝ (Fin d) → ℝ) (fun x ↦ innerSL ℝ (g₀ x)))
    (hξ_divFree : ∀ φ : 𝓓(⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4),
        Metric.isOpen_ball⟩, ℝ),
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4),
        ⟪ξ₀ x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ = 0)
    (j : Fin d) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cpt : HasCompactSupport ψ)
    (hψ_ts : tsupport ψ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4)) :
    ∫ x, ψ x • (⟪ξ₀ x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ -
      ⟪Matrix.toEuclideanLin (homogenizedMatrix hA_per hA_cont hEll) (g₀ x),
        EuclideanSpace.single j (1 : ℝ)⟫_ℝ) = 0 := by
  let B34 : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 (3 / 4), Metric.isOpen_ball⟩
  have hB34_bdd : Bornology.IsBounded (B34 : Set (EuclideanSpace ℝ (Fin d))) :=
    Metric.isBounded_ball
  let μ := volume.restrict (B34 : Set (EuclideanSpace ℝ (Fin d)))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hB34_bdd.measure_lt_top.ne
  let A_hom := homogenizedMatrix hA_per hA_cont hEll
  have hA_hom_symm := homogenizedMatrix_isSymm hA_per hA_cont hA_symm hEll
  obtain ⟨Mχ, hMχ_nn, hMχ⟩ := exists_ae_abs_cellCorrector_le hA_per hA_cont hEll
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  let ψD : 𝓓(B34, ℝ) := ⟨ψ, hψ_cd, hψ_cpt, hψ_ts⟩
  have hgradψ_cont : Continuous (fun x ↦ ∇ ψ x) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hψ_cd.continuous_fderiv (by simp))
  obtain ⟨M₁, hM₁⟩ := hB34_bdd.isCompact_closure.exists_bound_of_continuousOn
    hψ_cd.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := hB34_bdd.isCompact_closure.exists_bound_of_continuousOn
    hgradψ_cont.continuousOn
  let Mψ : ℝ := max (max M₁ M₂) 0
  have hMψ : 0 ≤ Mψ := le_max_right _ _
  have hψM : ∀ x ∈ (B34 : Set _), |ψ x| ≤ Mψ := fun x hx ↦
    (show |ψ x| ≤ M₁ by simpa [Real.norm_eq_abs] using hM₁ x (subset_closure hx)).trans
      ((le_max_left M₁ M₂).trans (le_max_left _ _))
  have hgradM : ∀ x ∈ (B34 : Set _), ‖∇ ψ x‖ ≤ Mψ := fun x hx ↦
    (hM₂ x (subset_closure hx)).trans ((le_max_right M₁ M₂).trans (le_max_left _ _))
  let w : ℕ → W1p volume B34 2 := fun k ↦
    correctedAffineW1p hA_per hA_cont hEll B34 hB34_bdd (ε k) (hε_pos k) (z k) 0 ej
  let G : ℕ → Lp (EuclideanSpace ℝ (Fin d)) 2 μ := fun k ↦
    pullbackL2 B34 hB34_bdd (ε k) (hε_pos k) (z k) (cellFluxL2 hA_per hA_cont hEll j)
  have hG_ae : ∀ k, (G k : _ → _) =ᵐ[μ] fun x ↦
      Matrix.toEuclideanLin (A ((ε k)⁻¹ • x + z k)) (W1p.gradient (w k) x) := by
    intro k
    have hfl := ae_pullback_eq_of_ae_eq hB34_bdd (ε k) (hε_pos k) (z k)
      (cellFluxL2_apply_ae hA_per hA_cont hEll j)
    filter_upwards [pullbackL2_apply_ae B34 hB34_bdd (ε k) (hε_pos k) (z k)
        (cellFluxL2 hA_per hA_cont hEll j),
      hfl, gradient_correctedAffineW1p_ae hA_per hA_cont hEll B34 hB34_bdd
        (ε k) (hε_pos k) (z k) 0 ej] with x h1 h2 h3
    rw [h1, h2, h3, descendPeriodic_torusProj hA_per]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp [ej, EuclideanSpace.single]
    · intro i _ hij; simp [ej, EuclideanSpace.single, hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hpair_eq : ∀ k,
      ⟪F k, (memLp_smul_bounded_continuous (Lp.memLp (W1p.value (w k)))
        hgradψ_cont hgradM).toLp (fun x ↦ W1p.value (w k) x • ∇ ψ x)⟫_ℝ =
      ⟪G k, (memLp_smul_bounded_continuous (Lp.memLp (W1p.value (u k)))
        hgradψ_cont hgradM).toLp (fun x ↦ W1p.value (u k) x • ∇ ψ x)⟫_ℝ := by
    intro k
    have hu_test := hu k
      ⟨W1p.contDiffSMul ψ hψ_cd hMψ hψM hgradM (w k),
        W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport
          (by simp) hψ_cd hMψ hψM hgradM hψ_cpt hψ_ts (w k)⟩
    have hw_test := energyFormH1_correctedAffineW1p_eq_zero hA_per hA_cont hEll
      B34 hB34_bdd (ε k) (hε_pos k) (z k) 0 ej
      ⟨W1p.contDiffSMul ψ hψ_cd hMψ hψM hgradM (u k),
        W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport
          (by simp) hψ_cd hMψ hψM hgradM hψ_cpt hψ_ts (u k)⟩
    rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral] at hu_test hw_test
    have hint_F1 : Integrable (fun x ↦ ψ x * ⟪F k x, W1p.gradient (w k) x⟫_ℝ) μ := by
      have hmem : MemLp (fun x ↦ ψ x • W1p.gradient (w k) x) 2 μ := by
        refine MemLp.of_le_mul (c := Mψ) (Lp.memLp (W1p.gradient (w k)))
          (hψ_cd.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)) ?_
        filter_upwards [ae_restrict_mem B34.isOpen.measurableSet] with x hx
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hψM x hx) (norm_nonneg _)
      exact (memLp_integrable_inner (Lp.memLp (F k)) hmem).congr
        (Eventually.of_forall fun x ↦ by dsimp only; rw [inner_smul_right])
    have hint_F2 : Integrable (fun x ↦ ⟪F k x, W1p.value (w k) x • ∇ ψ x⟫_ℝ) μ :=
      memLp_integrable_inner (Lp.memLp (F k))
        (memLp_smul_bounded_continuous (Lp.memLp (W1p.value (w k))) hgradψ_cont hgradM)
    have hint_G1 : Integrable (fun x ↦ ψ x * ⟪G k x, W1p.gradient (u k) x⟫_ℝ) μ := by
      have hmem : MemLp (fun x ↦ ψ x • W1p.gradient (u k) x) 2 μ := by
        refine MemLp.of_le_mul (c := Mψ) (Lp.memLp (W1p.gradient (u k)))
          (hψ_cd.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)) ?_
        filter_upwards [ae_restrict_mem B34.isOpen.measurableSet] with x hx
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hψM x hx) (norm_nonneg _)
      exact (memLp_integrable_inner (Lp.memLp (G k)) hmem).congr
        (Eventually.of_forall fun x ↦ by dsimp only; rw [inner_smul_right])
    have hint_G2 : Integrable (fun x ↦ ⟪G k x, W1p.value (u k) x • ∇ ψ x⟫_ℝ) μ :=
      memLp_integrable_inner (Lp.memLp (G k))
        (memLp_smul_bounded_continuous (Lp.memLp (W1p.value (u k))) hgradψ_cont hgradM)
    have hu_split : (∫ x in (B34 : Set _), ψ x * ⟪F k x, W1p.gradient (w k) x⟫_ℝ) +
        (∫ x in (B34 : Set _), ⟪F k x, W1p.value (w k) x • ∇ ψ x⟫_ℝ) = 0 := by
      rw [← integral_add hint_F1 hint_F2]
      refine (integral_congr_ae ?_).trans hu_test
      filter_upwards [hF_ae k,
        W1p.gradient_contDiffSMul_ae hψ_cd hMψ hψM hgradM (w k)] with x h1 h2
      rw [h2, matrixBilinearForm_eq_inner, ← h1, inner_add_right, inner_smul_right,
        inner_smul_right]
    have hw_split : (∫ x in (B34 : Set _), ψ x * ⟪G k x, W1p.gradient (u k) x⟫_ℝ) +
        (∫ x in (B34 : Set _), ⟪G k x, W1p.value (u k) x • ∇ ψ x⟫_ℝ) = 0 := by
      rw [← integral_add hint_G1 hint_G2]
      refine (integral_congr_ae ?_).trans hw_test
      filter_upwards [hG_ae k,
        W1p.gradient_contDiffSMul_ae hψ_cd hMψ hψM hgradM (u k)] with x h1 h2
      rw [h2, matrixBilinearForm_eq_inner, ← h1, inner_add_right, inner_smul_right,
        inner_smul_right]
    have hsymm_int : (∫ x in (B34 : Set _), ψ x * ⟪F k x, W1p.gradient (w k) x⟫_ℝ) =
        ∫ x in (B34 : Set _), ψ x * ⟪G k x, W1p.gradient (u k) x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [hF_ae k, hG_ae k] with x h1 h2
      rw [h1, h2, ← matrixBilinearForm_eq_inner, ← matrixBilinearForm_eq_inner,
        TauCeti.PDE.matrixBilinearForm_apply, TauCeti.PDE.matrixBilinearForm_apply,
        Matrix.dotProduct_mulVec]
      have htr : (A ((ε k)⁻¹ • x + z k))ᵀ = A ((ε k)⁻¹ • x + z k) := hA_symm _
      rw [← Matrix.mulVec_transpose, htr, dotProduct_comm]
    have hEqInt : (∫ x in (B34 : Set _), ⟪F k x, W1p.value (w k) x • ∇ ψ x⟫_ℝ) =
        ∫ x in (B34 : Set _), ⟪G k x, W1p.value (u k) x • ∇ ψ x⟫_ℝ := by linarith
    have hmw := memLp_smul_bounded_continuous (Lp.memLp (W1p.value (w k))) hgradψ_cont hgradM
    have hmu := memLp_smul_bounded_continuous (Lp.memLp (W1p.value (u k))) hgradψ_cont hgradM
    rw [L2.inner_def, L2.inner_def]
    calc ∫ x in (B34 : Set _), ⟪F k x, _⟫_ℝ
        = ∫ x in (B34 : Set _), ⟪F k x, W1p.value (w k) x • ∇ ψ x⟫_ℝ :=
          integral_congr_ae (hmw.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
      _ = ∫ x in (B34 : Set _), ⟪G k x, W1p.value (u k) x • ∇ ψ x⟫_ℝ := hEqInt
      _ = ∫ x in (B34 : Set _), ⟪G k x, _⟫_ℝ :=
          integral_congr_ae (hmu.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  have hxj_mem : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) 2 μ :=
    memLp_of_continuous_compact (EuclideanSpace.proj j).continuous hB34_bdd.isCompact_closure
      ((ae_restrict_mem B34.isOpen.measurableSet).mono fun _ hx ↦ subset_closure hx)
  have hw_lim : Tendsto (fun k ↦ W1p.value (w k)) atTop (𝓝 (hxj_mem.toLp _)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hvol_nn : 0 ≤ Real.sqrt (volume.real (B34 : Set (EuclideanSpace ℝ (Fin d)))) :=
      Real.sqrt_nonneg _
    have hlim0 : Tendsto (fun k ↦ ε k * Mχ *
        Real.sqrt (volume.real (B34 : Set (EuclideanSpace ℝ (Fin d))))) atTop (𝓝 0) := by
      simpa [zero_mul] using (hε_lim.mul_const Mχ).mul_const _
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim0
    let dk : Lp ℝ 2 μ := W1p.value (w k) - hxj_mem.toLp _
    have hdiff : (dk : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[μ] fun x ↦ ε k * (cellCorrector hA_per hA_cont hEll j).1.val
          (torusProj ((ε k)⁻¹ • x + z k)) := by
      filter_upwards [Lp.coeFn_sub (W1p.value (w k)) (hxj_mem.toLp _),
        value_correctedAffineW1p_ae hA_per hA_cont hEll B34 hB34_bdd
          (ε k) (hε_pos k) (z k) 0 ej, hxj_mem.coeFn_toLp] with x h1 h2 h3
      rw [show dk x = (W1p.value (w k) - hxj_mem.toLp _) x from rfl, h1, Pi.sub_apply, h2, h3,
        zero_add]
      have hinner_ej : ⟪ej, x⟫_ℝ = x j := by
        rw [PiLp.inner_apply]; simp [ej, EuclideanSpace.single]
      rw [hinner_ej, Finset.sum_eq_single j]
      · simp [ej, EuclideanSpace.single]
      · intro i _ hij; simp [ej, EuclideanSpace.single, hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hbd_ae : ∀ᵐ x ∂μ, ‖dk x‖ ≤ ε k * Mχ := by
      have hpb := ae_pullback_eq_of_ae_eq hB34_bdd (ε k) (hε_pos k) (z k)
        (show (fun y ↦ |(cellCorrector hA_per hA_cont hEll j).1.val y| ≤ Mχ)
          =ᵐ[UnitAddTorus.periodicBoxMeasure d (1 : ℝ)] fun _ ↦ True from
          (hMχ j).mono fun _ hy ↦ propext ⟨fun _ ↦ trivial, fun _ ↦ hy⟩)
      filter_upwards [hdiff, hpb] with x h1 h2
      rw [h1, Real.norm_eq_abs, abs_mul, abs_of_pos (hε_pos k)]
      exact mul_le_mul_of_nonneg_left (by simpa using h2) (hε_pos k).le
    have hnorm_sq : ‖dk‖ ^ 2 ≤
        (ε k * Mχ) ^ 2 * volume.real (B34 : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      calc ∫ x in (B34 : Set _), ⟪dk x, dk x⟫_ℝ
          ≤ ∫ _x in (B34 : Set _), (ε k * Mχ) ^ 2 := by
            have hint_dk : Integrable (fun x ↦ ⟪dk x, dk x⟫_ℝ) μ :=
              (Lp.memLp dk).integrable_sq.congr
                (Eventually.of_forall fun _ ↦ by
                  dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
            refine integral_mono_ae hint_dk (integrable_const _) ?_
            filter_upwards [hbd_ae] with x hx
            rw [RCLike.inner_apply, conj_trivial, ← sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hx) 2
        _ = (ε k * Mχ) ^ 2 * volume.real (B34 : Set (EuclideanSpace ℝ (Fin d))) := by
            rw [integral_const, smul_eq_mul, mul_comm, Measure.real_def,
              Measure.restrict_apply_univ, ← Measure.real_def]
    have hrhs_sq : (ε k * Mχ *
        Real.sqrt (volume.real (B34 : Set (EuclideanSpace ℝ (Fin d))))) ^ 2 =
        (ε k * Mχ) ^ 2 * volume.real (B34 : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [mul_pow, Real.sq_sqrt (by rw [Measure.real_def]; exact ENNReal.toReal_nonneg)]
    exact le_of_sq_le_sq (hnorm_sq.trans_eq hrhs_sq.symm)
      (mul_nonneg (mul_nonneg (hε_pos k).le hMχ_nn) hvol_nn)
  have hLHS_lim := tendsto_inner_of_tendsto_weak_strong hF_norm hF_weak
    (tendsto_smul_toLp_of_tendsto hw_lim hMψ hgradψ_cont hgradM)
  have hε_bdd : ∃ E₀ : ℝ, 0 ≤ E₀ ∧ ∀ k, ε k ≤ E₀ := by
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hε_lim).subset_ball 0
    refine ⟨max C 0, le_max_right _ _, fun k ↦ ?_⟩
    have hk := hC (Set.mem_range_self k)
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (hε_pos k)] at hk
    exact hk.le.trans (le_max_left _ _)
  obtain ⟨E₀, hE₀, hεE₀⟩ := hε_bdd
  have hG_norm : ∀ k, ‖G k‖ ≤ (2 * (3 / 4 : ℝ) + 5 * E₀) ^ ((d : ℝ) / 2) *
      ‖cellFluxL2 hA_per hA_cont hEll j‖ := fun k ↦ by
    have hεk := hε_pos k
    have h1 := norm_pullbackL2_le_of_subset_ball (R := 3 / 4) (by norm_num) subset_rfl
      hB34_bdd (ε k) hεk (z k) (cellFluxL2 hA_per hA_cont hEll j)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact Real.rpow_le_rpow (by positivity) (by linarith [hεE₀ k]) (by positivity)
  let ejA := Matrix.toEuclideanLin A_hom ej
  have hmc : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ ejA) 2 μ := memLp_const ejA
  have hG_weak : ∀ h : Lp (EuclideanSpace ℝ (Fin d)) 2 μ,
      Tendsto (fun k ↦ ⟪G k, h⟫_ℝ) atTop (𝓝 ⟪hmc.toLp _, h⟫_ℝ) := by
    intro h
    have ht := tendsto_integral_pullback_inner B34 hB34_bdd
      (cellFluxL2 hA_per hA_cont hEll j) h hε_pos hε_lim z
    rw [integral_cellFluxL2_eq_homogenizedMatrix hA_per hA_cont hEll j] at ht
    have ht' : Tendsto (fun k ↦ ⟪G k, h⟫_ℝ) atTop
        (𝓝 (∫ x in (B34 : Set _), ⟪ejA, h x⟫_ℝ)) :=
      ht.congr fun k ↦ by
        rw [L2.inner_def]
        exact integral_congr_ae
          ((pullbackL2_apply_ae B34 hB34_bdd (ε k) (hε_pos k) (z k) _).mono fun x hx ↦ by
            dsimp only; rw [hx])
    have htarget : ⟪hmc.toLp _, h⟫_ℝ = ∫ x in (B34 : Set _), ⟪ejA, h x⟫_ℝ := by
      rw [L2.inner_def]
      exact integral_congr_ae (hmc.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    rwa [htarget]
  have hRHS_lim := tendsto_inner_of_tendsto_weak_strong hG_norm hG_weak
    (tendsto_smul_toLp_of_tendsto hv hMψ hgradψ_cont hgradM)
  have hlim_eq := tendsto_nhds_unique hLHS_lim (hRHS_lim.congr fun k ↦ (hpair_eq k).symm)
  have hmxj := memLp_smul_bounded_continuous (Lp.memLp (hxj_mem.toLp _)) hgradψ_cont hgradM
  have hmv0 := memLp_smul_bounded_continuous (Lp.memLp v₀) hgradψ_cont hgradM
  have hLHS_int : ⟪ξ₀, hmxj.toLp (fun x ↦ (hxj_mem.toLp _) x • ∇ ψ x)⟫_ℝ =
      ∫ x in (B34 : Set _), ⟪ξ₀ x, x j • ∇ ψ x⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmxj.coeFn_toLp, hxj_mem.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have hRHS_int : ⟪hmc.toLp _, hmv0.toLp (fun x ↦ v₀ x • ∇ ψ x)⟫_ℝ =
      ∫ x in (B34 : Set _), ⟪ejA, v₀ x • ∇ ψ x⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmc.coeFn_toLp, hmv0.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  rw [hLHS_int, hRHS_int] at hlim_eq
  let φj : 𝓓(B34, ℝ) :=
    { toFun := fun x ↦ x j * ψ x
      contDiff' := (EuclideanSpace.proj j).contDiff.mul hψ_cd
      hasCompactSupport' := hψ_cpt.mul_left
      tsupport_subset' :=
        (tsupport_mul_subset_right (f := fun x : EuclideanSpace ℝ (Fin d) ↦ x j)
          (g := ψ)).trans hψ_ts }
  have hgrad_φj : ∀ x, ∇ (φj : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ψ x • ej + x j • ∇ ψ x := fun x ↦ by
    let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y j) pj x := pj.hasFDerivAt
    have hd2 : HasFDerivAt ψ (fderiv ℝ ψ x) x :=
      (hψ_cd.differentiable (by simp) x).hasFDerivAt
    have hd := hd1.mul hd2
    have hφ_eq : (φj : EuclideanSpace ℝ (Fin d) → ℝ) = (fun y ↦ y j) * ψ := rfl
    apply ext_inner_right ℝ
    intro y
    rw [hφ_eq, inner_gradient_left, hd.fderiv, add_apply, smul_apply, smul_apply,
      inner_add_left, inner_smul_left, inner_smul_left, inner_gradient_left,
      conj_trivial, conj_trivial, smul_eq_mul, smul_eq_mul]
    have hpy : pj y = ⟪ej, y⟫_ℝ := by
      rw [PiLp.inner_apply]; simp [pj, ej, EuclideanSpace.single]
    rw [hpy]; ring
  have hcl_ae : ∀ᵐ x ∂μ, x ∈ closure (B34 : Set (EuclideanSpace ℝ (Fin d))) :=
    (ae_restrict_mem B34.isOpen.measurableSet).mono fun _ hx ↦ subset_closure hx
  have hcont_ej : Continuous (fun x ↦ ψ x • ej) :=
    hψ_cd.continuous.smul (continuous_const (y := ej))
  have hcont_ejA : Continuous (fun x ↦ ψ x • ejA) :=
    hψ_cd.continuous.smul (continuous_const (y := ejA))
  have hLHS_ibp : (∫ x in (B34 : Set _), ⟪ξ₀ x, x j • ∇ ψ x⟫_ℝ) =
      -∫ x in (B34 : Set _), ψ x * ⟪ξ₀ x, ej⟫_ℝ := by
    have h0 := hξ_divFree φj
    have h1 : Integrable (fun x ↦ ψ x * ⟪ξ₀ x, ej⟫_ℝ) μ :=
      (memLp_integrable_inner (Lp.memLp ξ₀)
        (memLp_of_continuous_compact hcont_ej hB34_bdd.isCompact_closure hcl_ae)).congr
        (Eventually.of_forall fun _ ↦ by dsimp only; rw [inner_smul_right])
    have h2 : Integrable (fun x ↦ ⟪ξ₀ x, x j • ∇ ψ x⟫_ℝ) μ :=
      memLp_integrable_inner (Lp.memLp ξ₀)
        (memLp_smul_bounded_continuous hxj_mem hgradψ_cont hgradM)
    have hsum : (∫ x in (B34 : Set _), ψ x * ⟪ξ₀ x, ej⟫_ℝ) +
        (∫ x in (B34 : Set _), ⟪ξ₀ x, x j • ∇ ψ x⟫_ℝ) = 0 := by
      rw [← integral_add h1 h2]
      refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans h0
      dsimp only
      rw [hgrad_φj x, inner_add_right, inner_smul_right, inner_smul_right]
    linarith
  have hRHS_ibp : (∫ x in (B34 : Set _), ⟪ejA, v₀ x • ∇ ψ x⟫_ℝ) =
      -∫ x in (B34 : Set _), ψ x * ⟪g₀ x, ejA⟫_ℝ := by
    have hibp :=
      ((hasWeakFDerivOn_iff.mp hweak) ejA).integral_lineDeriv_smul_eq_neg_integral_smul ψD
    have hsupp_ld : ∀ x ∉ (B34 : Set _), lineDeriv ℝ ψ x ejA = 0 := fun x hx ↦ by
      have hnb : x ∉ tsupport ψ := fun h ↦ hx (hψ_ts h)
      rw [(notMem_tsupport_iff_eventuallyEq.mp hnb).lineDeriv_eq]; simp [lineDeriv]
    have hsupp_ψ : ∀ x ∉ (B34 : Set _), ψ x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hψ_ts h))
    have hL : (∫ x in (B34 : Set _), lineDeriv ℝ (ψD : _ → ℝ) x ejA • v₀ x) =
        ∫ x, lineDeriv ℝ (ψD : _ → ℝ) x ejA • v₀ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        change lineDeriv ℝ ψ x ejA • v₀ x = 0; rw [hsupp_ld x hx, zero_smul]
    have hR : (∫ x in (B34 : Set _), ψD x • (innerSL ℝ (g₀ x)) ejA) =
        ∫ x, ψD x • (innerSL ℝ (g₀ x)) ejA :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        change ψ x • ⟪g₀ x, ejA⟫_ℝ = 0; rw [hsupp_ψ x hx, zero_smul]
    rw [← hL, ← hR] at hibp
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans
      (hibp.trans (congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))))
    · have hld : lineDeriv ℝ ψ x ejA = ⟪ejA, ∇ ψ x⟫_ℝ := by
        rw [(hψ_cd.differentiable (by simp) x).lineDeriv_eq_fderiv,
          ← inner_gradient_left, real_inner_comm]
      change ⟪ejA, v₀ x • ∇ ψ x⟫_ℝ = lineDeriv ℝ ψ x ejA * v₀ x
      rw [inner_smul_right, hld, mul_comm]
    · change ψ x • ⟪g₀ x, ejA⟫_ℝ = ψ x * ⟪g₀ x, ejA⟫_ℝ
      rw [smul_eq_mul]
  rw [hLHS_ibp, hRHS_ibp, neg_inj] at hlim_eq
  have hsupp_ψ : ∀ x ∉ (B34 : Set _), ψ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hψ_ts h))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (B34 : Set _))
    (fun x hx ↦ by rw [hsupp_ψ x hx, zero_smul])]
  have h1 : Integrable (fun x ↦ ψ x * ⟪ξ₀ x, ej⟫_ℝ) μ :=
    (memLp_integrable_inner (Lp.memLp ξ₀)
      (memLp_of_continuous_compact hcont_ej hB34_bdd.isCompact_closure hcl_ae)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [inner_smul_right])
  have h2 : Integrable (fun x ↦ ψ x * ⟪g₀ x, ejA⟫_ℝ) μ :=
    (memLp_integrable_inner (Lp.memLp g₀)
      (memLp_of_continuous_compact hcont_ejA hB34_bdd.isCompact_closure hcl_ae)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [inner_smul_right])
  have hcongr : (fun x ↦ ψ x • (⟪ξ₀ x, ej⟫_ℝ -
      ⟪Matrix.toEuclideanLin A_hom (g₀ x), ej⟫_ℝ)) =
      fun x ↦ ψ x * ⟪ξ₀ x, ej⟫_ℝ - ψ x * ⟪g₀ x, ejA⟫_ℝ := by
    ext x
    have hsym : ⟪Matrix.toEuclideanLin A_hom (g₀ x), ej⟫_ℝ = ⟪g₀ x, ejA⟫_ℝ := by
      dsimp only [ejA]
      rw [real_inner_comm _ (g₀ x), ← matrixBilinearForm_eq_inner, ← matrixBilinearForm_eq_inner,
        TauCeti.PDE.matrixBilinearForm_apply, TauCeti.PDE.matrixBilinearForm_apply,
        Matrix.dotProduct_mulVec]
      have htr : A_homᵀ = A_hom := hA_hom_symm
      rw [← Matrix.mulVec_transpose, htr, dotProduct_comm]
    rw [smul_eq_mul, mul_sub, hsym]
  rw [hcongr, integral_sub h1 h2, hlim_eq, sub_self]

private lemma energyFormH1_const_eq_zero_of_divFree {d : ℕ}
    {B : Opens (EuclideanSpace ℝ (Fin d))} {A : Matrix (Fin d) (Fin d) ℝ}
    (u₀ : W1p volume B 2)
    (ξ₀ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (B : Set _)))
    (hξ_divFree : ∀ φ : 𝓓(B, ℝ),
      ∫ x in (B : Set _), ⟪ξ₀ x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ = 0)
    (hξ_eq : (ξ₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (B : Set _)] fun x ↦ Matrix.toEuclideanLin A (W1p.gradient u₀ x))
    (w : W1p0 volume B 2) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ A) 0 0 u₀ w.1 = 0 := by
  let μ := volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))
  have hcoeff := TauCeti.PDE.memLp_energyIntegrand_const_zero_zero (mu := volume) (Omega := B) A
  have h0 : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
      (∫ x in (B : Set _), (0 : Lp ℝ 2 μ) x * g x) = 0 := fun g ↦ by
    have hae0 : (fun x ↦ (0 : Lp ℝ 2 μ) x * g x) =ᵐ[μ] fun _ ↦ 0 :=
      (Lp.coeFn_zero ℝ 2 μ).mono fun _ hx ↦ by dsimp only; rw [hx, Pi.zero_apply, zero_mul]
    rw [integral_congr_ae hae0]; simp
  have htest : ∀ φ : 𝓓(B, ℝ),
      TauCeti.PDE.energyFormH1 (fun _ ↦ A) 0 0 u₀ (W1p.ofTestFunctionₗ volume B 2 φ) =
      ∫ x in (B : Set _), (0 : Lp ℝ 2 μ) x * φ x := fun φ ↦ by
    rw [h0 (φ : EuclideanSpace ℝ (Fin d) → ℝ), TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
    have hgrad_test_ae : (W1p.gradient (W1p.ofTestFunctionₗ volume B 2 φ) : _ → _) =ᵐ[μ]
        fun x ↦ ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
    have hae : (fun x ↦ TauCeti.PDE.matrixBilinearForm A
        (W1p.gradient (W1p.ofTestFunctionₗ volume B 2 φ) x) (W1p.gradient u₀ x)) =ᵐ[μ]
        fun x ↦ ⟪ξ₀ x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ :=
      (hξ_eq.and hgrad_test_ae).mono fun x ⟨h1, h2⟩ ↦ by
        dsimp only; rw [h2, matrixBilinearForm_eq_inner, h1]
    rw [integral_congr_ae hae]; exact hξ_divFree φ
  exact ((TauCeti.PDE.forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
    (mu := volume) (Omega := B) (a := fun _ ↦ A) (b := 0) (c := 0)
    hcoeff (0 : Lp ℝ 2 μ) u₀).mpr htest w).trans (h0 (W1p.value w.1))

private lemma energyFormH1_homogenized_eq_zero_of_compactness {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = A x)
    (hA_symm : ∀ x, (A x).IsSymm)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    (z : ℕ → EuclideanSpace ℝ (Fin d))
    (u : ℕ → W1p volume
      (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4), Metric.isOpen_ball⟩) 2)
    (hu : ∀ k (v : W1p0 volume
      (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4), Metric.isOpen_ball⟩) 2),
      TauCeti.PDE.energyFormH1 (fun x ↦ A ((ε k)⁻¹ • x + z k)) 0 0 (u k) v.1 = 0)
    {v₀ : Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4)))}
    {g₀ ξ₀ : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4)))}
    {F : ℕ → Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4)))}
    {R_F : ℝ} (hF_norm : ∀ k, ‖F k‖ ≤ R_F)
    (hF_ae : ∀ k, (F k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4))]
      fun x ↦ Matrix.toEuclideanLin (A ((ε k)⁻¹ • x + z k)) (W1p.gradient (u k) x))
    (hv : Tendsto (fun k ↦ W1p.value (u k)) atTop (𝓝 v₀))
    (_hg : ∀ h, Tendsto (fun k ↦ ⟪W1p.gradient (u k), h⟫_ℝ) atTop
      (𝓝 ⟪g₀, h⟫_ℝ))
    (hF_weak : ∀ h, Tendsto (fun k ↦ ⟪F k, h⟫_ℝ) atTop (𝓝 ⟪ξ₀, h⟫_ℝ)) :
    ∀ (hweak : HasWeakFDerivOn volume
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4), Metric.isOpen_ball⟩
        (v₀ : EuclideanSpace ℝ (Fin d) → ℝ) (fun x ↦ innerSL ℝ (g₀ x)))
      (w : W1p0 volume
        (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4), Metric.isOpen_ball⟩) 2),
      TauCeti.PDE.energyFormH1 (fun _ ↦ homogenizedMatrix hA_per hA_cont hEll) 0 0
        (W1p.mk v₀ g₀ hweak) w.1 = 0 := by
  intro hweak
  let B34 : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 (3 / 4), Metric.isOpen_ball⟩
  have hB34_bdd : Bornology.IsBounded (B34 : Set (EuclideanSpace ℝ (Fin d))) :=
    Metric.isBounded_ball
  let μ := volume.restrict (B34 : Set (EuclideanSpace ℝ (Fin d)))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hB34_bdd.measure_lt_top.ne
  let A_hom := homogenizedMatrix hA_per hA_cont hEll
  have hA_hom_symm := homogenizedMatrix_isSymm hA_per hA_cont hA_symm hEll
  -- Step 1: `ξ₀` is weakly divergence-free on `B34`.
  have hξ_divFree : ∀ φ : 𝓓(B34, ℝ),
      ∫ x in (B34 : Set (EuclideanSpace ℝ (Fin d))),
        ⟪ξ₀ x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ = 0 := by
    intro φ
    have hgradφ_cont : Continuous (fun x ↦ ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        (φ.contDiff.continuous_fderiv (by simp))
    have hgradφ_mem : MemLp (fun x ↦ ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) 2 μ :=
      memLp_of_continuous_compact hgradφ_cont hB34_bdd.isCompact_closure
        ((ae_restrict_mem B34.isOpen.measurableSet).mono fun _ hx ↦ subset_closure hx)
    have hgrad_test_ae : (W1p.gradient (W1p.ofTestFunctionₗ volume B34 2 φ) : _ → _) =ᵐ[μ]
        fun x ↦ ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      rw [W1p.gradient_ofTestFunctionₗ]
      exact gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
    have hzero : ∀ k, ⟪F k, hgradφ_mem.toLp _⟫_ℝ = 0 := fun k ↦ by
      have h0 := hu k
        ⟨W1p.ofTestFunctionₗ volume B34 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
      rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral] at h0
      rw [L2.inner_def]
      have hae : (fun x ↦ ⟪F k x, hgradφ_mem.toLp _ x⟫_ℝ) =ᵐ[μ]
          fun x ↦ TauCeti.PDE.matrixBilinearForm (A ((ε k)⁻¹ • x + z k))
            (W1p.gradient (W1p.ofTestFunctionₗ volume B34 2 φ) x) (W1p.gradient (u k) x) := by
        filter_upwards [hF_ae k, hgradφ_mem.coeFn_toLp, hgrad_test_ae] with x h1 h2 h3
        rw [h1, h2, h3, matrixBilinearForm_eq_inner]
      change ∫ a, ⟪F k a, hgradφ_mem.toLp _ a⟫_ℝ ∂μ = 0
      rw [integral_congr_ae hae]
      exact h0
    have hlim := hF_weak (hgradφ_mem.toLp _)
    have hEq0 : ⟪ξ₀, hgradφ_mem.toLp _⟫_ℝ = 0 :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k ↦ (hzero k).symm)
    rw [L2.inner_def] at hEq0
    have hint_eq : (∫ x, ⟪ξ₀ x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ ∂μ) =
        ∫ x, ⟪ξ₀ x, hgradφ_mem.toLp _ x⟫_ℝ ∂μ :=
      integral_congr_ae (hgradφ_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    exact hint_eq.trans hEq0
  -- Step 2: Tartar div-curl identity: `ξ₀ x = A_hom (g₀ x)` a.e. on `B34`.
  have hξ_eq : (ξ₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[μ]
      fun x ↦ Matrix.toEuclideanLin A_hom (g₀ x) := by
    have hcoord : ∀ j : Fin d,
        (fun x ↦ ⟪ξ₀ x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ -
          ⟪Matrix.toEuclideanLin A_hom (g₀ x), EuclideanSpace.single j (1 : ℝ)⟫_ℝ)
          =ᵐ[μ] 0 := by
      intro j
      let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
      have hint_diff : Integrable (fun x ↦ ⟪ξ₀ x, ej⟫_ℝ -
          ⟪Matrix.toEuclideanLin A_hom (g₀ x), ej⟫_ℝ) μ := by
        have h1 : Integrable (fun x ↦ ⟪ξ₀ x, ej⟫_ℝ) μ :=
          memLp_integrable_inner (Lp.memLp ξ₀) (memLp_const ej)
        have h2 : Integrable (fun x ↦
            ⟪g₀ x, Matrix.toEuclideanLin A_hom ej⟫_ℝ) μ :=
          memLp_integrable_inner (Lp.memLp g₀) (memLp_const (Matrix.toEuclideanLin A_hom ej))
        have h2_ae : (fun x ↦ ⟪g₀ x, Matrix.toEuclideanLin A_hom ej⟫_ℝ) =ᵐ[μ]
            fun x ↦ ⟪Matrix.toEuclideanLin A_hom (g₀ x), ej⟫_ℝ :=
          Eventually.of_forall fun x ↦ by
            dsimp only
            rw [real_inner_comm _ (g₀ x), ← matrixBilinearForm_eq_inner,
              ← matrixBilinearForm_eq_inner, TauCeti.PDE.matrixBilinearForm_apply,
              TauCeti.PDE.matrixBilinearForm_apply, Matrix.dotProduct_mulVec]
            have htr : A_homᵀ = A_hom := hA_hom_symm
            rw [← Matrix.mulVec_transpose, htr, dotProduct_comm]
        exact h1.sub (h2.congr h2_ae)
      have hint_diff_on : IntegrableOn (fun x ↦ ⟪ξ₀ x, ej⟫_ℝ -
          ⟪Matrix.toEuclideanLin A_hom (g₀ x), ej⟫_ℝ) (B34 : Set _) volume := hint_diff
      have hae0 := B34.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        hint_diff_on.locallyIntegrableOn fun ψ hψ_cd hψ_cpt hψ_ts ↦
          tartar_flux_test_eq_zero hA_per hA_symm hA_cont hEll hε_pos hε_lim z u hu
            hF_norm hF_ae hv hF_weak hweak hξ_divFree j ψ hψ_cd hψ_cpt hψ_ts
      exact (ae_restrict_iff' B34.isOpen.measurableSet).mpr hae0
    filter_upwards [ae_all_iff.mpr hcoord] with x hx
    ext j; have hj := hx j; simp only [Pi.zero_apply, sub_eq_zero] at hj
    simpa [PiLp.inner_apply, EuclideanSpace.single] using hj
  intro w
  refine energyFormH1_const_eq_zero_of_divFree (W1p.mk v₀ g₀ hweak) ξ₀ hξ_divFree ?_ w
  rw [W1p.gradient_mk]; exact hξ_eq

/-! ### 3. Avellaneda–Lin One-Step Excess Decay -/

private lemma volume_real_ball_eq {d : ℕ} {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) =
      r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [Measure.real_def, Measure.addHaar_ball_of_pos volume 0 hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le d), Measure.real_def]

private lemma setAverage_ball_theta_le_of_limit {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = A x)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 4)
    {Mχ : ℝ} (hMχ : ∀ j : Fin d, ∀ᵐ y ∂UnitAddTorus.periodicBoxMeasure d (1 : ℝ),
      |(cellCorrector hA_per hA_cont hEll j).1.val y| ≤ Mχ)
    {ε : ℝ} (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    (u : W1p volume (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩) 2)
    (u34 v₀ : Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4))))
    (hu34 : (u34 : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4))] W1p.value u)
    (a : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ,
      (W1p.value u x - W1p.value (correctedAffineW1p hA_per hA_cont hEll
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩
        Metric.isBounded_ball ε hε z a p) x) ^ 2 ≤
      2 * (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ,
        (v₀ x - (a + ⟪p, x⟫_ℝ)) ^ 2) +
      4 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ))⁻¹ *
        ‖u34 - v₀‖ ^ 2 +
      4 * (ε * ((d : ℝ) * ‖p‖ * Mχ)) ^ 2 := by
  let B₁ : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let B34 : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 (3 / 4), Metric.isOpen_ball⟩
  have h34_1 : B34 ≤ B₁ := Metric.ball_subset_ball (by norm_num)
  have hθ34 : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ ⊆ (B34 : Set _) :=
    Metric.ball_subset_ball (by linarith)
  have hθ1 : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ ⊆ (B₁ : Set _) :=
    hθ34.trans h34_1
  have hvolθ_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hθ_pos).ne' measure_ball_lt_top.ne
  let wk := correctedAffineW1p hA_per hA_cont hEll B₁ Metric.isBounded_ball ε hε z a p
  let μθ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ)
  let : IsFiniteMeasure μθ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hcorr_ae : ∀ᵐ x ∂μθ,
      |a + ⟪p, x⟫_ℝ - W1p.value wk x| ≤ ε * ((d : ℝ) * ‖p‖ * Mχ) := by
    have hpb_all : ∀ᵐ x ∂(volume.restrict (B₁ : Set _)),
        ∀ j : Fin d, |(cellCorrector hA_per hA_cont hEll j).1.val
          (torusProj (ε⁻¹ • x + z))| ≤ Mχ :=
      ae_all_iff.mpr fun j ↦ by
        have hpb := ae_pullback_eq_of_ae_eq (Ω := B₁) Metric.isBounded_ball ε hε z
          (show (fun y ↦ |(cellCorrector hA_per hA_cont hEll j).1.val y| ≤ Mχ)
            =ᵐ[UnitAddTorus.periodicBoxMeasure d (1 : ℝ)] fun _ ↦ True from
            (hMχ j).mono fun _ hy ↦ propext ⟨fun _ ↦ trivial, fun _ ↦ hy⟩)
        exact hpb.mono fun _ hy ↦ by simpa using hy
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hθ1
        (value_correctedAffineW1p_ae hA_per hA_cont hEll B₁ Metric.isBounded_ball ε hε z a p),
      ae_restrict_of_ae_restrict_of_subset hθ1 hpb_all] with x hval hχ
    rw [hval]
    have hsub : a + ⟪p, x⟫_ℝ - (a + ⟪p, x⟫_ℝ + ε * ∑ j : Fin d,
        p j * (cellCorrector hA_per hA_cont hEll j).1.val (torusProj (ε⁻¹ • x + z))) =
        -(ε * ∑ j : Fin d, p j * (cellCorrector hA_per hA_cont hEll j).1.val
          (torusProj (ε⁻¹ • x + z))) := by ring
    rw [hsub, abs_neg, abs_mul, abs_of_pos hε]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    calc |∑ j : Fin d, p j * (cellCorrector hA_per hA_cont hEll j).1.val
            (torusProj (ε⁻¹ • x + z))|
        ≤ ∑ j : Fin d, |p j * (cellCorrector hA_per hA_cont hEll j).1.val
            (torusProj (ε⁻¹ • x + z))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, ‖p‖ * Mχ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p j)
            (hχ j) (abs_nonneg _) (norm_nonneg p)
      _ = (d : ℝ) * ‖p‖ * Mχ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hpt_ae : ∀ᵐ x ∂μθ,
      (W1p.value u x - W1p.value wk x) ^ 2 ≤
        2 * (v₀ x - (a + ⟪p, x⟫_ℝ)) ^ 2 +
        4 * ((u34 - v₀) x) ^ 2 +
        4 * (ε * ((d : ℝ) * ‖p‖ * Mχ)) ^ 2 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hθ34 hu34,
      ae_restrict_of_ae_restrict_of_subset hθ34 (Lp.coeFn_sub u34 v₀),
      hcorr_ae] with x hres hsub hc
    have hdecomp : W1p.value u x - W1p.value wk x =
        (v₀ x - (a + ⟪p, x⟫_ℝ)) +
          ((u34 - v₀) x + (a + ⟪p, x⟫_ℝ - W1p.value wk x)) := by
      rw [hsub, Pi.sub_apply, hres]; ring
    have hsq_c :
        (a + ⟪p, x⟫_ℝ - W1p.value wk x) ^ 2 ≤ (ε * ((d : ℝ) * ‖p‖ * Mχ)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hc 2
    rw [hdecomp]
    nlinarith [sq_nonneg ((v₀ x - (a + ⟪p, x⟫_ℝ)) -
        ((u34 - v₀) x + (a + ⟪p, x⟫_ℝ - W1p.value wk x))),
      sq_nonneg ((u34 - v₀) x - (a + ⟪p, x⟫_ℝ - W1p.value wk x))]
  have hint_lhs : Integrable (fun x ↦ (W1p.value u x - W1p.value wk x) ^ 2) μθ :=
    (((Lp.memLp (W1p.value u)).mono_measure (Measure.restrict_mono hθ1 le_rfl)).sub
      ((Lp.memLp (W1p.value wk)).mono_measure (Measure.restrict_mono hθ1 le_rfl))).integrable_sq
  have hint_v0 : Integrable (fun x ↦ (v₀ x - (a + ⟪p, x⟫_ℝ)) ^ 2) μθ := by
    have haff : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ a + ⟪p, x⟫_ℝ) 2 μθ :=
      memLp_of_continuous_compact (continuous_const.add (continuous_const.inner continuous_id))
        Metric.isBounded_ball.isCompact_closure
        ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun _ hx ↦ subset_closure hx)
    exact (((Lp.memLp v₀).mono_measure
      (Measure.restrict_mono hθ34 le_rfl)).sub haff).integrable_sq
  have hint_diff : Integrable (fun x ↦ ((u34 - v₀) x) ^ 2) μθ :=
    ((Lp.memLp (u34 - v₀)).mono_measure (Measure.restrict_mono hθ34 le_rfl)).integrable_sq
  have h12 : Integrable
      (fun x ↦ 2 * (v₀ x - (a + ⟪p, x⟫_ℝ)) ^ 2 + 4 * ((u34 - v₀) x) ^ 2) μθ :=
    (hint_v0.const_mul 2).add (hint_diff.const_mul 4)
  have h123 : Integrable
      (fun x ↦ 2 * (v₀ x - (a + ⟪p, x⟫_ℝ)) ^ 2 + 4 * ((u34 - v₀) x) ^ 2 +
        4 * (ε * ((d : ℝ) * ‖p‖ * Mχ)) ^ 2) μθ :=
    h12.add (integrable_const _)
  have hint_le := integral_mono_ae hint_lhs h123 hpt_ae
  rw [integral_add h12 (integrable_const _),
    integral_add (hint_v0.const_mul 2) (hint_diff.const_mul 4),
    integral_const_mul, integral_const_mul, integral_const, smul_eq_mul, Measure.real_def,
    Measure.restrict_apply_univ, ← Measure.real_def] at hint_le
  have hdiff_mono : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ,
      ((u34 - v₀) x) ^ 2 ≤ ‖u34 - v₀‖ ^ 2 := by
    have hnorm_eq : ‖u34 - v₀‖ ^ 2 = ∫ x in (B34 : Set _), ((u34 - v₀) x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
    rw [hnorm_eq]
    exact setIntegral_mono_set ((Lp.memLp (u34 - v₀)).integrable_sq)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hθ34, measure_empty]))
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  calc (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ))⁻¹ *
          (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ,
            (W1p.value u x - W1p.value wk x) ^ 2)
      ≤ (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ))⁻¹ *
          (2 * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ,
              (v₀ x - (a + ⟪p, x⟫_ℝ)) ^ 2) +
            4 * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ,
              ((u34 - v₀) x) ^ 2) +
            volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ) *
              (4 * (ε * ((d : ℝ) * ‖p‖ * Mχ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hvolθ_pos.le)
    _ = 2 * ((volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ))⁻¹ *
            (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ,
              (v₀ x - (a + ⟪p, x⟫_ℝ)) ^ 2)) +
        4 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ))⁻¹ *
            (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ,
              ((u34 - v₀) x) ^ 2) +
        4 * (ε * ((d : ℝ) * ‖p‖ * Mχ)) ^ 2 := by
        have hv : (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ))⁻¹ *
            volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ) = 1 :=
          inv_mul_cancel₀ hvolθ_pos.ne'
        linear_combination (4 * (ε * ((d : ℝ) * ‖p‖ * Mχ)) ^ 2) * hv
    _ ≤ 2 * ((volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ))⁻¹ *
            (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ,
              (v₀ x - (a + ⟪p, x⟫_ℝ)) ^ 2)) +
        4 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ))⁻¹ *
            ‖u34 - v₀‖ ^ 2 +
        4 * (ε * ((d : ℝ) * ‖p‖ * Mχ)) ^ 2 := by
        have hmul : 4 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ))⁻¹ *
            (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ((u34 - v₀) x) ^ 2) ≤
            4 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ))⁻¹ *
              ‖u34 - v₀‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hdiff_mono (by positivity)
        linarith

private lemma exists_affine_approx_of_homogenized_limit {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = A x)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    {θ μ C₀ C₁ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 4)
    (hθ_bound : (4 / 3 : ℝ) ^ d * C₁ * θ ^ 4 ≤ θ ^ (2 + 2 * μ) / 4)
    (hquad_θ : ∀ v : W1p volume
        (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4), Metric.isOpen_ball⟩) 2,
      (∀ w : W1p0 volume
          (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4), Metric.isOpen_ball⟩) 2,
        TauCeti.PDE.energyFormH1
          (fun _ ↦ homogenizedMatrix hA_per hA_cont hEll) 0 0 v w.1 = 0) →
      (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4), W1p.value v x ^ 2) ≤ 1 →
      ∃ (a : ℝ) (p : EuclideanSpace ℝ (Fin d)),
        |a| + ‖p‖ ≤ C₀ ∧
        ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ,
          (W1p.value v x - (a + ⟪p, x⟫_ℝ)) ^ 2 ≤ C₁ * θ ^ 4)
    (u₀ : W1p volume
      (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4), Metric.isOpen_ball⟩) 2)
    (hu₀_sol : ∀ w : W1p0 volume
        (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4), Metric.isOpen_ball⟩) 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ homogenizedMatrix hA_per hA_cont hEll) 0 0 u₀ w.1 = 0)
    (hu₀_norm_sq : ‖W1p.value u₀‖ ^ 2 ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    ∃ (a : ℝ) (p : EuclideanSpace ℝ (Fin d)),
      |a| + ‖p‖ ≤ ((3 / 4 : ℝ) ^ ((d : ℝ) / 2))⁻¹ * C₀ ∧
      ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ,
        (W1p.value u₀ x - (a + ⟪p, x⟫_ℝ)) ^ 2 ≤ θ ^ (2 + 2 * μ) / 4 := by
  let B34 : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 (3 / 4), Metric.isOpen_ball⟩
  let s : ℝ := (3 / 4 : ℝ) ^ ((d : ℝ) / 2)
  have hs_pos : 0 < s := by positivity
  have hs_sq : s ^ 2 = (3 / 4 : ℝ) ^ d := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hvol1_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hsu₀_sol : ∀ w : W1p0 volume B34 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ homogenizedMatrix hA_per hA_cont hEll) 0 0
        (s • u₀) w.1 = 0 := fun w ↦ by
    rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
    have h0 := hu₀_sol w
    rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral] at h0
    have hae : (fun x ↦ TauCeti.PDE.matrixBilinearForm (homogenizedMatrix hA_per hA_cont hEll)
        (W1p.gradient w.1 x) (W1p.gradient (s • u₀) x)) =ᵐ[volume.restrict (B34 : Set _)]
        fun x ↦ s * TauCeti.PDE.matrixBilinearForm (homogenizedMatrix hA_per hA_cont hEll)
          (W1p.gradient w.1 x) (W1p.gradient u₀ x) := by
      rw [W1p.gradient_smul]
      filter_upwards [Lp.coeFn_smul s (W1p.gradient u₀)] with x hx
      rw [hx, Pi.smul_apply, matrixBilinearForm_eq_inner, matrixBilinearForm_eq_inner,
        map_smul, inner_smul_left, conj_trivial]
    rw [integral_congr_ae hae, integral_const_mul, h0, mul_zero]
  have hsu₀_avg : (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4),
      W1p.value (s • u₀) x ^ 2) ≤ 1 := by
    have hvol34 : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4)) =
        (3 / 4 : ℝ) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      volume_real_ball_eq (by norm_num)
    rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ (by rw [hvol34]; positivity), mul_one]
    change ∫ x in (B34 : Set _), W1p.value (s • u₀) x ^ 2 ≤ _
    rw [W1p.integral_value_sq_eq_norm_value_sq, W1p.value_smul, norm_smul,
      Real.norm_of_nonneg hs_pos.le, mul_pow, hs_sq, hvol34]
    exact mul_le_mul_of_nonneg_left hu₀_norm_sq (by positivity)
  obtain ⟨a', p', hap', hquad_est⟩ := hquad_θ (s • u₀) hsu₀_sol hsu₀_avg
  let a : ℝ := s⁻¹ * a'
  let p : EuclideanSpace ℝ (Fin d) := s⁻¹ • p'
  refine ⟨a, p, ?_, ?_⟩
  · dsimp only [a, p]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs_pos), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), ← mul_add]
    exact mul_le_mul_of_nonneg_left hap' (inv_nonneg.mpr hs_pos.le)
  · have hθ34 : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ ⊆ (B34 : Set _) :=
      Metric.ball_subset_ball (by linarith)
    have hae : (fun x ↦ (W1p.value (s • u₀) x - (a' + ⟪p', x⟫_ℝ)) ^ 2)
        =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ)]
        fun x ↦ s ^ 2 * (W1p.value u₀ x - (a + ⟪p, x⟫_ℝ)) ^ 2 := by
      rw [W1p.value_smul]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hθ34
        (Lp.coeFn_smul s (W1p.value u₀))] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
      dsimp only [a, p]
      rw [inner_smul_left, conj_trivial]
      have hsne : s ≠ 0 := hs_pos.ne'
      field_simp [hsne]
    rw [average_congr hae, setAverage_eq, integral_const_mul, smul_eq_mul] at hquad_est
    have hquad_est' : s ^ 2 * (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ,
        (W1p.value u₀ x - (a + ⟪p, x⟫_ℝ)) ^ 2) ≤ C₁ * θ ^ 4 := by
      rw [setAverage_eq, smul_eq_mul]
      linarith
    have hs_inv_sq : (s ^ 2)⁻¹ = (4 / 3 : ℝ) ^ d := by
      rw [hs_sq, ← inv_pow]; norm_num
    calc ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ,
            (W1p.value u₀ x - (a + ⟪p, x⟫_ℝ)) ^ 2
        = (s ^ 2)⁻¹ * (s ^ 2 * ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ,
            (W1p.value u₀ x - (a + ⟪p, x⟫_ℝ)) ^ 2) := by
          rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hs_pos.ne')]
      _ ≤ (s ^ 2)⁻¹ * (C₁ * θ ^ 4) :=
          mul_le_mul_of_nonneg_left hquad_est' (by positivity)
      _ = (4 / 3 : ℝ) ^ d * C₁ * θ ^ 4 := by rw [hs_inv_sq]; ring
      _ ≤ θ ^ (2 + 2 * μ) / 4 := hθ_bound

/-- **Avellaneda–Lin One-Step Excess Decay** (Avellaneda–Lin, 1987): for any dimension `d : ℕ`,
any `ℤᵈ`-periodic, symmetric, continuous, uniformly elliptic matrix field `A`, and any Campanato
exponent `μ ∈ (0, 1)`, there exist universal constants `θ ∈ (0, 1/4]`, `ε₀ > 0`, and `C_step > 0`
such that whenever `0 < ε < ε₀`, `z ∈ ℝᵈ`, and `u ∈ W^{1,2}(B(0, 1))` solves
`-div (A (ε⁻¹ • x + z) ∇u) = 0` weakly with `⨍_{B(0, 1)} |u|² ≤ 1`, there exist `a ∈ ℝ` and
`p ∈ ℝᵈ` with `|a| + ‖p‖ ≤ C_step` and
`⨍_{B(0, θ)} |u(x) - (a + ⟪p, x⟫ + ε ∑_j p_j χ_j(ε⁻¹ x + z))|² ≤ θ ^ (2 + 2 * μ)`. -/
public theorem oneStep_excess_decay {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = A x)
    (hA_symm : ∀ x, (A x).IsSymm)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    {μ : ℝ} (hμ_pos : 0 < μ) (hμ_lt : μ < 1) :
    ∃ θ ε₀ C_step : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ 0 < ε₀ ∧ 0 < C_step ∧
      ∀ {ε : ℝ} (hε : 0 < ε), ε < ε₀ →
        ∀ (z : EuclideanSpace ℝ (Fin d))
          (u : W1p volume
            (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩) 2),
          (∀ v : W1p0 volume
            (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩) 2,
            TauCeti.PDE.energyFormH1 (fun x ↦ A (ε⁻¹ • x + z)) 0 0 u v.1 = 0) →
          (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, W1p.value u x ^ 2) ≤ 1 →
          ∃ (a : ℝ) (p : EuclideanSpace ℝ (Fin d)),
            |a| + ‖p‖ ≤ C_step ∧
            ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ,
              (W1p.value u x - W1p.value (correctedAffineW1p hA_per hA_cont hEll
                ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩
                Metric.isBounded_ball ε hε z a p) x) ^ 2 ≤
              θ ^ (2 + 2 * μ) := by
  let B₁ : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let B78 : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 (7 / 8), Metric.isOpen_ball⟩
  let B34 : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 (3 / 4), Metric.isOpen_ball⟩
  have hA_hom_ell := homogenizedMatrix_uniformlyEllipticOn hA_per hA_cont hA_symm hEll
  obtain ⟨C₁, hC₁_pos, hquad⟩ := constantCoeff_quadratic_approx hA_hom_ell
  let K : ℝ := 4 * (4 / 3 : ℝ) ^ d * C₁
  have hK_pos : 0 < K := by positivity
  let δ : ℝ := 2 - 2 * μ
  have hδ_pos : 0 < δ := by linarith
  let θ : ℝ := min (1 / 4) (K⁻¹ ^ δ⁻¹)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (Real.rpow_pos_of_pos (inv_pos.mpr hK_pos) _)
  have hθ_le : θ ≤ 1 / 4 := min_le_left _ _
  have hθ_bound : (4 / 3 : ℝ) ^ d * C₁ * θ ^ 4 ≤ θ ^ (2 + 2 * μ) / 4 := by
    have hθ_le2 : θ ≤ K⁻¹ ^ δ⁻¹ := min_le_right _ _
    have hpow_le : θ ^ δ ≤ K⁻¹ := by
      calc θ ^ δ ≤ (K⁻¹ ^ δ⁻¹) ^ δ :=
            Real.rpow_le_rpow hθ_pos.le hθ_le2 hδ_pos.le
        _ = K⁻¹ := by
            rw [← Real.rpow_mul (inv_pos.mpr hK_pos).le, inv_mul_cancel₀ hδ_pos.ne',
              Real.rpow_one]
    have hK_mul : K * θ ^ δ ≤ 1 := by
      calc K * θ ^ δ ≤ K * K⁻¹ := mul_le_mul_of_nonneg_left hpow_le hK_pos.le
        _ = 1 := mul_inv_cancel₀ hK_pos.ne'
    have hθ_split : θ ^ (4 : ℕ) = θ ^ δ * θ ^ (2 + 2 * μ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hθ_pos]
      congr 1
      dsimp only [δ]
      norm_num
    have hmul_pow := mul_le_mul_of_nonneg_right hK_mul
      (Real.rpow_nonneg hθ_pos.le (2 + 2 * μ))
    rw [one_mul, mul_assoc, ← hθ_split] at hmul_pow
    have hK_eq : K * θ ^ (4 : ℕ) = 4 * ((4 / 3 : ℝ) ^ d * C₁ * θ ^ 4) := by
      dsimp only [K]; ring
    linarith
  obtain ⟨C₀, hC₀_pos, hquad_θ⟩ := hquad hθ_pos (hθ_le.trans (by norm_num))
  let C_step : ℝ := ((3 / 4 : ℝ) ^ ((d : ℝ) / 2))⁻¹ * C₀
  have hC_step_pos : 0 < C_step := by positivity
  refine ⟨θ, ?_⟩
  suffices hε₀ : ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {ε : ℝ} (hε : 0 < ε), ε < ε₀ →
        ∀ (z : EuclideanSpace ℝ (Fin d)) (u : W1p volume B₁ 2),
          (∀ v : W1p0 volume B₁ 2,
            TauCeti.PDE.energyFormH1 (fun x ↦ A (ε⁻¹ • x + z)) 0 0 u v.1 = 0) →
          (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, W1p.value u x ^ 2) ≤ 1 →
          ∃ (a : ℝ) (p : EuclideanSpace ℝ (Fin d)),
            |a| + ‖p‖ ≤ C_step ∧
            ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ,
              (W1p.value u x - W1p.value (correctedAffineW1p hA_per hA_cont hEll
                B₁ Metric.isBounded_ball ε hε z a p) x) ^ 2 ≤ θ ^ (2 + 2 * μ) by
    obtain ⟨ε₀, hε₀_pos, hmain⟩ := hε₀
    exact ⟨ε₀, C_step, hθ_pos, hθ_le, hε₀_pos, hC_step_pos, hmain⟩
  by_contra hno
  push Not at hno
  have hbad : ∀ k : ℕ, ∃ (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
      (u : W1p volume B₁ 2),
      ε ≤ 1 / ((k : ℝ) + 1) ∧
      (∀ v : W1p0 volume B₁ 2,
        TauCeti.PDE.energyFormH1 (fun x ↦ A (ε⁻¹ • x + z)) 0 0 u v.1 = 0) ∧
      (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, W1p.value u x ^ 2) ≤ 1 ∧
      ∀ (a : ℝ) (p : EuclideanSpace ℝ (Fin d)), |a| + ‖p‖ ≤ C_step →
        θ ^ (2 + 2 * μ) < ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ,
          (W1p.value u x - W1p.value (correctedAffineW1p hA_per hA_cont hEll
            B₁ Metric.isBounded_ball ε hε z a p) x) ^ 2 := fun k ↦ by
    obtain ⟨ε, hε, hε_lt, z, u, hu_sol, hu_avg, hu_fail⟩ :=
      hno (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨ε, hε, z, u, hε_lt.le, hu_sol, hu_avg, hu_fail⟩
  choose ε₀s hε₀s_pos z₀s u₀s hε₀s_le hu₀s_sol hu₀s_avg hu₀s_fail using hbad
  have hvol1_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  obtain ⟨C_cacc, hC_cacc_pos, hcacc⟩ := ball_caccioppoli (d := d) hEll.pos hEll.le
  have h78_1 : B78 ≤ B₁ := Metric.ball_subset_ball (by norm_num)
  have h34_78 : B34 ≤ B78 := Metric.ball_subset_ball (by norm_num)
  have h34_1 : B34 ≤ B₁ := h34_78.trans h78_1
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let R_grad : ℝ :=
    Real.sqrt (64 * C_cacc * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
  let R78 : ℝ := Real.sqrt (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) + R_grad
  have hgrad78_sq : ∀ k, ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (7 / 8),
      ‖W1p.gradient (u₀s k) x‖ ^ 2 ≤
      64 * C_cacc * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := fun k ↦ by
    have hint1 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        W1p.value (u₀s k) x ^ 2 ≤
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      have h := hu₀s_avg k
      rwa [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hvol1_pos, mul_one] at h
    have hEll_k : TauCeti.PDE.UniformlyEllipticOn (B₁ : Set (EuclideanSpace ℝ (Fin d)))
        (fun x ↦ A ((ε₀s k)⁻¹ • x + z₀s k)) lam Lam :=
      TauCeti.PDE.UniformlyEllipticOn.of_bounds hEll.pos hEll.le
        (fun x _ ξ ↦ hEll.lower_bound (Set.mem_univ _) ξ)
        (fun x _ η ξ ↦ hEll.upper_bound (Set.mem_univ _) η ξ)
    have hae_k : AEStronglyMeasurable (fun x ↦ A ((ε₀s k)⁻¹ • x + z₀s k))
        (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin d)))) :=
      (hA_cont.comp ((continuous_const_smul _).add continuous_const)).aestronglyMeasurable
    have hc := hcacc hEll_k hae_k (hu₀s_sol k) (x₀ := 0) (r := 7 / 8) (R := 1)
      (by norm_num) subset_rfl
    calc ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (7 / 8),
            ‖W1p.gradient (u₀s k) x‖ ^ 2
        ≤ C_cacc / (1 - 7 / 8) ^ 2 *
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, W1p.value (u₀s k) x ^ 2 := hc
      _ = 64 * C_cacc *
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, W1p.value (u₀s k) x ^ 2 := by
          ring
      _ ≤ 64 * C_cacc * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
          mul_le_mul_of_nonneg_left hint1 (by positivity)
  have hnorm_u78 : ∀ k, ‖W1p.restrictL h78_1 (u₀s k)‖ ≤ R78 := fun k ↦ by
    have hint1 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        W1p.value (u₀s k) x ^ 2 ≤
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      have h := hu₀s_avg k
      rwa [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hvol1_pos, mul_one] at h
    have hval_sq : ‖W1p.value (W1p.restrictL h78_1 (u₀s k))‖ ^ 2 ≤
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [← W1p.integral_value_sq_eq_norm_value_sq]
      have heq : ∫ x in (B78 : Set _), W1p.value (W1p.restrictL h78_1 (u₀s k)) x ^ 2 =
          ∫ x in (B78 : Set _), W1p.value (u₀s k) x ^ 2 :=
        integral_congr_ae ((W1p.value_restrictL_ae h78_1 (u₀s k)).mono fun _ hx ↦ by
          dsimp only; rw [hx])
      rw [heq]
      exact (setIntegral_mono_set ((Lp.memLp (W1p.value (u₀s k))).integrable_sq)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr h78_1, measure_empty]))).trans hint1
    have hgrad_sq : ‖W1p.gradient (W1p.restrictL h78_1 (u₀s k))‖ ^ 2 ≤
        64 * C_cacc * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      have heq : ∫ x in (B78 : Set _), ‖W1p.gradient (W1p.restrictL h78_1 (u₀s k)) x‖ ^ 2 =
          ∫ x in (B78 : Set _), ‖W1p.gradient (u₀s k) x‖ ^ 2 :=
        integral_congr_ae ((W1p.gradient_restrictL_ae h78_1 (u₀s k)).mono fun _ hx ↦ by
          dsimp only; rw [hx])
      rw [heq]
      exact hgrad78_sq k
    have h1 := le_of_sq_le_sq
      (hval_sq.trans_eq (Real.sq_sqrt hvol1_pos.le).symm) (Real.sqrt_nonneg _)
    have h2 := le_of_sq_le_sq
      (hgrad_sq.trans_eq (Real.sq_sqrt (by positivity)).symm) (Real.sqrt_nonneg _)
    exact (W1p.norm_le_norm_value_add_norm_gradient _).trans (add_le_add h1 h2)
  have hcomp : IsCompactOperator
      ((W1p.valueL (mu := volume) (Omega := B34) (p := 2)).comp (W1p.restrictL h34_78)) :=
    W1p.isCompactOperator_valueL_restrictL Metric.isBounded_ball.isCompact_closure
      (Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num)))
  obtain ⟨K, hK_cpt, hK_sub⟩ := hcomp.image_closedBall_subset_compact R78
  have hmemK : ∀ k, W1p.value (W1p.restrictL h34_1 (u₀s k)) ∈ K := fun k ↦ by
    have heq : W1p.value (W1p.restrictL h34_1 (u₀s k)) =
        ((W1p.valueL (mu := volume) (Omega := B34) (p := 2)).comp (W1p.restrictL h34_78))
          (W1p.restrictL h78_1 (u₀s k)) := by
      simp only [ContinuousLinearMap.comp_apply, W1p.valueL_apply]
      apply Lp.ext
      filter_upwards [W1p.value_restrictL_ae h34_1 (u₀s k),
        W1p.value_restrictL_ae h34_78 (W1p.restrictL h78_1 (u₀s k)),
        ae_restrict_of_ae_restrict_of_subset h34_78 (W1p.value_restrictL_ae h78_1 (u₀s k))]
        with x h1 h2 h3
      rw [h1, h2, h3]
    rw [heq]
    exact hK_sub ⟨W1p.restrictL h78_1 (u₀s k),
      by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_u78 k, rfl⟩
  obtain ⟨v₀, _, φ₁, hφ₁, hv₁⟩ := hK_cpt.isSeqCompact hmemK
  have hgrad34_bdd : ∀ k, ‖W1p.gradient (W1p.restrictL h34_1 (u₀s k))‖ ≤ R_grad :=
    fun k ↦ by
      have hsq : ‖W1p.gradient (W1p.restrictL h34_1 (u₀s k))‖ ^ 2 ≤
          64 * C_cacc * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
        rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
        have heq :
            ∫ x in (B34 : Set _), ‖W1p.gradient (W1p.restrictL h34_1 (u₀s k)) x‖ ^ 2 =
            ∫ x in (B34 : Set _), ‖W1p.gradient (u₀s k) x‖ ^ 2 :=
          integral_congr_ae ((W1p.gradient_restrictL_ae h34_1 (u₀s k)).mono fun _ hx ↦ by
            dsimp only; rw [hx])
        rw [heq]
        have hmono := setIntegral_mono_set
          (((Lp.memLp (W1p.gradient (u₀s k))).mono_measure
            (Measure.restrict_mono h78_1 le_rfl)).norm.integrable_sq)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr h34_78, measure_empty]))
        exact hmono.trans (hgrad78_sq k)
      exact le_of_sq_le_sq (hsq.trans_eq (Real.sq_sqrt (by positivity)).symm)
        (Real.sqrt_nonneg _)
  obtain ⟨φ₂, g₀, hφ₂, hg₂⟩ := exists_subseq_weak_tendsto_hilbert
    (f := fun k ↦ W1p.gradient (W1p.restrictL h34_1 (u₀s (φ₁ k)))) (R := R_grad)
    (fun k ↦ hgrad34_bdd (φ₁ k))
  have hexF : ∀ k, ∃ F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (B34 : Set _)),
      (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
        volume.restrict (B34 : Set _)]
        (fun x ↦ Matrix.toEuclideanLin (A ((ε₀s k)⁻¹ • x + z₀s k))
          (W1p.gradient (W1p.restrictL h34_1 (u₀s k)) x)) ∧
      ‖F‖ ≤ Lam * R_grad := fun k ↦ by
    obtain ⟨F, hFae, hFn⟩ := exists_fluxL2 hA_cont hEll (ε := ε₀s k) (z := z₀s k)
      (W1p.restrictL h34_1 (u₀s k))
    exact ⟨F, hFae, hFn.trans (mul_le_mul_of_nonneg_left (hgrad34_bdd k) hEll.upper_nonneg)⟩
  choose F₀s hF₀s_ae hF₀s_norm using hexF
  obtain ⟨φ₃, ξ₀, hφ₃, hF₃⟩ := exists_subseq_weak_tendsto_hilbert
    (f := fun k ↦ F₀s (φ₁ (φ₂ k))) (R := Lam * R_grad)
    (fun k ↦ hF₀s_norm (φ₁ (φ₂ k)))
  let ψ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ (φ₃ k))
  have hψ_mono : StrictMono ψ := hφ₁.comp (hφ₂.comp hφ₃)
  have hε_lim : Tendsto (fun k ↦ ε₀s (ψ k)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((ψ k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp hψ_mono.tendsto_atTop
    exact squeeze_zero (fun k ↦ (hε₀s_pos (ψ k)).le) (fun k ↦ hε₀s_le (ψ k)) hinv
  have hv_lim :
      Tendsto (fun k ↦ W1p.value (W1p.restrictL h34_1 (u₀s (ψ k)))) atTop (𝓝 v₀) :=
    hv₁.comp (hφ₂.comp hφ₃).tendsto_atTop
  have hg_lim :
      ∀ h, Tendsto (fun k ↦ ⟪W1p.gradient (W1p.restrictL h34_1 (u₀s (ψ k))), h⟫_ℝ)
      atTop (𝓝 ⟪g₀, h⟫_ℝ) := fun h ↦ (hg₂ h).comp hφ₃.tendsto_atTop
  have hweak := hasWeakFDerivOn_of_weak_limit Metric.isBounded_ball hv_lim hg_lim
  let u₀ : W1p volume B34 2 := W1p.mk v₀ g₀ hweak
  have hu₀_sol : ∀ w : W1p0 volume B34 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ homogenizedMatrix hA_per hA_cont hEll) 0 0 u₀ w.1 = 0 :=
    energyFormH1_homogenized_eq_zero_of_compactness hA_per hA_symm hA_cont hEll
      (fun k ↦ hε₀s_pos (ψ k)) hε_lim (fun k ↦ z₀s (ψ k))
      (fun k ↦ W1p.restrictL h34_1 (u₀s (ψ k)))
      (fun k v ↦ by
        rw [TauCeti.PDE.energyFormH1_restrictL _ 0 0 h34_1 (u₀s (ψ k)) v]
        exact hu₀s_sol (ψ k) _)
      (fun k ↦ hF₀s_norm (ψ k)) (fun k ↦ hF₀s_ae (ψ k)) hv_lim hg_lim hF₃ hweak
  have hv₀_norm_sq : ‖W1p.value u₀‖ ^ 2 ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [W1p.value_mk]
    refine le_of_tendsto ((hv_lim.norm).pow 2) (Eventually.of_forall fun k ↦ ?_)
    rw [← W1p.integral_value_sq_eq_norm_value_sq]
    have heq : ∫ x in (B34 : Set _), W1p.value (W1p.restrictL h34_1 (u₀s (ψ k))) x ^ 2 =
        ∫ x in (B34 : Set _), W1p.value (u₀s (ψ k)) x ^ 2 :=
      integral_congr_ae ((W1p.value_restrictL_ae h34_1 (u₀s (ψ k))).mono fun _ hx ↦ by
        dsimp only; rw [hx])
    rw [heq]
    have hint1 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        W1p.value (u₀s (ψ k)) x ^ 2 ≤
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      have h := hu₀s_avg (ψ k)
      rwa [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hvol1_pos, mul_one] at h
    exact (setIntegral_mono_set ((Lp.memLp (W1p.value (u₀s (ψ k)))).integrable_sq)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr h34_1, measure_empty]))).trans hint1
  obtain ⟨a, p, hap_bound, hu₀_est⟩ := exists_affine_approx_of_homogenized_limit
    hA_per hA_cont hEll hθ_pos hθ_le hθ_bound hquad_θ u₀ hu₀_sol hv₀_norm_sq
  rw [W1p.value_mk] at hu₀_est
  obtain ⟨Mχ, _, hMχ⟩ := exists_ae_abs_cellCorrector_le hA_per hA_cont hEll
  have hvolθ_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hθ_pos).ne' measure_ball_lt_top.ne
  have hlim_u :
      Tendsto (fun k ↦ 4 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ))⁻¹ *
        ‖W1p.value (W1p.restrictL h34_1 (u₀s (ψ k))) - v₀‖ ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ ‖W1p.value (W1p.restrictL h34_1 (u₀s (ψ k))) - v₀‖ ^ 2)
        atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hv_lim).pow 2
    simpa [mul_zero] using h0.const_mul _
  have hlim_c :
      Tendsto (fun k ↦ 4 * (ε₀s (ψ k) * ((d : ℝ) * ‖p‖ * Mχ)) ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ ε₀s (ψ k) * ((d : ℝ) * ‖p‖ * Mχ)) atTop (𝓝 0) := by
      simpa [zero_mul] using hε_lim.mul_const _
    simpa [mul_zero] using (h0.pow 2).const_mul 4
  have h2μ_pos : 0 < 2 + 2 * μ := by linarith only [hμ_pos]
  have hθ_pow_pos : 0 < θ ^ (2 + 2 * μ) := by
    rw [← Real.zero_rpow h2μ_pos.ne']
    exact Real.rpow_lt_rpow le_rfl hθ_pos h2μ_pos
  have hev1 := hlim_u.eventually (gt_mem_nhds
    (show 0 < θ ^ (2 + 2 * μ) / 4 from div_pos hθ_pow_pos (by norm_num)))
  have hev2 := hlim_c.eventually (gt_mem_nhds
    (show 0 < θ ^ (2 + 2 * μ) / 4 from div_pos hθ_pow_pos (by norm_num)))
  obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
  have hfail := hu₀s_fail (ψ k) a p hap_bound
  have hbound_k := setAverage_ball_theta_le_of_limit hA_per hA_cont hEll hθ_pos hθ_le hMχ
    (hε₀s_pos (ψ k)) (z₀s (ψ k)) (u₀s (ψ k)) (W1p.value (W1p.restrictL h34_1 (u₀s (ψ k))))
    v₀ (W1p.value_restrictL_ae h34_1 (u₀s (ψ k))) a p
  linarith

end AvellanedaLin
end PaperLib

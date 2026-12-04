/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.FisherKPP.CauchyProblem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.DriftMaximumPrinciple

/-!
# Symmetries, Subadditivity, and Exponential Tail Bounds for Fisher--KPP Solutions

This module establishes structural properties of the canonical Fisher--KPP Cauchy solution operator
`TauCeti.PDE.kppSol` from `PaperLib.Analysis.PDE.FisherKPP.CauchyProblem`:

* subadditive supersolutions (`kppSol_add_le`, `kppSol_le_min_add_one`),
* Euclidean isometry invariance (`kppSol_comp_isometry`), coordinate reflection symmetry
  (`kppSol_even_coord`), and one-dimensional planar lifting (`kppSol_plane_lift`),
* Gaussian-to-exponential tail decay for supergaussianly thin initial supports
  (`exists_exponential_tail_of_integrableOn_exp_sq`, `supergaussianBalls`,
  `exists_exponential_tail_of_supergaussian_balls`),
* concrete constant and logistic-ball Cauchy problem witnesses (`isFisherKPPSolution_zero`,
  `kppSol_const_zero`, `isFisherKPPSolution_one`, `kppSol_const_one`, `kppSol_logistic_ball_pos`).

## Main declarations

* `TauCeti.PDE.kppSol_add_le`, `TauCeti.PDE.kppSol_le_min_add_one`: subadditive supersolution
  bounds from `f(a + b) ≤ f(a) + f(b)`.
* `TauCeti.PDE.kppSol_comp_isometry`, `TauCeti.PDE.kppSol_even_coord`,
  `TauCeti.PDE.kppSol_plane_lift`: Euclidean isometry invariance, coordinate reflection symmetry,
  and one-dimensional planar lifting.
* `TauCeti.PDE.exists_exponential_tail_of_integrableOn_exp_sq`,
  `TauCeti.PDE.supergaussianBalls`, `TauCeti.PDE.measurableSet_supergaussianBalls`,
  `TauCeti.PDE.integrable_exp_norm_sq_div_four_supergaussianBalls`,
  `TauCeti.PDE.exists_exponential_tail_of_supergaussian_balls`: Gaussian-to-exponential tail decay
  for solutions emerging from supergaussianly thin initial supports.
* `TauCeti.PDE.isFisherKPPSolution_zero`, `TauCeti.PDE.kppSol_const_zero`,
  `TauCeti.PDE.isFisherKPPSolution_one`, `TauCeti.PDE.kppSol_const_one`,
  `TauCeti.PDE.kppSol_logistic_ball_pos`: concrete Cauchy problem witnesses.

## Source correspondence

* Subadditive supersolution (`\label{sumsuper}`): `TauCeti.PDE.kppSol_add_le`,
  `TauCeti.PDE.kppSol_le_min_add_one`.
* Planar lifting (`\label{plane}`): `TauCeti.PDE.kppSol_plane_lift`.
* Supergaussian balls tail bound (`\label{proV2}`):
  `TauCeti.PDE.exists_exponential_tail_of_integrableOn_exp_sq`,
  `TauCeti.PDE.exists_exponential_tail_of_supergaussian_balls`.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped Convolution NNReal RealInnerProductSpace

/-! ### Private helpers -/

section Helpers

variable {N : ℕ}

private theorem continuous_eval_time {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ)) {t : ℝ} (ht : 0 < t) :
    Continuous (u t) := by
  simpa [Function.comp_def] using
    hu.comp_continuous (continuous_const.prodMk continuous_id) fun y ↦ ⟨ht, mem_univ y⟩

private theorem locallyIntegrable_of_bounded_Icc {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : AEStronglyMeasurable g volume) (hIcc : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    LocallyIntegrable g volume := fun x ↦
  ⟨closedBall x 1, closedBall_mem_nhds x zero_lt_one,
    Measure.integrableOn_of_bounded (M := 1) (isCompact_closedBall x 1).measure_lt_top.ne hg
      (ae_restrict_of_ae (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hIcc y).1]; exact (hIcc y).2))⟩

private theorem isometryEquiv_measurePreserving
    (T : EuclideanSpace ℝ (Fin N) ≃ᵢ EuclideanSpace ℝ (Fin N)) :
    MeasurePreserving T volume volume := by
  let A := T.toRealAffineIsometryEquiv
  have hcomp : (T : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) =
      fun x ↦ A.linearIsometryEquiv x + A 0 := funext fun x ↦ by
    change A x = _
    simpa [vadd_eq_add] using A.map_vadd (0 : EuclideanSpace ℝ (Fin N)) x
  rw [hcomp]
  exact (measurePreserving_add_right volume (A 0)).comp A.linearIsometryEquiv.measurePreserving

private theorem summable_fin_prod {g : ℤ → ℝ} (hg0 : ∀ m, 0 ≤ g m) (hg : Summable g) :
    ∀ n : ℕ, Summable fun k : Fin n → ℤ ↦ ∏ i : Fin n, g (k i)
  | 0 => Summable.of_finite
  | n + 1 => by
    have hprod : Summable fun p : ℤ × (Fin n → ℤ) ↦ g p.1 * ∏ i : Fin n, g (p.2 i) := by
      rw [summable_prod_of_nonneg (fun p ↦ mul_nonneg (hg0 p.1)
        (Finset.prod_nonneg fun i _ ↦ hg0 _))]
      refine ⟨fun m ↦ (summable_fin_prod hg0 hg n).mul_left (g m), ?_⟩
      simpa only [tsum_mul_left] using hg.mul_right _
    have hinj : Function.Injective fun k : Fin (n + 1) → ℤ ↦ (k 0, fun i : Fin n ↦ k i.succ) := by
      intro a b h; ext i; cases i using Fin.cases with
      | zero => exact congrArg Prod.fst h
      | succ j => exact congrFun (congrArg Prod.snd h) j
    exact (hprod.comp_injective hinj).congr fun k ↦ by simp [Fin.prod_univ_succ]

end Helpers

/-! ### Subadditive supersolutions and Euclidean symmetries -/

section Symmetries

variable {N : ℕ} {f : ℝ → ℝ}

/-- **Subadditive supersolution bound (`\label{sumsuper}`).** If `u₀ ≤ v₀ + w₀` almost
everywhere, then `kppSol f u₀ t x ≤ kppSol f v₀ t x + kppSol f w₀ t x` for all `t > 0` and `x`. -/
theorem kppSol_add_le (hf : IsFisherKPP f) {u₀ v₀ w₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu₀_m : AEStronglyMeasurable u₀ volume) (hu₀_I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1)
    (hv₀_m : AEStronglyMeasurable v₀ volume) (hv₀_I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hw₀_m : AEStronglyMeasurable w₀ volume) (hw₀_I : ∀ x, w₀ x ∈ Icc (0 : ℝ) 1)
    (hle : u₀ ≤ᵐ[volume] fun x ↦ v₀ x + w₀ x) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin N)) :
    kppSol f u₀ t x ≤ kppSol f v₀ t x + kppSol f w₀ t x := by
  have hu := isFisherKPPSolution_kppSol hf hu₀_m hu₀_I
  have hv := isFisherKPPSolution_kppSol hf hv₀_m hv₀_I
  have hw := isFisherKPPSolution_kppSol hf hw₀_m hw₀_I
  set U := kppSol f u₀
  set V : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun s y ↦ kppSol f v₀ s y + kppSol f w₀ s y
  have hV_cont : ContinuousOn (Function.uncurry V) (Ioi (0 : ℝ) ×ˢ univ) :=
    hv.continuousOn.add hw.continuousOn
  refine le_of_classical_subsol_le_supersol hf hu.continuousOn hV_cont
    (fun T _ ↦ ⟨1, fun s hs y ↦ by
      linarith [(hu.mem_Icc hs.1 y).2, (hv.mem_Icc hs.1 y).1, (hw.mem_Icc hs.1 y).1]⟩)
    (fun s hs y ↦ hu.contDiffAt_space hs y)
    (fun s hs y ↦ (hv.contDiffAt_space hs y).add (hw.contDiffAt_space hs y))
    (fun s hs y ↦ hu.differentiableAt_time hs y)
    (fun s hs y ↦ (hv.differentiableAt_time hs y).add (hw.differentiableAt_time hs y))
    (fun s hs y ↦ (hu.deriv_eq hs y).le)
    (fun s hs y ↦ by
      have hd : deriv (fun r ↦ V r y) s =
          deriv (fun r ↦ kppSol f v₀ r y) s + deriv (fun r ↦ kppSol f w₀ r y) s :=
        ((hv.differentiableAt_time hs y).hasDerivAt.add
          (hw.differentiableAt_time hs y).hasDerivAt).deriv
      have hlap : Δ (V s) y = Δ (kppSol f v₀ s) y + Δ (kppSol f w₀ s) y :=
        (hv.contDiffAt_space hs y).laplacian_add (hw.contDiffAt_space hs y)
      rw [hd, hlap, hv.deriv_eq hs y, hw.deriv_eq hs y]
      have hsub := hf.kppExt_add_le (hv.mem_Icc hs y).1 (hw.mem_Icc hs y).1
      linarith)
    (fun K hK ↦ by
      refine squeeze_zero' (Filter.Eventually.of_forall fun s ↦ setIntegral_nonneg hK.measurableSet
        fun y _ ↦ le_max_right _ _) ?_ (by simpa using ((hu.tendsto_setIntegral_abs_sub hK).add
          (hv.tendsto_setIntegral_abs_sub hK)).add (hw.tendsto_setIntegral_abs_sub hK))
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have hint_m : IntegrableOn (fun y ↦ max (U s y - V s y) 0) K :=
        (((continuous_eval_time hu.continuousOn hs).sub (continuous_eval_time hV_cont hs)).max
          continuous_const).continuousOn.integrableOn_compact hK
      have hint_u : IntegrableOn (fun y ↦ |U s y - u₀ y|) K :=
        (((continuous_eval_time hu.continuousOn hs).continuousOn.integrableOn_compact hK).sub
          (hu.locallyIntegrable.integrableOn_isCompact hK)).abs
      have hint_v : IntegrableOn (fun y ↦ |kppSol f v₀ s y - v₀ y|) K :=
        (((continuous_eval_time hv.continuousOn hs).continuousOn.integrableOn_compact hK).sub
          (hv.locallyIntegrable.integrableOn_isCompact hK)).abs
      have hint_w : IntegrableOn (fun y ↦ |kppSol f w₀ s y - w₀ y|) K :=
        (((continuous_eval_time hw.continuousOn hs).continuousOn.integrableOn_compact hK).sub
          (hw.locallyIntegrable.integrableOn_isCompact hK)).abs
      have hint_uv : IntegrableOn (fun y ↦ |U s y - u₀ y| + |kppSol f v₀ s y - v₀ y|) K :=
        hint_u.add hint_v
      calc ∫ y in K, max (U s y - V s y) 0
          ≤ ∫ y in K, (|U s y - u₀ y| + |kppSol f v₀ s y - v₀ y| + |kppSol f w₀ s y - w₀ y|) := by
            refine setIntegral_mono_ae_restrict hint_m (hint_uv.add hint_w) ?_
            filter_upwards [ae_restrict_of_ae hle] with y hy
            have h1 : U s y - u₀ y ≤ |U s y - u₀ y| := le_abs_self _
            have h2 : v₀ y - kppSol f v₀ s y ≤ |kppSol f v₀ s y - v₀ y| := by
              rw [abs_sub_comm]; exact le_abs_self _
            have h3 : w₀ y - kppSol f w₀ s y ≤ |kppSol f w₀ s y - w₀ y| := by
              rw [abs_sub_comm]; exact le_abs_self _
            exact max_le (by dsimp only [V]; linarith)
              (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
        _ = (∫ y in K, |U s y - u₀ y|) + (∫ y in K, |kppSol f v₀ s y - v₀ y|) +
              ∫ y in K, |kppSol f w₀ s y - w₀ y| := by
            rw [integral_add hint_uv hint_w, integral_add hint_u hint_v])
    t ht x

/-- Truncated form of `\eqref{sumsuper}`:
`kppSol f u₀ t x ≤ min (kppSol f v₀ t x + kppSol f w₀ t x) 1`. -/
theorem kppSol_le_min_add_one (hf : IsFisherKPP f) {u₀ v₀ w₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu₀_m : AEStronglyMeasurable u₀ volume) (hu₀_I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1)
    (hv₀_m : AEStronglyMeasurable v₀ volume) (hv₀_I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hw₀_m : AEStronglyMeasurable w₀ volume) (hw₀_I : ∀ x, w₀ x ∈ Icc (0 : ℝ) 1)
    (hle : u₀ ≤ᵐ[volume] fun x ↦ min (v₀ x + w₀ x) 1) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin N)) :
    kppSol f u₀ t x ≤ min (kppSol f v₀ t x + kppSol f w₀ t x) 1 :=
  le_min (kppSol_add_le hf hu₀_m hu₀_I hv₀_m hv₀_I hw₀_m hw₀_I
    (hle.mono fun _ hx ↦ hx.trans (min_le_left _ _)) ht x) (kppSol_mem_Icc hf hu₀_m hu₀_I t x).2

/-- **Euclidean isometry invariance** of the Fisher--KPP Cauchy solution:
`kppSol f (u₀ ∘ T) t x = kppSol f u₀ t (T x)` for every isometry `T` of `ℝᴺ`. -/
theorem kppSol_comp_isometry (hf : IsFisherKPP f)
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} (hu₀_m : AEStronglyMeasurable u₀ volume)
    (hu₀_I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1)
    (T : EuclideanSpace ℝ (Fin N) ≃ᵢ EuclideanSpace ℝ (Fin N))
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin N)) :
    kppSol f (u₀ ∘ T) t x = kppSol f u₀ t (T x) := by
  have hu := isFisherKPPSolution_kppSol hf hu₀_m hu₀_I
  have hT_mp := isometryEquiv_measurePreserving T
  let A := T.toRealAffineIsometryEquiv
  have hA_cd : ContDiff ℝ 2 (A : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) := by
    have hcomp : (A : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) =
        fun y ↦ A.linearIsometryEquiv y + A 0 := funext fun y ↦ by
      simpa [vadd_eq_add] using A.map_vadd (0 : EuclideanSpace ℝ (Fin N)) y
    rw [hcomp]; exact A.linearIsometryEquiv.contDiff.add contDiff_const
  have hsol : IsFisherKPPSolution f (u₀ ∘ T) (fun s y ↦ kppSol f u₀ s (T y)) := by
    rw [isFisherKPPSolution_iff]
    refine ⟨hu.continuousOn.comp
        (continuous_fst.prodMk (T.continuous.comp continuous_snd)).continuousOn
        fun ⟨s, y⟩ ⟨hs, _⟩ ↦ ⟨hs, mem_univ _⟩,
      fun s hs y ↦ hu.mem_Icc hs (T y), fun s hs y ↦ ?_,
      locallyIntegrable_of_bounded_Icc (hu₀_m.comp_measurePreserving hT_mp)
        (fun y ↦ hu₀_I (T y)), fun K hK ↦ ?_⟩
    · refine ⟨hu.differentiableAt_time hs (T y), ?_, ?_⟩
      · exact (hu.contDiffAt_space hs (T y)).comp y hA_cd.contDiffAt
      · have hlap : Δ (fun z ↦ kppSol f u₀ s (T z)) y = Δ (kppSol f u₀ s) (T y) :=
          congrFun (laplacian_comp_affineIsometryEquiv_right A (kppSol f u₀ s)) y
        rw [hlap, hu.deriv_eq hs (T y)]
    · have himg : IsCompact (T '' K) := hK.image T.continuous
      refine (hu.tendsto_setIntegral_abs_sub himg).congr fun s ↦ ?_
      have hpre : T ⁻¹' (T '' K) = K := T.injective.preimage_image K
      rw [← hT_mp.setIntegral_preimage_emb T.toHomeomorph.measurableEmbedding
        (fun z ↦ |kppSol f u₀ s z - u₀ z|) (T '' K), hpre]
      rfl
  exact (eq_kppSol_of_isFisherKPPSolution hf hsol ht x).symm

/-- **Coordinate-reflection symmetry:** if `u₀` is even in coordinate `i`, then `kppSol f u₀ t`
is even in coordinate `i` for all `t > 0`. -/
theorem kppSol_even_coord (hf : IsFisherKPP f) {u₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu₀_m : AEStronglyMeasurable u₀ volume) (hu₀_I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (i : Fin N)
    (heven : ∀ x, u₀ (x - (2 * x i) • EuclideanSpace.single i 1) = u₀ x)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin N)) :
    kppSol f u₀ t (x - (2 * x i) • EuclideanSpace.single i 1) = kppSol f u₀ t x := by
  let Rlin : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun y ↦ y - (2 * y i) • EuclideanSpace.single i 1
      map_add' := fun a b ↦ by
        ext j; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.single_apply]
        split_ifs <;> ring
      map_smul' := fun c a ↦ by
        ext j; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
          RingHom.id_apply]
        split_ifs <;> ring }
  have hnorm : ∀ y, ‖Rlin y‖ = ‖y‖ := fun y ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : j = i
    · subst hij; simp [Rlin, Real.norm_eq_abs, sq_abs]; ring
    · simp [Rlin, hij]
  let Riso : EuclideanSpace ℝ (Fin N) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) := ⟨Rlin, hnorm⟩
  let R : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    LinearIsometryEquiv.ofSurjective Riso (LinearMap.surjective_of_injective Riso.injective)
  have hcomp : u₀ ∘ R.toIsometryEquiv = u₀ := funext heven
  simpa [R, Riso, Rlin] using
    (kppSol_comp_isometry hf hu₀_m hu₀_I R.toIsometryEquiv ht x).symm.trans (by rw [hcomp])

/-- **One-dimensional planar lifting (`\label{plane}`):** for any unit direction `‖e‖ = 1` and any
measurable `v₀ : ℝ → [0, 1]`, the planar profile `(t, x) ↦ kppSol 1 f (v₀ ∘ coord₀) t ⟨⟪x, e⟫⟩`
equals `kppSol N f (fun x ↦ v₀ ⟪x, e⟫) t x`. -/
theorem kppSol_plane_lift (hf : IsFisherKPP f) {e : EuclideanSpace ℝ (Fin N)} (he : ‖e‖ = 1)
    {v₀ : ℝ → ℝ} (hv₀_m : AEStronglyMeasurable v₀ volume) (hv₀_I : ∀ s, v₀ s ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin N)) :
    kppSol f (fun y ↦ v₀ ⟪y, e⟫_ℝ) t x =
      kppSol (N := 1) f (fun p : EuclideanSpace ℝ (Fin 1) ↦ v₀ (p 0)) t
        (WithLp.toLp 2 fun _ : Fin 1 ↦ ⟪x, e⟫_ℝ) := by
  have hN : 0 < N := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0
    have he0 : e = 0 := Subsingleton.elim e 0
    rw [he0, norm_zero] at he; norm_num at he
  let iso1 : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    { toFun := fun p ↦ p 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun s ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ s
      left_inv := fun p ↦ by ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl
      norm_map' := fun p ↦ by
        change ‖p 0‖ = ‖p‖
        rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] }
  have hv₁_m : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 1) ↦ v₀ (p 0)) volume :=
    hv₀_m.comp_measurePreserving
      ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
        (PiLp.volume_preserving_ofLp (Fin 1)))
  have h1 := isFisherKPPSolution_kppSol (N := 1) hf hv₁_m (fun p ↦ hv₀_I (p 0))
  let w₁ : ℝ → ℝ → ℝ := fun s r ↦ kppSol (N := 1) f (fun p : EuclideanSpace ℝ (Fin 1) ↦ v₀ (p 0)) s
    (iso1.symm r)
  let q : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ⟪y, e⟫_ℝ
  have hq_cd : ContDiff ℝ 2 q := by simpa [q, real_inner_comm] using (innerSL ℝ e).contDiff
  have hq_grad : ∀ y, ‖gradient q y‖ ^ 2 = 1 := fun y ↦ by
    have hgd : HasGradientAt q e y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) e).hasFDerivAt
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
          simp [q, InnerProductSpace.toDual_apply_apply, real_inner_comm])
    rw [hgd.gradient, he, one_pow]
  have hq_lap : ∀ y, Δ q y = 0 := fun y ↦ by
    have hfderiv : fderiv ℝ q = fun _ ↦ (innerSL ℝ e) := funext fun z ↦ by
      simpa [q, real_inner_comm] using (innerSL ℝ e).hasFDerivAt.fderiv
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis q (stdOrthonormalBasis ℝ _)) y]
    simp [iteratedFDeriv_two_apply, hfderiv]
  have hw₁_cd : ∀ s > 0, ∀ r, ContDiffAt ℝ 2 (w₁ s) r := fun s hs r ↦
    (h1.contDiffAt_space hs (iso1.symm r)).comp r iso1.symm.contDiff.contDiffAt
  let n := N - 1; have hn : n + 1 = N := Nat.sub_add_cancel hN
  let v₀N : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ v₀ (q y)
  let b0 : Fin N := ⟨0, hN⟩
  have hE_orth : Orthonormal ℝ (({b0} : Set (Fin N)).domRestrict fun i ↦ if i = b0 then e else 0) :=
    by
    rw [orthonormal_iff_ite]; intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [mem_singleton_iff] at hi hj; subst hi hj; simp [he]
  obtain ⟨b, hb0⟩ := hE_orth.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  have hb0_eq : b b0 = e := by simpa using hb0 b0 (mem_singleton b0)
  let Lrot : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    (EuclideanSpace.basisFun (Fin N) ℝ).equiv b (Equiv.refl (Fin N))
  have hLrot_0 : ∀ z : EuclideanSpace ℝ (Fin N), q (Lrot z) = z b0 := fun z ↦ by
    have hq_inner : q (Lrot z) = ⟪b b0, Lrot z⟫_ℝ := by rw [hb0_eq, real_inner_comm]
    rw [hq_inner, ← b.repr_apply_apply (Lrot z) b0]
    simp [Lrot, OrthonormalBasis.equiv, EuclideanSpace.basisFun_repr]
  let e_fin : Fin N ≃ Fin (n + 1) := finCongr hn.symm
  let splitEquiv : EuclideanSpace ℝ (Fin N) ≃ᵐ ℝ × (Fin n → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm.trans
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ ℝ) e_fin).trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (e_fin b0)))
  have hsplit_mp : MeasurePreserving splitEquiv volume volume :=
    ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (e_fin b0)).comp
      (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin (n + 1) ↦ ℝ) e_fin)).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N))
  have hsplit_fst : ∀ z : EuclideanSpace ℝ (Fin N), (splitEquiv z).1 = z b0 := fun z ↦ by
    change z (e_fin.symm (e_fin b0)) = z b0; simp
  have hcoord_qmp :
      QuasiMeasurePreserving (fun z : EuclideanSpace ℝ (Fin N) ↦ z b0) volume volume :=
    ((MeasureTheory.Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).comp
      (Measure.volume_eq_prod ℝ (Fin n → ℝ) ▸ hsplit_mp).quasiMeasurePreserving).congr
      (ae_of_all _ fun z ↦ hsplit_fst z)
  have hq_qmp : QuasiMeasurePreserving q volume volume := by
    have hq_eq : q = (fun z : EuclideanSpace ℝ (Fin N) ↦ z b0) ∘ Lrot.symm := funext fun y ↦ by
      simpa [LinearIsometryEquiv.apply_symm_apply] using hLrot_0 (Lrot.symm y)
    exact hq_eq ▸ hcoord_qmp.comp Lrot.symm.measurePreserving.quasiMeasurePreserving
  have hv₀N_loc : LocallyIntegrable v₀N volume :=
    locallyIntegrable_of_bounded_Icc (hv₀_m.comp_quasiMeasurePreserving hq_qmp) fun y ↦ hv₀_I (q y)
  have hw₁_cont : ContinuousOn (Function.uncurry w₁) (Ioi (0 : ℝ) ×ˢ univ) :=
    h1.continuousOn.comp
      (continuous_fst.prodMk (iso1.symm.continuous.comp continuous_snd)).continuousOn
      fun ⟨_, _⟩ ⟨hs, _⟩ ↦ ⟨hs, mem_univ _⟩
  have hsol : IsFisherKPPSolution f v₀N (fun s y ↦ w₁ s (q y)) := by
    rw [isFisherKPPSolution_iff]
    refine ⟨hw₁_cont.comp
        (continuous_fst.prodMk (hq_cd.continuous.comp continuous_snd)).continuousOn
        fun ⟨_, _⟩ ⟨hs, _⟩ ↦ ⟨hs, mem_univ _⟩,
      fun s hs y ↦ h1.mem_Icc hs _, fun s hs y ↦ ?_, hv₀N_loc, fun K hK ↦ ?_⟩
    · refine ⟨h1.differentiableAt_time hs _, (hw₁_cd s hs (q y)).comp y hq_cd.contDiffAt, ?_⟩
      have hiso1_lap : Δ (kppSol (N := 1) f (fun p ↦ v₀ (p 0)) s) (iso1.symm (q y)) =
          deriv (deriv (w₁ s)) (q y) := by
        have hcomp : kppSol (N := 1) f (fun p ↦ v₀ (p 0)) s = w₁ s ∘ iso1 :=
          funext fun p ↦ by simp [w₁]
        rw [hcomp,
          congrFun (laplacian_comp_linearIsometryEquiv_right iso1 (w₁ s)) (iso1.symm (q y))]
        simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply,
          laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_zero]
      have hlap : Δ (fun z ↦ w₁ s (q z)) y = deriv (deriv (w₁ s)) (q y) := by
        change Δ (w₁ s ∘ q) y = _
        rw [(hw₁_cd s hs (q y)).laplacian_comp hq_cd.contDiffAt, hq_grad y, hq_lap y,
          mul_one, mul_zero, add_zero]
      rw [hlap, ← hiso1_lap, ← h1.deriv_eq hs (iso1.symm (q y))]
    · obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin N))
      set R₀ := max R 0 + 1
      let S₂ : Set (Fin n → ℝ) := closedBall 0 R₀
      let box : Set (EuclideanSpace ℝ (Fin N)) := Lrot '' (splitEquiv ⁻¹' (Icc (-R₀) R₀ ×ˢ S₂))
      have hsub : K ⊆ box := fun y hy ↦ by
        have hyR : ‖Lrot.symm y‖ ≤ R₀ := by
          rw [Lrot.symm.norm_map]
          exact ((mem_ball_zero_iff.mp (hKR hy)).le).trans
            ((le_max_left R 0).trans (by linarith))
        refine ⟨Lrot.symm y, ⟨⟨?_, ?_⟩, ?_⟩, Lrot.apply_symm_apply y⟩
        · have h0 : |Lrot.symm y b0| ≤ ‖Lrot.symm y‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Lrot.symm y) b0
          rw [hsplit_fst]; exact (abs_le.mp (h0.trans hyR)).1
        · have h0 : |Lrot.symm y b0| ≤ ‖Lrot.symm y‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Lrot.symm y) b0
          rw [hsplit_fst]; exact (abs_le.mp (h0.trans hyR)).2
        · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ R₀)]
          intro j
          change ‖(Lrot.symm y) (e_fin.symm ((e_fin b0).succAbove j))‖ ≤ R₀
          exact (PiLp.norm_apply_le (Lrot.symm y) _).trans hyR
      let K₁ : Set (EuclideanSpace ℝ (Fin 1)) := iso1 ⁻¹' Icc (-R₀) R₀
      have hK₁ : IsCompact K₁ := iso1.toHomeomorph.isCompact_preimage.mpr isCompact_Icc
      have hiso1_mp : MeasurePreserving iso1 volume volume := iso1.measurePreserving
      refine squeeze_zero' (Filter.Eventually.of_forall fun s ↦ setIntegral_nonneg hK.measurableSet
        fun _ _ ↦ abs_nonneg _) ?_
        (by simpa using (h1.tendsto_setIntegral_abs_sub hK₁).const_mul (volume.real S₂))
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have hpre : Lrot ⁻¹' box = splitEquiv ⁻¹' (Icc (-R₀) R₀ ×ˢ S₂) :=
        Lrot.injective.preimage_image _
      have hint_1d : IntegrableOn (fun r ↦ |w₁ s r - v₀ r|) (Icc (-R₀) R₀) := by
        rw [← hiso1_mp.integrableOn_comp_preimage iso1.toHomeomorph.measurableEmbedding
          (s := Icc (-R₀) R₀)]
        have hK₁_int : IntegrableOn
            (fun p ↦ |kppSol (N := 1) f (fun q ↦ v₀ (q 0)) s p - v₀ (p 0)|) K₁ :=
          (((continuous_eval_time h1.continuousOn hs).continuousOn.integrableOn_compact hK₁).sub
            (h1.locallyIntegrable.integrableOn_isCompact hK₁)).abs
        exact hK₁_int.congr_fun (fun p _ ↦ by
          simp only [Function.comp_apply, w₁, LinearIsometryEquiv.symm_apply_apply]; rfl)
          hK₁.measurableSet
      have hint_prod : IntegrableOn (fun p : ℝ × (Fin n → ℝ) ↦ |w₁ s p.1 - v₀ p.1|)
          (Icc (-R₀) R₀ ×ˢ S₂) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        have h1_S₂ : IntegrableOn (fun _ : Fin n → ℝ ↦ (1 : ℝ)) S₂ :=
          integrableOn_const (isCompact_closedBall (0 : Fin n → ℝ) R₀).measure_lt_top.ne
        exact (hint_1d.integrable.mul_prod h1_S₂.integrable).congr
          (ae_of_all _ fun p ↦ mul_one _)
      have hint_box : IntegrableOn (fun y ↦ |w₁ s (q y) - v₀ (q y)|) box := by
        rw [← Lrot.measurePreserving.integrableOn_comp_preimage
          Lrot.toHomeomorph.measurableEmbedding, hpre]
        have hcong : EqOn ((fun p : ℝ × (Fin n → ℝ) ↦ |w₁ s p.1 - v₀ p.1|) ∘ splitEquiv)
            ((fun y ↦ |w₁ s (q y) - v₀ (q y)|) ∘ Lrot)
            (splitEquiv ⁻¹' (Icc (-R₀) R₀ ×ˢ S₂)) := fun z _ ↦ by simp [hLrot_0, hsplit_fst]
        exact ((hsplit_mp.integrableOn_comp_preimage splitEquiv.measurableEmbedding).mpr
          hint_prod).congr_fun hcong
          (splitEquiv.measurableSet_preimage.mpr (measurableSet_Icc.prod measurableSet_closedBall))
      have hbox_eq : (∫ y in box, |w₁ s (q y) - v₀ (q y)|) =
          volume.real S₂ * ∫ p in K₁, |kppSol (N := 1) f (fun q ↦ v₀ (q 0)) s p - v₀ (p 0)| := by
        have h1d : (∫ r in Icc (-R₀) R₀, |w₁ s r - v₀ r|) =
            ∫ p in K₁, |kppSol (N := 1) f (fun q ↦ v₀ (q 0)) s p - v₀ (p 0)| := by
          rw [← hiso1_mp.setIntegral_preimage_emb iso1.toHomeomorph.measurableEmbedding
            (fun r ↦ |w₁ s r - v₀ r|) (Icc (-R₀) R₀)]
          exact setIntegral_congr_fun hK₁.measurableSet fun p _ ↦ by
            simp only [w₁, LinearIsometryEquiv.symm_apply_apply]; rfl
        rw [← Lrot.measurePreserving.setIntegral_preimage_emb Lrot.toHomeomorph.measurableEmbedding
          (fun y ↦ |w₁ s (q y) - v₀ (q y)|) box, hpre]
        have hcong : ∫ z in splitEquiv ⁻¹' (Icc (-R₀) R₀ ×ˢ S₂),
              |w₁ s (q (Lrot z)) - v₀ (q (Lrot z))| =
            ∫ p in Icc (-R₀) R₀ ×ˢ S₂, |w₁ s p.1 - v₀ p.1| := by
          rw [← hsplit_mp.setIntegral_preimage_emb splitEquiv.measurableEmbedding
            (fun p : ℝ × (Fin n → ℝ) ↦ |w₁ s p.1 - v₀ p.1|) (Icc (-R₀) R₀ ×ˢ S₂)]
          exact setIntegral_congr_fun
            (splitEquiv.measurableSet_preimage.mpr
              (measurableSet_Icc.prod measurableSet_closedBall))
            fun z _ ↦ by simp [hLrot_0, hsplit_fst]
        rw [hcong, Measure.volume_eq_prod, mul_comm]
        simpa only [mul_one, setIntegral_const, smul_eq_mul, h1d] using
          setIntegral_prod_mul (μ := volume) (ν := volume) (s := Icc (-R₀) R₀) (t := S₂)
            (fun r ↦ |w₁ s r - v₀ r|) (fun _ : Fin n → ℝ ↦ (1 : ℝ))
      exact (setIntegral_mono_set hint_box (ae_of_all _ fun _ ↦ abs_nonneg _)
        (Eventually.of_forall hsub)).trans_eq hbox_eq
  exact (eq_kppSol_of_isFisherKPPSolution hf hsol ht x).symm

end Symmetries

/-! ### Exponential tail bounds and supergaussian balls -/

section ExponentialTails

variable {N : ℕ} {f : ℝ → ℝ}

/-- **General `proV2` exponential tail bound:** if `0 ≤ u₀ ≤ 1` is measurable and
`y ↦ exp (‖y‖² / 4) * u₀ y` is integrable on `ℝᴺ`, then there exists `A > 0` such that
`kppSol f u₀ t x ≤ A * exp (-√(kppDerivZero f) * ‖x‖ + 2 * kppDerivZero f * t)` for all
`t ≥ 1` and `x ∈ ℝᴺ`. -/
theorem exists_exponential_tail_of_integrableOn_exp_sq (hf : IsFisherKPP f)
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} (hu₀_m : AEStronglyMeasurable u₀ volume)
    (hu₀_I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1)
    (hint : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ Real.exp (‖y‖ ^ 2 / 4) * u₀ y)) :
    ∃ A > 0, ∀ t ≥ 1, ∀ x, kppSol f u₀ t x ≤
      A * Real.exp (-Real.sqrt (kppDerivZero f) * ‖x‖ + 2 * kppDerivZero f * t) := by
  set α := Real.sqrt (kppDerivZero f)
  have hα_nonneg : 0 ≤ α := Real.sqrt_nonneg _
  have hα_sq : α ^ 2 = kppDerivZero f := Real.sq_sqrt hf.derivWithin_pos.le
  set I₀ := ∫ y : EuclideanSpace ℝ (Fin N), Real.exp (‖y‖ ^ 2 / 4) * u₀ y
  set C₁ := Real.exp (kppDerivZero f) * (4 * π) ^ (-(N : ℝ) / 2) * I₀
  have hu1_bd : ∀ x, kppSol f u₀ 1 x ≤ C₁ * Real.exp (-‖x‖ ^ 2 / 8) := fun x ↦ by
    have hlin := kppSol_le_exp_mul_heatKernel_convolution hf hu₀_m hu₀_I one_pos x
    have hconv_le : (heatKernel 1 ⋆ u₀) x ≤
        (4 * π) ^ (-(N : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 8) * I₀ := by
      rw [convolution_def]; simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      have hint_lhs : Integrable fun z ↦ heatKernel 1 z * u₀ (x - z) :=
        convolutionExists_of_integrable_of_ae_norm_le (ContinuousLinearMap.lsmul ℝ ℝ)
          (integrable_heatKernel one_pos) hu₀_m
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hu₀_I y).1]; exact (hu₀_I y).2) x
      have hint_rhs : Integrable fun z : EuclideanSpace ℝ (Fin N) ↦
          (4 * π) ^ (-(N : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 8) *
            (Real.exp (‖x - z‖ ^ 2 / 4) * u₀ (x - z)) :=
        (((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
          (Homeomorph.subLeft x).measurableEmbedding).mpr hint).const_mul _
      refine (integral_mono hint_lhs hint_rhs fun z ↦ ?_).trans_eq ?_
      · rw [heatKernel_apply, finrank_euclideanSpace_fin, mul_one]
        have htri : ‖x‖ ^ 2 / 8 ≤ ‖z‖ ^ 2 / 4 + ‖x - z‖ ^ 2 / 4 := by
          have h1 : ‖x‖ ≤ ‖z‖ + ‖x - z‖ := by simpa using norm_add_le z (x - z)
          nlinarith [sq_nonneg (‖z‖ - ‖x - z‖), norm_nonneg x, norm_nonneg z, norm_nonneg (x - z)]
        have hexp_le : Real.exp (-‖z‖ ^ 2 / 4) ≤
            Real.exp (-‖x‖ ^ 2 / 8) * Real.exp (‖x - z‖ ^ 2 / 4) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        calc (4 * π) ^ (-(N : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * 1)) * u₀ (x - z)
            = (4 * π) ^ (-(N : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 4) * u₀ (x - z) := by
              simp only [mul_one]
          _ ≤ (4 * π) ^ (-(N : ℝ) / 2) * (Real.exp (-‖x‖ ^ 2 / 8) * Real.exp (‖x - z‖ ^ 2 / 4)) *
                u₀ (x - z) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by positivity))
                (hu₀_I _).1
          _ = (4 * π) ^ (-(N : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 8) *
                (Real.exp (‖x - z‖ ^ 2 / 4) * u₀ (x - z)) := by ring
      · rw [integral_const_mul]; congr 1
        exact (Measure.measurePreserving_sub_left volume x).integral_comp
          (Homeomorph.subLeft x).measurableEmbedding (fun y ↦ Real.exp (‖y‖ ^ 2 / 4) * u₀ y)
    refine hlin.trans <| (mul_le_mul_of_nonneg_left hconv_le (Real.exp_pos _).le).trans_eq ?_
    simp only [mul_one, C₁]; ring
  set A := max C₁ 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨A, hA, fun t ht x ↦ ?_⟩
  have hu := isFisherKPPSolution_kppSol hf hu₀_m hu₀_I
  by_cases hx0 : x = 0
  · subst hx0; rw [norm_zero, mul_zero, zero_add]
    have hle1 : kppSol f u₀ t 0 ≤ 1 := (hu.mem_Icc (lt_of_lt_of_le zero_lt_one ht) 0).2
    have hA1 : 1 ≤ A * Real.exp (2 * kppDerivZero f * t) := by
      have h1 : 1 ≤ A := le_max_right _ _
      have h3 : 1 ≤ Real.exp (2 * kppDerivZero f * t) :=
        Real.one_le_exp (mul_nonneg (mul_nonneg two_pos.le hf.derivWithin_pos.le)
          (zero_le_one.trans ht))
      nlinarith
    exact hle1.trans hA1
  · set ξ : EuclideanSpace ℝ (Fin N) := ‖x‖⁻¹ • x
    have hξ : ‖ξ‖ = 1 := norm_smul_inv_norm hx0
    set W : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun s y ↦
      A * Real.exp (-α * ⟪y, ξ⟫_ℝ + 2 * kppDerivZero f * (1 + s))
    have hW_cont : ContinuousOn (Function.uncurry W) (Icc (0 : ℝ) (t - 1) ×ˢ univ) := by
      have hcont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
          A * Real.exp (-α * ⟪p.2, ξ⟫_ℝ + 2 * kppDerivZero f * (1 + p.1)) := by fun_prop
      exact hcont.continuousOn
    have hW_cd : ∀ ⦃s⦄, s ∈ Ioo 0 (t - 1) → ∀ y, ContDiffAt ℝ 2 (W s) y := fun s _ y ↦ by
      have hcd : ContDiffAt ℝ 2 (fun z ↦ (A * Real.exp (2 * kppDerivZero f * (1 + s))) *
          Real.exp (-α * ⟪ξ, z⟫_ℝ)) y :=
        contDiffAt_const.mul ((contDiff_exp_inner (-α) ξ).contDiffAt.of_le (by simp))
      exact hcd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
        simp only [W, real_inner_comm, Real.exp_add]; ring)
    have hW_lap : ∀ s y, Δ (W s) y = kppDerivZero f * W s y := fun s y ↦ by
      have heq : W s = (A * Real.exp (2 * kppDerivZero f * (1 + s))) •
          fun w ↦ Real.exp (-α * ⟪ξ, w⟫_ℝ) := funext fun z ↦ by
        simp only [W, Pi.smul_apply, smul_eq_mul, real_inner_comm, Real.exp_add]; ring
      rw [heq]
      have hcd : ContDiffAt ℝ 2 (fun w ↦ Real.exp (-α * ⟪ξ, w⟫_ℝ)) y :=
        (contDiff_exp_inner (-α) ξ).contDiffAt.of_le (by simp)
      rw [laplacian_smul (A * Real.exp (2 * kppDerivZero f * (1 + s))) hcd,
        laplacian_exp_inner, hξ, one_pow, mul_one, neg_sq, hα_sq]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hW_deriv : ∀ s y, HasDerivAt (fun r ↦ W r y) (2 * kppDerivZero f * W s y) s := fun s y ↦ by
      have heq : (fun r ↦ W r y) = fun r ↦
          (A * Real.exp (-α * ⟪y, ξ⟫_ℝ + 2 * kppDerivZero f)) *
            Real.exp (2 * kppDerivZero f * r) := funext fun r ↦ by
        simp only [W, mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [heq]
      have hd := ((hasDerivAt_id s).const_mul (2 * kppDerivZero f)).exp.const_mul
        (A * Real.exp (-α * ⟪y, ξ⟫_ℝ + 2 * kppDerivZero f))
      refine hd.congr_deriv ?_
      simp only [W, id_eq]
      calc A * Real.exp (-α * ⟪y, ξ⟫_ℝ + 2 * kppDerivZero f) *
            (Real.exp (2 * kppDerivZero f * s) * (2 * kppDerivZero f * 1))
          = 2 * kppDerivZero f * (A * (Real.exp (-α * ⟪y, ξ⟫_ℝ + 2 * kppDerivZero f) *
              Real.exp (2 * kppDerivZero f * s))) := by ring
        _ = 2 * kppDerivZero f *
              (A * Real.exp (-α * ⟪y, ξ⟫_ℝ + 2 * kppDerivZero f * (1 + s))) := by
            rw [← Real.exp_add]; congr 3; ring
    have hW_nonneg : ∀ s y, 0 ≤ W s y := fun s y ↦ mul_nonneg hA.le (Real.exp_pos _).le
    have hinit : ∀ y, kppSol f u₀ (0 + 1) y ≤ W 0 y := fun y ↦ by
      rw [zero_add]
      have h1 : kppSol f u₀ 1 y ≤ C₁ * Real.exp (-‖y‖ ^ 2 / 8) := hu1_bd y
      have hsq : -‖y‖ ^ 2 / 8 ≤ -α * ⟪y, ξ⟫_ℝ + 2 * kppDerivZero f := by
        have hcs : |⟪y, ξ⟫_ℝ| ≤ ‖y‖ := by
          simpa [hξ, mul_one] using abs_real_inner_le_norm y ξ
        nlinarith [sq_nonneg (‖y‖ - 4 * α), hα_sq, hα_nonneg, abs_le.mp hcs]
      calc kppSol f u₀ 1 y
          ≤ max C₁ 1 * Real.exp (-α * ⟪y, ξ⟫_ℝ + 2 * kppDerivZero f) :=
            h1.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hsq)
              (Real.exp_pos _).le (le_max_right _ _ |>.trans' zero_le_one))
        _ = W 0 y := by simp [W, A]
    have hu_shift_cont : ContinuousOn (Function.uncurry fun s y ↦ kppSol f u₀ (s + 1) y)
        (Icc (0 : ℝ) (t - 1) ×ˢ univ) :=
      hu.continuousOn.comp
        ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
        fun ⟨s, _⟩ ⟨hs, _⟩ ↦ ⟨show (0 : ℝ) < s + 1 by dsimp only at hs; linarith [hs.1], mem_univ _⟩
    have hcmp := le_of_classical_subsol_le_supersol_Icc hf hu_shift_cont hW_cont
      ⟨1, by rintro _ ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩; simp only [Function.uncurry_apply_pair, Pi.sub_apply]
             linarith [(hu.mem_Icc (by linarith [hs.1] : 0 < s + 1) y).2, hW_nonneg s y]⟩
      (fun s hs y ↦ hu.contDiffAt_space (by linarith [hs.1]) y) hW_cd
      (fun s hs y ↦ ((hu.differentiableAt_time (by linarith [hs.1]) y).hasDerivAt.comp_add_const
        s 1).differentiableAt)
      (fun s _ y ↦ (hW_deriv s y).differentiableAt)
      (fun s hs y ↦ by
        have hs1 : 0 < s + 1 := by linarith [hs.1]
        rw [((hu.differentiableAt_time hs1 y).hasDerivAt.comp_add_const s 1).deriv]
        exact (hu.deriv_eq hs1 y).le)
      (fun s _ y ↦ by
        rw [(hW_deriv s y).deriv, hW_lap s y]
        linarith [hf.kppExt_le_mul_derivZero (hW_nonneg s y)])
      hinit
    have hfin := hcmp (t := t - 1) ⟨sub_nonneg.mpr ht, le_rfl⟩ x
    have hξx : ⟪x, ξ⟫_ℝ = ‖x‖ := by
      simp only [ξ, real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [inv_mul_eq_div, sq, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hx0)]
    simpa [W, sub_add_cancel, hξx] using hfin

/-- The union of exponentially thin balls around integer lattice points,
`⋃ k : Fin N → ℤ, closedBall k (exp (-‖k‖²))`. -/
def supergaussianBalls (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  ⋃ k : Fin N → ℤ, closedBall (WithLp.toLp 2 (fun i ↦ (k i : ℝ)))
    (Real.exp (-∑ i, ((k i : ℝ) ^ 2)))

/-- `supergaussianBalls N` is a measurable subset of `ℝᴺ`. -/
theorem measurableSet_supergaussianBalls (N : ℕ) : MeasurableSet (supergaussianBalls N) :=
  MeasurableSet.iUnion fun _ ↦ measurableSet_closedBall

/-- The Gaussian-weighted indicator `y ↦ exp (‖y‖² / 4) * 1_{supergaussianBalls N}(y)` is
integrable on `ℝᴺ`. -/
theorem integrable_exp_norm_sq_div_four_supergaussianBalls (N : ℕ) :
    Integrable fun y : EuclideanSpace ℝ (Fin N) ↦
      Real.exp (‖y‖ ^ 2 / 4) * (supergaussianBalls N).indicator (fun _ ↦ (1 : ℝ)) y := by
  set S := supergaussianBalls N
  have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin N) ↦
      Real.exp (‖y‖ ^ 2 / 4) * S.indicator (fun _ ↦ (1 : ℝ)) y) volume :=
    ((Real.continuous_exp.comp ((continuous_norm.pow 2).div_const 4)).aestronglyMeasurable).mul
      (aestronglyMeasurable_const.indicator (measurableSet_supergaussianBalls N))
  rw [← integrableOn_univ]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Measure.integrableOn_of_bounded (M := Real.exp 0)
      (by simp : volume (univ : Set (EuclideanSpace ℝ (Fin 0))) ≠ ⊤) hmeas
      (ae_of_all _ fun y ↦ by
        have hy : y = 0 := Subsingleton.elim y 0
        subst hy; by_cases h : (0 : EuclideanSpace ℝ (Fin 0)) ∈ S <;> simp [h])
  · have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have hlint : ∫⁻ y : EuclideanSpace ℝ (Fin N),
        ENNReal.ofReal ‖Real.exp (‖y‖ ^ 2 / 4) * S.indicator (fun _ ↦ (1 : ℝ)) y‖ < ⊤ := by
      let B : (Fin N → ℤ) → Set (EuclideanSpace ℝ (Fin N)) := fun k ↦
        closedBall (WithLp.toLp 2 fun i ↦ (k i : ℝ)) (Real.exp (-∑ i, (k i : ℝ) ^ 2))
      have hterm : ∀ k : Fin N → ℤ,
          ∫⁻ y in B k, ENNReal.ofReal (Real.exp (‖y‖ ^ 2 / 4)) ≤
            ENNReal.ofReal (Real.exp 1 *
              (√π ^ N / Gamma ((N : ℝ) / 2 + 1)) * ∏ i : Fin N, Real.exp (-(k i : ℝ) ^ 2 / 2)) := by
        intro k
        let center : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ (k i : ℝ)
        let r := Real.exp (-∑ i, (k i : ℝ) ^ 2)
        have hcnorm : ‖center‖ ^ 2 = ∑ i, (k i : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [center]
        have hr_le : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        have hbd : ∀ y ∈ B k, Real.exp (‖y‖ ^ 2 / 4) ≤ Real.exp 1 * Real.exp (‖center‖ ^ 2 / 2) :=
          fun y hy ↦ by
            have hy' : ‖y - center‖ ≤ 1 := (mem_closedBall.mp hy).trans hr_le
            have hny : ‖y‖ ≤ ‖center‖ + 1 := by
              simpa [add_comm] using (norm_add_le (y - center) center).trans (add_le_add hy' le_rfl)
            have hsq : ‖y‖ ^ 2 / 4 ≤ 1 + ‖center‖ ^ 2 / 2 := by
              nlinarith [norm_nonneg y, norm_nonneg center, sq_nonneg (‖center‖ - 1)]
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hsq
        refine (setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun y hy ↦
          ENNReal.ofReal_le_ofReal (hbd y hy))).trans ?_
        rw [setLIntegral_const, EuclideanSpace.volume_closedBall, Fintype.card_fin]
        have hpow : ENNReal.ofReal r ^ N = ENNReal.ofReal (r ^ N) :=
          (ENNReal.ofReal_pow (Real.exp_pos _).le N).symm
        rw [hpow, ← ENNReal.ofReal_mul (pow_nonneg (Real.exp_pos _).le N),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hrN : r ^ N ≤ Real.exp (-∑ i, (k i : ℝ) ^ 2) := by
          calc r ^ N ≤ r ^ 1 := pow_le_pow_of_le_one (Real.exp_pos _).le hr_le hN
            _ = Real.exp (-∑ i, (k i : ℝ) ^ 2) := pow_one r
        have hexp_prod : Real.exp (‖center‖ ^ 2 / 2) * Real.exp (-∑ i, (k i : ℝ) ^ 2) =
            ∏ i : Fin N, Real.exp (-(k i : ℝ) ^ 2 / 2) := by
          rw [hcnorm, ← Real.exp_add, ← Real.exp_sum]
          congr 1; simp only [Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        calc Real.exp 1 * Real.exp (‖center‖ ^ 2 / 2) *
              (r ^ N * (√π ^ N / Gamma ((N : ℝ) / 2 + 1)))
            ≤ Real.exp 1 * Real.exp (‖center‖ ^ 2 / 2) *
                (Real.exp (-∑ i, (k i : ℝ) ^ 2) * (√π ^ N / Gamma ((N : ℝ) / 2 + 1))) := by gcongr
          _ = Real.exp 1 * (√π ^ N / Gamma ((N : ℝ) / 2 + 1)) *
                ∏ i : Fin N, Real.exp (-(k i : ℝ) ^ 2 / 2) := by rw [← hexp_prod]; ring
      have hsum_1d : Summable fun m : ℤ ↦ Real.exp (-(m : ℝ) ^ 2 / 2) := by
        have h_nat : Summable fun n : ℕ ↦ Real.exp (-(n : ℝ) ^ 2 / 2) := by
          have h := Real.summable_exp_nat_mul_of_ge (c := (-1 / 2 : ℝ)) (by norm_num)
            (f := fun n : ℕ ↦ (n : ℝ) ^ 2) fun n ↦ by
              rcases n with _ | n
              · simp
              · have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
                nlinarith
          exact h.congr fun n ↦ by ring_nf
        exact summable_int_iff_summable_nat_and_neg.mpr ⟨h_nat, by simpa using h_nat⟩
      have hsum_prod : Summable fun k : Fin N → ℤ ↦
          Real.exp 1 * (√π ^ N / Gamma ((N : ℝ) / 2 + 1)) *
            ∏ i : Fin N, Real.exp (-(k i : ℝ) ^ 2 / 2) :=
        (summable_fin_prod (fun _ ↦ (Real.exp_pos _).le) hsum_1d N).mul_left _
      have hsum_enn : ∑' k : Fin N → ℤ, ∫⁻ y in B k, ENNReal.ofReal (Real.exp (‖y‖ ^ 2 / 4)) < ⊤ :=
        (tsum_le_tsum (Pi.le_def.mpr hterm)).trans_lt <| by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_prod]
          exact ENNReal.ofReal_lt_top
      refine lt_of_le_of_lt ?_ hsum_enn
      calc ∫⁻ y : EuclideanSpace ℝ (Fin N),
            ENNReal.ofReal ‖Real.exp (‖y‖ ^ 2 / 4) * S.indicator (fun _ ↦ (1 : ℝ)) y‖
          = ∫⁻ y in S, ENNReal.ofReal (Real.exp (‖y‖ ^ 2 / 4)) := by
            rw [← lintegral_indicator (measurableSet_supergaussianBalls N)]
            refine lintegral_congr fun y ↦ ?_
            by_cases hy : y ∈ S <;> simp [S, hy, Real.norm_of_nonneg (Real.exp_pos _).le]
        _ ≤ ∑' k : Fin N → ℤ, ∫⁻ y in B k, ENNReal.ofReal (Real.exp (‖y‖ ^ 2 / 4)) :=
            lintegral_iUnion_le _ _
    have hnn : ∀ y, 0 ≤ Real.exp (‖y‖ ^ 2 / 4) * S.indicator (fun _ ↦ (1 : ℝ)) y := fun y ↦
      mul_nonneg (Real.exp_pos _).le (by by_cases hy : y ∈ S <;> simp [hy])
    exact integrableOn_univ.mpr ⟨hmeas, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).mpr <| by
      refine lt_of_eq_of_lt ?_ hlint
      exact lintegral_congr fun y ↦ by rw [Real.norm_of_nonneg (hnn y)]⟩

/-- **`proV2` supergaussian balls exponential tail bound:** the solution starting from
`(supergaussianBalls N).indicator 1` satisfies
`kppSol f u₀ t x ≤ A * exp (-√(kppDerivZero f) * ‖x‖ + 2 * kppDerivZero f * t)` for `t ≥ 1`. -/
theorem exists_exponential_tail_of_supergaussian_balls (hf : IsFisherKPP f) :
    ∃ A > 0, ∀ t ≥ 1, ∀ x : EuclideanSpace ℝ (Fin N),
      kppSol f ((supergaussianBalls N).indicator fun _ ↦ (1 : ℝ)) t x ≤
        A * Real.exp (-Real.sqrt (kppDerivZero f) * ‖x‖ + 2 * kppDerivZero f * t) :=
  exists_exponential_tail_of_integrableOn_exp_sq hf
    (aestronglyMeasurable_const.indicator (measurableSet_supergaussianBalls N))
    (fun x ↦ by by_cases h : x ∈ supergaussianBalls N <;> simp [h])
    (integrable_exp_norm_sq_div_four_supergaussianBalls N)

end ExponentialTails

/-! ### Concrete Cauchy problem witnesses -/

section Witnesses

variable {N : ℕ}

/-- The identically zero function solves the Fisher--KPP Cauchy problem with initial datum `0`. -/
theorem isFisherKPPSolution_zero {f : ℝ → ℝ} (hf : IsFisherKPP f) :
    IsFisherKPPSolution f (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ)) (fun _ _ ↦ 0) :=
  (isFisherKPPSolution_iff _ _ _).mpr
    ⟨continuousOn_const, fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ _ ↦
      ⟨differentiableAt_const _, contDiffAt_const, by simp [hf.map_zero]⟩,
      locallyIntegrable_const 0, fun K _ ↦ by simp⟩

/-- The Fisher--KPP solution emerging from the zero initial datum vanishes identically. -/
theorem kppSol_const_zero {f : ℝ → ℝ} (hf : IsFisherKPP f) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    kppSol f (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ)) t x = 0 := by
  by_cases ht : 0 < t
  · exact (eq_kppSol_of_isFisherKPPSolution hf (isFisherKPPSolution_zero hf) ht x).symm
  · exact kppSol_of_nonpos f _ (le_of_not_gt ht) x

/-- The identically one function solves the Fisher--KPP Cauchy problem with initial datum `1`. -/
theorem isFisherKPPSolution_one {f : ℝ → ℝ} (hf : IsFisherKPP f) :
    IsFisherKPPSolution f (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) (fun _ _ ↦ 1) :=
  (isFisherKPPSolution_iff _ _ _).mpr
    ⟨continuousOn_const, fun _ _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ _ ↦
      ⟨differentiableAt_const _, contDiffAt_const, by simp [hf.map_one]⟩,
      locallyIntegrable_const 1, fun K _ ↦ by simp⟩

/-- The Fisher--KPP solution emerging from the constant `1` initial datum equals `1` identically. -/
theorem kppSol_const_one {f : ℝ → ℝ} (hf : IsFisherKPP f) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    kppSol f (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) t x = 1 := by
  by_cases ht : 0 < t
  · exact (eq_kppSol_of_isFisherKPPSolution hf (isFisherKPPSolution_one hf) ht x).symm
  · exact kppSol_of_nonpos f _ (le_of_not_gt ht) x

/-- Concrete logistic Fisher--KPP solution emerging from `Metric.ball 0 1` is strictly positive
and bounded in `[0, 1]` at all positive times. -/
theorem kppSol_logistic_ball_pos {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin N)) :
    0 < kppSol (fun s ↦ s * (1 - s)) ((ball (0 : EuclideanSpace ℝ (Fin N)) 1).indicator
      fun _ ↦ (1 : ℝ)) t x ∧
    kppSol (fun s ↦ s * (1 - s)) ((ball (0 : EuclideanSpace ℝ (Fin N)) 1).indicator
      fun _ ↦ (1 : ℝ)) t x ≤ 1 := by
  have hm : AEStronglyMeasurable ((ball (0 : EuclideanSpace ℝ (Fin N)) 1).indicator
      fun _ ↦ (1 : ℝ)) volume := aestronglyMeasurable_const.indicator measurableSet_ball
  have hI : ∀ y, ((ball (0 : EuclideanSpace ℝ (Fin N)) 1).indicator fun _ ↦ (1 : ℝ)) y ∈
      Icc (0 : ℝ) 1 := fun y ↦ by by_cases hy : y ∈ ball 0 1 <;> simp [hy]
  refine ⟨kppSol_strict_pos_of_pos_on_ball isFisherKPP_logistic hm hI (x₀ := 0)
      zero_lt_one zero_lt_one ?_ ht x,
    (kppSol_mem_Icc isFisherKPP_logistic hm hI t x).2⟩
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  simp [hy]

end Witnesses

end PDE

end TauCeti

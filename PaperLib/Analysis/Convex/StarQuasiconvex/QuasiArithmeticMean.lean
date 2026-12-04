/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.StarQuasiconvex.DiniMeanValue
public import PaperLib.Analysis.Convex.StarQuasiconvex.Separable

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Weighted Quasi-Arithmetic Means and Strong Star Quasiconvexity

This module develops the theory of weighted quasi-arithmetic means
`M_f(x) = f⁻¹(∑ i, w i * f (x i))` on `ℓ²`-product sets `piLpProdSet X ⊆ EuclideanSpace ℝ ι` and
establishes their quantitative strong star quasiconvexity moduli, exact `γ = 0` characterizations,
and two-dimensional geometric-mean benchmarks and boundary sharpness counterexamples:

1. **Setwise generator inverse and weighted quasi-arithmetic mean**: `PaperLib.Convex.genInv` and
   `PaperLib.Convex.weightedQuasiArithMean`, interval convexity and openness preservation under
   continuous strictly monotone/antitone generators, strict monotonicity/antitonicity and
   continuity of `genInv` on `f '' I`, invariance under generator negation `-f`, convex-combination
   closure in `f '' I`, and componentwise `IsMinOn`/`IsMaxOn` characterizations.
2. **Quantitative strong star quasiconvexity**: explicit lower-right Dini lower-bound and `sInf`
   forms for both strictly increasing (`StrictMonoOn f I`) and strictly decreasing
   (`StrictAntiOn f I`) generators with modulus `μ * inf' univ _ (fun i ↦ w i * γ i)`, together
   with `IsOpen I` specializations replacing `PaperLib.Real.lowerRightDiniWithin` by
   `Real.lowerRightDini` and an absolute-derivative bound for differentiable inverses in the
   decreasing case.
3. **Characterization at `γ = 0`**: for strictly positive weights summing to `1`, `0`-strong star
   quasiconvexity of `weightedQuasiArithMean I f w` on `piLpProdSet X` about `x₀` is equivalent to
   componentwise `0`-strong star quasiconvexity (when `StrictMonoOn f I`) or `0`-strong star
   quasiconcavity (when `StrictAntiOn f I`) of `f` on `X i` about `x₀ i`, and equivalently to
   `IsMinOn (fun t : ℝ ↦ t) (X i) (x₀ i)` for every `i`.
4. **Geometric mean on boxes and boundary sharpness**: on `[T₁, T₂]² ⊆ EuclideanSpace ℝ (Fin 2)`,
   for `0 < T₁ < T₂` the logarithmic representation yields `(T₁ / (T₂ * (T₂ - T₁)))`-strong star
   quasiconvexity of `x ↦ Real.sqrt (x 0 * x 1)` about `(T₁, T₁)`; at the boundary `T₁ = 0 < T₂`
   the geometric mean remains `0`-strongly star quasiconvex about `0` while failing positive
   modulus `γ' > 0` and admitting no strictly monotone or strictly antitone weighted
   quasi-arithmetic mean representation on `[0, T₂]²`; and for all `0 ≤ T₁ < T₂` it fails
   `QuasiconvexOn` on `[T₁, T₂]²`.

## Main definitions

* `PaperLib.Convex.genInv`, `PaperLib.Convex.weightedQuasiArithMean`.

## Main results

* `PaperLib.Convex.strictMonoOn_genInv`, `PaperLib.Convex.strictAntiOn_genInv`,
  `PaperLib.Convex.continuousOn_genInv_of_strictMonoOn`,
  `PaperLib.Convex.continuousOn_genInv_of_strictAntiOn`,
  `PaperLib.Convex.weightedQuasiArithMean_neg`,
  `PaperLib.Convex.isMinOn_weightedQuasiArithMean_iff_of_strictMonoOn`,
  `PaperLib.Convex.isMinOn_weightedQuasiArithMean_iff_of_strictAntiOn`.
* `PaperLib.Convex.strongStarQuasiconvexOn_weightedQuasiArithMean_of_strictMonoOn`,
  `PaperLib.Convex.strongStarQuasiconvexOn_weightedQuasiArithMean_sInf_of_strictMonoOn`,
  `PaperLib.Convex.strongStarQuasiconvexOn_weightedQuasiArithMean_isOpen_of_strictMonoOn`,
  `PaperLib.Convex.strongStarQuasiconvexOn_weightedQuasiArithMean_sInf_isOpen_of_strictMonoOn`,
  `PaperLib.Convex.strongStarQuasiconvexOn_weightedQuasiArithMean_of_strictAntiOn`,
  `PaperLib.Convex.strongStarQuasiconvexOn_weightedQuasiArithMean_sInf_of_strictAntiOn`,
  `PaperLib.Convex.strongStarQuasiconvexOn_weightedQuasiArithMean_isOpen_of_strictAntiOn`,
  `PaperLib.Convex.strongStarQuasiconvexOn_weightedQuasiArithMean_sInf_isOpen_of_strictAntiOn`.
* `PaperLib.Convex.strongStarQuasiconvexOn_zero_weightedQuasiArithMean_iff_of_strictMonoOn`,
  `PaperLib.Convex.strongStarQuasiconvexOn_zero_weightedQuasiArithMean_iff_id_of_strictMonoOn`,
  `PaperLib.Convex.strongStarQuasiconvexOn_zero_weightedQuasiArithMean_iff_of_strictAntiOn`,
  `PaperLib.Convex.strongStarQuasiconvexOn_zero_weightedQuasiArithMean_iff_id_of_strictAntiOn`.
* `PaperLib.Convex.strongStarQuasiconvexOn_log_Icc`,
  `PaperLib.Convex.weightedQuasiArithMean_log_eq_sqrt_mul`,
  `PaperLib.Convex.strongStarQuasiconvexOn_sqrt_mul_Icc`,
  `PaperLib.Convex.strongStarQuasiconvexOn_zero_sqrt_mul_Icc`,
  `PaperLib.Convex.not_strongStarQuasiconvexOn_sqrt_mul_Icc_of_pos`,
  `PaperLib.Convex.strongStarQuasiconvexOn_zero_sqrt_mul_Icc_and_not_pos`,
  `PaperLib.Convex.not_quasiconvexOn_sqrt_mul_Icc`,
  `PaperLib.Convex.not_exists_weightedQuasiArithMean_eq_sqrt_mul`.

## References

* P. S. Bullen, D. S. Mitrinović, and P. M. Vasić, *Means and Their Inequalities*, Springer
  Netherlands, 1988, DOI: `10.1007/978-94-017-2226-1`.
* J. Aczél and J. Dhombres, *Functional Equations in Several Variables*, Cambridge University Press,
  1989, DOI: `10.1017/cbo9781139086578`.
* J. Matkowski, *Invariant and complementary quasi-arithmetic means*, Aequationes Mathematicae
  57(1) (1999), 87–107, DOI: `10.1007/s000100050072`.
* J.-L. Marichal, *On an axiomatization of the quasi-arithmetic mean values without the symmetry
  axiom*, Aequationes Mathematicae 59(1) (2000), 74–83, DOI: `10.1007/pl00000129`.
* S. Abramovich, M. Klaričić Bakula, M. Matić, and J. Pečarić, *A variant of Jensen–Steffensen's
  inequality and quasi-arithmetic means*, Journal of Mathematical Analysis and Applications 307(1)
  (2005), 370–386, DOI: `10.1016/j.jmaa.2004.10.027`.
* J. Jarczyk, *Invariance of weighted quasi-arithmetic means with continuous generators*,
  Publicationes Mathematicae Debrecen 71(3–4) (2007), 279–294, DOI: `10.5486/pmd.2007.3625`.
* T.-H. Zhao, B.-C. Zhou, M.-K. Wang, and Y.-M. Chu, *On approximating the quasi-arithmetic mean*,
  Journal of Inequalities and Applications 2019(1), DOI: `10.1186/s13660-019-1991-0`.
-/

public section

open Filter Set
open scoped Pointwise Topology

namespace PaperLib.Convex

/-! ### 1. Generator inverse and weighted quasi-arithmetic mean -/

section GenInv

/-- Setwise inverse `f⁻¹` of a real generator `f : ℝ → ℝ` on a domain `I : Set ℝ`, defined via
`Function.invFunOn f I`. -/
@[expose] noncomputable def genInv (I : Set ℝ) (f : ℝ → ℝ) : ℝ → ℝ := Function.invFunOn f I

/-- Definitional equality for `PaperLib.Convex.genInv`. -/
lemma genInv_def (I : Set ℝ) (f : ℝ → ℝ) : genInv I f = Function.invFunOn f I := rfl

@[simp] theorem genInv_apply_self {I : Set ℝ} {f : ℝ → ℝ} {x : ℝ} (hf : InjOn f I) (hx : x ∈ I) :
    genInv I f (f x) = x := hf.leftInvOn_invFunOn hx

theorem apply_genInv_self {I : Set ℝ} {f : ℝ → ℝ} {y : ℝ} (hy : y ∈ f '' I) :
    f (genInv I f y) = y := Function.invFunOn_eq hy

/-- `genInv I f` maps the image `f '' I` back into `I`. -/
theorem mapsTo_genInv (I : Set ℝ) (f : ℝ → ℝ) : MapsTo (genInv I f) (f '' I) I :=
  (surjOn_image f I).mapsTo_invFunOn

/-- The image of a convex subset `I ⊆ ℝ` under a function continuous on `I` is convex. -/
theorem convex_image_of_continuousOn {I : Set ℝ} {f : ℝ → ℝ} (hI : Convex ℝ I)
    (hf : ContinuousOn f I) : Convex ℝ (f '' I) := (hI.isPreconnected.image f hf).convex

/-- If `I ⊆ ℝ` is open and convex and `f` is continuous and strictly monotone on `I`, then `f '' I`
is open. -/
theorem isOpen_image_of_strictMonoOn {I : Set ℝ} {f : ℝ → ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hf_cont : ContinuousOn f I) (hf_mono : StrictMonoOn f I) :
    IsOpen (f '' I) := by
  have hJ_conv : Convex ℝ (f '' I) := convex_image_of_continuousOn hI_conv hf_cont
  rw [Metric.isOpen_iff]; rintro _ ⟨x₀, hx₀, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI_open x₀ hx₀
  rw [Real.ball_eq_Ioo] at hball
  have hx₁ : x₀ - δ / 2 ∈ I := hball ⟨by linarith, by linarith⟩
  have hx₂ : x₀ + δ / 2 ∈ I := hball ⟨by linarith, by linarith⟩
  have hlt₁ : f (x₀ - δ / 2) < f x₀ := hf_mono hx₁ hx₀ (by linarith)
  have hlt₂ : f x₀ < f (x₀ + δ / 2) := hf_mono hx₀ hx₂ (by linarith)
  refine ⟨min (f x₀ - f (x₀ - δ / 2)) (f (x₀ + δ / 2) - f x₀), lt_min (sub_pos.mpr hlt₁)
    (sub_pos.mpr hlt₂), fun y hy ↦ ?_⟩
  rw [Real.ball_eq_Ioo] at hy
  have hlo : f (x₀ - δ / 2) ≤ y := by
    linarith [hy.1, min_le_left (f x₀ - f (x₀ - δ / 2)) (f (x₀ + δ / 2) - f x₀)]
  have hhi : y ≤ f (x₀ + δ / 2) := by
    linarith [hy.2, min_le_right (f x₀ - f (x₀ - δ / 2)) (f (x₀ + δ / 2) - f x₀)]
  exact hJ_conv.ordConnected.out (mem_image_of_mem f hx₁) (mem_image_of_mem f hx₂) ⟨hlo, hhi⟩

private lemma image_neg_fun (I : Set ℝ) (f : ℝ → ℝ) : (-f) '' I = -(f '' I) := by
  ext y; simp only [mem_image, Pi.neg_apply, Set.mem_neg]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by linarith⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by linarith⟩⟩

/-- If `I ⊆ ℝ` is open and convex and `f` is continuous and strictly antitone on `I`, then `f '' I`
is open. -/
theorem isOpen_image_of_strictAntiOn {I : Set ℝ} {f : ℝ → ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hf_cont : ContinuousOn f I) (hf_anti : StrictAntiOn f I) :
    IsOpen (f '' I) := by
  have hop := isOpen_image_of_strictMonoOn hI_open hI_conv hf_cont.neg
    (show StrictMonoOn (-f) I from hf_anti.neg)
  rw [image_neg_fun] at hop
  have hpre : (fun y : ℝ ↦ -y) ⁻¹' (-(f '' I)) = f '' I := by ext y; simp
  exact hpre ▸ hop.preimage continuous_neg

/-- If `f` is strictly monotone on `I`, then `genInv I f` is strictly monotone on `f '' I`. -/
theorem strictMonoOn_genInv {I : Set ℝ} {f : ℝ → ℝ} (hf : StrictMonoOn f I) :
    StrictMonoOn (genInv I f) (f '' I) := by
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hlt
  rw [genInv_apply_self hf.injOn hx₁, genInv_apply_self hf.injOn hx₂]
  exact (hf.lt_iff_lt hx₁ hx₂).mp hlt

/-- If `f` is strictly antitone on `I`, then `genInv I f` is strictly antitone on `f '' I`. -/
theorem strictAntiOn_genInv {I : Set ℝ} {f : ℝ → ℝ} (hf : StrictAntiOn f I) :
    StrictAntiOn (genInv I f) (f '' I) := by
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hlt
  rw [genInv_apply_self hf.injOn hx₁, genInv_apply_self hf.injOn hx₂]
  exact (hf.lt_iff_gt hx₁ hx₂).mp hlt

/-- On any convex domain `I ⊆ ℝ`, if `f` is strictly monotone on `I`, then `genInv I f` is
continuous on `f '' I`. -/
theorem continuousOn_genInv_of_strictMonoOn {I : Set ℝ} {f : ℝ → ℝ} (hI : Convex ℝ I)
    (hf : StrictMonoOn f I) : ContinuousOn (genInv I f) (f '' I) := by
  have : OrdConnected I := hI.ordConnected
  let g : ↥(f '' I) → ↥I := fun y ↦ ⟨genInv I f y.1, mapsTo_genInv I f y.2⟩
  rw [continuousOn_iff_continuous_domRestrict]; change Continuous (Subtype.val ∘ g)
  refine continuous_subtype_val.comp ?_
  rw [(inferInstance : OrderTopology ↥I).topology_eq_generate_intervals,
    continuous_generateFrom_iff]
  rintro s ⟨a, rfl | rfl⟩
  · have hpre : g ⁻¹' Set.Ioi a = (Subtype.val : ↥(f '' I) → ℝ) ⁻¹' Set.Ioi (f a.1) := by
      ext ⟨y, hy⟩; simp only [mem_preimage, mem_Ioi]; change (a : ℝ) < genInv I f y ↔ f a.1 < y
      rw [← hf.lt_iff_lt a.2 (mapsTo_genInv I f hy), apply_genInv_self hy]
    rw [hpre]; exact isOpen_Ioi.preimage continuous_subtype_val
  · have hpre : g ⁻¹' Set.Iio a = (Subtype.val : ↥(f '' I) → ℝ) ⁻¹' Set.Iio (f a.1) := by
      ext ⟨y, hy⟩; simp only [mem_preimage, mem_Iio]; change genInv I f y < (a : ℝ) ↔ y < f a.1
      rw [← hf.lt_iff_lt (mapsTo_genInv I f hy) a.2, apply_genInv_self hy]
    rw [hpre]; exact isOpen_Iio.preimage continuous_subtype_val

/-- Negating the generator reflects the argument: `genInv I (-f) y = genInv I f (-y)`. -/
theorem genInv_neg (I : Set ℝ) (f : ℝ → ℝ) (y : ℝ) : genInv I (-f) y = genInv I f (-y) := by
  have hpred : (fun a : ℝ ↦ a ∈ I ∧ (-f) a = y) = fun a : ℝ ↦ a ∈ I ∧ f a = -y :=
    funext fun _ ↦ propext (and_congr_right fun _ ↦ neg_eq_iff_eq_neg)
  dsimp only [genInv_def, Function.invFunOn]; rw [hpred]

/-- On any convex domain `I ⊆ ℝ`, if `f` is strictly antitone on `I`, then `genInv I f` is
continuous on `f '' I`. -/
theorem continuousOn_genInv_of_strictAntiOn {I : Set ℝ} {f : ℝ → ℝ} (hI : Convex ℝ I)
    (hf : StrictAntiOn f I) : ContinuousOn (genInv I f) (f '' I) := by
  have hcont := (continuousOn_genInv_of_strictMonoOn hI
    (show StrictMonoOn (-f) I from hf.neg)).comp continuousOn_neg
    fun y (hy : y ∈ f '' I) ↦ by rw [image_neg_fun, Set.mem_neg, neg_neg]; exact hy
  refine hcont.congr fun y _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [genInv_neg, neg_neg]

/-- If `I ⊆ ℝ` is convex, `f` is continuous on `I`, and `w` is a nonnegative weight family on a
finite index set summing to `1`, then `∑ i, w i * f (x i) ∈ f '' I` whenever `∀ i, x i ∈ I`. -/
theorem sum_weights_mem_image {ι : Type*} [Fintype ι] {I : Set ℝ} {f : ℝ → ℝ} {w x : ι → ℝ}
    (hI : Convex ℝ I) (hf : ContinuousOn f I) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hx : ∀ i, x i ∈ I) :
    (∑ i, w i * f (x i)) ∈ f '' I := by
  simpa only [smul_eq_mul] using
    (convex_image_of_continuousOn hI hf).sum_mem (fun i _ ↦ hw0 i) hw1
      (fun i _ ↦ mem_image_of_mem f (hx i))

end GenInv

section WeightedQuasiArithMean
variable {ι : Type*} [Fintype ι]

/-- The weighted quasi-arithmetic mean `M_f(x) = f⁻¹(∑ i, w i * f (x i))` on `EuclideanSpace ℝ ι`
with generator `f : ℝ → ℝ`, domain `I : Set ℝ`, and weights `w : ι → ℝ`. -/
@[expose] noncomputable def weightedQuasiArithMean (I : Set ℝ) (f : ℝ → ℝ) (w : ι → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ := genInv I f (∑ i, w i * f (x i))

/-- Definitional equality for `PaperLib.Convex.weightedQuasiArithMean`. -/
lemma weightedQuasiArithMean_def (I : Set ℝ) (f : ℝ → ℝ) (w : ι → ℝ) :
    weightedQuasiArithMean I f w = fun x : EuclideanSpace ℝ ι ↦ genInv I f (∑ i, w i * f (x i)) :=
  rfl

@[grind =] lemma weightedQuasiArithMean_apply (I : Set ℝ) (f : ℝ → ℝ) (w : ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    weightedQuasiArithMean I f w x = genInv I f (∑ i, w i * f (x i)) := rfl

/-- When `I` is convex, `f` is continuous on `I`, `w ≥ 0` sums to `1`, and each factor `X i ⊆ I`,
`weightedQuasiArithMean I f w` maps `piLpProdSet X` into `I`. -/
theorem mapsTo_weightedQuasiArithMean {I : Set ℝ} {f : ℝ → ℝ} {w : ι → ℝ} {X : ι → Set ℝ}
    (hI : Convex ℝ I) (hf : ContinuousOn f I) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hXI : ∀ i, X i ⊆ I) : MapsTo (weightedQuasiArithMean I f w) (piLpProdSet X) I :=
  fun _ hx ↦ mapsTo_genInv I f (sum_weights_mem_image hI hf hw0 hw1 fun i ↦ hXI i (hx i))

/-- Applying the generator `f` to `weightedQuasiArithMean I f w x` recovers `∑ i, w i * f (x i)`
whenever `I` is convex, `f` is continuous on `I`, `w ≥ 0` sums to `1`, and `∀ i, x i ∈ I`. -/
theorem apply_weightedQuasiArithMean {I : Set ℝ} {f : ℝ → ℝ} {w : ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hI : Convex ℝ I) (hf : ContinuousOn f I) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hx : ∀ i, x i ∈ I) :
    f (weightedQuasiArithMean I f w x) = ∑ i, w i * f (x i) :=
  apply_genInv_self (sum_weights_mem_image hI hf hw0 hw1 hx)

/-- Idempotence of `weightedQuasiArithMean` on constant vectors in `I` when `InjOn f I` and
`∑ i, w i = 1`. -/
theorem weightedQuasiArithMean_const {I : Set ℝ} {f : ℝ → ℝ} {w : ι → ℝ} {c : ℝ}
    (hf : InjOn f I) (hw1 : ∑ i, w i = 1) (hc : c ∈ I) :
    weightedQuasiArithMean I f w (WithLp.toLp 2 fun _ : ι ↦ c) = c := by
  have hsum : (∑ i : ι, w i * f ((WithLp.toLp 2 fun _ : ι ↦ c : EuclideanSpace ℝ ι) i)) = f c := by
    change ∑ i : ι, w i * f c = f c; rw [← Finset.sum_mul, hw1, one_mul]
  rw [weightedQuasiArithMean_apply, hsum, genInv_apply_self hf hc]

/-- Replacing `f` by `-f` leaves `weightedQuasiArithMean` unchanged. -/
theorem weightedQuasiArithMean_neg (I : Set ℝ) (f : ℝ → ℝ) (w : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    weightedQuasiArithMean I (-f) w x = weightedQuasiArithMean I f w x := by
  simp only [weightedQuasiArithMean_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
    genInv_neg, neg_neg]

private lemma weightedQuasiArithMean_neg_fun (I : Set ℝ) (f : ℝ → ℝ) (w : ι → ℝ) :
    weightedQuasiArithMean I (-f) w = weightedQuasiArithMean I f w :=
  funext (weightedQuasiArithMean_neg I f w)

/-- For `StrictMonoOn f I` and strictly positive weights summing to `1`, `x₀ ∈ piLpProdSet X`
minimizes `weightedQuasiArithMean I f w` on `piLpProdSet X` if and only if each `x₀ i` minimizes
`f` on `X i`. -/
theorem isMinOn_weightedQuasiArithMean_iff_of_strictMonoOn {I : Set ℝ} {f : ℝ → ℝ} {w : ι → ℝ}
    {X : ι → Set ℝ} {x₀ : EuclideanSpace ℝ ι} (hI : Convex ℝ I) (hf_cont : ContinuousOn f I)
    (hf_mono : StrictMonoOn f I) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (hXI : ∀ i, X i ⊆ I) (hx₀ : x₀ ∈ piLpProdSet X) :
    IsMinOn (weightedQuasiArithMean I f w) (piLpProdSet X) x₀ ↔ ∀ i, IsMinOn f (X i) (x₀ i) := by
  have hmaps : MapsTo (fun x : EuclideanSpace ℝ ι ↦ ∑ i, w i * f (x i)) (piLpProdSet X) (f '' I) :=
    fun _ hx ↦ sum_weights_mem_image hI hf_cont (fun i ↦ (hw i).le) hw1 fun i ↦ hXI i (hx i)
  rw [show weightedQuasiArithMean I f w =
      genInv I f ∘ fun x : EuclideanSpace ℝ ι ↦ ∑ i, w i * f (x i) from rfl,
    isMinOn_comp_iff_of_strictMonoOn hmaps (strictMonoOn_genInv hf_mono) hx₀,
    isMinOn_sum_piLpProdSet_iff (h := fun i t ↦ w i * f t) hx₀]
  exact forall_congr' fun i ↦ forall₂_congr fun _ _ ↦ mul_le_mul_iff_right₀ (hw i)

/-- For `StrictAntiOn f I` and strictly positive weights summing to `1`, `x₀ ∈ piLpProdSet X`
minimizes `weightedQuasiArithMean I f w` on `piLpProdSet X` if and only if each `x₀ i` maximizes
`f` on `X i`. -/
theorem isMinOn_weightedQuasiArithMean_iff_of_strictAntiOn {I : Set ℝ} {f : ℝ → ℝ} {w : ι → ℝ}
    {X : ι → Set ℝ} {x₀ : EuclideanSpace ℝ ι} (hI : Convex ℝ I) (hf_cont : ContinuousOn f I)
    (hf_anti : StrictAntiOn f I) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (hXI : ∀ i, X i ⊆ I) (hx₀ : x₀ ∈ piLpProdSet X) :
    IsMinOn (weightedQuasiArithMean I f w) (piLpProdSet X) x₀ ↔ ∀ i, IsMaxOn f (X i) (x₀ i) := by
  rw [← weightedQuasiArithMean_neg_fun I f w,
    isMinOn_weightedQuasiArithMean_iff_of_strictMonoOn hI hf_cont.neg hf_anti.neg hw hw1 hXI hx₀]
  exact forall_congr' fun i ↦ forall₂_congr fun _ _ ↦ neg_le_neg_iff

end WeightedQuasiArithMean

/-! ### 2. Quantitative strong star quasiconvexity of weighted quasi-arithmetic means -/

section QuantitativeModulus
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Strong Star Quasiconvexity of Weighted Quasi-Arithmetic Means (increasing generator)**: if
`f` is continuous and strictly monotone on a convex set `I ⊆ ℝ`, `w ≥ 0` sums to `1`, each
`X i ⊆ I`, `f` is `(γ i)`-strongly star quasiconvex (`0 ≤ γ i`) on `X i` about `x₀ i`, and `0 ≤ μ`
bounds `PaperLib.Real.lowerRightDiniWithin (genInv I f) (f '' I)` from below on the weighted-sum
image of `piLpProdSet X`, then `weightedQuasiArithMean I f w` is strongly star quasiconvex on
`piLpProdSet X` about `x₀` with modulus
`μ * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ w i * γ i)`. -/
theorem strongStarQuasiconvexOn_weightedQuasiArithMean_of_strictMonoOn {I : Set ℝ} {f : ℝ → ℝ}
    {w γ : ι → ℝ} {X : ι → Set ℝ} {x₀ : EuclideanSpace ℝ ι} {μ : ℝ} (hI : Convex ℝ I)
    (hf_cont : ContinuousOn f I) (hf_mono : StrictMonoOn f I) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hXI : ∀ i, X i ⊆ I) (hγ : ∀ i, 0 ≤ γ i)
    (hf_qcx : ∀ i, StrongStarQuasiconvexOn (X i) (γ i) (x₀ i) f) (hμ0 : 0 ≤ μ)
    (hμ : ∀ s ∈ (fun x : EuclideanSpace ℝ ι ↦ ∑ i, w i * f (x i)) '' piLpProdSet X,
      (μ : EReal) ≤ PaperLib.Real.lowerRightDiniWithin (genInv I f) (f '' I) s) :
    StrongStarQuasiconvexOn (piLpProdSet X)
      (μ * Finset.univ.inf' Finset.univ_nonempty fun i ↦ w i * γ i) x₀
      (weightedQuasiArithMean I f w) := by
  have hS := strongStarQuasiconvexOn_weighted_sum_piLpProdSet_of_forall hw0 hf_qcx
  have hγ_min : 0 ≤ Finset.univ.inf' Finset.univ_nonempty fun i ↦ w i * γ i :=
    Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ mul_nonneg (hw0 i) (hγ i)
  have hmaps : MapsTo (fun x : EuclideanSpace ℝ ι ↦ ∑ i, w i * f (x i)) (piLpProdSet X) (f '' I) :=
    fun _ hx ↦ sum_weights_mem_image hI hf_cont hw0 hw1 fun i ↦ hXI i (hx i)
  exact hS.comp_monotoneOn hγ_min (convex_image_of_continuousOn hI hf_cont) hmaps
    (continuousOn_genInv_of_strictMonoOn hI hf_mono) (strictMonoOn_genInv hf_mono).monotoneOn
    hμ0 hμ

/-- Infimum-modulus (`sInf`) form of
`strongStarQuasiconvexOn_weightedQuasiArithMean_of_strictMonoOn`. -/
theorem strongStarQuasiconvexOn_weightedQuasiArithMean_sInf_of_strictMonoOn {I : Set ℝ}
    {f : ℝ → ℝ} {w γ : ι → ℝ} {X : ι → Set ℝ} {x₀ : EuclideanSpace ℝ ι} (hI : Convex ℝ I)
    (hf_cont : ContinuousOn f I) (hf_mono : StrictMonoOn f I) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hXI : ∀ i, X i ⊆ I) (hγ : ∀ i, 0 ≤ γ i)
    (hf_qcx : ∀ i, StrongStarQuasiconvexOn (X i) (γ i) (x₀ i) f) :
    StrongStarQuasiconvexOn (piLpProdSet X)
      ((sInf (PaperLib.Real.lowerRightDiniWithin (genInv I f) (f '' I) ''
          ((fun x : EuclideanSpace ℝ ι ↦ ∑ i, w i * f (x i)) '' piLpProdSet X))).toReal *
        Finset.univ.inf' Finset.univ_nonempty fun i ↦ w i * γ i) x₀
      (weightedQuasiArithMean I f w) := by
  have hS := strongStarQuasiconvexOn_weighted_sum_piLpProdSet_of_forall hw0 hf_qcx
  have hγ_min : 0 ≤ Finset.univ.inf' Finset.univ_nonempty fun i ↦ w i * γ i :=
    Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ mul_nonneg (hw0 i) (hγ i)
  have hmaps : MapsTo (fun x : EuclideanSpace ℝ ι ↦ ∑ i, w i * f (x i)) (piLpProdSet X) (f '' I) :=
    fun _ hx ↦ sum_weights_mem_image hI hf_cont hw0 hw1 fun i ↦ hXI i (hx i)
  exact hS.comp_monotoneOn_sInf hγ_min (convex_image_of_continuousOn hI hf_cont) hmaps
    (continuousOn_genInv_of_strictMonoOn hI hf_mono) (strictMonoOn_genInv hf_mono).monotoneOn

/-- Open-domain (`IsOpen I`) specialization of
`strongStarQuasiconvexOn_weightedQuasiArithMean_of_strictMonoOn` using `Real.lowerRightDini`. -/
theorem strongStarQuasiconvexOn_weightedQuasiArithMean_isOpen_of_strictMonoOn {I : Set ℝ}
    {f : ℝ → ℝ} {w γ : ι → ℝ} {X : ι → Set ℝ} {x₀ : EuclideanSpace ℝ ι} {μ : ℝ}
    (hI_open : IsOpen I) (hI : Convex ℝ I) (hf_cont : ContinuousOn f I)
    (hf_mono : StrictMonoOn f I) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hXI : ∀ i, X i ⊆ I)
    (hγ : ∀ i, 0 ≤ γ i) (hf_qcx : ∀ i, StrongStarQuasiconvexOn (X i) (γ i) (x₀ i) f)
    (hμ0 : 0 ≤ μ)
    (hμ : ∀ s ∈ (fun x : EuclideanSpace ℝ ι ↦ ∑ i, w i * f (x i)) '' piLpProdSet X,
      (μ : EReal) ≤ Real.lowerRightDini (genInv I f) s) :
    StrongStarQuasiconvexOn (piLpProdSet X)
      (μ * Finset.univ.inf' Finset.univ_nonempty fun i ↦ w i * γ i) x₀
      (weightedQuasiArithMean I f w) := by
  have hJ_open : IsOpen (f '' I) := isOpen_image_of_strictMonoOn hI_open hI hf_cont hf_mono
  refine strongStarQuasiconvexOn_weightedQuasiArithMean_of_strictMonoOn hI hf_cont hf_mono hw0 hw1
    hXI hγ hf_qcx hμ0 ?_
  rintro _ ⟨x, hx, rfl⟩
  have hmem : (∑ i, w i * f (x i)) ∈ interior (f '' I) :=
    hJ_open.interior_eq.symm ▸ sum_weights_mem_image hI hf_cont hw0 hw1 fun i ↦ hXI i (hx i)
  rw [PaperLib.Real.lowerRightDiniWithin_eq_lowerRightDini_of_mem_interior _ hmem]
  exact hμ _ ⟨x, hx, rfl⟩

/-- Open-domain (`IsOpen I`) infimum-modulus corollary of
`strongStarQuasiconvexOn_weightedQuasiArithMean_sInf_of_strictMonoOn` via `Real.lowerRightDini`. -/
theorem strongStarQuasiconvexOn_weightedQuasiArithMean_sInf_isOpen_of_strictMonoOn {I : Set ℝ}
    {f : ℝ → ℝ} {w γ : ι → ℝ} {X : ι → Set ℝ} {x₀ : EuclideanSpace ℝ ι} (hI_open : IsOpen I)
    (hI : Convex ℝ I) (hf_cont : ContinuousOn f I) (hf_mono : StrictMonoOn f I)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hXI : ∀ i, X i ⊆ I) (hγ : ∀ i, 0 ≤ γ i)
    (hf_qcx : ∀ i, StrongStarQuasiconvexOn (X i) (γ i) (x₀ i) f) :
    StrongStarQuasiconvexOn (piLpProdSet X)
      ((sInf (Real.lowerRightDini (genInv I f) ''
          ((fun x : EuclideanSpace ℝ ι ↦ ∑ i, w i * f (x i)) '' piLpProdSet X))).toReal *
        Finset.univ.inf' Finset.univ_nonempty fun i ↦ w i * γ i) x₀
      (weightedQuasiArithMean I f w) := by
  have hJ_open : IsOpen (f '' I) := isOpen_image_of_strictMonoOn hI_open hI hf_cont hf_mono
  have himg : Real.lowerRightDini (genInv I f) ''
      ((fun x : EuclideanSpace ℝ ι ↦ ∑ i, w i * f (x i)) '' piLpProdSet X) =
      PaperLib.Real.lowerRightDiniWithin (genInv I f) (f '' I) ''
      ((fun x : EuclideanSpace ℝ ι ↦ ∑ i, w i * f (x i)) '' piLpProdSet X) := by
    refine image_congr fun s hs ↦ ?_; rcases hs with ⟨x, hx, rfl⟩
    have hmem : (∑ i, w i * f (x i)) ∈ interior (f '' I) :=
      hJ_open.interior_eq.symm ▸ sum_weights_mem_image hI hf_cont hw0 hw1 fun i ↦ hXI i (hx i)
    exact (PaperLib.Real.lowerRightDiniWithin_eq_lowerRightDini_of_mem_interior _ hmem).symm
  rw [himg]
  exact strongStarQuasiconvexOn_weightedQuasiArithMean_sInf_of_strictMonoOn hI hf_cont hf_mono hw0
    hw1 hXI hγ hf_qcx

/-- **Strong Star Quasiconvexity of Weighted Quasi-Arithmetic Means (decreasing generator)**: if
`f` is continuous and strictly antitone on a convex set `I ⊆ ℝ`, `w ≥ 0` sums to `1`, each
`X i ⊆ I`, `f` is `(γ i)`-strongly star quasiconcave (`0 ≤ γ i`) on `X i` about `x₀ i`, and
`0 ≤ μ'` bounds `PaperLib.Real.lowerRightDiniWithin (fun u ↦ genInv I f (-u)) (-(f '' I)) (-s)`
from below for all `s` in the weighted-sum image of `piLpProdSet X`, then
`weightedQuasiArithMean I f w` is strongly star quasiconvex on `piLpProdSet X` about `x₀` with
modulus `μ' * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ w i * γ i)`. -/
theorem strongStarQuasiconvexOn_weightedQuasiArithMean_of_strictAntiOn {I : Set ℝ} {f : ℝ → ℝ}
    {w γ : ι → ℝ} {X : ι → Set ℝ} {x₀ : EuclideanSpace ℝ ι} {μ' : ℝ} (hI : Convex ℝ I)
    (hf_cont : ContinuousOn f I) (hf_anti : StrictAntiOn f I) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hXI : ∀ i, X i ⊆ I) (hγ : ∀ i, 0 ≤ γ i)
    (hf_qcv : ∀ i, StrongStarQuasiconcaveOn (X i) (γ i) (x₀ i) f) (hμ'0 : 0 ≤ μ')
    (hμ' : ∀ s ∈ (fun x : EuclideanSpace ℝ ι ↦ ∑ i, w i * f (x i)) '' piLpProdSet X,
      (μ' : EReal) ≤
        PaperLib.Real.lowerRightDiniWithin (fun u ↦ genInv I f (-u)) (-(f '' I)) (-s)) :
    StrongStarQuasiconvexOn (piLpProdSet X)
      (μ' * Finset.univ.inf' Finset.univ_nonempty fun i ↦ w i * γ i) x₀
      (weightedQuasiArithMean I f w) := by
  rw [← weightedQuasiArithMean_neg_fun I f w]
  refine strongStarQuasiconvexOn_weightedQuasiArithMean_of_strictMonoOn hI hf_cont.neg hf_anti.neg
    hw0 hw1 hXI hγ (fun i ↦ (hf_qcv i).neg) hμ'0 ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [show genInv I (-f) = fun u ↦ genInv I f (-u) from funext (genInv_neg I f), image_neg_fun]
  simpa only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] using
    hμ' (∑ i, w i * f (x i)) ⟨x, hx, rfl⟩

/-- Infimum-modulus (`sInf`) form of
`strongStarQuasiconvexOn_weightedQuasiArithMean_of_strictAntiOn`. -/
theorem strongStarQuasiconvexOn_weightedQuasiArithMean_sInf_of_strictAntiOn {I : Set ℝ}
    {f : ℝ → ℝ} {w γ : ι → ℝ} {X : ι → Set ℝ} {x₀ : EuclideanSpace ℝ ι} (hI : Convex ℝ I)
    (hf_cont : ContinuousOn f I) (hf_anti : StrictAntiOn f I) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hXI : ∀ i, X i ⊆ I) (hγ : ∀ i, 0 ≤ γ i)
    (hf_qcv : ∀ i, StrongStarQuasiconcaveOn (X i) (γ i) (x₀ i) f) :
    StrongStarQuasiconvexOn (piLpProdSet X)
      ((sInf (PaperLib.Real.lowerRightDiniWithin (fun u ↦ genInv I f (-u)) (-(f '' I)) ''
          ((fun x : EuclideanSpace ℝ ι ↦ -(∑ i, w i * f (x i))) '' piLpProdSet X))).toReal *
        Finset.univ.inf' Finset.univ_nonempty fun i ↦ w i * γ i) x₀
      (weightedQuasiArithMean I f w) := by
  have hgen : genInv I (-f) = fun u ↦ genInv I f (-u) := funext (genInv_neg I f)
  have hsum : (fun x : EuclideanSpace ℝ ι ↦ ∑ i, w i * (-f) (x i)) =
      fun x ↦ -(∑ i, w i * f (x i)) := by ext x; simp [Finset.sum_neg_distrib]
  rw [← weightedQuasiArithMean_neg_fun I f w, ← hgen, ← image_neg_fun, ← hsum]
  exact strongStarQuasiconvexOn_weightedQuasiArithMean_sInf_of_strictMonoOn hI hf_cont.neg
    hf_anti.neg hw0 hw1 hXI hγ fun i ↦ (hf_qcv i).neg

/-- Open-domain (`IsOpen I`) specialization of
`strongStarQuasiconvexOn_weightedQuasiArithMean_of_strictAntiOn` using `Real.lowerRightDini`. -/
theorem strongStarQuasiconvexOn_weightedQuasiArithMean_isOpen_of_strictAntiOn {I : Set ℝ}
    {f : ℝ → ℝ} {w γ : ι → ℝ} {X : ι → Set ℝ} {x₀ : EuclideanSpace ℝ ι} {μ' : ℝ}
    (hI_open : IsOpen I) (hI : Convex ℝ I) (hf_cont : ContinuousOn f I)
    (hf_anti : StrictAntiOn f I) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hXI : ∀ i, X i ⊆ I)
    (hγ : ∀ i, 0 ≤ γ i) (hf_qcv : ∀ i, StrongStarQuasiconcaveOn (X i) (γ i) (x₀ i) f)
    (hμ'0 : 0 ≤ μ') (hμ' : ∀ s ∈ (fun x : EuclideanSpace ℝ ι ↦ ∑ i, w i * f (x i)) '' piLpProdSet X,
      (μ' : EReal) ≤ Real.lowerRightDini (fun u ↦ genInv I f (-u)) (-s)) :
    StrongStarQuasiconvexOn (piLpProdSet X)
      (μ' * Finset.univ.inf' Finset.univ_nonempty fun i ↦ w i * γ i) x₀
      (weightedQuasiArithMean I f w) := by
  rw [← weightedQuasiArithMean_neg_fun I f w]
  refine strongStarQuasiconvexOn_weightedQuasiArithMean_isOpen_of_strictMonoOn hI_open hI
    hf_cont.neg hf_anti.neg hw0 hw1 hXI hγ (fun i ↦ (hf_qcv i).neg) hμ'0 ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [show genInv I (-f) = fun u ↦ genInv I f (-u) from funext (genInv_neg I f)]
  simpa only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] using
    hμ' (∑ i, w i * f (x i)) ⟨x, hx, rfl⟩

/-- Open-domain (`IsOpen I`) infimum-modulus corollary of
`strongStarQuasiconvexOn_weightedQuasiArithMean_sInf_of_strictAntiOn` via `Real.lowerRightDini`. -/
theorem strongStarQuasiconvexOn_weightedQuasiArithMean_sInf_isOpen_of_strictAntiOn {I : Set ℝ}
    {f : ℝ → ℝ} {w γ : ι → ℝ} {X : ι → Set ℝ} {x₀ : EuclideanSpace ℝ ι} (hI_open : IsOpen I)
    (hI : Convex ℝ I) (hf_cont : ContinuousOn f I) (hf_anti : StrictAntiOn f I)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hXI : ∀ i, X i ⊆ I) (hγ : ∀ i, 0 ≤ γ i)
    (hf_qcv : ∀ i, StrongStarQuasiconcaveOn (X i) (γ i) (x₀ i) f) :
    StrongStarQuasiconvexOn (piLpProdSet X)
      ((sInf (Real.lowerRightDini (fun u ↦ genInv I f (-u)) ''
          ((fun x : EuclideanSpace ℝ ι ↦ -(∑ i, w i * f (x i))) '' piLpProdSet X))).toReal *
        Finset.univ.inf' Finset.univ_nonempty fun i ↦ w i * γ i) x₀
      (weightedQuasiArithMean I f w) := by
  have hgen : genInv I (-f) = fun u ↦ genInv I f (-u) := funext (genInv_neg I f)
  have hsum : (fun x : EuclideanSpace ℝ ι ↦ ∑ i, w i * (-f) (x i)) =
      fun x ↦ -(∑ i, w i * f (x i)) := by ext x; simp [Finset.sum_neg_distrib]
  rw [← weightedQuasiArithMean_neg_fun I f w, ← hgen, ← hsum]
  exact strongStarQuasiconvexOn_weightedQuasiArithMean_sInf_isOpen_of_strictMonoOn hI_open hI
    hf_cont.neg hf_anti.neg hw0 hw1 hXI hγ fun i ↦ (hf_qcv i).neg

/-- When `StrictAntiOn f I`, `s ∈ f '' I`, and `HasDerivWithinAt (genInv I f) d (f '' I) s`, the
within-`(-(f '' I))` lower right Dini derivative of `u ↦ genInv I f (-u)` at `-s` is bounded below
by `(|d| : EReal)`. -/
theorem abs_le_lowerRightDiniWithin_genInv_neg {I : Set ℝ} {f : ℝ → ℝ} {s d : ℝ}
    (hf_anti : StrictAntiOn f I) (hs : s ∈ f '' I)
    (hd : HasDerivWithinAt (genInv I f) d (f '' I) s) :
    ((|d| : ℝ) : EReal) ≤
      PaperLib.Real.lowerRightDiniWithin (fun u ↦ genInv I f (-u)) (-(f '' I)) (-s) := by
  rcases eq_or_ne (𝓝[-(f '' I) ∩ Set.Ioi (-s)] (-s)) ⊥ with hbot | hne
  · rw [PaperLib.Real.lowerRightDiniWithin_eq_top_of_nhdsWithin_eq_bot _ hbot]; exact le_top
  · have hcomp : HasDerivWithinAt (fun u ↦ genInv I f (-u)) (-d) (-(f '' I)) (-s) := by
      have hc := hd.comp_of_eq (-s) (hasDerivWithinAt_neg (-s) (-(f '' I)))
        (fun u (hu : u ∈ -(f '' I)) ↦ Set.mem_neg.mp hu) (neg_neg s).symm
      rw [mul_neg, mul_one] at hc; exact hc
    have hmono : MonotoneOn (fun u ↦ genInv I f (-u)) (-(f '' I)) := by
      rw [← funext (genInv_neg I f), ← image_neg_fun]
      exact (strictMonoOn_genInv (show StrictMonoOn (-f) I from hf_anti.neg)).monotoneOn
    have hnn := PaperLib.Real.lowerRightDiniWithin_nonneg_of_monotoneOn hmono
      (show -s ∈ -(f '' I) from Set.mem_neg.mpr (by rwa [neg_neg]))
    rw [PaperLib.Real.lowerRightDiniWithin_eq_of_hasDerivWithinAt hcomp ⟨hne⟩] at hnn ⊢
    rw [abs_of_nonpos (by linarith [EReal.coe_nonneg.mp hnn])]

/-- Differentiable-inverse corollary for decreasing generators: if
`HasDerivWithinAt (genInv I f) (g' s) (f '' I) s` and `μ' ≤ |g' s|` on the weighted-sum image of
`piLpProdSet X` (`0 ≤ μ'`), then `weightedQuasiArithMean I f w` has strong star quasiconvexity
modulus `μ' * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ w i * γ i)`. -/
theorem strongStarQuasiconvexOn_weightedQuasiArithMean_hasDeriv_of_strictAntiOn {I : Set ℝ}
    {f g' : ℝ → ℝ} {w γ : ι → ℝ} {X : ι → Set ℝ} {x₀ : EuclideanSpace ℝ ι} {μ' : ℝ}
    (hI : Convex ℝ I) (hf_cont : ContinuousOn f I) (hf_anti : StrictAntiOn f I)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hXI : ∀ i, X i ⊆ I) (hγ : ∀ i, 0 ≤ γ i)
    (hf_qcv : ∀ i, StrongStarQuasiconcaveOn (X i) (γ i) (x₀ i) f) (hμ'0 : 0 ≤ μ')
    (hderiv : ∀ s ∈ (fun x : EuclideanSpace ℝ ι ↦ ∑ i, w i * f (x i)) '' piLpProdSet X,
      HasDerivWithinAt (genInv I f) (g' s) (f '' I) s)
    (hμ' : ∀ s ∈ (fun x : EuclideanSpace ℝ ι ↦ ∑ i, w i * f (x i)) '' piLpProdSet X,
      μ' ≤ |g' s|) :
    StrongStarQuasiconvexOn (piLpProdSet X)
      (μ' * Finset.univ.inf' Finset.univ_nonempty fun i ↦ w i * γ i) x₀
      (weightedQuasiArithMean I f w) := by
  refine strongStarQuasiconvexOn_weightedQuasiArithMean_of_strictAntiOn hI hf_cont hf_anti hw0 hw1
    hXI hγ hf_qcv hμ'0 ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (EReal.coe_le_coe_iff.mpr (hμ' _ ⟨x, hx, rfl⟩)).trans
    (abs_le_lowerRightDiniWithin_genInv_neg hf_anti
      (sum_weights_mem_image hI hf_cont hw0 hw1 fun i ↦ hXI i (hx i)) (hderiv _ ⟨x, hx, rfl⟩))

end QuantitativeModulus

/-! ### 3. Characterization of `γ = 0` star quasiconvexity -/

section ZeroModulusIff
variable {ι : Type*} [Fintype ι]

private lemma strongStarQuasiconvexOn_zero_iff_isMinOn_id_of_strictMonoOn {I s : Set ℝ}
    {x₀ : ℝ} {f : ℝ → ℝ} (hs : Convex ℝ s) (hsI : s ⊆ I) (hx₀ : x₀ ∈ s)
    (hf_mono : StrictMonoOn f I) :
    StrongStarQuasiconvexOn s 0 x₀ f ↔ IsMinOn (fun t : ℝ ↦ t) s x₀ :=
  ⟨fun h z hz ↦ (hf_mono.le_iff_le (hsI hx₀) (hsI hz)).mp (show f x₀ ≤ f z from h.isMinOn hz),
    fun hmin ↦ strongStarQuasiconvexOn_zero_left_of_monotoneOn hs hx₀ hmin
      (hf_mono.mono hsI).monotoneOn⟩

private lemma strongStarQuasiconcaveOn_zero_iff_isMinOn_id_of_strictAntiOn {I s : Set ℝ}
    {x₀ : ℝ} {f : ℝ → ℝ} (hs : Convex ℝ s) (hsI : s ⊆ I) (hx₀ : x₀ ∈ s)
    (hf_anti : StrictAntiOn f I) :
    StrongStarQuasiconcaveOn s 0 x₀ f ↔ IsMinOn (fun t : ℝ ↦ t) s x₀ :=
  ⟨fun h z hz ↦ (hf_anti.le_iff_ge (hsI hz) (hsI hx₀)).mp (show f z ≤ f x₀ from h.isMaxOn hz),
    fun hmin ↦ strongStarQuasiconcaveOn_zero_left_of_antitoneOn hs hx₀ hmin
      (hf_anti.mono hsI).antitoneOn⟩

/-- **Characterization of `γ = 0` Star Quasiconvexity (increasing generator)**: for strictly
positive weights `w > 0` summing to `1` and continuous `StrictMonoOn f I` on a convex set `I ⊆ ℝ`,
`weightedQuasiArithMean I f w` is `0`-strongly star quasiconvex on `piLpProdSet X` about `x₀` if
and only if `f` is `0`-strongly star quasiconvex on `X i` about `x₀ i` for every `i`. -/
theorem strongStarQuasiconvexOn_zero_weightedQuasiArithMean_iff_of_strictMonoOn {I : Set ℝ}
    {f : ℝ → ℝ} {w : ι → ℝ} {X : ι → Set ℝ} {x₀ : EuclideanSpace ℝ ι} (hI : Convex ℝ I)
    (hf_cont : ContinuousOn f I) (hf_mono : StrictMonoOn f I) (hw : ∀ i, 0 < w i)
    (hw1 : ∑ i, w i = 1) (hX : ∀ i, Convex ℝ (X i)) (hXI : ∀ i, X i ⊆ I)
    (hx₀ : x₀ ∈ piLpProdSet X) :
    StrongStarQuasiconvexOn (piLpProdSet X) 0 x₀ (weightedQuasiArithMean I f w) ↔
      ∀ i, StrongStarQuasiconvexOn (X i) 0 (x₀ i) f := by
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ (hw i).le
  refine ⟨fun hM ↦ ?_, fun hf_i ↦ ?_⟩
  · refine (strongStarQuasiconvexOn_zero_weighted_sum_piLpProdSet_iff hX hx₀ hw).mp ?_
    have hmaps : MapsTo (weightedQuasiArithMean I f w) (piLpProdSet X) I :=
      mapsTo_weightedQuasiArithMean hI hf_cont hw0 hw1 hXI
    refine ⟨hM.convex, hx₀, fun y hy ↦ ?_, fun y hy a b ha hb hab ↦ ?_⟩
    · change ∑ i, w i * f (x₀ i) ≤ ∑ i, w i * f (y i)
      rw [← apply_weightedQuasiArithMean hI hf_cont hw0 hw1 (fun i ↦ hXI i (hx₀ i)),
        ← apply_weightedQuasiArithMean hI hf_cont hw0 hw1 (fun i ↦ hXI i (hy i))]
      exact hf_mono.monotoneOn (hmaps hx₀) (hmaps hy) (hM.isMinOn hy)
    · simp only [zero_div, mul_zero, zero_mul, sub_zero]
      have hz : a • x₀ + b • y ∈ piLpProdSet X := hM.convex hx₀ hy ha hb hab
      rw [← apply_weightedQuasiArithMean hI hf_cont hw0 hw1 (fun i ↦ hXI i (hz i)),
        ← apply_weightedQuasiArithMean hI hf_cont hw0 hw1 (fun i ↦ hXI i (hy i))]
      exact hf_mono.monotoneOn (hmaps hz) (hmaps hy) (by simpa using hM.le_sub hy ha hb hab)
  · have : Nonempty ι := by by_contra! h; simp at hw1
    simpa only [zero_mul] using
      strongStarQuasiconvexOn_weightedQuasiArithMean_of_strictMonoOn hI hf_cont hf_mono hw0 hw1
        hXI (fun _ ↦ le_rfl) hf_i le_rfl (by
          rintro _ ⟨x, hx, rfl⟩
          exact PaperLib.Real.lowerRightDiniWithin_nonneg_of_monotoneOn
            (strictMonoOn_genInv hf_mono).monotoneOn
            (sum_weights_mem_image hI hf_cont hw0 hw1 fun i ↦ hXI i (hx i)))

/-- Endpoint-minimizer form of
`strongStarQuasiconvexOn_zero_weightedQuasiArithMean_iff_of_strictMonoOn`: `0`-strong star
quasiconvexity of `weightedQuasiArithMean I f w` on `piLpProdSet X` about `x₀` holds if and only if
`IsMinOn (fun t : ℝ ↦ t) (X i) (x₀ i)` for every `i`. -/
theorem strongStarQuasiconvexOn_zero_weightedQuasiArithMean_iff_id_of_strictMonoOn {I : Set ℝ}
    {f : ℝ → ℝ} {w : ι → ℝ} {X : ι → Set ℝ} {x₀ : EuclideanSpace ℝ ι} (hI : Convex ℝ I)
    (hf_cont : ContinuousOn f I) (hf_mono : StrictMonoOn f I) (hw : ∀ i, 0 < w i)
    (hw1 : ∑ i, w i = 1) (hX : ∀ i, Convex ℝ (X i)) (hXI : ∀ i, X i ⊆ I)
    (hx₀ : x₀ ∈ piLpProdSet X) :
    StrongStarQuasiconvexOn (piLpProdSet X) 0 x₀ (weightedQuasiArithMean I f w) ↔
      ∀ i, IsMinOn (fun t : ℝ ↦ t) (X i) (x₀ i) :=
  (strongStarQuasiconvexOn_zero_weightedQuasiArithMean_iff_of_strictMonoOn hI hf_cont hf_mono hw
    hw1 hX hXI hx₀).trans <| forall_congr' fun i ↦
      strongStarQuasiconvexOn_zero_iff_isMinOn_id_of_strictMonoOn (hX i) (hXI i) (hx₀ i) hf_mono

/-- **Characterization of `γ = 0` Star Quasiconvexity (decreasing generator)**: for strictly
positive weights `w > 0` summing to `1` and continuous `StrictAntiOn f I` on a convex set `I ⊆ ℝ`,
`weightedQuasiArithMean I f w` is `0`-strongly star quasiconvex on `piLpProdSet X` about `x₀` if
and only if `f` is `0`-strongly star quasiconcave on `X i` about `x₀ i` for every `i`. -/
theorem strongStarQuasiconvexOn_zero_weightedQuasiArithMean_iff_of_strictAntiOn {I : Set ℝ}
    {f : ℝ → ℝ} {w : ι → ℝ} {X : ι → Set ℝ} {x₀ : EuclideanSpace ℝ ι} (hI : Convex ℝ I)
    (hf_cont : ContinuousOn f I) (hf_anti : StrictAntiOn f I) (hw : ∀ i, 0 < w i)
    (hw1 : ∑ i, w i = 1) (hX : ∀ i, Convex ℝ (X i)) (hXI : ∀ i, X i ⊆ I)
    (hx₀ : x₀ ∈ piLpProdSet X) :
    StrongStarQuasiconvexOn (piLpProdSet X) 0 x₀ (weightedQuasiArithMean I f w) ↔
      ∀ i, StrongStarQuasiconcaveOn (X i) 0 (x₀ i) f := by
  rw [← weightedQuasiArithMean_neg_fun I f w,
    strongStarQuasiconvexOn_zero_weightedQuasiArithMean_iff_of_strictMonoOn hI hf_cont.neg
      hf_anti.neg hw hw1 hX hXI hx₀]
  exact forall_congr' fun _ ↦ strongStarQuasiconvexOn_neg_iff

/-- Endpoint-minimizer form of
`strongStarQuasiconvexOn_zero_weightedQuasiArithMean_iff_of_strictAntiOn`: `0`-strong star
quasiconvexity of `weightedQuasiArithMean I f w` on `piLpProdSet X` about `x₀` holds if and only if
`IsMinOn (fun t : ℝ ↦ t) (X i) (x₀ i)` for every `i`. -/
theorem strongStarQuasiconvexOn_zero_weightedQuasiArithMean_iff_id_of_strictAntiOn {I : Set ℝ}
    {f : ℝ → ℝ} {w : ι → ℝ} {X : ι → Set ℝ} {x₀ : EuclideanSpace ℝ ι} (hI : Convex ℝ I)
    (hf_cont : ContinuousOn f I) (hf_anti : StrictAntiOn f I) (hw : ∀ i, 0 < w i)
    (hw1 : ∑ i, w i = 1) (hX : ∀ i, Convex ℝ (X i)) (hXI : ∀ i, X i ⊆ I)
    (hx₀ : x₀ ∈ piLpProdSet X) :
    StrongStarQuasiconvexOn (piLpProdSet X) 0 x₀ (weightedQuasiArithMean I f w) ↔
      ∀ i, IsMinOn (fun t : ℝ ↦ t) (X i) (x₀ i) :=
  (strongStarQuasiconvexOn_zero_weightedQuasiArithMean_iff_of_strictAntiOn hI hf_cont hf_anti hw
    hw1 hX hXI hx₀).trans <| forall_congr' fun i ↦
      strongStarQuasiconcaveOn_zero_iff_isMinOn_id_of_strictAntiOn (hX i) (hXI i) (hx₀ i) hf_anti

end ZeroModulusIff

/-! ### 4. Geometric mean on boxes and boundary sharpness -/

section GeometricMeanWitnesses

private lemma strongStarQuasiconvexOn_congr {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {γ : ℝ} {x₀ : E} {f g : E → ℝ}
    (hf : StrongStarQuasiconvexOn s γ x₀ f) (heq : EqOn f g s) :
    StrongStarQuasiconvexOn s γ x₀ g :=
  ⟨hf.convex, hf.mem, fun y hy ↦ by
      change g x₀ ≤ g y; rw [← heq hf.mem, ← heq hy]; exact hf.isMinOn hy,
    fun y hy a b ha hb hab ↦ by
      rw [← heq (hf.convex hf.mem hy ha hb hab), ← heq hy]; exact hf.le_sub hy ha hb hab⟩

private lemma strongStarQuasiconvexOn_id_Icc {T₁ T₂ : ℝ} (hT : T₁ < T₂) :
    StrongStarQuasiconvexOn (Set.Icc T₁ T₂) (2 / (T₂ - T₁)) T₁ (fun u : ℝ ↦ u) := by
  refine ⟨convex_Icc T₁ T₂, ⟨le_rfl, hT.le⟩, fun _ hy ↦ hy.1, fun y hy a b ha hb hab ↦ ?_⟩
  obtain ⟨hy1, hy2⟩ := hy; obtain rfl := eq_sub_of_add_eq hab
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hsub_pos : 0 < T₂ - T₁ := sub_pos.mpr hT
  have hprod : 0 ≤ (1 - b) * (y - T₁) * ((T₂ - T₁) - b * (y - T₁)) :=
    mul_nonneg (mul_nonneg ha (by linarith)) (by nlinarith)
  have hdiv : 0 ≤ (1 - b) * (y - T₁) * ((T₂ - T₁) - b * (y - T₁)) / (T₂ - T₁) :=
    div_nonneg hprod hsub_pos.le
  have hident : (y - (1 - b) * b * (2 / (T₂ - T₁) / 2) * (y - T₁) ^ 2) -
      ((1 - b) * T₁ + b * y) =
      (1 - b) * (y - T₁) * ((T₂ - T₁) - b * (y - T₁)) / (T₂ - T₁) := by
    field_simp [hsub_pos.ne']; ring
  linarith

/-- For `0 < T₁ < T₂`, `Real.log` is `(2 / (T₂ * (T₂ - T₁)))`-strongly star quasiconvex on
`Set.Icc T₁ T₂` about `T₁`. -/
theorem strongStarQuasiconvexOn_log_Icc {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT : T₁ < T₂) :
    StrongStarQuasiconvexOn (Set.Icc T₁ T₂) (2 / (T₂ * (T₂ - T₁))) T₁ Real.log := by
  have hmod : (2 / (T₂ - T₁)) / T₂ = 2 / (T₂ * (T₂ - T₁)) := by rw [div_div, mul_comm (T₂ - T₁) T₂]
  rw [← hmod]
  exact (strongStarQuasiconvexOn_id_Icc hT).log_of_bddAbove
    (div_nonneg zero_le_two (sub_nonneg.mpr hT.le)) (hT₁.trans hT)
    (fun _ hu ↦ hT₁.trans_le hu.1) (fun _ hu ↦ hu.2)

/-- On `[T₁, T₂]² ⊆ EuclideanSpace ℝ (Fin 2)` with `0 < T₁`, the equal-weight logarithmic
quasi-arithmetic mean coincides with the geometric mean `x ↦ Real.sqrt (x 0 * x 1)`. -/
theorem weightedQuasiArithMean_log_eq_sqrt_mul {T₁ T₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hT₁ : 0 < T₁) (hx : x ∈ piLpProdSet (fun _ : Fin 2 ↦ Set.Icc T₁ T₂)) :
    weightedQuasiArithMean (Set.Icc T₁ T₂) Real.log (fun _ : Fin 2 ↦ 2⁻¹) x =
      Real.sqrt (x 0 * x 1) := by
  have hx0 : 0 < x 0 := hT₁.trans_le (hx 0).1; have hx1 : 0 < x 1 := hT₁.trans_le (hx 1).1
  have hsqrt_mem : Real.sqrt (x 0 * x 1) ∈ Set.Icc T₁ T₂ :=
    ⟨(Real.sqrt_mul_self hT₁.le).symm ▸
        Real.sqrt_le_sqrt (mul_le_mul (hx 0).1 (hx 1).1 hT₁.le hx0.le),
      (Real.sqrt_mul_self (hx0.le.trans (hx 0).2)).symm ▸
        Real.sqrt_le_sqrt (mul_le_mul (hx 0).2 (hx 1).2 hx1.le (hx0.le.trans (hx 0).2))⟩
  have hsub_pos : Set.Icc T₁ T₂ ⊆ Set.Ioi 0 := fun _ hu ↦ hT₁.trans_le hu.1
  have hlog_inj : InjOn Real.log (Set.Icc T₁ T₂) := (Real.strictMonoOn_log.mono hsub_pos).injOn
  have hsum : (∑ i : Fin 2, (2⁻¹ : ℝ) * Real.log (x i)) = Real.log (Real.sqrt (x 0 * x 1)) := by
    rw [Fin.sum_univ_two, ← mul_add, ← Real.log_mul hx0.ne' hx1.ne',
      Real.log_sqrt (mul_nonneg hx0.le hx1.le), div_eq_inv_mul]
  rw [weightedQuasiArithMean_apply, hsum, genInv_apply_self hlog_inj hsqrt_mem]

/-- For `0 < T₁ < T₂`, the geometric mean `x ↦ Real.sqrt (x 0 * x 1)` is
`(T₁ / (T₂ * (T₂ - T₁)))`-strongly star quasiconvex on
`piLpProdSet (fun _ : Fin 2 ↦ Set.Icc T₁ T₂)` about `WithLp.toLp 2 (fun _ ↦ T₁)`. -/
theorem strongStarQuasiconvexOn_sqrt_mul_Icc {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT : T₁ < T₂) :
    StrongStarQuasiconvexOn (piLpProdSet (fun _ : Fin 2 ↦ Set.Icc T₁ T₂))
      (T₁ / (T₂ * (T₂ - T₁))) (WithLp.toLp 2 fun _ : Fin 2 ↦ T₁)
      (fun x ↦ Real.sqrt (x 0 * x 1)) := by
  let I : Set ℝ := Set.Icc T₁ T₂
  have hlog_mono : StrictMonoOn Real.log I :=
    Real.strictMonoOn_log.mono fun _ hu ↦ hT₁.trans_le hu.1
  have hlog_cont : ContinuousOn Real.log I :=
    Real.continuousOn_log.mono fun _ hu ↦ (hT₁.trans_le hu.1).ne'
  have heq_exp : EqOn (genInv I Real.log) Real.exp (Real.log '' I) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [genInv_apply_self hlog_mono.injOn ht, Real.exp_log (hT₁.trans_le ht.1)]
  have hM := strongStarQuasiconvexOn_weightedQuasiArithMean_of_strictMonoOn
    (I := I) (f := Real.log) (w := fun _ : Fin 2 ↦ 2⁻¹)
    (γ := fun _ : Fin 2 ↦ 2 / (T₂ * (T₂ - T₁))) (X := fun _ : Fin 2 ↦ I)
    (x₀ := WithLp.toLp 2 fun _ : Fin 2 ↦ T₁) (μ := T₁)
    (convex_Icc T₁ T₂) hlog_cont hlog_mono (fun _ ↦ by norm_num)
    (by rw [Fin.sum_univ_two]; norm_num) (fun _ ↦ Subset.rfl)
    (fun _ ↦ div_nonneg zero_le_two (mul_nonneg (hT₁.trans hT).le (sub_nonneg.mpr hT.le)))
    (fun _ ↦ strongStarQuasiconvexOn_log_Icc hT₁ hT) hT₁.le ?_
  · have hmod : T₁ * Finset.univ.inf' Finset.univ_nonempty
        (fun _ : Fin 2 ↦ (2⁻¹ : ℝ) * (2 / (T₂ * (T₂ - T₁)))) = T₁ / (T₂ * (T₂ - T₁)) := by
      rw [Finset.inf'_const]; ring
    rw [hmod] at hM
    exact strongStarQuasiconvexOn_congr hM fun x hx ↦ weightedQuasiArithMean_log_eq_sqrt_mul hT₁ hx
  · rintro _ ⟨x, hx, rfl⟩; set s : ℝ := ∑ i : Fin 2, (2⁻¹ : ℝ) * Real.log (x i)
    have hs_mem : s ∈ Real.log '' I :=
      sum_weights_mem_image (convex_Icc T₁ T₂) hlog_cont (fun _ ↦ by norm_num)
        (by rw [Fin.sum_univ_two]; norm_num) hx
    have hderiv : HasDerivWithinAt (genInv I Real.log) (Real.exp s) (Real.log '' I) s :=
      (Real.hasDerivAt_exp s).hasDerivWithinAt.congr heq_exp (heq_exp hs_mem)
    have hs_ge : Real.log T₁ ≤ s := by
      dsimp only [s]; rw [Fin.sum_univ_two]
      linarith [Real.log_le_log hT₁ (hx 0).1, Real.log_le_log hT₁ (hx 1).1]
    have hexp_ge : T₁ ≤ Real.exp s :=
      (Real.exp_log hT₁).symm.trans_le (Real.exp_le_exp.mpr hs_ge)
    exact (EReal.coe_le_coe_iff.mpr hexp_ge).trans
      (PaperLib.Real.le_lowerRightDiniWithin_of_hasDerivWithinAt hderiv)

/-- On `[0, T₂]² ⊆ EuclideanSpace ℝ (Fin 2)` (`0 ≤ T₂`), `x ↦ Real.sqrt (x 0 * x 1)` is
`0`-strongly star quasiconvex about `0`. -/
theorem strongStarQuasiconvexOn_zero_sqrt_mul_Icc {T₂ : ℝ} (hT₂ : 0 ≤ T₂) :
    StrongStarQuasiconvexOn (piLpProdSet (fun _ : Fin 2 ↦ Set.Icc 0 T₂)) 0 0
      (fun x ↦ Real.sqrt (x 0 * x 1)) := by
  refine ⟨convex_piLpProdSet fun _ ↦ convex_Icc 0 T₂, fun _ ↦ ⟨le_rfl, hT₂⟩, fun y _ ↦ ?_,
    fun y _ a b ha hb hab ↦ ?_⟩
  · change Real.sqrt (0 * 0) ≤ Real.sqrt (y 0 * y 1)
    simp only [mul_zero, Real.sqrt_zero, Real.sqrt_nonneg]
  · have hb1 : b ≤ 1 := by linarith
    have heq : (a • (0 : EuclideanSpace ℝ (Fin 2)) + b • y) 0 *
        (a • (0 : EuclideanSpace ℝ (Fin 2)) + b • y) 1 = b ^ 2 * (y 0 * y 1) := by
      change (a * 0 + b * y 0) * (a * 0 + b * y 1) = b ^ 2 * (y 0 * y 1); ring
    have hrhs : Real.sqrt (y 0 * y 1) -
        a * b * (0 / 2) * ‖y - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        Real.sqrt (y 0 * y 1) := by ring
    change Real.sqrt ((a • (0 : EuclideanSpace ℝ (Fin 2)) + b • y) 0 *
      (a • (0 : EuclideanSpace ℝ (Fin 2)) + b • y) 1) ≤ _
    rw [heq, hrhs, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hb1

/-- For `0 < T₂` and any `0 < γ'`, `x ↦ Real.sqrt (x 0 * x 1)` fails to be `γ'`-strongly star
quasiconvex on `[0, T₂]²` about `0`. -/
theorem not_strongStarQuasiconvexOn_sqrt_mul_Icc_of_pos {T₂ γ' : ℝ} (hT₂ : 0 < T₂)
    (hγ' : 0 < γ') :
    ¬ StrongStarQuasiconvexOn (piLpProdSet (fun _ : Fin 2 ↦ Set.Icc 0 T₂)) γ' 0
      (fun x ↦ Real.sqrt (x 0 * x 1)) := fun hstar ↦ by
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![T₂, 0]
  have hy0 : y 0 = T₂ := rfl; have hy1 : y 1 = 0 := rfl
  have hy_mem : y ∈ piLpProdSet (fun _ : Fin 2 ↦ Set.Icc 0 T₂) :=
    Fin.forall_fin_two.mpr ⟨⟨hT₂.le, le_rfl⟩, ⟨le_rfl, hT₂.le⟩⟩
  have hy_ne : y ≠ 0 := fun heq ↦
    hT₂.ne' (hy0 ▸ congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq)
  have hlt := hstar.lt_of_ne hγ' hy_mem hy_ne
  dsimp only at hlt; rw [hy0, hy1] at hlt; simp at hlt

/-- Combined boundary statement at `T₁ = 0 < T₂`: `x ↦ Real.sqrt (x 0 * x 1)` is `0`-strongly star
quasiconvex on `[0, T₂]²` about `0`, yet fails `γ'`-strong star quasiconvexity for all `0 < γ'`. -/
theorem strongStarQuasiconvexOn_zero_sqrt_mul_Icc_and_not_pos {T₂ : ℝ} (hT₂ : 0 < T₂) :
    StrongStarQuasiconvexOn (piLpProdSet (fun _ : Fin 2 ↦ Set.Icc 0 T₂)) 0 0
        (fun x ↦ Real.sqrt (x 0 * x 1)) ∧
      ∀ γ' : ℝ, 0 < γ' →
        ¬ StrongStarQuasiconvexOn (piLpProdSet (fun _ : Fin 2 ↦ Set.Icc 0 T₂)) γ' 0
          (fun x ↦ Real.sqrt (x 0 * x 1)) :=
  ⟨strongStarQuasiconvexOn_zero_sqrt_mul_Icc hT₂.le,
    fun _ hγ' ↦ not_strongStarQuasiconvexOn_sqrt_mul_Icc_of_pos hT₂ hγ'⟩

/-- For every `0 ≤ T₁ < T₂`, the geometric mean `x ↦ Real.sqrt (x 0 * x 1)` fails to be
quasiconvex on `piLpProdSet (fun _ : Fin 2 ↦ Set.Icc T₁ T₂)`. -/
theorem not_quasiconvexOn_sqrt_mul_Icc {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT : T₁ < T₂) :
    ¬ QuasiconvexOn ℝ (piLpProdSet (fun _ : Fin 2 ↦ Set.Icc T₁ T₂))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (x 0 * x 1)) := by
  rw [quasiconvexOn_iff_le_max]; rintro ⟨_, hq⟩
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![T₁, T₂]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![T₂, T₁]
  have hx : x ∈ piLpProdSet (fun _ : Fin 2 ↦ Set.Icc T₁ T₂) :=
    Fin.forall_fin_two.mpr ⟨⟨le_rfl, hT.le⟩, ⟨hT.le, le_rfl⟩⟩
  have hy : y ∈ piLpProdSet (fun _ : Fin 2 ↦ Set.Icc T₁ T₂) :=
    Fin.forall_fin_two.mpr ⟨⟨hT.le, le_rfl⟩, ⟨le_rfl, hT.le⟩⟩
  have hle := hq hx hy (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hx0 : x 0 = T₁ := rfl; have hx1 : x 1 = T₂ := rfl
  have hy0 : y 0 = T₂ := rfl; have hy1 : y 1 = T₁ := rfl
  have hm0 : ((2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y) 0 = (T₁ + T₂) / 2 := by
    change 2⁻¹ * T₁ + 2⁻¹ * T₂ = (T₁ + T₂) / 2; ring
  have hm1 : ((2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y) 1 = (T₁ + T₂) / 2 := by
    change 2⁻¹ * T₂ + 2⁻¹ * T₁ = (T₁ + T₂) / 2; ring
  rw [hx0, hx1, hy0, hy1, hm0, hm1, mul_comm T₂ T₁, max_self,
    Real.sqrt_mul_self (by linarith)] at hle
  have hsq : ((T₁ + T₂) / 2) ^ 2 ≤ T₁ * T₂ := by
    nlinarith [Real.sq_sqrt (mul_nonneg hT₁ (hT₁.trans hT.le)), Real.sqrt_nonneg (T₁ * T₂)]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hT)]

private lemma not_weightedQuasiArithMean_eq_sqrt_mul_of_strictMonoOn {T₂ : ℝ} (hT₂ : 0 < T₂)
    {w : Fin 2 → ℝ} {f : ℝ → ℝ} (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (hf : StrictMonoOn f (Set.Icc 0 T₂))
    (hrep : ∀ x ∈ piLpProdSet (fun _ : Fin 2 ↦ Set.Icc 0 T₂),
      weightedQuasiArithMean (Set.Icc 0 T₂) f w x = Real.sqrt (x 0 * x 1)) : False := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, ∀ b ∉ f '' Set.Icc 0 T₂, genInv (Set.Icc 0 T₂) f b = c₀ :=
    ⟨_, fun _ hb ↦ Function.invFunOn_neg hb⟩
  obtain ⟨a, ha_pos, ha_le, ha_ne⟩ :
      ∃ a : ℝ, 0 < a ∧ a ≤ T₂ ∧ ∀ u ∈ Set.Ioo 0 a, u ≠ c₀ := by
    by_cases hc₀_pos : 0 < c₀
    · exact ⟨min T₂ c₀, lt_min hT₂ hc₀_pos, min_le_left _ _,
        fun u hu ↦ (hu.2.trans_le (min_le_right _ _)).ne⟩
    · exact ⟨T₂, hT₂, le_rfl, fun u hu ↦ (lt_of_le_of_lt (not_lt.mp hc₀_pos) hu.1).ne'⟩
  let u : ℕ → ℝ := Nat.rec (a / 2) fun _ r ↦ r ^ 2 / a
  have hu_mem : ∀ k : ℕ, u k ∈ Set.Ioo 0 a := fun k ↦ by
    induction k with
    | zero => exact ⟨half_pos ha_pos, half_lt_self ha_pos⟩
    | succ k ih =>
      exact ⟨div_pos (sq_pos_of_pos ih.1) ha_pos,
        (div_lt_iff₀ ha_pos).mpr (by nlinarith [ih.1, ih.2])⟩
  have hw01 : w 0 + w 1 = 1 := by rwa [Fin.sum_univ_two] at hw1
  have hw0_pos : 0 < w 0 := hw 0; have hw1_pos : 0 < w 1 := hw 1
  have hstep : ∀ k : ℕ, f a - f (u (k + 1)) = (w 0)⁻¹ * (f a - f (u k)) := fun k ↦ by
    let xk : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u (k + 1), a]
    have hxk : xk ∈ piLpProdSet (fun _ : Fin 2 ↦ Set.Icc 0 T₂) := Fin.forall_fin_two.mpr
      ⟨⟨(hu_mem (k + 1)).1.le, (hu_mem (k + 1)).2.le.trans ha_le⟩, ⟨ha_pos.le, ha_le⟩⟩
    have hprod : xk 0 * xk 1 = u k ^ 2 := div_mul_cancel₀ (u k ^ 2) ha_pos.ne'
    have hgen := hrep xk hxk
    rw [weightedQuasiArithMean_apply, Fin.sum_univ_two, hprod,
      Real.sqrt_sq (hu_mem k).1.le] at hgen
    change genInv (Set.Icc 0 T₂) f (w 0 * f (u (k + 1)) + w 1 * f a) = u k at hgen
    have hmem_im : w 0 * f (u (k + 1)) + w 1 * f a ∈ f '' Set.Icc 0 T₂ := by
      by_contra hnot; exact ha_ne (u k) (hu_mem k) (hgen.symm.trans (hc₀ _ hnot))
    have hfeq : f (u k) = w 0 * f (u (k + 1)) + w 1 * f a := by
      rw [← hgen, apply_genInv_self hmem_im]
    have hlin : w 0 * (f a - f (u (k + 1))) = f a - f (u k) := by
      linarith [show w 0 * f a + w 1 * f a = f a by rw [← add_mul, hw01, one_mul]]
    calc f a - f (u (k + 1)) = (w 0)⁻¹ * (w 0 * (f a - f (u (k + 1)))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hw0_pos.ne', one_mul]
      _ = (w 0)⁻¹ * (f a - f (u k)) := by rw [hlin]
  have hpow : ∀ k : ℕ, f a - f (u k) = ((w 0)⁻¹) ^ k * (f a - f (u 0)) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [hstep k, ih, pow_succ', mul_assoc]
  have hd_pos : 0 < f a - f (u 0) :=
    sub_pos.mpr (hf ⟨(hu_mem 0).1.le, (hu_mem 0).2.le.trans ha_le⟩ ⟨ha_pos.le, ha_le⟩ (hu_mem 0).2)
  have hδ_pos : 0 < (w 0)⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hw0_pos).mpr (by linarith))
  obtain ⟨k, hk⟩ := exists_nat_gt ((f a - f 0) / (f a - f (u 0)) / ((w 0)⁻¹ - 1))
  have hbern : 1 + (k : ℝ) * ((w 0)⁻¹ - 1) ≤ ((w 0)⁻¹) ^ k := by
    simpa [mul_comm] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ (w 0)⁻¹ - 1) k
  have hgt : f a - f 0 < ((w 0)⁻¹) ^ k * (f a - f (u 0)) :=
    (div_lt_iff₀ hd_pos).mp (lt_of_lt_of_le ((div_lt_iff₀ hδ_pos).mp hk) (by linarith))
  have hf0_lt : f 0 < f (u k) :=
    hf ⟨le_rfl, hT₂.le⟩ ⟨(hu_mem k).1.le, (hu_mem k).2.le.trans ha_le⟩ (hu_mem k).1
  linarith [hpow k]

/-- **Boundary Non-Representability at `T₁ = 0`**: for any `0 < T₂`, there exist no positive
weights `w : Fin 2 → ℝ` summing to `1` and strictly monotone or strictly antitone generator
`f : ℝ → ℝ` on `Set.Icc 0 T₂` representing `x ↦ Real.sqrt (x 0 * x 1)` as
`weightedQuasiArithMean (Set.Icc 0 T₂) f w` on `piLpProdSet (fun _ : Fin 2 ↦ Set.Icc 0 T₂)`. -/
theorem not_exists_weightedQuasiArithMean_eq_sqrt_mul {T₂ : ℝ} (hT₂ : 0 < T₂) :
    ¬ ∃ (w : Fin 2 → ℝ) (f : ℝ → ℝ),
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
        (StrictMonoOn f (Set.Icc 0 T₂) ∨ StrictAntiOn f (Set.Icc 0 T₂)) ∧
        ∀ x ∈ piLpProdSet (fun _ : Fin 2 ↦ Set.Icc 0 T₂),
          weightedQuasiArithMean (Set.Icc 0 T₂) f w x = Real.sqrt (x 0 * x 1) := by
  rintro ⟨w, f, hw, hw1, hmono | hanti, hrep⟩
  · exact not_weightedQuasiArithMean_eq_sqrt_mul_of_strictMonoOn hT₂ hw hw1 hmono hrep
  · exact not_weightedQuasiArithMean_eq_sqrt_mul_of_strictMonoOn hT₂ hw hw1
      (show StrictMonoOn (-f) (Set.Icc 0 T₂) from hanti.neg) fun x hx ↦ by
      rw [weightedQuasiArithMean_neg, hrep x hx]

end GeometricMeanWitnesses

end PaperLib.Convex

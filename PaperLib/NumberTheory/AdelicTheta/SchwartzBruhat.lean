/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import PaperLib.NumberTheory.AdelicTheta.AdelicHarmonic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact

/-!
# Global Adelic Schwartz–Bruhat Space `AdelicSchwartz K`

For a number field `K`, this module develops the global adelic Schwartz–Bruhat space
`AdelicSchwartz K = 𝓢(𝔸_K)`: its `ℂ`-module structure, Archimedean slices `archSlice`, pure
tensors `pureTensor` and `pureTensorZero`, finite coset decomposition
`AdelicSchwartz.exists_finite_coset_decomp`, continuity, integrability against `adelicHaar K`,
right idele scaling `AdelicSchwartz.mulAction`, and canonical LF-space boundedness
`AdelicSchwartz.IsBounded`.
-/

public section
noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory Measure Module NumberField
  NumberField.InfinitePlace NumberField.mixedEmbedding Set Topology
  TauCeti.GlobalNumberFields
open scoped ComplexConjugate ENNReal NNReal Pointwise Real RealInnerProductSpace
  SchwartzMap nonZeroDivisors NumberField.AdeleRing NumberField.AdelicTheta.Global

namespace NumberField.AdelicTheta.Global

/-- Classical `Fintype` instance on real infinite places of `K`. -/
noncomputable local instance instFintypeIsRealSB {K : Type*} [Field K] [NumberField K] :
    Fintype {w : InfinitePlace K // w.IsReal} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Classical `Fintype` instance on complex infinite places of `K`. -/
noncomputable local instance instFintypeIsComplexSB {K : Type*} [Field K] [NumberField K] :
    Fintype {w : InfinitePlace K // w.IsComplex} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-! ### Auxiliary lemmas -/

section Helpers

variable (K : Type*) [Field K] [NumberField K]

private abbrev idealSet (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Set (FiniteAdeleRing (𝓞 K) K) :=
  (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K))

private abbrev cosetSet (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (c : FiniteAdeleRing (𝓞 K) K) :
    Set (FiniteAdeleRing (𝓞 K) K) := c +ᵥ idealSet K I

variable {K}
private lemma isCompact_cosetSet (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (c : FiniteAdeleRing (𝓞 K) K) : IsCompact (cosetSet K I c) :=
  (isCompact_finiteIdealSubgroup K I).image (continuous_const_vadd c)

omit [NumberField K] in
private lemma ringEquiv_mixedSpace_homeomorph_symm (u : mixedSpace K) :
    InfiniteAdeleRing.ringEquiv_mixedSpace K
      ((InfiniteAdeleRing.homeomorphMixedSpace K).symm u) = u := by
  rw [InfiniteAdeleRing.homeomorphMixedSpace_symm_apply, RingEquiv.apply_symm_apply]

private lemma integral_adelicHaar_mul (f₁ : InfiniteAdeleRing K → ℂ)
    (f₂ : FiniteAdeleRing (𝓞 K) K → ℂ) :
    ∫ x : AdeleRing (𝓞 K) K, f₁ x.1 * f₂ x.2 ∂(adelicHaar K) =
      (∫ x₁, f₁ x₁ ∂(infAdeleHaar K)) * (∫ x₂, f₂ x₂ ∂(finAdeleHaar K)) :=
  integral_prod_mul (μ := infAdeleHaar K) (ν := finAdeleHaar K) f₁ f₂

private lemma idele_snd_mul_inv (g : IdeleGroup (𝓞 K) K) :
    (g : AdeleRing (𝓞 K) K).2 * ((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).2 = 1 :=
  congrArg Prod.snd (Units.mul_inv g)

private lemma adele_add_snd_mul (x g : AdeleRing (𝓞 K) K) (y : FiniteAdeleRing (𝓞 K) K) :
    let p : AdeleRing (𝓞 K) K := (x.1, x.2 + y)
    p * g = ((x * g).1, (x * g).2 + y * g.2) :=
  Prod.ext rfl (by change (x.2 + y) * g.2 = x.2 * g.2 + y * g.2; rw [add_mul])

private lemma fractionalIdeal_le_of_finiteIdealSubgroup_subset
    {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (h : idealSet K I ⊆ idealSet K J) :
    (I : FractionalIdeal (𝓞 K)⁰ K) ≤ J := fun q hq ↦
  (algebraMap_mem_finiteIdealSubgroup_iff K q J).mp
    (h ((algebraMap_mem_finiteIdealSubgroup_iff K q I).mpr hq))

/-- Product stability for fractional-ideal adele lattices: if `a ∈ finiteIdealSubgroup K A` and
`b ∈ finiteIdealSubgroup K B`, then `a * b ∈ finiteIdealSubgroup K (A * B)`. -/
theorem mul_mem_finiteIdealSubgroup {A B : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    {a b : FiniteAdeleRing (𝓞 K) K}
    (ha : a ∈ finiteIdealSubgroup K A) (hb : b ∈ finiteIdealSubgroup K B) :
    a * b ∈ finiteIdealSubgroup K (A * B) := by
  rw [mem_finiteIdealSubgroup]; intro v; rw [FiniteAdeleRing.mul_apply, map_mul]
  refine (mul_le_mul' ((mem_finiteIdealSubgroup K).mp ha v)
    ((mem_finiteIdealSubgroup K).mp hb v)).trans_eq ?_
  rw [← WithZero.exp_add, ← neg_add, Units.val_mul,
    FractionalIdeal.count_mul K v A.ne_zero B.ne_zero]

private lemma exists_common_level {I₁ J₁ I₂ J₂ : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (h₁ : (I₁ : FractionalIdeal (𝓞 K)⁰ K) ≤ J₁) :
    ∃ I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ, (I : FractionalIdeal (𝓞 K)⁰ K) ≤ J ∧
      (I : FractionalIdeal (𝓞 K)⁰ K) ≤ I₁ ∧ (I : FractionalIdeal (𝓞 K)⁰ K) ≤ I₂ ∧
      (J₁ : FractionalIdeal (𝓞 K)⁰ K) ≤ J ∧ (J₂ : FractionalIdeal (𝓞 K)⁰ K) ≤ J := by
  obtain ⟨I, hI⟩ := exists_finiteIdealSubgroup_subset_of_mem_nhds_zero K
    (((isOpen_finiteIdealSubgroup K I₁).inter (isOpen_finiteIdealSubgroup K I₂)).mem_nhds
      ⟨(finiteIdealSubgroup K I₁).zero_mem, (finiteIdealSubgroup K I₂).zero_mem⟩)
  obtain ⟨J, hJ⟩ := exists_subset_finiteIdealSubgroup_of_isCompact K
    ((isCompact_finiteIdealSubgroup K J₁).union (isCompact_finiteIdealSubgroup K J₂))
  have hII₁ := fractionalIdeal_le_of_finiteIdealSubgroup_subset (hI.trans Set.inter_subset_left)
  have hJ₁J := fractionalIdeal_le_of_finiteIdealSubgroup_subset (Set.subset_union_left.trans hJ)
  exact ⟨I, J, (hII₁.trans h₁).trans hJ₁J, hII₁,
    fractionalIdeal_le_of_finiteIdealSubgroup_subset (hI.trans Set.inter_subset_right), hJ₁J,
    fractionalIdeal_le_of_finiteIdealSubgroup_subset (Set.subset_union_right.trans hJ)⟩

private lemma norm_mul_le_mixedSpace_sb (a b : mixedSpace K) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [Prod.norm_def, max_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w ↦ ?_,
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w ↦ ?_⟩
  · rw [Prod.fst_mul, Pi.mul_apply, norm_mul]
    exact mul_le_mul ((norm_le_pi_norm a.1 w).trans (le_max_left _ _))
      ((norm_le_pi_norm b.1 w).trans (le_max_left _ _)) (norm_nonneg _) (norm_nonneg _)
  · rw [Prod.snd_mul, Pi.mul_apply, norm_mul]
    exact mul_le_mul ((norm_le_pi_norm a.2 w).trans (le_max_right _ _))
      ((norm_le_pi_norm b.2 w).trans (le_max_right _ _)) (norm_nonneg _) (norm_nonneg _)

private def mixedMulRightCLE (u : (mixedSpace K)ˣ) : mixedSpace K ≃L[ℝ] mixedSpace K :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ x * (u : mixedSpace K)
      invFun := fun x ↦ x * ((u⁻¹ : (mixedSpace K)ˣ) : mixedSpace K)
      map_add' := fun x y ↦ add_mul x y _, map_smul' := fun _ _ ↦ by simp
      left_inv := fun _ ↦ by simp [mul_assoc], right_inv := fun _ ↦ by simp [mul_assoc] }

private lemma seminorm_comp_mixedMulRightCLE_le (u : (mixedSpace K)ˣ) (k n : ℕ)
    (h : 𝓢(mixedSpace K, ℂ)) :
    SchwartzMap.seminorm ℝ k n
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (mixedMulRightCLE u) h) ≤
      ‖((u⁻¹ : (mixedSpace K)ˣ) : mixedSpace K)‖ ^ k *
        ‖(u : mixedSpace K)‖ ^ n * SchwartzMap.seminorm ℝ k n h := by
  refine SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity) fun x ↦ ?_
  have hop : ‖(mixedMulRightCLE u : mixedSpace K →L[ℝ] mixedSpace K)‖ ≤ ‖(u : mixedSpace K)‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
      change ‖y * (u : mixedSpace K)‖ ≤ ‖(u : mixedSpace K)‖ * ‖y‖
      rw [mul_comm ‖(u : mixedSpace K)‖]; exact norm_mul_le_mixedSpace_sb y (u : mixedSpace K)
  have hderiv :
      ‖iteratedFDeriv ℝ n ((h : mixedSpace K → ℂ) ∘ (mixedMulRightCLE u)) x‖ ≤
        ‖(u : mixedSpace K)‖ ^ n * ‖iteratedFDeriv ℝ n (h : mixedSpace K → ℂ) (x * u)‖ := by
    change ‖iteratedFDeriv ℝ n
      ((h : mixedSpace K → ℂ) ∘ (mixedMulRightCLE u : mixedSpace K →L[ℝ] mixedSpace K)) x‖ ≤ _
    rw [(mixedMulRightCLE u : mixedSpace K →L[ℝ] mixedSpace K).iteratedFDeriv_comp_right
      (h.smooth ⊤) x (i := n) (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hop n) (norm_nonneg _)
  have hx : ‖x‖ ≤ ‖((u⁻¹ : (mixedSpace K)ˣ) : mixedSpace K)‖ * ‖x * (u : mixedSpace K)‖ := by
    rw [mul_comm]; simpa [mul_assoc] using
      norm_mul_le_mixedSpace_sb (x * (u : mixedSpace K)) ((u⁻¹ : (mixedSpace K)ˣ) : mixedSpace K)
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n ((h : mixedSpace K → ℂ) ∘ (mixedMulRightCLE u)) x‖
      ≤ (‖((u⁻¹ : (mixedSpace K)ˣ) : mixedSpace K)‖ * ‖x * (u : mixedSpace K)‖) ^ k *
          (‖(u : mixedSpace K)‖ ^ n * ‖iteratedFDeriv ℝ n (h : mixedSpace K → ℂ) (x * u)‖) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) hx k) hderiv (norm_nonneg _) (by positivity)
    _ = ‖((u⁻¹ : (mixedSpace K)ˣ) : mixedSpace K)‖ ^ k * ‖(u : mixedSpace K)‖ ^ n *
          (‖x * (u : mixedSpace K)‖ ^ k *
            ‖iteratedFDeriv ℝ n (h : mixedSpace K → ℂ) (x * u)‖) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℝ k n h _) (by positivity)
end Helpers

/-! ### 1. Global Adelic Schwartz–Bruhat Space `AdelicSchwartz K` -/

/-- The global adelic Schwartz–Bruhat space `𝓢(𝔸_K)` of a number field `K`. -/
structure AdelicSchwartz (K : Type*) [Field K] [NumberField K] where
  /-- The underlying function `AdeleRing (𝓞 K) K → ℂ`. -/
  toFun : AdeleRing (𝓞 K) K → ℂ
  /-- Finite-adelic compact support and local constancy at some fractional-ideal level `I ≤ J`. -/
  exists_level : ∃ I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ, (I : FractionalIdeal (𝓞 K)⁰ K) ≤ J ∧
    (∀ x : AdeleRing (𝓞 K) K, x.2 ∉ finiteIdealSubgroup K J → toFun x = 0) ∧
    (∀ x : AdeleRing (𝓞 K) K, ∀ y ∈ finiteIdealSubgroup K I, toFun (x.1, x.2 + y) = toFun x)
  /-- Every Archimedean slice at a fixed finite adele is a Schwartz function on `mixedSpace K`. -/
  exists_archSlice : ∀ a : FiniteAdeleRing (𝓞 K) K, ∃ g : 𝓢(mixedSpace K, ℂ),
    ∀ x_inf : InfiniteAdeleRing K,
      toFun (x_inf, a) = g (InfiniteAdeleRing.ringEquiv_mixedSpace K x_inf)

section BasicAPI

variable {K : Type*} [Field K] [NumberField K]

/-- Function-like coercion on `AdelicSchwartz K`. -/
instance instFunLikeAdelicSchwartz : FunLike (AdelicSchwartz K) (AdeleRing (𝓞 K) K) ℂ where
  coe f := f.toFun; coe_injective f g h := by cases f; cases g; congr

/-- Two global adelic Schwartz–Bruhat functions are equal if they agree pointwise on `𝔸_K`. -/
@[ext] theorem AdelicSchwartz.ext {f g : AdelicSchwartz K} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- A pair `(I, J)` of invertible fractional ideals with `I ≤ J` is a *level* for `f` if `f` is
supported in `finiteIdealSubgroup K J` and invariant under `finiteIdealSubgroup K I`. -/
@[expose] def AdelicSchwartz.HasLevel (f : AdelicSchwartz K)
    (I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Prop :=
  (I : FractionalIdeal (𝓞 K)⁰ K) ≤ J ∧
  (∀ x : AdeleRing (𝓞 K) K, x.2 ∉ finiteIdealSubgroup K J → f x = 0) ∧
  (∀ x : AdeleRing (𝓞 K) K, ∀ y ∈ finiteIdealSubgroup K I, f (x.1, x.2 + y) = f x)

/-- Every global adelic Schwartz–Bruhat function admits a fractional-ideal level `(I, J)`. -/
theorem AdelicSchwartz.exists_hasLevel (f : AdelicSchwartz K) :
    ∃ I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ, f.HasLevel I J := f.exists_level

/-- Monotonicity of `AdelicSchwartz.HasLevel` upon shrinking `I` and enlarging `J`. -/
theorem AdelicSchwartz.hasLevel_mono {f : AdelicSchwartz K}
    {I J I' J' : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (h : f.HasLevel I J)
    (hI : (I' : FractionalIdeal (𝓞 K)⁰ K) ≤ I) (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) ≤ J') :
    f.HasLevel I' J' :=
  ⟨(hI.trans h.1).trans hJ,
    fun x hx ↦ h.2.1 x (fun hxJ ↦ hx (finiteIdealSubgroup_mono K hJ hxJ)),
    fun x y hy ↦ h.2.2 x y (finiteIdealSubgroup_mono K hI hy)⟩

/-- The Archimedean Schwartz slice of `f : AdelicSchwartz K` at a finite adele `a`. -/
def AdelicSchwartz.archSlice (f : AdelicSchwartz K) (a : FiniteAdeleRing (𝓞 K) K) :
    𝓢(mixedSpace K, ℂ) := (f.exists_archSlice a).choose

/-- Evaluating `f.archSlice a` along `ringEquiv_mixedSpace K x_inf` recovers `f (x_inf, a)`. -/
theorem AdelicSchwartz.archSlice_apply (f : AdelicSchwartz K)
    (a : FiniteAdeleRing (𝓞 K) K) (x_inf : InfiniteAdeleRing K) :
    f.archSlice a (InfiniteAdeleRing.ringEquiv_mixedSpace K x_inf) = f (x_inf, a) :=
  ((f.exists_archSlice a).choose_spec x_inf).symm

/-- Pointwise evaluation of `f.archSlice a` on `mixedSpace K`. -/
theorem AdelicSchwartz.archSlice_apply_mixed (f : AdelicSchwartz K)
    (a : FiniteAdeleRing (𝓞 K) K) (u : mixedSpace K) :
    f.archSlice a u = f ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm u, a) := by
  have h := f.archSlice_apply a ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm u)
  rwa [RingEquiv.apply_symm_apply] at h

/-- If `f` has level `(I, J)`, its Archimedean slice is invariant under finite-adelic translation
by `finiteIdealSubgroup K I`. -/
theorem AdelicSchwartz.archSlice_add_mem {f : AdelicSchwartz K}
    {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (h : f.HasLevel I J) (a : FiniteAdeleRing (𝓞 K) K)
    {y : FiniteAdeleRing (𝓞 K) K} (hy : y ∈ finiteIdealSubgroup K I) :
    f.archSlice (a + y) = f.archSlice a := by
  ext u; rw [archSlice_apply_mixed, archSlice_apply_mixed]
  exact h.2.2 ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm u, a) y hy

/-- If `f` has level `(I, J)`, its Archimedean slice vanishes outside `finiteIdealSubgroup K J`. -/
theorem AdelicSchwartz.archSlice_eq_zero_of_notMem {f : AdelicSchwartz K}
    {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (h : f.HasLevel I J)
    {a : FiniteAdeleRing (𝓞 K) K} (ha : a ∉ finiteIdealSubgroup K J) :
    f.archSlice a = 0 := by
  ext u; rw [archSlice_apply_mixed, _root_.zero_apply]
  exact h.2.1 ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm u, a) ha

/-! #### Vector-space structure -/

/-- The zero global adelic Schwartz–Bruhat function. -/
instance instZeroAdelicSchwartz : Zero (AdelicSchwartz K) where
  zero := ⟨0, ⟨1, 1, le_rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩, fun _ ↦ ⟨0, fun _ ↦ rfl⟩⟩

/-- Pointwise addition of global adelic Schwartz–Bruhat functions. -/
instance instAddAdelicSchwartz : Add (AdelicSchwartz K) where
  add f g :=
    ⟨fun x ↦ f x + g x, by
      obtain ⟨I₁, J₁, h₁⟩ := f.exists_hasLevel; obtain ⟨I₂, J₂, h₂⟩ := g.exists_hasLevel
      obtain ⟨I, J, hIJ, hI₁, hI₂, hJ₁, hJ₂⟩ := exists_common_level h₁.1
      have hf' := f.hasLevel_mono h₁ hI₁ hJ₁; have hg' := g.hasLevel_mono h₂ hI₂ hJ₂
      exact ⟨I, J, hIJ, fun x hx ↦ by rw [hf'.2.1 x hx, hg'.2.1 x hx, add_zero],
        fun x y hy ↦ by rw [hf'.2.2 x y hy, hg'.2.2 x y hy]⟩,
      fun a ↦ ⟨f.archSlice a + g.archSlice a, fun _ ↦ by
        rw [add_apply, f.archSlice_apply, g.archSlice_apply]⟩⟩

/-- Pointwise negation of global adelic Schwartz–Bruhat functions. -/
instance instNegAdelicSchwartz : Neg (AdelicSchwartz K) where
  neg f :=
    ⟨fun x ↦ -f x, by
      obtain ⟨I, J, h⟩ := f.exists_hasLevel
      exact ⟨I, J, h.1, fun x hx ↦ by rw [h.2.1 x hx, neg_zero],
        fun x y hy ↦ by rw [h.2.2 x y hy]⟩,
      fun a ↦ ⟨-f.archSlice a, fun _ ↦ by rw [_root_.neg_apply, f.archSlice_apply]⟩⟩

/-- Pointwise complex scalar multiplication on `AdelicSchwartz K`. -/
instance instSMulComplexAdelicSchwartz : SMul ℂ (AdelicSchwartz K) where
  smul c f :=
    ⟨fun x ↦ c * f x, by
      obtain ⟨I, J, h⟩ := f.exists_hasLevel
      exact ⟨I, J, h.1, fun x hx ↦ by rw [h.2.1 x hx, mul_zero],
        fun x y hy ↦ by rw [h.2.2 x y hy]⟩,
      fun a ↦ ⟨c • f.archSlice a, fun _ ↦ by
        rw [_root_.smul_apply, smul_eq_mul, f.archSlice_apply]⟩⟩

/-- Additive commutative group structure on `AdelicSchwartz K`. -/
instance instAddCommGroupAdelicSchwartz : AddCommGroup (AdelicSchwartz K) where
  add_assoc _ _ _ := AdelicSchwartz.ext fun _ ↦ add_assoc _ _ _
  zero_add _ := AdelicSchwartz.ext fun _ ↦ zero_add _
  add_zero _ := AdelicSchwartz.ext fun _ ↦ add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := AdelicSchwartz.ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := AdelicSchwartz.ext fun _ ↦ add_comm _ _

/-- Complex vector space structure on `AdelicSchwartz K`. -/
instance instModuleComplexAdelicSchwartz : Module ℂ (AdelicSchwartz K) where
  one_smul _ := AdelicSchwartz.ext fun _ ↦ one_mul _
  mul_smul _ _ _ := AdelicSchwartz.ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := AdelicSchwartz.ext fun _ ↦ mul_zero _
  smul_add _ _ _ := AdelicSchwartz.ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := AdelicSchwartz.ext fun _ ↦ add_mul _ _ _
  zero_smul _ := AdelicSchwartz.ext fun _ ↦ zero_mul _

/-- Pointwise evaluation of `(0 : AdelicSchwartz K)`. -/
@[simp] theorem AdelicSchwartz.zero_apply (x : AdeleRing (𝓞 K) K) :
    (0 : AdelicSchwartz K) x = 0 := rfl

/-- Pointwise evaluation of `f + g` in `AdelicSchwartz K`. -/
@[simp] theorem AdelicSchwartz.add_apply (f g : AdelicSchwartz K) (x : AdeleRing (𝓞 K) K) :
    (f + g) x = f x + g x := rfl

/-- Pointwise evaluation of `-f` in `AdelicSchwartz K`. -/
@[simp] theorem AdelicSchwartz.neg_apply (f : AdelicSchwartz K) (x : AdeleRing (𝓞 K) K) :
    (-f) x = -f x := rfl

/-- Pointwise evaluation of `f - g` in `AdelicSchwartz K`. -/
@[simp] theorem AdelicSchwartz.sub_apply (f g : AdelicSchwartz K) (x : AdeleRing (𝓞 K) K) :
    (f - g) x = f x - g x := by
  rw [sub_eq_add_neg, add_apply, neg_apply, sub_eq_add_neg]

/-- Pointwise evaluation of `c • f` in `AdelicSchwartz K`. -/
@[simp] theorem AdelicSchwartz.smul_apply (c : ℂ) (f : AdelicSchwartz K)
    (x : AdeleRing (𝓞 K) K) : (c • f) x = c * f x := rfl

/-- Pointwise evaluation of a finite sum in `AdelicSchwartz K`. -/
@[simp] theorem AdelicSchwartz.sum_apply {ι : Type*} (s : Finset ι) (f : ι → AdelicSchwartz K)
    (x : AdeleRing (𝓞 K) K) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (AddMonoidHom.mk' (fun g : AdelicSchwartz K ↦ g x) (fun _ _ ↦ rfl)) f s

/-- The Archimedean slice of `(0 : AdelicSchwartz K)` is `0`. -/
@[simp] theorem AdelicSchwartz.archSlice_zero (a : FiniteAdeleRing (𝓞 K) K) :
    (0 : AdelicSchwartz K).archSlice a = 0 := by ext u; simp [archSlice_apply_mixed]

/-- `AdelicSchwartz.archSlice` preserves addition. -/
@[simp] theorem AdelicSchwartz.archSlice_add (f g : AdelicSchwartz K)
    (a : FiniteAdeleRing (𝓞 K) K) :
    (f + g).archSlice a = f.archSlice a + g.archSlice a := by
  ext u; simp [archSlice_apply_mixed]

/-- `AdelicSchwartz.archSlice` preserves negation. -/
@[simp] theorem AdelicSchwartz.archSlice_neg (f : AdelicSchwartz K)
    (a : FiniteAdeleRing (𝓞 K) K) : (-f).archSlice a = -f.archSlice a := by
  ext u; simp [archSlice_apply_mixed]

/-- `AdelicSchwartz.archSlice` preserves subtraction. -/
@[simp] theorem AdelicSchwartz.archSlice_sub (f g : AdelicSchwartz K)
    (a : FiniteAdeleRing (𝓞 K) K) :
    (f - g).archSlice a = f.archSlice a - g.archSlice a := by
  ext u; simp [archSlice_apply_mixed]

/-- `AdelicSchwartz.archSlice` preserves complex scalar multiplication. -/
@[simp] theorem AdelicSchwartz.archSlice_smul (c : ℂ) (f : AdelicSchwartz K)
    (a : FiniteAdeleRing (𝓞 K) K) : (c • f).archSlice a = c • f.archSlice a := by
  ext u; simp [archSlice_apply_mixed]

/-- `AdelicSchwartz.archSlice` commutes with finite sums. -/
@[simp] theorem AdelicSchwartz.archSlice_sum {ι : Type*} (s : Finset ι)
    (f : ι → AdelicSchwartz K) (a : FiniteAdeleRing (𝓞 K) K) :
    (∑ i ∈ s, f i).archSlice a = ∑ i ∈ s, (f i).archSlice a :=
  map_sum (AddMonoidHom.mk' (fun g : AdelicSchwartz K ↦ g.archSlice a)
    (fun _ _ ↦ archSlice_add _ _ a)) f s

/-! #### Pure tensors -/
private lemma mem_cosetSet_iff (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (c x : FiniteAdeleRing (𝓞 K) K) :
    x ∈ cosetSet K I c ↔ x - c ∈ finiteIdealSubgroup K I :=
  ⟨fun ⟨z, hz, hzx⟩ ↦ by
      rw [← hzx]; simpa only [vadd_eq_add, add_sub_cancel_left] using SetLike.mem_coe.mp hz,
    fun hx ↦ ⟨x - c, SetLike.mem_coe.mpr hx, by simp [vadd_eq_add]⟩⟩

private lemma add_mem_cosetSet_iff {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (c x : FiniteAdeleRing (𝓞 K) K) {y : FiniteAdeleRing (𝓞 K) K}
    (hy : y ∈ finiteIdealSubgroup K I) :
    x + y ∈ cosetSet K I c ↔ x ∈ cosetSet K I c := by
  rw [mem_cosetSet_iff, mem_cosetSet_iff]
  exact ⟨fun hxy ↦ by
      rw [show x - c = (x + y - c) - y by abel]
      exact (finiteIdealSubgroup K I).sub_mem hxy hy,
    fun hx ↦ by
      rw [show x + y - c = (x - c) + y by abel]
      exact (finiteIdealSubgroup K I).add_mem hx hy⟩

/-- Elementary pure tensor in `AdelicSchwartz K`, sending `(x_inf, x_f)` to
`g (ringEquiv_mixedSpace K x_inf)` when `x_f ∈ c + finiteIdealSubgroup K I` and `0` otherwise. -/
def AdelicSchwartz.pureTensor (g : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (c : FiniteAdeleRing (𝓞 K) K) : AdelicSchwartz K where
  toFun x := g (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) *
    (cosetSet K I c).indicator (1 : FiniteAdeleRing (𝓞 K) K → ℂ) x.2
  exists_level := by
    obtain ⟨J, hJ⟩ := exists_subset_finiteIdealSubgroup_of_isCompact K
      ((isCompact_finiteIdealSubgroup K I).union (isCompact_cosetSet I c))
    refine ⟨I, J, fractionalIdeal_le_of_finiteIdealSubgroup_subset
      (Set.subset_union_left.trans hJ), fun x hx ↦ ?_, fun x y hy ↦ ?_⟩
    · simp [Set.indicator_of_notMem (fun hmem ↦ hx (hJ (Or.inr hmem)))]
    · have hiff := add_mem_cosetSet_iff c x.2 hy
      by_cases hx : x.2 ∈ cosetSet K I c
      · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mpr hx)]
      · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hiff.mp hx)]
  exists_archSlice a := by
    by_cases ha : a ∈ cosetSet K I c
    · exact ⟨g, fun _ ↦ by simp [Set.indicator_of_mem ha]⟩
    · exact ⟨0, fun _ ↦ by simp [Set.indicator_of_notMem ha]⟩

/-- Pure tensor supported on `finiteIdealSubgroup K I` centered at `0`. -/
def AdelicSchwartz.pureTensorZero (g : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : AdelicSchwartz K := AdelicSchwartz.pureTensor g I 0

/-- Unapplied definitional equality for `AdelicSchwartz.pureTensorZero`. -/
theorem AdelicSchwartz.pureTensorZero_def (g : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    AdelicSchwartz.pureTensorZero g I = AdelicSchwartz.pureTensor g I 0 := by
  rw [pureTensorZero]

/-- Pointwise evaluation of `AdelicSchwartz.pureTensor g I c`. -/
theorem AdelicSchwartz.pureTensor_apply (g : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (c : FiniteAdeleRing (𝓞 K) K) (x : AdeleRing (𝓞 K) K) :
    AdelicSchwartz.pureTensor g I c x = g (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) *
      (c +ᵥ (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K))).indicator
        (1 : FiniteAdeleRing (𝓞 K) K → ℂ) x.2 := by
  rw [pureTensor]; rfl

/-- Evaluation of `AdelicSchwartz.pureTensor g I c` on the coset `c + finiteIdealSubgroup K I`. -/
theorem AdelicSchwartz.pureTensor_apply_of_mem (g : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {c : FiniteAdeleRing (𝓞 K) K} {x : AdeleRing (𝓞 K) K}
    (hx : x.2 ∈ c +ᵥ (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K))) :
    AdelicSchwartz.pureTensor g I c x =
      g (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) := by
  simp [pureTensor_apply, Set.indicator_of_mem hx]

/-- `AdelicSchwartz.pureTensor g I c` vanishes outside the coset `c + finiteIdealSubgroup K I`. -/
theorem AdelicSchwartz.pureTensor_apply_of_notMem (g : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {c : FiniteAdeleRing (𝓞 K) K} {x : AdeleRing (𝓞 K) K}
    (hx : x.2 ∉ c +ᵥ (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K))) :
    AdelicSchwartz.pureTensor g I c x = 0 := by
  simp [pureTensor_apply, Set.indicator_of_notMem hx]

/-- Pointwise evaluation of `AdelicSchwartz.pureTensorZero g I`. -/
theorem AdelicSchwartz.pureTensorZero_apply (g : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x : AdeleRing (𝓞 K) K) :
    AdelicSchwartz.pureTensorZero g I x = g (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) *
      (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K)).indicator
        (1 : FiniteAdeleRing (𝓞 K) K → ℂ) x.2 := by
  simp [pureTensorZero, pureTensor_apply]

/-- On `c + finiteIdealSubgroup K I`, the Archimedean slice of `pureTensor g I c` equals `g`. -/
theorem AdelicSchwartz.pureTensor_archSlice_of_mem (g : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {c a : FiniteAdeleRing (𝓞 K) K}
    (ha : a ∈ c +ᵥ (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K))) :
    (AdelicSchwartz.pureTensor g I c).archSlice a = g := by
  ext u
  rw [archSlice_apply_mixed, pureTensor_apply_of_mem g I ha, RingEquiv.apply_symm_apply]

/-- Off `c + finiteIdealSubgroup K I`, the Archimedean slice of `pureTensor g I c` vanishes. -/
theorem AdelicSchwartz.pureTensor_archSlice_of_notMem (g : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {c a : FiniteAdeleRing (𝓞 K) K}
    (ha : a ∉ c +ᵥ (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K))) :
    (AdelicSchwartz.pureTensor g I c).archSlice a = 0 := by
  ext u; rw [archSlice_apply_mixed, pureTensor_apply_of_notMem g I ha, _root_.zero_apply]

/-- If `I ≤ J` and `c ∈ finiteIdealSubgroup K J`, then `pureTensor g I c` has level `(I, J)`. -/
theorem AdelicSchwartz.pureTensor_hasLevel (g : 𝓢(mixedSpace K, ℂ))
    {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (hIJ : (I : FractionalIdeal (𝓞 K)⁰ K) ≤ J)
    {c : FiniteAdeleRing (𝓞 K) K} (hc : c ∈ finiteIdealSubgroup K J) :
    (AdelicSchwartz.pureTensor g I c).HasLevel I J := by
  refine ⟨hIJ, fun x hx ↦ pureTensor_apply_of_notMem g I fun ⟨z, hz, hzx⟩ ↦ hx ?_,
    fun x y hy ↦ ?_⟩
  · rw [← hzx]; exact (finiteIdealSubgroup K J).add_mem hc
      (finiteIdealSubgroup_mono K hIJ (SetLike.mem_coe.mp hz))
  · have hiff := add_mem_cosetSet_iff c x.2 hy
    by_cases hx : x.2 ∈ cosetSet K I c
    · rw [pureTensor_apply_of_mem g I (hiff.mpr hx), pureTensor_apply_of_mem g I hx]
    · rw [pureTensor_apply_of_notMem g I (mt hiff.mp hx), pureTensor_apply_of_notMem g I hx]

/-! #### Finite coset decomposition -/

/-- For invertible fractional ideals `I ≤ J`, there exists a finite set `R ⊆ J` of global
elements representing the cosets of `finiteIdealSubgroup K I` in `finiteIdealSubgroup K J`. -/
theorem exists_finset_coset_reps {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hIJ : (I : FractionalIdeal (𝓞 K)⁰ K) ≤ J) :
    ∃ R : Finset K,
      (∀ q ∈ R, q ∈ (J : Set K)) ∧
      (R : Set K).PairwiseDisjoint
        (fun q ↦ algebraMap K (FiniteAdeleRing (𝓞 K) K) q +ᵥ
          (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K))) ∧
      (⋃ q ∈ R, algebraMap K (FiniteAdeleRing (𝓞 K) K) q +ᵥ
        (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K))) =
        (finiteIdealSubgroup K J : Set (FiniteAdeleRing (𝓞 K) K)) := by
  classical
  let ι := algebraMap K (FiniteAdeleRing (𝓞 K) K)
  have hsub := finiteIdealSubgroup_mono K hIJ
  have hcov : idealSet K J ⊆ ⋃ q ∈ (J : Set K), cosetSet K I (ι q) := by
    intro a ha
    obtain ⟨q, z, hz, hza⟩ := (FiniteAdeleRing.denseRange_algebraMap (𝓞 K) K).exists_mem_open
      ((isOpen_finiteIdealSubgroup K I).vadd a) ⟨a, 0, (finiteIdealSubgroup K I).zero_mem, by simp⟩
    have hza' : a + z = ι q := hza
    have hqJ : q ∈ (J : Set K) := by
      rw [← algebraMap_mem_finiteIdealSubgroup_iff K q J, ← hza']
      exact (finiteIdealSubgroup K J).add_mem ha (hsub hz)
    exact Set.mem_biUnion hqJ ⟨-z, (finiteIdealSubgroup K I).neg_mem hz,
      by change ι q + -z = a; rw [← hza']; abel⟩
  obtain ⟨F, hFJ, hFfin, hFcov⟩ := (isCompact_finiteIdealSubgroup K J).elim_finite_subcover_image
    (fun q _ ↦ (isOpen_finiteIdealSubgroup K I).vadd (ι q)) hcov
  let qmap : FiniteAdeleRing (𝓞 K) K → FiniteAdeleRing (𝓞 K) K ⧸ finiteIdealSubgroup K I :=
    QuotientAddGroup.mk
  let S := hFfin.toFinset.image (fun q ↦ qmap (ι q))
  let rep : {c // c ∈ S} → K := fun c ↦ (Finset.mem_image.mp c.2).choose
  have hrep_mem (c : {c // c ∈ S}) := (Finset.mem_image.mp c.2).choose_spec.1
  have hrep_eq (c : {c // c ∈ S}) : qmap (ι (rep c)) = c.1 :=
    (Finset.mem_image.mp c.2).choose_spec.2
  refine ⟨S.attach.image rep, fun q hq ↦ ?_, fun q₁ hq₁ q₂ hq₂ hne ↦ ?_,
    Set.Subset.antisymm ?_ ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hq; exact hFJ (hFfin.mem_toFinset.mp (hrep_mem c))
  · dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro a ha₁ ha₂
    obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq₁)
    obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq₂)
    apply hne
    have hq : qmap (ι (rep c₁)) = qmap (ι (rep c₂)) := by
      rw [QuotientAddGroup.eq]
      have : -ι (rep c₁) + ι (rep c₂) = (a - ι (rep c₁)) - (a - ι (rep c₂)) := by abel
      rw [this]; exact (finiteIdealSubgroup K I).sub_mem
        ((mem_cosetSet_iff I _ a).mp ha₁) ((mem_cosetSet_iff I _ a).mp ha₂)
    rw [show c₁ = c₂ from Subtype.ext (by rw [← hrep_eq c₁, ← hrep_eq c₂, hq])]
  · refine Set.iUnion₂_subset fun q hq a ⟨z, hz, hza⟩ ↦ ?_
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hq; rw [← hza]
    exact (finiteIdealSubgroup K J).add_mem ((algebraMap_mem_finiteIdealSubgroup_iff K _ J).mpr
      (hFJ (hFfin.mem_toFinset.mp (hrep_mem c)))) (hsub (SetLike.mem_coe.mp hz))
  · intro a ha
    obtain ⟨q, hqF, haq⟩ := Set.mem_iUnion₂.mp (hFcov ha)
    let c : {c // c ∈ S} := ⟨qmap (ι q), Finset.mem_image_of_mem _ (hFfin.mem_toFinset.mpr hqF)⟩
    refine Set.mem_biUnion (Finset.mem_image_of_mem rep (Finset.mem_attach S c)) ?_
    rw [mem_cosetSet_iff] at haq ⊢
    have : a - ι (rep c) = (a - ι q) + (-ι (rep c) + ι q) := by abel
    rw [this]; exact (finiteIdealSubgroup K I).add_mem haq (QuotientAddGroup.eq.mp (hrep_eq c))

/-- Decomposition of a global adelic Schwartz–Bruhat function `f` of level `(I, J)` as a finite
sum of pure tensors for any choice of disjoint coset representatives `R` covering
`finiteIdealSubgroup K J`. -/
theorem AdelicSchwartz.eq_sum_pureTensor_of_coset_reps (f : AdelicSchwartz K)
    {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (h : f.HasLevel I J) {R : Finset K}
    (hdisj : (R : Set K).PairwiseDisjoint
      (fun q ↦ algebraMap K (FiniteAdeleRing (𝓞 K) K) q +ᵥ
        (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K))))
    (hunion : (⋃ q ∈ R, algebraMap K (FiniteAdeleRing (𝓞 K) K) q +ᵥ
        (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K))) =
      (finiteIdealSubgroup K J : Set (FiniteAdeleRing (𝓞 K) K))) :
    f = ∑ q ∈ R, AdelicSchwartz.pureTensor (f.archSlice (algebraMap K (FiniteAdeleRing (𝓞 K) K) q))
      I (algebraMap K (FiniteAdeleRing (𝓞 K) K) q) := by
  classical
  ext x; rw [AdelicSchwartz.sum_apply]
  by_cases hxJ : x.2 ∈ finiteIdealSubgroup K J
  · have hxU : x.2 ∈ ⋃ q ∈ R, algebraMap K (FiniteAdeleRing (𝓞 K) K) q +ᵥ
        (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K)) := by
      rw [hunion]; exact hxJ
    obtain ⟨q₀, hq₀R, hxq₀⟩ := Set.mem_iUnion₂.mp hxU
    rw [Finset.sum_eq_single q₀]
    · rw [AdelicSchwartz.pureTensor_apply_of_mem _ I hxq₀, AdelicSchwartz.archSlice_apply]
      rcases hxq₀ with ⟨z, hz, hzx⟩
      conv_lhs => rw [show x = (x.1, algebraMap K _ q₀ + z) from Prod.ext rfl hzx.symm]
      exact h.2.2 (x.1, algebraMap K _ q₀) z (SetLike.mem_coe.mp hz)
    · exact fun q hqR hqq₀ ↦ AdelicSchwartz.pureTensor_apply_of_notMem _ I fun hxq ↦
        Set.disjoint_left.mp (hdisj hqR hq₀R hqq₀) hxq hxq₀
    · exact fun hnot ↦ absurd hq₀R hnot
  · rw [h.2.1 x hxJ]; symm
    refine Finset.sum_eq_zero fun q hqR ↦ AdelicSchwartz.pureTensor_apply_of_notMem _ I fun hxq ↦
      hxJ ?_
    change x.2 ∈ (finiteIdealSubgroup K J : Set (FiniteAdeleRing (𝓞 K) K))
    rw [← hunion]
    exact Set.mem_biUnion hqR hxq

/-- **Finite Coset Decomposition Theorem**: every `f : AdelicSchwartz K` with level `(I, J)`
decomposes as a finite sum of pure tensors over coset representatives `R ⊆ J`. -/
theorem AdelicSchwartz.exists_finite_coset_decomp (f : AdelicSchwartz K)
    {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (h : f.HasLevel I J) :
    ∃ R : Finset K,
      (∀ q ∈ R, q ∈ (J : Set K)) ∧
      (R : Set K).PairwiseDisjoint
        (fun q ↦ algebraMap K (FiniteAdeleRing (𝓞 K) K) q +ᵥ
          (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K))) ∧
      (⋃ q ∈ R, algebraMap K (FiniteAdeleRing (𝓞 K) K) q +ᵥ
        (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K))) =
        (finiteIdealSubgroup K J : Set (FiniteAdeleRing (𝓞 K) K)) ∧
      f = ∑ q ∈ R,
        AdelicSchwartz.pureTensor (f.archSlice (algebraMap K (FiniteAdeleRing (𝓞 K) K) q))
          I (algebraMap K (FiniteAdeleRing (𝓞 K) K) q) := by
  obtain ⟨R, hRJ, hdisj, hunion⟩ := exists_finset_coset_reps h.1
  exact ⟨R, hRJ, hdisj, hunion,
    AdelicSchwartz.eq_sum_pureTensor_of_coset_reps f h hdisj hunion⟩

/-! #### Continuity and integrability -/
private lemma continuous_pureTensor (g : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (c : FiniteAdeleRing (𝓞 K) K) :
    Continuous (AdelicSchwartz.pureTensor g I c) := by
  have hclopen : IsClopen (cosetSet K I c) :=
    ⟨(isCompact_cosetSet I c).isClosed, (isOpen_finiteIdealSubgroup K I).vadd c⟩
  rw [show (AdelicSchwartz.pureTensor g I c : AdeleRing (𝓞 K) K → ℂ) = _ from
    funext (AdelicSchwartz.pureTensor_apply g I c)]
  exact (g.continuous.comp ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp
    continuous_fst)).mul ((hclopen.continuous_indicator continuous_const).comp continuous_snd)

/-- Every global adelic Schwartz–Bruhat function is continuous. -/
theorem AdelicSchwartz.continuous (f : AdelicSchwartz K) : Continuous f := by
  obtain ⟨I, J, h⟩ := f.exists_hasLevel; obtain ⟨R, -, -, -, hf⟩ := f.exists_finite_coset_decomp h
  rw [hf]
  exact Finset.sum_induction _ (fun h : AdelicSchwartz K ↦ Continuous h)
    (fun _ _ ha hb ↦ ha.add hb) continuous_const fun q _ ↦ continuous_pureTensor _ I _

private lemma integrable_pureTensor (g : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (c : FiniteAdeleRing (𝓞 K) K) :
    Integrable (AdelicSchwartz.pureTensor g I c) (adelicHaar K) := by
  have hinf : Integrable (fun x : InfiniteAdeleRing K ↦
      g (InfiniteAdeleRing.ringEquiv_mixedSpace K x)) (infAdeleHaar K) := by
    have hdef : infAdeleHaar K = ((2 ^ nrComplexPlaces K : ℝ≥0) : ℝ≥0∞) •
        Measure.map (InfiniteAdeleRing.homeomorphMixedSpace K).symm volume := rfl
    rw [hdef]; refine Integrable.smul_measure ?_ ENNReal.coe_ne_top
    rw [(InfiniteAdeleRing.homeomorphMixedSpace K).symm.measurableEmbedding.integrable_map_iff]
    simpa only [Function.comp_def, ringEquiv_mixedSpace_homeomorph_symm] using g.integrable
  have hfin : Integrable ((cosetSet K I c).indicator (1 : FiniteAdeleRing (𝓞 K) K → ℂ))
      (finAdeleHaar K) :=
    (integrableOn_const (C := (1 : ℂ)) (hs := (isCompact_cosetSet I c).measure_lt_top.ne))
      |>.integrable_indicator ((isOpen_finiteIdealSubgroup K I).vadd c).measurableSet
  rw [show (AdelicSchwartz.pureTensor g I c : AdeleRing (𝓞 K) K → ℂ) = _ from
    funext (AdelicSchwartz.pureTensor_apply g I c)]
  exact hinf.mul_prod hfin

/-- Every global adelic Schwartz–Bruhat function is integrable with respect to `adelicHaar K`. -/
theorem AdelicSchwartz.integrable (f : AdelicSchwartz K) : Integrable f (adelicHaar K) := by
  obtain ⟨I, J, h⟩ := f.exists_hasLevel; obtain ⟨R, -, -, -, hf⟩ := f.exists_finite_coset_decomp h
  rw [hf, show (⇑(∑ q ∈ R, AdelicSchwartz.pureTensor
      (f.archSlice (algebraMap K (FiniteAdeleRing (𝓞 K) K) q))
      I (algebraMap K (FiniteAdeleRing (𝓞 K) K) q))) = _ from
    funext (AdelicSchwartz.sum_apply R _)]
  exact integrable_finsetSum R fun q _ ↦ integrable_pureTensor _ I _

/-- Integral of an elementary pure tensor with respect to `adelicHaar K`. -/
theorem integral_pureTensor (g : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (c : FiniteAdeleRing (𝓞 K) K) :
    ∫ x : AdeleRing (𝓞 K) K, AdelicSchwartz.pureTensor g I c x ∂(adelicHaar K) =
      ((2 ^ nrComplexPlaces K : ℂ) * ∫ u : mixedSpace K, g u) *
        ((finAdeleHaar K (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K))).toReal :
          ℂ) := by
  simp_rw [AdelicSchwartz.pureTensor_apply]
  rw [integral_adelicHaar_mul (fun x₁ ↦ g (InfiniteAdeleRing.ringEquiv_mixedSpace K x₁))
    ((cosetSet K I c).indicator (1 : FiniteAdeleRing (𝓞 K) K → ℂ))]
  congr 1
  · rw [integral_infAdeleHaar, Complex.real_smul]
    simp_rw [ringEquiv_mixedSpace_homeomorph_symm]; push_cast; rfl
  · rw [integral_indicator ((isOpen_finiteIdealSubgroup K I).vadd c).measurableSet]
    simp_rw [Pi.one_apply]
    rw [setIntegral_const, Measure.real_def, Complex.real_smul, mul_one]
    have himg : cosetSet K I c = ((-c) + ·) ⁻¹' idealSet K I := by
      ext x; rw [mem_cosetSet_iff, Set.mem_preimage, SetLike.mem_coe, show -c + x = x - c by abel]
    change ((finAdeleHaar K (cosetSet K I c)).toReal : ℂ) = _; rw [himg, measure_preimage_add]

/-! #### Right idele scaling action -/
private def ideleToMixedUnit : IdeleGroup (𝓞 K) K →* (mixedSpace K)ˣ :=
  (Units.map (InfiniteAdeleRing.ringEquiv_mixedSpace K).toMonoidHom).comp
    (Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)))

private lemma coe_ideleToMixedUnit (g : IdeleGroup (𝓞 K) K) :
    (ideleToMixedUnit g : mixedSpace K) =
      InfiniteAdeleRing.ringEquiv_mixedSpace K (g : AdeleRing (𝓞 K) K).1 := rfl

private lemma coe_ideleToMixedUnit_inv (g : IdeleGroup (𝓞 K) K) :
    (((ideleToMixedUnit g)⁻¹ : (mixedSpace K)ˣ) : mixedSpace K) =
      InfiniteAdeleRing.ringEquiv_mixedSpace K
        (((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).1) := by rw [← map_inv]; rfl

private lemma mulAction_hasLevel_aux (g : IdeleGroup (𝓞 K) K)
    {f : AdelicSchwartz K} {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (h : f.HasLevel I J) :
    let M := FiniteAdeleRing.toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 K) K g)
    ((M⁻¹ * I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≤
      ((M⁻¹ * J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ∧
    (∀ x : AdeleRing (𝓞 K) K, x.2 ∉ finiteIdealSubgroup K (M⁻¹ * J) →
      (fun z : AdeleRing (𝓞 K) K ↦ f (z * (g : AdeleRing (𝓞 K) K))) x = 0) ∧
    (∀ x : AdeleRing (𝓞 K) K, ∀ y ∈ finiteIdealSubgroup K (M⁻¹ * I),
      (fun z : AdeleRing (𝓞 K) K ↦ f (z * (g : AdeleRing (𝓞 K) K))) (x.1, x.2 + y) =
        (fun z : AdeleRing (𝓞 K) K ↦ f (z * (g : AdeleRing (𝓞 K) K))) x) := by
  let b := IdeleGroup.toFiniteIdele (𝓞 K) K g
  let M := FiniteAdeleRing.toFractionalIdeal b
  have hIJ : ((M⁻¹ * I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≤
      (M⁻¹ * J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) := by
    simp only [Units.val_mul]; exact mul_le_mul_right h.1 _
  refine ⟨hIJ, fun x hx ↦ ?_, fun x y hy ↦ ?_⟩
  · refine h.2.1 (x * (g : AdeleRing (𝓞 K) K)) fun hmem ↦ hx ?_
    have hmul := mul_finiteIdealSubgroup K b⁻¹ J; rw [map_inv] at hmul
    change x.2 ∈ (finiteIdealSubgroup K (M⁻¹ * J) : Set (FiniteAdeleRing (𝓞 K) K))
    rw [← hmul]
    change x.2 * (g : AdeleRing (𝓞 K) K).2 ∈ finiteIdealSubgroup K J at hmem
    rw [← IdeleGroup.coe_toFiniteIdele] at hmem
    exact ⟨x.2 * (b : FiniteAdeleRing (𝓞 K) K), hmem, by
      dsimp only; rw [mul_comm x.2, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_mul]⟩
  · have hyb : y * (b : FiniteAdeleRing (𝓞 K) K) ∈ finiteIdealSubgroup K I := by
      have hmul := mul_finiteIdealSubgroup K b (M⁻¹ * I)
      change (fun z ↦ (b : FiniteAdeleRing (𝓞 K) K) * z) '' idealSet K (M⁻¹ * I) =
        idealSet K (M * (M⁻¹ * I)) at hmul
      rw [mul_inv_cancel_left] at hmul
      have hmem : (b : FiniteAdeleRing (𝓞 K) K) * y ∈ idealSet K I := by
        rw [← hmul]; exact ⟨y, SetLike.mem_coe.mpr hy, rfl⟩
      rw [mul_comm] at hmem; exact SetLike.mem_coe.mp hmem
    let p : AdeleRing (𝓞 K) K := (x.1, x.2 + y)
    change f (p * (g : AdeleRing (𝓞 K) K)) = _
    rw [adele_add_snd_mul, ← IdeleGroup.coe_toFiniteIdele]
    exact h.2.2 (x * (g : AdeleRing (𝓞 K) K)) _ hyb

/-- Right multiplication action of `IdeleGroup (𝓞 K) K` on `AdelicSchwartz K`, sending `f` to
`x ↦ f (x * (g : AdeleRing (𝓞 K) K))`. -/
def AdelicSchwartz.mulAction (g : IdeleGroup (𝓞 K) K) (f : AdelicSchwartz K) :
    AdelicSchwartz K where
  toFun x := f (x * (g : AdeleRing (𝓞 K) K))
  exists_level := by
    obtain ⟨I, J, hf⟩ := f.exists_hasLevel
    exact ⟨_, _, mulAction_hasLevel_aux g hf⟩
  exists_archSlice a :=
    ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (mixedMulRightCLE (ideleToMixedUnit g))
      (f.archSlice (a * (g : AdeleRing (𝓞 K) K).2)), fun x_inf ↦ by
        rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
        change _ = f.archSlice _ (InfiniteAdeleRing.ringEquiv_mixedSpace K x_inf *
          InfiniteAdeleRing.ringEquiv_mixedSpace K (g : AdeleRing (𝓞 K) K).1)
        rw [← map_mul, f.archSlice_apply]; rfl⟩

/-- Pointwise evaluation of `f.mulAction g`. -/
@[simp] theorem AdelicSchwartz.mulAction_apply (g : IdeleGroup (𝓞 K) K) (f : AdelicSchwartz K)
    (x : AdeleRing (𝓞 K) K) : f.mulAction g x = f (x * (g : AdeleRing (𝓞 K) K)) := by
  rw [mulAction]; rfl

/-- If `f` has fractional-ideal level `(I, J)`, then `f.mulAction g` has level
`(M⁻¹ * I, M⁻¹ * J)` where `M` is the fractional ideal of the finite part of `g`. -/
theorem AdelicSchwartz.mulAction_hasLevel (g : IdeleGroup (𝓞 K) K)
    {f : AdelicSchwartz K} {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hf : f.HasLevel I J) :
    (f.mulAction g).HasLevel
      ((FiniteAdeleRing.toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 K) K g))⁻¹ * I)
      ((FiniteAdeleRing.toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 K) K g))⁻¹ * J) := by
  obtain ⟨h1, h2, h3⟩ := mulAction_hasLevel_aux g hf
  exact ⟨h1, fun x hx ↦ by rw [mulAction_apply]; exact h2 x hx,
    fun x y hy ↦ by rw [mulAction_apply, mulAction_apply]; exact h3 x y hy⟩

/-- Right multiplication by `1` acts as the identity on `AdelicSchwartz K`. -/
@[simp] theorem AdelicSchwartz.mulAction_one (f : AdelicSchwartz K) :
    f.mulAction 1 = f := by
  ext x; simp

/-- Composition law for right idele multiplication on `AdelicSchwartz K`. -/
theorem AdelicSchwartz.mulAction_mul (g₁ g₂ : IdeleGroup (𝓞 K) K) (f : AdelicSchwartz K) :
    f.mulAction (g₁ * g₂) = (f.mulAction g₂).mulAction g₁ := by
  ext x; simp [mul_assoc]

/-- Right idele multiplication preserves `0` in `AdelicSchwartz K`. -/
@[simp] theorem AdelicSchwartz.mulAction_zero (g : IdeleGroup (𝓞 K) K) :
    (0 : AdelicSchwartz K).mulAction g = 0 := by ext x; simp

/-- Right idele multiplication distributes over addition in `AdelicSchwartz K`. -/
@[simp] theorem AdelicSchwartz.mulAction_add (g : IdeleGroup (𝓞 K) K)
    (f₁ f₂ : AdelicSchwartz K) :
    (f₁ + f₂).mulAction g = f₁.mulAction g + f₂.mulAction g := by
  ext x; simp

/-- Right idele multiplication commutes with complex scalar multiplication. -/
@[simp] theorem AdelicSchwartz.mulAction_smul (g : IdeleGroup (𝓞 K) K) (c : ℂ)
    (f : AdelicSchwartz K) : (c • f).mulAction g = c • (f.mulAction g) := by
  ext x; simp

/-- Pointwise evaluation of the Archimedean slice of `f.mulAction g`. -/
@[simp] theorem AdelicSchwartz.mulAction_archSlice_apply (g : IdeleGroup (𝓞 K) K)
    (f : AdelicSchwartz K) (a : FiniteAdeleRing (𝓞 K) K) (u : mixedSpace K) :
    (f.mulAction g).archSlice a u =
      f.archSlice (a * (g : AdeleRing (𝓞 K) K).2)
        (u * InfiniteAdeleRing.ringEquiv_mixedSpace K (g : AdeleRing (𝓞 K) K).1) := by
  rw [archSlice_apply_mixed, mulAction_apply]
  let p : AdeleRing (𝓞 K) K := ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm u, a)
  have harg : p * (g : AdeleRing (𝓞 K) K) =
      ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
          (u * InfiniteAdeleRing.ringEquiv_mixedSpace K (g : AdeleRing (𝓞 K) K).1),
        a * (g : AdeleRing (𝓞 K) K).2) :=
    Prod.ext ((InfiniteAdeleRing.ringEquiv_mixedSpace K).injective (by
      change InfiniteAdeleRing.ringEquiv_mixedSpace K
          ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm u * (g : AdeleRing (𝓞 K) K).1) = _
      rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply])) rfl
  change f (p * (g : AdeleRing (𝓞 K) K)) = _; rw [harg, archSlice_apply_mixed]

private lemma mulAction_archSlice_eq_comp (g : IdeleGroup (𝓞 K) K) (f : AdelicSchwartz K)
    (a : FiniteAdeleRing (𝓞 K) K) :
    (f.mulAction g).archSlice a =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (mixedMulRightCLE (ideleToMixedUnit g))
        (f.archSlice (a * (g : AdeleRing (𝓞 K) K).2)) := by
  ext u; exact f.mulAction_archSlice_apply g a u

/-- Right multiplication by a global idele `g` as a `ℂ`-linear equivalence on
`AdelicSchwartz K`. -/
def AdelicSchwartz.mulActionLinearEquiv (g : IdeleGroup (𝓞 K) K) :
    AdelicSchwartz K ≃ₗ[ℂ] AdelicSchwartz K where
  toFun := AdelicSchwartz.mulAction g; invFun := AdelicSchwartz.mulAction g⁻¹
  map_add' := AdelicSchwartz.mulAction_add g; map_smul' := AdelicSchwartz.mulAction_smul g
  left_inv f := by rw [← mulAction_mul, inv_mul_cancel, mulAction_one]
  right_inv f := by rw [← mulAction_mul, mul_inv_cancel, mulAction_one]

/-- Applying `AdelicSchwartz.mulActionLinearEquiv g` agrees with `AdelicSchwartz.mulAction g`. -/
@[simp] theorem AdelicSchwartz.mulActionLinearEquiv_apply (g : IdeleGroup (𝓞 K) K)
    (f : AdelicSchwartz K) :
    AdelicSchwartz.mulActionLinearEquiv g f = f.mulAction g := by
  rw [mulActionLinearEquiv]; rfl

/-- Applying `(AdelicSchwartz.mulActionLinearEquiv g).symm` agrees with
`AdelicSchwartz.mulAction g⁻¹`. -/
@[simp] theorem AdelicSchwartz.mulActionLinearEquiv_symm_apply (g : IdeleGroup (𝓞 K) K)
    (f : AdelicSchwartz K) :
    (AdelicSchwartz.mulActionLinearEquiv g).symm f = f.mulAction g⁻¹ := by
  rw [mulActionLinearEquiv]; rfl

end BasicAPI

/-! ### 2. Canonical LF-Space Bounded Sets -/
section Bounded
variable {K : Type*} [Field K] [NumberField K]
/-- A subset `B ⊆ AdelicSchwartz K` is bounded in the canonical LF-space topology if all
elements share a common level `(I, J)` and all Archimedean slices are uniformly bounded in every
Schwartz seminorm. -/
@[expose] def AdelicSchwartz.IsBounded (B : Set (AdelicSchwartz K)) : Prop :=
  ∃ I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ, (∀ f ∈ B, f.HasLevel I J) ∧
    ∀ k n : ℕ, ∃ C : ℝ, ∀ f ∈ B, ∀ a : FiniteAdeleRing (𝓞 K) K,
      SchwartzMap.seminorm ℝ k n (f.archSlice a) ≤ C

/-- The empty subset of `AdelicSchwartz K` is bounded. -/
theorem AdelicSchwartz.isBounded_empty :
    AdelicSchwartz.IsBounded (∅ : Set (AdelicSchwartz K)) :=
  ⟨1, 1, fun _ h ↦ False.elim h, fun _ _ ↦ ⟨0, fun _ h ↦ False.elim h⟩⟩

/-- Any subset of a bounded set in `AdelicSchwartz K` is bounded. -/
theorem AdelicSchwartz.isBounded_subset {B₁ B₂ : Set (AdelicSchwartz K)}
    (hsub : B₁ ⊆ B₂) (hB₂ : AdelicSchwartz.IsBounded B₂) :
    AdelicSchwartz.IsBounded B₁ := by
  obtain ⟨I, J, hlev, hsem⟩ := hB₂
  refine ⟨I, J, fun f hf ↦ hlev f (hsub hf), fun k n ↦ ?_⟩
  obtain ⟨C, hC⟩ := hsem k n; exact ⟨C, fun f hf a ↦ hC f (hsub hf) a⟩

/-- The union of two bounded sets in `AdelicSchwartz K` is bounded. -/
theorem AdelicSchwartz.isBounded_union {B₁ B₂ : Set (AdelicSchwartz K)}
    (h₁ : AdelicSchwartz.IsBounded B₁) (h₂ : AdelicSchwartz.IsBounded B₂) :
    AdelicSchwartz.IsBounded (B₁ ∪ B₂) := by
  by_cases h1e : B₁ = ∅; · simpa [h1e] using h₂
  by_cases h2e : B₂ = ∅; · simpa [h2e] using h₁
  obtain ⟨f₁, hf₁⟩ := Set.nonempty_iff_ne_empty.mpr h1e
  obtain ⟨I₁, J₁, hlev₁, hsem₁⟩ := h₁; obtain ⟨I₂, J₂, hlev₂, hsem₂⟩ := h₂
  obtain ⟨I, J, -, hII₁, hII₂, hJ₁J, hJ₂J⟩ := exists_common_level (hlev₁ f₁ hf₁).1
  refine ⟨I, J, fun f hf ↦ hf.elim (fun h ↦ f.hasLevel_mono (hlev₁ f h) hII₁ hJ₁J)
      (fun h ↦ f.hasLevel_mono (hlev₂ f h) hII₂ hJ₂J), fun k n ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := hsem₁ k n; obtain ⟨C₂, hC₂⟩ := hsem₂ k n
  exact ⟨max C₁ C₂, fun f hf a ↦ hf.elim (fun h ↦ (hC₁ f h a).trans (le_max_left _ _))
    (fun h ↦ (hC₂ f h a).trans (le_max_right _ _))⟩

/-- Every singleton in `AdelicSchwartz K` is bounded. -/
theorem AdelicSchwartz.isBounded_singleton (f : AdelicSchwartz K) :
    AdelicSchwartz.IsBounded ({f} : Set (AdelicSchwartz K)) := by
  obtain ⟨I, J, h⟩ := f.exists_hasLevel
  obtain ⟨R, -, -, hunion, -⟩ := f.exists_finite_coset_decomp h
  refine ⟨I, J, fun g hg ↦ hg ▸ h, fun k n ↦
    ⟨∑ q ∈ R, SchwartzMap.seminorm ℝ k n
      (f.archSlice (algebraMap K (FiniteAdeleRing (𝓞 K) K) q)), fun _ hg a ↦ ?_⟩⟩
  rw [Set.mem_singleton_iff.mp hg]
  have hnn : ∀ q ∈ R, 0 ≤ SchwartzMap.seminorm ℝ k n
      (f.archSlice (algebraMap K (FiniteAdeleRing (𝓞 K) K) q)) := fun q _ ↦
    apply_nonneg (SchwartzMap.seminorm ℝ k n) _
  by_cases ha : a ∈ finiteIdealSubgroup K J
  · obtain ⟨q₀, hq₀R, z, hz, rfl⟩ := Set.mem_iUnion₂.mp (hunion.symm ▸ SetLike.mem_coe.mpr ha)
    change SchwartzMap.seminorm ℝ k n
      (f.archSlice (algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀ + z)) ≤ _
    rw [AdelicSchwartz.archSlice_add_mem h _ (SetLike.mem_coe.mp hz)]
    exact Finset.single_le_sum hnn hq₀R
  · rw [AdelicSchwartz.archSlice_eq_zero_of_notMem h ha, map_zero]
    exact Finset.sum_nonneg hnn

/-- The image of a bounded set of Schwartz–Bruhat functions under right multiplication by a
compact family of ideles is bounded. -/
theorem AdelicSchwartz.isBounded_image_mulAction_of_isCompact
    {W : Set (IdeleGroup (𝓞 K) K)} (hW : IsCompact W)
    {B : Set (AdelicSchwartz K)} (hB : AdelicSchwartz.IsBounded B) :
    AdelicSchwartz.IsBounded
      ((fun p : IdeleGroup (𝓞 K) K × AdelicSchwartz K ↦ p.2.mulAction p.1) '' (W ×ˢ B)) := by
  by_cases hWe : W = ∅; · simpa [hWe] using AdelicSchwartz.isBounded_empty (K := K)
  by_cases hBe : B = ∅; · simpa [hBe] using AdelicSchwartz.isBounded_empty (K := K)
  obtain ⟨g₀, hg₀⟩ := Set.nonempty_iff_ne_empty.mpr hWe
  obtain ⟨f₀, hf₀⟩ := Set.nonempty_iff_ne_empty.mpr hBe
  obtain ⟨I, J, hlev, hsem⟩ := hB
  obtain ⟨M₁, hM₁⟩ := exists_subset_finiteIdealSubgroup_of_isCompact K
    (hW.image (continuous_snd.comp (Units.continuous_val.comp continuous_inv)))
  obtain ⟨M₂, hM₂⟩ := exists_subset_finiteIdealSubgroup_of_isCompact K
    (hW.image (continuous_snd.comp Units.continuous_val))
  have h1mem : (1 : FiniteAdeleRing (𝓞 K) K) ∈ finiteIdealSubgroup K (M₂ * M₁) := by
    rw [← idele_snd_mul_inv g₀]
    exact mul_mem_finiteIdealSubgroup (hM₂ ⟨g₀, hg₀, rfl⟩) (hM₁ ⟨g₀, hg₀, rfl⟩)
  have hM₂M₁ : ((M₂⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≤ M₁ := by
    have h1le : (1 : FractionalIdeal (𝓞 K)⁰ K) ≤ (M₂ * M₁ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :=
      FractionalIdeal.one_le.mpr
        ((algebraMap_mem_finiteIdealSubgroup_iff K 1 (M₂ * M₁)).mp (by simpa using h1mem))
    have hmul := mul_le_mul_right h1le (M₂⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    rw [mul_one, Units.val_mul, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_mul] at hmul; exact hmul
  have hIJ' : ((I * M₂⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≤
      (J * M₁ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) := by
    simp only [Units.val_mul]; exact mul_le_mul' (hlev f₀ hf₀).1 hM₂M₁
  have hinf_cont : Continuous (fun g : IdeleGroup (𝓞 K) K ↦
      max ‖(ideleToMixedUnit g : mixedSpace K)‖
        ‖(((ideleToMixedUnit g)⁻¹ : (mixedSpace K)ˣ) : mixedSpace K)‖) := by
    simp_rw [coe_ideleToMixedUnit, coe_ideleToMixedUnit_inv]
    exact (continuous_norm.comp ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp
      (continuous_fst.comp Units.continuous_val))).max
      (continuous_norm.comp ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp
        (continuous_fst.comp (Units.continuous_val.comp continuous_inv))))
  obtain ⟨M_inf, hM_inf⟩ := (hW.image hinf_cont).isBounded.subset_closedBall 0
  have hbound_g (g : IdeleGroup (𝓞 K) K) (hg : g ∈ W) :
      max ‖(ideleToMixedUnit g : mixedSpace K)‖
        ‖(((ideleToMixedUnit g)⁻¹ : (mixedSpace K)ˣ) : mixedSpace K)‖ ≤ M_inf := by
    have hmem := hM_inf ⟨g, hg, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact (le_abs_self _).trans hmem
  have hM_inf_nonneg : 0 ≤ M_inf :=
    ((norm_nonneg _).trans (le_max_left _ _)).trans (hbound_g g₀ hg₀)
  refine ⟨I * M₂⁻¹, J * M₁, ?_, fun k n ↦ ?_⟩
  · rintro _ ⟨⟨g, f⟩, ⟨hg, hf⟩, rfl⟩
    refine ⟨hIJ', fun x hx ↦ (hlev f hf).2.1 (x * (g : AdeleRing (𝓞 K) K)) fun hmem ↦ hx ?_,
      fun x y hy ↦ ?_⟩
    · have hmul : (x.2 * (g : AdeleRing (𝓞 K) K).2) *
          ((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).2 = x.2 := by
        rw [mul_assoc, idele_snd_mul_inv g, mul_one]
      rw [← hmul]; exact mul_mem_finiteIdealSubgroup hmem (hM₁ ⟨g, hg, rfl⟩)
    · have hg2 : (g : AdeleRing (𝓞 K) K).2 ∈ finiteIdealSubgroup K M₂ := hM₂ ⟨g, hg, rfl⟩
      have hyb : y * (g : AdeleRing (𝓞 K) K).2 ∈ finiteIdealSubgroup K I := by
        simpa only [mul_assoc, inv_mul_cancel, mul_one] using
          mul_mem_finiteIdealSubgroup hy hg2
      let p : AdeleRing (𝓞 K) K := (x.1, x.2 + y)
      change f (p * (g : AdeleRing (𝓞 K) K)) = _
      rw [adele_add_snd_mul]; exact (hlev f hf).2.2 (x * (g : AdeleRing (𝓞 K) K)) _ hyb
  · obtain ⟨C, hC⟩ := hsem k n
    refine ⟨M_inf ^ k * M_inf ^ n * C, fun _ ⟨⟨g, f⟩, ⟨hg, hf⟩, hEq⟩ a ↦ ?_⟩
    rw [← hEq, mulAction_archSlice_eq_comp g f a]
    have hpow := mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) ((le_max_right _ _).trans (hbound_g g hg)) k)
      (pow_le_pow_left₀ (norm_nonneg _) ((le_max_left _ _).trans (hbound_g g hg)) n)
      (pow_nonneg (norm_nonneg _) n) (pow_nonneg hM_inf_nonneg k)
    exact (seminorm_comp_mixedMulRightCLE_le (ideleToMixedUnit g) k n _).trans
      (mul_le_mul hpow (hC f hf _) (apply_nonneg (SchwartzMap.seminorm ℝ k n) _)
        (mul_nonneg (pow_nonneg hM_inf_nonneg k) (pow_nonneg hM_inf_nonneg n)))

/-- Right multiplication by a fixed idele maps bounded sets to bounded sets. -/
theorem AdelicSchwartz.isBounded_mulAction_image (g : IdeleGroup (𝓞 K) K)
    {B : Set (AdelicSchwartz K)} (hB : AdelicSchwartz.IsBounded B) :
    AdelicSchwartz.IsBounded (AdelicSchwartz.mulAction g '' B) := by
  rw [show AdelicSchwartz.mulAction g '' B =
    (fun p : IdeleGroup (𝓞 K) K × AdelicSchwartz K ↦ p.2.mulAction p.1) '' ({g} ×ˢ B) by
      ext h; simp]
  exact AdelicSchwartz.isBounded_image_mulAction_of_isCompact isCompact_singleton hB

end Bounded

end NumberField.AdelicTheta.Global

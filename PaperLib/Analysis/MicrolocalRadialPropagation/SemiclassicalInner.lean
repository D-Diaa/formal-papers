module

public import PaperLib.Analysis.MicrolocalRadialPropagation.SemiclassicalChart

import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Conjugation, $\mathrm{Diff}_{\mathrm{b}}$ Commutators, and Global $\mathrm{b}$-Inner Product

This module develops the algebraic structure of smooth $\mathrm{b}$-differential operators
(`conjSmooth`, `conjVanishing`, `conjDeriv`, `lieDeriv`, `bDiffOpSubmodule_rec`,
`comm_mem_bDiffOpSubmodule`, `bDiffAlg`) and constructs the global Hermitian $\mathrm{b}$-inner
product `AdaptedAtlas.bInner` together with logarithmic chart change-of-variables
`AdaptedAtlas.bIntegral_eq_chart_integral_of_vanish` and the positive density weight
`AdaptedAtlas.bWeight`.

## Main declarations

- `Microlocal.SemiclassicalAnalysis.conjSmooth`, `Microlocal.SemiclassicalAnalysis.conjVanishing`,
  `Microlocal.SemiclassicalAnalysis.conjDeriv`, `Microlocal.SemiclassicalAnalysis.lieDeriv`,
  `Microlocal.SemiclassicalAnalysis.bVectorFieldOnVanishing_comm`,
  `Microlocal.SemiclassicalAnalysis.bDiffOpSubmodule_rec`,
  `Microlocal.SemiclassicalAnalysis.comm_eq_zero_of_mem_bDiffOpSubmodule_zero`,
  `Microlocal.SemiclassicalAnalysis.comm_mem_bDiffOpSubmodule`,
  `Microlocal.SemiclassicalAnalysis.bDiffAlg`.
- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bIntegral`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bInner`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.chartOverlap`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.chartTrans`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bWeight`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bIntegral_eq_chart_integral_of_vanish`.
-/

public section

noncomputable section

open Set Topology Filter MeasureTheory Finset
open scoped Manifold ContDiff SchwartzMap

namespace Microlocal

namespace SemiclassicalAnalysis

universe u

/-- A finite sum of functions smooth ($C^\infty$) on a set `s` is smooth on `s`. -/
lemma contMDiffOn_finset_sum {EM HM M ι F : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set M} {t : Finset ι}
    {f : ι → M → F} (hf : ∀ i ∈ t, ContMDiffOn I 𝓘(ℝ, F) ∞ (f i) s) :
    ContMDiffOn I 𝓘(ℝ, F) ∞ (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using contMDiffOn_const
  | @insert a t ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- A finite product of real-valued functions smooth ($C^\infty$) on a set `s` is smooth on `s`. -/
lemma contMDiffOn_finset_prod {EM HM M ι : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    {s : Set M} {t : Finset ι} {f : ι → M → ℝ}
    (hf : ∀ i ∈ t, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) s) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x ↦ ∏ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using contMDiffOn_const
  | @insert a t ha ih =>
    have hEq : (fun x ↦ ∏ i ∈ insert a t, f i x) = fun x ↦ f a x * ∏ i ∈ t, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Gluing smoothness ($C^\infty$) from two open sets covering a manifold `M`. -/
lemma contMDiff_of_open_cover_two {EM HM M F : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : ∀ x : M, x ∈ U ∨ x ∈ V) {f : M → F}
    (hfU : ContMDiffOn I 𝓘(ℝ, F) ∞ f U) (hfV : ContMDiffOn I 𝓘(ℝ, F) ∞ f V) :
    ContMDiff I 𝓘(ℝ, F) ∞ f := fun x ↦ by
  rcases hcov x with hx | hx
  · exact hfU.contMDiffAt (hU.mem_nhds hx)
  · exact hfV.contMDiffAt (hV.mem_nhds hx)

/-- The pointwise product of two complex Schwartz functions on $\mathbb{R}^d$ is Lebesgue
integrable. -/
lemma integrable_mul_of_schwartz {d : ℕ}
    (f g : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    Integrable (fun t ↦ f t * g t) (volume : Measure (TauCeti.CoordinateSpace d)) := by
  obtain ⟨C, hC⟩ := f.decay' 0 0
  refine g.integrable.bdd_mul (c := C) f.continuous.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  have ht := hC t
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at ht
  exact ht

/-- The pointwise Hermitian product $\overline{f} g$ of two complex Schwartz functions on
$\mathbb{R}^d$ is Lebesgue integrable. -/
lemma integrable_conj_mul_of_schwartz {d : ℕ}
    (f g : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    Integrable (fun t ↦ starRingEnd ℂ (f t) * g t)
      (volume : Measure (TauCeti.CoordinateSpace d)) := by
  obtain ⟨C, hC⟩ := f.decay' 0 0
  have hcont : Continuous (fun t ↦ starRingEnd ℂ (f t)) :=
    Complex.continuous_conj.comp f.continuous
  refine g.integrable.bdd_mul (c := C) hcont.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  have ht := hC t
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at ht
  rw [RCLike.norm_conj]
  exact ht

private lemma integrable_finset_sum_aux {α ι F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Linearity of the Bochner integral over a finite sum of integrable functions. -/
lemma integral_finset_sum_of_integrable {α ι F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    have ht_int : Integrable (fun x ↦ ∑ i ∈ t, f i x) μ :=
      integrable_finset_sum_aux t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hEq, integral_add (hf a (Finset.mem_insert_self a t)) ht_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-! ### Section 1: Conjugation, Lie Brackets, and $\mathrm{Diff}_{\mathrm{b}}$ Commutators -/

section BDiffAlgebra

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X]

/-- Pointwise complex conjugation on $C^\infty(X; \mathbb{C})$. -/
def conjSmooth (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun x ↦ starRingEnd ℂ (f x), Complex.conjCLE.contDiff.contMDiff.comp f.contMDiff⟩

@[simp] lemma conjSmooth_apply (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) (x : X) :
    conjSmooth f x = starRingEnd ℂ (f x) := by
  unfold conjSmooth; rfl

/-- Pointwise complex conjugation `conjSmooth` is an involution on $C^\infty(X; \mathbb{C})$. -/
@[simp] lemma conjSmooth_conjSmooth (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    conjSmooth (conjSmooth f) = f := by
  ext x; simp

/-- Additivity of `conjSmooth` on $C^\infty(X; \mathbb{C})$. -/
lemma conjSmooth_add (f g : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    conjSmooth (f + g) = conjSmooth f + conjSmooth g := by
  ext x; simp

/-- Multiplicativity of `conjSmooth` on $C^\infty(X; \mathbb{C})$. -/
lemma conjSmooth_mul (f g : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    conjSmooth (f * g) = conjSmooth f * conjSmooth g := by
  ext x; simp

/-- Conjugate-linearity of `conjSmooth` with respect to complex scalar multiplication. -/
lemma conjSmooth_smul (c : ℂ) (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    conjSmooth (c • f) = (starRingEnd ℂ c) • conjSmooth f := by
  ext x; simp

/-- Real-valued smooth functions are fixed by `conjSmooth`. -/
lemma conjSmooth_ofReal (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) :
    conjSmooth (ContMDiffMap.ofReal f) = ContMDiffMap.ofReal f := by
  ext x; simp

/-- Pointwise complex conjugation on $\dot{C}^\infty(X; \mathbb{C})$. -/
def conjVanishing {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (u : vanishingToInfiniteOrder ρ) :
    vanishingToInfiniteOrder ρ :=
  ⟨conjSmooth u.1, fun k ↦ by
    obtain ⟨v, hv⟩ := u.2 k
    refine ⟨conjSmooth v, ?_⟩
    ext x
    have hx := congrArg (fun g : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ ↦ starRingEnd ℂ (g x)) hv
    simpa [ContMDiffMap.coe_mul, ContMDiffMap.coe_pow] using hx⟩

@[simp] lemma conjVanishing_coe {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (u : vanishingToInfiniteOrder ρ) :
    (conjVanishing u).1 = conjSmooth u.1 := by
  unfold conjVanishing; rfl

/-- Complex-conjugate $\mathbb{C}$-derivation $\overline{V}(f) = \overline{V(\overline{f})}$. -/
def conjDeriv
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun f := conjSmooth (V (conjSmooth f))
  map_add' f g := by rw [conjSmooth_add, map_add, conjSmooth_add]
  map_smul' c f := by
    rw [conjSmooth_smul, V.map_smul, conjSmooth_smul, RingHom.id_apply, Complex.conj_conj]
  map_one_eq_zero' := by
    change conjSmooth (V (conjSmooth 1)) = 0
    have h1 : conjSmooth (1 : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) = 1 := by ext x; simp
    rw [h1, V.map_one_eq_zero]
    ext x; simp
  leibniz' f g := by
    change conjSmooth (V (conjSmooth (f * g))) =
      f • conjSmooth (V (conjSmooth g)) + g • conjSmooth (V (conjSmooth f))
    rw [conjSmooth_mul, V.leibniz, conjSmooth_add]
    simp only [smul_eq_mul, conjSmooth_mul, conjSmooth_conjSmooth]

@[simp] lemma conjDeriv_apply
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) (x : X) :
    conjDeriv V f x = starRingEnd ℂ (V (conjSmooth f) x) := by
  unfold conjDeriv; exact conjSmooth_apply (V (conjSmooth f)) x

/-- The complex-conjugate derivation `conjDeriv V` of a $\mathrm{b}$-vector field is again a
$\mathrm{b}$-vector field. -/
lemma isBVectorField_conjDeriv {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    {V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯}
    (hV : IsBVectorField ρ V) :
    IsBVectorField ρ (conjDeriv V) := by
  obtain ⟨g, hg⟩ := hV
  refine ⟨conjSmooth g, ?_⟩
  ext x
  have hx := congrArg (fun h : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ ↦ starRingEnd ℂ (h x)) hg
  simp only [conjDeriv_apply, conjSmooth_ofReal, ContMDiffMap.coe_mul, Pi.mul_apply,
    conjSmooth_apply] at hx ⊢
  simpa using hx

/-- Lie bracket $[V, W] = V \circ W - W \circ V$ of smooth complex derivations on $X$. -/
def lieDeriv
    (V W : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun f := V (W f) - W (V f)
  map_add' f g := by simp only [map_add]; abel
  map_smul' c f := by
    rw [W.map_smul, V.map_smul, V.map_smul, W.map_smul, RingHom.id_apply, smul_sub]
  map_one_eq_zero' := by simp [V.map_one_eq_zero, W.map_one_eq_zero]
  leibniz' f g := by
    change V (W (f * g)) - W (V (f * g)) =
      f • (V (W g) - W (V g)) + g • (V (W f) - W (V f))
    ext x
    simp only [V.leibniz, W.leibniz, map_add, smul_eq_mul, ContMDiffMap.coe_sub,
      ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
    ring

@[simp] lemma lieDeriv_apply
    (V W : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    lieDeriv V W f = V (W f) - W (V f) := by
  unfold lieDeriv; rfl

/-- The Lie bracket `lieDeriv V W` of two $\mathrm{b}$-vector fields is again a
$\mathrm{b}$-vector field. -/
lemma isBVectorField_lieDeriv {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    {V W : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯}
    (hV : IsBVectorField ρ V) (hW : IsBVectorField ρ W) :
    IsBVectorField ρ (lieDeriv V W) := by
  obtain ⟨g₁, hg₁⟩ := hV
  obtain ⟨g₂, hg₂⟩ := hW
  refine ⟨V g₂ - W g₁, ?_⟩
  rw [lieDeriv_apply, hg₁, hg₂, V.leibniz, W.leibniz, hg₁, hg₂]
  simp only [smul_eq_mul]
  ring

/-- The operator commutator of two $\mathrm{b}$-vector fields acting on $\dot{C}^\infty(X;
\mathbb{C})$ equals the action of their Lie bracket `lieDeriv V W`. -/
theorem bVectorFieldOnVanishing_comm {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    (V W : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hV : IsBVectorField ρ V) (hW : IsBVectorField ρ W) :
    (bVectorFieldOnVanishing ρ V hV).comp (bVectorFieldOnVanishing ρ W hW) -
      (bVectorFieldOnVanishing ρ W hW).comp (bVectorFieldOnVanishing ρ V hV) =
      bVectorFieldOnVanishing ρ (lieDeriv V W) (isBVectorField_lieDeriv hV hW) := by
  ext u x
  simp [bVectorFieldOnVanishing_apply, lieDeriv_apply]

/-- Structural induction principle on `bDiffOpSubmodule ρ k` avoiding cross-file unfolding. -/
theorem bDiffOpSubmodule_rec {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    (P : (k : ℕ) → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) → Prop)
    (hzero : ∀ k, P k 0)
    (hadd : ∀ k A B, P k A → P k B → P k (A + B))
    (hsmul : ∀ k (c : ℂ) A, P k A → P k (c • A))
    (hmul : ∀ f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯, P 0 (mulOnVanishing ρ f))
    (hmono : ∀ k A, A ∈ bDiffOpSubmodule ρ k → P k A → P (k + 1) A)
    (hstep : ∀ k
      (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
      (hV : IsBVectorField ρ V) Q,
      Q ∈ bDiffOpSubmodule ρ k → P k Q → P (k + 1) ((bVectorFieldOnVanishing ρ V hV).comp Q)) :
    ∀ {k : ℕ} {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      A ∈ bDiffOpSubmodule ρ k → P k A := by
  intro k
  induction k with
  | zero =>
    intro A hA
    refine Submodule.span_induction (p := fun A _ ↦ P 0 A) ?_ (hzero 0)
      (fun _ _ _ _ h1 h2 ↦ hadd 0 _ _ h1 h2) (fun c _ _ h1 ↦ hsmul 0 c _ h1) hA
    rintro _ ⟨f, rfl⟩
    exact hmul f
  | succ k ih =>
    intro A hA
    rcases Submodule.mem_sup.mp hA with ⟨A₁, hA₁, A₂, hA₂, rfl⟩
    refine hadd (k + 1) A₁ A₂ (hmono k A₁ hA₁ (ih hA₁)) ?_
    refine Submodule.span_induction (p := fun B _ ↦ P (k + 1) B) ?_ (hzero (k + 1))
      (fun _ _ _ _ h1 h2 ↦ hadd (k + 1) _ _ h1 h2) (fun c _ _ h1 ↦ hsmul (k + 1) c _ h1) hA₂
    rintro _ ⟨V, hV, Q, hQ, rfl⟩
    exact hstep k V hV Q hQ (ih hQ)

private lemma comm_comp_left {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A B C : E →ₗ[ℂ] E) :
    (A.comp B).comp C - C.comp (A.comp B) =
      A.comp (B.comp C - C.comp B) + (A.comp C - C.comp A).comp B := by
  ext x
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub]
  abel

private lemma comm_comp_right {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A B C : E →ₗ[ℂ] E) :
    A.comp (B.comp C) - (B.comp C).comp A =
      (A.comp B - B.comp A).comp C + B.comp (A.comp C - C.comp A) := by
  ext x
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub]
  abel

/-- Any two order-$0$ $\mathrm{b}$-differential operators commute on $\dot{C}^\infty(X;
\mathbb{C})$. -/
theorem comm_eq_zero_of_mem_bDiffOpSubmodule_zero {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    {P Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ 0) (hQ : Q ∈ bDiffOpSubmodule ρ 0) :
    P.comp Q - Q.comp P = 0 := by
  refine Submodule.span_induction
    (p := fun P _ ↦ P.comp Q - Q.comp P = 0) ?_ (by simp)
    (fun A B _ _ hA hB ↦ by
      have : (A + B).comp Q - Q.comp (A + B) = (A.comp Q - Q.comp A) + (B.comp Q - Q.comp B) := by
        ext x; simp; abel
      rw [this, hA, hB, add_zero])
    (fun c A _ hA ↦ by
      have : (c • A).comp Q - Q.comp (c • A) = c • (A.comp Q - Q.comp A) := by
        ext x; simp [smul_sub]
      rw [this, hA, smul_zero]) hP
  rintro _ ⟨f, rfl⟩
  refine Submodule.span_induction
    (p := fun Q _ ↦ (mulOnVanishing ρ f).comp Q - Q.comp (mulOnVanishing ρ f) = 0) ?_ (by simp)
    (fun A B _ _ hA hB ↦ by
      have : (mulOnVanishing ρ f).comp (A + B) - (A + B).comp (mulOnVanishing ρ f) =
          ((mulOnVanishing ρ f).comp A - A.comp (mulOnVanishing ρ f)) +
          ((mulOnVanishing ρ f).comp B - B.comp (mulOnVanishing ρ f)) := by
        ext x; simp; abel
      rw [this, hA, hB, add_zero])
    (fun c A _ hA ↦ by
      have : (mulOnVanishing ρ f).comp (c • A) - (c • A).comp (mulOnVanishing ρ f) =
          c • ((mulOnVanishing ρ f).comp A - A.comp (mulOnVanishing ρ f)) := by
        ext x; simp [smul_sub]
      rw [this, hA, smul_zero]) hQ
  rintro _ ⟨g, rfl⟩
  rw [← mulOnVanishing_mul, ← mulOnVanishing_mul, mul_comm, sub_self]

private lemma comm_mul_mem_bDiffOpSubmodule {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) {l : ℕ}
    {Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hQ : Q ∈ bDiffOpSubmodule ρ l) :
    (mulOnVanishing ρ f).comp Q - Q.comp (mulOnVanishing ρ f) ∈
      bDiffOpSubmodule ρ (l - 1) := by
  refine bDiffOpSubmodule_rec
    (fun k Q ↦ (mulOnVanishing ρ f).comp Q - Q.comp (mulOnVanishing ρ f) ∈
      bDiffOpSubmodule ρ (k - 1))
    (fun k ↦ by simp)
    (fun k A B hA hB ↦ by
      have : (mulOnVanishing ρ f).comp (A + B) - (A + B).comp (mulOnVanishing ρ f) =
          ((mulOnVanishing ρ f).comp A - A.comp (mulOnVanishing ρ f)) +
          ((mulOnVanishing ρ f).comp B - B.comp (mulOnVanishing ρ f)) := by
        ext x; simp; abel
      rw [this]; exact Submodule.add_mem _ hA hB)
    (fun k c A hA ↦ by
      have : (mulOnVanishing ρ f).comp (c • A) - (c • A).comp (mulOnVanishing ρ f) =
          c • ((mulOnVanishing ρ f).comp A - A.comp (mulOnVanishing ρ f)) := by
        ext x; simp [smul_sub]
      rw [this]; exact Submodule.smul_mem _ c hA)
    (fun g ↦ by
      rw [← mulOnVanishing_mul, ← mulOnVanishing_mul, mul_comm, sub_self]
      exact Submodule.zero_mem _)
    (fun k A _ hA ↦ bDiffOpSubmodule_mono ρ (by omega) hA)
    (fun k V hV R hR hRcomm ↦ by
      rw [comm_comp_right]
      have h1 : (mulOnVanishing ρ f).comp (bVectorFieldOnVanishing ρ V hV) -
          (bVectorFieldOnVanishing ρ V hV).comp (mulOnVanishing ρ f) =
          -(mulOnVanishing ρ (V f)) := by
        rw [← bVectorFieldOnVanishing_comm_mulOnVanishing ρ V hV f, neg_sub]
      rw [h1]
      have hterm1 : (-(mulOnVanishing ρ (V f))).comp R ∈ bDiffOpSubmodule ρ k := by
        have hm := comp_mem_bDiffOpSubmodule ρ
          ((bDiffOpSubmodule ρ 0).neg_mem (mulOnVanishing_mem_bDiffOpSubmodule ρ (V f))) hR
        simpa using hm
      have hterm2 : (bVectorFieldOnVanishing ρ V hV).comp
          ((mulOnVanishing ρ f).comp R - R.comp (mulOnVanishing ρ f)) ∈
            bDiffOpSubmodule ρ k := by
        cases k with
        | zero =>
          rw [comm_eq_zero_of_mem_bDiffOpSubmodule_zero
            (mulOnVanishing_mem_bDiffOpSubmodule ρ f) hR, LinearMap.comp_zero]
          exact Submodule.zero_mem _
        | succ k' =>
          have hm := comp_mem_bDiffOpSubmodule ρ
            (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV) hRcomm
          simpa [Nat.add_comm] using hm
      simpa using Submodule.add_mem _ hterm1 hterm2) hQ

private lemma comm_bVectorField_mem_bDiffOpSubmodule {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hV : IsBVectorField ρ V) {l : ℕ}
    {Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hQ : Q ∈ bDiffOpSubmodule ρ l) :
    (bVectorFieldOnVanishing ρ V hV).comp Q - Q.comp (bVectorFieldOnVanishing ρ V hV) ∈
      bDiffOpSubmodule ρ l := by
  refine bDiffOpSubmodule_rec
    (fun k Q ↦ (bVectorFieldOnVanishing ρ V hV).comp Q -
      Q.comp (bVectorFieldOnVanishing ρ V hV) ∈ bDiffOpSubmodule ρ k)
    (fun k ↦ by simp)
    (fun k A B hA hB ↦ by
      have : (bVectorFieldOnVanishing ρ V hV).comp (A + B) -
          (A + B).comp (bVectorFieldOnVanishing ρ V hV) =
          ((bVectorFieldOnVanishing ρ V hV).comp A - A.comp (bVectorFieldOnVanishing ρ V hV)) +
          ((bVectorFieldOnVanishing ρ V hV).comp B - B.comp (bVectorFieldOnVanishing ρ V hV)) := by
        ext x; simp; abel
      rw [this]; exact Submodule.add_mem _ hA hB)
    (fun k c A hA ↦ by
      have : (bVectorFieldOnVanishing ρ V hV).comp (c • A) -
          (c • A).comp (bVectorFieldOnVanishing ρ V hV) =
          c • ((bVectorFieldOnVanishing ρ V hV).comp A -
            A.comp (bVectorFieldOnVanishing ρ V hV)) := by
        ext x; simp [smul_sub]
      rw [this]; exact Submodule.smul_mem _ c hA)
    (fun f ↦ by
      rw [bVectorFieldOnVanishing_comm_mulOnVanishing]
      exact mulOnVanishing_mem_bDiffOpSubmodule ρ (V f))
    (fun k A _ hA ↦ bDiffOpSubmodule_mono ρ (Nat.le_succ k) hA)
    (fun k W hW R hR hRcomm ↦ by
      rw [comm_comp_right, bVectorFieldOnVanishing_comm]
      have hterm1 : (bVectorFieldOnVanishing ρ (lieDeriv V W)
          (isBVectorField_lieDeriv hV hW)).comp R ∈ bDiffOpSubmodule ρ (k + 1) := by
        have hm := comp_mem_bDiffOpSubmodule ρ
          (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ _ (isBVectorField_lieDeriv hV hW)) hR
        simpa [Nat.add_comm] using hm
      have hterm2 : (bVectorFieldOnVanishing ρ W hW).comp
          ((bVectorFieldOnVanishing ρ V hV).comp R - R.comp (bVectorFieldOnVanishing ρ V hV)) ∈
            bDiffOpSubmodule ρ (k + 1) := by
        have hm := comp_mem_bDiffOpSubmodule ρ
          (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ W hW) hRcomm
        simpa [Nat.add_comm] using hm
      exact Submodule.add_mem _ hterm1 hterm2) hQ

/-- Order-drop theorem for commutators of $\mathrm{b}$-differential operators:
$[\mathrm{Diff}_{\mathrm{b}}^k(X), \mathrm{Diff}_{\mathrm{b}}^l(X)] \subseteq
\mathrm{Diff}_{\mathrm{b}}^{k + l - 1}(X)$. -/
theorem comm_mem_bDiffOpSubmodule {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} {k l : ℕ}
    {P Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ k) (hQ : Q ∈ bDiffOpSubmodule ρ l) :
    P.comp Q - Q.comp P ∈ bDiffOpSubmodule ρ (k + l - 1) := by
  refine bDiffOpSubmodule_rec
    (fun j P ↦ P.comp Q - Q.comp P ∈ bDiffOpSubmodule ρ (j + l - 1))
    (fun j ↦ by simp)
    (fun j A B hA hB ↦ by
      have : (A + B).comp Q - Q.comp (A + B) = (A.comp Q - Q.comp A) + (B.comp Q - Q.comp B) := by
        ext x; simp; abel
      rw [this]; exact Submodule.add_mem _ hA hB)
    (fun j c A hA ↦ by
      have : (c • A).comp Q - Q.comp (c • A) = c • (A.comp Q - Q.comp A) := by
        ext x; simp [smul_sub]
      rw [this]; exact Submodule.smul_mem _ c hA)
    (fun f ↦ by simpa using comm_mul_mem_bDiffOpSubmodule f hQ)
    (fun j A _ hA ↦ bDiffOpSubmodule_mono ρ (by omega) hA)
    (fun j V hV R hR hRcomm ↦ by
      rw [comm_comp_left]
      have hterm1 : (bVectorFieldOnVanishing ρ V hV).comp (R.comp Q - Q.comp R) ∈
          bDiffOpSubmodule ρ (j + 1 + l - 1) := by
        by_cases hjl : j + l = 0
        · have hj0 : j = 0 := by omega
          have hl0 : l = 0 := by omega
          subst hj0; subst hl0
          rw [comm_eq_zero_of_mem_bDiffOpSubmodule_zero hR hQ, LinearMap.comp_zero]
          exact Submodule.zero_mem _
        · have hm := comp_mem_bDiffOpSubmodule ρ
            (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV) hRcomm
          exact bDiffOpSubmodule_mono ρ (by omega) hm
      have hterm2 : ((bVectorFieldOnVanishing ρ V hV).comp Q -
          Q.comp (bVectorFieldOnVanishing ρ V hV)).comp R ∈
            bDiffOpSubmodule ρ (j + 1 + l - 1) := by
        have hm := comp_mem_bDiffOpSubmodule ρ
          (comm_bVectorField_mem_bDiffOpSubmodule V hV hQ) hR
        exact bDiffOpSubmodule_mono ρ (by omega) hm
      exact Submodule.add_mem _ hterm1 hterm2) hP

/-- The $\mathbb{C}$-submodule $\mathrm{Diff}_{\mathrm{b}}(X) = \bigcup_k
\mathrm{Diff}_{\mathrm{b}}^k(X)$ of all smooth $\mathrm{b}$-differential operators. -/
def bDiffAlg (ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) :
    Submodule ℂ (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :=
  ⨆ k : ℕ, bDiffOpSubmodule ρ k

/-- Membership in `bDiffAlg ρ` is equivalent to membership in `bDiffOpSubmodule ρ k` for some
order `k : ℕ`. -/
lemma mem_bDiffAlg_iff {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
    {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ} :
    P ∈ bDiffAlg ρ ↔ ∃ k : ℕ, P ∈ bDiffOpSubmodule ρ k := by
  unfold bDiffAlg
  exact Submodule.mem_iSup_of_directed _ fun i j ↦
    ⟨max i j, bDiffOpSubmodule_mono ρ (le_max_left i j),
      bDiffOpSubmodule_mono ρ (le_max_right i j)⟩

end BDiffAlgebra

/-! ### Section 2: Global $\mathrm{b}$-Integral, Inner Product, and Chart Change of Variables -/

namespace AdaptedAtlas

section BInnerAndChangeOfVars

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (A : AdaptedAtlas ρ)

/-- Global $\mathrm{b}$-integral built by summing logarithmic chart integrals against the
partition of unity $\sum_j \chi_j^2 = 1$. -/
def bIntegral (F : X → ℂ) : ℂ :=
  ∑ j : Fin A.card, ∫ t, A.chartExt j (fun x ↦ ((A.chi j x : ℂ) ^ 2) * F x) t

/-- Global Hermitian $\mathrm{b}$-inner product on $\dot{C}^\infty(X; \mathbb{C})$, conjugate-linear
in the first argument and $\mathbb{C}$-linear in the second. -/
def bInner (u v : vanishingToInfiniteOrder ρ) : ℂ :=
  A.bIntegral (fun x ↦ starRingEnd ℂ (u.1 x) * v.1 x)

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
/-- Definitional expansion of `bIntegral F` as a sum of partition-weighted chart integrals. -/
lemma bIntegral_eq (F : X → ℂ) :
    A.bIntegral F =
      ∑ j : Fin A.card, ∫ t, A.chartExt j (fun x ↦ ((A.chi j x : ℂ) ^ 2) * F x) t := by
  unfold bIntegral; rfl

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
/-- Definitional expansion of `bInner u v` as the $\mathrm{b}$-integral of $\overline{u} v$. -/
lemma bInner_eq (u v : vanishingToInfiniteOrder ρ) :
    A.bInner u v = A.bIntegral (fun x ↦ starRingEnd ℂ (u.1 x) * v.1 x) := by
  unfold bInner; rfl

omit [T2Space X] in
/-- Expresses `bInner u v` as the sum of $L^2(\mathbb{R}^{n+1})$ inner products of the Schwartz
chart pullbacks `chiPullback j u` and `chiPullback j v`. -/
lemma bInner_eq_sum_integral (u v : vanishingToInfiniteOrder ρ) :
    A.bInner u v =
      ∑ j : Fin A.card, ∫ t, starRingEnd ℂ (A.chiPullback j u t) * A.chiPullback j v t := by
  unfold bInner bIntegral
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; funext t
  by_cases ht : t ∈ A.chartDom j
  · simp only [A.chartExt_apply_of_mem _ ht, A.chiPullback_apply, ContMDiffMap.ofReal_apply,
      Pi.mul_apply, map_mul, Complex.conj_ofReal]
    ring
  · simp [ht]

omit [T2Space X] in
/-- Additivity of `bInner` in its first argument. -/
lemma bInner_add_left (u₁ u₂ v : vanishingToInfiniteOrder ρ) :
    A.bInner (u₁ + u₂) v = A.bInner u₁ v + A.bInner u₂ v := by
  rw [A.bInner_eq_sum_integral, A.bInner_eq_sum_integral, A.bInner_eq_sum_integral,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_add (integrable_conj_mul_of_schwartz _ _) (integrable_conj_mul_of_schwartz _ _)]
  congr 1; funext t
  simp only [map_add, add_apply, add_mul]

omit [T2Space X] in
/-- Conjugate-linearity of `bInner` in its first argument. -/
lemma bInner_smul_left (c : ℂ) (u v : vanishingToInfiniteOrder ρ) :
    A.bInner (c • u) v = starRingEnd ℂ c * A.bInner u v := by
  rw [A.bInner_eq_sum_integral, A.bInner_eq_sum_integral, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_const_mul]
  congr 1; funext t
  simp only [map_smul, smul_apply, smul_eq_mul, map_mul, mul_assoc]

omit [T2Space X] in
/-- Additivity of `bInner` in its second argument. -/
lemma bInner_add_right (u v₁ v₂ : vanishingToInfiniteOrder ρ) :
    A.bInner u (v₁ + v₂) = A.bInner u v₁ + A.bInner u v₂ := by
  rw [A.bInner_eq_sum_integral, A.bInner_eq_sum_integral, A.bInner_eq_sum_integral,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_add (integrable_conj_mul_of_schwartz _ _) (integrable_conj_mul_of_schwartz _ _)]
  congr 1; funext t
  simp only [map_add, add_apply, mul_add]

omit [T2Space X] in
/-- Complex-linearity of `bInner` in its second argument. -/
lemma bInner_smul_right (c : ℂ) (u v : vanishingToInfiniteOrder ρ) :
    A.bInner u (c • v) = c * A.bInner u v := by
  rw [A.bInner_eq_sum_integral, A.bInner_eq_sum_integral, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_const_mul]
  congr 1; funext t
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

omit [T2Space X] in
/-- Vanishing of `bInner 0 v`. -/
lemma bInner_zero_left (v : vanishingToInfiniteOrder ρ) : A.bInner 0 v = 0 := by
  simpa using A.bInner_smul_left 0 0 v

omit [T2Space X] in
/-- Vanishing of `bInner u 0`. -/
lemma bInner_zero_right (u : vanishingToInfiniteOrder ρ) : A.bInner u 0 = 0 := by
  simpa using A.bInner_smul_right 0 u 0

omit [T2Space X] in
/-- Compatibility of `bInner` with subtraction in its first argument. -/
lemma bInner_sub_left (u₁ u₂ v : vanishingToInfiniteOrder ρ) :
    A.bInner (u₁ - u₂) v = A.bInner u₁ v - A.bInner u₂ v := by
  rw [sub_eq_add_neg, A.bInner_add_left, show -u₂ = (-1 : ℂ) • u₂ by simp, A.bInner_smul_left]
  simp [sub_eq_add_neg]

omit [T2Space X] in
/-- Compatibility of `bInner` with subtraction in its second argument. -/
lemma bInner_sub_right (u v₁ v₂ : vanishingToInfiniteOrder ρ) :
    A.bInner u (v₁ - v₂) = A.bInner u v₁ - A.bInner u v₂ := by
  rw [sub_eq_add_neg, A.bInner_add_right, show -v₂ = (-1 : ℂ) • v₂ by simp, A.bInner_smul_right]
  simp [sub_eq_add_neg]

omit [T2Space X] in
/-- Positive-definiteness of `bInner`: if `A.bInner u u = 0`, then `u = 0`. -/
lemma bInner_self_eq_zero {u : vanishingToInfiniteOrder ρ} (hu : A.bInner u u = 0) : u = 0 := by
  rw [A.bInner_eq_sum_integral] at hu
  have hreal : ∑ j : Fin A.card, ∫ t, ‖A.chiPullback j u t‖ ^ 2 = 0 := by
    have hcast :
        ((∑ j : Fin A.card, ∫ t, ‖A.chiPullback j u t‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_sum]
      refine Eq.trans ?_ hu
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change Complex.ofRealLI (∫ t, ‖A.chiPullback j u t‖ ^ 2) = _
      rw [← Complex.ofRealLI.integral_comp_comm]
      congr 1; funext t
      simp only [Complex.ofRealLI_apply, Complex.conj_mul', ← Complex.ofReal_pow]
    exact Complex.ofReal_eq_zero.mp hcast
  have hzero : ∀ j : Fin A.card, ∫ t, ‖A.chiPullback j u t‖ ^ 2 = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      integral_nonneg fun t ↦ sq_nonneg _).mp hreal j (Finset.mem_univ j)
  refine A.chiPullback_injective fun j ↦ ?_
  have hint : Integrable (fun t ↦ ‖A.chiPullback j u t‖ ^ 2)
      (volume : Measure (TauCeti.CoordinateSpace (n + 1))) := by
    have h1 := (integrable_conj_mul_of_schwartz (A.chiPullback j u) (A.chiPullback j u)).norm
    refine h1.congr (.of_forall fun t ↦ ?_)
    dsimp only
    rw [norm_mul, RCLike.norm_conj, sq]
  have hae : (fun t ↦ ‖A.chiPullback j u t‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun t ↦ sq_nonneg _) hint).mp (hzero j)
  have hcont : Continuous (fun t ↦ ‖A.chiPullback j u t‖ ^ 2) :=
    (A.chiPullback j u).continuous.norm.pow 2
  have hall : (fun t ↦ ‖A.chiPullback j u t‖ ^ 2) = 0 :=
    (hcont.ae_eq_iff_eq volume continuous_zero).mp hae
  ext t
  have ht : ‖A.chiPullback j u t‖ ^ 2 = 0 := congrFun hall t
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ht)

omit [T2Space X] in
/-- Non-degeneracy of `bInner`: elements of $\dot{C}^\infty(X; \mathbb{C})$ having identical
inner products against all test functions are equal. -/
lemma bInner_eq_right_of_forall {v₁ v₂ : vanishingToInfiniteOrder ρ}
    (h : ∀ u : vanishingToInfiniteOrder ρ, A.bInner u v₁ = A.bInner u v₂) : v₁ = v₂ := by
  have h0 : A.bInner (v₁ - v₂) (v₁ - v₂) = 0 := by
    rw [A.bInner_sub_right, h (v₁ - v₂), sub_self]
  exact sub_eq_zero.mp (A.bInner_self_eq_zero h0)

/-- Open logarithmic overlap domain $\Omega_{ij} = \{t \in \Omega_i \mid \mathrm{chartPt}_i(t) \in
W_j\} \subseteq \mathbb{R}^{n+1}$. -/
def chartOverlap (i j : Fin A.card) : Set (TauCeti.CoordinateSpace (n + 1)) :=
  A.chartDom i ∩ A.chartPt i ⁻¹' A.chartOpen j

/-- Logarithmic chart transition map $T_{ji} : \Omega_{ij} \to \Omega_{ji}$. -/
def chartTrans (j i : Fin A.card) (t : TauCeti.CoordinateSpace (n + 1)) :
    TauCeti.CoordinateSpace (n + 1) :=
  A.chartMapInv j (A.extChart j (A.chartPt i t))

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
/-- Membership characterization of the logarithmic overlap domain `chartOverlap i j`. -/
lemma mem_chartOverlap_iff {i j : Fin A.card} {t : TauCeti.CoordinateSpace (n + 1)} :
    t ∈ A.chartOverlap i j ↔ t ∈ A.chartDom i ∧ A.chartPt i t ∈ A.chartOpen j :=
  Iff.rfl

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
/-- Definitional unfolding of the logarithmic chart transition map `chartTrans j i t`. -/
lemma chartTrans_eq (j i : Fin A.card) (t : TauCeti.CoordinateSpace (n + 1)) :
    A.chartTrans j i t = A.chartMapInv j (A.extChart j (A.chartPt i t)) := by
  unfold chartTrans; rfl

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
/-- Continuity of `chartPt i` on the logarithmic chart domain `chartDom i`. -/
lemma continuousOn_chartPt (i : Fin A.card) : ContinuousOn (A.chartPt i) (A.chartDom i) := by
  have hEq : A.chartPt i = (A.extChart i).symm ∘ A.chartMap i := funext (A.chartPt_eq i)
  rw [hEq]
  exact ((continuousOn_extChartAt_symm (A.center i)).mono (A.box_subset_target i)).comp
    (A.contDiff_chartMap i).continuous.continuousOn fun _ ht ↦ (A.mem_chartDom_iff i).mp ht

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
/-- The logarithmic overlap domain `chartOverlap i j` is open in $\mathbb{R}^{n+1}$. -/
lemma isOpen_chartOverlap (i j : Fin A.card) : IsOpen (A.chartOverlap i j) :=
  (A.continuousOn_chartPt i).isOpen_inter_preimage (A.isOpen_chartDom i) (A.isOpen_chartOpen j)

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
/-- Compatibility of `chartTrans j i` with manifold points on `chartOverlap i j`. -/
lemma chartPt_chartTrans {i j : Fin A.card} {t : TauCeti.CoordinateSpace (n + 1)}
    (ht : t ∈ A.chartOverlap i j) :
    A.chartPt j (A.chartTrans j i t) = A.chartPt i t := by
  rw [A.chartTrans_eq]
  exact A.chartPt_chartMapInv ht.2 (A.chartPt_isInteriorPoint ht.1)

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
/-- The transition map `chartTrans j i` sends `chartOverlap i j` into `chartOverlap j i`. -/
lemma chartTrans_mem {i j : Fin A.card} {t : TauCeti.CoordinateSpace (n + 1)}
    (ht : t ∈ A.chartOverlap i j) :
    A.chartTrans j i t ∈ A.chartOverlap j i := by
  refine ⟨?_, ?_⟩
  · rw [A.chartTrans_eq]
    exact A.chartMapInv_mem_chartDom ht.2 (A.chartPt_isInteriorPoint ht.1)
  · change A.chartPt j (A.chartTrans j i t) ∈ A.chartOpen i
    rw [A.chartPt_chartTrans ht]
    exact A.chartPt_mem_chartOpen ht.1

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
/-- Inverse law `chartTrans i j (chartTrans j i t) = t` on `chartOverlap i j`. -/
lemma chartTrans_chartTrans {i j : Fin A.card} {t : TauCeti.CoordinateSpace (n + 1)}
    (ht : t ∈ A.chartOverlap i j) :
    A.chartTrans i j (A.chartTrans j i t) = t := by
  rw [A.chartTrans_eq i j, A.chartPt_chartTrans ht, A.extChart_chartPt ht.1, A.chartMapInv_chartMap]

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
/-- Injectivity of `chartTrans j i` on `chartOverlap i j`. -/
lemma chartTrans_injOn (i j : Fin A.card) : Set.InjOn (A.chartTrans j i) (A.chartOverlap i j) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have h := congrArg (A.chartTrans i j) heq
  rwa [A.chartTrans_chartTrans ht₁, A.chartTrans_chartTrans ht₂] at h

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
/-- The image of `chartOverlap i j` under `chartTrans j i` equals `chartOverlap j i`. -/
lemma image_chartTrans_chartOverlap (i j : Fin A.card) :
    A.chartTrans j i '' A.chartOverlap i j = A.chartOverlap j i := by
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩; exact A.chartTrans_mem ht
  · intro hw
    exact ⟨A.chartTrans i j w, A.chartTrans_mem hw, A.chartTrans_chartTrans hw⟩

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (n + 1)) ∞ X] in
private lemma fderiv_chartMapInv_single (j : Fin A.card)
    {w : TauCeti.CoordinateSpace (n + 1)} (hw0 : 0 < w 0) (a : Fin (n + 1)) :
    fderiv ℝ (A.chartMapInv j) w (EuclideanSpace.single a (1 : ℝ)) =
      (A.bScale j w a)⁻¹ • EuclideanSpace.single a (1 : ℝ) := by
  let u := A.chartMapInv j w
  have hu : A.chartMap j u = w := A.chartMap_chartMapInv j hw0
  have hopen : IsOpen {z : TauCeti.CoordinateSpace (n + 1) | 0 < z 0} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous
  have hd_inv : HasFDerivAt (A.chartMapInv j) (fderiv ℝ (A.chartMapInv j) w) (A.chartMap j u) := by
    rw [hu]
    exact (((A.contDiffOn_chartMapInv j).differentiableOn (by simp) w hw0).differentiableAt
      (hopen.mem_nhds hw0)).hasFDerivAt
  have hd_map : HasFDerivAt (A.chartMap j) (fderiv ℝ (A.chartMap j) u) u :=
    ((A.contDiff_chartMap j).differentiable (by simp) u).hasFDerivAt
  have hcomp : HasFDerivAt (A.chartMapInv j ∘ A.chartMap j)
      ((fderiv ℝ (A.chartMapInv j) w).comp (fderiv ℝ (A.chartMap j) u)) u :=
    hd_inv.comp u hd_map
  have hid : A.chartMapInv j ∘ A.chartMap j = id := funext (A.chartMapInv_chartMap j)
  rw [hid] at hcomp
  have heq := hcomp.unique (hasFDerivAt_id u)
  have h1 : fderiv ℝ (A.chartMapInv j) w (fderiv ℝ (A.chartMap j) u
      (EuclideanSpace.single a (1 : ℝ))) = EuclideanSpace.single a (1 : ℝ) := by
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (fun L : TauCeti.CoordinateSpace (n + 1) →L[ℝ] TauCeti.CoordinateSpace (n + 1) ↦
        L (EuclideanSpace.single a (1 : ℝ))) heq
  rw [A.fderiv_chartMap_single, hu, map_smul] at h1
  have hpos : 0 < A.bScale j w a := by
    cases hj : A.isBdy j
    · rw [A.bScale_of_not_isBdy hj]; exact zero_lt_one
    · refine Fin.cases ?_ (fun b ↦ ?_) a
      · rwa [A.bScale_zero_of_isBdy hj]
      · rw [A.bScale_succ]; exact zero_lt_one
  have h2 := congrArg (fun v ↦ (A.bScale j w a)⁻¹ • v) h1
  rwa [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at h2

omit [T2Space X] [CompactSpace X] in
/-- Differentiability of `chartTrans j i` on `chartOverlap i j` and identification of its Jacobian
determinant with `(A.bTrans j i (A.chartPt i t)).det`. -/
lemma hasFDerivAt_chartTrans_and_det {i j : Fin A.card}
    {t : TauCeti.CoordinateSpace (n + 1)} (ht : t ∈ A.chartOverlap i j) :
    DifferentiableAt ℝ (A.chartTrans j i) t ∧
      (fderiv ℝ (A.chartTrans j i) t).det = (A.bTrans j i (A.chartPt i t)).det := by
  let x := A.chartPt i t
  have hxi : x ∈ A.chartOpen i := A.chartPt_mem_chartOpen ht.1
  have hxj : x ∈ A.chartOpen j := ht.2
  have hint : (𝓡∂ (n + 1)).IsInteriorPoint x := A.chartPt_isInteriorPoint ht.1
  have hw0 : 0 < (A.extChart j x) 0 := A.extChart_zero_pos_of_isInteriorPoint hxj hint
  have hopen_pos : IsOpen {z : TauCeti.CoordinateSpace (n + 1) | 0 < z 0} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous
  have hbox_nhds : A.box i ∈ 𝓝 (A.extChart i x) :=
    A.box_mem_nhds_of_isInteriorPoint hxi hint
  have hrange_nhds : Set.range (𝓡∂ (n + 1)) ∈ 𝓝 (A.extChart i x) :=
    Filter.mem_of_superset hbox_nhds (A.box_subset_range i)
  have hd_tc : HasFDerivAt (A.extChart j ∘ (A.extChart i).symm)
      (tangentCoordChange (𝓡∂ (n + 1)) (A.center i) (A.center j) x) (A.chartMap i t) := by
    rw [← A.extChart_chartPt ht.1]
    exact (hasFDerivWithinAt_tangentCoordChange (I := 𝓡∂ (n + 1))
      (x := A.center i) (y := A.center j) (z := x) ⟨hxi.1, hxj.1⟩).hasFDerivAt hrange_nhds
  have hd_map : HasFDerivAt (A.chartMap i) (fderiv ℝ (A.chartMap i) t) t :=
    ((A.contDiff_chartMap i).differentiable (by simp) t).hasFDerivAt
  have hcomp_inner : HasFDerivAt ((A.extChart j ∘ (A.extChart i).symm) ∘ A.chartMap i)
      ((tangentCoordChange (𝓡∂ (n + 1)) (A.center i) (A.center j) x).comp
        (fderiv ℝ (A.chartMap i) t)) t :=
    hd_tc.comp t hd_map
  have hval : ((A.extChart j ∘ (A.extChart i).symm) ∘ A.chartMap i) t = A.extChart j x := by
    simp only [Function.comp_apply, ← A.chartPt_eq i t, x]
  have hd_inv : HasFDerivAt (A.chartMapInv j)
      (fderiv ℝ (A.chartMapInv j) (A.extChart j x))
      (((A.extChart j ∘ (A.extChart i).symm) ∘ A.chartMap i) t) := by
    rw [hval]
    exact (((A.contDiffOn_chartMapInv j).differentiableOn (by simp) _ hw0).differentiableAt
      (hopen_pos.mem_nhds hw0)).hasFDerivAt
  have hcomp_raw := hd_inv.comp t hcomp_inner
  have hfun_eq : A.chartMapInv j ∘ ((A.extChart j ∘ (A.extChart i).symm) ∘ A.chartMap i) =
      A.chartTrans j i := by
    funext s
    simp only [Function.comp_apply, A.chartTrans_eq j i s, A.chartPt_eq i s]
  rw [hfun_eq] at hcomp_raw
  refine ⟨hcomp_raw.differentiableAt, ?_⟩
  rw [hcomp_raw.fderiv]
  let L := (fderiv ℝ (A.chartMapInv j) (A.extChart j x)).comp
    ((tangentCoordChange (𝓡∂ (n + 1)) (A.center i) (A.center j) x).comp
      (fderiv ℝ (A.chartMap i) t))
  let b0 : Module.Basis (Fin (n + 1)) ℝ (TauCeti.CoordinateSpace (n + 1)) :=
    PiLp.basisFun 2 ℝ (Fin (n + 1))
  have hmat : LinearMap.toMatrix b0 b0 L.toLinearMap = A.bTrans j i x := by
    ext a b
    rw [LinearMap.toMatrix_apply, PiLp.basisFun_repr, PiLp.basisFun_apply]
    change (L (EuclideanSpace.single b (1 : ℝ))) a = A.bTrans j i x a b
    have hL : L (EuclideanSpace.single b (1 : ℝ)) =
        A.bScale i (A.extChart i x) b •
          fderiv ℝ (A.chartMapInv j) (A.extChart j x)
            (tangentCoordChange (𝓡∂ (n + 1)) (A.center i) (A.center j) x
              (EuclideanSpace.single b (1 : ℝ))) := by
      simp only [L, ContinuousLinearMap.comp_apply, A.fderiv_chartMap_single, map_smul]
      dsimp only [x]
      rw [A.extChart_chartPt ht.1]
    rw [hL]
    let v := tangentCoordChange (𝓡∂ (n + 1)) (A.center i) (A.center j) x
      (EuclideanSpace.single b (1 : ℝ))
    have hv : v = ∑ c : Fin (n + 1), v c • EuclideanSpace.single c (1 : ℝ) := by
      ext m; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [PiLp.single_apply]
    have hfv : fderiv ℝ (A.chartMapInv j) (A.extChart j x) v =
        ∑ c : Fin (n + 1), (v c * (A.bScale j (A.extChart j x) c)⁻¹) •
          EuclideanSpace.single c (1 : ℝ) := by
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [map_smul, A.fderiv_chartMapInv_single j hw0 c, smul_smul]
    rw [hfv, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      Finset.sum_eq_single a]
    · simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one]
      rw [A.bTrans_eq_interior hxj hxi hint a b, A.chartJac_eq j i x a b]
      ring
    · intro c _ hca
      simp [hca.symm]
    · intro h; exact absurd (Finset.mem_univ a) h
  change LinearMap.det L.toLinearMap = (A.bTrans j i x).det
  rw [← hmat, LinearMap.det_toMatrix]

/-- Smooth positive density weight $W_i(x) = \sum_j \mathbf{1}_{W_j}(x) \chi_j(x)^2
|\det B_{ji}(x)|$ on `chartOpen i` governing the global $\mathrm{b}$-integral in chart `i`. -/
def bWeight (i : Fin A.card) (x : X) : ℝ :=
  ∑ j : Fin A.card,
    Set.indicator (A.chartOpen j) (fun y ↦ (A.chi j y) ^ 2 * |(A.bTrans j i y).det|) x

omit [T2Space X] [CompactSpace X] in
/-- Smoothness ($C^\infty$) of the density weight `bWeight i` on `chartOpen i`. -/
lemma bWeight_contMDiffOn (i : Fin A.card) :
    ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (A.bWeight i) (A.chartOpen i) := by
  refine contMDiffOn_finset_sum fun j _ ↦ ?_
  intro x hx
  by_cases hxj : x ∈ A.chartOpen j
  · have hopen : IsOpen (A.chartOpen i ∩ A.chartOpen j) :=
      (A.isOpen_chartOpen i).inter (A.isOpen_chartOpen j)
    have hdet_cd : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞
        (fun y ↦ (A.bTrans j i y).det) (A.chartOpen i ∩ A.chartOpen j) := by
      simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      refine contMDiffOn_finset_sum fun σ _ ↦ contMDiffOn_const.mul
        (contMDiffOn_finset_prod fun c _ ↦ ?_)
      exact (A.bTrans_contMDiffOn j i (σ c) c).mono fun _ hy ↦ ⟨hy.2, hy.1⟩
    have hdet_ne : (A.bTrans j i x).det ≠ 0 := A.bTrans_det_ne_zero hxj hx
    have habs_at : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞
        (fun y ↦ |(A.bTrans j i y).det|) x := by
      have hdet_at := hdet_cd.contMDiffAt (hopen.mem_nhds ⟨hx, hxj⟩)
      rcases lt_or_gt_of_ne hdet_ne with hlt | hgt
      · have hev : (fun y ↦ |(A.bTrans j i y).det|) =ᶠ[𝓝 x] (fun y ↦ -(A.bTrans j i y).det) := by
          filter_upwards
            [hdet_at.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt)] with y hy
          exact abs_of_neg hy
        exact hdet_at.neg.congr_of_eventuallyEq hev
      · have hev : (fun y ↦ |(A.bTrans j i y).det|) =ᶠ[𝓝 x] (fun y ↦ (A.bTrans j i y).det) := by
          filter_upwards
            [hdet_at.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt)] with y hy
          exact abs_of_pos hy
        exact hdet_at.congr_of_eventuallyEq hev
    have hprod_at : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞
        (fun y ↦ (A.chi j y) ^ 2 * |(A.bTrans j i y).det|) x :=
      ((A.chi j).contMDiff.contMDiffAt.pow 2).mul habs_at
    have hev : Set.indicator (A.chartOpen j) (fun y ↦ (A.chi j y) ^ 2 * |(A.bTrans j i y).det|)
        =ᶠ[𝓝 x] (fun y ↦ (A.chi j y) ^ 2 * |(A.bTrans j i y).det|) := by
      filter_upwards [(A.isOpen_chartOpen j).mem_nhds hxj] with y hy
      exact Set.indicator_of_mem hy _
    exact (hprod_at.congr_of_eventuallyEq hev).contMDiffWithinAt
  · have hnot : x ∉ tsupport (A.chi j) := fun hmem ↦ hxj (A.tsupport_chi_subset j hmem)
    have hev : Set.indicator (A.chartOpen j) (fun y ↦ (A.chi j y) ^ 2 * |(A.bTrans j i y).det|)
        =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
      by_cases hyj : y ∈ A.chartOpen j
      · rw [Set.indicator_of_mem hyj, image_eq_zero_of_notMem_tsupport hy, sq, zero_mul, zero_mul]
      · exact Set.indicator_of_notMem hyj _
    exact (contMDiffAt_const.congr_of_eventuallyEq hev).contMDiffWithinAt

omit [T2Space X] [CompactSpace X] in
/-- Strict positivity of the density weight `bWeight i` at every point of `chartOpen i`. -/
lemma bWeight_pos {i : Fin A.card} {x : X} (hx : x ∈ A.chartOpen i) : 0 < A.bWeight i x := by
  have hex : ∃ j : Fin A.card, A.chi j x ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ j : Fin A.card, (A.chi j x) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hnone j, sq, zero_mul]
    linarith [A.sum_chi_sq x]
  obtain ⟨j₀, hj₀⟩ := hex
  have hxj₀ : x ∈ A.chartOpen j₀ :=
    A.tsupport_chi_subset j₀ (subset_tsupport _ (Function.mem_support.mpr hj₀))
  have hterm_pos : 0 < Set.indicator (A.chartOpen j₀)
      (fun y ↦ (A.chi j₀ y) ^ 2 * |(A.bTrans j₀ i y).det|) x := by
    rw [Set.indicator_of_mem hxj₀]
    exact mul_pos (sq_pos_of_ne_zero hj₀) (abs_pos.mpr (A.bTrans_det_ne_zero hxj₀ hx))
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ Set.indicator (A.chartOpen j)
      (fun y ↦ (A.chi j y) ^ 2 * |(A.bTrans j i y).det|) x := fun j _ ↦ by
    by_cases hxj : x ∈ A.chartOpen j
    · rw [Set.indicator_of_mem hxj]; exact mul_nonneg (sq_nonneg _) (abs_nonneg _)
    · rw [Set.indicator_of_notMem hxj]
  exact Finset.sum_pos' hnn ⟨j₀, Finset.mem_univ j₀, hterm_pos⟩

omit [T2Space X] [CompactSpace X] in
/-- Change-of-variables formula: the global $\mathrm{b}$-integral of any function vanishing outside
`chartOpen i` equals a single integral in logarithmic chart `i` weighted by `A.bWeight i`. -/
theorem bIntegral_eq_chart_integral_of_vanish {i : Fin A.card} {H : X → ℂ}
    (hH : ∀ x ∉ A.chartOpen i, H x = 0)
    (hint : ∀ j : Fin A.card,
      Integrable (A.chartExt j (fun x ↦ ((A.chi j x : ℂ) ^ 2) * H x))
        (volume : Measure (TauCeti.CoordinateSpace (n + 1)))) :
    A.bIntegral H = ∫ t, A.chartExt i (fun x ↦ (A.bWeight i x : ℂ) * H x) t := by
  let term : Fin A.card → TauCeti.CoordinateSpace (n + 1) → ℂ := fun j t ↦
    Set.indicator (A.chartOverlap i j)
      (fun s ↦ |(A.bTrans j i (A.chartPt i s)).det| •
        A.chartExt j (fun x ↦ ((A.chi j x : ℂ) ^ 2) * H x) (A.chartTrans j i s)) t
  have hchg : ∀ j : Fin A.card,
      ∫ w, A.chartExt j (fun x ↦ ((A.chi j x : ℂ) ^ 2) * H x) w = ∫ t, term j t := fun j ↦ by
    let g : TauCeti.CoordinateSpace (n + 1) → ℂ :=
      A.chartExt j (fun x ↦ ((A.chi j x : ℂ) ^ 2) * H x)
    have hvan : ∀ w ∉ A.chartOverlap j i, g w = 0 := fun w hw ↦ by
      dsimp only [g]
      by_cases hdom : w ∈ A.chartDom j
      · rw [A.chartExt_apply_of_mem _ hdom]
        have hnot : A.chartPt j w ∉ A.chartOpen i := fun hmem ↦ hw ⟨hdom, hmem⟩
        rw [hH _ hnot, mul_zero]
      · exact A.chartExt_apply_of_notMem _ hdom
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvan,
      ← A.image_chartTrans_chartOverlap i j]
    have hderiv : ∀ s ∈ A.chartOverlap i j,
        HasFDerivWithinAt (A.chartTrans j i) (fderiv ℝ (A.chartTrans j i) s)
          (A.chartOverlap i j) s := fun s hs ↦
      (A.hasFDerivAt_chartTrans_and_det hs).1.hasFDerivAt.hasFDerivWithinAt
    rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      (A.isOpen_chartOverlap i j).measurableSet hderiv (A.chartTrans_injOn i j) g,
      ← integral_indicator (A.isOpen_chartOverlap i j).measurableSet]
    congr 1; funext s
    by_cases hs : s ∈ A.chartOverlap i j
    · dsimp only [term, g]
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs,
        (A.hasFDerivAt_chartTrans_and_det hs).2]
    · simp [term, hs]
  have hterm_int : ∀ j : Fin A.card,
      Integrable (term j) (volume : Measure (TauCeti.CoordinateSpace (n + 1))) := fun j ↦ by
    let g : TauCeti.CoordinateSpace (n + 1) → ℂ :=
      A.chartExt j (fun x ↦ ((A.chi j x : ℂ) ^ 2) * H x)
    have hderiv : ∀ s ∈ A.chartOverlap i j,
        HasFDerivWithinAt (A.chartTrans j i) (fderiv ℝ (A.chartTrans j i) s)
          (A.chartOverlap i j) s := fun s hs ↦
      (A.hasFDerivAt_chartTrans_and_det hs).1.hasFDerivAt.hasFDerivWithinAt
    have hion : IntegrableOn (fun s ↦ |(fderiv ℝ (A.chartTrans j i) s).det| •
        g (A.chartTrans j i s)) (A.chartOverlap i j) volume := by
      have h1 := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
        (A.isOpen_chartOverlap i j).measurableSet hderiv (A.chartTrans_injOn i j) g).mp
      exact h1 (hint j).integrableOn
    have h2 : Integrable (Set.indicator (A.chartOverlap i j)
        (fun s ↦ |(fderiv ℝ (A.chartTrans j i) s).det| • g (A.chartTrans j i s))) volume :=
      (integrable_indicator_iff (A.isOpen_chartOverlap i j).measurableSet).mpr hion
    refine h2.congr (.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ A.chartOverlap i j
    · dsimp only [term, g]
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs,
        (A.hasFDerivAt_chartTrans_and_det hs).2]
    · simp [term, hs]
  unfold bIntegral
  simp_rw [hchg]
  rw [← integral_finset_sum_of_integrable _ fun j _ ↦ hterm_int j]
  congr 1; funext t
  by_cases ht : t ∈ A.chartDom i
  · rw [A.chartExt_apply_of_mem _ ht]
    unfold bWeight
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases htj : A.chartPt i t ∈ A.chartOpen j
    · have hov : t ∈ A.chartOverlap i j := ⟨ht, htj⟩
      have hdomj : A.chartTrans j i t ∈ A.chartDom j := (A.chartTrans_mem hov).1
      simp only [term, Set.indicator_of_mem hov, Set.indicator_of_mem htj,
        A.chartExt_apply_of_mem _ hdomj, A.chartPt_chartTrans hov, Complex.real_smul,
        Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    · have hnot : t ∉ A.chartOverlap i j := fun h ↦ htj h.2
      simp [term, hnot, htj]
  · rw [A.chartExt_apply_of_notMem _ ht]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : t ∉ A.chartOverlap i j := fun h ↦ ht h.1
    simp [term, hnot]

end BInnerAndChangeOfVars

end AdaptedAtlas

end SemiclassicalAnalysis

end Microlocal

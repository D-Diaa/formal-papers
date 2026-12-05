module

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Reproducing Kernel Hilbert Spaces, Kernel Mean Embeddings, and Maximum Mean Discrepancy

This module establishes the foundational Hilbert-space and measure-theoretic framework for
continuous positive semidefinite kernels, feature-map reproducing kernel Hilbert spaces,
kernel mean embeddings, and the Maximum Mean Discrepancy (MMD) metric on probability measures,
bridged directly to `TauCeti.Analysis.PositiveDefinite.Kernel.{Kolmogorov,Universal,MeanEmbedding}`
and `PaperLib.NumericalAnalysis.Approximation.Kernel`:

- **Continuous positive semidefinite kernels** (`PaperLib.ProbabilityTheory.IsPSDContinuousKernel`):
  jointly continuous symmetric kernels `k : X → X → ℝ` with nonnegative quadratic forms,
  nonnegative diagonal `k x x ≥ 0`, Cauchy–Schwarz bound `k x y ^ 2 ≤ k x x * k y y`, equivalence
  with `Continuous k.uncurry ∧ Matrix.PosSemidef k`
  (`IsPSDContinuousKernel.matrixPosSemidef`, `isPSDContinuousKernel_iff_continuous_posSemidef`), and
  the canonical feature-map kernel `fun x y ↦ ⟪Φ x, Φ y⟫_ℝ`.
- **Feature-map and scalar RKHS** (`PaperLib.ProbabilityTheory.FeatureRKHS`,
  `PaperLib.ProbabilityTheory.ScalarRKHS`): the closed linear span of a feature map `Φ : X → H`
  wrapped as a dedicated structure with its canonical `RKHS ℝ (FeatureRKHS Φ) X ℝ` instance,
  reproducing kernel evaluation, minimum-norm preimage projection
  (`FeatureRKHS.exists_eq_inner_norm_le`), continuous linear inclusion into `C(X, ℝ)` on compact
  spaces (`FeatureRKHS.toContinuousMapCLM`), identification of `kernelMatrix k` with
  `TauCeti.positiveDefiniteKernelOperator k`, and Moore–Aronszajn construction `ScalarRKHS`
  canonically isometric to `hk.matrixPosSemidef.KolmogorovSpace`
  (`ScalarRKHS.equivKolmogorovSpace`).
- **Kernel mean embeddings and Maximum Mean Discrepancy**
  (`PaperLib.ProbabilityTheory.featureMeanEmbedding`, `PaperLib.ProbabilityTheory.mmdDist`): the
  Bochner integral `∫ x, Φ x ∂μ`, integrability for continuous feature maps on compact spaces,
  inner-product reproducing identity `⟪f, featureMeanEmbedding Φ μ⟫_ℝ = ∫ x, ⟪f, Φ x⟫_ℝ ∂μ`, Dirac
  evaluation, compatibility with `Matrix.PosSemidef.kernelMeanEmbedding`
  (`ScalarRKHS.equivKolmogorovSpace_featureMeanEmbedding`), pseudometric properties of `mmdDist`,
  the unit-ball RKHS supremum representation (`mmdDist_eq_sSup_integral_sub`, Gretton et al. 2012,
  Lemma 4), and the V-statistic empirical quadratic form identity (`mmdDist_sq_empirical`).
- **Universality and characteristicness** (`PaperLib.ProbabilityTheory.IsUniversalFeatureMap`,
  `PaperLib.ProbabilityTheory.IsCharacteristicFeatureMap`,
  `PaperLib.ProbabilityTheory.IsUniversalFeatureMap.isCharacteristicFeatureMap`): uniform density of
  `FeatureRKHS` in `C(X, ℝ)` on compact spaces, equivalence with `TauCeti.IsUniversalKernel`
  (`isUniversalFeatureMap_scalarRKHS_iff_isUniversalKernel`), injectivity of the kernel mean
  embedding on `ProbabilityMeasure X`, proof that universal continuous feature maps on compact
  metrizable spaces are characteristic, and explicit separating and non-separating witnesses on
  `Bool`.

## Main definitions

- `PaperLib.ProbabilityTheory.IsPSDContinuousKernel`
- `PaperLib.ProbabilityTheory.FeatureRKHS`, `PaperLib.ProbabilityTheory.FeatureRKHS.instRKHS`,
  `PaperLib.ProbabilityTheory.FeatureRKHS.toContinuousMapCLM`
- `PaperLib.ProbabilityTheory.kernelMatrix`, `PaperLib.ProbabilityTheory.ScalarRKHS`,
  `PaperLib.ProbabilityTheory.ScalarRKHS.featureMap`,
  `PaperLib.ProbabilityTheory.ScalarRKHS.equivKolmogorovSpace`
- `PaperLib.ProbabilityTheory.featureMeanEmbedding`, `PaperLib.ProbabilityTheory.mmdDist`
- `PaperLib.ProbabilityTheory.IsUniversalFeatureMap`,
  `PaperLib.ProbabilityTheory.IsCharacteristicFeatureMap`

## Main results

- `PaperLib.ProbabilityTheory.isPSDContinuousKernel_iff_continuous_posSemidef`,
  `PaperLib.ProbabilityTheory.isPSDContinuousKernel_of_featureMap`
- `PaperLib.ProbabilityTheory.FeatureRKHS.exists_eq_inner_norm_le`,
  `PaperLib.ProbabilityTheory.ScalarRKHS.equivKolmogorovSpace_featureMap`
- `PaperLib.ProbabilityTheory.inner_featureMeanEmbedding`,
  `PaperLib.ProbabilityTheory.ScalarRKHS.equivKolmogorovSpace_featureMeanEmbedding`,
  `PaperLib.ProbabilityTheory.mmdDist_eq_sSup_integral_sub`,
  `PaperLib.ProbabilityTheory.mmdDist_sq_empirical`
- `PaperLib.ProbabilityTheory.isUniversalFeatureMap_scalarRKHS_iff_isUniversalKernel`,
  `PaperLib.ProbabilityTheory.IsUniversalFeatureMap.isCharacteristicFeatureMap`

## References

- A. Berlinet and C. Thomas-Agnan, *Reproducing Kernel Hilbert Spaces in Probability and
  Statistics*, Springer, 2004, DOI `10.1007/978-1-4419-9096-9`.
- V. I. Paulsen and M. Raghupathi, *An Introduction to the Theory of Reproducing Kernel Hilbert
  Spaces*, Cambridge University Press, 2016, DOI `10.1017/cbo9781316219232`.
- B. K. Sriperumbudur et al., *Hilbert Space Embeddings and Metrics on Probability Measures*,
  JMLR 11 (2010), 1517–1561.
- A. Gretton et al., *A kernel two-sample test*, JMLR 13 (2012), 723–773.
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace MeasureTheory Submodule TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Continuous positive semidefinite kernels -/

/-- A real-valued kernel `k : X → X → ℝ` is continuous positive semidefinite if it is jointly
continuous, symmetric, and induces nonnegative quadratic forms on all finite point sets. -/
def IsPSDContinuousKernel {X : Type*} [TopologicalSpace X] (k : X → X → ℝ) : Prop :=
  Continuous k.uncurry ∧ (∀ x y, k x y = k y x) ∧
    (∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * k (x i) (x j))

theorem isPSDContinuousKernel_def {X : Type*} [TopologicalSpace X] (k : X → X → ℝ) :
    IsPSDContinuousKernel k ↔
      Continuous k.uncurry ∧ (∀ x y, k x y = k y x) ∧
        (∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
          0 ≤ ∑ i, ∑ j, c i * c j * k (x i) (x j)) :=
  Iff.rfl

@[grind =]
theorem isPSDContinuousKernel_iff {X : Type*} [TopologicalSpace X] (k : X → X → ℝ) :
    IsPSDContinuousKernel k ↔
      Continuous k.uncurry ∧ (∀ x y, k x y = k y x) ∧
        (∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
          0 ≤ ∑ i, ∑ j, c i * c j * k (x i) (x j)) :=
  Iff.rfl

private theorem sum_finset_eq_sum_fin {α : Type*} (s : Finset α) (g : α → ℝ) :
    (∑ a ∈ s, g a) = ∑ i : Fin s.card, g (s.equivFin.symm i).1 := by
  rw [← Finset.sum_attach s g]
  exact Fintype.sum_bijective s.equivFin s.equivFin.bijective
    (fun y : s ↦ g y.1)
    (fun i : Fin s.card ↦ g (s.equivFin.symm i).1)
    (fun y ↦ by simp)

namespace IsPSDContinuousKernel

variable {X : Type*} [TopologicalSpace X] {k : X → X → ℝ}

/-- Joint continuity of a continuous positive semidefinite kernel. -/
theorem continuous (hk : IsPSDContinuousKernel k) : Continuous k.uncurry :=
  hk.1

/-- Symmetry of a continuous positive semidefinite kernel. -/
theorem symm (hk : IsPSDContinuousKernel k) (x y : X) : k x y = k y x :=
  hk.2.1 x y

/-- Nonnegativity of finite quadratic forms induced by a continuous positive semidefinite
kernel. -/
theorem posSemidef (hk : IsPSDContinuousKernel k) (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * k (x i) (x j) :=
  hk.2.2 n x c

/-- The diagonal values `k x x` of a positive semidefinite kernel are nonnegative. -/
theorem diag_nonneg (hk : IsPSDContinuousKernel k) (x : X) : 0 ≤ k x x := by
  simpa using hk.posSemidef 1 (fun _ ↦ x) (fun _ ↦ 1)

/-- Kernel Cauchy–Schwarz inequality: `k x y ^ 2 ≤ k x x * k y y` for any positive semidefinite
kernel `k`. -/
theorem mul_sq_le (hk : IsPSDContinuousKernel k) (x y : X) :
    k x y ^ 2 ≤ k x x * k y y := by
  have hquad : ∀ t : ℝ, 0 ≤ k x x * (t * t) + 2 * k x y * t + k y y := by
    intro t
    have h := hk.posSemidef 2 ![x, y] ![t, 1]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hk.symm y x] at h
    linarith
  have hdisc := discrim_le_zero hquad
  rw [discrim] at hdisc
  linarith

/-- Bridge to `Matrix.PosSemidef`: every `IsPSDContinuousKernel k` defines a positive
semidefinite kernel matrix `Matrix.PosSemidef k`. -/
theorem matrixPosSemidef (hk : IsPSDContinuousKernel k) : Matrix.PosSemidef k := by
  refine ⟨Matrix.IsHermitian.ext fun x y ↦ ?_, fun vv ↦ ?_⟩
  · simp only [star_trivial]
    exact hk.symm y x
  · let x : Fin vv.support.card → X := fun i ↦ (vv.support.equivFin.symm i).1
    let c : Fin vv.support.card → ℝ := fun i ↦ vv (x i)
    have hsum : (vv.sum fun i xi ↦ vv.sum fun j xj ↦ star xi * k i j * xj) =
        ∑ i, ∑ j, c i * c j * k (x i) (x j) := by
      simp only [Finsupp.sum, star_trivial]
      rw [sum_finset_eq_sum_fin vv.support]
      simp_rw [sum_finset_eq_sum_fin vv.support]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [c, x]
      ring
    rw [hsum]
    exact hk.posSemidef vv.support.card x c

end IsPSDContinuousKernel

/-- Characterization of `IsPSDContinuousKernel` in terms of joint continuity and
`Matrix.PosSemidef`. -/
theorem isPSDContinuousKernel_iff_continuous_posSemidef {X : Type*} [TopologicalSpace X]
    (k : X → X → ℝ) :
    IsPSDContinuousKernel k ↔ Continuous k.uncurry ∧ Matrix.PosSemidef k := by
  refine ⟨fun hk ↦ ⟨hk.continuous, hk.matrixPosSemidef⟩, fun ⟨hcont, hpsd⟩ ↦ ?_⟩
  refine ⟨hcont, fun x y ↦ ?_, fun n x c ↦ ?_⟩
  · have hh := hpsd.isHermitian.apply y x
    simpa only [star_trivial] using hh
  · have hq := hpsd.submatrix x |>.2 (Finsupp.equivFunOnFinite.symm c)
    have hq' : 0 ≤ ∑ i, ∑ j, c i * Matrix.submatrix k x x i j * c j := by
      simpa [Finsupp.sum_fintype] using hq
    refine hq'.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    dsimp [Matrix.submatrix]
    ring

private theorem inner_sum_smul {H α β : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype α] [Fintype β] (u : α → ℝ) (p : α → H) (v : β → ℝ) (q : β → H) :
    ⟪∑ i, u i • p i, ∑ j, v j • q j⟫_ℝ = ∑ i, ∑ j, u i * v j * ⟪p i, q j⟫_ℝ := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- The inner-product kernel `fun x y ↦ ⟪Φ x, Φ y⟫_ℝ` of a continuous feature map `Φ : X → H`
into a real Hilbert space is continuous and positive semidefinite. -/
theorem isPSDContinuousKernel_of_featureMap {X H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : X → H} (hΦ : Continuous Φ) :
    IsPSDContinuousKernel (fun x y ↦ ⟪Φ x, Φ y⟫_ℝ) := by
  refine ⟨?_, fun x y ↦ real_inner_comm (Φ y) (Φ x), fun n x c ↦ ?_⟩
  · exact continuous_inner.comp ((hΦ.comp continuous_fst).prodMk (hΦ.comp continuous_snd))
  · rw [← inner_sum_smul c (fun i ↦ Φ (x i)) c (fun j ↦ Φ (x j)), real_inner_self_eq_norm_sq]
    exact sq_nonneg _

/-! ### Feature-map RKHS and canonical scalar RKHS -/

/-- The reproducing kernel Hilbert space associated with a Hilbert-space feature map `Φ : X → H`,
realized as a dedicated structure wrapping the closed linear span of `Set.range Φ` inside `H`
so that `RKHS ℝ (FeatureRKHS Φ) X ℝ` is uniquely keyed on `Φ`. -/
@[ext]
structure FeatureRKHS {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : X → H) where
  /-- Underlying vector in `(Submodule.span ℝ (Set.range Φ)).topologicalClosure`. -/
  toSubmodule : (Submodule.span ℝ (Set.range Φ)).topologicalClosure

namespace FeatureRKHS

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

instance instCoeOut (Φ : X → H) : CoeOut (FeatureRKHS Φ) H :=
  ⟨fun f ↦ (f.toSubmodule : H)⟩

instance instZero (Φ : X → H) : Zero (FeatureRKHS Φ) := ⟨⟨0⟩⟩

instance instAdd (Φ : X → H) : Add (FeatureRKHS Φ) := ⟨fun f g ↦ ⟨f.toSubmodule + g.toSubmodule⟩⟩

instance instNeg (Φ : X → H) : Neg (FeatureRKHS Φ) := ⟨fun f ↦ ⟨-f.toSubmodule⟩⟩

instance instSub (Φ : X → H) : Sub (FeatureRKHS Φ) := ⟨fun f g ↦ ⟨f.toSubmodule - g.toSubmodule⟩⟩

instance instSMulNat (Φ : X → H) : SMul ℕ (FeatureRKHS Φ) := ⟨fun n f ↦ ⟨n • f.toSubmodule⟩⟩

instance instSMulInt (Φ : X → H) : SMul ℤ (FeatureRKHS Φ) := ⟨fun z f ↦ ⟨z • f.toSubmodule⟩⟩

instance instSMulReal (Φ : X → H) : SMul ℝ (FeatureRKHS Φ) := ⟨fun c f ↦ ⟨c • f.toSubmodule⟩⟩

instance instAddCommGroup (Φ : X → H) : AddCommGroup (FeatureRKHS Φ) :=
  Function.Injective.addCommGroup FeatureRKHS.toSubmodule
    (fun _ _ h ↦ FeatureRKHS.ext h) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive homomorphism forgetting the `FeatureRKHS` wrapper to the underlying closed
submodule. -/
@[expose]
def toSubmoduleAddHom (Φ : X → H) :
    FeatureRKHS Φ →+ (Submodule.span ℝ (Set.range Φ)).topologicalClosure where
  toFun := FeatureRKHS.toSubmodule
  map_zero' := rfl
  map_add' _ _ := rfl

instance instModule (Φ : X → H) : Module ℝ (FeatureRKHS Φ) :=
  Function.Injective.module ℝ (toSubmoduleAddHom Φ)
    (fun _ _ h ↦ FeatureRKHS.ext h) (fun _ _ ↦ rfl)

/-- Pre-Hilbert core structure on `FeatureRKHS Φ` inherited from `H`. -/
@[expose, instance_reducible]
def innerProductSpaceCore (Φ : X → H) : InnerProductSpace.Core ℝ (FeatureRKHS Φ) where
  inner f g := ⟪(f : H), (g : H)⟫_ℝ
  conj_inner_symm f g := by simp [real_inner_comm]
  re_inner_nonneg f := real_inner_self_nonneg
  definite f h := by
    apply FeatureRKHS.ext
    apply Subtype.ext
    exact inner_self_eq_zero.mp h
  add_left f g h := inner_add_left _ _ _
  smul_left f g r := by
    simp only [RCLike.conj_to_real]
    exact real_inner_smul_left _ _ _

instance instNormedAddCommGroup (Φ : X → H) : NormedAddCommGroup (FeatureRKHS Φ) :=
  (innerProductSpaceCore Φ).toNormedAddCommGroup

instance instInnerProductSpace (Φ : X → H) : InnerProductSpace ℝ (FeatureRKHS Φ) :=
  InnerProductSpace.ofCore (innerProductSpaceCore Φ).toCore

@[simp]
theorem coe_add (Φ : X → H) (f g : FeatureRKHS Φ) :
    ((f + g : FeatureRKHS Φ) : H) = (f : H) + (g : H) :=
  rfl

@[simp]
theorem coe_sub (Φ : X → H) (f g : FeatureRKHS Φ) :
    ((f - g : FeatureRKHS Φ) : H) = (f : H) - (g : H) :=
  rfl

@[simp]
theorem coe_zero (Φ : X → H) : ((0 : FeatureRKHS Φ) : H) = 0 :=
  rfl

@[simp]
theorem coe_smul (Φ : X → H) (c : ℝ) (f : FeatureRKHS Φ) :
    ((c • f : FeatureRKHS Φ) : H) = c • (f : H) :=
  rfl

@[simp]
theorem norm_coe (Φ : X → H) (f : FeatureRKHS Φ) : ‖(f : H)‖ = ‖f‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℝ), norm_eq_sqrt_re_inner (𝕜 := ℝ)]
  rfl

instance instCompleteSpace (Φ : X → H) [CompleteSpace H] : CompleteSpace (FeatureRKHS Φ) := by
  have h_isom : Isometry (FeatureRKHS.toSubmodule (Φ := Φ)) :=
    AddMonoidHomClass.isometry_of_norm (toSubmoduleAddHom Φ) (fun f ↦ norm_coe Φ f)
  rw [completeSpace_iff_isComplete_range h_isom.isUniformInducing]
  have hrange : Set.range (FeatureRKHS.toSubmodule (Φ := Φ)) = Set.univ :=
    Set.range_eq_univ.mpr fun y ↦ ⟨⟨y⟩, rfl⟩
  rw [hrange]
  exact isComplete_univ

instance instRKHS (Φ : X → H) : RKHS ℝ (FeatureRKHS Φ) X ℝ where
  coeCLM :=
    { toFun := fun f x ↦ ⟪(f : H), Φ x⟫_ℝ
      map_add' := fun f g ↦ by ext x; simp [inner_add_left]
      map_smul' := fun c f ↦ by ext x; simp [real_inner_smul_left, smul_eq_mul]
      cont :=
        have hcont_sub : Continuous (FeatureRKHS.toSubmodule (Φ := Φ)) :=
          (AddMonoidHomClass.isometry_of_norm (toSubmoduleAddHom Φ)
            (fun f ↦ norm_coe Φ f)).continuous
        continuous_pi fun x ↦
          continuous_inner.comp (hcont_sub.subtype_val.prodMk continuous_const) }
  coeCLM_injective f g h := by
    apply FeatureRKHS.ext
    apply Subtype.ext
    rw [← sub_eq_zero]
    let w : H := (f : H) - (g : H)
    change w = 0
    have hw_mem : w ∈ (Submodule.span ℝ (Set.range Φ)).topologicalClosure :=
      (f.toSubmodule - g.toSubmodule).2
    have h_inner_span : (Submodule.span ℝ (Set.range Φ) : Set H) ⊆ {u : H | ⟪u, w⟫_ℝ = 0} := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨x, rfl⟩ := hu
        have hx : ⟪(f : H), Φ x⟫_ℝ = ⟪(g : H), Φ x⟫_ℝ := congrFun h x
        rw [Set.mem_ofPred_eq, real_inner_comm]
        simp [w, inner_sub_left, hx]
      | zero => simp
      | add u v _ _ hu hv =>
        rw [Set.mem_ofPred_eq] at hu hv ⊢
        simp [inner_add_left, hu, hv]
      | smul c u _ hu =>
        rw [Set.mem_ofPred_eq] at hu ⊢
        simp [real_inner_smul_left, hu]
    have h_closed : IsClosed {u : H | ⟪u, w⟫_ℝ = 0} :=
      isClosed_eq (continuous_inner.comp (continuous_id.prodMk continuous_const)) continuous_const
    exact inner_self_eq_zero.mp (closure_minimal h_inner_span h_closed hw_mem)

/-- Evaluation of an element `f : FeatureRKHS Φ` at `x : X` is the inner product
`⟪(f : H), Φ x⟫_ℝ`. -/
@[simp, grind =]
theorem coe_apply (Φ : X → H) (f : FeatureRKHS Φ) (x : X) :
    f x = ⟪(f : H), Φ x⟫_ℝ :=
  rfl

/-- Under `FeatureRKHS Φ`, the unit kernel section at `x : X` is represented in `H` by `Φ x`. -/
theorem kerFun_one [CompleteSpace H] (Φ : X → H) (x : X) :
    (RKHS.kerFun (FeatureRKHS Φ) x 1 : H) = Φ x := by
  let φx : FeatureRKHS Φ := ⟨⟨Φ x, subset_closure (Submodule.subset_span ⟨x, rfl⟩)⟩⟩
  have h_eq : RKHS.kerFun (FeatureRKHS Φ) x 1 = φx := by
    refine ext_inner_right ℝ fun g ↦ ?_
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one, coe_apply,
      real_inner_comm]
    change ⟪Φ x, (g : H)⟫_ℝ = ⟪(φx : H), (g : H)⟫_ℝ
    rfl
  exact congrArg (fun z : FeatureRKHS Φ ↦ (z : H)) h_eq

/-- The reproducing kernel of `FeatureRKHS Φ` evaluated on unit scalars equals `⟪Φ x, Φ y⟫_ℝ`. -/
theorem kernel_apply [CompleteSpace H] (Φ : X → H) (x y : X) :
    RKHS.kernel (FeatureRKHS Φ) x y 1 = ⟪Φ x, Φ y⟫_ℝ := by
  calc
    RKHS.kernel (FeatureRKHS Φ) x y 1 = RKHS.kerFun (FeatureRKHS Φ) y 1 x :=
      (RKHS.kerFun_apply (H := FeatureRKHS Φ) y 1 x).symm
    _ = ⟪(RKHS.kerFun (FeatureRKHS Φ) y 1 : H), Φ x⟫_ℝ := coe_apply Φ _ x
    _ = ⟪Φ y, Φ x⟫_ℝ := by rw [kerFun_one]
    _ = ⟪Φ x, Φ y⟫_ℝ := real_inner_comm _ _

/-- Every element `f : H` projects via orthogonal projection onto `FeatureRKHS Φ` to a function
`g : FeatureRKHS Φ` satisfying `∀ x, g x = ⟪f, Φ x⟫_ℝ` and `‖g‖ ≤ ‖f‖`. -/
theorem exists_eq_inner_norm_le [CompleteSpace H] (Φ : X → H) (f : H) :
    ∃ g : FeatureRKHS Φ, (∀ x, g x = ⟪f, Φ x⟫_ℝ) ∧ ‖g‖ ≤ ‖f‖ := by
  let K : Submodule ℝ H := (Submodule.span ℝ (Set.range Φ)).topologicalClosure
  let g : FeatureRKHS Φ := ⟨⟨K.starProjection f, K.starProjection_apply_mem f⟩⟩
  refine ⟨g, fun x ↦ ?_, ?_⟩
  · rw [coe_apply]
    have hmem : Φ x ∈ K := subset_closure (Submodule.subset_span ⟨x, rfl⟩)
    have horth : f - K.starProjection f ∈ Kᗮ := K.sub_starProjection_mem_orthogonal f
    have hzero : ⟪Φ x, f - K.starProjection f⟫_ℝ = 0 := horth (Φ x) hmem
    rw [real_inner_comm, inner_sub_left, sub_eq_zero] at hzero
    exact hzero.symm
  · rw [← norm_coe]
    exact K.norm_starProjection_apply_le f

/-- Every function in `FeatureRKHS Φ` is continuous when `Φ` is continuous. -/
theorem continuous [TopologicalSpace X] (Φ : X → H) (hΦ : Continuous Φ)
    (g : FeatureRKHS Φ) : Continuous g :=
  continuous_inner.comp (continuous_const.prodMk hΦ)

/-- When `X` is compact and `Φ : X → H` is continuous, the natural inclusion of `FeatureRKHS Φ`
into `C(X, ℝ)` is a continuous linear map. -/
def toContinuousMapCLM [TopologicalSpace X] [CompactSpace X]
    (Φ : X → H) (hΦ : Continuous Φ) :
    FeatureRKHS Φ →L[ℝ] C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨⇑g, FeatureRKHS.continuous Φ hΦ g⟩
      map_add' := fun g₁ g₂ ↦ by
        ext x
        simp only [ContinuousMap.coe_mk, ContinuousMap.coe_add, Pi.add_apply, coe_apply, coe_add,
          inner_add_left]
      map_smul' := fun c g ↦ by
        ext x
        simp only [ContinuousMap.coe_mk, ContinuousMap.coe_smul, Pi.smul_apply, RingHom.id_apply,
          smul_eq_mul, coe_apply, coe_smul, real_inner_smul_left] }
    (⨆ y : X, ‖Φ y‖)
    (fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [ContinuousMap.norm_le _
        (mul_nonneg (Real.iSup_nonneg fun y ↦ norm_nonneg (Φ y)) (norm_nonneg g))]
      intro x
      rw [ContinuousMap.coe_mk, coe_apply]
      have hsup : ‖Φ x‖ ≤ ⨆ y : X, ‖Φ y‖ :=
        le_ciSup (isCompact_range hΦ.norm).bddAbove x
      calc
        |⟪(g : H), Φ x⟫_ℝ| = ‖⟪(g : H), Φ x⟫_ℝ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(g : H)‖ * ‖Φ x‖ := norm_inner_le_norm _ _
        _ = ‖Φ x‖ * ‖g‖ := by rw [mul_comm, norm_coe]
        _ ≤ (⨆ y : X, ‖Φ y‖) * ‖g‖ :=
          mul_le_mul_of_nonneg_right hsup (norm_nonneg g))

@[simp, grind =]
theorem toContinuousMapCLM_apply [TopologicalSpace X] [CompactSpace X]
    (Φ : X → H) (hΦ : Continuous Φ) (g : FeatureRKHS Φ) (x : X) :
    toContinuousMapCLM Φ hΦ g x = g x := by
  rfl

end FeatureRKHS

/-- Matrix of scalar multiplication operators associated with a real kernel `k : X → X → ℝ`. -/
def kernelMatrix {X : Type*} (k : X → X → ℝ) : Matrix X X (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun x y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (k x y)

@[simp]
theorem kernelMatrix_apply {X : Type*} (k : X → X → ℝ) (x y : X) (v : ℝ) :
    kernelMatrix k x y v = v * k x y := by
  rfl

/-- Bridge to `TauCeti.positiveDefiniteKernelOperator`: `kernelMatrix k` equals
`TauCeti.positiveDefiniteKernelOperator k`. -/
theorem kernelMatrix_eq_positiveDefiniteKernelOperator {X : Type*} (k : X → X → ℝ) :
    kernelMatrix k = TauCeti.positiveDefiniteKernelOperator k :=
  Matrix.ext fun x y ↦ ContinuousLinearMap.ext fun v ↦ by
    simp only [kernelMatrix_apply, TauCeti.positiveDefiniteKernelOperator_apply, mul_comm]

/-- The operator-valued kernel matrix `kernelMatrix k` associated with a continuous positive
semidefinite scalar kernel `k` is positive semidefinite. -/
theorem posSemidef_kernelMatrix {X : Type*} [TopologicalSpace X] {k : X → X → ℝ}
    (hk : IsPSDContinuousKernel k) : (kernelMatrix k).PosSemidef := by
  rw [kernelMatrix_eq_positiveDefiniteKernelOperator]
  exact TauCeti.posSemidef_positiveDefiniteKernelOperator hk.matrixPosSemidef

/-- The canonical reproducing kernel Hilbert space associated with a continuous positive
semidefinite scalar kernel `k : X → X → ℝ`, constructed via Moore–Aronszajn completion. -/
@[expose]
def ScalarRKHS {X : Type*} [TopologicalSpace X] {k : X → X → ℝ}
    (hk : IsPSDContinuousKernel k) : Type _ :=
  @RKHS.OfKernel ℝ _ X ℝ _ _ _ (kernelMatrix k) ⟨posSemidef_kernelMatrix hk⟩

namespace ScalarRKHS

variable {X : Type*} [TopologicalSpace X] {k : X → X → ℝ}

/-- Auxiliary seminormed additive commutative group instance on `RKHS.H₀ (kernelMatrix k)`. -/
@[expose, reducible]
def toSeminormedH0 (hk : IsPSDContinuousKernel k) :
    SeminormedAddCommGroup (RKHS.H₀ (kernelMatrix k)) :=
  @RKHS.instSeminormedAddCommGroupH₀ ℝ _ X ℝ _ _ _ (kernelMatrix k)
    ⟨posSemidef_kernelMatrix hk⟩

/-- Auxiliary inner product space instance on `RKHS.H₀ (kernelMatrix k)`. -/
@[expose, reducible]
def toInnerH0 (hk : IsPSDContinuousKernel k) :
    @InnerProductSpace ℝ (RKHS.H₀ (kernelMatrix k)) _ (toSeminormedH0 hk) :=
  @RKHS.instInnerProductSpaceH₀ ℝ _ X ℝ _ _ _ (kernelMatrix k)
    ⟨posSemidef_kernelMatrix hk⟩

/-- Auxiliary normed additive commutative group instance on the Moore–Aronszajn completion. -/
@[expose, reducible]
def toOfKernelNormedAddCommGroup (hk : IsPSDContinuousKernel k) :
    NormedAddCommGroup (@RKHS.OfKernel ℝ _ X ℝ _ _ _ (kernelMatrix k)
      ⟨posSemidef_kernelMatrix hk⟩) :=
  @UniformSpace.Completion.instNormedAddCommGroup (RKHS.H₀ (kernelMatrix k))
    (toSeminormedH0 hk)

/-- Auxiliary inner product space instance on the Moore–Aronszajn completion. -/
@[expose, reducible]
def toOfKernelInnerProductSpace (hk : IsPSDContinuousKernel k) :
    @InnerProductSpace ℝ (@RKHS.OfKernel ℝ _ X ℝ _ _ _ (kernelMatrix k)
      ⟨posSemidef_kernelMatrix hk⟩) _
      (toOfKernelNormedAddCommGroup hk).toSeminormedAddCommGroup :=
  let _ := toSeminormedH0 hk
  let _ := toInnerH0 hk
  @UniformSpace.Completion.innerProductSpace ℝ (RKHS.H₀ (kernelMatrix k)) _ _ _

/-- Auxiliary completeness proof for the Moore–Aronszajn completion of `k`. -/
theorem toOfKernelCompleteSpace (hk : IsPSDContinuousKernel k) :
    @CompleteSpace (@RKHS.OfKernel ℝ _ X ℝ _ _ _ (kernelMatrix k)
      ⟨posSemidef_kernelMatrix hk⟩)
      (toOfKernelNormedAddCommGroup hk).toUniformSpace :=
  @UniformSpace.Completion.completeSpace (RKHS.H₀ (kernelMatrix k))
    (@PseudoMetricSpace.toUniformSpace (RKHS.H₀ (kernelMatrix k))
      (@SeminormedAddCommGroup.toPseudoMetricSpace (RKHS.H₀ (kernelMatrix k))
        (toSeminormedH0 hk)))

/-- Auxiliary `RKHS` instance on the Moore–Aronszajn completion of `k`. -/
@[expose, reducible]
def toOfKernelRKHS (hk : IsPSDContinuousKernel k) :
    @RKHS ℝ (@RKHS.OfKernel ℝ _ X ℝ _ _ _ (kernelMatrix k)
      ⟨posSemidef_kernelMatrix hk⟩) X ℝ _ _ _
      (toOfKernelNormedAddCommGroup hk) (toOfKernelInnerProductSpace hk) :=
  let _ := toSeminormedH0 hk
  let _ := toInnerH0 hk
  @RKHS.OfKernel.instRKHS ℝ _ X ℝ _ _ _ (kernelMatrix k) ⟨posSemidef_kernelMatrix hk⟩

instance instNormedAddCommGroup (hk : IsPSDContinuousKernel k) :
    NormedAddCommGroup (ScalarRKHS hk) :=
  toOfKernelNormedAddCommGroup hk

instance instInnerProductSpace (hk : IsPSDContinuousKernel k) :
    InnerProductSpace ℝ (ScalarRKHS hk) :=
  toOfKernelInnerProductSpace hk

instance instCompleteSpace (hk : IsPSDContinuousKernel k) :
    CompleteSpace (ScalarRKHS hk) :=
  toOfKernelCompleteSpace hk

instance instRKHS (hk : IsPSDContinuousKernel k) :
    RKHS ℝ (ScalarRKHS hk) X ℝ :=
  toOfKernelRKHS hk

/-- The canonical feature map `x ↦ k(·, x)` from `X` into `ScalarRKHS hk`. -/
def featureMap (hk : IsPSDContinuousKernel k) (x : X) : ScalarRKHS hk :=
  RKHS.kerFun (ScalarRKHS hk) x 1

/-- The reproducing kernel of `ScalarRKHS hk` agrees with `k` on unit scalars. -/
theorem kernel_apply (hk : IsPSDContinuousKernel k) (x y : X) :
    RKHS.kernel (ScalarRKHS hk) x y 1 = k x y := by
  let _ := toSeminormedH0 hk
  let _ := toInnerH0 hk
  have h : RKHS.kernel (ScalarRKHS hk) x y = kernelMatrix k x y :=
    congrFun (congrFun (@RKHS.OfKernel.kernel_ofKernel ℝ _ X ℝ _ _ _ (kernelMatrix k)
      ⟨posSemidef_kernelMatrix hk⟩) x) y
  rw [h]
  simp [kernelMatrix_apply]

/-- Reproducing identity for `ScalarRKHS.featureMap`:
`⟪featureMap hk x, featureMap hk y⟫_ℝ = k x y`. -/
@[simp, grind =]
theorem inner_featureMap (hk : IsPSDContinuousKernel k) (x y : X) :
    ⟪featureMap hk x, featureMap hk y⟫_ℝ = k x y := by
  calc
    ⟪featureMap hk x, featureMap hk y⟫_ℝ
      = ⟪(1 : ℝ), RKHS.kerFun (ScalarRKHS hk) y 1 x⟫_ℝ :=
          RKHS.kerFun_inner (H := ScalarRKHS hk) x 1 _
    _ = ⟪(1 : ℝ), RKHS.kernel (ScalarRKHS hk) x y 1⟫_ℝ := by
          rw [RKHS.kerFun_apply (H := ScalarRKHS hk)]
    _ = ⟪(1 : ℝ), k x y⟫_ℝ := by rw [kernel_apply hk]
    _ = k x y := by simp

/-- The reproducing kernel sections `featureMap hk x` have dense linear span in `ScalarRKHS hk`. -/
theorem span_featureMap_dense (hk : IsPSDContinuousKernel k) :
    (Submodule.span ℝ (Set.range (featureMap hk))).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hmem := RKHS.kerFun_dense (H := ScalarRKHS hk)
  rw [eq_top_iff] at hmem
  refine closure_mono ?_ (hmem trivial)
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨x, c, rfl⟩
    have hker : RKHS.kerFun (ScalarRKHS hk) x c = c • featureMap hk x := by
      rw [featureMap, ← map_smul, smul_eq_mul, mul_one]
    rw [hker]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨x, rfl⟩)
  | zero => exact Submodule.zero_mem _
  | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
  | smul r u _ hu => exact Submodule.smul_mem _ r hu

/-- Canonical linear isometric equivalence between `ScalarRKHS hk` and the upstream Kolmogorov
Hilbert space `hk.matrixPosSemidef.KolmogorovSpace`. -/
def equivKolmogorovSpace (hk : IsPSDContinuousKernel k) :
    ScalarRKHS hk ≃ₗᵢ[ℝ] hk.matrixPosSemidef.KolmogorovSpace :=
  (hk.matrixPosSemidef.kolmogorovEquiv (featureMap hk) (inner_featureMap hk)
    (span_featureMap_dense hk)).symm

@[simp]
theorem equivKolmogorovSpace_featureMap (hk : IsPSDContinuousKernel k) (x : X) :
    equivKolmogorovSpace hk (featureMap hk x) = hk.matrixPosSemidef.kolmogorovFeature x := by
  rw [equivKolmogorovSpace, LinearIsometryEquiv.symm_apply_eq,
    Matrix.PosSemidef.kolmogorovEquiv_apply]

@[simp]
theorem equivKolmogorovSpace_symm_kolmogorovFeature (hk : IsPSDContinuousKernel k) (x : X) :
    (equivKolmogorovSpace hk).symm (hk.matrixPosSemidef.kolmogorovFeature x) = featureMap hk x :=
  Matrix.PosSemidef.kolmogorovEquiv_apply _ _ _ _ x

/-- The canonical feature map `ScalarRKHS.featureMap hk` is continuous whenever `k` is a
continuous positive semidefinite kernel. -/
theorem continuous_featureMap (hk : IsPSDContinuousKernel k) :
    Continuous (featureMap hk) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ y : X, ‖featureMap hk y - featureMap hk x‖ =
      √(k y y - 2 * k y x + k x x) := fun y ↦ by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℝ), RCLike.re_to_real, inner_sub_left, inner_sub_right,
      inner_sub_right, inner_featureMap, inner_featureMap, inner_featureMap, inner_featureMap,
      hk.symm x y]
    ring_nf
  simp_rw [hnorm]
  have hk1 : Continuous (fun y : X ↦ k y y) :=
    hk.continuous.comp (continuous_id.prodMk continuous_id)
  have hk2 : Continuous (fun y : X ↦ k y x) :=
    hk.continuous.comp (continuous_id.prodMk continuous_const)
  have hcont : Continuous (fun y : X ↦ √(k y y - 2 * k y x + k x x)) :=
    ((hk1.sub (hk2.const_mul 2)).add continuous_const).sqrt
  have hzero : √(k x x - 2 * k x x + k x x) = 0 := by
    have h0 : k x x - 2 * k x x + k x x = 0 := by ring
    rw [h0, Real.sqrt_zero]
  have ht := (hcont.continuousAt (x := x)).tendsto
  rw [hzero] at ht
  exact ht

end ScalarRKHS

/-! ### Kernel mean embeddings and Maximum Mean Discrepancy -/

/-- The kernel mean embedding of a measure `μ` on `X` with respect to a feature map
`Φ : X → H` into a real Hilbert space `H`, defined as the Bochner integral `∫ x, Φ x ∂μ`. -/
def featureMeanEmbedding {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : X → H) (μ : Measure X) : H :=
  ∫ x, Φ x ∂μ

theorem featureMeanEmbedding_def {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : X → H) (μ : Measure X) :
    featureMeanEmbedding Φ μ = ∫ x, Φ x ∂μ := by
  rfl

/-- Any continuous feature map `Φ : X → H` on a compact space `X` is Bochner integrable with
respect to every finite Borel measure on `X`. -/
theorem integrable_of_continuous_of_compactSpace {X H : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup H]
    {Φ : X → H} (hΦ : Continuous Φ) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable Φ μ :=
  Integrable.of_bound
    (hΦ.stronglyMeasurable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace Φ)).aestronglyMeasurable
    (iSup fun x : X ↦ ‖Φ x‖)
    (Filter.Eventually.of_forall fun x ↦
      le_ciSup (isCompact_range hΦ.norm).bddAbove x)

/-- Reproducing identity for the kernel mean embedding: when `Φ` is `μ`-integrable, the inner
product `⟪f, featureMeanEmbedding Φ μ⟫_ℝ` equals `∫ x, ⟪f, Φ x⟫_ℝ ∂μ`. -/
theorem inner_featureMeanEmbedding {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : X → H} {μ : Measure X} (hΦ : Integrable Φ μ) (f : H) :
    ⟪f, featureMeanEmbedding Φ μ⟫_ℝ = ∫ x, ⟪f, Φ x⟫_ℝ ∂μ :=
  ((innerSL ℝ f).integral_comp_comm hΦ).symm

/-- The kernel mean embedding of a Dirac measure `Measure.dirac x` is the feature vector `Φ x`. -/
@[simp, grind =]
theorem featureMeanEmbedding_dirac {X H : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : X → H) (x : X) :
    featureMeanEmbedding Φ (Measure.dirac x) = Φ x := by
  rw [featureMeanEmbedding_def, integral_dirac]

/-- The kernel mean embedding of a Dirac measure `Measure.dirac x` equals `Φ x` whenever `Φ` is
continuous and `X` or `H` is second-countable. -/
theorem featureMeanEmbedding_dirac_of_continuous {X H : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopologyEither X H] {Φ : X → H} (hΦ : Continuous Φ) (x : X) :
    featureMeanEmbedding Φ (Measure.dirac x) = Φ x := by
  rw [featureMeanEmbedding_def, integral_dirac' Φ x hΦ.stronglyMeasurable]

/-- Compatibility of `ScalarRKHS.equivKolmogorovSpace` with `featureMeanEmbedding` and
`Matrix.PosSemidef.kernelMeanEmbedding`. -/
theorem ScalarRKHS.equivKolmogorovSpace_featureMeanEmbedding {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {k : X → X → ℝ} (hk : IsPSDContinuousKernel k) (μ : Measure X) :
    ScalarRKHS.equivKolmogorovSpace hk (featureMeanEmbedding (ScalarRKHS.featureMap hk) μ) =
      hk.matrixPosSemidef.kernelMeanEmbedding μ := by
  rw [featureMeanEmbedding_def, Matrix.PosSemidef.kernelMeanEmbedding_def]
  let L : ScalarRKHS hk →L[ℝ] hk.matrixPosSemidef.KolmogorovSpace :=
    (ScalarRKHS.equivKolmogorovSpace hk).toContinuousLinearEquiv.toContinuousLinearMap
  change L (∫ x, ScalarRKHS.featureMap hk x ∂μ) = ∫ x, hk.matrixPosSemidef.kolmogorovFeature x ∂μ
  by_cases hμ : Integrable (ScalarRKHS.featureMap hk) μ
  · rw [← L.integral_comp_comm hμ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact ScalarRKHS.equivKolmogorovSpace_featureMap hk x
  · have hμ' : ¬ Integrable hk.matrixPosSemidef.kolmogorovFeature μ := by
      intro hint
      let Linv : hk.matrixPosSemidef.KolmogorovSpace →L[ℝ] ScalarRKHS hk :=
        (ScalarRKHS.equivKolmogorovSpace hk).symm.toContinuousLinearEquiv.toContinuousLinearMap
      have hcomp := Linv.integrable_comp hint
      have heq : (fun x ↦ Linv (hk.matrixPosSemidef.kolmogorovFeature x)) =
          ScalarRKHS.featureMap hk :=
        funext fun x ↦ ScalarRKHS.equivKolmogorovSpace_symm_kolmogorovFeature hk x
      rw [heq] at hcomp
      exact hμ hcomp
    rw [integral_undef hμ, integral_undef hμ', map_zero]

/-- The Maximum Mean Discrepancy (MMD) between two measures `μ` and `ν` on `X` with respect
to a feature map `Φ : X → H`, defined as `‖featureMeanEmbedding Φ μ - featureMeanEmbedding Φ ν‖`. -/
def mmdDist {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : X → H) (μ ν : Measure X) : ℝ :=
  ‖featureMeanEmbedding Φ μ - featureMeanEmbedding Φ ν‖

theorem mmdDist_def {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : X → H) (μ ν : Measure X) :
    mmdDist Φ μ ν = ‖featureMeanEmbedding Φ μ - featureMeanEmbedding Φ ν‖ := by
  rfl

/-- Nonnegativity of Maximum Mean Discrepancy. -/
theorem mmdDist_nonneg {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : X → H) (μ ν : Measure X) :
    0 ≤ mmdDist Φ μ ν :=
  norm_nonneg _

/-- Self-distance vanishes for Maximum Mean Discrepancy. -/
@[simp]
theorem mmdDist_self {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : X → H) (μ : Measure X) :
    mmdDist Φ μ μ = 0 := by
  simp [mmdDist_def]

/-- Symmetry of Maximum Mean Discrepancy. -/
theorem mmdDist_comm {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : X → H) (μ ν : Measure X) :
    mmdDist Φ μ ν = mmdDist Φ ν μ := by
  rw [mmdDist_def, mmdDist_def, norm_sub_rev]

/-- Triangle inequality for Maximum Mean Discrepancy. -/
theorem mmdDist_triangle {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : X → H) (μ ν ρ : Measure X) :
    mmdDist Φ μ ρ ≤ mmdDist Φ μ ν + mmdDist Φ ν ρ :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Gretton et al. (2012), Lemma 4: when `Φ` is integrable with respect to both `μ` and `ν`,
the Maximum Mean Discrepancy equals the supremum of `∫ x, g x ∂μ - ∫ x, g x ∂ν` over the
closed unit ball of `FeatureRKHS Φ`. -/
theorem mmdDist_eq_sSup_integral_sub {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : X → H} {μ ν : Measure X} (hμ : Integrable Φ μ) (hν : Integrable Φ ν) :
    mmdDist Φ μ ν =
      sSup {r : ℝ | ∃ g : FeatureRKHS Φ, ‖g‖ ≤ 1 ∧ r = ∫ x, g x ∂μ - ∫ x, g x ∂ν} := by
  let Δ : H := featureMeanEmbedding Φ μ - featureMeanEmbedding Φ ν
  let S : Set ℝ := {r : ℝ | ∃ g : FeatureRKHS Φ, ‖g‖ ≤ 1 ∧ r = ∫ x, g x ∂μ - ∫ x, g x ∂ν}
  change ‖Δ‖ = sSup S
  have hS_nonempty : S.Nonempty := ⟨0, ⟨0, by rw [← FeatureRKHS.norm_coe]; simp, by simp⟩⟩
  have h_upper : ∀ r ∈ S, r ≤ ‖Δ‖ := by
    rintro r ⟨g, hg_norm, rfl⟩
    have h_inner : ∫ x, g x ∂μ - ∫ x, g x ∂ν = ⟪(g : H), Δ⟫_ℝ := by
      simp_rw [FeatureRKHS.coe_apply]
      rw [← inner_featureMeanEmbedding hμ (g : H), ← inner_featureMeanEmbedding hν (g : H),
        inner_sub_right]
    rw [h_inner]
    calc
      ⟪(g : H), Δ⟫_ℝ ≤ ‖⟪(g : H), Δ⟫_ℝ‖ := le_abs_self _
      _ ≤ ‖(g : H)‖ * ‖Δ‖ := norm_inner_le_norm _ _
      _ = ‖g‖ * ‖Δ‖ := by rw [FeatureRKHS.norm_coe]
      _ ≤ 1 * ‖Δ‖ := mul_le_mul_of_nonneg_right hg_norm (norm_nonneg Δ)
      _ = ‖Δ‖ := one_mul _
  have hS_bdd : BddAbove S := ⟨‖Δ‖, h_upper⟩
  refine le_antisymm ?_ (csSup_le hS_nonempty h_upper)
  by_cases hΔ : Δ = 0
  · rw [hΔ, norm_zero]
    exact le_csSup hS_bdd ⟨0, by rw [← FeatureRKHS.norm_coe]; simp, by simp⟩
  · have hnorm_pos : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ
    let f : H := ‖Δ‖⁻¹ • Δ
    obtain ⟨g, hg_eq, hg_norm⟩ := FeatureRKHS.exists_eq_inner_norm_le Φ f
    have hg_le : ‖g‖ ≤ 1 := hg_norm.trans (by
      simp [f, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), hnorm_pos.ne'])
    have hg_val : ‖Δ‖ = ∫ x, g x ∂μ - ∫ x, g x ∂ν := by
      simp_rw [hg_eq]
      rw [← inner_featureMeanEmbedding hμ f, ← inner_featureMeanEmbedding hν f, ← inner_sub_right]
      change ‖Δ‖ = ⟪‖Δ‖⁻¹ • Δ, Δ⟫_ℝ
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
        inv_mul_cancel_left₀ hnorm_pos.ne']
    exact le_csSup hS_bdd ⟨g, hg_le, hg_val⟩

private theorem featureMeanEmbedding_finsetSum_smul_dirac {X H ι : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Fintype ι] (Φ : X → H) (a : ι → ℝ≥0) (x : ι → X) :
    featureMeanEmbedding Φ (∑ i, a i • Measure.dirac (x i)) =
      ∑ i, (a i : ℝ) • Φ (x i) := by
  rw [featureMeanEmbedding_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_nnreal_measure, integral_dirac]
    rfl
  · intro i _
    exact (integrable_dirac (f := Φ) eNorm_lt_top).smul_measure ENNReal.coe_ne_top

/-- Empirical quadratic form identity for Maximum Mean Discrepancy on finite nonnegative weighted
combinations of Dirac measures (V-statistic formula). -/
theorem mmdDist_sq_empirical {X H ι κ : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Fintype ι] [Fintype κ] (Φ : X → H) (a : ι → ℝ≥0) (x : ι → X) (b : κ → ℝ≥0) (y : κ → X) :
    mmdDist Φ (∑ i, a i • Measure.dirac (x i)) (∑ j, b j • Measure.dirac (y j)) ^ 2 =
      (∑ i, ∑ j, (a i : ℝ) * (a j : ℝ) * ⟪Φ (x i), Φ (x j)⟫_ℝ) -
        2 * (∑ i, ∑ j, (a i : ℝ) * (b j : ℝ) * ⟪Φ (x i), Φ (y j)⟫_ℝ) +
        ∑ i, ∑ j, (b i : ℝ) * (b j : ℝ) * ⟪Φ (y i), Φ (y j)⟫_ℝ := by
  rw [mmdDist_def, featureMeanEmbedding_finsetSum_smul_dirac,
    featureMeanEmbedding_finsetSum_smul_dirac, ← real_inner_self_eq_norm_sq, inner_sub_left,
    inner_sub_right, inner_sub_right]
  rw [inner_sum_smul (fun i ↦ (a i : ℝ)) (fun i ↦ Φ (x i)) (fun i ↦ (a i : ℝ)) (fun i ↦ Φ (x i))]
  rw [inner_sum_smul (fun i ↦ (a i : ℝ)) (fun i ↦ Φ (x i)) (fun j ↦ (b j : ℝ)) (fun j ↦ Φ (y j))]
  rw [inner_sum_smul (fun i ↦ (b i : ℝ)) (fun i ↦ Φ (y i)) (fun j ↦ (a j : ℝ)) (fun j ↦ Φ (x j))]
  rw [inner_sum_smul (fun i ↦ (b i : ℝ)) (fun i ↦ Φ (y i)) (fun j ↦ (b j : ℝ)) (fun j ↦ Φ (y j))]
  have hcomm : ∑ i : κ, ∑ j : ι, (b i : ℝ) * (a j : ℝ) * ⟪Φ (y i), Φ (x j)⟫_ℝ =
      ∑ i : ι, ∑ j : κ, (a i : ℝ) * (b j : ℝ) * ⟪Φ (x i), Φ (y j)⟫_ℝ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm]
    ring
  rw [hcomm]
  ring

/-- Kernel-matrix form of the empirical Maximum Mean Discrepancy quadratic form identity for any
continuous positive semidefinite scalar kernel `k`. -/
theorem mmdDist_sq_empirical_scalarRKHS {X ι κ : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype ι] [Fintype κ] {k : X → X → ℝ} (hk : IsPSDContinuousKernel k)
    (a : ι → ℝ≥0) (x : ι → X) (b : κ → ℝ≥0) (y : κ → X) :
    mmdDist (ScalarRKHS.featureMap hk)
        (∑ i, a i • Measure.dirac (x i)) (∑ j, b j • Measure.dirac (y j)) ^ 2 =
      (∑ i, ∑ j, (a i : ℝ) * (a j : ℝ) * k (x i) (x j)) -
        2 * (∑ i, ∑ j, (a i : ℝ) * (b j : ℝ) * k (x i) (y j)) +
        ∑ i, ∑ j, (b i : ℝ) * (b j : ℝ) * k (y i) (y j) := by
  simpa [ScalarRKHS.inner_featureMap] using
    mmdDist_sq_empirical (ScalarRKHS.featureMap hk) a x b y

/-! ### Universality and characteristicness -/

/-- A continuous feature map `Φ : X → H` on a compact space `X` is universal if the canonical
inclusion of its RKHS `FeatureRKHS Φ` into `C(X, ℝ)` has dense range in the uniform topology. -/
def IsUniversalFeatureMap {X H : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : X → H) (hΦ : Continuous Φ) : Prop :=
  DenseRange (FeatureRKHS.toContinuousMapCLM Φ hΦ)

theorem isUniversalFeatureMap_def {X H : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : X → H) (hΦ : Continuous Φ) :
    IsUniversalFeatureMap Φ hΦ ↔ DenseRange (FeatureRKHS.toContinuousMapCLM Φ hΦ) :=
  Iff.rfl

/-- Characterization of universal feature maps: a continuous feature map `Φ : X → H` on a
compact space is universal if and only if every `f : C(X, ℝ)` is uniformly approximated by
functions `x ↦ ⟪v, Φ x⟫_ℝ` with `v : H`. -/
theorem isUniversalFeatureMap_iff {X H : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : X → H) (hΦ : Continuous Φ) :
    IsUniversalFeatureMap Φ hΦ ↔
      ∀ (f : C(X, ℝ)) (ε : ℝ), 0 < ε → ∃ v : H, ∀ x : X, |⟪v, Φ x⟫_ℝ - f x| < ε := by
  rw [isUniversalFeatureMap_def, Metric.denseRange_iff]
  constructor
  · intro huniv f ε hε
    obtain ⟨g, hg⟩ := huniv f ε hε
    refine ⟨(g : H), fun x ↦ ?_⟩
    have hle := ContinuousMap.norm_coe_le_norm (FeatureRKHS.toContinuousMapCLM Φ hΦ g - f) x
    rw [ContinuousMap.coe_sub, Pi.sub_apply, FeatureRKHS.toContinuousMapCLM_apply,
      FeatureRKHS.coe_apply] at hle
    rw [Real.norm_eq_abs, ← dist_eq_norm, dist_comm] at hle
    exact hle.trans_lt hg
  · intro happrox f ε hε
    obtain ⟨v, hv⟩ := happrox f (ε / 2) (div_pos hε zero_lt_two)
    obtain ⟨g, hg_eq, _⟩ := FeatureRKHS.exists_eq_inner_norm_le Φ v
    refine ⟨g, ?_⟩
    have hle : dist (FeatureRKHS.toContinuousMapCLM Φ hΦ g) f ≤ ε / 2 := by
      rw [ContinuousMap.dist_le (div_pos hε zero_lt_two).le]
      intro x
      rw [FeatureRKHS.toContinuousMapCLM_apply, hg_eq x, Real.dist_eq]
      exact (hv x).le
    rw [dist_comm]
    linarith

/-- For any continuous positive semidefinite kernel `k` on a compact space `X`, universality of
its canonical RKHS feature map `ScalarRKHS.featureMap hk` is equivalent to
`TauCeti.IsUniversalKernel k`. -/
theorem isUniversalFeatureMap_scalarRKHS_iff_isUniversalKernel {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {k : X → X → ℝ} (hk : IsPSDContinuousKernel k) :
    IsUniversalFeatureMap (ScalarRKHS.featureMap hk) (ScalarRKHS.continuous_featureMap hk) ↔
      TauCeti.IsUniversalKernel k := by
  let S : Submodule ℝ C(X, ℝ) := Submodule.span ℝ {φ : C(X, ℝ) | ∃ x, ⇑φ = k x}
  rw [isUniversalFeatureMap_iff, TauCeti.isUniversalKernel_def, Metric.dense_iff]
  constructor
  · intro huniv f ε hε
    obtain ⟨v, hv⟩ := huniv f (ε / 2) (div_pos hε zero_lt_two)
    have hmem := ScalarRKHS.span_featureMap_dense hk
    rw [eq_top_iff] at hmem
    have hv_cl : v ∈ closure (Submodule.span ℝ (Set.range (ScalarRKHS.featureMap hk)) :
        Set (ScalarRKHS hk)) := hmem trivial
    let M : ℝ := sSup (Set.range fun y : X ↦ ‖ScalarRKHS.featureMap hk y‖) + 1
    have hbdd : BddAbove (Set.range fun y : X ↦ ‖ScalarRKHS.featureMap hk y‖) :=
      (isCompact_range (ScalarRKHS.continuous_featureMap hk).norm).bddAbove
    have hM_pos : 0 < M := by
      by_cases hX : Nonempty X
      · obtain ⟨x₀⟩ := hX
        have h0 : 0 ≤ sSup (Set.range fun y : X ↦ ‖ScalarRKHS.featureMap hk y‖) :=
          (norm_nonneg _).trans (le_csSup hbdd ⟨x₀, rfl⟩)
        dsimp [M]; linarith
      · have hemp : (Set.range fun y : X ↦ ‖ScalarRKHS.featureMap hk y‖) = ∅ := by
          ext r; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
          intro y _; exact hX ⟨y⟩
        dsimp [M]; rw [hemp, Real.sSup_empty]; norm_num
    obtain ⟨u, hu_mem, hu_dist⟩ :=
      Metric.mem_closure_iff.mp hv_cl ((ε / 2) / M) (by positivity)
    have hu_in_S :
        (⟨fun y ↦ ⟪u, ScalarRKHS.featureMap hk y⟫_ℝ,
          continuous_inner.comp (continuous_const.prodMk (ScalarRKHS.continuous_featureMap hk))⟩ :
          C(X, ℝ)) ∈ S := by
      clear hu_dist
      induction hu_mem using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨x, rfl⟩
        refine Submodule.subset_span ⟨x, ?_⟩
        ext y
        exact ScalarRKHS.inner_featureMap hk x y
      | zero =>
        have h0 : (⟨fun y ↦ ⟪(0 : ScalarRKHS hk), ScalarRKHS.featureMap hk y⟫_ℝ,
            continuous_inner.comp
              (continuous_const.prodMk (ScalarRKHS.continuous_featureMap hk))⟩ :
            C(X, ℝ)) = 0 := by ext y; simp
        rw [h0]; exact S.zero_mem
      | add w₁ w₂ _ _ ih₁ ih₂ =>
        have hadd : (⟨fun y ↦ ⟪w₁ + w₂, ScalarRKHS.featureMap hk y⟫_ℝ,
            continuous_inner.comp
              (continuous_const.prodMk (ScalarRKHS.continuous_featureMap hk))⟩ :
            C(X, ℝ)) =
            ⟨fun y ↦ ⟪w₁, ScalarRKHS.featureMap hk y⟫_ℝ,
              continuous_inner.comp
                (continuous_const.prodMk (ScalarRKHS.continuous_featureMap hk))⟩ +
            ⟨fun y ↦ ⟪w₂, ScalarRKHS.featureMap hk y⟫_ℝ,
              continuous_inner.comp
                (continuous_const.prodMk (ScalarRKHS.continuous_featureMap hk))⟩ := by
          ext y; simp [inner_add_left]
        rw [hadd]; exact S.add_mem ih₁ ih₂
      | smul c w _ ih =>
        have hsmul : (⟨fun y ↦ ⟪c • w, ScalarRKHS.featureMap hk y⟫_ℝ,
            continuous_inner.comp
              (continuous_const.prodMk (ScalarRKHS.continuous_featureMap hk))⟩ :
            C(X, ℝ)) =
            c • ⟨fun y ↦ ⟪w, ScalarRKHS.featureMap hk y⟫_ℝ,
              continuous_inner.comp
                (continuous_const.prodMk (ScalarRKHS.continuous_featureMap hk))⟩ := by
          ext y; simp [inner_smul_left]
        rw [hsmul]; exact S.smul_mem c ih
    refine ⟨⟨fun y ↦ ⟪u, ScalarRKHS.featureMap hk y⟫_ℝ,
        continuous_inner.comp (continuous_const.prodMk (ScalarRKHS.continuous_featureMap hk))⟩,
      ?_, hu_in_S⟩
    rw [Metric.mem_ball, dist_comm]
    refine (ContinuousMap.dist_lt_iff hε).mpr fun y ↦ ?_
    rw [Real.dist_eq, ContinuousMap.coe_mk]
    have h1 : |⟪u - v, ScalarRKHS.featureMap hk y⟫_ℝ| ≤ ‖u - v‖ * M := by
      have hcs : |⟪u - v, ScalarRKHS.featureMap hk y⟫_ℝ| ≤
          ‖u - v‖ * ‖ScalarRKHS.featureMap hk y‖ :=
        abs_real_inner_le_norm _ _
      have hyM : ‖ScalarRKHS.featureMap hk y‖ ≤ M := by
        dsimp [M]; linarith [le_csSup hbdd ⟨y, rfl⟩]
      exact hcs.trans (mul_le_mul_of_nonneg_left hyM (norm_nonneg _))
    have h2 : ‖u - v‖ * M < ε / 2 := by
      rw [← dist_eq_norm, dist_comm] at h1 ⊢
      exact (mul_lt_mul_of_pos_right hu_dist hM_pos).trans_eq (div_mul_cancel₀ _ hM_pos.ne')
    rw [abs_sub_comm]
    calc
      |⟪u, ScalarRKHS.featureMap hk y⟫_ℝ - f y|
        = |⟪u - v, ScalarRKHS.featureMap hk y⟫_ℝ + (⟪v, ScalarRKHS.featureMap hk y⟫_ℝ - f y)| := by
          rw [inner_sub_left, sub_add_sub_cancel]
      _ ≤ |⟪u - v, ScalarRKHS.featureMap hk y⟫_ℝ| + |⟪v, ScalarRKHS.featureMap hk y⟫_ℝ - f y| :=
          abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (h1.trans_lt h2) (hv y)
      _ = ε := add_halves ε
  · intro hdense f ε hε
    obtain ⟨g, hg_ball, hg_span⟩ := hdense f ε hε
    have hex : ∃ v : ScalarRKHS hk, ∀ y : X, ⟪v, ScalarRKHS.featureMap hk y⟫_ℝ = g y := by
      clear hg_ball
      induction hg_span using Submodule.span_induction with
      | mem φ hφ =>
        rcases hφ with ⟨x, hx⟩
        refine ⟨ScalarRKHS.featureMap hk x, fun y ↦ ?_⟩
        rw [ScalarRKHS.inner_featureMap, ← hx]
      | zero =>
        exact ⟨0, fun y ↦ by simp⟩
      | add φ₁ φ₂ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨v₁, hv₁⟩
        rcases ih₂ with ⟨v₂, hv₂⟩
        refine ⟨v₁ + v₂, fun y ↦ ?_⟩
        simp [inner_add_left, hv₁ y, hv₂ y]
      | smul c φ _ ih =>
        rcases ih with ⟨v, hv⟩
        refine ⟨c • v, fun y ↦ ?_⟩
        simp [inner_smul_left, hv y]
    obtain ⟨v, hv⟩ := hex
    refine ⟨v, fun y ↦ ?_⟩
    rw [hv y, ← Real.dist_eq, Real.dist_eq, ← Real.norm_eq_abs]
    have hdist : ‖g - f‖ < ε := by
      rw [← dist_eq_norm]
      exact Metric.mem_ball.mp hg_ball
    exact (ContinuousMap.norm_coe_le_norm (g - f) y).trans_lt hdist

/-- A feature map `Φ : X → H` is characteristic if its kernel mean embedding is injective on
probability measures over `X`. -/
def IsCharacteristicFeatureMap {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : X → H) : Prop :=
  Function.Injective (fun μ : ProbabilityMeasure X ↦ featureMeanEmbedding Φ (μ : Measure X))

theorem isCharacteristicFeatureMap_def {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : X → H) :
    IsCharacteristicFeatureMap Φ ↔
      Function.Injective (fun μ : ProbabilityMeasure X ↦ featureMeanEmbedding Φ (μ : Measure X)) :=
  Iff.rfl

@[grind =]
theorem isCharacteristicFeatureMap_iff {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : X → H) :
    IsCharacteristicFeatureMap Φ ↔
      ∀ μ ν : ProbabilityMeasure X,
        featureMeanEmbedding Φ (μ : Measure X) = featureMeanEmbedding Φ (ν : Measure X) → μ = ν :=
  Iff.rfl

/-- For a characteristic feature map, vanishing of Maximum Mean Discrepancy characterizes
equality of probability measures. -/
theorem IsCharacteristicFeatureMap.mmdDist_eq_zero_iff {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Φ : X → H} (hΦ : IsCharacteristicFeatureMap Φ) (μ ν : ProbabilityMeasure X) :
    mmdDist Φ (μ : Measure X) (ν : Measure X) = 0 ↔ μ = ν := by
  rw [mmdDist_def, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ hΦ h, fun h ↦ by rw [h]⟩

/-- Every universal continuous feature map on a compact metrizable space is characteristic. -/
theorem IsUniversalFeatureMap.isCharacteristicFeatureMap {X H : Type*}
    [TopologicalSpace X] [CompactSpace X] [PseudoMetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : X → H} (hΦ : Continuous Φ) (huniv : IsUniversalFeatureMap Φ hΦ) :
    IsCharacteristicFeatureMap Φ := by
  intro μ ν h_eq
  dsimp only at h_eq
  have hμ : Integrable Φ (μ : Measure X) := integrable_of_continuous_of_compactSpace hΦ _
  have hν : Integrable Φ (ν : Measure X) := integrable_of_continuous_of_compactSpace hΦ _
  have h_int_eq : ∀ f : C(X, ℝ), ∫ x, f x ∂(μ : Measure X) = ∫ x, f x ∂(ν : Measure X) := by
    intro f
    have h_abs : |∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X)| ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨v, hv⟩ := (isUniversalFeatureMap_iff Φ hΦ).mp huniv f (ε / 2)
        (div_pos hε zero_lt_two)
      let φ : C(X, ℝ) := ⟨fun x ↦ ⟪v, Φ x⟫_ℝ, continuous_inner.comp (continuous_const.prodMk hΦ)⟩
      have hφ_eq : ∫ x, φ x ∂(μ : Measure X) = ∫ x, φ x ∂(ν : Measure X) := by
        simp only [φ, ContinuousMap.coe_mk]
        rw [← inner_featureMeanEmbedding hμ v, ← inner_featureMeanEmbedding hν v, h_eq]
      let δ : X →ᵇ ℝ := (ContinuousMap.equivBoundedOfCompact X ℝ) (φ - f)
      have hδ_norm : ‖δ‖ ≤ ε / 2 := by
        rw [BoundedContinuousFunction.norm_le (div_pos hε zero_lt_two).le]
        intro x
        exact (hv x).le
      have hδ_μ : |∫ x, δ x ∂(μ : Measure X)| ≤ ε / 2 :=
        (BoundedContinuousFunction.norm_integral_le_norm (μ : Measure X) δ).trans hδ_norm
      have hδ_ν : |∫ x, δ x ∂(ν : Measure X)| ≤ ε / 2 :=
        (BoundedContinuousFunction.norm_integral_le_norm (ν : Measure X) δ).trans hδ_norm
      have h_sub_μ : ∫ x, δ x ∂(μ : Measure X) =
          ∫ x, φ x ∂(μ : Measure X) - ∫ x, f x ∂(μ : Measure X) := by
        have h1 : Integrable (fun x ↦ φ x) (μ : Measure X) :=
          ((ContinuousMap.equivBoundedOfCompact X ℝ) φ).integrable _
        have h2 : Integrable (fun x ↦ f x) (μ : Measure X) :=
          ((ContinuousMap.equivBoundedOfCompact X ℝ) f).integrable _
        simpa [δ] using integral_sub h1 h2
      have h_sub_ν : ∫ x, δ x ∂(ν : Measure X) =
          ∫ x, φ x ∂(ν : Measure X) - ∫ x, f x ∂(ν : Measure X) := by
        have h1 : Integrable (fun x ↦ φ x) (ν : Measure X) :=
          ((ContinuousMap.equivBoundedOfCompact X ℝ) φ).integrable _
        have h2 : Integrable (fun x ↦ f x) (ν : Measure X) :=
          ((ContinuousMap.equivBoundedOfCompact X ℝ) f).integrable _
        simpa [δ] using integral_sub h1 h2
      have h_diff : ∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X) =
          ∫ x, δ x ∂(ν : Measure X) - ∫ x, δ x ∂(μ : Measure X) := by
        linarith
      rw [h_diff]
      calc
        |∫ x, δ x ∂(ν : Measure X) - ∫ x, δ x ∂(μ : Measure X)|
          ≤ |∫ x, δ x ∂(ν : Measure X)| + |∫ x, δ x ∂(μ : Measure X)| := abs_sub _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add hδ_ν hδ_μ
        _ = ε := add_halves ε
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h_abs)
  have h_bcf_eq : ∀ b : X →ᵇ ℝ, ∫ x, b x ∂(μ : Measure X) = ∫ x, b x ∂(ν : Measure X) :=
    fun b ↦ h_int_eq ((ContinuousMap.equivBoundedOfCompact X ℝ).symm b)
  exact Subtype.ext (MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
    (μ := (μ : Measure X)) (ν := (ν : Measure X)) h_bcf_eq)

/-! ### Separating and non-separating witnesses on `Bool` -/

/-- Orthogonal one-hot feature map `Bool → EuclideanSpace ℝ (Fin 2)` mapping `false ↦ (1, 0)`
and `true ↦ (0, 1)`. -/
def boolOrthFeatureMap (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (if b then ![0, 1] else ![1, 0])

/-- The orthogonal one-hot feature map on `Bool` is continuous, universal, and characteristic. -/
theorem boolOrthFeatureMap_universal_and_characteristic :
    IsUniversalFeatureMap boolOrthFeatureMap continuous_of_discreteTopology ∧
      IsCharacteristicFeatureMap boolOrthFeatureMap := by
  have huniv : IsUniversalFeatureMap boolOrthFeatureMap continuous_of_discreteTopology := by
    rw [isUniversalFeatureMap_iff]
    intro f ε hε
    refine ⟨WithLp.toLp 2 ![f false, f true], fun b ↦ ?_⟩
    cases b <;>
      simpa [boolOrthFeatureMap, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using hε
  exact ⟨huniv, huniv.isCharacteristicFeatureMap⟩

/-- Constant feature map `Bool → EuclideanSpace ℝ (Fin 2)` mapping every point to `(1, 0)`. -/
def boolConstFeatureMap (_ : Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- The constant feature map on `Bool` is continuous yet fails to be characteristic, since
`diracProba false ≠ diracProba true` have identical kernel mean embeddings. -/
theorem not_isCharacteristicFeatureMap_boolConstFeatureMap :
    ¬ IsCharacteristicFeatureMap boolConstFeatureMap := by
  intro hchar
  have h1 : featureMeanEmbedding boolConstFeatureMap
      ((MeasureTheory.diracProba false : ProbabilityMeasure Bool) : Measure Bool) =
      boolConstFeatureMap false := by
    change featureMeanEmbedding boolConstFeatureMap (Measure.dirac false) = _
    exact featureMeanEmbedding_dirac boolConstFeatureMap false
  have h2 : featureMeanEmbedding boolConstFeatureMap
      ((MeasureTheory.diracProba true : ProbabilityMeasure Bool) : Measure Bool) =
      boolConstFeatureMap true := by
    change featureMeanEmbedding boolConstFeatureMap (Measure.dirac true) = _
    exact featureMeanEmbedding_dirac boolConstFeatureMap true
  have heq : featureMeanEmbedding boolConstFeatureMap
      ((MeasureTheory.diracProba false : ProbabilityMeasure Bool) : Measure Bool) =
      featureMeanEmbedding boolConstFeatureMap
      ((MeasureTheory.diracProba true : ProbabilityMeasure Bool) : Measure Bool) := by
    rw [h1, h2]
    rfl
  have hne : (MeasureTheory.diracProba false : ProbabilityMeasure Bool) ≠
      MeasureTheory.diracProba true :=
    MeasureTheory.injective_diracProba.ne Bool.false_ne_true
  exact hne (hchar heq)

end PaperLib.ProbabilityTheory

end

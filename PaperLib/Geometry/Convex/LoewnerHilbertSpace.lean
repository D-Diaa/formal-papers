module

public import PaperLib.Geometry.Convex.JohnUniqueness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.MeasureTheory.Measure.Haar.Unique

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Löwner Ellipsoids and the Associated Real Hilbert Space

This module proves existence and uniqueness of the Löwner minimal-volume containing ellipsoid
$\mathcal{E}$ for centrally symmetric compact convex bodies in finite-dimensional real normed
spaces via polar duality to John's ellipsoid, constructs the associated real Hilbert space
$X_{\mathcal{E}} = (W, \|\cdot\|_{\mathcal{E}})$, shows $X_{\mathcal{E}} \simeq_{li} W$ when
$W$ is already Euclidean, and constructs the canonical injective group homomorphisms
$O(W, \|\cdot\|) \hookrightarrow O(X_{\mathcal{E}})$ and
$\mathrm{Isom}(W, \|\cdot\|) \hookrightarrow \mathrm{Isom}(X_{\mathcal{E}})$.

## Main declarations

- **Euclidean and Löwner ellipsoids**: `Convex.IsEuclideanEllipsoid`,
  `Convex.isEuclideanEllipsoid_def`, `Convex.isEuclideanEllipsoid_iff`,
  `Convex.IsEuclideanEllipsoid.image_affineEquiv`,
  `Convex.isEuclideanEllipsoid_image_affineEquiv_iff`,
  `Convex.isEuclideanEllipsoid_iff_isEllipsoid`, `Convex.IsNormedLoewnerEllipsoid`,
  `Convex.isNormedLoewnerEllipsoid_def`, `Convex.isNormedLoewnerEllipsoid_iff`,
  `Convex.isNormedLoewnerEllipsoid_iff_minimal_volume`,
  `Convex.isNormedLoewnerEllipsoid_image_affineEquiv_iff`.
- **Existence, uniqueness, and invariance**: `Convex.existsUnique_isNormedLoewnerEllipsoid`,
  `Convex.existsUnique_loewner_closedBall`, `Convex.loewnerEllipsoid`,
  `Convex.loewnerEllipsoid_def`, `Convex.isNormedLoewnerEllipsoid_loewnerEllipsoid`,
  `Convex.eq_loewnerEllipsoid_of_isNormedLoewnerEllipsoid`,
  `Convex.closedBall_subset_loewnerEllipsoid`,
  `Convex.loewnerEllipsoid_eq_closedBall_of_innerProductSpace`,
  `Convex.image_linearIsometryEquiv_loewnerEllipsoid`.
- **The Löwner Hilbert space and isometry embeddings**: `Convex.LoewnerHilbert`,
  `Convex.LoewnerHilbert.toLoewner`, `Convex.LoewnerHilbert.toLoewner_def`,
  `Convex.LoewnerHilbert.loewnerLinearEquiv`, `Convex.LoewnerHilbert.closedBall_loewnerHilbert_eq`,
  `Convex.LoewnerHilbert.loewnerEquiv`, `Convex.LoewnerHilbert.loewnerEquiv_def`,
  `Convex.LoewnerHilbert.loewnerEuclideanIso`, `Convex.LoewnerHilbert.loewnerLinearIsometry`,
  `Convex.LoewnerHilbert.loewnerLinearIsometryHom`,
  `Convex.LoewnerHilbert.loewnerLinearIsometryHom_injective`,
  `Convex.LoewnerHilbert.loewnerAffineIsometry`, `Convex.LoewnerHilbert.loewnerAffineIsometryHom`,
  `Convex.LoewnerHilbert.loewnerAffineIsometryHom_injective`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Convex

/-! ### Euclidean and Löwner ellipsoids -/

section LoewnerEllipsoid

section Definitions

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A subset $S \subseteq W$ of a finite-dimensional real normed space is a Euclidean ellipsoid if
it is the image of the Euclidean closed unit ball under an affine equivalence
$\mathbb{R}^d \simeq_a W$ with $d = \dim_{\mathbb{R}} W$. -/
def IsEuclideanEllipsoid (S : Set W) : Prop :=
  ∃ e : EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) ≃ᵃ[ℝ] W, S = e '' Metric.closedBall 0 1

theorem isEuclideanEllipsoid_def (S : Set W) : IsEuclideanEllipsoid S =
    ∃ e : EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) ≃ᵃ[ℝ] W,
      S = e '' Metric.closedBall 0 1 := by rfl

theorem isEuclideanEllipsoid_iff {S : Set W} : IsEuclideanEllipsoid S ↔
    ∃ e : EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) ≃ᵃ[ℝ] W,
      S = e '' Metric.closedBall 0 1 := by rfl

private theorem affineEquiv_image_eq_vadd_linear {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
    (f : W₁ ≃ᵃ[ℝ] W₂) (S : Set W₁) : f '' S = f 0 +ᵥ ((f.linear : W₁ →ₗ[ℝ] W₂) '' S) := by
  have hadd (x : W₁) : f x = f 0 + (f.linear : W₁ →ₗ[ℝ] W₂) x := by
    simpa [vadd_eq_add, add_comm] using f.map_vadd 0 x
  ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨(f.linear : W₁ →ₗ[ℝ] W₂) x, ⟨x, hx, rfl⟩, hxy ▸ (hadd x).symm⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, hxy ▸ hadd x⟩⟩

private theorem linearEquiv_add_image_eq_vadd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E ≃ₗ[ℝ] E) (c : E) (S : Set E) : (fun x ↦ A x + c) '' S = c +ᵥ (A '' S) := by
  ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨A x, ⟨x, hx, rfl⟩, by rw [← hxy, add_comm]⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, by rw [← hxy, add_comm]⟩⟩

/-- An affine equivalence between finite-dimensional real normed spaces preserves Euclidean
ellipsoids. -/
theorem IsEuclideanEllipsoid.image_affineEquiv {W' : Type*}
    [NormedAddCommGroup W'] [NormedSpace ℝ W']
    {S : Set W} (hS : IsEuclideanEllipsoid S) (f : W ≃ᵃ[ℝ] W') :
    IsEuclideanEllipsoid (f '' S) := by
  obtain ⟨e, rfl⟩ := hS
  have hdim : Module.finrank ℝ W' = Module.finrank ℝ W := f.linear.symm.finrank_eq
  let L : EuclideanSpace ℝ (Fin (Module.finrank ℝ W')) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) :=
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ W')) ℝ).toLinearEquiv.trans
      ((LinearEquiv.funCongrLeft ℝ ℝ (finCongr hdim.symm)).trans
        (EuclideanSpace.equiv (Fin (Module.finrank ℝ W)) ℝ).symm.toLinearEquiv)
  let castIso : EuclideanSpace ℝ (Fin (Module.finrank ℝ W')) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) :=
    { toLinearEquiv := L, norm_map' := fun x ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
        refine Finset.sum_equiv (finCongr hdim.symm) (by simp) fun i _ ↦ ?_
        simp [L, LinearEquiv.funCongrLeft_apply] }
  refine ⟨(castIso.toLinearEquiv.toAffineEquiv.trans e).trans f, ?_⟩
  have hball : castIso '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ W'))) 1 =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) 1 := by
    ext y; simp only [mem_image, mem_closedBall_zero_iff]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, castIso.norm_map]; exact hx,
      fun hy ↦ ⟨castIso.symm y, by simpa [castIso.symm.norm_map] using hy,
        castIso.apply_symm_apply y⟩⟩
  rw [← hball, ← image_comp, ← image_comp]; rfl

@[simp, grind =] theorem isEuclideanEllipsoid_image_affineEquiv_iff {W' : Type*}
    [NormedAddCommGroup W'] [NormedSpace ℝ W']
    (f : W ≃ᵃ[ℝ] W') (S : Set W) : IsEuclideanEllipsoid (f '' S) ↔ IsEuclideanEllipsoid S :=
  ⟨fun h ↦ by
    have hback := h.image_affineEquiv f.symm
    rwa [← image_comp, show (⇑f.symm ∘ ⇑f) = id by ext x; simp, image_id] at hback,
    fun h ↦ h.image_affineEquiv f⟩

/-- In a finite-dimensional real inner product space, Euclidean ellipsoids coincide with
`Convex.IsEllipsoid`. -/
theorem isEuclideanEllipsoid_iff_isEllipsoid {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} :
    IsEuclideanEllipsoid S ↔ Convex.IsEllipsoid S := by
  let U := (stdOrthonormalBasis ℝ E).repr.symm
  have hU_ball : U '' Metric.closedBall 0 1 = Metric.closedBall (0 : E) 1 := by
    ext y; simp only [mem_image, mem_closedBall_zero_iff]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, U.norm_map]; exact hx,
      fun hy ↦ ⟨U.symm y, by simpa [U.symm.norm_map] using hy, U.apply_symm_apply y⟩⟩
  have hU_ball' : U.symm '' Metric.closedBall (0 : E) 1 = Metric.closedBall 0 1 := by
    rw [← hU_ball, ← image_comp]; simp
  exact ⟨fun ⟨e, hS⟩ ↦ ⟨U.symm.toLinearEquiv.toAffineEquiv.trans e, by
      rw [hS, ← hU_ball', ← image_comp]; rfl⟩,
    fun ⟨e, hS⟩ ↦ ⟨U.toLinearEquiv.toAffineEquiv.trans e, by
      rw [hS, ← hU_ball, ← image_comp]; rfl⟩⟩

/-- A subset $S \subseteq W$ is a Löwner ellipsoid of $K \subseteq W$ if $S$ is a Euclidean
ellipsoid containing $K$ of minimal Haar volume among all Euclidean ellipsoids containing $K$. -/
def IsNormedLoewnerEllipsoid (K S : Set W) : Prop :=
  IsEuclideanEllipsoid S ∧ K ⊆ S ∧
    ∀ [MeasurableSpace W] [BorelSpace W] (μ : Measure W) [μ.IsAddHaarMeasure],
      ∀ S' : Set W, IsEuclideanEllipsoid S' → K ⊆ S' → μ.real S ≤ μ.real S'

theorem isNormedLoewnerEllipsoid_def (K S : Set W) : IsNormedLoewnerEllipsoid K S =
    (IsEuclideanEllipsoid S ∧ K ⊆ S ∧
      ∀ [MeasurableSpace W] [BorelSpace W] (μ : Measure W) [μ.IsAddHaarMeasure],
        ∀ S' : Set W, IsEuclideanEllipsoid S' → K ⊆ S' → μ.real S ≤ μ.real S') := by rfl

theorem isNormedLoewnerEllipsoid_iff {K S : Set W} : IsNormedLoewnerEllipsoid K S ↔
    IsEuclideanEllipsoid S ∧ K ⊆ S ∧
      ∀ [MeasurableSpace W] [BorelSpace W] (μ : Measure W) [μ.IsAddHaarMeasure],
        ∀ S' : Set W, IsEuclideanEllipsoid S' → K ⊆ S' → μ.real S ≤ μ.real S' := by rfl

private theorem measureReal_affine_ellipsoid_eq [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (μ : Measure W) [μ.IsAddHaarMeasure]
    (f : W ≃ᵃ[ℝ] W) (S : Set W) : μ.real (f '' S) = |((f.linear : W →ₗ[ℝ] W)).det| * μ.real S := by
  rw [affineEquiv_image_eq_vadd_linear, measureReal_def, measure_vadd, μ.addHaar_image_linearMap,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def]

private theorem isEuclideanEllipsoid_isCompact {S : Set W}
    (hS : IsEuclideanEllipsoid S) : IsCompact S := by
  obtain ⟨e, rfl⟩ := hS; exact (isCompact_closedBall _ _).image e.toContinuousAffineEquiv.continuous

private theorem isEuclideanEllipsoid_measureReal_pos
    [MeasurableSpace W] (μ : Measure W) [μ.IsAddHaarMeasure]
    {S : Set W} (hS : IsEuclideanEllipsoid S) : 0 < μ.real S := by
  obtain ⟨e, rfl⟩ := hS; let h := e.toContinuousAffineEquiv.toHomeomorph
  have hint : (interior (e '' Metric.closedBall 0 1)).Nonempty := by
    change (interior (h '' Metric.closedBall 0 1)).Nonempty; rw [← h.image_interior]
    exact ⟨h 0, mem_image_of_mem h (by
      rw [interior_closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) one_ne_zero]
      exact Metric.mem_ball_self one_pos)⟩
  exact ENNReal.toReal_pos
    (lt_of_lt_of_le (isOpen_interior.measure_pos μ hint) (measure_mono interior_subset)).ne'
    ((isCompact_closedBall _ _).image h.continuous).measure_lt_top.ne

private theorem isEuclideanEllipsoid_measureReal_le_iff_det [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (μ : Measure W) [μ.IsAddHaarMeasure]
    (e₁ e₂ : EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) ≃ᵃ[ℝ] W) :
    μ.real (e₁ '' Metric.closedBall 0 1) ≤ μ.real (e₂ '' Metric.closedBall 0 1) ↔
      1 ≤ |(((e₁.symm.trans e₂).linear : W →ₗ[ℝ] W)).det| := by
  let f : W ≃ᵃ[ℝ] W := e₁.symm.trans e₂
  have hf : f '' (e₁ '' Metric.closedBall 0 1) = e₂ '' Metric.closedBall 0 1 := by
    rw [← image_comp]; congr 1; ext x; simp [f]
  have hμ : μ.real (e₂ '' Metric.closedBall 0 1) =
      |((f.linear : W →ₗ[ℝ] W)).det| * μ.real (e₁ '' Metric.closedBall 0 1) := by
    rw [← hf, measureReal_affine_ellipsoid_eq]
  have hμ_pos := isEuclideanEllipsoid_measureReal_pos μ ⟨e₁, rfl⟩
  rw [hμ]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private theorem isNormedLoewnerEllipsoid_of_det [FiniteDimensional ℝ W] {K S : Set W}
    (hS : IsEuclideanEllipsoid S) (hKS : K ⊆ S)
    (hdet : ∀ S' : Set W, ∀ (e₁ e₂ : EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) ≃ᵃ[ℝ] W),
      S = e₁ '' Metric.closedBall 0 1 → S' = e₂ '' Metric.closedBall 0 1 → K ⊆ S' →
      1 ≤ |(((e₁.symm.trans e₂).linear : W →ₗ[ℝ] W)).det|) :
    IsNormedLoewnerEllipsoid K S := by
  refine ⟨hS, hKS, fun {m'} {hb'} ν hν S' hS' hKS' ↦ ?_⟩
  obtain ⟨e₁, he₁⟩ := hS; obtain ⟨e₂, he₂⟩ := hS'; rw [he₁, he₂]
  exact (@isEuclideanEllipsoid_measureReal_le_iff_det W _ _ _ m' hb' ν hν e₁ e₂).2
    (hdet S' e₁ e₂ he₁ he₂ hKS')

/-- For any fixed Borel additive Haar measure on $W$, `IsNormedLoewnerEllipsoid K S` is equivalent
to minimality of `μ.real`-volume among Euclidean ellipsoids containing $K$. -/
theorem isNormedLoewnerEllipsoid_iff_minimal_volume [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (μ : Measure W) [μ.IsAddHaarMeasure] (K S : Set W) :
    IsNormedLoewnerEllipsoid K S ↔ IsEuclideanEllipsoid S ∧ K ⊆ S ∧
      ∀ S' : Set W, IsEuclideanEllipsoid S' → K ⊆ S' → μ.real S ≤ μ.real S' := by
  refine ⟨fun ⟨hS, hKS, hmin⟩ ↦ ⟨hS, hKS, fun S' hS' hKS' ↦ hmin μ S' hS' hKS'⟩, ?_⟩
  rintro ⟨hS, hKS, hmin⟩
  refine isNormedLoewnerEllipsoid_of_det hS hKS fun S' e₁ e₂ he₁ he₂ hKS' ↦ ?_
  have hle := hmin S' ⟨e₂, he₂⟩ hKS'; rw [he₁, he₂] at hle
  exact (isEuclideanEllipsoid_measureReal_le_iff_det μ e₁ e₂).1 hle

/-- Affine equivalences preserve Löwner ellipsoids. -/
@[simp, grind =] theorem isNormedLoewnerEllipsoid_image_affineEquiv_iff {W' : Type*}
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W]
    (f : W ≃ᵃ[ℝ] W') (K S : Set W) :
    IsNormedLoewnerEllipsoid (f '' K) (f '' S) ↔ IsNormedLoewnerEllipsoid K S := by
  have : FiniteDimensional ℝ W' := Module.Finite.equiv f.linear
  let mW : MeasurableSpace W := borel W; let bW : BorelSpace W := ⟨rfl⟩
  let μ : Measure W := (Module.finBasis ℝ W).addHaar
  have hμ : μ.IsAddHaarMeasure := isAddHaarMeasure_basis_addHaar (Module.finBasis ℝ W)
  let mW' : MeasurableSpace W' := borel W'; let bW' : BorelSpace W' := ⟨rfl⟩
  let f₀ : W ≃ₗ[ℝ] W' := f.linear
  let ν : Measure W' := μ.map f₀
  have hν : ν.IsAddHaarMeasure := Measure.MapLinearEquiv.isAddHaarMeasure μ f₀
  have hmeas (T : Set W) (hT : MeasurableSet T) : ν.real (f '' T) = μ.real T := by
    rw [affineEquiv_image_eq_vadd_linear, measureReal_def, measure_vadd]
    have hf₀_meas : Measurable (⇑f₀) := f₀.toContinuousLinearEquiv.continuous.measurable
    have himg : MeasurableSet (f₀ '' T) :=
      (f₀.toContinuousLinearEquiv.toHomeomorph.isClosedEmbedding.measurableEmbedding
        |>.measurableSet_image).2 hT
    change (Measure.map (⇑f₀) μ (f₀ '' T)).toReal = μ.real T
    rw [Measure.map_apply hf₀_meas himg, Set.preimage_image_eq T f₀.injective, ← measureReal_def]
  rw [isNormedLoewnerEllipsoid_iff_minimal_volume ν, isNormedLoewnerEllipsoid_iff_minimal_volume μ]
  refine ⟨fun ⟨hS, hKS, hmin⟩ ↦ ?_, fun ⟨hS, hKS, hmin⟩ ↦ ?_⟩
  · have hS' := (isEuclideanEllipsoid_image_affineEquiv_iff f S).1 hS
    refine ⟨hS', (Set.image_subset_image_iff f.injective).1 hKS, fun T hT hKT ↦ ?_⟩
    have hle := hmin (f '' T) ((isEuclideanEllipsoid_image_affineEquiv_iff f T).2 hT)
      (image_mono hKT)
    rwa [hmeas S (isEuclideanEllipsoid_isCompact hS').isClosed.measurableSet,
      hmeas T (isEuclideanEllipsoid_isCompact hT).isClosed.measurableSet] at hle
  · refine ⟨(isEuclideanEllipsoid_image_affineEquiv_iff f S).2 hS, image_mono hKS,
      fun T' hT' hKT' ↦ ?_⟩
    let T : Set W := f.symm '' T'
    have hT := (isEuclideanEllipsoid_image_affineEquiv_iff f.symm T').2 hT'
    have hTf : f '' T = T' := by dsimp only [T]; rw [← image_comp]; simp
    have hle := hmin T hT (by rw [← Set.image_subset_image_iff f.injective, hTf]; exact hKT')
    rwa [← hmeas S (isEuclideanEllipsoid_isCompact hS).isClosed.measurableSet,
      ← hmeas T (isEuclideanEllipsoid_isCompact hT).isClosed.measurableSet, hTf] at hle

end Definitions

section ExistenceUniquenessInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def polarSet (K : Set E) : Set E := {y : E | ∀ x ∈ K, ⟪x, y⟫_ℝ ≤ 1}

private theorem polarSet_antitone {S T : Set E} (h : S ⊆ T) : polarSet T ⊆ polarSet S :=
  fun _ hy x hx ↦ hy x (h hx)

private theorem isClosed_polarSet (S : Set E) : IsClosed (polarSet S) := by
  rw [show polarSet S = ⋂ x ∈ S, {y : E | ⟪x, y⟫_ℝ ≤ 1} by ext y; simp [polarSet]]
  exact isClosed_biInter fun _ _ ↦
    isClosed_le (continuous_const.inner continuous_id) continuous_const

private theorem convex_polarSet (S : Set E) : Convex ℝ (polarSet S) :=
  fun _ hy₁ _ hy₂ _ _ _ _ _ x hx ↦ by
    simp only [polarSet, Set.mem_ofPred_eq, inner_add_right, inner_smul_right] at hy₁ hy₂ ⊢
    nlinarith [hy₁ x hx, hy₂ x hx]

private theorem polarSet_symm {S : Set E} (hS : ∀ x ∈ S, -x ∈ S) {y : E} (hy : y ∈ polarSet S) :
    -y ∈ polarSet S := fun x hx ↦ by simpa using hy (-x) (hS x hx)

private theorem polarSet_closedBall {R : ℝ} (hR : 0 < R) :
    polarSet (Metric.closedBall (0 : E) R) = Metric.closedBall (0 : E) R⁻¹ := by
  ext y; simp only [polarSet, Set.mem_ofPred_eq, mem_closedBall_zero_iff]
  refine ⟨fun hy ↦ ?_, fun hy x hx ↦ (real_inner_le_norm x y).trans
    ((mul_le_mul hx hy (norm_nonneg y) hR.le).trans_eq (mul_inv_cancel₀ hR.ne'))⟩
  by_cases hy0 : y = 0
  · simp [hy0, inv_nonneg.mpr hR.le]
  · have hypos := norm_pos_iff.mpr hy0
    have hxy := hy ((R * ‖y‖⁻¹) • y) (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
        inv_mul_cancel₀ hypos.ne', mul_one])
    rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, show R * ‖y‖⁻¹ * ‖y‖ ^ 2 = R * ‖y‖
      by field_simp [hypos.ne'], ← le_inv_mul_iff₀ hR, mul_one] at hxy

private theorem polarSet_bipolar [CompleteSpace E] {K : Set E} (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (h0 : (0 : E) ∈ K) : polarSet (polarSet K) = K := by
  refine Subset.antisymm (fun x₀ hx₀ ↦ ?_) fun x hx y hy ↦ by rw [real_inner_comm]; exact hy x hx
  by_contra hx₀K
  obtain ⟨g, u, hgK, hgx₀⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hx₀K
  have hu_pos : 0 < u := by simpa using hgK 0 h0
  let y : E := (toDual ℝ E).symm (u⁻¹ • g)
  have hy_mem : y ∈ polarSet K := fun z hz ↦ by
    rw [real_inner_comm, toDual_symm_apply]
    simpa [smul_eq_mul, inv_mul_cancel₀ hu_pos.ne'] using
      (mul_lt_mul_of_pos_left (hgK z hz) (inv_pos.mpr hu_pos)).le
  have hy_x₀ : 1 < ⟪y, x₀⟫_ℝ := by
    rw [toDual_symm_apply]
    simpa [smul_eq_mul, inv_mul_cancel₀ hu_pos.ne'] using
      mul_lt_mul_of_pos_left hgx₀ (inv_pos.mpr hu_pos)
  exact hy_x₀.not_ge (hx₀ y hy_mem)

private theorem zero_mem_interior_of_symm {K : Set E} (hK_conv : Convex ℝ K)
    (hK_int : (interior K).Nonempty) (hK_symm : ∀ x ∈ K, -x ∈ K) : (0 : E) ∈ interior K := by
  obtain ⟨x₀, hx₀⟩ := hK_int
  let negH : E ≃ₜ E := (ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E).toHomeomorph
  have hneg : -x₀ ∈ interior K := by
    have hK_neg : negH '' K = K := by
      ext y; simp only [mem_image, negH, ContinuousLinearEquiv.coe_toHomeomorph,
        ContinuousLinearEquiv.coe_neg]
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hK_symm z hz, fun hy ↦ ⟨-y, hK_symm y hy, neg_neg y⟩⟩
    have hmem : -x₀ ∈ negH '' interior K := ⟨x₀, hx₀, rfl⟩
    rwa [negH.image_interior, hK_neg] at hmem
  simpa [smul_neg, add_neg_cancel] using hK_conv.interior hx₀ hneg
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

private theorem isCompact_polarSet [FiniteDimensional ℝ E] {K : Set E}
    (h0 : (0 : E) ∈ interior K) : IsCompact (polarSet K) := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  exact (isCompact_closedBall (0 : E) (r / 2)⁻¹).of_isClosed_subset (isClosed_polarSet K)
    ((polarSet_antitone ((Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans
      hr_sub)).trans_eq (polarSet_closedBall (half_pos hr_pos)))

private theorem zero_mem_interior_polarSet {K : Set E} (hK_comp : IsCompact K) :
    (0 : E) ∈ interior (polarSet K) := by
  obtain ⟨R, hR_pos, hK_sub⟩ := hK_comp.isBounded.exists_pos_norm_le
  exact interior_mono ((polarSet_closedBall hR_pos).symm.trans_subset
    (polarSet_antitone fun x hx ↦ mem_closedBall_zero_iff.mpr (hK_sub x hx)))
    (mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 (inv_pos.mpr hR_pos)))

variable [FiniteDimensional ℝ E]

private def polarLinearEquiv (A : E ≃ₗ[ℝ] E) : E ≃ₗ[ℝ] E :=
  { toFun := A.symm.toLinearMap.adjoint, invFun := A.toLinearMap.adjoint
    left_inv := fun x ↦ by
      change (A.toLinearMap.adjoint ∘ₗ A.symm.toLinearMap.adjoint) x = x
      rw [← LinearMap.adjoint_comp, show A.symm.toLinearMap ∘ₗ A.toLinearMap = LinearMap.id by
        ext y; simp, LinearMap.adjoint_id, LinearMap.id_apply]
    right_inv := fun x ↦ by
      change (A.symm.toLinearMap.adjoint ∘ₗ A.toLinearMap.adjoint) x = x
      rw [← LinearMap.adjoint_comp, show A.toLinearMap ∘ₗ A.symm.toLinearMap = LinearMap.id by
        ext y; simp, LinearMap.adjoint_id, LinearMap.id_apply]
    map_add' := fun x y ↦ map_add _ x y, map_smul' := fun c x ↦ map_smul _ c x }

private theorem polarLinearEquiv_refl :
    polarLinearEquiv (LinearEquiv.refl ℝ E) = LinearEquiv.refl ℝ E := by
  ext x; simp [polarLinearEquiv]

private theorem polarSet_image_linearEquiv_closedBall (A : E ≃ₗ[ℝ] E) :
    polarSet (A '' Metric.closedBall (0 : E) 1) =
      (polarLinearEquiv A) '' Metric.closedBall (0 : E) 1 := by
  ext y; simp only [polarSet, Set.mem_ofPred_eq, mem_image, mem_closedBall_zero_iff]
  have hiff : (∀ x : E, ‖x‖ ≤ 1 → ⟪A x, y⟫_ℝ ≤ 1) ↔ ‖A.toLinearMap.adjoint y‖ ≤ 1 := by
    have hball : (∀ x : E, ‖x‖ ≤ 1 → ⟪x, A.toLinearMap.adjoint y⟫_ℝ ≤ 1) ↔
        ‖A.toLinearMap.adjoint y‖ ≤ 1 := ⟨fun h ↦ by
        have hm : A.toLinearMap.adjoint y ∈ polarSet (Metric.closedBall (0 : E) 1) :=
          fun x hx ↦ h x (mem_closedBall_zero_iff.mp hx)
        rwa [polarSet_closedBall one_pos, inv_one, mem_closedBall_zero_iff] at hm,
      fun h x hx ↦ (real_inner_le_norm _ _).trans ((mul_le_mul hx h (norm_nonneg _)
        zero_le_one).trans_eq (mul_one 1))⟩
    rw [← hball]; refine forall₂_congr fun x _ ↦ ?_
    change ⟪(A : E →ₗ[ℝ] E) x, y⟫_ℝ ≤ 1 ↔ ⟪x, (A : E →ₗ[ℝ] E).adjoint y⟫_ℝ ≤ 1
    rw [LinearMap.adjoint_inner_right]
  refine ⟨fun hy ↦ ⟨A.toLinearMap.adjoint y, hiff.mp fun x hx ↦ hy (A x) ⟨x, hx, rfl⟩,
      (polarLinearEquiv A).apply_symm_apply y⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩ _ ⟨x, hx, rfl⟩
  change ⟪(A : E →ₗ[ℝ] E) x, (polarLinearEquiv A) z⟫_ℝ ≤ 1
  rw [← LinearMap.adjoint_inner_right, show A.toLinearMap.adjoint ((polarLinearEquiv A) z) = z
    from (polarLinearEquiv A).symm_apply_apply z]
  exact (real_inner_le_norm x z).trans ((mul_le_mul hx hz (norm_nonneg z) zero_le_one).trans_eq
    (mul_one 1))

private theorem det_adjoint_eq (T : E →ₗ[ℝ] E) : T.adjoint.det = T.det := by
  let b := stdOrthonormalBasis ℝ E
  rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis T,
    LinearMap.toMatrix_adjoint b b T, Matrix.det_conjTranspose, star_trivial]

private theorem abs_det_polarLinearEquiv (A : E ≃ₗ[ℝ] E) :
    |((polarLinearEquiv A : E →ₗ[ℝ] E)).det| = |((A : E →ₗ[ℝ] E)).det|⁻¹ := by
  have hmul : ((A.symm : E →ₗ[ℝ] E)).det * ((A : E →ₗ[ℝ] E)).det = 1 := by
    rw [← LinearMap.det_comp, show (A.symm : E →ₗ[ℝ] E) ∘ₗ (A : E →ₗ[ℝ] E) = LinearMap.id by
      ext x; simp, LinearMap.det_id]
  have hdet : ((polarLinearEquiv A : E →ₗ[ℝ] E)).det = ((A.symm : E →ₗ[ℝ] E)).det :=
    det_adjoint_eq (A.symm : E →ₗ[ℝ] E)
  rw [hdet]
  exact eq_inv_of_mul_eq_one_left (by rw [← abs_mul, hmul, abs_one])

private theorem measureReal_polar_le_iff [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (A₁ A₂ : E ≃ₗ[ℝ] E) :
    μ.real ((polarLinearEquiv A₂) '' Metric.closedBall (0 : E) 1) ≤
        μ.real ((polarLinearEquiv A₁) '' Metric.closedBall (0 : E) 1) ↔
      μ.real (A₁ '' Metric.closedBall (0 : E) 1) ≤
        μ.real (A₂ '' Metric.closedBall (0 : E) 1) := by
  have hvol (B : E ≃ₗ[ℝ] E) : μ.real (B '' Metric.closedBall (0 : E) 1) =
      |((B : E →ₗ[ℝ] E)).det| * μ.real (Metric.closedBall (0 : E) 1) := by
    rw [show B '' Metric.closedBall (0 : E) 1 = B.toAffineEquiv '' Metric.closedBall (0 : E) 1
      from rfl, measureReal_affine_ellipsoid_eq]; rfl
  have hball := isEuclideanEllipsoid_measureReal_pos μ
    (isEuclideanEllipsoid_iff_isEllipsoid.2 Convex.isEllipsoid_closedBall_one)
  rw [hvol (polarLinearEquiv A₂), hvol (polarLinearEquiv A₁), hvol A₁, hvol A₂,
    abs_det_polarLinearEquiv A₂, abs_det_polarLinearEquiv A₁, mul_le_mul_iff_left₀ hball,
    mul_le_mul_iff_left₀ hball]
  exact inv_le_inv₀ (abs_pos.2 A₂.isUnit_det'.ne_zero) (abs_pos.2 A₁.isUnit_det'.ne_zero)

private theorem exists_centered_ellipsoid_of_superset [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E}
    (h0 : (0 : E) ∈ interior K) (hK_symm : ∀ x ∈ K, -x ∈ K)
    (A : E ≃ₗ[ℝ] E) (c : E) (hKS : K ⊆ (fun x ↦ A x + c) '' Metric.closedBall 0 1) :
    ∃ A₀ : E ≃ₗ[ℝ] E, K ⊆ A₀ '' Metric.closedBall (0 : E) 1 ∧
      μ.real (A₀ '' Metric.closedBall (0 : E) 1) ≤
        μ.real ((fun x ↦ A x + c) '' Metric.closedBall (0 : E) 1) ∧
      (c ≠ 0 → μ.real (A₀ '' Metric.closedBall (0 : E) 1) <
        μ.real ((fun x ↦ A x + c) '' Metric.closedBall (0 : E) 1)) := by
  have hvol_eq : μ.real ((fun x ↦ A x + c) '' Metric.closedBall (0 : E) 1) =
      μ.real (A '' Metric.closedBall (0 : E) 1) := by
    rw [linearEquiv_add_image_eq_vadd, measureReal_def, measure_vadd, ← measureReal_def]
  rcases subsingleton_or_nontrivial E with _ | _
  · have hc0 : c = 0 := Subsingleton.elim c 0
    exact ⟨A, by simpa [hc0] using hKS, hvol_eq.symm.le, fun hc ↦ (hc hc0).elim⟩
  · let v : E := A.symm c
    have hnorm_sq : ∀ x ∈ K, ‖A.symm x‖ ^ 2 + ‖v‖ ^ 2 ≤ 1 := fun x hx ↦ by
      obtain ⟨z₁, hz₁, hz₁x⟩ := hKS hx; obtain ⟨z₂, hz₂, hz₂x⟩ := hKS (hK_symm x hx)
      have h1 : ‖A.symm x - v‖ ≤ 1 := by
        have := congrArg A.symm hz₁x; simp only [map_add, A.symm_apply_apply] at this
        rw [← eq_sub_of_add_eq this]; exact mem_closedBall_zero_iff.mp hz₁
      have h2 : ‖A.symm x + v‖ ≤ 1 := by
        have := congrArg A.symm hz₂x; simp only [map_add, A.symm_apply_apply, map_neg] at this
        have hneg : z₂ = -(A.symm x + v) := by
          rw [eq_neg_iff_add_eq_zero, add_comm (A.symm x) v, ← add_assoc, this]
          exact neg_add_cancel _
        have := mem_closedBall_zero_iff.mp hz₂; rwa [hneg, norm_neg] at this
      have hpar := parallelogram_law_with_norm ℝ (A.symm x) v
      have h1sq : ‖A.symm x - v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (A.symm x - v)]
      have h2sq : ‖A.symm x + v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (A.symm x + v)]
      nlinarith [sq ‖A.symm x + v‖, sq ‖A.symm x - v‖, sq ‖A.symm x‖, sq ‖v‖]
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    have hu_mem : ((ε / 2) * ‖w‖⁻¹) • w ∈ K := hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        mul_assoc, inv_mul_cancel₀ (norm_pos_iff.mpr hw).ne', mul_one]
      exact half_lt_self hε)
    have hAu_pos : 0 < ‖A.symm (((ε / 2) * ‖w‖⁻¹) • w)‖ ^ 2 := sq_pos_of_ne_zero
      (norm_ne_zero_iff.mpr (A.symm.map_ne_zero_iff.2 (smul_ne_zero (by positivity) hw)))
    have hrad_pos : 0 < 1 - ‖v‖ ^ 2 := sub_pos.mpr (by linarith [hnorm_sq _ hu_mem])
    let r : ℝ := √(1 - ‖v‖ ^ 2); have hr_pos : 0 < r := Real.sqrt_pos.mpr hrad_pos
    let A₀ : E ≃ₗ[ℝ] E :=
      { toFun := fun x ↦ r • A x, invFun := fun y ↦ r⁻¹ • A.symm y
        left_inv := fun x ↦ by simp [map_smul, smul_smul, hr_pos.ne']
        right_inv := fun y ↦ by simp [map_smul, smul_smul, hr_pos.ne']
        map_add' := fun x y ↦ by simp [map_add, smul_add]
        map_smul' := fun _ _ ↦ by dsimp; rw [map_smul, smul_comm] }
    have hKA₀ : K ⊆ A₀ '' Metric.closedBall (0 : E) 1 := fun x hx ↦ by
      refine ⟨A₀.symm x, mem_closedBall_zero_iff.mpr ?_, A₀.apply_symm_apply x⟩
      change ‖r⁻¹ • A.symm x‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      have hsq : (r⁻¹ * ‖A.symm x‖) ^ 2 ≤ 1 := by
        rw [mul_pow, inv_pow, Real.sq_sqrt hrad_pos.le]
        exact (mul_le_mul_of_nonneg_left (by linarith [hnorm_sq x hx])
          (inv_nonneg.mpr hrad_pos.le)).trans_eq (inv_mul_cancel₀ hrad_pos.ne')
      nlinarith [mul_nonneg (inv_nonneg.mpr hr_pos.le) (norm_nonneg (A.symm x))]
    have hA₀_vol : μ.real (A₀ '' Metric.closedBall (0 : E) 1) =
        r ^ Module.finrank ℝ E * μ.real (A '' Metric.closedBall (0 : E) 1) := by
      have himg : A₀ '' Metric.closedBall (0 : E) 1 =
          (r • (LinearMap.id : E →ₗ[ℝ] E)) '' (A '' Metric.closedBall (0 : E) 1) := by
        ext y; simp only [mem_image, LinearMap.smul_apply, LinearMap.id_apply]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨A x, ⟨x, hx, rfl⟩, hxy⟩,
          fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, hxy⟩⟩
      rw [himg, measureReal_def, μ.addHaar_image_linearMap, ENNReal.toReal_mul, LinearMap.det_smul,
        LinearMap.det_id, mul_one, abs_of_pos (pow_pos hr_pos _),
        ENNReal.toReal_ofReal (by positivity), ← measureReal_def]
    have hA_pos := isEuclideanEllipsoid_measureReal_pos μ
      (isEuclideanEllipsoid_iff_isEllipsoid.2 ⟨A.toAffineEquiv, rfl⟩)
    refine ⟨A₀, hKA₀, ?_, fun hc ↦ ?_⟩
    · rw [hvol_eq, hA₀_vol]
      exact mul_le_of_le_one_left hA_pos.le (pow_le_one₀ hr_pos.le
        (Real.sqrt_le_one.mpr (by linarith [sq_nonneg ‖v‖])))
    · have hr_lt : r < 1 := by
        have hr_sq : r ^ 2 = 1 - ‖v‖ ^ 2 := Real.sq_sqrt hrad_pos.le
        have hv_pos : 0 < ‖v‖ ^ 2 :=
          sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun hv0 ↦
            hc (A.symm.injective (by simpa [v] using hv0)))
        nlinarith
      rw [hvol_eq, hA₀_vol]
      exact mul_lt_of_lt_one_left hA_pos
        (pow_lt_one₀ hr_pos.le hr_lt (Module.finrank_pos (R := ℝ) (M := E)).ne')

omit [FiniteDimensional ℝ E] in
private theorem centered_subset_of_affine_subset_symm [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K_pol : Set E}
    (h_conv : Convex ℝ K_pol) (h_symm : ∀ x ∈ K_pol, -x ∈ K_pol) (C : E ≃ₗ[ℝ] E) (v : E)
    (hsub : (fun x ↦ C x + v) '' Metric.closedBall (0 : E) 1 ⊆ K_pol) :
    C '' Metric.closedBall (0 : E) 1 ⊆ K_pol ∧
      μ.real (C '' Metric.closedBall (0 : E) 1) =
        μ.real ((fun x ↦ C x + v) '' Metric.closedBall (0 : E) 1) := by
  refine ⟨fun _ ⟨x, hx, hxC⟩ ↦ ?_, ?_⟩
  · have h2' : C x - v ∈ K_pol := by
      simpa [map_neg, sub_eq_add_neg, add_comm] using h_symm _ (hsub ⟨-x, by simpa using hx, rfl⟩)
    have hmid := h_conv (hsub ⟨x, hx, rfl⟩) h2' (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [← hxC]; convert hmid using 1; module
  · rw [linearEquiv_add_image_eq_vadd, measureReal_def, measureReal_def, measure_vadd]

private theorem existsUnique_isNormedLoewnerEllipsoid_inner {K : Set E}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_int : (interior K).Nonempty) (hK_symm : ∀ x ∈ K, -x ∈ K) :
    (∃! S : Set E, IsNormedLoewnerEllipsoid K S) ∧
      ∀ S : Set E, IsNormedLoewnerEllipsoid K S →
        ∃ A : E ≃ₗ[ℝ] E, S = A '' Metric.closedBall 0 1 := by
  let mE : MeasurableSpace E := borel E; let bE : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := (Module.finBasis ℝ E).addHaar
  have hμ : μ.IsAddHaarMeasure := isAddHaarMeasure_basis_addHaar (Module.finBasis ℝ E)
  have h0K := zero_mem_interior_of_symm hK_conv hK_int hK_symm
  let Kpol : Set E := polarSet K
  have hKpol_conv : Convex ℝ Kpol := convex_polarSet K
  have hKpol_symm : ∀ x ∈ Kpol, -x ∈ Kpol := fun _ hx ↦ polarSet_symm hK_symm hx
  have hKK : polarSet Kpol = K := polarSet_bipolar hK_comp.isClosed hK_conv (interior_subset h0K)
  obtain ⟨T, hT, hT_uniq⟩ := Convex.existsUnique_isJohnEllipsoid hKpol_conv
    (isCompact_polarSet h0K) ⟨0, zero_mem_interior_polarSet hK_comp⟩
  have hT_neg : (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) '' T = T := by
    have hKpol_neg : (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) '' Kpol = Kpol := by
      ext y; simp only [mem_image, LinearIsometryEquiv.coe_neg]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hKpol_symm x hx, fun hy ↦ ⟨-y, hKpol_symm y hy, neg_neg y⟩⟩
    exact hT_uniq _ (by
      simpa only [hKpol_neg] using hT.image_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ))
  obtain ⟨B, d, hTd⟩ := Convex.isEllipsoid_iff_exists_linearEquiv_add.mp hT.isEllipsoid
  let negB : E ≃ₗ[ℝ] E :=
    { toFun := fun x ↦ -B x, invFun := fun y ↦ B.symm (-y), left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp, map_add' := fun x y ↦ by simp; abel
      map_smul' := fun t x ↦ by simp }
  have hd0 : d = 0 := by
    have h1 : (fun x ↦ negB x + (-d)) '' Metric.closedBall 0 1 =
        (fun x ↦ B x + d) '' Metric.closedBall 0 1 := by
      have hneg_im : (fun x ↦ negB x + (-d)) '' Metric.closedBall 0 1 =
          (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) ''
            ((fun x ↦ B x + d) '' Metric.closedBall 0 1) := by
        ext y; simp only [mem_image, mem_closedBall_zero_iff, LinearIsometryEquiv.coe_neg,
          LinearEquiv.coe_mk, negB]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨B x + d, ⟨x, hx, rfl⟩, by simpa [neg_add, add_comm] using hxy⟩,
          fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, by simpa [neg_add, add_comm] using hxy⟩⟩
      rw [hneg_im, ← hTd, hT_neg, hTd]
    have h2 : (2 : ℝ) • d = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (Convex.IsEllipsoid.center_unique h1).symm
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hTB : T = B '' Metric.closedBall (0 : E) 1 := by simpa [hd0] using hTd
  let S : Set E := (polarLinearEquiv B) '' Metric.closedBall (0 : E) 1
  have hS_pol : S = polarSet T := by rw [hTB, polarSet_image_linearEquiv_closedBall]
  have hT_pol : polarSet S = T := by
    rw [hS_pol]; exact polarSet_bipolar hT.isEllipsoid.isConvexBody.isClosed hT.isEllipsoid.convex
      (by rw [hTB]; exact ⟨0, mem_closedBall_self zero_le_one, map_zero B⟩)
  have hS_loewner : IsNormedLoewnerEllipsoid K S := by
    rw [isNormedLoewnerEllipsoid_iff_minimal_volume μ]
    refine ⟨isEuclideanEllipsoid_iff_isEllipsoid.2 ⟨(polarLinearEquiv B).toAffineEquiv, rfl⟩,
      by rw [← hKK, hS_pol]; exact polarSet_antitone hT.subset, fun S' hS' hKS' ↦ ?_⟩
    obtain ⟨A', c', hS'_eq⟩ :=
      Convex.isEllipsoid_iff_exists_linearEquiv_add.mp (isEuclideanEllipsoid_iff_isEllipsoid.1 hS')
    rw [hS'_eq] at hKS' ⊢
    obtain ⟨A₀, hKA₀, hvol₀, -⟩ := exists_centered_ellipsoid_of_superset μ h0K hK_symm A' c' hKS'
    have hT₀_sub : (polarLinearEquiv A₀).toAffineEquiv '' Metric.closedBall (0 : E) 1 ⊆ Kpol := by
      change (polarLinearEquiv A₀) '' Metric.closedBall (0 : E) 1 ⊆ Kpol
      rw [← polarSet_image_linearEquiv_closedBall]; exact polarSet_antitone hKA₀
    have hle_pol := (Convex.isJohnEllipsoid_iff_maximal_volume μ Kpol T).1 hT |>.2.2 _
      ⟨(polarLinearEquiv A₀).toAffineEquiv, rfl⟩ hT₀_sub
    rw [hTB] at hle_pol
    have h1 := (measureReal_polar_le_iff μ (polarLinearEquiv B) A₀).1
    have hvol_B : polarLinearEquiv (polarLinearEquiv B) '' Metric.closedBall (0 : E) 1 =
        B '' Metric.closedBall (0 : E) 1 := by
      rw [← polarSet_image_linearEquiv_closedBall, ← hTB]; exact hT_pol
    rw [hvol_B] at h1; exact (h1 (by simpa using hle_pol)).trans hvol₀
  have huniq : ∀ S' : Set E, IsNormedLoewnerEllipsoid K S' →
      S' = S ∧ ∃ A' : E ≃ₗ[ℝ] E, S' = A' '' Metric.closedBall 0 1 := fun S' hS' ↦ by
    have hS'_min := (isNormedLoewnerEllipsoid_iff_minimal_volume μ K S').1 hS'
    obtain ⟨A', c', hS'_eq⟩ := Convex.isEllipsoid_iff_exists_linearEquiv_add.mp
      (isEuclideanEllipsoid_iff_isEllipsoid.1 hS'_min.1)
    have hc' : c' = 0 := by
      by_contra hne
      obtain ⟨A₀, hKA₀, -, hlt⟩ :=
        exists_centered_ellipsoid_of_superset μ h0K hK_symm A' c' (hS'_eq ▸ hS'_min.2.1)
      have hle := hS'_min.2.2 _ (isEuclideanEllipsoid_iff_isEllipsoid.2 ⟨A₀.toAffineEquiv, rfl⟩)
        hKA₀
      rw [← hS'_eq] at hlt; exact absurd hle (not_le.mpr (hlt hne))
    have hS'_cent : S' = A' '' Metric.closedBall (0 : E) 1 := by simpa [hc'] using hS'_eq
    let T' : Set E := polarSet S'
    have hT'_eq : T' = (polarLinearEquiv A') '' Metric.closedBall (0 : E) 1 := by
      dsimp only [T']; rw [hS'_cent]; exact polarSet_image_linearEquiv_closedBall A'
    have hT'_john : Convex.IsJohnEllipsoid Kpol T' := by
      rw [Convex.isJohnEllipsoid_iff_maximal_volume μ Kpol T']
      refine ⟨⟨(polarLinearEquiv A').toAffineEquiv, hT'_eq⟩, polarSet_antitone hS'_min.2.1,
        fun U hU hUKpol ↦ ?_⟩
      obtain ⟨C, v, rfl⟩ := Convex.isEllipsoid_iff_exists_linearEquiv_add.mp hU
      obtain ⟨hCU, hvolU⟩ :=
        centered_subset_of_affine_subset_symm μ hKpol_conv hKpol_symm C v hUKpol
      have hle_S' : μ.real (A' '' Metric.closedBall (0 : E) 1) ≤
          μ.real ((polarLinearEquiv C) '' Metric.closedBall (0 : E) 1) := by
        rw [← hS'_cent]
        exact hS'_min.2.2 _ (isEuclideanEllipsoid_iff_isEllipsoid.2
          ⟨(polarLinearEquiv C).toAffineEquiv, rfl⟩)
          (by rw [← hKK, ← polarSet_image_linearEquiv_closedBall]; exact polarSet_antitone hCU)
      have hle_T' := (measureReal_polar_le_iff μ A' (polarLinearEquiv C)).2 hle_S'
      have hC_pol : polarLinearEquiv (polarLinearEquiv C) '' Metric.closedBall (0 : E) 1 =
          C '' Metric.closedBall (0 : E) 1 := by
        rw [← polarSet_image_linearEquiv_closedBall, ← polarSet_image_linearEquiv_closedBall]
        exact polarSet_bipolar ((isCompact_closedBall _ _).image
          C.toContinuousLinearEquiv.continuous).isClosed
          ((convex_closedBall _ _).linear_image C.toLinearMap)
          ⟨0, mem_closedBall_self zero_le_one, map_zero C⟩
      rw [hC_pol, ← hT'_eq] at hle_T'; exact hvolU.symm.trans_le hle_T'
    have hS'_bip : polarSet T' = S' := polarSet_bipolar
      (isEuclideanEllipsoid_isCompact hS'_min.1).isClosed
      (by rw [hS'_cent]; exact (convex_closedBall _ _).linear_image A'.toLinearMap)
      (by rw [hS'_cent]; exact ⟨0, mem_closedBall_self zero_le_one, map_zero A'⟩)
    exact ⟨by rw [← hS'_bip, hT_uniq T' hT'_john, ← hS_pol], A', hS'_cent⟩
  exact ⟨⟨S, hS_loewner, fun S' hS' ↦ (huniq S' hS').1⟩, fun S' hS' ↦ (huniq S' hS').2⟩

end ExistenceUniquenessInner

section LoewnerSpace

private def refEuclEquiv (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : W ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) :=
  (Module.finBasis ℝ W).equivFun.trans
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ W)) ℝ).symm.toLinearEquiv

/-- **Existence and uniqueness of the Löwner ellipsoid.** Every centrally symmetric compact convex
body $K \subseteq W$ with nonempty interior in a finite-dimensional real normed space $W$ admits a
unique minimal-volume Euclidean ellipsoid containing $K$. -/
theorem existsUnique_isNormedLoewnerEllipsoid {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {K : Set W}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_int : (interior K).Nonempty) (hK_symm : ∀ x ∈ K, -x ∈ K) :
    ∃! S : Set W, IsNormedLoewnerEllipsoid K S := by
  let e₀ := refEuclEquiv W; let h := e₀.toContinuousLinearEquiv.toHomeomorph
  have hint : (interior (e₀ '' K)).Nonempty := by
    change (interior (h '' K)).Nonempty; rw [← h.image_interior]
    obtain ⟨x₀, hx₀⟩ := hK_int; exact ⟨h x₀, mem_image_of_mem h hx₀⟩
  obtain ⟨⟨S₀, hS₀, hS₀_uniq⟩, -⟩ := existsUnique_isNormedLoewnerEllipsoid_inner
    (hK_conv.linear_image e₀.toLinearMap) (hK_comp.image h.continuous) hint
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, hK_symm x hx, map_neg e₀ x⟩)
  refine ⟨e₀.symm '' S₀, ?_, fun S' hS' ↦ ?_⟩
  · change IsNormedLoewnerEllipsoid K (e₀.symm '' S₀)
    have heq : e₀.toAffineEquiv '' (e₀.symm '' S₀) = S₀ := by rw [← image_comp]; simp
    rw [← isNormedLoewnerEllipsoid_image_affineEquiv_iff e₀.toAffineEquiv, heq]; exact hS₀
  · have heq := hS₀_uniq (e₀ '' S')
      ((isNormedLoewnerEllipsoid_image_affineEquiv_iff e₀.toAffineEquiv K S').2 hS')
    calc S' = e₀.symm '' (e₀ '' S') := by rw [← image_comp]; simp
      _ = e₀.symm '' S₀ := by rw [heq]

/-- The closed unit ball of a finite-dimensional real normed space admits a unique Löwner
ellipsoid. -/
theorem existsUnique_loewner_closedBall (W : Type*) [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    ∃! S : Set W, IsNormedLoewnerEllipsoid (Metric.closedBall (0 : W) 1) S :=
  existsUnique_isNormedLoewnerEllipsoid (convex_closedBall (0 : W) 1)
    (isCompact_closedBall (0 : W) 1)
    ⟨0, mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall, Metric.isOpen_ball,
      Metric.mem_ball_self one_pos⟩⟩
    fun x hx ↦ by simpa [mem_closedBall_zero_iff] using hx

/-- The unique Löwner ellipsoid $\mathcal{E}$ containing the closed unit ball
$\overline{B}(0, 1) \subseteq W$ of a finite-dimensional real normed space $W$. -/
def loewnerEllipsoid (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Set W := Classical.choose (existsUnique_loewner_closedBall W)

theorem loewnerEllipsoid_def (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] :
    loewnerEllipsoid W = Classical.choose (existsUnique_loewner_closedBall W) := by rfl

theorem isNormedLoewnerEllipsoid_loewnerEllipsoid (W : Type*) [NormedAddCommGroup W]
    [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] :
    IsNormedLoewnerEllipsoid (Metric.closedBall (0 : W) 1) (loewnerEllipsoid W) :=
  (Classical.choose_spec (existsUnique_loewner_closedBall W)).1

theorem eq_loewnerEllipsoid_of_isNormedLoewnerEllipsoid {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {S : Set W}
    (hS : IsNormedLoewnerEllipsoid (Metric.closedBall (0 : W) 1) S) : S = loewnerEllipsoid W :=
  (Classical.choose_spec (existsUnique_loewner_closedBall W)).2 S hS

theorem closedBall_subset_loewnerEllipsoid (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Metric.closedBall (0 : W) 1 ⊆ loewnerEllipsoid W :=
  (isNormedLoewnerEllipsoid_loewnerEllipsoid W).2.1

/-- When $W$ is already a finite-dimensional real inner product space, its Löwner ellipsoid is
the closed unit ball $\overline{B}(0, 1)$ itself. -/
theorem loewnerEllipsoid_eq_closedBall_of_innerProductSpace (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    loewnerEllipsoid E = Metric.closedBall (0 : E) 1 := by
  symm; apply eq_loewnerEllipsoid_of_isNormedLoewnerEllipsoid
  let mE : MeasurableSpace E := borel E; let bE : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := (Module.finBasis ℝ E).addHaar
  have hμ : μ.IsAddHaarMeasure := isAddHaarMeasure_basis_addHaar (Module.finBasis ℝ E)
  rw [isNormedLoewnerEllipsoid_iff_minimal_volume μ]
  refine ⟨isEuclideanEllipsoid_iff_isEllipsoid.2 Convex.isEllipsoid_closedBall_one,
    Subset.rfl, fun S' hS' hBS' ↦ ?_⟩
  obtain ⟨A, c, hS'_eq⟩ :=
    Convex.isEllipsoid_iff_exists_linearEquiv_add.mp (isEuclideanEllipsoid_iff_isEllipsoid.1 hS')
  have h0B : (0 : E) ∈ interior (Metric.closedBall (0 : E) 1) :=
    mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall, Metric.isOpen_ball,
      Metric.mem_ball_self one_pos⟩
  obtain ⟨A₀, hBA₀, hvol₀, -⟩ := exists_centered_ellipsoid_of_superset μ h0B
    (fun x hx ↦ by simpa [mem_closedBall_zero_iff] using hx) A c (hS'_eq ▸ hBS')
  have hpol1 : polarSet (Metric.closedBall (0 : E) 1) = Metric.closedBall (0 : E) 1 := by
    rw [polarSet_closedBall one_pos, inv_one]
  have hpol_sub : (polarLinearEquiv A₀).toAffineEquiv '' Metric.closedBall (0 : E) 1 ⊆
      Metric.closedBall (0 : E) 1 := by
    change (polarLinearEquiv A₀) '' Metric.closedBall (0 : E) 1 ⊆ Metric.closedBall (0 : E) 1
    rw [← polarSet_image_linearEquiv_closedBall]; nth_rw 2 [← hpol1]; exact polarSet_antitone hBA₀
  have hle_pol := (Convex.isJohnEllipsoid_iff_maximal_volume μ (Metric.closedBall (0 : E) 1)
    (Metric.closedBall (0 : E) 1)).1 Convex.isJohnEllipsoid_closedBall_one |>.2.2 _
    ⟨(polarLinearEquiv A₀).toAffineEquiv, rfl⟩ hpol_sub
  have hrefl : (LinearEquiv.refl ℝ E) '' Metric.closedBall (0 : E) 1 =
      Metric.closedBall (0 : E) 1 := Set.image_id _
  have h1 := (measureReal_polar_le_iff μ (LinearEquiv.refl ℝ E) A₀).1
  rw [polarLinearEquiv_refl, hrefl] at h1
  exact (h1 (by simpa using hle_pol)).trans (hS'_eq ▸ hvol₀)

/-- Every linear isometric equivalence of $W$ preserves the Löwner ellipsoid of its unit ball. -/
theorem image_linearIsometryEquiv_loewnerEllipsoid {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] (L : W ≃ₗᵢ[ℝ] W) :
    L '' loewnerEllipsoid W = loewnerEllipsoid W := by
  apply eq_loewnerEllipsoid_of_isNormedLoewnerEllipsoid
  have hL_ball : L '' Metric.closedBall (0 : W) 1 = Metric.closedBall (0 : W) 1 := by
    ext y; simp only [mem_image, mem_closedBall_zero_iff]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, L.norm_map]; exact hx,
      fun hy ↦ ⟨L.symm y, by simpa [L.symm.norm_map] using hy, L.apply_symm_apply y⟩⟩
  rw [← hL_ball]
  exact (isNormedLoewnerEllipsoid_image_affineEquiv_iff L.toLinearEquiv.toAffineEquiv _ _).2
    (isNormedLoewnerEllipsoid_loewnerEllipsoid W)

private theorem loewnerEllipsoid_posOp_spec (W : Type*)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    ∃ P : EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (Module.finrank ℝ W)),
      P.IsSymmetric ∧ (∀ x ≠ 0, 0 < ⟪x, P x⟫_ℝ) ∧
        refEuclEquiv W '' loewnerEllipsoid W = {x | ⟪x, P x⟫_ℝ ≤ 1} := by
  let e₀ := refEuclEquiv W; let h := e₀.toContinuousLinearEquiv.toHomeomorph
  have hK_int : (interior (e₀ '' Metric.closedBall (0 : W) 1)).Nonempty := by
    change (interior (h '' Metric.closedBall (0 : W) 1)).Nonempty; rw [← h.image_interior]
    exact ⟨h 0, mem_image_of_mem h <| mem_interior.mpr ⟨Metric.ball 0 1,
      Metric.ball_subset_closedBall, Metric.isOpen_ball, Metric.mem_ball_self one_pos⟩⟩
  obtain ⟨-, hcent⟩ := existsUnique_isNormedLoewnerEllipsoid_inner
    ((convex_closedBall (0 : W) 1).linear_image e₀.toLinearMap)
    ((isCompact_closedBall (0 : W) 1).image h.continuous) hK_int (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨-x, by simpa [mem_closedBall_zero_iff] using hx, map_neg e₀ x⟩)
  obtain ⟨A, hA⟩ := hcent _ ((isNormedLoewnerEllipsoid_image_affineEquiv_iff e₀.toAffineEquiv _ _).2
    (isNormedLoewnerEllipsoid_loewnerEllipsoid W))
  obtain ⟨P, hP, -⟩ := Convex.IsEllipsoid.eq_setOf_inner_le_one A hA; exact ⟨P, hP⟩

private def loewnerPosOp (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) :=
  Classical.choose (loewnerEllipsoid_posOp_spec W)

private theorem loewnerPosOp_isSymmetric (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : (loewnerPosOp W).IsSymmetric :=
  (Classical.choose_spec (loewnerEllipsoid_posOp_spec W)).1

private theorem loewnerPosOp_pos (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {x : EuclideanSpace ℝ (Fin (Module.finrank ℝ W))} (hx : x ≠ 0) :
    0 < ⟪x, loewnerPosOp W x⟫_ℝ := (Classical.choose_spec (loewnerEllipsoid_posOp_spec W)).2.1 x hx

private theorem image_loewnerEllipsoid_eq_setOf_inner (W : Type*)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    refEuclEquiv W '' loewnerEllipsoid W = {x | ⟪x, loewnerPosOp W x⟫_ℝ ≤ 1} :=
  (Classical.choose_spec (loewnerEllipsoid_posOp_spec W)).2.2

/-- Type wrapper equipping a finite-dimensional real normed space $W$ with the Hilbert-space
structure $X_{\mathcal{E}} = (W, \|\cdot\|_{\mathcal{E}})$ whose closed unit ball is the
unique Löwner ellipsoid $\mathcal{E}$ of the closed unit ball of $W$. -/
@[ext]
structure LoewnerHilbert (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] where
  /-- Unwrap an element of `LoewnerHilbert W` back to the ambient normed space `W`. -/
  ofLoewner : W

namespace LoewnerHilbert

/-- Wrap a vector of $W$ as an element of $X_{\mathcal{E}} = \mathrm{LoewnerHilbert}\ W$. -/
def toLoewner (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (x : W) : LoewnerHilbert W := ⟨x⟩

theorem toLoewner_def (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (x : W) : toLoewner W x = ⟨x⟩ := by rfl

section AlgebraicInstances

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

@[simp, grind =] theorem ofLoewner_toLoewner (x : W) : (toLoewner W x).ofLoewner = x := by rfl

@[simp, grind =] theorem toLoewner_ofLoewner (x : LoewnerHilbert W) :
    toLoewner W x.ofLoewner = x := by rfl

instance instAddCommGroup : AddCommGroup (LoewnerHilbert W) where
  zero := ⟨0⟩; add x y := ⟨x.ofLoewner + y.ofLoewner⟩; neg x := ⟨-x.ofLoewner⟩
  sub x y := ⟨x.ofLoewner - y.ofLoewner⟩; nsmul n x := ⟨n • x.ofLoewner⟩
  zsmul n x := ⟨n • x.ofLoewner⟩
  add_assoc _ _ _ := LoewnerHilbert.ext (add_assoc _ _ _)
  zero_add _ := LoewnerHilbert.ext (zero_add _); add_zero _ := LoewnerHilbert.ext (add_zero _)
  nsmul_zero _ := LoewnerHilbert.ext (zero_nsmul _)
  nsmul_succ n _ := LoewnerHilbert.ext (succ_nsmul _ n)
  zsmul_zero' _ := LoewnerHilbert.ext (zero_zsmul _)
  zsmul_succ' n _ := LoewnerHilbert.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := LoewnerHilbert.ext (SubNegMonoid.zsmul_neg' n _)
  sub_eq_add_neg _ _ := LoewnerHilbert.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := LoewnerHilbert.ext (neg_add_cancel _)
  add_comm _ _ := LoewnerHilbert.ext (add_comm _ _)

instance instModule : Module ℝ (LoewnerHilbert W) where
  smul r x := ⟨r • x.ofLoewner⟩; one_smul _ := LoewnerHilbert.ext (one_smul ℝ _)
  mul_smul a b _ := LoewnerHilbert.ext (mul_smul a b _)
  smul_zero a := LoewnerHilbert.ext (smul_zero a)
  smul_add a _ _ := LoewnerHilbert.ext (smul_add a _ _)
  add_smul a b _ := LoewnerHilbert.ext (add_smul a b _)
  zero_smul _ := LoewnerHilbert.ext (zero_smul ℝ _)

@[simp, grind =] theorem ofLoewner_zero : (0 : LoewnerHilbert W).ofLoewner = 0 := rfl

@[simp, grind =] theorem ofLoewner_add (x y : LoewnerHilbert W) :
    (x + y).ofLoewner = x.ofLoewner + y.ofLoewner := rfl

@[simp, grind =] theorem ofLoewner_neg (x : LoewnerHilbert W) : (-x).ofLoewner = -x.ofLoewner := rfl

@[simp, grind =] theorem ofLoewner_sub (x y : LoewnerHilbert W) :
    (x - y).ofLoewner = x.ofLoewner - y.ofLoewner := rfl

@[simp, grind =] theorem ofLoewner_smul (r : ℝ) (x : LoewnerHilbert W) :
    (r • x).ofLoewner = r • x.ofLoewner := rfl

@[simp, grind =] theorem toLoewner_zero : toLoewner W 0 = 0 := by rfl

@[simp, grind =] theorem toLoewner_add (x y : W) :
    toLoewner W (x + y) = toLoewner W x + toLoewner W y := by rfl

@[simp, grind =] theorem toLoewner_neg (x : W) : toLoewner W (-x) = -toLoewner W x := by rfl

@[simp, grind =] theorem toLoewner_sub (x y : W) :
    toLoewner W (x - y) = toLoewner W x - toLoewner W y := by rfl

@[simp, grind =] theorem toLoewner_smul (r : ℝ) (x : W) :
    toLoewner W (r • x) = r • toLoewner W x := by rfl

end AlgebraicInstances

/-- Canonical $\mathbb{R}$-linear equivalence $\mathrm{LoewnerHilbert}\ W \simeq_l W$. -/
def loewnerLinearEquiv (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : LoewnerHilbert W ≃ₗ[ℝ] W where
  toFun := ofLoewner; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun := toLoewner W; left_inv _ := rfl; right_inv _ := rfl

section NormedInstances

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Real inner product pairing on `LoewnerHilbert W` induced by the Löwner ellipsoid. -/
def loewnerInner (x y : LoewnerHilbert W) : ℝ :=
  ⟪refEuclEquiv W x.ofLoewner, loewnerPosOp W (refEuclEquiv W y.ofLoewner)⟫_ℝ

instance instInner : Inner ℝ (LoewnerHilbert W) where
  inner := loewnerInner

@[instance_reducible]
private def loewnerCore : InnerProductSpace.Core ℝ (LoewnerHilbert W) where
  toInner := instInner
  conj_inner_symm x y := by
    change ⟪refEuclEquiv W y.ofLoewner, loewnerPosOp W (refEuclEquiv W x.ofLoewner)⟫_ℝ =
      ⟪refEuclEquiv W x.ofLoewner, loewnerPosOp W (refEuclEquiv W y.ofLoewner)⟫_ℝ
    rw [← loewnerPosOp_isSymmetric W, real_inner_comm]
  re_inner_nonneg x := by
    change 0 ≤ ⟪refEuclEquiv W x.ofLoewner, loewnerPosOp W (refEuclEquiv W x.ofLoewner)⟫_ℝ
    by_cases hx : x = 0
    · simp [hx]
    · exact (loewnerPosOp_pos W fun h0 ↦
        hx (LoewnerHilbert.ext ((refEuclEquiv W).injective (by simpa using h0)))).le
  definite x hx := by
    change ⟪refEuclEquiv W x.ofLoewner, loewnerPosOp W (refEuclEquiv W x.ofLoewner)⟫_ℝ = 0 at hx
    by_contra hne
    exact (loewnerPosOp_pos W fun h0 ↦
      hne (LoewnerHilbert.ext ((refEuclEquiv W).injective (by simpa using h0)))).ne' hx
  add_left x y z := by
    change ⟪refEuclEquiv W (x.ofLoewner + y.ofLoewner),
        loewnerPosOp W (refEuclEquiv W z.ofLoewner)⟫_ℝ =
      ⟪refEuclEquiv W x.ofLoewner, loewnerPosOp W (refEuclEquiv W z.ofLoewner)⟫_ℝ +
        ⟪refEuclEquiv W y.ofLoewner, loewnerPosOp W (refEuclEquiv W z.ofLoewner)⟫_ℝ
    rw [map_add, inner_add_left]
  smul_left x y r := by
    change ⟪refEuclEquiv W (r • x.ofLoewner), loewnerPosOp W (refEuclEquiv W y.ofLoewner)⟫_ℝ =
      r * ⟪refEuclEquiv W x.ofLoewner, loewnerPosOp W (refEuclEquiv W y.ofLoewner)⟫_ℝ
    rw [map_smul, real_inner_smul_left]

instance instNormedAddCommGroup : NormedAddCommGroup (LoewnerHilbert W) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (LoewnerHilbert W) _ _ _
    { toInner := instInner
      conj_inner_symm := fun x y ↦ by exact (loewnerCore (W := W)).conj_inner_symm x y
      re_inner_nonneg := fun x ↦ by exact (loewnerCore (W := W)).re_inner_nonneg x
      definite := fun x hx ↦ by exact (loewnerCore (W := W)).definite x hx
      add_left := fun x y z ↦ by exact (loewnerCore (W := W)).add_left x y z
      smul_left := fun x y r ↦ by exact (loewnerCore (W := W)).smul_left x y r }

instance instInnerProductSpace : InnerProductSpace ℝ (LoewnerHilbert W) :=
  InnerProductSpace.ofCore
    ({ toInner := instInner
       conj_inner_symm := fun x y ↦ by exact (loewnerCore (W := W)).conj_inner_symm x y
       re_inner_nonneg := fun x ↦ by exact (loewnerCore (W := W)).re_inner_nonneg x
       definite := fun x hx ↦ by exact (loewnerCore (W := W)).definite x hx
       add_left := fun x y z ↦ by exact (loewnerCore (W := W)).add_left x y z
       smul_left := fun x y r ↦ by exact (loewnerCore (W := W)).smul_left x y r } :
      InnerProductSpace.Core ℝ (LoewnerHilbert W)).toCore

@[simp, grind =] theorem loewnerLinearEquiv_apply (x : LoewnerHilbert W) :
    loewnerLinearEquiv W x = x.ofLoewner := by rfl

@[simp, grind =] theorem loewnerLinearEquiv_symm_apply (x : W) :
    (loewnerLinearEquiv W).symm x = toLoewner W x := by rfl

instance instModuleFinite : Module.Finite ℝ (LoewnerHilbert W) :=
  Module.Finite.equiv (loewnerLinearEquiv W).symm

instance instNontrivial [Nontrivial W] : Nontrivial (LoewnerHilbert W) :=
  (loewnerLinearEquiv W).symm.injective.nontrivial

@[simp] theorem finrank_eq : Module.finrank ℝ (LoewnerHilbert W) = Module.finrank ℝ W :=
  (loewnerLinearEquiv W).finrank_eq

/-- The closed unit ball of `LoewnerHilbert W` corresponds via `ofLoewner` to the Löwner ellipsoid
`loewnerEllipsoid W`. -/
@[grind =] theorem mem_closedBall_loewnerHilbert_iff {x : LoewnerHilbert W} :
    x ∈ Metric.closedBall (0 : LoewnerHilbert W) 1 ↔ x.ofLoewner ∈ loewnerEllipsoid W := by
  rw [mem_closedBall_zero_iff, show ‖x‖ ≤ 1 ↔ ⟪x, x⟫_ℝ ≤ 1 by
    rw [real_inner_self_eq_norm_sq, sq_le_one_iff_abs_le_one, abs_of_nonneg (norm_nonneg x)]]
  change ⟪refEuclEquiv W x.ofLoewner, loewnerPosOp W (refEuclEquiv W x.ofLoewner)⟫_ℝ ≤ 1 ↔ _
  have himg := image_loewnerEllipsoid_eq_setOf_inner W
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hmem : refEuclEquiv W x.ofLoewner ∈ refEuclEquiv W '' loewnerEllipsoid W := by
      rw [himg]; exact hx
    obtain ⟨y, hy, hyx⟩ := hmem; rwa [← (refEuclEquiv W).injective hyx]
  · change refEuclEquiv W x.ofLoewner ∈ {z | ⟪z, loewnerPosOp W z⟫_ℝ ≤ 1}
    rw [← himg]; exact ⟨x.ofLoewner, hx, rfl⟩

theorem closedBall_loewnerHilbert_eq :
    Metric.closedBall (0 : LoewnerHilbert W) 1 = ofLoewner ⁻¹' loewnerEllipsoid W :=
  Set.ext fun _ ↦ mem_closedBall_loewnerHilbert_iff

end NormedInstances

/-- Canonical continuous linear equivalence $\mathrm{LoewnerHilbert}\ W \simeq_L W$. -/
def loewnerEquiv (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : LoewnerHilbert W ≃L[ℝ] W where
  toLinearEquiv := loewnerLinearEquiv W
  continuous_toFun := (loewnerLinearEquiv W).toLinearMap.continuous_of_finiteDimensional
  continuous_invFun := (loewnerLinearEquiv W).symm.toLinearMap.continuous_of_finiteDimensional

theorem loewnerEquiv_def (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (x : LoewnerHilbert W) : loewnerEquiv W x = x.ofLoewner := by rfl

section Isometries

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

@[simp, grind =] theorem loewnerEquiv_apply (x : LoewnerHilbert W) :
    loewnerEquiv W x = x.ofLoewner := by rfl

@[simp, grind =] theorem loewnerEquiv_symm_apply (x : W) :
    (loewnerEquiv W).symm x = toLoewner W x := by rfl

private theorem norm_eq_of_ball_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → (a ≤ t ↔ b ≤ t)) : a = b :=
  le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ (h (b + ε) (by linarith)).2 (by linarith))
    (le_of_forall_pos_le_add fun ε hε ↦ (h (a + ε) (by linarith)).1 (by linarith))

private theorem norm_le_iff_inv_smul_mem_closedBall {M : Type*} [NormedAddCommGroup M]
    [NormedSpace ℝ M] (x : M) {t : ℝ} (ht : 0 < t) :
    ‖x‖ ≤ t ↔ t⁻¹ • x ∈ Metric.closedBall (0 : M) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
    inv_mul_le_one₀ ht]

/-- When $W$ is already a finite-dimensional real inner product space, `LoewnerHilbert W` is
linearly isometric to $W$. -/
def loewnerEuclideanIso (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : LoewnerHilbert E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := loewnerLinearEquiv E
  norm_map' x := norm_eq_of_ball_iff (norm_nonneg _) (norm_nonneg _) fun t ht ↦ by
    change ‖x.ofLoewner‖ ≤ t ↔ ‖x‖ ≤ t
    rw [norm_le_iff_inv_smul_mem_closedBall x.ofLoewner ht,
      norm_le_iff_inv_smul_mem_closedBall x ht, mem_closedBall_loewnerHilbert_iff,
      ofLoewner_smul, loewnerEllipsoid_eq_closedBall_of_innerProductSpace]

@[simp, grind =] theorem loewnerEuclideanIso_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x : LoewnerHilbert E) :
    loewnerEuclideanIso E x = x.ofLoewner := by rfl

@[simp, grind =] theorem loewnerEuclideanIso_symm_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x : E) :
    (loewnerEuclideanIso E).symm x = toLoewner E x := by rfl

/-- Every linear isometry equivalence of $W$ induces a linear isometry equivalence of the
associated Löwner Hilbert space $X_{\mathcal{E}}$. -/
def loewnerLinearIsometry (L : W ≃ₗᵢ[ℝ] W) : LoewnerHilbert W ≃ₗᵢ[ℝ] LoewnerHilbert W where
  toLinearEquiv := (loewnerLinearEquiv W).trans (L.toLinearEquiv.trans (loewnerLinearEquiv W).symm)
  norm_map' x := norm_eq_of_ball_iff (norm_nonneg _) (norm_nonneg _) fun t ht ↦ by
    change ‖toLoewner W (L x.ofLoewner)‖ ≤ t ↔ ‖x‖ ≤ t
    rw [norm_le_iff_inv_smul_mem_closedBall _ ht, norm_le_iff_inv_smul_mem_closedBall x ht,
      mem_closedBall_loewnerHilbert_iff, mem_closedBall_loewnerHilbert_iff, ofLoewner_smul,
      ofLoewner_toLoewner, ofLoewner_smul, ← map_smul]
    nth_rw 1 [← image_linearIsometryEquiv_loewnerEllipsoid L]; exact L.injective.mem_set_image

@[simp, grind =] theorem loewnerLinearIsometry_apply (L : W ≃ₗᵢ[ℝ] W) (x : LoewnerHilbert W) :
    loewnerLinearIsometry L x = toLoewner W (L x.ofLoewner) := by rfl

/-- Group homomorphism $O(W, \|\cdot\|) \to O(X_{\mathcal{E}})$ sending each linear isometry
of $(W, \|\cdot\|)$ to the induced orthogonal transformation of $X_{\mathcal{E}}$. -/
def loewnerLinearIsometryHom : (W ≃ₗᵢ[ℝ] W) →* (LoewnerHilbert W ≃ₗᵢ[ℝ] LoewnerHilbert W) where
  toFun := loewnerLinearIsometry
  map_one' := by ext x; simp
  map_mul' _ _ := by ext x; simp

@[simp, grind =] theorem loewnerLinearIsometryHom_apply (L : W ≃ₗᵢ[ℝ] W) :
    loewnerLinearIsometryHom L = loewnerLinearIsometry L := by rfl

theorem loewnerLinearIsometryHom_injective :
    Function.Injective (loewnerLinearIsometryHom (W := W)) := fun _ _ h ↦ by
  ext x; simpa [loewnerLinearIsometryHom] using congrArg (fun f ↦ (f (toLoewner W x)).ofLoewner) h

/-- Every affine isometry equivalence of $W$ induces an affine isometry equivalence of the
associated Löwner Hilbert space $X_{\mathcal{E}}$. -/
def loewnerAffineIsometry (T : W ≃ᵃⁱ[ℝ] W) : LoewnerHilbert W ≃ᵃⁱ[ℝ] LoewnerHilbert W where
  toAffineEquiv := (loewnerLinearEquiv W).toAffineEquiv.trans
    (T.toAffineEquiv.trans (loewnerLinearEquiv W).symm.toAffineEquiv)
  norm_map x := (loewnerLinearIsometry T.linearIsometryEquiv).norm_map x

@[simp, grind =] theorem loewnerAffineIsometry_apply (T : W ≃ᵃⁱ[ℝ] W) (x : LoewnerHilbert W) :
    loewnerAffineIsometry T x = toLoewner W (T x.ofLoewner) := by rfl

@[simp, grind =] theorem loewnerAffineIsometry_symm_apply (T : W ≃ᵃⁱ[ℝ] W)
    (x : LoewnerHilbert W) : (loewnerAffineIsometry T).symm x = toLoewner W (T.symm x.ofLoewner) :=
  by rfl

@[simp, grind =] theorem loewnerAffineIsometry_linearIsometryEquiv (T : W ≃ᵃⁱ[ℝ] W) :
    (loewnerAffineIsometry T).linearIsometryEquiv =
      loewnerLinearIsometry T.linearIsometryEquiv := by ext x; rfl

/-- Group homomorphism $\mathrm{Isom}(W, \|\cdot\|) \to \mathrm{Isom}(X_{\mathcal{E}})$
embedding the affine isometry group of any finite-dimensional real normed space into the
affine isometry group of its Löwner Hilbert space. -/
def loewnerAffineIsometryHom : (W ≃ᵃⁱ[ℝ] W) →* (LoewnerHilbert W ≃ᵃⁱ[ℝ] LoewnerHilbert W) where
  toFun := loewnerAffineIsometry
  map_one' := by ext x; simp
  map_mul' _ _ := by ext x; simp

@[simp, grind =] theorem loewnerAffineIsometryHom_apply (T : W ≃ᵃⁱ[ℝ] W) :
    loewnerAffineIsometryHom T = loewnerAffineIsometry T := by rfl

theorem loewnerAffineIsometryHom_injective :
    Function.Injective (loewnerAffineIsometryHom (W := W)) := fun _ _ h ↦ by
  ext x; simpa using congrArg (fun f ↦ (f (toLoewner W x)).ofLoewner) h

end Isometries

end LoewnerHilbert

end LoewnerSpace

end LoewnerEllipsoid

end Convex

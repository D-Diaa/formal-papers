module

public import PaperLib.Topology.Grassmannian.OrientedFlag
public import PaperLib.Topology.Grassmannian.SchubertRank
public import PaperLib.Topology.VectorBundle.SphereEuler
public import TauCeti.Topology.Grassmannian.Infinite

import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Geometry.Sphere.Connected

/-!
# Sphere Clutching Map, Orthogonal Bundle Identification, and Clutching Euler Number

1. **Sphere clutching map (`σ : S^k → G̃_{d, d+k}`)**:
   - Reuses `TauCeti.finiteOrientedGrassmannian.ambientStabilization` and `ambientInclusion`
     (`PaperLib.Topology.Grassmannian.SchubertRank`), packages `ambientStabilizationMap` and
     `ambientInclusionMap`, and constructs `sphereClutchingMap d k : C(S^k, G̃_{d, d+k})`.
   - Trivializes `σ^* τ_{d, d+k}` via `sphereClutchingSection` and
     `sphereClutchingTautologicalTriv`, constructs `sphereClutchingStabilizedNullhomotopy` in
     `G̃_{d, d+k+1}` (yielding nullhomotopies in `G̃_{d, m}` for `m ≥ d + k + 1` and in
     `TauCeti.infiniteGrassmannian ℝ d`), and records `sphereClutchingMap 1` injectivity
     witnesses.
   - Identifies `σ^* τ_{d, d+k}^⊥` with `TS^k` (`mem_orthogonal_sphereClutching_iff`,
     `sphereClutchingOrthogonalFiberEquiv`, `sphereClutchingOrthogonalHomeomorph`,
     `sphereClutchingOrthogonalTangentEquiv`).
2. **Euler number of `σ^* τ_{d, d+m+1}^⊥`**:
   - Combines `sphereClutchingOrthogonalTangentEquiv`, cross-model-fiber Euler class invariance,
     and `evalFundamentalClass_eulerClass_sphere_tangent`
     (`PaperLib.Topology.VectorBundle.SphereEuler`) to deduce
     `|⟨e(σ^* τ_{d, d+m+1}^⊥), [S^{m+1}]⟩| = 2` for even `m + 1`
     (`abs_evalFundamentalClass_eulerClass_sphereClutchingOrthogonal`).

## Main declarations

- `PaperLib.Topology.Grassmannian.ambientStabilizationMap`
- `PaperLib.Topology.Grassmannian.ambientInclusionMap`
- `PaperLib.Topology.Grassmannian.sphereClutchingMap`
- `PaperLib.Topology.Grassmannian.sphereClutchingTautologicalTriv`
- `PaperLib.Topology.Grassmannian.sphereClutchingStabilizedNullhomotopy`
- `PaperLib.Topology.Grassmannian.sphereClutchingOrthogonalHomeomorph`
- `PaperLib.Topology.Grassmannian.sphereClutchingOrthogonalTangentEquiv`
- `PaperLib.Topology.Grassmannian.abs_evalFundamentalClass_eulerClass_sphereClutchingOrthogonal`
-/

public section

noncomputable section

open Bundle CategoryTheory Function Metric Module Set Topology
open TauCeti TauCeti.finiteOrientedGrassmannian
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

namespace PaperLib.Topology.Grassmannian

section ClutchingMap

/-- Continuous one-step oriented ambient stabilization `G̃_{r, N} → G̃_{r, N + 1}`. -/
@[expose] def ambientStabilizationMap {r : ℕ+} {N : ℕ} :
    C(finiteOrientedGrassmannian r N, finiteOrientedGrassmannian r (N + 1)) :=
  ⟨ambientStabilization, continuous_ambientStabilization⟩

@[simp] theorem ambientStabilizationMap_apply {r : ℕ+} {N : ℕ}
    (p : finiteOrientedGrassmannian r N) :
    ambientStabilizationMap p = ambientStabilization p := rfl

/-- Continuous oriented ambient inclusion `G̃_{r, N} → G̃_{r, M}` for `N ≤ M`. -/
@[expose] def ambientInclusionMap {r : ℕ+} {N M : ℕ} (h : N ≤ M) :
    C(finiteOrientedGrassmannian r N, finiteOrientedGrassmannian r M) :=
  ⟨ambientInclusion h, continuous_ambientInclusion h⟩

@[simp] theorem ambientInclusionMap_apply {r : ℕ+} {N M : ℕ} (h : N ≤ M)
    (p : finiteOrientedGrassmannian r N) :
    ambientInclusionMap h p = ambientInclusion h p := rfl

private lemma orthonormal_headTailFrame (d : ℕ+) {M : ℕ} (hdM : (d : ℕ) - 1 < M)
    (v : EuclideanSpace ℝ (Fin M)) (hv_head : ∀ j : Fin M, j.1 < (d : ℕ) - 1 → v j = 0)
    (hv_norm : ⟪v, v⟫_ℝ = 1) :
    Orthonormal ℝ (fun i : Fin d ↦ if hi : i.1 < (d : ℕ) - 1 then
      (WithLp.toLp 2
        (Pi.single (⟨i.1, by omega⟩ : Fin M) (1 : ℝ)) : EuclideanSpace ℝ (Fin M))
      else v) := by
  have horth (i : Fin d) (hi : i.1 < (d : ℕ) - 1) :
      ⟪(WithLp.toLp 2
          (Pi.single (⟨i.1, by omega⟩ : Fin M) (1 : ℝ)) : EuclideanSpace ℝ (Fin M)),
        v⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single (⟨i.1, by omega⟩ : Fin M)]
    · simp [hv_head ⟨i.1, by omega⟩ hi]
    · exact fun j _ hne ↦ by simp [Pi.single_eq_of_ne hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [orthonormal_iff_ite]; intro i₁ i₂
  by_cases h₁ : i₁.1 < (d : ℕ) - 1 <;> by_cases h₂ : i₂.1 < (d : ℕ) - 1
  · simp only [h₁, h₂, ↓reduceDIte, PiLp.inner_apply, Real.inner_apply]
    rw [Finset.sum_eq_single (⟨i₁.1, by omega⟩ : Fin M)]
    · by_cases heq : i₁ = i₂
      · subst heq; simp
      · simp only [heq, ↓reduceIte, Pi.single_eq_same, one_mul]
        exact Pi.single_eq_of_ne (fun h ↦ heq (Fin.ext (by simpa using congrArg Fin.val h))) _
    · exact fun j _ hne ↦ by simp [Pi.single_eq_of_ne hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · have hne : i₁ ≠ i₂ := fun h ↦ h₂ (h ▸ h₁)
    simp only [h₁, h₂, ↓reduceDIte, hne, ↓reduceIte]; exact horth i₁ h₁
  · have hne : i₁ ≠ i₂ := fun h ↦ h₁ (h ▸ h₂)
    simp only [h₁, h₂, ↓reduceDIte, hne, ↓reduceIte]
    exact (real_inner_comm _ v).trans (horth i₂ h₂)
  · obtain rfl : i₁ = i₂ := Fin.ext (by omega); simpa [h₁] using hv_norm

/-- The `i`-th frame vector of `(e_0, …, e_{d-2}, (0, x))` in `ℝ^(d + k)`. -/
@[expose] def sphereClutchingVec (d : ℕ+) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (i : Fin d) :
    Fin ((d : ℕ) + k) → ℝ :=
  if hi : i.1 < (d : ℕ) - 1 then Pi.single ⟨i.1, by omega⟩ (1 : ℝ)
  else fun j : Fin ((d : ℕ) + k) ↦
    if hj : (d : ℕ) - 1 ≤ j.1 then x.1 ⟨j.1 - ((d : ℕ) - 1), by omega⟩ else 0

theorem sphereClutchingVec_def (d : ℕ+) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (i : Fin d) :
    sphereClutchingVec d k x i =
      if hi : i.1 < (d : ℕ) - 1 then Pi.single ⟨i.1, by omega⟩ (1 : ℝ)
      else fun j : Fin ((d : ℕ) + k) ↦
        if hj : (d : ℕ) - 1 ≤ j.1 then x.1 ⟨j.1 - ((d : ℕ) - 1), by omega⟩ else 0 := rfl

private lemma sum_tail_image {α : Type*} [AddCommMonoid α] (d : ℕ+) (k : ℕ)
    (f : Fin ((d : ℕ) + k) → α)
    (hf : ∀ j : Fin ((d : ℕ) + k), j.1 < (d : ℕ) - 1 → f j = 0) :
    ∑ j : Fin ((d : ℕ) + k), f j =
      ∑ l : Fin (k + 1), f ⟨(d : ℕ) - 1 + l.1, by have := d.pos; omega⟩ := by
  let emb : Fin (k + 1) → Fin ((d : ℕ) + k) :=
    fun l ↦ ⟨(d : ℕ) - 1 + l.1, by have := d.pos; omega⟩
  rw [show ∑ j : Fin ((d : ℕ) + k), f j = ∑ j ∈ Finset.univ.image emb, f j from
    (Finset.sum_subset (Finset.subset_univ _) fun j _ hnot ↦ hf j <| by_contra fun hge ↦
      hnot (Finset.mem_image.mpr ⟨⟨j.1 - ((d : ℕ) - 1), by have := j.2; omega⟩,
        Finset.mem_univ _, Fin.ext (by simp [emb]; omega)⟩)).symm,
    Finset.sum_image (fun a _ b _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega))]

private lemma tail_sum_eq (d : ℕ+) (k : ℕ) (u : Fin ((d : ℕ) + k) → ℝ)
    (v : Fin (k + 1) → ℝ) :
    ∑ j : Fin ((d : ℕ) + k),
        u j * (if hj : (d : ℕ) - 1 ≤ j.1 then v ⟨j.1 - ((d : ℕ) - 1), by omega⟩ else 0) =
      ∑ l : Fin (k + 1), u ⟨(d : ℕ) - 1 + l.1, by have := d.pos; omega⟩ * v l := by
  rw [sum_tail_image d k _ (fun j hj ↦ by rw [dite_eq_right (by omega), mul_zero])]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hle : (d : ℕ) - 1 ≤
      (⟨(d : ℕ) - 1 + l.1, by have := d.pos; omega⟩ : Fin ((d : ℕ) + k)).1 := by simp
  rw [dite_eq_left hle]; congr 2; exact Fin.ext (by simp)

private lemma inner_sphereClutchingTail (d : ℕ+) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    ⟪(WithLp.toLp 2 (fun j : Fin ((d : ℕ) + k) ↦
        if hj : (d : ℕ) - 1 ≤ j.1 then x.1 ⟨j.1 - ((d : ℕ) - 1), by omega⟩ else 0) :
        EuclideanSpace ℝ (Fin ((d : ℕ) + k))),
      WithLp.toLp 2 (fun j : Fin ((d : ℕ) + k) ↦
        if hj : (d : ℕ) - 1 ≤ j.1 then
          x.1 ⟨j.1 - ((d : ℕ) - 1), by omega⟩
        else 0)⟫_ℝ = 1 := by
  have hxnorm : ⟪x.1, x.1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 x.2, one_pow]
  refine Eq.trans ?_ hxnorm; rw [PiLp.inner_apply, PiLp.inner_apply]
  change ∑ j : Fin ((d : ℕ) + k),
      (if hj : (d : ℕ) - 1 ≤ j.1 then x.1 ⟨j.1 - ((d : ℕ) - 1), by omega⟩ else 0) *
      (if hj : (d : ℕ) - 1 ≤ j.1 then x.1 ⟨j.1 - ((d : ℕ) - 1), by omega⟩ else 0) = _
  rw [tail_sum_eq d k _ x.1]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [dite_eq_left (by simp : (d : ℕ) - 1 ≤
    (⟨(d : ℕ) - 1 + l.1, by have := d.pos; omega⟩ : Fin ((d : ℕ) + k)).1), Real.inner_apply]
  congr 1; exact congrArg x.1 (Fin.ext (by simp))

/-- Orthonormality of `sphereClutchingVec d k x` in `ℝ^(d + k)`. -/
theorem orthonormal_sphereClutchingVec (d : ℕ+) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    Orthonormal ℝ fun i : Fin d ↦
      (WithLp.toLp 2 (sphereClutchingVec d k x i) : EuclideanSpace ℝ (Fin ((d : ℕ) + k))) := by
  let v : EuclideanSpace ℝ (Fin ((d : ℕ) + k)) := WithLp.toLp 2 fun j ↦
    if hj : (d : ℕ) - 1 ≤ j.1 then x.1 ⟨j.1 - ((d : ℕ) - 1), by omega⟩ else 0
  have hv_head : ∀ j : Fin ((d : ℕ) + k), j.1 < (d : ℕ) - 1 → v j = 0 := fun j hj ↦ by
    simp [v, show ¬ (d : ℕ) - 1 ≤ j.1 by omega]
  have h := orthonormal_headTailFrame d (M := (d : ℕ) + k) (by have := d.pos; omega) v
    hv_head (inner_sphereClutchingTail d k x)
  convert h using 2 with i
  by_cases hi : i.1 < (d : ℕ) - 1 <;> simp [sphereClutchingVec_def, hi, v]

/-- Clutching orthonormal `d`-frame `(e_0, …, e_{d-2}, (0, x))` in `ℝ^(d + k)` over `x ∈ S^k`.
-/
@[expose] def sphereClutchingOrthonormalFrame (d : ℕ+) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    finiteOrthonormalFrame ℝ d ((d : ℕ) + k) :=
  ⟨sphereClutchingVec d k x, orthonormal_sphereClutchingVec d k x⟩

@[simp] theorem coe_sphereClutchingOrthonormalFrame (d : ℕ+) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    (sphereClutchingOrthonormalFrame d k x).1 = sphereClutchingVec d k x := rfl

@[fun_prop] theorem continuous_sphereClutchingOrthonormalFrame (d : ℕ+) (k : ℕ) :
    Continuous (sphereClutchingOrthonormalFrame d k) := by
  refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
  by_cases hi : i.1 < (d : ℕ) - 1
  · simp only [sphereClutchingVec_def, hi, ↓reduceDIte]; exact continuous_const
  · simp only [sphereClutchingVec_def, hi, ↓reduceDIte]; refine continuous_pi fun j ↦ ?_
    by_cases hj : (d : ℕ) - 1 ≤ j.1
    · simp only [hj, ↓reduceDIte]
      exact (EuclideanSpace.proj (⟨j.1 - ((d : ℕ) - 1), by have := j.2; omega⟩ :
        Fin (k + 1))).continuous.comp continuous_subtype_val
    · simp only [hj, ↓reduceDIte]; exact continuous_const

/-- The **sphere clutching map** `σ : S^k → G̃_{d, d+k}` sending `x ∈ S^k` to
`ℝ^(d-1) ⊕ ℝ·(0, x)`. -/
@[expose] def sphereClutchingMap (d : ℕ+) (k : ℕ) :
    C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
      finiteOrientedGrassmannian d ((d : ℕ) + k)) :=
  ⟨fun x ↦ orientedFrameSpan (sphereClutchingOrthonormalFrame d k x).toFullRankFrame,
    continuous_orientedFrameSpan.comp (finiteOrthonormalFrame.continuous_toFullRankFrame.comp
      (continuous_sphereClutchingOrthonormalFrame d k))⟩

@[simp] theorem sphereClutchingMap_apply (d : ℕ+) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    sphereClutchingMap d k x =
      orientedFrameSpan (sphereClutchingOrthonormalFrame d k x).toFullRankFrame := rfl

private lemma isEmbedding_pullback_range {X : Type*} [TopologicalSpace X] {r : ℕ+} {N : ℕ}
    (f : C(X, finiteOrientedGrassmannian r N)) (F' : Type*)
    (P : finiteGrassmannian ℝ r N →
      EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    IsEmbedding fun v : TotalSpace F'
        ((f : X → _) *ᵖ
          ((forget : finiteOrientedGrassmannian r N → finiteGrassmannian ℝ r N) *ᵖ
            fun V ↦ ((P V).range : Type))) ↦ (v.proj, v.2.1) := by
  let E₀ : finiteGrassmannian ℝ r N → Type := fun V ↦ (P V).range
  let E₁ := (forget : finiteOrientedGrassmannian r N → finiteGrassmannian ℝ r N) *ᵖ E₀
  have hind : IsInducing fun v : TotalSpace F' ((f : X → _) *ᵖ E₁) ↦
      (v.proj, (f v.proj, (forget (f v.proj), v.2.1))) :=
    (IsInducing.id.prodMap ((IsInducing.id.prodMap
      (isEmbedding_totalSpace_range F' P).isInducing).comp
      (inducing_pullbackTotalSpaceEmbedding F' E₀ forget))).comp
      (inducing_pullbackTotalSpaceEmbedding F' E₁ f)
  have hf_sub : Continuous fun v : TotalSpace F' ((f : X → _) *ᵖ E₁) ↦ (v.proj, v.2.1) :=
    (continuous_fst.comp hind.continuous).prodMk
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hind.continuous)))
  have hg_up : Continuous fun p : X × EuclideanSpace ℝ (Fin N) ↦
      (p.1, (f p.1, (forget (f p.1), p.2))) :=
    continuous_fst.prodMk ((f.continuous.comp continuous_fst).prodMk
      ((forget.continuous.comp (f.continuous.comp continuous_fst)).prodMk continuous_snd))
  refine ⟨IsInducing.of_comp hf_sub hg_up hind, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    obtain rfl := congrArg Prod.fst h
    exact congrArg (TotalSpace.mk _) (Subtype.ext (congrArg Prod.snd h))⟩

private lemma proj_sphereClutchingMap_eq (d : ℕ+) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    finiteGrassmannian.frameSpan (sphereClutchingOrthonormalFrame d k x).toFullRankFrame =
      (sphereClutchingMap d k x).proj := by
  rw [sphereClutchingMap_apply, proj_orientedFrameSpan]

/-- The `i`-th global continuous orthonormal section of
`(sphereClutchingMap d k) *ᵖ Tautological`. -/
def sphereClutchingSection (d : ℕ+) (k : ℕ) (i : Fin d) :
    C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
      TotalSpace (Fin d → ℝ)
        ((sphereClutchingMap d k : _ → _) *ᵖ (Tautological d ((d : ℕ) + k)))) :=
  ⟨fun x ↦ TotalSpace.mk' (Fin d → ℝ) x
      (finiteGrassmannian.frameBasis (sphereClutchingOrthonormalFrame d k x).toFullRankFrame
        (proj_sphereClutchingMap_eq d k x) i),
    (isEmbedding_pullback_range (sphereClutchingMap d k) (Fin d → ℝ)
        (fun V ↦ V.toEuclidean.starProjection)).continuous_iff.2 <|
      continuous_id.prodMk <|
        ((PiLp.continuous_toLp 2 _).comp ((continuous_apply i).comp
          (continuous_subtype_val.comp (continuous_sphereClutchingOrthonormalFrame d k)))).congr
          fun x ↦ by
            change WithLp.toLp 2 (sphereClutchingVec d k x i) =
              ((finiteGrassmannian.frameBasis _ (proj_sphereClutchingMap_eq d k x) i :
                finiteGrassmannian.Tautological ℝ d ((d : ℕ) + k)
                  (sphereClutchingMap d k x).proj) : EuclideanSpace ℝ (Fin ((d : ℕ) + k)))
            rw [finiteGrassmannian.coe_frameBasis_apply,
              finiteOrthonormalFrame.coe_toFullRankFrame, coe_sphereClutchingOrthonormalFrame]⟩

@[simp] theorem sphereClutchingSection_proj (d : ℕ+) (k : ℕ) (i : Fin d)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    (sphereClutchingSection d k i x).proj = x := by rfl

@[simp] theorem coe_sphereClutchingSection_snd (d : ℕ+) (k : ℕ) (i : Fin d)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    (sphereClutchingSection d k i x).2.1 = WithLp.toLp 2 (sphereClutchingVec d k x i) := by
  change ((finiteGrassmannian.frameBasis _ (proj_sphereClutchingMap_eq d k x) i :
    finiteGrassmannian.Tautological ℝ d ((d : ℕ) + k) (sphereClutchingMap d k x).proj) :
      EuclideanSpace ℝ (Fin ((d : ℕ) + k))) = _
  rw [finiteGrassmannian.coe_frameBasis_apply, finiteOrthonormalFrame.coe_toFullRankFrame,
    coe_sphereClutchingOrthonormalFrame]

/-- Orthonormal basis of the tautological fibre over `sphereClutchingMap d k x`. -/
def sphereClutchingFiberBasis (d : ℕ+) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    OrthonormalBasis (Fin d) ℝ
      (finiteGrassmannian.Tautological ℝ d ((d : ℕ) + k) (sphereClutchingMap d k x).proj) :=
  OrthonormalBasis.mk
    (by
      rw [orthonormal_iff_ite]; intro i j
      change ⟪(finiteGrassmannian.frameBasis _ (proj_sphereClutchingMap_eq d k x) i :
          EuclideanSpace ℝ (Fin ((d : ℕ) + k))),
        (finiteGrassmannian.frameBasis _ (proj_sphereClutchingMap_eq d k x) j :
          EuclideanSpace ℝ (Fin ((d : ℕ) + k)))⟫_ℝ = _
      rw [finiteGrassmannian.coe_frameBasis_apply, finiteGrassmannian.coe_frameBasis_apply,
        finiteOrthonormalFrame.coe_toFullRankFrame, coe_sphereClutchingOrthonormalFrame]
      exact orthonormal_iff_ite.1 (orthonormal_sphereClutchingVec d k x) i j)
    (ge_of_eq (finiteGrassmannian.frameBasis
      (sphereClutchingOrthonormalFrame d k x).toFullRankFrame
      (proj_sphereClutchingMap_eq d k x)).span_eq)

/-- Fibrewise linear isometry equivalence identifying the tautological fibre over
`sphereClutchingMap d k x` with `EuclideanSpace ℝ (Fin d)`. -/
def sphereClutchingTautologicalFiberEquiv (d : ℕ+) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    ((sphereClutchingMap d k : _ → _) *ᵖ (Tautological d ((d : ℕ) + k))) x ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin d) :=
  (sphereClutchingFiberBasis d k x).repr

@[simp] theorem sphereClutchingTautologicalFiberEquiv_apply (d : ℕ+) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (u : ((sphereClutchingMap d k : _ → _) *ᵖ (Tautological d ((d : ℕ) + k))) x)
    (i : Fin d) :
    sphereClutchingTautologicalFiberEquiv d k x u i =
      ⟪(WithLp.toLp 2 (sphereClutchingVec d k x i) : EuclideanSpace ℝ (Fin ((d : ℕ) + k))),
        u.1⟫_ℝ := by
  let u' : finiteGrassmannian.Tautological ℝ d ((d : ℕ) + k) (sphereClutchingMap d k x).proj :=
    u
  change (sphereClutchingFiberBasis d k x).repr u' i = _
  rw [OrthonormalBasis.repr_apply_apply]; dsimp only [sphereClutchingFiberBasis]
  rw [OrthonormalBasis.coe_mk]
  change ⟪(finiteGrassmannian.frameBasis _ (proj_sphereClutchingMap_eq d k x) i :
      EuclideanSpace ℝ (Fin ((d : ℕ) + k))), u.1⟫_ℝ = _
  rw [finiteGrassmannian.coe_frameBasis_apply, finiteOrthonormalFrame.coe_toFullRankFrame,
    coe_sphereClutchingOrthonormalFrame]

@[simp] theorem coe_sphereClutchingTautologicalFiberEquiv_symm_apply (d : ℕ+) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (c : EuclideanSpace ℝ (Fin d)) :
    ((sphereClutchingTautologicalFiberEquiv d k x).symm c).1 =
      ∑ i : Fin d, c i • (WithLp.toLp 2 (sphereClutchingVec d k x i) :
        EuclideanSpace ℝ (Fin ((d : ℕ) + k))) := by
  let b := sphereClutchingFiberBasis d k x
  change Submodule.subtype _ (b.repr.symm c) = _
  rw [← b.sum_repr_symm c, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]; dsimp only [b, sphereClutchingFiberBasis]; rw [OrthonormalBasis.coe_mk]
  change c i • (finiteGrassmannian.frameBasis _ (proj_sphereClutchingMap_eq d k x) i :
    EuclideanSpace ℝ (Fin ((d : ℕ) + k))) = _
  rw [finiteGrassmannian.coe_frameBasis_apply, finiteOrthonormalFrame.coe_toFullRankFrame,
    coe_sphereClutchingOrthonormalFrame]

/-- `sphereClutchingTautologicalFiberEquiv d k x` preserves the tautological orientation. -/
theorem sphereClutchingTautologicalFiberEquiv_mapOrientation (d : ℕ+) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    Orientation.map (Fin d) (sphereClutchingTautologicalFiberEquiv d k x).toLinearEquiv
        (VectorBundleOrientationCover.tautologicalOrientation (sphereClutchingMap d k x)) =
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.orientation := by
  have hV := proj_sphereClutchingMap_eq d k x
  let b0 : Basis (Fin d) ℝ
      (finiteGrassmannian.Tautological ℝ d ((d : ℕ) + k) (sphereClutchingMap d k x).proj) :=
    finiteGrassmannian.frameBasis (sphereClutchingOrthonormalFrame d k x).toFullRankFrame hV
  have htaut :
      VectorBundleOrientationCover.tautologicalOrientation (sphereClutchingMap d k x) =
        b0.orientation := by
    rw [VectorBundleOrientationCover.tautologicalOrientation_apply]
    exact eq_of_heq (VectorBundleOrientationCover.mk.inj (orientedFrameSpan_eq_mk _ hV)).2
  let e0 :
      finiteGrassmannian.Tautological ℝ d ((d : ℕ) + k)
          (sphereClutchingMap d k x).proj ≃ₗ[ℝ]
        EuclideanSpace ℝ (Fin d) :=
    (sphereClutchingTautologicalFiberEquiv d k x).toLinearEquiv
  change Orientation.map (Fin d) e0
      (VectorBundleOrientationCover.tautologicalOrientation (sphereClutchingMap d k x)) = _
  rw [htaut, ← Module.Basis.orientation_map]; congr 1
  refine Module.Basis.eq_of_apply_eq fun i ↦ ?_; ext j
  rw [Module.Basis.map_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  have he0 : e0 (b0 i) j =
      ⟪(WithLp.toLp 2 (sphereClutchingVec d k x j) : EuclideanSpace ℝ (Fin ((d : ℕ) + k))),
        (b0 i).1⟫_ℝ := sphereClutchingTautologicalFiberEquiv_apply d k x (b0 i) j
  have hb0 : (b0 i).1 = WithLp.toLp 2 (sphereClutchingVec d k x i) :=
    (finiteGrassmannian.coe_frameBasis_apply _ hV i).trans (by
      rw [finiteOrthonormalFrame.coe_toFullRankFrame, coe_sphereClutchingOrthonormalFrame])
  rw [he0, hb0, orthonormal_iff_ite.1 (orthonormal_sphereClutchingVec d k x) j i, PiLp.ofLp_single]
  by_cases hij : j = i <;> simp [hij]

/-- **Global bundle trivialization of `σ^* τ_{d, d+k}`**: fibrewise linear, norm-preserving, and
orientation-preserving homeomorphism onto `S^k × (Fin d → ℝ)`. -/
def sphereClutchingTautologicalTriv (d : ℕ+) (k : ℕ) :
    TotalSpace (Fin d → ℝ)
        ((sphereClutchingMap d k : _ → _) *ᵖ (Tautological d ((d : ℕ) + k))) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × (Fin d → ℝ) where
  toFun v := (v.proj, WithLp.ofLp (sphereClutchingTautologicalFiberEquiv d k v.proj v.2))
  invFun p := TotalSpace.mk' (Fin d → ℝ) p.1
    ((sphereClutchingTautologicalFiberEquiv d k p.1).symm (WithLp.toLp 2 p.2))
  left_inv v := TotalSpace.ext rfl (heq_of_eq <|
    (sphereClutchingTautologicalFiberEquiv d k v.proj).symm_apply_apply v.2)
  right_inv p := by ext <;> simp
  continuous_toFun := by
    have hemb : Continuous (fun v : TotalSpace (Fin d → ℝ)
        ((sphereClutchingMap d k : _ → _) *ᵖ (Tautological d ((d : ℕ) + k))) ↦
        (v.proj, v.2.1)) :=
      (isEmbedding_pullback_range (sphereClutchingMap d k) (Fin d → ℝ)
        (fun V ↦ V.toEuclidean.starProjection)).continuous
    refine (continuous_fst.comp hemb).prodMk (continuous_pi fun i ↦ ?_)
    have hvec : Continuous fun v : TotalSpace (Fin d → ℝ)
        ((sphereClutchingMap d k : _ → _) *ᵖ (Tautological d ((d : ℕ) + k))) ↦
        (WithLp.toLp 2 (sphereClutchingVec d k v.proj i) :
          EuclideanSpace ℝ (Fin ((d : ℕ) + k))) :=
      (PiLp.continuous_toLp 2 _).comp ((continuous_apply i).comp (continuous_subtype_val.comp
        ((continuous_sphereClutchingOrthonormalFrame d k).comp (continuous_fst.comp hemb))))
    exact (Continuous.inner (𝕜 := ℝ) hvec (continuous_snd.comp hemb)).congr fun v ↦
      (sphereClutchingTautologicalFiberEquiv_apply d k v.proj v.2 i).symm
  continuous_invFun :=
    (isEmbedding_pullback_range (sphereClutchingMap d k) (Fin d → ℝ)
        (fun V ↦ V.toEuclidean.starProjection)).continuous_iff.2 <|
      continuous_fst.prodMk <|
        (continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp continuous_snd).smul
          ((PiLp.continuous_toLp 2 _).comp ((continuous_apply i).comp (continuous_subtype_val.comp
            ((continuous_sphereClutchingOrthonormalFrame d k).comp continuous_fst))))).congr
          fun p ↦
            (coe_sphereClutchingTautologicalFiberEquiv_symm_apply d k p.1
              (WithLp.toLp 2 p.2)).symm

@[simp] theorem sphereClutchingTautologicalTriv_apply (d : ℕ+) (k : ℕ)
    (v : TotalSpace (Fin d → ℝ)
      ((sphereClutchingMap d k : _ → _) *ᵖ (Tautological d ((d : ℕ) + k)))) :
    sphereClutchingTautologicalTriv d k v =
      (v.proj, WithLp.ofLp (sphereClutchingTautologicalFiberEquiv d k v.proj v.2)) := by rfl

@[simp] theorem sphereClutchingTautologicalTriv_symm_apply (d : ℕ+) (k : ℕ)
    (p : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × (Fin d → ℝ)) :
    (sphereClutchingTautologicalTriv d k).symm p =
      TotalSpace.mk' (Fin d → ℝ) p.1
        ((sphereClutchingTautologicalFiberEquiv d k p.1).symm (WithLp.toLp 2 p.2)) := by rfl

/-- `sphereClutchingTautologicalTriv d k` preserves Euclidean fibre norms. -/
theorem sphereClutchingTautologicalTriv_norm (d : ℕ+) (k : ℕ)
    (v : TotalSpace (Fin d → ℝ)
      ((sphereClutchingMap d k : _ → _) *ᵖ (Tautological d ((d : ℕ) + k)))) :
    ‖(WithLp.toLp 2 (sphereClutchingTautologicalTriv d k v).2 : EuclideanSpace ℝ (Fin d))‖ =
      ‖v.2‖ := by
  rw [sphereClutchingTautologicalTriv_apply, WithLp.toLp_ofLp]
  exact (sphereClutchingTautologicalFiberEquiv d k v.proj).norm_map v.2

/-! #### Explicit stabilized nullhomotopy -/

/-- Coordinate vector of the stabilized nullhomotopy frame in `ℝ^(d + k + 1)`. -/
def sphereClutchingHomotopyVec (d : ℕ+) (k : ℕ)
    (tx : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (i : Fin d) :
    Fin ((d : ℕ) + k + 1) → ℝ :=
  if hi : i.1 < (d : ℕ) - 1 then Pi.single ⟨i.1, by omega⟩ (1 : ℝ)
  else fun j : Fin ((d : ℕ) + k + 1) ↦
    if hlast : j.1 = (d : ℕ) + k then Real.sin (Real.pi / 2 * (tx.1 : ℝ))
    else if hj : (d : ℕ) - 1 ≤ j.1 then
      Real.cos (Real.pi / 2 * (tx.1 : ℝ)) * tx.2.1 ⟨j.1 - ((d : ℕ) - 1), by omega⟩
    else 0

private lemma orthonormal_sphereClutchingHomotopyVec (d : ℕ+) (k : ℕ)
    (tx : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    Orthonormal ℝ fun i : Fin d ↦
      (WithLp.toLp 2 (sphereClutchingHomotopyVec d k tx i) :
        EuclideanSpace ℝ (Fin ((d : ℕ) + k + 1))) := by
  let v : EuclideanSpace ℝ (Fin ((d : ℕ) + k + 1)) := WithLp.toLp 2 fun j ↦
    if hlast : j.1 = (d : ℕ) + k then Real.sin (Real.pi / 2 * (tx.1 : ℝ))
    else if hj : (d : ℕ) - 1 ≤ j.1 then
      Real.cos (Real.pi / 2 * (tx.1 : ℝ)) * tx.2.1 ⟨j.1 - ((d : ℕ) - 1), by omega⟩ else 0
  have hv_norm : ⟪v, v⟫_ℝ = 1 := by
    have htail := inner_sphereClutchingTail d k tx.2
    rw [PiLp.inner_apply] at htail; rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    have hterm (j : Fin ((d : ℕ) + k)) : ⟪v j.castSucc, v j.castSucc⟫_ℝ =
        Real.cos (Real.pi / 2 * (tx.1 : ℝ)) ^ 2 *
          ⟪(if hj : (d : ℕ) - 1 ≤ j.1 then
              tx.2.1 ⟨j.1 - ((d : ℕ) - 1), by omega⟩ else 0),
           (if hj : (d : ℕ) - 1 ≤ j.1 then
              tx.2.1 ⟨j.1 - ((d : ℕ) - 1), by omega⟩ else 0)⟫_ℝ := by
      have hvj : v j.castSucc = if hj : (d : ℕ) - 1 ≤ j.1 then
          Real.cos (Real.pi / 2 * (tx.1 : ℝ)) *
            tx.2.1 ⟨j.1 - ((d : ℕ) - 1), by omega⟩ else 0 :=
        dite_eq_right (by simp [Fin.val_castSucc]; omega)
      rw [hvj, Real.inner_apply, Real.inner_apply]
      by_cases hj : (d : ℕ) - 1 ≤ j.1 <;> simp only [hj, ↓reduceDIte] <;> ring
    simp_rw [hterm, ← Finset.mul_sum, htail, mul_one]
    have hlastv : ⟪v (Fin.last ((d : ℕ) + k)), v (Fin.last ((d : ℕ) + k))⟫_ℝ =
        Real.sin (Real.pi / 2 * (tx.1 : ℝ)) ^ 2 := by simp [v, Fin.val_last, sq]
    rw [hlastv, Real.cos_sq_add_sin_sq]
  have hv_head : ∀ j : Fin ((d : ℕ) + k + 1), j.1 < (d : ℕ) - 1 → v j = 0 := fun j hj ↦ by
    simp [v, show j.1 ≠ (d : ℕ) + k by omega, show ¬ (d : ℕ) - 1 ≤ j.1 by omega]
  have h := orthonormal_headTailFrame d (M := (d : ℕ) + k + 1) (by have := d.pos; omega) v
    hv_head hv_norm
  convert h using 2 with i
  by_cases hi : i.1 < (d : ℕ) - 1 <;> simp [sphereClutchingHomotopyVec, hi, v]

/-- Orthonormal `d`-frame in `ℝ^(d + k + 1)` rotating `(0, x, 0)` to `e_{d + k}`. -/
def sphereClutchingHomotopyFrame (d : ℕ+) (k : ℕ)
    (tx : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    finiteOrthonormalFrame ℝ d ((d : ℕ) + k + 1) :=
  ⟨sphereClutchingHomotopyVec d k tx, orthonormal_sphereClutchingHomotopyVec d k tx⟩

theorem continuous_sphereClutchingHomotopyFrame (d : ℕ+) (k : ℕ) :
    Continuous (sphereClutchingHomotopyFrame d k) := by
  refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
  by_cases hi : i.1 < (d : ℕ) - 1
  · simp only [sphereClutchingHomotopyVec, hi, ↓reduceDIte]; exact continuous_const
  · simp only [sphereClutchingHomotopyVec, hi, ↓reduceDIte]; refine continuous_pi fun j ↦ ?_
    by_cases hlast : j.1 = (d : ℕ) + k
    · simp only [hlast, ↓reduceDIte]
      exact Real.continuous_sin.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
    · by_cases hj : (d : ℕ) - 1 ≤ j.1
      · simp only [hlast, hj, ↓reduceDIte]
        exact (Real.continuous_cos.comp
          (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul
          ((EuclideanSpace.proj (⟨j.1 - ((d : ℕ) - 1), by have := j.2; omega⟩ :
            Fin (k + 1))).continuous.comp (continuous_subtype_val.comp continuous_snd))
      · simp only [hlast, hj, ↓reduceDIte]; exact continuous_const

private lemma mem_sphere_single_zero {n : ℕ} :
    (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) ∈
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖(EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))]

/-- The basepoint oriented `d`-plane spanned by `(e_0, …, e_{d-2}, e_{d+k})` in
`ℝ^(d + k + 1)`. -/
def sphereClutchingNorthPlane (d : ℕ+) (k : ℕ) :
    finiteOrientedGrassmannian d ((d : ℕ) + k + 1) :=
  orientedFrameSpan
    (sphereClutchingHomotopyFrame d k (1, ⟨EuclideanSpace.single 0 1,
      mem_sphere_single_zero⟩)).toFullRankFrame

/-- **Explicit nullhomotopy of the stabilized sphere clutching map** in `G̃_{d, d+k+1}`. -/
def sphereClutchingStabilizedNullhomotopy (d : ℕ+) (k : ℕ) :
    ContinuousMap.Homotopy
      (ambientStabilizationMap.comp (sphereClutchingMap d k))
      (ContinuousMap.const _ (sphereClutchingNorthPlane d k)) where
  toFun tx := orientedFrameSpan (sphereClutchingHomotopyFrame d k tx).toFullRankFrame
  continuous_toFun := continuous_orientedFrameSpan.comp
    (finiteOrthonormalFrame.continuous_toFullRankFrame.comp
      (continuous_sphereClutchingHomotopyFrame d k))
  map_zero_left x := by
    simp only [ContinuousMap.comp_apply, ambientStabilizationMap_apply, sphereClutchingMap_apply,
      ← ambientInclusion_succ, ambientInclusion_orientedFrameSpan]
    congr 1; apply Subtype.ext; funext i j
    simp only [finiteOrthonormalFrame.coe_toFullRankFrame, finiteFullRankFrame.coe_ambientInclusion,
      Function.comp_apply, coe_sphereClutchingOrthonormalFrame]
    change sphereClutchingHomotopyVec d k (0, x) i j =
      Function.ExtendByZero.linearMap ℝ ℝ (Fin.castLE (Nat.le_succ _))
        (sphereClutchingVec d k x i) j
    by_cases hi : i.1 < (d : ℕ) - 1
    · simp only [sphereClutchingHomotopyVec, sphereClutchingVec_def, hi, ↓reduceDIte]
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · rw [show Fin.castLE (Nat.le_succ ((d : ℕ) + k)) = Fin.castSucc from rfl,
          Function.ExtendByZero.linearMap_castSucc_last]
        exact Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega) _
      · rw [show Fin.castLE (Nat.le_succ ((d : ℕ) + k)) = Fin.castSucc from rfl,
          Function.ExtendByZero.linearMap_apply_of_injective ℝ (Fin.castSucc_injective _)]
        let a : Fin ((d : ℕ) + k) := ⟨i.1, by omega⟩
        let b : Fin ((d : ℕ) + k + 1) := ⟨i.1, by omega⟩
        change (@Pi.single _ (fun _ ↦ ℝ) _ _ b (1 : ℝ)) j'.castSucc =
          (@Pi.single _ (fun _ ↦ ℝ) _ _ a (1 : ℝ)) j'
        by_cases hj' : j' = a
        · subst hj'
          rw [show a.castSucc = b from Fin.ext rfl, Pi.single_eq_same, Pi.single_eq_same]
        · have hne : j'.castSucc ≠ b :=
            fun h ↦ hj' (Fin.ext (by simpa [a, b] using congrArg Fin.val h))
          rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hj']
    · simp only [sphereClutchingHomotopyVec, sphereClutchingVec_def, hi, ↓reduceDIte,
        Set.Icc.coe_zero, mul_zero, Real.sin_zero, Real.cos_zero, one_mul]
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · rw [show Fin.castLE (Nat.le_succ ((d : ℕ) + k)) = Fin.castSucc from rfl,
          Function.ExtendByZero.linearMap_castSucc_last]; simp [Fin.val_last]
      · rw [show Fin.castLE (Nat.le_succ ((d : ℕ) + k)) = Fin.castSucc from rfl,
          Function.ExtendByZero.linearMap_apply_of_injective ℝ (Fin.castSucc_injective _),
          dite_eq_right (by simp [Fin.val_castSucc]; omega)]
        by_cases hj' : (d : ℕ) - 1 ≤ j'.1 <;> simp [Fin.val_castSucc, hj']
  map_one_left x := by
    simp only [ContinuousMap.const_apply, sphereClutchingNorthPlane]
    congr 1; apply Subtype.ext; funext i j
    simp only [finiteOrthonormalFrame.coe_toFullRankFrame]
    change sphereClutchingHomotopyVec d k (1, x) i j =
      sphereClutchingHomotopyVec d k
        (1, ⟨EuclideanSpace.single 0 1, mem_sphere_single_zero⟩) i j
    by_cases hi : i.1 < (d : ℕ) - 1 <;> simp [sphereClutchingHomotopyVec, hi]

/-- `ambientStabilizationMap ∘ sphereClutchingMap d k` is nullhomotopic in `G̃_{d, d+k+1}`. -/
theorem homotopic_const_ambientStabilization_sphereClutchingMap (d : ℕ+) (k : ℕ) :
    ContinuousMap.Homotopic
      (ambientStabilizationMap.comp (sphereClutchingMap d k))
      (ContinuousMap.const _ (sphereClutchingNorthPlane d k)) :=
  ⟨sphereClutchingStabilizedNullhomotopy d k⟩

/-- `ambientInclusionMap h ∘ sphereClutchingMap d k` is nullhomotopic for `m ≥ d + k + 1`. -/
theorem homotopic_const_ambientInclusion_sphereClutchingMap (d : ℕ+) (k m : ℕ)
    (hm : (d : ℕ) + k + 1 ≤ m) :
    ContinuousMap.Homotopic
      ((ambientInclusionMap (Nat.le_of_succ_le hm)).comp (sphereClutchingMap d k))
      (ContinuousMap.const _ (ambientInclusion hm (sphereClutchingNorthPlane d k))) := by
  have hcomp :
      (ambientInclusionMap (Nat.le_of_succ_le hm)).comp (sphereClutchingMap d k) =
        (ambientInclusionMap hm).comp (ambientStabilizationMap.comp (sphereClutchingMap d k)) := by
    ext x : 1
    simp only [ContinuousMap.comp_apply, ambientInclusionMap_apply, ambientStabilizationMap_apply,
      ← ambientInclusion_succ]
    exact (ambientInclusion_ambientInclusion (Nat.le_succ ((d : ℕ) + k)) hm
      (sphereClutchingMap d k x)).symm
  rw [hcomp]
  exact ((ContinuousMap.Homotopic.refl (ambientInclusionMap hm)).comp
    (homotopic_const_ambientStabilization_sphereClutchingMap d k))

/-- `toInfinite ∘ forget ∘ sphereClutchingMap d k` is nullhomotopic in `Gr_d(ℝ^∞)`. -/
theorem homotopic_const_toInfinite_forget_sphereClutchingMap (d : ℕ+) (k : ℕ) :
    ContinuousMap.Homotopic
      ((⟨finiteGrassmannian.toInfinite, finiteGrassmannian.continuous_toInfinite⟩ :
          C(finiteGrassmannian ℝ d ((d : ℕ) + k), infiniteGrassmannian ℝ d)).comp
        (forget.comp (sphereClutchingMap d k)))
      (ContinuousMap.const _
        (finiteGrassmannian.toInfinite (forget (sphereClutchingNorthPlane d k)))) := by
  let ψ : C(finiteOrientedGrassmannian d ((d : ℕ) + k + 1), infiniteGrassmannian ℝ d) :=
    (⟨finiteGrassmannian.toInfinite, finiteGrassmannian.continuous_toInfinite⟩ :
      C(finiteGrassmannian ℝ d ((d : ℕ) + k + 1), infiniteGrassmannian ℝ d)).comp forget
  have hcomp : ψ.comp (ambientStabilizationMap.comp (sphereClutchingMap d k)) =
      (⟨finiteGrassmannian.toInfinite, finiteGrassmannian.continuous_toInfinite⟩ :
        C(finiteGrassmannian ℝ d ((d : ℕ) + k), infiniteGrassmannian ℝ d)).comp
        (forget.comp (sphereClutchingMap d k)) :=
    ContinuousMap.ext fun x ↦ by simp [ψ]
  rw [← hcomp]
  exact ⟨((ContinuousMap.Homotopy.refl ψ).comp (sphereClutchingStabilizedNullhomotopy d k)).cast
    rfl (ContinuousMap.ext fun _ ↦ rfl)⟩

/-! #### Non-triviality witnesses on `sphereClutchingMap 1` -/

/-- For `d = 1`, `sphereClutchingMap 1 k : S^k → G̃_{1, k + 1}` is injective. -/
theorem sphereClutchingMap_one_injective (k : ℕ) :
    Function.Injective (sphereClutchingMap 1 k) := by
  intro x y hxy
  obtain ⟨A, hA⟩ := (orientedFrameSpan_toFullRankFrame_eq_iff
    (f := sphereClutchingOrthonormalFrame 1 k y)
    (g := sphereClutchingOrthonormalFrame 1 k x)).1 hxy.symm
  have hd1 : ((1 : ℕ+) : ℕ) = 1 := rfl
  let i0 : Fin ((1 : ℕ+) : ℕ) := ⟨0, by omega⟩
  let A' : Matrix.unitaryGroup (Fin ((1 : ℕ+) : ℕ)) ℝ :=
    Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup A
  have h00 : (A' : Matrix (Fin ((1 : ℕ+) : ℕ)) (Fin ((1 : ℕ+) : ℕ)) ℝ) i0 i0 = 1 := by
    have hdet : (A' : Matrix (Fin ((1 : ℕ+) : ℕ)) (Fin ((1 : ℕ+) : ℕ)) ℝ).det = 1 :=
      (Matrix.mem_specialUnitaryGroup_iff.1 A.2).2
    rw [Matrix.det_eq_elem_of_card_eq_one (by rw [Fintype.card_fin, hd1]) i0] at hdet; exact hdet
  have hx : sphereClutchingVec 1 k x i0 = (A' • sphereClutchingOrthonormalFrame 1 k y).1 i0 :=
    (congrFun (congrArg Subtype.val hA) i0).symm
  ext l
  have hl_lt : l.1 < ((1 : ℕ+) : ℕ) + k := by have := l.2; omega
  have hl : sphereClutchingVec 1 k x i0 ⟨l.1, hl_lt⟩ =
      (∑ i : Fin ((1 : ℕ+) : ℕ),
        (A' : Matrix (Fin ((1 : ℕ+) : ℕ)) (Fin ((1 : ℕ+) : ℕ)) ℝ) i0 i •
          (sphereClutchingOrthonormalFrame 1 k y).1 i) ⟨l.1, hl_lt⟩ := by
    have h0 := congrFun hx ⟨l.1, hl_lt⟩; rwa [finiteOrthonormalFrame.coe_smul] at h0
  have hsum : (∑ i : Fin ((1 : ℕ+) : ℕ),
      (A' : Matrix (Fin ((1 : ℕ+) : ℕ)) (Fin ((1 : ℕ+) : ℕ)) ℝ) i0 i •
        (sphereClutchingOrthonormalFrame 1 k y).1 i) ⟨l.1, hl_lt⟩ =
      (A' : Matrix (Fin ((1 : ℕ+) : ℕ)) (Fin ((1 : ℕ+) : ℕ)) ℝ) i0 i0 *
        sphereClutchingVec 1 k y i0 ⟨l.1, hl_lt⟩ := by
    rw [Finset.sum_apply, Finset.sum_eq_single i0 (fun i _ hi ↦
      absurd (Fin.ext (by have := i.2; omega)) hi) (fun h ↦ absurd (Finset.mem_univ _) h)]
    rfl
  rw [hsum, h00, one_mul] at hl
  have hi0 : ¬ i0.1 < ((1 : ℕ+) : ℕ) - 1 := by change ¬ 0 < 1 - 1; omega
  have hlj : ((1 : ℕ+) : ℕ) - 1 ≤ (⟨l.1, hl_lt⟩ : Fin (((1 : ℕ+) : ℕ) + k)).1 := by
    change 1 - 1 ≤ l.1; omega
  simp only [sphereClutchingVec_def, hi0, hlj, ↓reduceDIte] at hl
  simpa using hl

/-- Concrete non-triviality witness: `sphereClutchingMap 1 1` separates `e_0` and `-e_0`. -/
theorem sphereClutchingMap_one_one_ne :
    sphereClutchingMap 1 1
        ⟨EuclideanSpace.single 0 1, by rw [mem_sphere_zero_iff_norm]; simp⟩ ≠
      sphereClutchingMap 1 1
        (-⟨EuclideanSpace.single 0 1, by rw [mem_sphere_zero_iff_norm]; simp⟩) :=
  (sphereClutchingMap_one_injective 1).ne
    (ne_neg_of_mem_unit_sphere ℝ ⟨EuclideanSpace.single 0 1, mem_sphere_single_zero⟩)

/-! #### Orthogonal complement bundle identification with `TS^k` -/

/-- Coordinate characterization of vectors orthogonal to `sphereClutchingMap d k x`. -/
theorem mem_orthogonal_sphereClutching_iff (d : ℕ+) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (u : EuclideanSpace ℝ (Fin ((d : ℕ) + k))) :
    u ∈ (sphereClutchingMap d k x).proj.toEuclideanᗮ ↔
      (∀ j : Fin ((d : ℕ) + k), j.1 < (d : ℕ) - 1 → u j = 0) ∧
        ⟪x.1, WithLp.toLp 2 (fun l : Fin (k + 1) ↦
          u ⟨(d : ℕ) - 1 + l.1, by have := d.pos; omega⟩)⟫_ℝ = 0 := by
  have htail_eq : ∑ j : Fin ((d : ℕ) + k),
        u j * (if hj : (d : ℕ) - 1 ≤ j.1 then
          x.1 ⟨j.1 - ((d : ℕ) - 1), by omega⟩ else 0) =
      ∑ l : Fin (k + 1), x.1 l * u ⟨(d : ℕ) - 1 + l.1, by have := d.pos; omega⟩ :=
    (tail_sum_eq d k u.ofLp x.1.ofLp).trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  rw [sphereClutchingMap_apply, proj_orientedFrameSpan, finiteGrassmannian.toEuclidean_frameSpan,
    Submodule.mem_orthogonal]; constructor
  · intro hu
    have hbasis (i : Fin d) :
        ⟪(WithLp.toLp 2 (sphereClutchingVec d k x i) : EuclideanSpace ℝ (Fin ((d : ℕ) + k))),
          u⟫_ℝ = 0 :=
      hu _ (Submodule.subset_span ⟨i, by simp [finiteOrthonormalFrame.coe_toFullRankFrame]⟩)
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have hi := hbasis ⟨j.1, by omega⟩
      simp only [sphereClutchingVec_def, hj, ↓reduceDIte,
        PiLp.inner_apply, Real.inner_apply] at hi
      rw [Finset.sum_eq_single j (fun j' _ hne ↦ by simp [Pi.single_eq_of_ne hne])
        (fun h ↦ absurd (Finset.mem_univ j) h)] at hi
      simpa using hi
    · have hlast := hbasis ⟨(d : ℕ) - 1, by have := d.pos; omega⟩
      simp only [sphereClutchingVec_def, lt_irrefl, ↓reduceDIte, PiLp.inner_apply,
        Real.inner_apply] at hlast ⊢
      rw [← htail_eq]; simpa [mul_comm] using hlast
  · rintro ⟨hhead, htail⟩ v hv
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hv
    rintro _ ⟨i, rfl⟩
    simp only [finiteOrthonormalFrame.coe_toFullRankFrame, coe_sphereClutchingOrthonormalFrame]
    by_cases hi : i.1 < (d : ℕ) - 1
    · simp only [sphereClutchingVec_def, hi, ↓reduceDIte, PiLp.inner_apply, Real.inner_apply]
      rw [Finset.sum_eq_single (⟨i.1, by omega⟩ : Fin ((d : ℕ) + k))
        (fun j _ hne ↦ by simp [Pi.single_eq_of_ne hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [hhead ⟨i.1, by omega⟩ hi]
    · simp only [sphereClutchingVec_def, hi, ↓reduceDIte, PiLp.inner_apply,
        Real.inner_apply] at htail ⊢
      simpa [mul_comm] using htail_eq.trans htail

private lemma sphereClutchingOrthogonal_head_tail (d : ℕ+) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (u : ((sphereClutchingMap d k : _ → _) *ᵖ
      (TautologicalOrthogonal d ((d : ℕ) + k))) x) :
    (∀ j : Fin ((d : ℕ) + k), j.1 < (d : ℕ) - 1 → u.1 j = 0) ∧
      ⟪x.1, WithLp.toLp 2 (fun l : Fin (k + 1) ↦
        u.1 ⟨(d : ℕ) - 1 + l.1, by have := d.pos; omega⟩)⟫_ℝ = 0 :=
  (mem_orthogonal_sphereClutching_iff d k x u.1).1 <|
    (finiteGrassmannian.range_one_sub_starProjection_toEuclidean
      (sphereClutchingMap d k x).proj) ▸ u.2

/-- Fibrewise linear isometry equivalence identifying
`((sphereClutchingMap d k) *ᵖ TautologicalOrthogonal) x` with `(ℝ ∙ x.1)ᗮ`. -/
def sphereClutchingOrthogonalFiberEquiv (d : ℕ+) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    ((sphereClutchingMap d k : _ → _) *ᵖ
        (TautologicalOrthogonal d ((d : ℕ) + k))) x ≃ₗᵢ[ℝ]
      (Submodule.span ℝ {(x : EuclideanSpace ℝ (Fin (k + 1)))})ᗮ :=
  let e : ((sphereClutchingMap d k : _ → _) *ᵖ
      (TautologicalOrthogonal d ((d : ℕ) + k))) x ≃ₗ[ℝ]
      (Submodule.span ℝ {(x : EuclideanSpace ℝ (Fin (k + 1)))})ᗮ :=
    { toFun := fun u ↦ ⟨WithLp.toLp 2 (fun l : Fin (k + 1) ↦
          u.1 ⟨(d : ℕ) - 1 + l.1, by have := d.pos; omega⟩),
        Submodule.mem_orthogonal_singleton_iff_inner_right.2
          (sphereClutchingOrthogonal_head_tail d k x u).2⟩
      invFun := fun w ↦ ⟨WithLp.toLp 2 (fun j : Fin ((d : ℕ) + k) ↦
          if hj : (d : ℕ) - 1 ≤ j.1 then w.1 ⟨j.1 - ((d : ℕ) - 1), by omega⟩ else 0), by
        change _ ∈ (1 - (sphereClutchingMap d k x).proj.toEuclidean.starProjection).range
        rw [finiteGrassmannian.range_one_sub_starProjection_toEuclidean,
          mem_orthogonal_sphereClutching_iff]
        refine ⟨fun j hj ↦ by simp [show ¬ (d : ℕ) - 1 ≤ j.1 by omega], ?_⟩
        convert Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2 using 2; ext l; simp⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext l; rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext l; rfl)
      left_inv := fun u ↦ Subtype.ext <| by
        ext j; dsimp only [WithLp.ofLp_toLp]
        by_cases hj : (d : ℕ) - 1 ≤ j.1
        · simp only [hj, ↓reduceDIte]
          exact congrArg u.1 (Fin.ext (by dsimp only; exact Nat.add_sub_cancel' hj))
        · simp only [hj, ↓reduceDIte]
          exact ((sphereClutchingOrthogonal_head_tail d k x u).1 j (Nat.lt_of_not_ge hj)).symm
      right_inv := fun w ↦ Subtype.ext <| by ext l; simp }
  ⟨e, fun u ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖(e u : EuclideanSpace ℝ (Fin (k + 1)))‖ ^ 2 = ‖u.1‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; symm
    exact sum_tail_image d k _ fun j hj ↦ by
      simp [(sphereClutchingOrthogonal_head_tail d k x u).1 j hj]⟩

@[simp] theorem coe_sphereClutchingOrthogonalFiberEquiv_apply (d : ℕ+) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (u : ((sphereClutchingMap d k : _ → _) *ᵖ (TautologicalOrthogonal d ((d : ℕ) + k))) x)
    (l : Fin (k + 1)) :
    (sphereClutchingOrthogonalFiberEquiv d k x u : EuclideanSpace ℝ (Fin (k + 1))) l =
      u.1 ⟨(d : ℕ) - 1 + l.1, by have := d.pos; omega⟩ := by rfl

@[simp] theorem coe_sphereClutchingOrthogonalFiberEquiv_symm_apply (d : ℕ+) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (w : (Submodule.span ℝ {(x : EuclideanSpace ℝ (Fin (k + 1)))})ᗮ)
    (j : Fin ((d : ℕ) + k)) :
    ((sphereClutchingOrthogonalFiberEquiv d k x).symm w).1 j =
      if hj : (d : ℕ) - 1 ≤ j.1 then w.1 ⟨j.1 - ((d : ℕ) - 1), by omega⟩ else 0 := by rfl

/-- **Global identification of `σ^* τ_{d, d+k}^⊥` with `TS^k`**. -/
def sphereClutchingOrthogonalHomeomorph (d : ℕ+) (k : ℕ) :
    TotalSpace (Fin ((d : ℕ) + k - (d : ℕ)) → ℝ)
        ((sphereClutchingMap d k : _ → _) *ᵖ (TautologicalOrthogonal d ((d : ℕ) + k))) ≃ₜ
      {p : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × EuclideanSpace ℝ (Fin (k + 1)) //
        ⟪p.1.1, p.2⟫_ℝ = 0} where
  toFun v := ⟨(v.proj,
      (sphereClutchingOrthogonalFiberEquiv d k v.proj v.2 : EuclideanSpace ℝ (Fin (k + 1)))),
    Submodule.mem_orthogonal_singleton_iff_inner_right.1
      (sphereClutchingOrthogonalFiberEquiv d k v.proj v.2).2⟩
  invFun p := TotalSpace.mk' (Fin ((d : ℕ) + k - (d : ℕ)) → ℝ) p.1.1
    ((sphereClutchingOrthogonalFiberEquiv d k p.1.1).symm
      ⟨p.1.2, Submodule.mem_orthogonal_singleton_iff_inner_right.2 p.2⟩)
  left_inv v := TotalSpace.ext rfl (heq_of_eq <|
    (sphereClutchingOrthogonalFiberEquiv d k v.proj).symm_apply_apply v.2)
  right_inv p := Subtype.ext (Prod.ext rfl <|
    congrArg Subtype.val ((sphereClutchingOrthogonalFiberEquiv d k p.1.1).apply_symm_apply _))
  continuous_toFun := by
    have hemb : Continuous (fun v : TotalSpace (Fin ((d : ℕ) + k - (d : ℕ)) → ℝ)
        ((sphereClutchingMap d k : _ → _) *ᵖ (TautologicalOrthogonal d ((d : ℕ) + k))) ↦
        (v.proj, v.2.1)) :=
      (isEmbedding_pullback_range (sphereClutchingMap d k)
        (Fin ((d : ℕ) + k - (d : ℕ)) → ℝ)
        (fun V ↦ 1 - V.toEuclidean.starProjection)).continuous
    refine Continuous.subtype_mk ((continuous_fst.comp hemb).prodMk ?_) _
    exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦
      (EuclideanSpace.proj (⟨(d : ℕ) - 1 + l.1, by have := d.pos; omega⟩ :
        Fin ((d : ℕ) + k))).continuous.comp (continuous_snd.comp hemb))).congr
      fun _ ↦ PiLp.ext fun _ ↦ (coe_sphereClutchingOrthogonalFiberEquiv_apply d k _ _ _).symm
  continuous_invFun := by
    have hcoord (j : Fin ((d : ℕ) + k)) : Continuous fun p :
        {p : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × EuclideanSpace ℝ (Fin (k + 1)) //
          ⟪p.1.1, p.2⟫_ℝ = 0} ↦
        if hj : (d : ℕ) - 1 ≤ j.1 then
          p.1.2 ⟨j.1 - ((d : ℕ) - 1), by omega⟩
        else (0 : ℝ) := by
      by_cases hj : (d : ℕ) - 1 ≤ j.1
      · simp only [hj, ↓reduceDIte]
        exact (EuclideanSpace.proj (⟨j.1 - ((d : ℕ) - 1), by have := j.2; omega⟩ :
          Fin (k + 1))).continuous.comp (continuous_snd.comp continuous_subtype_val)
      · simp only [hj, ↓reduceDIte]; exact continuous_const
    exact (isEmbedding_pullback_range (sphereClutchingMap d k)
        (Fin ((d : ℕ) + k - (d : ℕ)) → ℝ)
        (fun V ↦ 1 - V.toEuclidean.starProjection)).continuous_iff.2 <|
      (continuous_fst.comp continuous_subtype_val).prodMk <|
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi hcoord)).congr fun p ↦ PiLp.ext fun j ↦
          (coe_sphereClutchingOrthogonalFiberEquiv_symm_apply d k p.1.1
            ⟨p.1.2, Submodule.mem_orthogonal_singleton_iff_inner_right.2 p.2⟩ j).symm

@[simp] theorem sphereClutchingOrthogonalHomeomorph_apply (d : ℕ+) (k : ℕ)
    (v : TotalSpace (Fin ((d : ℕ) + k - (d : ℕ)) → ℝ)
      ((sphereClutchingMap d k : _ → _) *ᵖ (TautologicalOrthogonal d ((d : ℕ) + k)))) :
    (sphereClutchingOrthogonalHomeomorph d k v).1 = (v.proj,
      (sphereClutchingOrthogonalFiberEquiv d k v.proj v.2 :
        EuclideanSpace ℝ (Fin (k + 1)))) := by rfl

@[simp] theorem sphereClutchingOrthogonalHomeomorph_symm_apply (d : ℕ+) (k : ℕ)
    (p : {p : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × EuclideanSpace ℝ (Fin (k + 1)) //
      ⟪p.1.1, p.2⟫_ℝ = 0}) :
    (sphereClutchingOrthogonalHomeomorph d k).symm p =
      TotalSpace.mk' (Fin ((d : ℕ) + k - (d : ℕ)) → ℝ) p.1.1
        ((sphereClutchingOrthogonalFiberEquiv d k p.1.1).symm
          ⟨p.1.2, Submodule.mem_orthogonal_singleton_iff_inner_right.2 p.2⟩) := by rfl

/-- `sphereClutchingOrthogonalHomeomorph d k` preserves fibre norms. -/
theorem sphereClutchingOrthogonalHomeomorph_norm (d : ℕ+) (k : ℕ)
    (v : TotalSpace (Fin ((d : ℕ) + k - (d : ℕ)) → ℝ)
      ((sphereClutchingMap d k : _ → _) *ᵖ (TautologicalOrthogonal d ((d : ℕ) + k)))) :
    ‖(sphereClutchingOrthogonalHomeomorph d k v).1.2‖ = ‖v.2‖ := by
  rw [sphereClutchingOrthogonalHomeomorph_apply]
  exact (sphereClutchingOrthogonalFiberEquiv d k v.proj).norm_map v.2

attribute [local instance] finrank_euclideanSpace_fin_succ_fact in
/-- Fibrewise continuous linear equivalence identifying
`((sphereClutchingMap d k) *ᵖ TautologicalOrthogonal d (d + k)) x` with
`TangentSpace (𝓡 k) x`. -/
def sphereClutchingOrthogonalTangentEquiv (d : ℕ+) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    ((sphereClutchingMap d k : _ → _) *ᵖ (TautologicalOrthogonal d ((d : ℕ) + k))) x ≃L[ℝ]
      TangentSpace (𝓡 k) x :=
  (sphereClutchingOrthogonalFiberEquiv d k x).toContinuousLinearEquiv.trans
    (sphereTangentEquiv x).symm.toContinuousLinearEquiv

attribute [local instance] finrank_euclideanSpace_fin_succ_fact in
theorem coe_sphereClutchingOrthogonalTangentEquiv_apply (d : ℕ+) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (u : ((sphereClutchingMap d k : _ → _) *ᵖ (TautologicalOrthogonal d ((d : ℕ) + k))) x) :
    (sphereTangentEquiv x (sphereClutchingOrthogonalTangentEquiv d k x u) :
        EuclideanSpace ℝ (Fin (k + 1))) =
      (sphereClutchingOrthogonalFiberEquiv d k x u : EuclideanSpace ℝ (Fin (k + 1))) := by
  dsimp only [sphereClutchingOrthogonalTangentEquiv]
  change (sphereTangentEquiv x ((sphereTangentEquiv x).symm
    (sphereClutchingOrthogonalFiberEquiv d k x u)) : EuclideanSpace ℝ (Fin (k + 1))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]

attribute [local instance] finrank_euclideanSpace_fin_succ_fact in
/-- The inverse total-space bundle map `TangentBundle (𝓡 k) S^k → σ^* τ_{d, d+k}^⊥` is
continuous. -/
theorem continuous_sphereClutchingOrthogonalTangentEquiv_symm (d : ℕ+) (k : ℕ) :
    Continuous fun v : TotalSpace (EuclideanSpace ℝ (Fin k))
        (TangentSpace (𝓡 k) : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → Type) ↦
      TotalSpace.mk' (Fin ((d : ℕ) + k - (d : ℕ)) → ℝ) v.proj
        ((sphereClutchingOrthogonalTangentEquiv d k v.proj).symm v.2) := by
  let E := EuclideanSpace ℝ (Fin (k + 1))
  have htm := (contMDiff_coe_sphere (E := E) (n := k) (m := 1)).continuous_tangentMap le_rfl
  have hproj : Continuous fun v : TotalSpace (EuclideanSpace ℝ (Fin k))
      (TangentSpace (𝓡 k) : sphere (0 : E) 1 → Type) ↦ v.proj :=
    FiberBundle.continuous_proj _ _
  have hsnd_cont : Continuous fun v : TotalSpace (EuclideanSpace ℝ (Fin k))
      (TangentSpace (𝓡 k) : sphere (0 : E) 1 → Type) ↦
      ((tangentMap (𝓡 k) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) v).2 : E) :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).continuous.comp htm)
  have horth (v : TotalSpace (EuclideanSpace ℝ (Fin k))
      (TangentSpace (𝓡 k) : sphere (0 : E) 1 → Type)) :
      ⟪v.proj.1,
        ((tangentMap (𝓡 k) 𝓘(ℝ, E)
          ((↑) : sphere (0 : E) 1 → E) v).2 : E)⟫_ℝ = 0 := by
    have h : ((tangentMap (𝓡 k) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) v).2 : E) =
        (sphereTangentEquiv v.proj v.2 : E) := (coe_sphereTangentEquiv_apply v.proj v.2).symm
    rw [h]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (sphereTangentEquiv v.proj v.2).2
  refine ((sphereClutchingOrthogonalHomeomorph d k).symm.continuous.comp
    (Continuous.subtype_mk (hproj.prodMk hsnd_cont) horth)).congr fun v ↦
      TotalSpace.ext rfl (heq_of_eq <|
        congrArg (sphereClutchingOrthogonalFiberEquiv d k v.proj).symm (Subtype.ext <| by
          change ((tangentMap (𝓡 k) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) v).2 : E) =
            (sphereTangentEquiv v.proj v.2 : E)
          exact (coe_sphereTangentEquiv_apply v.proj v.2).symm))

attribute [local instance] finrank_euclideanSpace_fin_succ_fact in
/-- The forward total-space bundle map `σ^* τ_{d, d+k}^⊥ → TangentBundle (𝓡 k) S^k` is
continuous. -/
theorem continuous_sphereClutchingOrthogonalTangentEquiv (d : ℕ+) (k : ℕ) :
    Continuous fun v : TotalSpace (Fin ((d : ℕ) + k - (d : ℕ)) → ℝ)
        ((sphereClutchingMap d k : _ → _) *ᵖ (TautologicalOrthogonal d ((d : ℕ) + k))) ↦
      TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) v.proj
        (sphereClutchingOrthogonalTangentEquiv d k v.proj v.2) := by
  let E := EuclideanSpace ℝ (Fin (k + 1))
  let F := EuclideanSpace ℝ (Fin k)
  let M := sphere (0 : E) 1
  let chartCoord (x₀ : M) : E → F := fun y ↦
    (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) k
      (ne_zero_of_mem_unit_sphere (-x₀))).repr (stereoToFun (-x₀ : E) y)
  have hmemg (x₀ v : M) (hv : v ∈ (chartAt F x₀).source) :
      (v : E) ∈ {y : E | innerSL ℝ (-x₀ : E) y ≠ 1} := fun h1 ↦ by
    rw [chartAt_sphere, stereographic'_source] at hv
    refine hv (Subtype.ext <| (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ)
      (norm_eq_of_mem_sphere v) (norm_eq_of_mem_sphere (-x₀))).1 ?_)
    have h1' : ⟪(-x₀ : E), (v : E)⟫_ℝ = 1 := by simpa [innerSL_apply_apply] using h1
    rwa [real_inner_comm]
  have hdiff (x₀ : M) :
      ContDiffOn ℝ 1 (chartCoord x₀) {y : E | innerSL ℝ (-x₀ : E) y ≠ 1} :=
    ((OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) k
      (ne_zero_of_mem_unit_sphere (-x₀))).repr.toContinuousLinearEquiv.contDiff).comp_contDiffOn
      (contDiffOn_stereoToFun (v := (-x₀ : E)))
  rw [continuous_iff_continuousAt]; intro v₀
  let x₀ := v₀.proj; let e := trivializationAt F (TangentSpace (𝓡 k)) x₀
  have hv₀_mem : v₀.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hproj_cont : Continuous fun v : TotalSpace (Fin ((d : ℕ) + k - (d : ℕ)) → ℝ)
      ((sphereClutchingMap d k : _ → _) *ᵖ
        (TautologicalOrthogonal d ((d : ℕ) + k))) ↦ v.proj :=
    continuous_fst.comp
      (continuous_subtype_val.comp (sphereClutchingOrthogonalHomeomorph d k).continuous)
  have hloc : (fun v ↦ TotalSpace.mk' F v.proj
      (sphereClutchingOrthogonalTangentEquiv d k v.proj v.2)) =ᶠ[𝓝 v₀]
      fun v ↦ e.toOpenPartialHomeomorph.symm
        (v.proj, fderiv ℝ (chartCoord x₀) (v.proj : E)
          (sphereClutchingOrthogonalHomeomorph d k v).1.2) := by
    filter_upwards [e.open_baseSet.preimage hproj_cont |>.mem_nhds hv₀_mem] with v hv
    have hv_base : v.proj ∈ e.baseSet := hv
    have hv' : v.proj ∈ (chartAt F x₀).source := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using hv_base
    let w : TangentSpace (𝓡 k) v.proj := sphereClutchingOrthogonalTangentEquiv d k v.proj v.2
    have htriv : (e (TotalSpace.mk' F v.proj w)).2 =
        (mfderiv (𝓡 k) 𝓘(ℝ, F) (chartAt F x₀) v.proj :
          TangentSpace (𝓡 k) v.proj →L[ℝ] F) w := by
      dsimp only [e]; rw [TangentBundle.trivializationAt_apply]
      exact congrArg (fun L : TangentSpace (𝓡 k) v.proj →L[ℝ] F ↦ L w)
        (mfderiv_chartAt_eq_tangentCoordChange (I := 𝓡 k) hv').symm
    have hg_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (chartCoord x₀) (v.proj : E) :=
      ((hdiff x₀).contMDiffOn.mdifferentiableOn one_ne_zero _
        (hmemg x₀ v.proj hv')).mdifferentiableAt
        ((isOpen_ne_fun (innerSL ℝ _).continuous continuous_const).mem_nhds
          (hmemg x₀ v.proj hv'))
    have hEqOn :
        EqOn (chartAt F x₀) (chartCoord x₀ ∘ ((↑) : M → E)) (chartAt F x₀).source :=
      fun y _ ↦ by change (chartAt F x₀) y = chartCoord x₀ y; rw [chartAt_sphere]; rfl
    have hmf : (mfderiv (𝓡 k) 𝓘(ℝ, F) (chartAt F x₀) v.proj :
          TangentSpace (𝓡 k) v.proj →L[ℝ] F) =
        (mfderiv (𝓡 k) 𝓘(ℝ, F) (chartCoord x₀ ∘ ((↑) : M → E)) v.proj :
          TangentSpace (𝓡 k) v.proj →L[ℝ] F) :=
      Filter.EventuallyEq.mfderiv_eq
        (hEqOn.eventuallyEq_of_mem ((chartAt F x₀).open_source.mem_nhds hv'))
    have hcomp_mf : (mfderiv (𝓡 k) 𝓘(ℝ, F) (chartCoord x₀ ∘ ((↑) : M → E)) v.proj :
        TangentSpace (𝓡 k) v.proj →L[ℝ] F) =
        (fderiv ℝ (chartCoord x₀) (v.proj : E)).comp
          (mfderiv (𝓡 k) 𝓘(ℝ, E) ((↑) : M → E) v.proj :
            TangentSpace (𝓡 k) v.proj →L[ℝ] E) := by
      rw [mfderiv_comp v.proj hg_md
        ((contMDiff_coe_sphere (m := 1) v.proj).mdifferentiableAt one_ne_zero), mfderiv_eq_fderiv]
      rfl
    have htan : (mfderiv (𝓡 k) 𝓘(ℝ, E) ((↑) : M → E) v.proj w : E) =
        (sphereClutchingOrthogonalHomeomorph d k v).1.2 := by
      rw [sphereClutchingOrthogonalHomeomorph_apply]
      exact (coe_sphereTangentEquiv_apply v.proj w).symm.trans
        (coe_sphereClutchingOrthogonalTangentEquiv_apply d k v.proj v.2)
    have hcoord : (e (TotalSpace.mk' F v.proj w)).2 =
        fderiv ℝ (chartCoord x₀) (v.proj : E)
          (sphereClutchingOrthogonalHomeomorph d k v).1.2 := by
      rw [htriv, hmf, hcomp_mf]; exact congrArg (fderiv ℝ (chartCoord x₀) (v.proj : E)) htan
    have hmem_src : TotalSpace.mk' F v.proj w ∈ e.source := e.mem_source.2 hv_base
    change TotalSpace.mk' F v.proj w = _
    conv_lhs => rw [← e.toOpenPartialHomeomorph.left_inv hmem_src]
    congr 1; exact Prod.ext (e.coe_fst hmem_src) hcoord
  refine ContinuousAt.congr ?_ hloc.symm
  have hfderiv : ContinuousOn (fun y : E ↦ fderiv ℝ (chartCoord x₀) y)
      {y : E | innerSL ℝ (-x₀ : E) y ≠ 1} :=
    ((hdiff x₀).continuousOn_fderivWithin (isOpen_ne_fun (innerSL ℝ _).continuous
      continuous_const).uniqueDiffOn le_rfl).congr fun y hy ↦
      (fderivWithin_of_isOpen (isOpen_ne_fun (innerSL ℝ _).continuous continuous_const) hy).symm
  let pairFn := fun v : TotalSpace (Fin ((d : ℕ) + k - (d : ℕ)) → ℝ)
      ((sphereClutchingMap d k : _ → _) *ᵖ (TautologicalOrthogonal d ((d : ℕ) + k))) ↦
    (v.proj, fderiv ℝ (chartCoord x₀) (v.proj : E)
      (sphereClutchingOrthogonalHomeomorph d k v).1.2)
  have hpair : ContinuousAt pairFn v₀ :=
    hproj_cont.continuousAt.prodMk <|
      ((hfderiv.comp (s := e.baseSet ×ˢ (univ : Set E))
        (continuous_subtype_val.comp continuous_fst).continuousOn
        fun p hp ↦ hmemg x₀ p.1 (by
          simpa [e, TangentBundle.trivializationAt_baseSet] using hp.1)).clm_apply
        continuous_snd.continuousOn).continuousAt
        ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hv₀_mem, trivial⟩) |>.comp
        (hproj_cont.prodMk (continuous_snd.comp (continuous_subtype_val.comp
          (sphereClutchingOrthogonalHomeomorph d k).continuous))).continuousAt
  exact ContinuousAt.comp (f := pairFn) (x := v₀)
    (e.toOpenPartialHomeomorph.continuousOn_symm.continuousAt
      (e.open_target.mem_nhds (e.mk_mem_target.2 hv₀_mem))) hpair

attribute [local instance] finrank_euclideanSpace_fin_succ_fact in
/-- **Euler number of `σ^* τ_{d, d+m+1}^⊥` on even spheres**: when `Even (m + 1)`, for every
bundle orientation `oξ` of `σ^* τ_{d, d+m+1}^⊥` and every homological orientation `oS` of
`S^{m+1}`, `|⟨e(σ^* τ_{d, d+m+1}^⊥), [S^{m+1}]⟩| = 2`. -/
theorem abs_evalFundamentalClass_eulerClass_sphereClutchingOrthogonal (d : ℕ+) (m : ℕ)
    (hm : Even (m + 1))
    (oξ : VectorBundleOrientation (Fin ((d : ℕ) + (m + 1) - (d : ℕ)) → ℝ)
      ((sphereClutchingMap d (m + 1) : _ → _) *ᵖ
        (TautologicalOrthogonal d ((d : ℕ) + (m + 1)))) (Fin (m + 1)))
    (oS : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
      (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) :
    |(oS.evalFundamentalClass finrank_euclideanSpace_fin (ModuleCat.of ℤ (ULift.{0} ℤ))
      (ContinuousMap.id _) (oξ.eulerClass (by simp))).down| = 2 := by
  let E := EuclideanSpace ℝ (Fin (m + 2))
  let F := EuclideanSpace ℝ (Fin (m + 1))
  let F' := Fin ((d : ℕ) + (m + 1) - (d : ℕ)) → ℝ
  have hF : finrank ℝ F = m + 1 := finrank_euclideanSpace_fin
  have hF' : finrank ℝ F' = m + 1 := by simp [F']
  have : ConnectedSpace (sphere (0 : E) 1) := connectedSpace_euclideanSphere (by omega)
  let oE : _root_.Orientation ℝ E (Fin (m + 2)) :=
    (EuclideanSpace.basisFun (Fin (m + 2)) ℝ).toBasis.orientation
  let oM : Manifold.Orientation (𝓡 (m + 1)) (sphere (0 : E) 1) (Fin (m + 1)) :=
    oE.sphereOrientation
  let φ := sphereClutchingOrthogonalTangentEquiv d (m + 1)
  have hφ := continuous_sphereClutchingOrthogonalTangentEquiv d (m + 1)
  let oξ₀ := oM.toVectorBundleOrientation.comapEquiv hF hF' hφ
  have ho₀ (x : sphere (0 : E) 1) :
      _root_.Orientation.map (Fin (m + 1)) (φ x).toLinearEquiv (oξ₀ x) =
        oM.toVectorBundleOrientation x := by
    rw [VectorBundleOrientation.comapEquiv_apply, ← _root_.Orientation.map_trans,
      show (φ x).symm.toLinearEquiv.trans (φ x).toLinearEquiv =
        LinearEquiv.refl ℝ (TangentSpace (𝓡 (m + 1)) x) from LinearEquiv.symm_trans_self _,
      _root_.Orientation.map_refl, Equiv.refl_apply]
  have heul₀ : oξ₀.eulerClass hF' = oM.toVectorBundleOrientation.eulerClass hF :=
    VectorBundleOrientation.eulerClass_eq_of_fiberwise_of_finrank_eq
      oξ₀ hF' oM.toVectorBundleOrientation hF hφ ho₀
  have heul : oξ.eulerClass hF' = oM.toVectorBundleOrientation.eulerClass hF ∨
      oξ.eulerClass hF' = -oM.toVectorBundleOrientation.eulerClass hF := by
    rcases oξ.eq_or_eq_neg (by simp [F'] : Fintype.card (Fin (m + 1)) = finrank ℝ F') oξ₀ with
      rfl | rfl
    · exact .inl heul₀
    · rw [VectorBundleOrientation.eulerClass_neg]; exact .inr (congrArg Neg.neg heul₀)
  have hval0 : ((oM.toHomologicalOrientation hF).evalFundamentalClass hF
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id _)
      (oM.toVectorBundleOrientation.eulerClass hF)).down = 2 := by
    rw [evalFundamentalClass_eulerClass_sphere_tangent m oM, hm.neg_one_pow]; norm_num
  rcases HomologicalOrientation.eq_or_eq_neg hF (oM.toHomologicalOrientation hF) oS with
    rfl | rfl <;>
    rcases heul with he | he <;>
    simp [he, HomologicalOrientation.evalFundamentalClass_neg, map_neg, ULift.neg_down, hval0]

end ClutchingMap

end PaperLib.Topology.Grassmannian

end

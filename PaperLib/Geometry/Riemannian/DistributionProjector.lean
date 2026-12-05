module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.VectorBundle.FiniteDimensional
public import TauCeti.Geometry.Manifold.Distribution

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.ContMDiff.LeftInverse
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Subbundle

/-!
# Complementary and Orthogonal Distribution Projectors

Smooth oblique complementary projectors and Riemannian orthogonal projectors on tangent bundles
of smooth finite-dimensional manifolds.

## Main definitions

* `PaperLib.Riemannian.complementaryProjLeft`,
  `PaperLib.Riemannian.complementaryProjRight`: fibrewise projectors onto complementary
  tangent distributions `D` and `F`.
* `PaperLib.Riemannian.frameProjectionCoords`: coordinate functionals of the projection
  onto `F` in a smooth local frame of `F`.
* `PaperLib.Riemannian.orthogonalProj`,
  `PaperLib.Riemannian.orthogonalComplementProj`: fibrewise Riemannian orthogonal
  projectors onto `D` and `Dᗮ`.

## Main results

* `PaperLib.Riemannian.contMDiff_complementaryProjLeft`,
  `PaperLib.Riemannian.contMDiff_complementaryProjRight`,
  `PaperLib.Riemannian.contMDiffOn_frameProjectionCoords`: smoothness of complementary
  projectors and frame coordinates.
* `PaperLib.Riemannian.contMDiff_orthogonalProj`,
  `PaperLib.Riemannian.contMDiff_orthogonalComplementProj`,
  `PaperLib.Riemannian.isContMDiffDistribution_orthogonal`: smoothness of Riemannian
  orthogonal projectors and of `Dᗮ`.

## References

* A. D. Lewis, *Affine connections and distributions with applications to nonholonomic mechanics*,
  Reports on Mathematical Physics **42** (1998), no. 1–2, 135–164.
* F. Bullo and A. D. Lewis, *Geometric Control of Mechanical Systems*, Springer, 2005, Chapter 4.
-/

public section

open Bundle Filter Function InnerProductSpace Module Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace PaperLib.Riemannian

section ComplementaryProjector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {D F : (x : M) → Submodule ℝ (TangentSpace I x)} (hCompl : ∀ x, IsCompl (D x) (F x))

/-- Pointwise continuous linear projection onto `D x` along a complementary subspace `F x`. -/
@[expose] def complementaryProjLeft (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let p := (D x).projection (F x) (hCompl x)
  ⟨p, p.continuous_of_finiteDimensional⟩

/-- Pointwise continuous linear projection onto `F x` along a complementary subspace `D x`. -/
@[expose] def complementaryProjRight (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let p := (F x).projection (D x) (hCompl x).symm
  ⟨p, p.continuous_of_finiteDimensional⟩

theorem complementaryProjLeft_apply (x : M) (v : TangentSpace I x) :
    complementaryProjLeft hCompl x v = (D x).projection (F x) (hCompl x) v := rfl

theorem complementaryProjRight_apply (x : M) (v : TangentSpace I x) :
    complementaryProjRight hCompl x v = (F x).projection (D x) (hCompl x).symm v := rfl

theorem complementaryProjRight_eq_complementaryProjLeft_symm :
    complementaryProjRight hCompl = complementaryProjLeft (fun x ↦ (hCompl x).symm) := rfl

theorem complementaryProjRight_eq_sub (x : M) (v : TangentSpace I x) :
    complementaryProjRight hCompl x v = v - complementaryProjLeft hCompl x v :=
  Submodule.projection_eq_self_sub_projection (hCompl x) v

@[simp] theorem complementaryProjLeft_add_right (x : M) (v : TangentSpace I x) :
    complementaryProjLeft hCompl x v + complementaryProjRight hCompl x v = v :=
  Submodule.projection_add_projection_eq_self (hCompl x) v

@[simp] theorem complementaryProjLeft_mem (x : M) (v : TangentSpace I x) :
    complementaryProjLeft hCompl x v ∈ D x := Submodule.projection_apply_mem (hCompl x) v

@[simp] theorem complementaryProjRight_mem (x : M) (v : TangentSpace I x) :
    complementaryProjRight hCompl x v ∈ F x := Submodule.projection_apply_mem (hCompl x).symm v

@[simp] theorem complementaryProjLeft_eq_self_iff (x : M) (v : TangentSpace I x) :
    complementaryProjLeft hCompl x v = v ↔ v ∈ D x := Submodule.projection_eq_self_iff (hCompl x) v

@[simp] theorem complementaryProjRight_eq_zero_iff (x : M) (v : TangentSpace I x) :
    complementaryProjRight hCompl x v = 0 ↔ v ∈ D x :=
  Submodule.projection_apply_eq_zero_iff (hCompl x).symm

@[simp] theorem complementaryProjRight_eq_self_iff (x : M) (v : TangentSpace I x) :
    complementaryProjRight hCompl x v = v ↔ v ∈ F x :=
  Submodule.projection_eq_self_iff (hCompl x).symm v

@[simp] theorem complementaryProjLeft_eq_zero_iff (x : M) (v : TangentSpace I x) :
    complementaryProjLeft hCompl x v = 0 ↔ v ∈ F x :=
  Submodule.projection_apply_eq_zero_iff (hCompl x)

@[simp] theorem complementaryProjRight_apply_right (x : M) (v : TangentSpace I x) :
    complementaryProjRight hCompl x (complementaryProjRight hCompl x v) =
      complementaryProjRight hCompl x v :=
  (complementaryProjRight_eq_self_iff hCompl x _).mpr (complementaryProjRight_mem hCompl x v)

theorem complementaryProjLeft_idempotent (x : M) :
    (complementaryProjLeft hCompl x).comp (complementaryProjLeft hCompl x) =
      complementaryProjLeft hCompl x :=
  ContinuousLinearMap.ext fun v ↦
    (complementaryProjLeft_eq_self_iff hCompl x _).mpr (complementaryProjLeft_mem hCompl x v)

theorem complementaryProjRight_idempotent (x : M) :
    (complementaryProjRight hCompl x).comp (complementaryProjRight hCompl x) =
      complementaryProjRight hCompl x :=
  ContinuousLinearMap.ext (complementaryProjRight_apply_right hCompl x)

@[simp] theorem complementaryProjLeft_comp_right (x : M) :
    (complementaryProjLeft hCompl x).comp (complementaryProjRight hCompl x) = 0 :=
  ContinuousLinearMap.ext fun v ↦
    (complementaryProjLeft_eq_zero_iff hCompl x _).mpr (complementaryProjRight_mem hCompl x v)

@[simp] theorem complementaryProjRight_comp_left (x : M) :
    (complementaryProjRight hCompl x).comp (complementaryProjLeft hCompl x) = 0 :=
  ContinuousLinearMap.ext fun v ↦
    (complementaryProjRight_eq_zero_iff hCompl x _).mpr (complementaryProjLeft_mem hCompl x v)

@[simp] theorem ker_complementaryProjLeft (x : M) :
    (complementaryProjLeft hCompl x).ker = F x := Submodule.ker_projection (hCompl x)

@[simp] theorem range_complementaryProjLeft (x : M) :
    (complementaryProjLeft hCompl x).range = D x := Submodule.range_projection (hCompl x)

@[simp] theorem ker_complementaryProjRight (x : M) :
    (complementaryProjRight hCompl x).ker = D x := Submodule.ker_projection (hCompl x).symm

@[simp] theorem range_complementaryProjRight (x : M) :
    (complementaryProjRight hCompl x).range = F x := Submodule.range_projection (hCompl x).symm

theorem eq_complementaryProj_of_add_eq {x : M} {v vD vF : TangentSpace I x}
    (hvD : vD ∈ D x) (hvF : vF ∈ F x) (hadd : vD + vF = v) :
    vD = complementaryProjLeft hCompl x v ∧ vF = complementaryProjRight hCompl x v := by
  subst hadd
  exact ⟨by rw [map_add, (complementaryProjLeft_eq_self_iff hCompl x vD).mpr hvD,
      (complementaryProjLeft_eq_zero_iff hCompl x vF).mpr hvF, add_zero],
    by rw [map_add, (complementaryProjRight_eq_zero_iff hCompl x vD).mpr hvD,
      (complementaryProjRight_eq_self_iff hCompl x vF).mpr hvF, zero_add]⟩

/-- Coordinates of the complementary projection onto `F x` along `D x` with respect to a local
frame `Y` of `F` on `U` (and `0` outside `U`). -/
def frameProjectionCoords {n : ℕ∞ω} {m : ℕ}
    {Y : Fin m → Π x : M, TangentSpace I x} {U : Set M}
    (hY : TauCeti.IsDistributionFrameOn I n F Y U) (x : M) :
    TangentSpace I x →L[ℝ] (Fin m → ℝ) := by
  classical
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  exact if hx : x ∈ U then
    let f := (hY.isSubbundleFrameOn.basis hx).equivFun.toLinearMap.comp
      ((F x).projectionOnto (D x) (hCompl x).symm)
    ⟨f, f.continuous_of_finiteDimensional⟩
  else 0

@[simp] theorem frameProjectionCoords_of_mem {n : ℕ∞ω} {m : ℕ}
    {Y : Fin m → Π x : M, TangentSpace I x} {U : Set M}
    (hY : TauCeti.IsDistributionFrameOn I n F Y U) {x : M} (hx : x ∈ U) (w : TangentSpace I x) :
    frameProjectionCoords hCompl hY x w =
      (hY.isSubbundleFrameOn.basis hx).equivFun
        ⟨complementaryProjRight hCompl x w, complementaryProjRight_mem hCompl x w⟩ := by
  classical
  simp only [frameProjectionCoords, dite_eq_left hx]; rfl

@[simp] theorem frameProjectionCoords_of_notMem {n : ℕ∞ω} {m : ℕ}
    {Y : Fin m → Π x : M, TangentSpace I x} {U : Set M}
    (hY : TauCeti.IsDistributionFrameOn I n F Y U) {x : M} (hx : x ∉ U) :
    frameProjectionCoords hCompl hY x = 0 := by
  classical
  simp only [frameProjectionCoords, dite_eq_right hx]

omit [FiniteDimensional ℝ E] in
private theorem basis_equivFun_sum_repr {n : ℕ∞ω} {m : ℕ}
    {S : (x : M) → Submodule ℝ (TangentSpace I x)}
    {Z : Fin m → Π x : M, TangentSpace I x} {U : Set M}
    (hZ : TauCeti.IsDistributionFrameOn I n S Z U) {x : M} (hx : x ∈ U)
    (w : TangentSpace I x) (hw : w ∈ S x) :
    ∑ i, (hZ.isSubbundleFrameOn.basis hx).equivFun ⟨w, hw⟩ i • Z i x = w := by
  simpa only [Submodule.coe_sum, Submodule.coe_smul, TauCeti.IsSubbundleFrameOn.coe_basis,
    Basis.equivFun_apply] using
    congrArg Subtype.val ((hZ.isSubbundleFrameOn.basis hx).sum_repr ⟨w, hw⟩)

theorem sum_frameProjectionCoords_smul {n : ℕ∞ω} {m : ℕ}
    {Y : Fin m → Π x : M, TangentSpace I x} {U : Set M}
    (hY : TauCeti.IsDistributionFrameOn I n F Y U) {x : M} (hx : x ∈ U) (w : TangentSpace I x) :
    ∑ a, frameProjectionCoords hCompl hY x w a • Y a x = complementaryProjRight hCompl x w := by
  rw [frameProjectionCoords_of_mem hCompl hY hx]; exact basis_equivFun_sum_repr hY hx _ _

@[simp] theorem frameProjectionCoords_apply_frame {n : ℕ∞ω} {m : ℕ}
    {Y : Fin m → Π x : M, TangentSpace I x} {U : Set M}
    (hY : TauCeti.IsDistributionFrameOn I n F Y U) {x : M} (hx : x ∈ U) (b a : Fin m) :
    frameProjectionCoords hCompl hY x (Y b x) a = if a = b then 1 else 0 := by
  rw [frameProjectionCoords_of_mem hCompl hY hx, show
    (⟨complementaryProjRight hCompl x (Y b x), complementaryProjRight_mem hCompl x (Y b x)⟩ :
      F x) = hY.isSubbundleFrameOn.basis hx b by
      ext; simp [complementaryProjRight_eq_self_iff, hY.isSubbundleFrameOn.apply_mem b hx],
    Basis.equivFun_self]
  exact if_congr eq_comm rfl rfl

end ComplementaryProjector

section SmoothComplementary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D F : (x : M) → Submodule ℝ (TangentSpace I x)}

omit [FiniteDimensional ℝ E] in
private theorem linearIndependent_sum_frames {k m : ℕ} (hCompl : ∀ x, IsCompl (D x) (F x))
    {X : Fin k → Π x : M, TangentSpace I x} {U₁ : Set M}
    (hX : TauCeti.IsDistributionFrameOn I ∞ D X U₁)
    {Y : Fin m → Π x : M, TangentSpace I x} {U₂ : Set M}
    (hY : TauCeti.IsDistributionFrameOn I ∞ F Y U₂)
    {x : M} (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂) :
    LinearIndependent ℝ (Sum.elim (fun i ↦ X i x) (fun j ↦ Y j x)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  rw [Fintype.sum_sum_type] at hg; simp only [Sum.elim_inl, Sum.elim_inr] at hg
  have hu : ∑ i, g (Sum.inl i) • X i x ∈ D x :=
    Submodule.sum_mem _ fun i _ ↦ (D x).smul_mem _ (hX.isSubbundleFrameOn.apply_mem i hx₁)
  have hu0 : ∑ i, g (Sum.inl i) • X i x = 0 := by
    have hmem : ∑ i, g (Sum.inl i) • X i x ∈ D x ⊓ F x := ⟨hu, by
      rw [eq_neg_of_add_eq_zero_left hg]
      exact (F x).neg_mem (Submodule.sum_mem _ fun j _ ↦
        (F x).smul_mem _ (hY.isSubbundleFrameOn.apply_mem j hx₂))⟩
    rwa [(hCompl x).disjoint.eq_bot, Submodule.mem_bot] at hmem
  intro idx; rcases idx with i | j
  · exact Fintype.linearIndependent_iff.mp (hX.linearIndependent hx₁) _ hu0 i
  · exact Fintype.linearIndependent_iff.mp (hY.linearIndependent hx₂) _ (by simpa [hu0] using hg) j

private theorem exists_contMDiffAt_leftInverse_sum {k m : ℕ}
    (hCompl : ∀ x, IsCompl (D x) (F x))
    {X : Fin k → Π x : M, TangentSpace I x} {U₁ : Set M}
    (hU₁ : IsOpen U₁) (hX : TauCeti.IsDistributionFrameOn I ∞ D X U₁)
    {Y : Fin m → Π x : M, TangentSpace I x} {U₂ : Set M}
    (hU₂ : IsOpen U₂) (hY : TauCeti.IsDistributionFrameOn I ∞ F Y U₂)
    {x₀ : M} (hx₀₁ : x₀ ∈ U₁) (hx₀₂ : x₀ ∈ U₂) :
    ∃ L : M → E →L[ℝ] (Fin k ⊕ Fin m → ℝ),
      ContMDiffAt I 𝓘(ℝ, E →L[ℝ] (Fin k ⊕ Fin m → ℝ)) ∞ L x₀ ∧
      ∀ᶠ x in 𝓝 x₀,
        ∃ (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂),
          x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet ∧
          ∀ v : TangentSpace I x,
            L x ((trivializationAt E (TangentSpace I) x₀) ⟨x, v⟩).2 =
              Sum.elim
                ((hX.isSubbundleFrameOn.basis hx₁).equivFun
                  ⟨complementaryProjLeft hCompl x v, complementaryProjLeft_mem hCompl x v⟩)
                ((hY.isSubbundleFrameOn.basis hx₂).equivFun
                  ⟨complementaryProjRight hCompl x v, complementaryProjRight_mem hCompl x v⟩) := by
  let Z : Fin k ⊕ Fin m → Π x : M, TangentSpace I x := Sum.elim X Y
  let e := trivializationAt E (TangentSpace I) x₀
  have hx₀e : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hA := TauCeti.IsSubbundleFrameOn.contMDiffAt_trivOperator (𝕜 := ℝ) (𝕜' := ℝ) (IB := I)
    (F := E) (y₀ := x₀) (X := Z)
    (fun idx ↦ match idx with
      | .inl i => (hX.contMDiffOn i).contMDiffAt (hU₁.mem_nhds hx₀₁)
      | .inr j => (hY.contMDiffOn j).contMDiffAt (hU₂.mem_nhds hx₀₂)) hx₀e
  have hinj : Injective (TauCeti.IsSubbundleFrameOn.trivOperator ℝ E Z x₀ x₀) := by
    intro c c' hcc
    rw [TauCeti.IsSubbundleFrameOn.trivOperator_apply hx₀e,
      TauCeti.IsSubbundleFrameOn.trivOperator_apply hx₀e] at hcc
    have hvec : ∑ idx, c idx • Z idx x₀ = ∑ idx, c' idx • Z idx x₀ :=
      (e.continuousLinearEquivAt ℝ x₀ hx₀e).injective
        (by simpa [Trivialization.continuousLinearEquivAt_apply] using hcc)
    funext i
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp
      (linearIndependent_sum_frames hCompl hX hY hx₀₁ hx₀₂) (c - c')
      (by simpa [Z, sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using hvec) i)
  obtain ⟨L, hL, hLinv⟩ := hA.exists_contMDiffAt_leftInverse
    (.of_injective_of_finiteDimensional_domain hinj)
  refine ⟨L, hL, ?_⟩
  filter_upwards [hU₁.mem_nhds hx₀₁, hU₂.mem_nhds hx₀₂, e.open_baseSet.mem_nhds hx₀e,
    hLinv] with x hx₁ hx₂ hxe hLx
  refine ⟨hx₁, hx₂, hxe, fun v ↦ ?_⟩
  have htriv : TauCeti.IsSubbundleFrameOn.trivOperator ℝ E Z x₀ x
      (Sum.elim ((hX.isSubbundleFrameOn.basis hx₁).equivFun
          ⟨complementaryProjLeft hCompl x v, complementaryProjLeft_mem hCompl x v⟩)
        ((hY.isSubbundleFrameOn.basis hx₂).equivFun
          ⟨complementaryProjRight hCompl x v, complementaryProjRight_mem hCompl x v⟩)) =
      (e ⟨x, v⟩).2 := by
    rw [TauCeti.IsSubbundleFrameOn.trivOperator_apply hxe, Fintype.sum_sum_type]
    simp only [Z, Sum.elim_inl, Sum.elim_inr,
      basis_equivFun_sum_repr hX hx₁ _ (complementaryProjLeft_mem hCompl x v),
      basis_equivFun_sum_repr hY hx₂ _ (complementaryProjRight_mem hCompl x v),
      complementaryProjLeft_add_right]
    rfl
  rw [← htriv, hLx]

/-- For smooth complementary distributions `D` and `F`, the fibrewise projection onto `D` along `F`
is a smooth section of `Hom(TM, TM)`. -/
theorem contMDiff_complementaryProjLeft {k m : ℕ}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D)
    (hF : TauCeti.IsContMDiffDistribution I ∞ m F)
    (hCompl : ∀ x, IsCompl (D x) (F x)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
        (complementaryProjLeft hCompl x)) := by
  intro x₀
  obtain ⟨U₁, hU₁, hx₀₁, X, hX⟩ := (isContMDiffDistribution_iff.mp hD) x₀
  obtain ⟨U₂, hU₂, hx₀₂, Y, hY⟩ := (isContMDiffDistribution_iff.mp hF) x₀
  obtain ⟨L, hL, hev⟩ := exists_contMDiffAt_leftInverse_sum hCompl hU₁ hX hU₂ hY hx₀₁ hx₀₂
  let e := trivializationAt E (TangentSpace I) x₀
  let π₁ : (Fin k ⊕ Fin m → ℝ) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Sum.inl i)
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ((TauCeti.IsSubbundleFrameOn.contMDiffAt_trivOperator (𝕜 := ℝ) (𝕜' := ℝ)
    (IB := I) (F := E) (y₀ := x₀)
    (fun i ↦ (hX.contMDiffOn i).contMDiffAt (hU₁.mem_nhds hx₀₁))
    (FiberBundle.mem_baseSet_trivializationAt' x₀)).clm_comp
      ((contMDiffAt_const (c := π₁)).clm_comp hL)).congr_of_eventuallyEq ?_⟩
  filter_upwards [hev] with x ⟨hx₁, _, hxe, hLx⟩
  ext w
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [e.symmL_apply hxe w, e.continuousLinearMapAt_apply_of_mem ℝ hxe,
    show π₁ (L x w) = (hX.isSubbundleFrameOn.basis hx₁).equivFun
      ⟨complementaryProjLeft hCompl x (e.symm x w),
        complementaryProjLeft_mem hCompl x (e.symm x w)⟩ by
      ext i
      have h1 := congrFun (hLx (e.symm x w)) (Sum.inl i)
      rw [e.apply_mk_symm hxe w] at h1
      simpa [π₁] using h1,
    TauCeti.IsSubbundleFrameOn.trivOperator_apply hxe]
  exact congrArg (fun v ↦ (e ⟨x, v⟩).2) (basis_equivFun_sum_repr hX hx₁ _ _).symm

/-- For smooth complementary distributions `D` and `F`, the fibrewise projection onto `F` along `D`
is a smooth section of `Hom(TM, TM)`. -/
theorem contMDiff_complementaryProjRight {k m : ℕ}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D)
    (hF : TauCeti.IsContMDiffDistribution I ∞ m F)
    (hCompl : ∀ x, IsCompl (D x) (F x)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
        (complementaryProjRight hCompl x)) :=
  contMDiff_complementaryProjLeft hF hD (fun x ↦ (hCompl x).symm)

/-- The coordinate functionals of the projection onto `F` along `D` in a smooth local frame `Y` of
`F` on an open set `U` are smooth on `U`. -/
theorem contMDiffOn_frameProjectionCoords {k m : ℕ}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D)
    (hCompl : ∀ x, IsCompl (D x) (F x))
    {Y : Fin m → Π x : M, TangentSpace I x} {U : Set M}
    (hU : IsOpen U) (hY : TauCeti.IsDistributionFrameOn I ∞ F Y U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] (Fin m → ℝ))) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] (Fin m → ℝ))
        (E := fun y ↦ TangentSpace I y →L[ℝ] (Fin m → ℝ)) x
        (frameProjectionCoords hCompl hY x)) U := by
  intro x₀ hx₀
  obtain ⟨U₁, hU₁, hx₀₁, X, hX⟩ := (isContMDiffDistribution_iff.mp hD) x₀
  obtain ⟨L, hL, hev⟩ := exists_contMDiffAt_leftInverse_sum hCompl hU₁ hX hU hY hx₀₁ hx₀
  let e := trivializationAt E (TangentSpace I) x₀
  let π₂ : (Fin k ⊕ Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (Sum.inr j)
  refine (ContMDiffAt.contMDiffWithinAt ?_ :
    ContMDiffWithinAt I (I.prod 𝓘(ℝ, E →L[ℝ] (Fin m → ℝ))) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] (Fin m → ℝ))
        (E := fun y ↦ TangentSpace I y →L[ℝ] Bundle.Trivial M (Fin m → ℝ) y) x
        (frameProjectionCoords hCompl hY x)) U x₀)
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ((contMDiffAt_const (c := π₂)).clm_comp hL).congr_of_eventuallyEq ?_⟩
  filter_upwards [hev] with x ⟨_, hx₂, hxe, hLx⟩
  ext w j
  have hLx' := congrFun (hLx (e.symm x w)) (Sum.inr j)
  rw [e.apply_mk_symm hxe w] at hLx'
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    Bundle.Trivial.fiberBundle_trivializationAt']
  rw [e.symmL_apply hxe w, frameProjectionCoords_of_mem hCompl hY hx₂]
  simpa [π₂, e.continuousLinearMapAt_apply_of_mem ℝ hxe] using hLx'.symm

end SmoothComplementary

section OrthogonalProjector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (D : (x : M) → Submodule ℝ (TangentSpace I x))

/-- Pointwise Riemannian orthogonal projection onto `D x`. -/
@[expose] def orthogonalProj (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
  (D x).starProjection

/-- Pointwise Riemannian orthogonal projection onto the orthogonal complement `(D x)ᗮ`. -/
@[expose] def orthogonalComplementProj (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
  (D x)ᗮ.starProjection

theorem isCompl_orthogonal_fiber (x : M) : IsCompl (D x) (D x)ᗮ :=
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
  (D x).isCompl_orthogonal

theorem orthogonalProj_eq_complementaryProjLeft (x : M) :
    orthogonalProj D x = complementaryProjLeft (isCompl_orthogonal_fiber D) x := by
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
  ext v
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (complementaryProjLeft_mem (isCompl_orthogonal_fiber D) x v) ?_
  rw [← complementaryProjRight_eq_sub]
  exact complementaryProjRight_mem (isCompl_orthogonal_fiber D) x v

theorem orthogonalComplementProj_eq_complementaryProjRight (x : M) :
    orthogonalComplementProj D x = complementaryProjRight (isCompl_orthogonal_fiber D) x := by
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
  ext v
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (complementaryProjRight_mem (isCompl_orthogonal_fiber D) x v) ?_
  rw [complementaryProjRight_eq_sub, sub_sub_cancel]
  exact (D x).le_orthogonal_orthogonal (complementaryProjLeft_mem (isCompl_orthogonal_fiber D) x v)

theorem orthogonalComplementProj_eq_sub (x : M) (v : TangentSpace I x) :
    orthogonalComplementProj D x v = v - orthogonalProj D x v := by
  rw [orthogonalProj_eq_complementaryProjLeft, orthogonalComplementProj_eq_complementaryProjRight,
    complementaryProjRight_eq_sub]

@[simp] theorem orthogonalProj_add_complement (x : M) (v : TangentSpace I x) :
    orthogonalProj D x v + orthogonalComplementProj D x v = v := by
  rw [orthogonalProj_eq_complementaryProjLeft, orthogonalComplementProj_eq_complementaryProjRight,
    complementaryProjLeft_add_right]

@[simp] theorem orthogonalProj_mem (x : M) (v : TangentSpace I x) : orthogonalProj D x v ∈ D x :=
  orthogonalProj_eq_complementaryProjLeft D x ▸ complementaryProjLeft_mem _ x v

@[simp] theorem orthogonalComplementProj_mem (x : M) (v : TangentSpace I x) :
    orthogonalComplementProj D x v ∈ (D x)ᗮ :=
  orthogonalComplementProj_eq_complementaryProjRight D x ▸
    complementaryProjRight_mem (isCompl_orthogonal_fiber D) x v

@[simp] theorem orthogonalProj_eq_self_iff (x : M) (v : TangentSpace I x) :
    orthogonalProj D x v = v ↔ v ∈ D x :=
  orthogonalProj_eq_complementaryProjLeft D x ▸ complementaryProjLeft_eq_self_iff _ x v

@[simp] theorem orthogonalComplementProj_eq_zero_iff (x : M) (v : TangentSpace I x) :
    orthogonalComplementProj D x v = 0 ↔ v ∈ D x :=
  orthogonalComplementProj_eq_complementaryProjRight D x ▸ complementaryProjRight_eq_zero_iff _ x v

@[simp] theorem orthogonalComplementProj_eq_self_iff (x : M) (v : TangentSpace I x) :
    orthogonalComplementProj D x v = v ↔ v ∈ (D x)ᗮ :=
  orthogonalComplementProj_eq_complementaryProjRight D x ▸ complementaryProjRight_eq_self_iff _ x v

@[simp] theorem orthogonalProj_eq_zero_iff (x : M) (v : TangentSpace I x) :
    orthogonalProj D x v = 0 ↔ v ∈ (D x)ᗮ :=
  orthogonalProj_eq_complementaryProjLeft D x ▸ complementaryProjLeft_eq_zero_iff _ x v

theorem orthogonalProj_idempotent (x : M) :
    (orthogonalProj D x).comp (orthogonalProj D x) = orthogonalProj D x :=
  ContinuousLinearMap.ext fun v ↦ (orthogonalProj_eq_self_iff D x _).mpr (orthogonalProj_mem D x v)

theorem orthogonalComplementProj_idempotent (x : M) :
    (orthogonalComplementProj D x).comp (orthogonalComplementProj D x) =
      orthogonalComplementProj D x :=
  ContinuousLinearMap.ext fun v ↦
    (orthogonalComplementProj_eq_self_iff D x _).mpr (orthogonalComplementProj_mem D x v)

@[simp] theorem orthogonalProj_comp_complement (x : M) :
    (orthogonalProj D x).comp (orthogonalComplementProj D x) = 0 := by
  rw [orthogonalProj_eq_complementaryProjLeft, orthogonalComplementProj_eq_complementaryProjRight]
  exact complementaryProjLeft_comp_right (isCompl_orthogonal_fiber D) x

@[simp] theorem orthogonalComplementProj_comp_left (x : M) :
    (orthogonalComplementProj D x).comp (orthogonalProj D x) = 0 := by
  rw [orthogonalProj_eq_complementaryProjLeft, orthogonalComplementProj_eq_complementaryProjRight]
  exact complementaryProjRight_comp_left (isCompl_orthogonal_fiber D) x

@[simp] theorem ker_orthogonalProj (x : M) : (orthogonalProj D x).ker = (D x)ᗮ :=
  orthogonalProj_eq_complementaryProjLeft D x ▸ ker_complementaryProjLeft _ x

@[simp] theorem range_orthogonalProj (x : M) : (orthogonalProj D x).range = D x :=
  orthogonalProj_eq_complementaryProjLeft D x ▸ range_complementaryProjLeft _ x

@[simp] theorem ker_orthogonalComplementProj (x : M) :
    (orthogonalComplementProj D x).ker = D x :=
  orthogonalComplementProj_eq_complementaryProjRight D x ▸ ker_complementaryProjRight _ x

@[simp] theorem range_orthogonalComplementProj (x : M) :
    (orthogonalComplementProj D x).range = (D x)ᗮ :=
  orthogonalComplementProj_eq_complementaryProjRight D x ▸ range_complementaryProjRight _ x

theorem inner_orthogonalProj (x : M) (u v : TangentSpace I x) :
    inner ℝ (orthogonalProj D x u) v = inner ℝ u (orthogonalProj D x v) := by
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
  exact Submodule.inner_starProjection_left_eq_right (D x) u v

theorem inner_orthogonalComplementProj (x : M) (u v : TangentSpace I x) :
    inner ℝ (orthogonalComplementProj D x u) v = inner ℝ u (orthogonalComplementProj D x v) := by
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
  exact Submodule.inner_starProjection_left_eq_right (D x)ᗮ u v

theorem complementaryProjLeft_eq_orthogonalProj_of_eq_orthogonal
    {F : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hCompl : ∀ x, IsCompl (D x) (F x)) {x : M} (hF : F x = (D x)ᗮ) :
    complementaryProjLeft hCompl x = orthogonalProj D x := by
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
  ext v; refine (Submodule.eq_starProjection_of_mem_orthogonal
    (complementaryProjLeft_mem hCompl x v) ?_).symm
  rw [← complementaryProjRight_eq_sub, ← hF]; exact complementaryProjRight_mem hCompl x v

theorem complementaryProjRight_eq_orthogonalComplementProj_of_eq_orthogonal
    {F : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hCompl : ∀ x, IsCompl (D x) (F x)) {x : M} (hF : F x = (D x)ᗮ) :
    complementaryProjRight hCompl x = orthogonalComplementProj D x := by
  ext v; rw [complementaryProjRight_eq_sub, orthogonalComplementProj_eq_sub,
    complementaryProjLeft_eq_orthogonalProj_of_eq_orthogonal D hCompl hF]

end OrthogonalProjector

section SmoothOrthogonal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] in
private theorem contMDiffAt_inner_tangent
    {u w : Π x : M, TangentSpace I x} {x : M}
    (hu : CMDiffAt ∞ (T% u) x) (hw : CMDiffAt ∞ (T% w) x) :
    CMDiffAt ∞ (fun y ↦ inner ℝ (u y) (w y)) x := by
  convert ContMDiffAt.inner_bundle (E := fun y : M ↦ TangentSpace I y) hu hw

omit [FiniteDimensional ℝ E] in
private theorem contMDiffAt_gramSchmidtNormed_fin
    {n : ℕ} {v : Fin n → Π x : M, TangentSpace I x} {x : M}
    (hv : ∀ i, CMDiffAt ∞ (T% (v i)) x)
    (hli : LinearIndependent ℝ (fun i ↦ v i x)) (i : Fin n) :
    CMDiffAt ∞ (T% (fun y ↦ gramSchmidtNormed ℝ (fun j ↦ v j y) i)) x := by
  have hg_all : ∀ (m : ℕ) (hm : m < n),
      CMDiffAt ∞ (T% (fun y ↦ InnerProductSpace.gramSchmidt ℝ (fun j ↦ v j y) ⟨m, hm⟩)) x := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      let j : Fin n := ⟨m, hm⟩
      have hg (l : Fin n) (hl : l < j) := ih l.1 hl l.2
      have hc (l : Fin n) (hl : l < j) :
          CMDiffAt ∞ (fun y ↦
            inner ℝ (InnerProductSpace.gramSchmidt ℝ (fun r ↦ v r y) l) (v j y) /
            inner ℝ (InnerProductSpace.gramSchmidt ℝ (fun r ↦ v r y) l)
              (InnerProductSpace.gramSchmidt ℝ (fun r ↦ v r y) l)) x :=
        ((contMDiffAt_inner_tangent (hg l hl) (hv j)).div₀
          (contMDiffAt_inner_tangent (hg l hl) (hg l hl)))
          (inner_self_ne_zero.mpr (gramSchmidt_ne_zero l hli))
      have hs := (hv j).sub_section (.sum_section fun l hl ↦
        (hc l (Finset.mem_Iio.mp hl)).smul_section (hg l (Finset.mem_Iio.mp hl)))
      refine hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
      apply congrArg (TotalSpace.mk' E y)
      simp only [Pi.sub_apply, real_inner_self_eq_norm_sq]
      exact eq_sub_of_add_eq (gramSchmidt_def'' ℝ (fun r ↦ v r y) j).symm
  have hg := hg_all i.1 i.2
  have hh : CMDiffAt ∞ (fun y ↦
      inner ℝ (InnerProductSpace.gramSchmidt ℝ (fun j ↦ v j y) i)
        (InnerProductSpace.gramSchmidt ℝ (fun j ↦ v j y) i)) x :=
    contMDiffAt_inner_tangent hg hg
  have hn : CMDiffAt ∞
      (fun y ↦ ‖InnerProductSpace.gramSchmidt ℝ (fun j ↦ v j y) i‖) x := by
    have hr : ContDiffAt ℝ ∞ Real.sqrt ((fun y : M ↦
        inner ℝ (InnerProductSpace.gramSchmidt ℝ (fun j ↦ v j y) i)
          (InnerProductSpace.gramSchmidt ℝ (fun j ↦ v j y) i)) x) :=
      Real.contDiffAt_sqrt (inner_self_ne_zero.mpr (gramSchmidt_ne_zero i hli))
    simpa only [Function.comp_def, ← norm_eq_sqrt_real_inner] using
      hr.comp_contMDiffAt (I := I)
        (f := fun y : M ↦ inner ℝ (InnerProductSpace.gramSchmidt ℝ (fun j ↦ v j y) i)
          (InnerProductSpace.gramSchmidt ℝ (fun j ↦ v j y) i)) hh
  exact (hn.inv₀ (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i hli))).smul_section hg

/-- For a smooth distribution `D` on a smooth Riemannian manifold, the fibrewise orthogonal
projection onto `D` is a smooth section of `Hom(TM, TM)`. -/
theorem contMDiff_orthogonalProj {k : ℕ} {D : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
        (orthogonalProj D x)) := by
  cases k with
  | zero =>
    refine (TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
      (ϕ := fun x : M ↦ (0 : TangentSpace I x →L[ℝ] TangentSpace I x)) (c := fun _ ↦ 0)
      fun a x _ _ ↦ by ext v; simp [ContinuousLinearMap.inCoordinates]).congr fun x ↦ ?_
    apply congrArg (TotalSpace.mk' (E →L[ℝ] E) x); ext v
    have hmem := orthogonalProj_mem D x v
    rw [Submodule.finrank_eq_zero.mp (hD.finrank_eq x), Submodule.mem_bot] at hmem
    exact hmem
  | succ k =>
    intro x₀
    obtain ⟨U, hU, hx₀, X, hX⟩ := (isContMDiffDistribution_iff.mp hD) x₀
    let e := trivializationAt E (TangentSpace I) x₀
    have hx₀e : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    have ho_smooth : ∀ i : Fin (k + 1), ∀ y ∈ U,
        CMDiffAt ∞ (T% (fun z ↦ gramSchmidtNormed ℝ (fun j ↦ X j z) i)) y := fun i y hy ↦
      contMDiffAt_gramSchmidtNormed_fin
        (fun j ↦ (hX.contMDiffOn j).contMDiffAt (hU.mem_nhds hy))
        (hX.linearIndependent hy) i
    let oFrame : Fin (k + 1) → Π y : M, TangentSpace I y :=
      fun i y ↦ gramSchmidtNormed ℝ (fun j ↦ X j y) i
    have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (le_refl (∞ : ℕ∞ω))
    have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, TauCeti.contMDiffAt_clm_apply.mpr fun v ↦ ?_⟩
    let s : Π y : M, TangentSpace I y := fun y ↦ e.symm y v
    have hs : CMDiffAt ∞ (T% s) x₀ := (e.contMDiffAt_section_iff hx₀e).mpr
      ((contMDiffAt_const (c := v)).congr_of_eventuallyEq (by
        filter_upwards [e.open_baseSet.mem_nhds hx₀e] with y hy
        exact congrArg Prod.snd (e.apply_mk_symm hy v)))
    have horth_at : CMDiffAt ∞ (T% (fun y ↦ orthogonalProj D y (s y))) x₀ := by
      have hsum : CMDiffAt ∞ (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) y
          (∑ i : Fin (k + 1), inner ℝ (oFrame i y) (s y) • oFrame i y)) x₀ := by
        simpa [Finset.sum_apply] using ContMDiffAt.sum_section (n := ∞) (F := E)
          (V := TangentSpace I)
          (t := fun i (y : M) ↦ inner ℝ (oFrame i y) (s y) • oFrame i y) (s := Finset.univ)
          fun i _ ↦ ((contMDiffAt_inner_tangent (ho_smooth i x₀ hx₀) hs).smul_section
            (ho_smooth i x₀ hx₀))
      refine hsum.congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hx₀] with y hy
      apply congrArg (TotalSpace.mk' E y)
      let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) y
      let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I y)
      have hon := gramSchmidtNormed_orthonormal (hX.linearIndependent hy)
      have hspan : Submodule.span ℝ (Set.range (fun i ↦ oFrame i y)) = D y := by
        rw [span_gramSchmidtNormed_range, span_gramSchmidt, hX.span_eq hy]
      refine Submodule.eq_starProjection_of_mem_orthogonal (by
        rw [← hspan]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) ?_
      rw [← hspan, Submodule.mem_orthogonal']; intro z hz
      induction hz using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨i, rfl⟩ := hu; rw [inner_sub_left, sum_inner]
        simp_rw [inner_smul_left, RCLike.conj_to_real]
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by
              rw [show inner ℝ (oFrame j y) (oFrame i y) = 0 from hon.2 hji, mul_zero])
            (fun hi ↦ absurd (Finset.mem_univ i) hi),
          show inner ℝ (oFrame i y) (oFrame i y) = 1 by
            rw [real_inner_self_eq_norm_sq, show ‖oFrame i y‖ = 1 from hon.1 i, one_pow],
          mul_one, real_inner_comm, sub_self]
      | zero => simp
      | add u₁ u₂ _ _ ih₁ ih₂ => rw [inner_add_right, ih₁, ih₂, add_zero]
      | smul a u _ ih => rw [inner_smul_right, ih, mul_zero]
    refine ((e.contMDiffAt_section_iff hx₀e).mp horth_at).congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hx₀e] with y hy
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply, s]
    rw [e.symmL_apply hy v, e.continuousLinearMapAt_apply_of_mem ℝ hy]

/-- For a smooth distribution `D` on a smooth Riemannian manifold, the fibrewise orthogonal
projection onto `Dᗮ` is a smooth section of `Hom(TM, TM)`. -/
theorem contMDiff_orthogonalComplementProj {k : ℕ} {D : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
        (orthogonalComplementProj D x)) := by
  refine ((TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
      (ϕ := fun x : M ↦ ContinuousLinearMap.id ℝ (TangentSpace I x))
      (c := fun _ ↦ ContinuousLinearMap.id ℝ E) fun a x hx _ ↦ by
        ext v; simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply]
        rw [(trivializationAt E (TangentSpace I) a).symmL_apply hx v,
          Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hx,
          (trivializationAt E (TangentSpace I) a).apply_mk_symm hx v]).sub_section
    (contMDiff_orthogonalProj hD)).congr fun x ↦
    congrArg (TotalSpace.mk' (E →L[ℝ] E) x)
      (ContinuousLinearMap.ext fun v ↦ orthogonalComplementProj_eq_sub D x v)

/-- The fibrewise orthogonal complement `x ↦ (D x)ᗮ` of a smooth rank-`k` distribution on a
smooth Riemannian manifold is a smooth distribution of rank `finrank ℝ E - k`. -/
theorem isContMDiffDistribution_orthogonal {k : ℕ}
    {D : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D) :
    TauCeti.IsContMDiffDistribution I ∞ (Module.finrank ℝ E - k) (fun x ↦ (D x)ᗮ) := by
  rw [isContMDiffDistribution_iff]; intro x₀
  let d := Module.finrank ℝ E; let r := d - k
  let e := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let σ := e.localFrame (Module.finBasis ℝ E)
  have hs := e.isLocalFrameOn_localFrame_baseSet I ∞ (Module.finBasis ℝ E)
  let Y : Fin d → Π x : M, TangentSpace I x := fun j x ↦ orthogonalComplementProj D x (σ j x)
  have hY : ∀ j : Fin d, CMDiff[e.baseSet] ∞ (T% (Y j)) := fun j ↦
    (contMDiff_orthogonalComplementProj hD).contMDiffOn.clm_bundle_apply (hs.contMDiffOn j)
  have hYmem : ∀ (j : Fin d) (x : M), Y j x ∈ (D x)ᗮ :=
    fun j x ↦ orthogonalComplementProj_mem D x (σ j x)
  have hdim_orth : ∀ x : M, Module.finrank ℝ (D x)ᗮ = r := fun x ↦ by
    let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
    have := Submodule.finrank_add_finrank_orthogonal (D x)
    have := hD.finrank_eq x; have := VectorBundle.finrank_eq ℝ E (TangentSpace I) x; omega
  have hspan : Submodule.span ℝ (Set.range (fun j ↦ Y j x₀)) = (D x₀)ᗮ :=
    le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ hYmem j x₀)) fun w hw ↦ by
      have hw_map := Submodule.mem_map_of_mem
        (f := (orthogonalComplementProj D x₀).toLinearMap)
        (p := Submodule.span ℝ (Set.range (fun j ↦ σ j x₀)))
        (by rw [top_le_iff.mp (hs.generating hx₀)]; exact Submodule.mem_top (x := w))
      dsimp only [ContinuousLinearMap.coe_coe] at hw_map
      rwa [Submodule.map_span, ← Set.range_comp,
        (orthogonalComplementProj_eq_self_iff D x₀ w).mpr hw] at hw_map
  obtain ⟨κ, a, ha, hsa, hla⟩ := exists_linearIndependent' ℝ (fun j ↦ Y j x₀)
  have : Finite κ := Finite.of_injective a ha; let _ := Fintype.ofFinite κ
  have hκ : Fintype.card κ = r := by
    rw [← finrank_span_eq_card hla, hsa, hspan, hdim_orth x₀]
  let Z : Fin r → Π x : M, TangentSpace I x :=
    fun j ↦ Y (a ((Fintype.equivFinOfCardEq hκ).symm j))
  let T : M → Fin r → E := fun x j ↦ (e ⟨x, Z j x⟩).2
  have hTli : ∀ x ∈ e.baseSet, LinearIndependent ℝ (T x) ↔ LinearIndependent ℝ (fun j ↦ Z j x) :=
    fun x hx ↦ by
      rw [show T x = (e.continuousLinearEquivAt ℝ x hx) ∘ (fun j ↦ Z j x) from
        funext fun j ↦ (congrFun (e.continuousLinearEquivAt_apply ℝ x hx) (Z j x)).symm]
      exact LinearMap.linearIndependent_iff (e.continuousLinearEquivAt ℝ x hx).toLinearMap
        (LinearEquiv.ker _)
  refine ⟨e.baseSet ∩ T ⁻¹' {v | LinearIndependent ℝ v},
    (continuousOn_pi.mpr fun j ↦ continuous_snd.comp_continuousOn
      ((e.continuousOn).comp (hY _).continuousOn fun x hx ↦ e.mem_source.mpr hx)
      ).isOpen_inter_preimage e.open_baseSet isOpen_setOfPred_linearIndependent,
    ⟨hx₀, (hTli x₀ hx₀).mpr (hla.comp _ (Fintype.equivFinOfCardEq hκ).symm.injective)⟩, Z,
    { contMDiffOn := fun j ↦ (hY _).mono inter_subset_left
      linearIndependent := fun hx ↦ (hTli _ hx.1).mp hx.2
      span_eq := fun {x} hx ↦ by
        have := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
        refine Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ hYmem _ x)) ?_
        rw [finrank_span_eq_card ((hTli _ hx.1).mp hx.2), Fintype.card_fin, hdim_orth x] }⟩

end SmoothOrthogonal

end PaperLib.Riemannian

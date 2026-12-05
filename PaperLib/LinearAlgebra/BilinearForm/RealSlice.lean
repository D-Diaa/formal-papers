module

public import PaperLib.Algebra.Algebra.Central.Derivation
public import PaperLib.LinearAlgebra.Grassmannian.TotallyRealConjugation
public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.Analysis.InnerProductSpace.Defs
public import TauCeti.LinearAlgebra.BilinearForm.Complexification

import TauCeti.Algebra.Lie.SkewAdjoint
import TauCeti.LinearAlgebra.BilinearForm.SkewAdjoint

/-!
# Real Slices, Compact Real Slices, Compatible Triples, and Orthogonal Lie Real Forms

This module develops real slices and compact real slices of complex bilinear spaces `(E, gℂ)`,
compatible pairs and triples of real forms and real slices, the positive-definite Hermitian inner
product `CompactSliceSpace` induced by a compact real slice, and the induced real forms and
compatible triples inside `skewAdjointLieSubalgebra gℂ`.

## Main declarations

* `Submodule.AreCompatibleRealForms`, `LinearMap.BilinForm.IsRealSlice`,
  `LinearMap.BilinForm.realSliceForm`, `LinearMap.BilinForm.IsCompactRealSlice`,
  `LinearMap.BilinForm.hermitianSesqForm`, `LinearMap.BilinForm.CompactSliceSpace`,
  `LinearMap.BilinForm.IsCompatibleRealSliceTriple`: real and compact real slices, restricted real
  bilinear forms, conjugation characterizations, nondegeneracy descent, Hermitian inner-product
  spaces, and compatible triples.
* `LinearMap.BilinForm.skewAdjointConj`, `LinearMap.BilinForm.skewAdjointRealLieSubalgebra`,
  `LinearMap.BilinForm.skewAdjointRealLieEquiv`, `LinearMap.BilinForm.skewAdjointTraceForm`,
  `LinearMap.BilinForm.IsCompatibleRealSliceTriple.skewAdjoint`: induced real-form conjugations,
  real orthogonal Lie algebra equivalences, trace bilinear form, and compatible triples of
  orthogonal Lie subalgebras.
-/

public section

open scoped ComplexConjugate TensorProduct PaperLib.LieSubalgebra

namespace Submodule

section CompatibleRealForms

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]

/-- Two `ℝ`-subspaces `V, W ⊆ E` are **compatible real forms** if both are maximal totally real
with respect to multiplication by `i` and their intrinsic complex conjugations commute. -/
def AreCompatibleRealForms (V W : Submodule ℝ E) : Prop :=
  ∃ (hV : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) V)
    (hW : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) W),
    (PaperLib.IsMaximalTotallyReal.conjugation hV).comp
        (PaperLib.IsMaximalTotallyReal.conjugation hW) =
      (PaperLib.IsMaximalTotallyReal.conjugation hW).comp
        (PaperLib.IsMaximalTotallyReal.conjugation hV)

/-- Definitional expansion of `Submodule.AreCompatibleRealForms`. -/
theorem areCompatibleRealForms_def (V W : Submodule ℝ E) :
    AreCompatibleRealForms V W =
      ∃ (hV : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) V)
        (hW : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) W),
        (PaperLib.IsMaximalTotallyReal.conjugation hV).comp
            (PaperLib.IsMaximalTotallyReal.conjugation hW) =
          (PaperLib.IsMaximalTotallyReal.conjugation hW).comp
            (PaperLib.IsMaximalTotallyReal.conjugation hV) := by rfl

/-- Compatibility of maximal totally real subspaces is symmetric. -/
theorem AreCompatibleRealForms.symm {V W : Submodule ℝ E} (h : AreCompatibleRealForms V W) :
    AreCompatibleRealForms W V := by
  rcases h with ⟨hV, hW, hcomm⟩; exact ⟨hW, hV, hcomm.symm⟩

end CompatibleRealForms

end Submodule

namespace TauCeti.IsMaximalTotallyReal

section CompatibleRealForms

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]

/-- Two maximal totally real subspaces are compatible iff their conjugations commute. -/
@[grind =]
theorem areCompatibleRealForms_iff {V W : Submodule ℝ E}
    (hV : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) V)
    (hW : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) W) :
    Submodule.AreCompatibleRealForms V W ↔
      (PaperLib.IsMaximalTotallyReal.conjugation hV).comp
          (PaperLib.IsMaximalTotallyReal.conjugation hW) =
        (PaperLib.IsMaximalTotallyReal.conjugation hW).comp
          (PaperLib.IsMaximalTotallyReal.conjugation hV) :=
  ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hV, hW, h⟩⟩

/-- Every maximal totally real subspace is compatible with itself. -/
theorem areCompatibleRealForms_self {V : Submodule ℝ E}
    (hV : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) V) :
    Submodule.AreCompatibleRealForms V V := ⟨hV, hV, rfl⟩

/-- Two maximal totally real subspaces are compatible iff `conjugation hV` maps `W` into `W`. -/
theorem areCompatibleRealForms_iff_mapsTo {V W : Submodule ℝ E}
    (hV : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) V)
    (hW : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) W) :
    Submodule.AreCompatibleRealForms V W ↔
      ∀ w ∈ W, PaperLib.IsMaximalTotallyReal.conjugation hV w ∈ W := by
  rw [hV.areCompatibleRealForms_iff hW]
  refine ⟨fun h w hw ↦ ?_, fun h ↦ ?_⟩
  · rw [← PaperLib.IsMaximalTotallyReal.conjugation_eq_self_iff hW]
    simpa only [LinearMap.comp_apply,
      PaperLib.IsMaximalTotallyReal.conjugation_apply_of_mem hW hw] using
      (LinearMap.congr_fun h w).symm
  · let K : E →ₛₗ[starRingEnd ℂ] E :=
      { toFun z := PaperLib.IsMaximalTotallyReal.conjugation hV
          (PaperLib.IsMaximalTotallyReal.conjugation hW
            (PaperLib.IsMaximalTotallyReal.conjugation hV z))
        map_add' _ _ := by simp
        map_smul' _ _ := by simp }
    have hK := PaperLib.IsMaximalTotallyReal.conjugation_unique hW K fun w hw ↦ by
      simp [K, PaperLib.IsMaximalTotallyReal.conjugation_apply_of_mem hW (h w hw)]
    ext z
    simpa only [K, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      PaperLib.IsMaximalTotallyReal.conjugation_conjugation hV] using
      LinearMap.congr_fun hK (PaperLib.IsMaximalTotallyReal.conjugation hV z)

/-- Two maximal totally real subspaces are compatible iff `conjugation hV '' W = W`. -/
theorem areCompatibleRealForms_iff_image_eq {V W : Submodule ℝ E}
    (hV : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) V)
    (hW : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) W) :
    Submodule.AreCompatibleRealForms V W ↔
      PaperLib.IsMaximalTotallyReal.conjugation hV '' (W : Set E) = (W : Set E) := by
  rw [hV.areCompatibleRealForms_iff_mapsTo hW]
  refine ⟨fun h ↦ Set.Subset.antisymm ?_ fun w hw ↦
      ⟨PaperLib.IsMaximalTotallyReal.conjugation hV w, h w hw, by simp⟩,
    fun h w hw ↦ show PaperLib.IsMaximalTotallyReal.conjugation hV w ∈ (W : Set E) from
      h ▸ Set.mem_image_of_mem _ hw⟩
  rintro _ ⟨w, hw, rfl⟩; exact h w hw

end CompatibleRealForms

end TauCeti.IsMaximalTotallyReal

namespace LinearMap.BilinForm

section RealSlice

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]

/-- An `ℝ`-subspace `W ⊆ E` is a **real slice** of `gℂ` if `W` is maximal totally real with
respect to multiplication by `i` and `gℂ` takes purely real values on `W × W`. -/
def IsRealSlice (gℂ : LinearMap.BilinForm ℂ E) (W : Submodule ℝ E) : Prop :=
  TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) W ∧
    ∀ x ∈ W, ∀ y ∈ W, (gℂ x y).im = 0

/-- Definitional expansion of `LinearMap.BilinForm.IsRealSlice`. -/
theorem isRealSlice_def (gℂ : LinearMap.BilinForm ℂ E) (W : Submodule ℝ E) :
    gℂ.IsRealSlice W =
      (TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) W ∧
        ∀ x ∈ W, ∀ y ∈ W, (gℂ x y).im = 0) := by rfl

@[simp, grind =]
theorem isRealSlice_iff {gℂ : LinearMap.BilinForm ℂ E} {W : Submodule ℝ E} :
    gℂ.IsRealSlice W ↔
      TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) W ∧
        ∀ x ∈ W, ∀ y ∈ W, (gℂ x y).im = 0 := Iff.rfl

namespace IsRealSlice

/-- A real slice is maximal totally real. -/
theorem isMaximalTotallyReal {gℂ : LinearMap.BilinForm ℂ E} {W : Submodule ℝ E}
    (hW : gℂ.IsRealSlice W) :
    TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) W := hW.1

/-- On a real slice `W`, every pairing `gℂ x y` has vanishing imaginary part. -/
theorem im_apply_eq_zero {gℂ : LinearMap.BilinForm ℂ E} {W : Submodule ℝ E}
    (hW : gℂ.IsRealSlice W) {x y : E} (hx : x ∈ W) (hy : y ∈ W) : (gℂ x y).im = 0 :=
  hW.2 x hx y hy

/-- Negating the ambient complex bilinear form preserves real slices. -/
theorem neg {gℂ : LinearMap.BilinForm ℂ E} {W : Submodule ℝ E} (hW : gℂ.IsRealSlice W) :
    (-gℂ).IsRealSlice W := ⟨hW.1, fun x hx y hy ↦ by simp [hW.2 x hx y hy]⟩

/-- Transporting a real slice along a `ℂ`-linear equivalence preserving complex pairings yields a
real slice. -/
theorem map_linearEquiv {F : Type*} [AddCommGroup F] [Module ℝ F] [Module ℂ F]
    [IsScalarTower ℝ ℂ F] {gℂ : LinearMap.BilinForm ℂ E} {gℂ' : LinearMap.BilinForm ℂ F}
    {W : Submodule ℝ E} (hW : gℂ.IsRealSlice W) (φ : E ≃ₗ[ℂ] F)
    (hφ : ∀ z w : E, gℂ' (φ z) (φ w) = gℂ z w) :
    gℂ'.IsRealSlice (W.map (φ.toLinearMap.restrictScalars ℝ)) := by
  refine ⟨((φ.restrictScalars ℝ).isMaximalTotallyReal_map_iff
    (LinearMap.ext fun z ↦ (φ.map_smul Complex.I z).symm)).mpr hW.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  change (gℂ' (φ x) (φ y)).im = 0; rw [hφ x y]; exact hW.2 x hx y hy

end IsRealSlice

/-- Negating a complex bilinear form preserves the real-slice condition on `W`. -/
theorem isRealSlice_neg_iff {gℂ : LinearMap.BilinForm ℂ E} {W : Submodule ℝ E} :
    (-gℂ).IsRealSlice W ↔ gℂ.IsRealSlice W :=
  ⟨fun h ↦ neg_neg gℂ ▸ h.neg, IsRealSlice.neg⟩

/-- The `ℝ`-bilinear form `(x, y) ↦ (gℂ x y).re` induced by `gℂ` on an `ℝ`-subspace `W ⊆ E`. -/
def realSliceForm (gℂ : LinearMap.BilinForm ℂ E) (W : Submodule ℝ E) :
    LinearMap.BilinForm ℝ W where
  toFun x :=
    { toFun y := (gℂ x y).re
      map_add' _ _ := by simp
      map_smul' r y := by
        change (gℂ x (r • (y : E))).re = r * (gℂ x y).re
        rw [← IsScalarTower.algebraMap_smul ℂ r (y : E), map_smul]; simp }
  map_add' _ _ := by ext y; simp
  map_smul' r x := by
    ext y; change (gℂ (r • (x : E)) y).re = r * (gℂ x y).re
    rw [← IsScalarTower.algebraMap_smul ℂ r (x : E), map_smul₂]; simp

/-- Definitional evaluation formula for `LinearMap.BilinForm.realSliceForm`. -/
theorem realSliceForm_def (gℂ : LinearMap.BilinForm ℂ E) (W : Submodule ℝ E) (x y : W) :
    gℂ.realSliceForm W x y = (gℂ x y).re := by rfl

@[simp, grind =]
theorem realSliceForm_apply (gℂ : LinearMap.BilinForm ℂ E) (W : Submodule ℝ E) (x y : W) :
    gℂ.realSliceForm W x y = (gℂ x y).re := by rfl

@[simp]
theorem realSliceForm_neg (gℂ : LinearMap.BilinForm ℂ E) (W : Submodule ℝ E) :
    (-gℂ).realSliceForm W = -gℂ.realSliceForm W := by ext x y; simp

/-- On a real slice `W`, casting `gℂ.realSliceForm W x y` to `ℂ` recovers `gℂ x y`. -/
theorem IsRealSlice.coe_realSliceForm_apply {gℂ : LinearMap.BilinForm ℂ E} {W : Submodule ℝ E}
    (hW : gℂ.IsRealSlice W) (x y : W) :
    ((gℂ.realSliceForm W x y : ℝ) : ℂ) = gℂ x y := by
  apply Complex.ext
  · simp
  · simpa using (hW.im_apply_eq_zero x.2 y.2).symm

/-- Restricting a symmetric complex bilinear form via `realSliceForm` yields a symmetric real
bilinear form. -/
theorem IsSymm.realSliceForm {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    (W : Submodule ℝ E) : (gℂ.realSliceForm W).IsSymm where
  eq x y := by simp [hgℂ.eq x y]

/-- If `gℂ` is nondegenerate and `W` is a real slice of `gℂ`, then `gℂ.realSliceForm W` is
nondegenerate (in arbitrary dimension, without requiring symmetry or finite-dimensionality). -/
theorem Nondegenerate.realSliceForm {gℂ : LinearMap.BilinForm ℂ E} (hgℂ_nd : gℂ.Nondegenerate)
    {W : Submodule ℝ E} (hW : gℂ.IsRealSlice W) :
    (gℂ.realSliceForm W).Nondegenerate := by
  have hspan : ∀ z : E, ∃ a ∈ W, ∃ b ∈ W, z = a + Complex.I • b := fun z ↦ by
    obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ :=
      Submodule.mem_sup.mp (hW.isMaximalTotallyReal.sup_eq_top ▸ Submodule.mem_top (x := z))
    exact ⟨a, ha, b, hb, rfl⟩
  refine ⟨fun x hx ↦ Subtype.ext <| hgℂ_nd.1 x fun z ↦ ?_,
    fun y hy ↦ Subtype.ext <| hgℂ_nd.2 y fun z ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := hspan z
    have hxa : gℂ x a = 0 := by
      rw [← hW.coe_realSliceForm_apply x ⟨a, ha⟩, hx ⟨a, ha⟩, Complex.ofReal_zero]
    have hxb : gℂ x b = 0 := by
      rw [← hW.coe_realSliceForm_apply x ⟨b, hb⟩, hx ⟨b, hb⟩, Complex.ofReal_zero]
    simp [hxa, hxb]
  · obtain ⟨a, ha, b, hb, rfl⟩ := hspan z
    have hay : gℂ a y = 0 := by
      rw [← hW.coe_realSliceForm_apply ⟨a, ha⟩ y, hy ⟨a, ha⟩, Complex.ofReal_zero]
    have hby : gℂ b y = 0 := by
      rw [← hW.coe_realSliceForm_apply ⟨b, hb⟩ y, hy ⟨b, hb⟩, Complex.ofReal_zero]
    simp [hay, hby]

/-- Canonical complexification isometry equivalence between `(ℂ ⊗[ℝ] W, (gℂ.realSliceForm W)_ℂ)`
and `(E, gℂ)` for any real slice `W` of `gℂ`. -/
noncomputable def IsRealSlice.baseChangeIsometryEquiv {gℂ : LinearMap.BilinForm ℂ E}
    {W : Submodule ℝ E} (hW : gℂ.IsRealSlice W) :
    ((gℂ.realSliceForm W).baseChange ℂ).IsometryEquiv gℂ :=
  (W.subtype.isBaseChange_complex_of_isMaximalTotallyReal Subtype.val_injective
    (by simpa [Submodule.range_subtype] using hW.isMaximalTotallyReal)).bilinFormIsometryEquiv
    (gℂ.realSliceForm W) gℂ fun x y ↦ (hW.coe_realSliceForm_apply x y).symm

/-- For a real slice `W` of `gℂ`, `gℂ.realSliceForm W` is nondegenerate iff `gℂ` is. -/
theorem nondegenerate_realSliceForm_iff {gℂ : LinearMap.BilinForm ℂ E} {W : Submodule ℝ E}
    (hW : gℂ.IsRealSlice W) :
    (gℂ.realSliceForm W).Nondegenerate ↔ gℂ.Nondegenerate := by
  refine ⟨fun hnd ↦ ?_, fun hnd ↦ hnd.realSliceForm hW⟩
  have hbc : ((gℂ.realSliceForm W).baseChange ℂ).Nondegenerate := hnd.baseChange ℂ
  let e := hW.baseChangeIsometryEquiv
  refine ⟨fun x hx ↦ e.symm.injective (map_zero e.symm ▸ hbc.1 (e.symm x) fun w ↦ ?_),
    fun y hy ↦ e.symm.injective (map_zero e.symm ▸ hbc.2 (e.symm y) fun w ↦ ?_)⟩
  · have hw := (e.map_app w (e.symm x)).symm
    have hx' : e (e.symm x) = x := e.apply_symm_apply x
    rw [hx', hx (e w)] at hw; exact hw
  · have hw := (e.map_app (e.symm y) w).symm
    have hy' : e (e.symm y) = y := e.apply_symm_apply y
    rw [hy', hy (e w)] at hw; exact hw

/-- **Conjugation identity for real slices**: for any real slice `W` of `gℂ` with intrinsic
conjugation `σ = PaperLib.IsMaximalTotallyReal.conjugation hW.isMaximalTotallyReal`,
`gℂ (σ z) (σ w) = star (gℂ z w)`. -/
theorem IsRealSlice.apply_conjugation {gℂ : LinearMap.BilinForm ℂ E} {W : Submodule ℝ E}
    (hW : gℂ.IsRealSlice W) (z w : E) :
    gℂ (PaperLib.IsMaximalTotallyReal.conjugation hW.isMaximalTotallyReal z)
        (PaperLib.IsMaximalTotallyReal.conjugation hW.isMaximalTotallyReal w) =
      star (gℂ z w) := by
  obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ :=
    Submodule.mem_sup.mp (hW.isMaximalTotallyReal.sup_eq_top ▸ Submodule.mem_top (x := z))
  obtain ⟨c, hc, _, ⟨d, hd, rfl⟩, rfl⟩ :=
    Submodule.mem_sup.mp (hW.isMaximalTotallyReal.sup_eq_top ▸ Submodule.mem_top (x := w))
  change gℂ (PaperLib.IsMaximalTotallyReal.conjugation hW.isMaximalTotallyReal (a + Complex.I • b))
      (PaperLib.IsMaximalTotallyReal.conjugation hW.isMaximalTotallyReal (c + Complex.I • d)) =
    star (gℂ (a + Complex.I • b) (c + Complex.I • d))
  rw [PaperLib.IsMaximalTotallyReal.conjugation_add_I_smul_of_mem hW.isMaximalTotallyReal ha hb,
    PaperLib.IsMaximalTotallyReal.conjugation_add_I_smul_of_mem hW.isMaximalTotallyReal hc hd]
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, smul_left, smul_right,
    star_add, star_mul, Complex.star_def, Complex.conj_I,
    Complex.conj_eq_iff_im.mpr (hW.im_apply_eq_zero ha hc),
    Complex.conj_eq_iff_im.mpr (hW.im_apply_eq_zero ha hd),
    Complex.conj_eq_iff_im.mpr (hW.im_apply_eq_zero hb hc),
    Complex.conj_eq_iff_im.mpr (hW.im_apply_eq_zero hb hd)]
  ring

/-- Characterization of `IsRealSlice` among maximal totally real subspaces via conjugation. -/
theorem isRealSlice_iff_apply_conjugation {gℂ : LinearMap.BilinForm ℂ E} {W : Submodule ℝ E}
    (hW : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) W) :
    gℂ.IsRealSlice W ↔
      ∀ z w : E,
        gℂ (PaperLib.IsMaximalTotallyReal.conjugation hW z)
            (PaperLib.IsMaximalTotallyReal.conjugation hW w) =
          star (gℂ z w) := by
  refine ⟨fun h ↦ h.apply_conjugation, fun h ↦ ⟨hW, fun x hx y hy ↦ ?_⟩⟩
  have hxy := h x y
  rw [PaperLib.IsMaximalTotallyReal.conjugation_apply_of_mem hW hx,
    PaperLib.IsMaximalTotallyReal.conjugation_apply_of_mem hW hy] at hxy
  exact Complex.conj_eq_iff_im.mp hxy.symm

/-- Converse conjugation criterion (compatible real scalar action): if `σ` is a conjugate-linear
involution satisfying `gℂ (σ z) (σ w) = star (gℂ z w)`, then
`(PaperLib.LinearMap.toRealLinearMap σ).fixedSubmodule` is a real slice of `gℂ`. -/
theorem isRealSlice_fixedSubmodule {gℂ : LinearMap.BilinForm ℂ E}
    {σ : E →ₛₗ[starRingEnd ℂ] E} (hσ : Function.Involutive σ)
    (hgσ : ∀ z w : E, gℂ (σ z) (σ w) = star (gℂ z w)) :
    gℂ.IsRealSlice (PaperLib.LinearMap.toRealLinearMap σ).fixedSubmodule := by
  refine ⟨(PaperLib.isAntiCommutingInvolution_toRealLinearMap
      hσ).isMaximalTotallyReal_fixedSubmodule
    (TauCeti.lsmul_I_comp_lsmul_I E), fun x hx y hy ↦ ?_⟩
  have hx' : σ x = x := by
    simpa only [PaperLib.LinearMap.toRealLinearMap_apply] using
      LinearMap.mem_fixedSubmodule_iff.mp hx
  have hy' : σ y = y := by
    simpa only [PaperLib.LinearMap.toRealLinearMap_apply] using
      LinearMap.mem_fixedSubmodule_iff.mp hy
  have hxy := hgσ x y; rw [hx', hy'] at hxy; exact Complex.conj_eq_iff_im.mp hxy.symm

end RealSlice

section RealPointsSlice

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Converse conjugation criterion (`TauCeti.realPoints` form): if `σ : E →ₛₗ[starRingEnd ℂ] E` is
a conjugate-linear involution satisfying `gℂ (σ z) (σ w) = star (gℂ z w)`, then its fixed real
subspace `TauCeti.realPoints σ` satisfies `gℂ.IsRealSlice`. -/
theorem isRealSlice_realPoints {gℂ : LinearMap.BilinForm ℂ E}
    {σ : E →ₛₗ[starRingEnd ℂ] E} (hσ : Function.Involutive σ)
    (hgσ : ∀ z w : E, gℂ (σ z) (σ w) = star (gℂ z w)) :
    gℂ.IsRealSlice (TauCeti.realPoints σ) := by
  have heq : TauCeti.realPoints σ = (PaperLib.LinearMap.toRealLinearMap σ).fixedSubmodule := by
    ext v; rw [TauCeti.mem_realPoints, LinearMap.mem_fixedSubmodule_iff,
      PaperLib.LinearMap.toRealLinearMap_apply]
  exact heq ▸ isRealSlice_fixedSubmodule hσ hgσ

end RealPointsSlice

section CompactRealSlice

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]

/-- An `ℝ`-subspace `W ⊆ E` is a **compact real slice** of `gℂ` if `W` is a real slice on which the
restricted real bilinear form `gℂ.realSliceForm W` is positive definite. -/
def IsCompactRealSlice (gℂ : LinearMap.BilinForm ℂ E) (W : Submodule ℝ E) : Prop :=
  gℂ.IsRealSlice W ∧ (gℂ.realSliceForm W).toQuadraticMap.PosDef

/-- Definitional expansion of `LinearMap.BilinForm.IsCompactRealSlice`. -/
theorem isCompactRealSlice_def (gℂ : LinearMap.BilinForm ℂ E) (W : Submodule ℝ E) :
    gℂ.IsCompactRealSlice W =
      (gℂ.IsRealSlice W ∧ (gℂ.realSliceForm W).toQuadraticMap.PosDef) := by rfl

@[simp, grind =]
theorem isCompactRealSlice_iff {gℂ : LinearMap.BilinForm ℂ E} {W : Submodule ℝ E} :
    gℂ.IsCompactRealSlice W ↔ gℂ.IsRealSlice W ∧ (gℂ.realSliceForm W).toQuadraticMap.PosDef :=
  Iff.rfl

namespace IsCompactRealSlice

/-- A compact real slice is in particular a real slice. -/
theorem isRealSlice {gℂ : LinearMap.BilinForm ℂ E} {W : Submodule ℝ E}
    (hW : gℂ.IsCompactRealSlice W) : gℂ.IsRealSlice W := hW.1

/-- The restricted real form on a compact real slice is positive definite. -/
theorem posDef {gℂ : LinearMap.BilinForm ℂ E} {W : Submodule ℝ E}
    (hW : gℂ.IsCompactRealSlice W) : (gℂ.realSliceForm W).toQuadraticMap.PosDef := hW.2

/-- On a compact real slice `W`, `gℂ.realSliceForm W` is nondegenerate in arbitrary dimension. -/
theorem nondegenerate_realSliceForm {gℂ : LinearMap.BilinForm ℂ E} {W : Submodule ℝ E}
    (hW : gℂ.IsCompactRealSlice W) : (gℂ.realSliceForm W).Nondegenerate :=
  ⟨fun x hx ↦ Classical.byContradiction fun hne ↦ (hW.posDef x hne).ne' (hx x),
    fun y hy ↦ Classical.byContradiction fun hne ↦ (hW.posDef y hne).ne' (hy y)⟩

/-- Existence of a compact real slice forces `gℂ` to be nondegenerate in arbitrary dimension. -/
theorem nondegenerate {gℂ : LinearMap.BilinForm ℂ E} {W : Submodule ℝ E}
    (hW : gℂ.IsCompactRealSlice W) : gℂ.Nondegenerate :=
  (nondegenerate_realSliceForm_iff hW.isRealSlice).mp hW.nondegenerate_realSliceForm

/-- Transporting a compact real slice along a `ℂ`-linear equivalence preserving complex pairings
yields a compact real slice. -/
theorem map_linearEquiv {F : Type*} [AddCommGroup F] [Module ℝ F] [Module ℂ F]
    [IsScalarTower ℝ ℂ F] {gℂ : LinearMap.BilinForm ℂ E} {gℂ' : LinearMap.BilinForm ℂ F}
    {W : Submodule ℝ E} (hW : gℂ.IsCompactRealSlice W) (φ : E ≃ₗ[ℂ] F)
    (hφ : ∀ z w : E, gℂ' (φ z) (φ w) = gℂ z w) :
    gℂ'.IsCompactRealSlice (W.map (φ.toLinearMap.restrictScalars ℝ)) := by
  refine ⟨hW.isRealSlice.map_linearEquiv φ hφ, ?_⟩
  rintro ⟨_, ⟨x, hx, rfl⟩⟩ hne
  have hx0 : (⟨x, hx⟩ : W) ≠ 0 := fun h ↦ by
    have hx' : x = 0 := congrArg Subtype.val h; exact hne (Subtype.ext (by simp [hx']))
  change 0 < (gℂ' (φ x) (φ x)).re; rw [hφ x x]; exact hW.posDef ⟨x, hx⟩ hx0

end IsCompactRealSlice

/-- The sesquilinear form `(z, w) ↦ gℂ (τ z) w` associated to a maximal totally real subspace `W`
with intrinsic conjugation `τ = PaperLib.IsMaximalTotallyReal.conjugation hW`. -/
noncomputable def hermitianSesqForm (gℂ : LinearMap.BilinForm ℂ E) {W : Submodule ℝ E}
    (hW : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) W) :
    E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ :=
  LinearMap.comp (gℂ : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (PaperLib.IsMaximalTotallyReal.conjugation hW)

/-- Definitional expansion of `LinearMap.BilinForm.hermitianSesqForm`. -/
theorem hermitianSesqForm_def (gℂ : LinearMap.BilinForm ℂ E) {W : Submodule ℝ E}
    (hW : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) W) :
    gℂ.hermitianSesqForm hW =
      LinearMap.comp (gℂ : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (PaperLib.IsMaximalTotallyReal.conjugation hW) := by
  rfl

@[simp, grind =]
theorem hermitianSesqForm_apply (gℂ : LinearMap.BilinForm ℂ E) {W : Submodule ℝ E}
    (hW : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) W)
    (z w : E) :
    gℂ.hermitianSesqForm hW z w = gℂ (PaperLib.IsMaximalTotallyReal.conjugation hW z) w := by rfl

/-- When `gℂ` is symmetric, `gℂ.hermitianSesqForm hW z w` equals `gℂ w (conjugation hW z)`. -/
theorem hermitianSesqForm_apply_eq_right {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {W : Submodule ℝ E}
    (hW : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) W)
    (z w : E) :
    gℂ.hermitianSesqForm hW z w = gℂ w (PaperLib.IsMaximalTotallyReal.conjugation hW z) := by
  rw [hermitianSesqForm_apply, hgℂ.eq (PaperLib.IsMaximalTotallyReal.conjugation hW z) w]

/-- When `gℂ` is symmetric and `W` is a real slice, `gℂ.hermitianSesqForm` is Hermitian. -/
theorem IsRealSlice.conj_hermitianSesqForm_symm {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {W : Submodule ℝ E} (hW : gℂ.IsRealSlice W) (z w : E) :
    star (gℂ.hermitianSesqForm hW.isMaximalTotallyReal w z) =
      gℂ.hermitianSesqForm hW.isMaximalTotallyReal z w := by
  rw [hermitianSesqForm_apply, hermitianSesqForm_apply, ← hW.apply_conjugation,
    PaperLib.IsMaximalTotallyReal.conjugation_conjugation hW.isMaximalTotallyReal,
    hgℂ.eq w (PaperLib.IsMaximalTotallyReal.conjugation hW.isMaximalTotallyReal z)]

/-- Diagonal formula `gℂ (τ (a + i • b)) (a + i • b) = gℂ a a + gℂ b b` (`a, b ∈ W`). -/
theorem hermitianSesqForm_add_I_smul_self {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm)
    {W : Submodule ℝ E}
    (hW : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) W)
    {a b : E} (ha : a ∈ W) (hb : b ∈ W) :
    gℂ.hermitianSesqForm hW (a + Complex.I • b) (a + Complex.I • b) = gℂ a a + gℂ b b := by
  rw [hermitianSesqForm_apply,
    PaperLib.IsMaximalTotallyReal.conjugation_add_I_smul_of_mem hW ha hb]
  simp only [map_add, map_sub, LinearMap.sub_apply, smul_left, smul_right, hgℂ.eq b a]
  linear_combination (-(gℂ b b)) * Complex.I_mul_I

/-- Strict positivity of `(gℂ.hermitianSesqForm _ z z).re` on a compact real slice `W`. -/
theorem IsCompactRealSlice.re_hermitianSesqForm_self_pos {gℂ : LinearMap.BilinForm ℂ E}
    (hgℂ : gℂ.IsSymm) {W : Submodule ℝ E} (hW : gℂ.IsCompactRealSlice W) {z : E} (hz : z ≠ 0) :
    0 < (gℂ.hermitianSesqForm hW.isRealSlice.isMaximalTotallyReal z z).re := by
  obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.mp
    (hW.isRealSlice.isMaximalTotallyReal.sup_eq_top ▸ Submodule.mem_top (x := z))
  change 0 <
    (gℂ.hermitianSesqForm hW.isRealSlice.isMaximalTotallyReal
      (a + Complex.I • b) (a + Complex.I • b)).re
  rw [hermitianSesqForm_add_I_smul_self hgℂ hW.isRealSlice.isMaximalTotallyReal ha hb,
    Complex.add_re]
  have hab : (⟨a, ha⟩ : W) ≠ 0 ∨ (⟨b, hb⟩ : W) ≠ 0 := by
    by_contra! h; apply hz; change a + Complex.I • b = 0
    have ha0 : a = 0 := congrArg Subtype.val h.1
    have hb0 : b = 0 := congrArg Subtype.val h.2
    rw [ha0, hb0, smul_zero, add_zero]
  rcases hab with h | h
  · exact add_pos_of_pos_of_nonneg (hW.posDef ⟨a, ha⟩ h) (hW.posDef.nonneg ⟨b, hb⟩)
  · exact add_pos_of_nonneg_of_pos (hW.posDef.nonneg ⟨a, ha⟩) (hW.posDef ⟨b, hb⟩ h)

/-- Type synonym of `E` carrying the positive-definite Hermitian `InnerProductSpace ℂ` structure
`⟪z, w⟫_τ = gℂ (τ z) w = gℂ w (τ z)` induced by a compact real slice `W`. -/
@[ext]
structure CompactSliceSpace {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm) {W : Submodule ℝ E}
    (hW : gℂ.IsCompactRealSlice W) where
  /-- Underlying vector in `E`. -/
  val : E

namespace CompactSliceSpace

variable {gℂ : LinearMap.BilinForm ℂ E} {hgℂ : gℂ.IsSymm} {W : Submodule ℝ E}
  {hW : gℂ.IsCompactRealSlice W}

instance : AddCommGroup (CompactSliceSpace hgℂ hW) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  nsmul_zero _ := by ext; exact zero_smul ℕ _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' _ _ := by ext; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext; exact SubNegMonoid.zsmul_neg' _ _

instance : Module ℂ (CompactSliceSpace hgℂ hW) where
  smul c x := ⟨c • x.val⟩
  one_smul _ := by ext; exact one_smul ℂ _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul ℂ _

@[simp] theorem val_zero : (0 : CompactSliceSpace hgℂ hW).val = 0 := rfl

@[simp] theorem val_add (x y : CompactSliceSpace hgℂ hW) : (x + y).val = x.val + y.val := rfl

@[simp] theorem val_neg (x : CompactSliceSpace hgℂ hW) : (-x).val = -x.val := rfl

@[simp] theorem val_sub (x y : CompactSliceSpace hgℂ hW) : (x - y).val = x.val - y.val := rfl

@[simp] theorem val_smul (c : ℂ) (x : CompactSliceSpace hgℂ hW) : (c • x).val = c • x.val := rfl

/-- Canonical `ℂ`-linear equivalence between `E` and `CompactSliceSpace hgℂ hW`. -/
def equiv (hgℂ : gℂ.IsSymm) (hW : gℂ.IsCompactRealSlice W) :
    E ≃ₗ[ℂ] CompactSliceSpace hgℂ hW where
  toFun z := ⟨z⟩
  invFun x := x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem val_equiv (z : E) : (equiv hgℂ hW z).val = z := by rfl

@[simp] theorem equiv_symm_apply (x : CompactSliceSpace hgℂ hW) :
    (equiv hgℂ hW).symm x = x.val := by rfl

instance [FiniteDimensional ℂ E] : FiniteDimensional ℂ (CompactSliceSpace hgℂ hW) :=
  Module.Finite.equiv (equiv hgℂ hW)

/-- `InnerProductSpace.Core ℂ` structure on `CompactSliceSpace hgℂ hW`. -/
@[instance_reducible]
noncomputable def innerCore (hgℂ : gℂ.IsSymm) (hW : gℂ.IsCompactRealSlice W) :
    InnerProductSpace.Core ℂ (CompactSliceSpace hgℂ hW) where
  inner x y := gℂ.hermitianSesqForm hW.isRealSlice.isMaximalTotallyReal x.val y.val
  conj_inner_symm x y := hW.isRealSlice.conj_hermitianSesqForm_symm hgℂ x.val y.val
  re_inner_nonneg x := by
    by_cases hx : x.val = 0; · simp [hx]
    exact (hW.re_hermitianSesqForm_self_pos hgℂ hx).le
  definite x hx := by
    ext; by_contra hne
    have hpos := hW.re_hermitianSesqForm_self_pos hgℂ hne
    have hre : (gℂ.hermitianSesqForm hW.isRealSlice.isMaximalTotallyReal x.val x.val).re = 0 := by
      simpa using congrArg Complex.re hx
    linarith
  add_left x y z := by
    change gℂ.hermitianSesqForm hW.isRealSlice.isMaximalTotallyReal (x.val + y.val) z.val = _
    simp
  smul_left x y c := by
    change gℂ.hermitianSesqForm hW.isRealSlice.isMaximalTotallyReal (c • x.val) y.val = _
    simp

noncomputable instance : NormedAddCommGroup (CompactSliceSpace hgℂ hW) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore hgℂ hW)

noncomputable instance : InnerProductSpace ℂ (CompactSliceSpace hgℂ hW) :=
  InnerProductSpace.ofCore (innerCore hgℂ hW).toCore

@[simp, grind =]
theorem inner_apply (x y : CompactSliceSpace hgℂ hW) :
    @inner ℂ (CompactSliceSpace hgℂ hW) _ x y =
      gℂ (PaperLib.IsMaximalTotallyReal.conjugation hW.isRealSlice.isMaximalTotallyReal x.val)
        y.val := by
  change gℂ.hermitianSesqForm hW.isRealSlice.isMaximalTotallyReal x.val y.val = _
  rw [hermitianSesqForm_apply]

/-- Alternate symmetric form of the Hermitian inner product: `⟪x, y⟫_τ = gℂ y.val (τ x.val)`. -/
theorem inner_apply_eq_right (x y : CompactSliceSpace hgℂ hW) :
    @inner ℂ (CompactSliceSpace hgℂ hW) _ x y =
      gℂ y.val
        (PaperLib.IsMaximalTotallyReal.conjugation hW.isRealSlice.isMaximalTotallyReal x.val) := by
  rw [inner_apply, hgℂ.eq]

end CompactSliceSpace

/-- Three `ℝ`-subspaces `(V, V', W)` of `(E, gℂ)` form a **compatible real-slice triple** if `V` and
`V'` are real slices, `W` is a compact real slice, and the three subspaces are pairwise compatible
real forms. -/
def IsCompatibleRealSliceTriple (gℂ : LinearMap.BilinForm ℂ E)
    (V V' W : Submodule ℝ E) : Prop :=
  gℂ.IsRealSlice V ∧ gℂ.IsRealSlice V' ∧ gℂ.IsCompactRealSlice W ∧
    Submodule.AreCompatibleRealForms V V' ∧
    Submodule.AreCompatibleRealForms V W ∧
    Submodule.AreCompatibleRealForms V' W

/-- Definitional expansion of `LinearMap.BilinForm.IsCompatibleRealSliceTriple`. -/
theorem isCompatibleRealSliceTriple_def (gℂ : LinearMap.BilinForm ℂ E)
    (V V' W : Submodule ℝ E) :
    gℂ.IsCompatibleRealSliceTriple V V' W =
      (gℂ.IsRealSlice V ∧ gℂ.IsRealSlice V' ∧ gℂ.IsCompactRealSlice W ∧
        Submodule.AreCompatibleRealForms V V' ∧
        Submodule.AreCompatibleRealForms V W ∧
        Submodule.AreCompatibleRealForms V' W) := by rfl

@[simp, grind =]
theorem isCompatibleRealSliceTriple_iff {gℂ : LinearMap.BilinForm ℂ E}
    {V V' W : Submodule ℝ E} :
    gℂ.IsCompatibleRealSliceTriple V V' W ↔
      gℂ.IsRealSlice V ∧ gℂ.IsRealSlice V' ∧ gℂ.IsCompactRealSlice W ∧
        Submodule.AreCompatibleRealForms V V' ∧
        Submodule.AreCompatibleRealForms V W ∧
        Submodule.AreCompatibleRealForms V' W := Iff.rfl

/-- Swapping the first two real slices preserves `IsCompatibleRealSliceTriple`. -/
theorem IsCompatibleRealSliceTriple.symm_first_two {gℂ : LinearMap.BilinForm ℂ E}
    {V V' W : Submodule ℝ E} (h : gℂ.IsCompatibleRealSliceTriple V V' W) :
    gℂ.IsCompatibleRealSliceTriple V' V W :=
  ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.1.symm, h.2.2.2.2.2, h.2.2.2.2.1⟩

end CompactRealSlice



section SkewAdjointTraceForm

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The complex trace bilinear form `(X, Y) ↦ -(1 / 2) * tr_ℂ (X ∘ Y)` on
`skewAdjointLieSubalgebra gℂ`. -/
noncomputable def skewAdjointTraceForm (gℂ : LinearMap.BilinForm ℂ E) :
    LinearMap.BilinForm ℂ (skewAdjointLieSubalgebra gℂ) where
  toFun X :=
    { toFun Y := -(1 / 2 : ℂ) * LinearMap.trace ℂ E ((X : E →ₗ[ℂ] E) ∘ₗ (Y : E →ₗ[ℂ] E))
      map_add' _ _ := by simp [LinearMap.comp_add, mul_add]
      map_smul' _ _ := by simp [LinearMap.comp_smul]; ring }
  map_add' _ _ := by ext Y; simp [LinearMap.add_comp, mul_add]
  map_smul' _ _ := by ext Y; simp [LinearMap.smul_comp]; ring

/-- Definitional formula for `LinearMap.BilinForm.skewAdjointTraceForm`. -/
theorem skewAdjointTraceForm_def (gℂ : LinearMap.BilinForm ℂ E)
    (X Y : skewAdjointLieSubalgebra gℂ) :
    skewAdjointTraceForm gℂ X Y =
      -(1 / 2 : ℂ) * LinearMap.trace ℂ E ((X : E →ₗ[ℂ] E) ∘ₗ (Y : E →ₗ[ℂ] E)) := by rfl

@[simp, grind =]
theorem skewAdjointTraceForm_apply (gℂ : LinearMap.BilinForm ℂ E)
    (X Y : skewAdjointLieSubalgebra gℂ) :
    skewAdjointTraceForm gℂ X Y =
      -(1 / 2 : ℂ) * LinearMap.trace ℂ E ((X : E →ₗ[ℂ] E) ∘ₗ (Y : E →ₗ[ℂ] E)) := by rfl

/-- The trace bilinear form on `skewAdjointLieSubalgebra gℂ` is symmetric in arbitrary dimension. -/
theorem isSymm_skewAdjointTraceForm (gℂ : LinearMap.BilinForm ℂ E) :
    (skewAdjointTraceForm gℂ).IsSymm where
  eq X Y := by
    rw [skewAdjointTraceForm_apply, skewAdjointTraceForm_apply]
    let f : Module.End ℂ E := X.1
    let g : Module.End ℂ E := Y.1
    have htr : LinearMap.trace ℂ E (f ∘ₗ g) = LinearMap.trace ℂ E (g ∘ₗ f) :=
      LinearMap.trace_mul_comm ℂ f g
    rw [htr]

end SkewAdjointTraceForm

section SkewAdjointRealForms

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]

/-- Operator conjugation `X ↦ σ_V ∘ X ∘ σ_V` preserves `skewAdjointLieSubalgebra gℂ`. -/
theorem IsRealSlice.conjEnd_mem_skewAdjointLieSubalgebra {gℂ : LinearMap.BilinForm ℂ E}
    {V : Submodule ℝ E} (hV : gℂ.IsRealSlice V) {X : Module.End ℂ E}
    (hX : X ∈ skewAdjointLieSubalgebra gℂ) :
    PaperLib.IsMaximalTotallyReal.conjEnd hV.isMaximalTotallyReal X ∈
      skewAdjointLieSubalgebra gℂ := by
  change PaperLib.IsMaximalTotallyReal.conjEnd hV.isMaximalTotallyReal X ∈ gℂ.skewAdjointSubmodule
  rw [LinearMap.mem_skewAdjointSubmodule]
  intro z w
  simp only [Pi.neg_apply, PaperLib.IsMaximalTotallyReal.conjEnd_apply, map_neg]
  have hw := hV.apply_conjugation
    (X (PaperLib.IsMaximalTotallyReal.conjugation hV.isMaximalTotallyReal z))
    (PaperLib.IsMaximalTotallyReal.conjugation hV.isMaximalTotallyReal w)
  rw [PaperLib.IsMaximalTotallyReal.conjugation_conjugation hV.isMaximalTotallyReal] at hw
  rw [hw, skewAdjointLieSubalgebra.apply_left ⟨X, hX⟩, star_neg, ← hV.apply_conjugation,
    PaperLib.IsMaximalTotallyReal.conjugation_conjugation hV.isMaximalTotallyReal]

/-- Restricted conjugate-linear involution `X ↦ σ_V ∘ X ∘ σ_V` on `skewAdjointLieSubalgebra gℂ`. -/
noncomputable def skewAdjointConj {gℂ : LinearMap.BilinForm ℂ E} {V : Submodule ℝ E}
    (hV : gℂ.IsRealSlice V) :
    skewAdjointLieSubalgebra gℂ →ₛₗ[starRingEnd ℂ] skewAdjointLieSubalgebra gℂ where
  toFun X :=
    ⟨PaperLib.IsMaximalTotallyReal.conjEnd hV.isMaximalTotallyReal X.1,
      hV.conjEnd_mem_skewAdjointLieSubalgebra X.2⟩
  map_add' X Y :=
    Subtype.ext (PaperLib.IsMaximalTotallyReal.conjEnd_add hV.isMaximalTotallyReal X.1 Y.1)
  map_smul' c X :=
    Subtype.ext (PaperLib.IsMaximalTotallyReal.conjEnd_smul hV.isMaximalTotallyReal c X.1)

/-- Definitional underlying endomorphism of `skewAdjointConj hV X`. -/
theorem skewAdjointConj_def {gℂ : LinearMap.BilinForm ℂ E} {V : Submodule ℝ E}
    (hV : gℂ.IsRealSlice V) (X : skewAdjointLieSubalgebra gℂ) :
    (skewAdjointConj hV X : Module.End ℂ E) =
      PaperLib.IsMaximalTotallyReal.conjEnd hV.isMaximalTotallyReal X.1 := by rfl

@[simp, grind =]
theorem coe_skewAdjointConj_apply {gℂ : LinearMap.BilinForm ℂ E} {V : Submodule ℝ E}
    (hV : gℂ.IsRealSlice V) (X : skewAdjointLieSubalgebra gℂ) :
    (skewAdjointConj hV X : Module.End ℂ E) =
      PaperLib.IsMaximalTotallyReal.conjEnd hV.isMaximalTotallyReal X.1 := by rfl

@[simp]
theorem skewAdjointConj_skewAdjointConj {gℂ : LinearMap.BilinForm ℂ E} {V : Submodule ℝ E}
    (hV : gℂ.IsRealSlice V) (X : skewAdjointLieSubalgebra gℂ) :
    skewAdjointConj hV (skewAdjointConj hV X) = X :=
  Subtype.ext (PaperLib.IsMaximalTotallyReal.conjEnd_conjEnd hV.isMaximalTotallyReal X.1)

/-- `skewAdjointConj hV` is involutive on `skewAdjointLieSubalgebra gℂ`. -/
theorem skewAdjointConj_involutive {gℂ : LinearMap.BilinForm ℂ E} {V : Submodule ℝ E}
    (hV : gℂ.IsRealSlice V) : Function.Involutive (skewAdjointConj hV) :=
  skewAdjointConj_skewAdjointConj hV

@[simp]
theorem skewAdjointConj_lie {gℂ : LinearMap.BilinForm ℂ E} {V : Submodule ℝ E}
    (hV : gℂ.IsRealSlice V) (X Y : skewAdjointLieSubalgebra gℂ) :
    skewAdjointConj hV ⁅X, Y⁆ = ⁅skewAdjointConj hV X, skewAdjointConj hV Y⁆ := by
  apply Subtype.ext
  change PaperLib.IsMaximalTotallyReal.conjEnd hV.isMaximalTotallyReal (X.1 * Y.1 - Y.1 * X.1) =
    PaperLib.IsMaximalTotallyReal.conjEnd hV.isMaximalTotallyReal X.1 *
        PaperLib.IsMaximalTotallyReal.conjEnd hV.isMaximalTotallyReal Y.1 -
      PaperLib.IsMaximalTotallyReal.conjEnd hV.isMaximalTotallyReal Y.1 *
        PaperLib.IsMaximalTotallyReal.conjEnd hV.isMaximalTotallyReal X.1
  rw [PaperLib.IsMaximalTotallyReal.conjEnd_sub, PaperLib.IsMaximalTotallyReal.conjEnd_mul,
    PaperLib.IsMaximalTotallyReal.conjEnd_mul]

/-- The real Lie subalgebra `{X ∈ 𝔬(E, gℂ) | ∀ v ∈ V, X v ∈ V}` inside `skewAdjointLieSubalgebra gℂ`
consisting of complex skew-adjoint endomorphisms preserving `V`. -/
def skewAdjointRealLieSubalgebra (gℂ : LinearMap.BilinForm ℂ E) (V : Submodule ℝ E) :
    LieSubalgebra ℝ (skewAdjointLieSubalgebra gℂ) where
  carrier := {X : skewAdjointLieSubalgebra gℂ | ∀ v ∈ V, (X : E →ₗ[ℂ] E) v ∈ V}
  add_mem' {X Y} hX hY v hv := V.add_mem (hX v hv) (hY v hv)
  zero_mem' _ _ := V.zero_mem
  smul_mem' r {X} hX v hv := by
    change ((r • X : skewAdjointLieSubalgebra gℂ) : E →ₗ[ℂ] E) v ∈ V
    have hsmul : ((r • X : skewAdjointLieSubalgebra gℂ) : E →ₗ[ℂ] E) v =
        r • (X : E →ₗ[ℂ] E) v := by
      rw [← IsScalarTower.algebraMap_smul ℂ r X,
        ← IsScalarTower.algebraMap_smul ℂ r ((X : E →ₗ[ℂ] E) v)]
      rfl
    rw [hsmul]; exact V.smul_mem r (hX v hv)
  lie_mem' {X Y} hX hY v hv := V.sub_mem (hX _ (hY v hv)) (hY _ (hX v hv))

@[simp, grind =]
theorem mem_skewAdjointRealLieSubalgebra_iff {gℂ : LinearMap.BilinForm ℂ E} {V : Submodule ℝ E}
    {X : skewAdjointLieSubalgebra gℂ} :
    X ∈ skewAdjointRealLieSubalgebra gℂ V ↔ ∀ v ∈ V, (X : E →ₗ[ℂ] E) v ∈ V := by rfl

/-- Membership in `skewAdjointRealLieSubalgebra gℂ V` iff fixed by `skewAdjointConj hV`. -/
theorem IsRealSlice.mem_skewAdjointRealLieSubalgebra_iff_conj {gℂ : LinearMap.BilinForm ℂ E}
    {V : Submodule ℝ E} (hV : gℂ.IsRealSlice V) {X : skewAdjointLieSubalgebra gℂ} :
    X ∈ skewAdjointRealLieSubalgebra gℂ V ↔ skewAdjointConj hV X = X := by
  rw [mem_skewAdjointRealLieSubalgebra_iff,
    PaperLib.IsMaximalTotallyReal.mapsTo_iff_conjEnd_eq_self hV.isMaximalTotallyReal,
    Subtype.ext_iff, coe_skewAdjointConj_apply]

/-- For a real slice `V`, `skewAdjointRealLieSubalgebra gℂ V` is the fixed submodule of
`PaperLib.LinearMap.toRealLinearMap (skewAdjointConj hV)`. -/
theorem IsRealSlice.toSubmodule_skewAdjointRealLieSubalgebra_eq_fixed {gℂ : LinearMap.BilinForm ℂ E}
    {V : Submodule ℝ E} (hV : gℂ.IsRealSlice V) :
    (skewAdjointRealLieSubalgebra gℂ V : Submodule ℝ (skewAdjointLieSubalgebra gℂ)) =
      (PaperLib.LinearMap.toRealLinearMap (skewAdjointConj hV)).fixedSubmodule := by
  ext X
  rw [LieSubalgebra.mem_toSubmodule, hV.mem_skewAdjointRealLieSubalgebra_iff_conj,
    LinearMap.mem_fixedSubmodule_iff, PaperLib.LinearMap.toRealLinearMap_apply]

/-- For a real slice `V`, `skewAdjointRealLieSubalgebra gℂ V` is maximal totally real inside
`skewAdjointLieSubalgebra gℂ`. -/
theorem IsRealSlice.isMaximalTotallyReal_skewAdjointRealLieSubalgebra
    {gℂ : LinearMap.BilinForm ℂ E} {V : Submodule ℝ E} (hV : gℂ.IsRealSlice V) :
    TauCeti.IsMaximalTotallyReal
      ((LinearMap.lsmul ℂ (skewAdjointLieSubalgebra gℂ) Complex.I).restrictScalars ℝ)
      (skewAdjointRealLieSubalgebra gℂ V : Submodule ℝ (skewAdjointLieSubalgebra gℂ)) := by
  rw [hV.toSubmodule_skewAdjointRealLieSubalgebra_eq_fixed]
  exact (PaperLib.isAntiCommutingInvolution_toRealLinearMap (E := skewAdjointLieSubalgebra gℂ)
    (skewAdjointConj_involutive hV)).isMaximalTotallyReal_fixedSubmodule
    (TauCeti.lsmul_I_comp_lsmul_I (skewAdjointLieSubalgebra gℂ))

/-- The conjugation associated to `skewAdjointRealLieSubalgebra gℂ V` is `skewAdjointConj hV`. -/
theorem IsRealSlice.conjugation_skewAdjointRealLieSubalgebra {gℂ : LinearMap.BilinForm ℂ E}
    {V : Submodule ℝ E} (hV : gℂ.IsRealSlice V) :
    PaperLib.IsMaximalTotallyReal.conjugation
      hV.isMaximalTotallyReal_skewAdjointRealLieSubalgebra = skewAdjointConj hV :=
  (PaperLib.IsMaximalTotallyReal.conjugation_unique
    hV.isMaximalTotallyReal_skewAdjointRealLieSubalgebra
    (skewAdjointConj hV) fun _ hX ↦ hV.mem_skewAdjointRealLieSubalgebra_iff_conj.mp hX).symm

/-- Canonical `ℝ`-Lie algebra isomorphism between `{X ∈ 𝔬(E, gℂ) | X(V) ⊆ V}` and the real
orthogonal Lie algebra `𝔬(V, gℂ.realSliceForm V)` for any real slice `V` of `gℂ`. -/
noncomputable def skewAdjointRealLieEquiv {gℂ : LinearMap.BilinForm ℂ E} {V : Submodule ℝ E}
    (hV : gℂ.IsRealSlice V) :
    skewAdjointRealLieSubalgebra gℂ V ≃ₗ⁅ℝ⁆ skewAdjointLieSubalgebra (gℂ.realSliceForm V) := by
  have hibc : IsBaseChange ℂ V.subtype :=
    V.subtype.isBaseChange_complex_of_isMaximalTotallyReal Subtype.val_injective
      (by simpa [Submodule.range_subtype] using hV.isMaximalTotallyReal)
  refine
    { toFun := fun X ↦
        ⟨((X.1 : E →ₗ[ℂ] E).restrictScalars ℝ).restrict
            (mem_skewAdjointRealLieSubalgebra_iff.mp X.2), by
          change _ ∈ (gℂ.realSliceForm V).skewAdjointSubmodule
          rw [LinearMap.mem_skewAdjointSubmodule]
          intro x y
          rw [realSliceForm_apply, Pi.neg_apply, map_neg, realSliceForm_apply]
          exact (congrArg Complex.re (skewAdjointLieSubalgebra.apply_left X.1 x y)).trans
            (Complex.neg_re _)⟩
      invFun := fun A ↦
        ⟨⟨hibc.lift (V.subtype.comp A.1), by
          change _ ∈ gℂ.skewAdjointSubmodule
          rw [LinearMap.mem_skewAdjointSubmodule]
          have hVpair : ∀ a ∈ V, ∀ b ∈ V,
              gℂ (hibc.lift (V.subtype.comp A.1) a) b =
                -gℂ a (hibc.lift (V.subtype.comp A.1) b) := fun a ha b hb ↦ by
            have ha' : hibc.lift (V.subtype.comp A.1) a = A.1 ⟨a, ha⟩ :=
              hibc.lift_eq (V.subtype.comp A.1) ⟨a, ha⟩
            have hb' : hibc.lift (V.subtype.comp A.1) b = A.1 ⟨b, hb⟩ :=
              hibc.lift_eq (V.subtype.comp A.1) ⟨b, hb⟩
            rw [ha', hb', ← hV.coe_realSliceForm_apply (A.1 ⟨a, ha⟩) ⟨b, hb⟩,
              ← hV.coe_realSliceForm_apply ⟨a, ha⟩ (A.1 ⟨b, hb⟩),
              skewAdjointLieSubalgebra.apply_left A ⟨a, ha⟩ ⟨b, hb⟩, Complex.ofReal_neg]
          intro z w
          simp only [Pi.neg_apply, map_neg]
          obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.mp
            (hV.isMaximalTotallyReal.sup_eq_top ▸ Submodule.mem_top (x := z))
          obtain ⟨c, hc, _, ⟨d, hd, rfl⟩, rfl⟩ := Submodule.mem_sup.mp
            (hV.isMaximalTotallyReal.sup_eq_top ▸ Submodule.mem_top (x := w))
          change gℂ (hibc.lift (V.subtype.comp A.1) (a + Complex.I • b)) (c + Complex.I • d) =
            -gℂ (a + Complex.I • b) (hibc.lift (V.subtype.comp A.1) (c + Complex.I • d))
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            hVpair a ha c hc, hVpair a ha d hd, hVpair b hb c hc, hVpair b hb d hd]
          ring⟩, fun v hv ↦ by
          change hibc.lift (V.subtype.comp A.1) (V.subtype ⟨v, hv⟩) ∈ V
          rw [hibc.lift_eq]; exact (A.1 ⟨v, hv⟩).2⟩
      map_add' := fun _ _ ↦ by ext v; rfl
      map_smul' := fun r X ↦ by
        ext v
        have h1 : (r • X : skewAdjointRealLieSubalgebra gℂ V).1 = r • X.1 := rfl
        have h2 : (r • X.1 : skewAdjointLieSubalgebra gℂ).1 = r • (X.1 : E →ₗ[ℂ] E) := by
          rw [← IsScalarTower.algebraMap_smul ℂ r X.1,
            ← IsScalarTower.algebraMap_smul ℂ r (X.1 : E →ₗ[ℂ] E)]
          rfl
        change (((r • X : skewAdjointRealLieSubalgebra gℂ V).1 : E →ₗ[ℂ] E) v) =
          r • ((X.1 : E →ₗ[ℂ] E) v)
        rw [h1, h2, LinearMap.smul_apply]
      map_lie' := fun {X Y} ↦ by ext v; rfl
      left_inv := fun X ↦ Subtype.ext <| Subtype.ext <| hibc.algHom_ext _ _ fun v ↦ by
        rw [hibc.lift_eq]; rfl
      right_inv := fun A ↦ by
        apply Subtype.ext; ext v
        change (hibc.lift (V.subtype.comp A.1) (V.subtype v)) = V.subtype (A.1 v)
        exact hibc.lift_eq (V.subtype.comp A.1) v }

@[simp]
theorem coe_skewAdjointRealLieEquiv_apply {gℂ : LinearMap.BilinForm ℂ E} {V : Submodule ℝ E}
    (hV : gℂ.IsRealSlice V) (X : skewAdjointRealLieSubalgebra gℂ V) (v : V) :
    ((skewAdjointRealLieEquiv hV X : Module.End ℝ V) v : E) = (X.1 : E →ₗ[ℂ] E) v := by rfl

/-- For every real slice `V` of `gℂ`, `skewAdjointRealLieSubalgebra gℂ V` is a real slice of
`skewAdjointTraceForm gℂ` in arbitrary dimension. -/
theorem IsRealSlice.skewAdjointTraceForm {gℂ : LinearMap.BilinForm ℂ E} {V : Submodule ℝ E}
    (hV : gℂ.IsRealSlice V) :
    (skewAdjointTraceForm gℂ).IsRealSlice
      (skewAdjointRealLieSubalgebra gℂ V : Submodule ℝ (skewAdjointLieSubalgebra gℂ)) := by
  refine ⟨hV.isMaximalTotallyReal_skewAdjointRealLieSubalgebra, fun X hX Y hY ↦ ?_⟩
  let XY : E →ₗ[ℂ] E := (X : E →ₗ[ℂ] E) ∘ₗ (Y : E →ₗ[ℂ] E)
  have hXY : ∀ v ∈ V, XY v ∈ V := fun v hv ↦ hX _ (hY v hv)
  let r : ℝ := LinearMap.trace ℝ V ((XY.restrictScalars ℝ).restrict hXY)
  rw [skewAdjointTraceForm_apply, show (X : E →ₗ[ℂ] E) ∘ₗ (Y : E →ₗ[ℂ] E) = XY from rfl,
    PaperLib.IsMaximalTotallyReal.trace_eq_trace_restrict hV.isMaximalTotallyReal XY hXY]
  have hcast : -(1 / 2 : ℂ) * (r : ℂ) = ((-(1 / 2 : ℝ) * r : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.ofReal_im]

/-- Compatible real slices `V₁, V₂` of `gℂ` induce compatible real forms in
`skewAdjointLieSubalgebra gℂ`. -/
theorem IsRealSlice.areCompatibleRealForms_skewAdjoint {gℂ : LinearMap.BilinForm ℂ E}
    {V₁ V₂ : Submodule ℝ E} (hV₁ : gℂ.IsRealSlice V₁) (hV₂ : gℂ.IsRealSlice V₂)
    (hcomp : Submodule.AreCompatibleRealForms V₁ V₂) :
    Submodule.AreCompatibleRealForms
      (skewAdjointRealLieSubalgebra gℂ V₁ : Submodule ℝ (skewAdjointLieSubalgebra gℂ))
      (skewAdjointRealLieSubalgebra gℂ V₂ : Submodule ℝ (skewAdjointLieSubalgebra gℂ)) := by
  rw [hV₁.isMaximalTotallyReal_skewAdjointRealLieSubalgebra.areCompatibleRealForms_iff
      hV₂.isMaximalTotallyReal_skewAdjointRealLieSubalgebra,
    hV₁.conjugation_skewAdjointRealLieSubalgebra, hV₂.conjugation_skewAdjointRealLieSubalgebra]
  have h12 : ∀ z : E,
      PaperLib.IsMaximalTotallyReal.conjugation hV₁.isMaximalTotallyReal
          (PaperLib.IsMaximalTotallyReal.conjugation hV₂.isMaximalTotallyReal z) =
        PaperLib.IsMaximalTotallyReal.conjugation hV₂.isMaximalTotallyReal
          (PaperLib.IsMaximalTotallyReal.conjugation hV₁.isMaximalTotallyReal z) :=
    LinearMap.congr_fun ((hV₁.isMaximalTotallyReal.areCompatibleRealForms_iff
      hV₂.isMaximalTotallyReal).mp hcomp)
  ext X z
  simp only [LinearMap.comp_apply, coe_skewAdjointConj_apply,
    PaperLib.IsMaximalTotallyReal.conjEnd_apply]
  rw [h12, h12]

/-- On a finite-dimensional space `E` with symmetric `gℂ`, every compact real slice `W` induces a
compact real slice `skewAdjointRealLieSubalgebra gℂ W` of `skewAdjointTraceForm gℂ`. -/
theorem IsCompactRealSlice.skewAdjointTraceForm [FiniteDimensional ℂ E]
    {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm) {W : Submodule ℝ E}
    (hW : gℂ.IsCompactRealSlice W) :
    (skewAdjointTraceForm gℂ).IsCompactRealSlice
      (skewAdjointRealLieSubalgebra gℂ W : Submodule ℝ (skewAdjointLieSubalgebra gℂ)) := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  refine ⟨hW.isRealSlice.skewAdjointTraceForm, fun X hX0 ↦ ?_⟩
  let A := skewAdjointRealLieEquiv hW.isRealSlice X
  have hA0 : (A : Module.End ℝ W) ≠ 0 := fun h0 ↦
    hX0 ((skewAdjointRealLieEquiv hW.isRealSlice).injective (Subtype.ext h0))
  have htr_lt : LinearMap.trace ℝ W ((A : Module.End ℝ W) * (A : Module.End ℝ W)) < 0 :=
    lt_of_le_of_ne
      (trace_mul_self_nonpos_of_posDef (gℂ.realSliceForm W) (hgℂ.realSliceForm W) hW.posDef A.1 A.2)
      (mt (trace_mul_self_eq_zero_iff_of_posDef (gℂ.realSliceForm W)
        (hgℂ.realSliceForm W) hW.posDef A.1 A.2).mp hA0)
  have hXX : ∀ v ∈ W, ((X.1 : E →ₗ[ℂ] E) ∘ₗ (X.1 : E →ₗ[ℂ] E)) v ∈ W :=
    fun v hv ↦ X.2 _ (X.2 v hv)
  have hres : (((X.1 : E →ₗ[ℂ] E) ∘ₗ (X.1 : E →ₗ[ℂ] E)).restrictScalars ℝ).restrict hXX =
      (A : Module.End ℝ W) * (A : Module.End ℝ W) := by ext v; rfl
  rw [LinearMap.BilinMap.toQuadraticMap_apply, realSliceForm_apply, skewAdjointTraceForm_apply,
    PaperLib.IsMaximalTotallyReal.trace_eq_trace_restrict hW.isRealSlice.isMaximalTotallyReal _ hXX,
    hres]
  let trA : ℝ := LinearMap.trace ℝ W ((A : Module.End ℝ W) * (A : Module.End ℝ W))
  have hcast : -(1 / 2 : ℂ) * (trA : ℂ) = ((-(1 / 2 : ℝ) * trA : ℝ) : ℂ) := by push_cast; ring
  change 0 < (-(1 / 2 : ℂ) * (trA : ℂ)).re
  rw [hcast, Complex.ofReal_re]
  linarith [show trA < 0 from htr_lt]

/-- **Compatible triple of skew-adjoint Lie subalgebras**: if `(V, V', W)` is a compatible
real-slice triple of `(E, gℂ)` (`[FiniteDimensional ℂ E]`, `gℂ.IsSymm`), then
`(𝔬(V), 𝔬(V'), 𝔬(W))` is a compatible real-slice triple inside
`(skewAdjointLieSubalgebra gℂ, skewAdjointTraceForm gℂ)`. -/
theorem IsCompatibleRealSliceTriple.skewAdjoint [FiniteDimensional ℂ E]
    {gℂ : LinearMap.BilinForm ℂ E} (hgℂ : gℂ.IsSymm) {V V' W : Submodule ℝ E}
    (h : gℂ.IsCompatibleRealSliceTriple V V' W) :
    (skewAdjointTraceForm gℂ).IsCompatibleRealSliceTriple
      (skewAdjointRealLieSubalgebra gℂ V : Submodule ℝ (skewAdjointLieSubalgebra gℂ))
      (skewAdjointRealLieSubalgebra gℂ V' : Submodule ℝ (skewAdjointLieSubalgebra gℂ))
      (skewAdjointRealLieSubalgebra gℂ W : Submodule ℝ (skewAdjointLieSubalgebra gℂ)) := by
  rw [isCompatibleRealSliceTriple_iff] at h ⊢
  exact ⟨h.1.skewAdjointTraceForm, h.2.1.skewAdjointTraceForm,
    h.2.2.1.skewAdjointTraceForm hgℂ,
    h.1.areCompatibleRealForms_skewAdjoint h.2.1 h.2.2.2.1,
    h.1.areCompatibleRealForms_skewAdjoint h.2.2.1.isRealSlice h.2.2.2.2.1,
    h.2.1.areCompatibleRealForms_skewAdjoint h.2.2.1.isRealSlice h.2.2.2.2.2⟩

end SkewAdjointRealForms

end LinearMap.BilinForm

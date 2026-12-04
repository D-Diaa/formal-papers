/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.Lorentzian.TrappedSurface
public import PaperLib.Geometry.PseudoRiemannian.ContractedBianchi
public import PaperLib.Geometry.PseudoRiemannian.EddingtonFinkelstein
public import PaperLib.Geometry.PseudoRiemannian.LightlikeGaussWeingarten
public import PaperLib.Geometry.PseudoRiemannian.LightlikeHypersurface
public import Mathlib.Geometry.Manifold.VectorField.LieBracket

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Trace
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Null Hypersurfaces, Screen Space Quotients, Optical Equations, and Trapped Surfaces

Intrinsic Lorentzian geometry of lightlike hypersurfaces, screen space quotients, null and
timelike optical tensors, manifold Raychaudhuri identities, Riccati focusing with
finite-affine-parameter focal bounds, trapped-surface / MOTS bridges, and concrete Minkowski
and Schwarzschild Eddington--Finkelstein witnesses, under standard Lean axioms.

## Main declarations

* **Section 1 (Screen metric positivity & intrinsic screen quotient)**:
  `PaperLib.LinearMap.BilinForm.screenRadical`,
  `PaperLib.LinearMap.BilinForm.screenQuotientMetric`,
  `PaperLib.LinearMap.BilinForm.IsScreenSubspace.screenEquivQuotient`,
  `PaperLib.LinearMap.BilinForm.IsScreenSubspace.screenEquivScreen`,
  `PaperLib.LinearMap.BilinForm.IsScreenSubspace.posDef_restrict_screen_of_sigNeg_eq_one`,
  `PaperLib.LinearMap.BilinForm.posDef_screenQuotientMetric_of_sigNeg_eq_one`,
  `PaperLib.LorentzianSpacetime.posDef_lightlikeHypersurface_screen`.
* **Section 2 (Optical bilinear forms, shear/vorticity decomposition & Frobenius trace)**:
  `PaperLib.LinearMap.BilinForm.symmPart`, `PaperLib.LinearMap.BilinForm.skewPart`,
  `PaperLib.LinearMap.BilinForm.frobeniusNormSq`,
  `PaperLib.LinearMap.BilinForm.bilinNormSq_eq_expansion_shear_sub_vorticity`,
  `PaperLib.LorentzianSpacetime.ambientOpticalBilin`,
  `PaperLib.LorentzianSpacetime.nullOpticalBilin`,
  `PaperLib.LorentzianSpacetime.nullDeformationBilin`,
  `PaperLib.LorentzianSpacetime.nullVorticityBilin`,
  `PaperLib.LorentzianSpacetime.ambientOpticalBilin_symm_of_hypersurface_orthogonal`.
* **Section 3 (Manifold Raychaudhuri identities, Riccati blowup & trapped/MOTS bridges)**:
  `PaperLib.LorentzianSpacetime.mvfderiv_divVec_of_geodesic`,
  `PaperLib.LorentzianSpacetime.mvfderiv_divVec_of_pregeodesic`,
  `PaperLib.LorentzianSpacetime.null_raychaudhuri_eq`,
  `PaperLib.LorentzianSpacetime.null_raychaudhuri_le_of_twistFree_ncc`,
  `PaperLib.LorentzianSpacetime.timelike_raychaudhuri_eq`,
  `PaperLib.LorentzianSpacetime.timelike_raychaudhuri_le_of_twistFree_tcc`,
  `PaperLib.LorentzianSpacetime.raychaudhuri_inv_lower_bound`,
  `PaperLib.LorentzianSpacetime.raychaudhuri_focal_affine_bound`,
  `PaperLib.LorentzianSpacetime.raychaudhuri_riccati_blowup`,
  `PaperLib.LorentzianSpacetime.isTrappedAt_focal_affine_bounds`,
  `PaperLib.LorentzianSpacetime.isMarginallyOuterTrappedAt_deriv_nonpos`,
  `PaperLib.LorentzianSpacetime.isClosedTrappedSurface_focal_affine_bounds`.
* **Section 4 (Concrete witnesses)**:
  `PaperLib.LorentzianSpacetime.posDef_minkowskiNullScreen`,
  `PaperLib.LorentzianSpacetime.nullOpticalBilin_minkowskiNull_eq_zero`,
  `PaperLib.LorentzianSpacetime.hasDerivAt_minkowskiSphericalNullExpansion`.
-/

public section

noncomputable section

open Bundle Filter Module Set Topology
open scoped ContDiff Manifold

/-! ### 1. Screen Space Metric Positivity and Intrinsic Screen Quotient -/

namespace PaperLib.LinearMap.BilinForm

open _root_.LinearMap.BilinForm (mem_orthogonal_iff restrict_apply)

section ScreenPositivityAndQuotient

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The **screen radical** `(g.orthogonal H).comap H.subtype` of a subspace `H ≤ V`. -/
def screenRadical (g : _root_.LinearMap.BilinForm ℝ V) (H : Submodule ℝ V) : Submodule ℝ H :=
  (g.orthogonal H).comap H.subtype

theorem screenRadical_def (g : _root_.LinearMap.BilinForm ℝ V) (H : Submodule ℝ V) :
    screenRadical g H = (g.orthogonal H).comap H.subtype := by rfl

@[simp, grind =]
theorem mem_screenRadical_iff (g : _root_.LinearMap.BilinForm ℝ V) (H : Submodule ℝ V) (u : H) :
    u ∈ screenRadical g H ↔ (u : V) ∈ g.orthogonal H := by rfl

/-- For a lightlike hyperplane `H`, `screenRadical g H` equals `LinearMap.ker (g.restrict H)`. -/
theorem screenRadical_eq_ker_restrict {g : _root_.LinearMap.BilinForm ℝ V} {H : Submodule ℝ V}
    (hH : g.IsLightlikeHyperplane H) :
    screenRadical g H = _root_.LinearMap.ker (g.restrict H) := by
  ext u
  simp only [mem_screenRadical_iff, _root_.LinearMap.mem_ker, mem_orthogonal_iff]
  refine ⟨fun hu ↦ _root_.LinearMap.ext fun v ↦ hH.isSymm.isRefl.eq_zero (hu v.1 v.2),
    fun hu v hv ↦ hH.isSymm.isRefl.eq_zero ?_⟩
  simpa [_root_.LinearMap.BilinForm.restrict_apply] using congr($hu ⟨v, hv⟩)

private def screenQuotientLinear (g : _root_.LinearMap.BilinForm ℝ V) (H : Submodule ℝ V) :
    H →ₗ[ℝ] (H ⧸ screenRadical g H →ₗ[ℝ] ℝ) where
  toFun u :=
    (screenRadical g H).liftQ (g.restrict H u) fun v hv ↦ by
      have hv' : (v : V) ∈ g.orthogonal H := hv
      exact mem_orthogonal_iff.mp hv' u.1 u.2
  map_add' u₁ u₂ := by
    refine _root_.LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun v ↦ ?_
    simp
  map_smul' c u := by
    refine _root_.LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun v ↦ ?_
    simp [_root_.LinearMap.BilinForm.restrict_apply]

/-- The **intrinsic quotient screen metric** on `H ⧸ screenRadical g H` induced by a lightlike
hyperplane `H` in `(V, g)`, independent of any choice of screen subspace. -/
def screenQuotientMetric (g : _root_.LinearMap.BilinForm ℝ V) (H : Submodule ℝ V)
    (hH : g.IsLightlikeHyperplane H) :
    _root_.LinearMap.BilinForm ℝ (H ⧸ screenRadical g H) :=
  (screenRadical g H).liftQ (screenQuotientLinear g H) fun u hu ↦ by
    refine _root_.LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun v ↦ ?_
    have hu' : (u : V) ∈ g.orthogonal H := hu
    exact hH.isSymm.isRefl.eq_zero (mem_orthogonal_iff.mp hu' v.1 v.2)

@[simp, grind =]
theorem screenQuotientMetric_mk (g : _root_.LinearMap.BilinForm ℝ V) (H : Submodule ℝ V)
    (hH : g.IsLightlikeHyperplane H) (u v : H) :
    screenQuotientMetric g H hH (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      g u v := by rfl

/-- The intrinsic quotient screen metric is symmetric. -/
theorem isSymm_screenQuotientMetric {g : _root_.LinearMap.BilinForm ℝ V} {H : Submodule ℝ V}
    (hH : g.IsLightlikeHyperplane H) :
    (screenQuotientMetric g H hH).IsSymm := by
  refine ⟨fun q₁ q₂ ↦ Submodule.Quotient.induction_on _ q₁ fun u ↦
    Submodule.Quotient.induction_on _ q₂ fun v ↦ hH.isSymm.eq u v⟩

/-- The intrinsic quotient screen metric on `H ⧸ screenRadical g H` is nondegenerate. -/
theorem nondegenerate_screenQuotientMetric [FiniteDimensional ℝ V]
    {g : _root_.LinearMap.BilinForm ℝ V} {H : Submodule ℝ V}
    (hH : g.IsLightlikeHyperplane H) :
    (screenQuotientMetric g H hH).Nondegenerate := by
  refine _root_.LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun q hq ↦ ?_
  refine Submodule.Quotient.induction_on _ q (fun u hu ↦ ?_) hq
  rw [Submodule.Quotient.mk_eq_zero, screenRadical_eq_ker_restrict hH, _root_.LinearMap.mem_ker]
  exact _root_.LinearMap.ext fun v ↦ hu (Submodule.Quotient.mk v)

namespace IsScreenSubspace

variable {g : _root_.LinearMap.BilinForm ℝ V} {H S : Submodule ℝ V}

/-- Canonical linear equivalence `S ≃ₗ[ℝ] H ⧸ screenRadical g H` from a screen subspace `S` to
the intrinsic screen quotient. -/
def screenEquivQuotient (hS : g.IsScreenSubspace H S) :
    S ≃ₗ[ℝ] (H ⧸ screenRadical g H) :=
  LinearEquiv.ofBijective
    ((screenRadical g H).mkQ.comp (Submodule.inclusion hS.le))
    ⟨fun w₁ w₂ hw ↦ by
      have hsub : Submodule.inclusion hS.le (w₁ - w₂) ∈ screenRadical g H := by
        rw [← Submodule.Quotient.mk_eq_zero]
        simpa [map_sub] using sub_eq_zero.mpr hw
      have hzero : (w₁ : V) - (w₂ : V) = 0 :=
        Submodule.disjoint_def.mp hS.disjoint _ (S.sub_mem w₁.2 w₂.2) hsub
      exact Subtype.ext (sub_eq_zero.mp hzero),
    fun q ↦ Submodule.Quotient.induction_on _ q fun u ↦ by
      have hu : (u : V) ∈ S ⊔ g.orthogonal H := by rw [hS.sup_eq]; exact u.2
      obtain ⟨w, hw, r, hr, hwr⟩ := Submodule.mem_sup.mp hu
      refine ⟨⟨w, hw⟩, ?_⟩
      change Submodule.Quotient.mk ⟨w, hS.le hw⟩ = Submodule.Quotient.mk u
      rw [Submodule.Quotient.eq]
      change (w : V) - (u : V) ∈ g.orthogonal H
      have : (w : V) - (u : V) = -r := by rw [← hwr]; abel
      rw [this]; exact (g.orthogonal H).neg_mem hr⟩

@[simp, grind =]
theorem screenEquivQuotient_apply (hS : g.IsScreenSubspace H S) (w : S) :
    screenEquivQuotient hS w = Submodule.Quotient.mk ⟨w.1, hS.le w.2⟩ := by rfl

/-- The canonical map `S ≃ₗ[ℝ] H ⧸ screenRadical g H` is an isometry. -/
theorem screenQuotientMetric_screenEquivQuotient (hS : g.IsScreenSubspace H S) (w₁ w₂ : S) :
    screenQuotientMetric g H hS.isLightlikeHyperplane
        (screenEquivQuotient hS w₁) (screenEquivQuotient hS w₂) =
      g.restrict S w₁ w₂ := by rfl

/-- Canonical isometry between any two screen subspaces `S₁, S₂` of `H`. -/
def screenEquivScreen {S₁ S₂ : Submodule ℝ V}
    (hS₁ : g.IsScreenSubspace H S₁) (hS₂ : g.IsScreenSubspace H S₂) : S₁ ≃ₗ[ℝ] S₂ :=
  (screenEquivQuotient hS₁).trans (screenEquivQuotient hS₂).symm

/-- Evaluation of the canonical screen-to-screen isometry `screenEquivScreen`. -/
theorem screenEquivScreen_apply {S₁ S₂ : Submodule ℝ V}
    (hS₁ : g.IsScreenSubspace H S₁) (hS₂ : g.IsScreenSubspace H S₂) (w : S₁) :
    screenEquivScreen hS₁ hS₂ w =
      (screenEquivQuotient hS₂).symm (screenEquivQuotient hS₁ w) := by rfl

/-- `screenEquivScreen` preserves the restricted bilinear form. -/
theorem restrict_screenEquivScreen {S₁ S₂ : Submodule ℝ V}
    (hS₁ : g.IsScreenSubspace H S₁) (hS₂ : g.IsScreenSubspace H S₂) (w₁ w₂ : S₁) :
    g.restrict S₂ (screenEquivScreen hS₁ hS₂ w₁) (screenEquivScreen hS₁ hS₂ w₂) =
      g.restrict S₁ w₁ w₂ := by
  rw [← screenQuotientMetric_screenEquivQuotient hS₂]
  simp only [screenEquivScreen_apply, LinearEquiv.apply_symm_apply]
  exact screenQuotientMetric_screenEquivQuotient hS₁ w₁ w₂

section LorentzianPositivity

variable [FiniteDimensional ℝ V]

/-- In Lorentzian signature (`sigNeg g.toQuadraticMap = 1`), any screen subspace has
`sigNeg (g.restrict S).toQuadraticMap = 0`. -/
theorem sigNeg_restrict_screen_eq_zero (hS : g.IsScreenSubspace H S)
    (hsig : sigNeg g.toQuadraticMap = 1) :
    sigNeg (g.restrict S).toQuadraticMap = 0 := by
  have hshift := hS.sigNeg_toQuadraticMap; omega

/-- In Lorentzian signature (`sigNeg g.toQuadraticMap = 1`), every nonzero vector `u ∈ S` in a
screen subspace `S` of a lightlike hyperplane `H` satisfies `0 < g u u`. -/
theorem pos_of_mem_screen_of_sigNeg_eq_one (hS : g.IsScreenSubspace H S)
    (hsig : sigNeg g.toQuadraticMap = 1) {u : V} (hu : u ∈ S) (hu0 : u ≠ 0) :
    0 < g u u := by
  obtain ⟨ξ, hξ, hξ0⟩ := hS.isLightlikeHyperplane.exists_ne_zero_mem_orthogonal
  set N := hS.lightlikeTransversalVec ξ
  let T := (1 / 2 : ℝ) • ξ - N
  have hSymm := hS.isLightlikeHyperplane.isSymm
  have hξξ : g ξ ξ = 0 := hS.isLightlikeHyperplane.apply_self_eq_zero_of_mem_orthogonal hξ
  have hNN : g N N = 0 := hS.apply_self_lightlikeTransversalVec hξ hξ0
  have hξN : g ξ N = 1 := hS.apply_lightlikeTransversalVec hξ hξ0
  have hNξ : g N ξ = 1 := hS.lightlikeTransversalVec_apply_rad hξ hξ0
  have hT : g T T < 0 := by
    have hTT : g T T = -1 := by
      simp only [T, map_sub, map_smul, _root_.LinearMap.sub_apply, _root_.LinearMap.smul_apply,
        smul_eq_mul, hξξ, hNN, hξN, hNξ]
      norm_num
    linarith
  have hTu : g T u = 0 := by
    have hξu : g ξ u = 0 :=
      hSymm.isRefl.eq_zero (hS.apply_eq_zero_of_mem_screen_of_mem_orthogonal u hu ξ hξ)
    have hNu : g N u = 0 := (hS.lightlikeTransversalVec_spec hξ hξ0).2.2 u hu
    simp only [T, map_sub, map_smul, _root_.LinearMap.sub_apply, _root_.LinearMap.smul_apply,
      smul_eq_mul, hξu, hNu, mul_zero, sub_zero]
  exact TauCeti.Manifold.pos_of_ortho_timelike_of_sigNeg_eq_one hSymm
    hS.isLightlikeHyperplane.nondegenerate hsig hT hTu hu0

/-- In Lorentzian signature (`sigNeg g.toQuadraticMap = 1`), `g.restrict S` is positive definite
on every screen subspace `S` of a lightlike hyperplane `H`. -/
theorem posDef_restrict_screen_of_sigNeg_eq_one (hS : g.IsScreenSubspace H S)
    (hsig : sigNeg g.toQuadraticMap = 1) :
    (g.restrict S).toQuadraticMap.PosDef := fun w hw ↦
  pos_of_mem_screen_of_sigNeg_eq_one hS hsig w.2 (fun h ↦ hw (Subtype.ext h))

end LorentzianPositivity

end IsScreenSubspace

/-- In Lorentzian signature (`sigNeg g.toQuadraticMap = 1`), the intrinsic quotient screen metric
`screenQuotientMetric g H hH` is positive definite. -/
theorem posDef_screenQuotientMetric_of_sigNeg_eq_one [FiniteDimensional ℝ V]
    {g : _root_.LinearMap.BilinForm ℝ V} {H : Submodule ℝ V}
    (hH : g.IsLightlikeHyperplane H) (hsig : sigNeg g.toQuadraticMap = 1) :
    (screenQuotientMetric g H hH).toQuadraticMap.PosDef := by
  obtain ⟨S, hS⟩ := hH.exists_isScreenSubspace
  intro q hq
  let w : S := (IsScreenSubspace.screenEquivQuotient hS).symm q
  have hw0 : w ≠ 0 := fun hw ↦ hq <| by
    rw [← (IsScreenSubspace.screenEquivQuotient hS).apply_symm_apply q]
    exact (congrArg (IsScreenSubspace.screenEquivQuotient hS) hw).trans (map_zero _)
  have hpos := IsScreenSubspace.posDef_restrict_screen_of_sigNeg_eq_one hS hsig w hw0
  rw [_root_.LinearMap.BilinMap.toQuadraticMap_apply] at hpos ⊢
  rw [← (IsScreenSubspace.screenEquivQuotient hS).apply_symm_apply q]
  exact hpos

end ScreenPositivityAndQuotient

/-! ### 2. Algebraic Optical Decomposition (Expansion, Shear, Vorticity, and Frobenius Trace) -/

section OpticalDecomposition

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The **symmetric part** `(1 / 2) • (B + B.flip)` of a real bilinear form `B`. -/
def symmPart (B : _root_.LinearMap.BilinForm ℝ H) : _root_.LinearMap.BilinForm ℝ H :=
  (1 / 2 : ℝ) • (B + B.flip)

theorem symmPart_def (B : _root_.LinearMap.BilinForm ℝ H) :
    symmPart B = (1 / 2 : ℝ) • (B + B.flip) := by rfl

@[simp, grind =]
theorem symmPart_apply (B : _root_.LinearMap.BilinForm ℝ H) (u v : H) :
    symmPart B u v = (B u v + B v u) / 2 := by
  change (1 / 2 : ℝ) * (B u v + B v u) = (B u v + B v u) / 2; ring

/-- The **antisymmetric (vorticity) part** `(1 / 2) • (B - B.flip)` of a real bilinear form `B`. -/
def skewPart (B : _root_.LinearMap.BilinForm ℝ H) : _root_.LinearMap.BilinForm ℝ H :=
  (1 / 2 : ℝ) • (B - B.flip)

theorem skewPart_def (B : _root_.LinearMap.BilinForm ℝ H) :
    skewPart B = (1 / 2 : ℝ) • (B - B.flip) := by rfl

@[simp, grind =]
theorem skewPart_apply (B : _root_.LinearMap.BilinForm ℝ H) (u v : H) :
    skewPart B u v = (B u v - B v u) / 2 := by
  change (1 / 2 : ℝ) * (B u v - B v u) = (B u v - B v u) / 2; ring

/-- The symmetric part `symmPart B` is symmetric. -/
theorem isSymm_symmPart (B : _root_.LinearMap.BilinForm ℝ H) : (symmPart B).IsSymm :=
  ⟨fun u v ↦ by simp only [symmPart_apply]; ring⟩

/-- The antisymmetric part satisfies `(skewPart B).flip = -skewPart B`. -/
theorem skewPart_flip (B : _root_.LinearMap.BilinForm ℝ H) :
    (skewPart B).flip = -skewPart B := by
  refine _root_.LinearMap.ext fun u ↦ _root_.LinearMap.ext fun v ↦ ?_
  change skewPart B v u = -skewPart B u v
  rw [skewPart_apply, skewPart_apply]; ring

/-- Canonical symmetric--antisymmetric decomposition `symmPart B + skewPart B = B`. -/
theorem symmPart_add_skewPart (B : _root_.LinearMap.BilinForm ℝ H) :
    symmPart B + skewPart B = B := by
  refine _root_.LinearMap.ext fun u ↦ _root_.LinearMap.ext fun v ↦ ?_
  change symmPart B u v + skewPart B u v = B u v
  rw [symmPart_apply, skewPart_apply]; ring

/-- A bilinear form is symmetric if and only if its antisymmetric part vanishes. -/
theorem skewPart_eq_zero_iff_isSymm (B : _root_.LinearMap.BilinForm ℝ H) :
    skewPart B = 0 ↔ B.IsSymm := by
  refine ⟨fun h ↦ ⟨fun u v ↦ ?_⟩,
    fun h ↦ _root_.LinearMap.ext fun u ↦ _root_.LinearMap.ext fun v ↦ ?_⟩
  · have h0 : skewPart B u v = 0 := by rw [h]; rfl
    rw [skewPart_apply] at h0; linarith
  · rw [skewPart_apply, h.eq u v, sub_self, zero_div]; rfl

/-- A bilinear form equals its symmetric part if and only if it is symmetric. -/
theorem symmPart_eq_self_iff_isSymm (B : _root_.LinearMap.BilinForm ℝ H) :
    symmPart B = B ↔ B.IsSymm := by
  rw [← skewPart_eq_zero_iff_isSymm]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsum := symmPart_add_skewPart B; rw [h] at hsum
    ext u v
    have hpt : B u v + skewPart B u v = B u v := by simpa using congr($hsum u v)
    change skewPart B u v = 0; linarith
  · have hsum := symmPart_add_skewPart B; rwa [h, add_zero] at hsum

section PositiveDefiniteTrace

variable [FiniteDimensional ℝ H]

/-- The **positive Frobenius squared norm** `‖χ‖_{F,γ}² = ⟨χ, χᵀ⟩_γ = tr((γ♯ χ) ∘ (γ♯ χᵀ))` of
any bilinear form `χ` on `(H, γ)`. -/
def frobeniusNormSq (γ : _root_.LinearMap.BilinForm ℝ H) (hnd : γ.Nondegenerate)
    (χ : _root_.LinearMap.BilinForm ℝ H) : ℝ :=
  TauCeti.Manifold.bilinInner γ hnd χ χ.flip

theorem frobeniusNormSq_def (γ : _root_.LinearMap.BilinForm ℝ H) (hnd : γ.Nondegenerate)
    (χ : _root_.LinearMap.BilinForm ℝ H) :
    frobeniusNormSq γ hnd χ = TauCeti.Manifold.bilinInner γ hnd χ χ.flip := by rfl

@[simp, grind =]
theorem frobeniusNormSq_zero (γ : _root_.LinearMap.BilinForm ℝ H) (hnd : γ.Nondegenerate) :
    frobeniusNormSq γ hnd 0 = 0 := by simp [frobeniusNormSq_def]

/-- For symmetric `χ`, `frobeniusNormSq` coincides with `TauCeti.Manifold.bilinNormSq`. -/
theorem frobeniusNormSq_eq_bilinNormSq_of_isSymm {γ : _root_.LinearMap.BilinForm ℝ H}
    (hnd : γ.Nondegenerate) {χ : _root_.LinearMap.BilinForm ℝ H} (hχ : χ.IsSymm) :
    frobeniusNormSq γ hnd χ = TauCeti.Manifold.bilinNormSq γ hnd χ := by
  have hflip : χ.flip = χ :=
    _root_.LinearMap.ext fun u ↦ _root_.LinearMap.ext fun v ↦ hχ.eq v u
  rw [frobeniusNormSq_def, hflip, TauCeti.Manifold.bilinNormSq_def,
    TauCeti.Manifold.bilinInner_def]

/-- For antisymmetric `A` (`A.flip = -A`), `bilinNormSq γ hnd A = -frobeniusNormSq γ hnd A`. -/
theorem bilinNormSq_eq_neg_frobeniusNormSq_of_skew {γ : _root_.LinearMap.BilinForm ℝ H}
    (hnd : γ.Nondegenerate) {A : _root_.LinearMap.BilinForm ℝ H} (hA : A.flip = -A) :
    TauCeti.Manifold.bilinNormSq γ hnd A = -frobeniusNormSq γ hnd A := by
  rw [frobeniusNormSq_def, hA, TauCeti.Manifold.bilinInner_comm,
    TauCeti.Manifold.bilinInner_def, _root_.LinearMap.BilinForm.metricOp_neg,
    _root_.LinearMap.neg_comp, map_neg, neg_neg, ← TauCeti.Manifold.bilinNormSq_def]

private theorem bilinInner_eq_sum_orthonormal {γ : _root_.LinearMap.BilinForm ℝ H}
    (hnd : γ.Nondegenerate) (χ₁ χ₂ : _root_.LinearMap.BilinForm ℝ H)
    (b : Module.Basis (Fin (Module.finrank ℝ H)) ℝ H)
    (hb : ∀ i j, γ (b i) (b j) = if i = j then 1 else 0) :
    TauCeti.Manifold.bilinInner γ hnd χ₁ χ₂ = ∑ i, ∑ j, χ₁ (b j) (b i) * χ₂ (b i) (b j) := by
  let T₁ := γ.metricOp hnd χ₁; let T₂ := γ.metricOp hnd χ₂
  rw [TauCeti.Manifold.bilinInner_def, ← γ.metricTrace_compLeft hnd (T₁.comp T₂),
    γ.metricTrace_eq_sum_pseudoOrthonormal hnd _ b (fun _ ↦ 1) (fun _ ↦ by norm_num) hb]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [one_mul, _root_.LinearMap.BilinForm.compLeft_apply, _root_.LinearMap.comp_apply]
  have hrepr : T₂ (b i) = ∑ j, χ₂ (b i) (b j) • b j := by
    conv_lhs => rw [← b.sum_repr (T₂ (b i))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoeff : γ (T₂ (b i)) (b j) = b.repr (T₂ (b i)) j := by
      conv_lhs => rw [← b.sum_repr (T₂ (b i))]
      simp only [map_sum, map_smul, _root_.LinearMap.sum_apply, _root_.LinearMap.smul_apply,
        smul_eq_mul, hb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    rw [← hcoeff, γ.apply_metricOp_apply]
  rw [γ.apply_metricOp_apply, hrepr]
  simp only [map_sum, map_smul, _root_.LinearMap.sum_apply, _root_.LinearMap.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- In any `γ`-orthonormal basis, `frobeniusNormSq γ hnd χ = ∑ i, ∑ j, χ (b i) (b j) ^ 2`. -/
theorem frobeniusNormSq_eq_sum_orthonormal {γ : _root_.LinearMap.BilinForm ℝ H}
    (hnd : γ.Nondegenerate) (χ : _root_.LinearMap.BilinForm ℝ H)
    (b : Module.Basis (Fin (Module.finrank ℝ H)) ℝ H)
    (hb : ∀ i j, γ (b i) (b j) = if i = j then 1 else 0) :
    frobeniusNormSq γ hnd χ = ∑ i, ∑ j, χ (b i) (b j) ^ 2 := by
  rw [frobeniusNormSq_def, bilinInner_eq_sum_orthonormal hnd χ χ.flip b hb, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change χ (b i) (b j) * χ (b i) (b j) = χ (b i) (b j) ^ 2; ring

/-- Nonnegativity of `frobeniusNormSq` for any bilinear form on a positive-definite space. -/
theorem frobeniusNormSq_nonneg_of_posDef {γ : _root_.LinearMap.BilinForm ℝ H} (hγ : γ.IsSymm)
    (hnd : γ.Nondegenerate) (hpos : ∀ v : H, v ≠ 0 → 0 < γ v v)
    (χ : _root_.LinearMap.BilinForm ℝ H) :
    0 ≤ frobeniusNormSq γ hnd χ := by
  obtain ⟨b, hb⟩ := TauCeti.Manifold.exists_orthonormal_basis_of_posDef hγ hpos
  rw [frobeniusNormSq_eq_sum_orthonormal hnd χ b hb]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Definiteness of `frobeniusNormSq`: on a positive-definite space,
`frobeniusNormSq γ hnd χ = 0 ↔ χ = 0`. -/
theorem frobeniusNormSq_eq_zero_iff_of_posDef {γ : _root_.LinearMap.BilinForm ℝ H} (hγ : γ.IsSymm)
    (hnd : γ.Nondegenerate) (hpos : ∀ v : H, v ≠ 0 → 0 < γ v v)
    (χ : _root_.LinearMap.BilinForm ℝ H) :
    frobeniusNormSq γ hnd χ = 0 ↔ χ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, frobeniusNormSq_zero]⟩
  obtain ⟨b, hb⟩ := TauCeti.Manifold.exists_orthonormal_basis_of_posDef hγ hpos
  rw [frobeniusNormSq_eq_sum_orthonormal hnd χ b hb] at h
  have hzero : ∀ i j, χ (b i) (b j) = 0 := fun i j ↦ sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp
        h i (Finset.mem_univ i)) j (Finset.mem_univ j))
  refine _root_.LinearMap.ext fun u ↦ _root_.LinearMap.ext fun v ↦ ?_
  rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [map_sum, map_smul, _root_.LinearMap.sum_apply, _root_.LinearMap.smul_apply,
    _root_.LinearMap.zero_apply, smul_eq_mul, hzero, mul_zero, Finset.sum_const_zero]

/-- On a positive-definite space `(H, γ)`, any symmetric `S` and antisymmetric `A` are
`bilinInner`-orthogonal (`⟨S, A⟩_γ = 0`). -/
theorem bilinInner_eq_zero_of_isSymm_of_skew {γ : _root_.LinearMap.BilinForm ℝ H} (hγ : γ.IsSymm)
    (hnd : γ.Nondegenerate) (hpos : ∀ v : H, v ≠ 0 → 0 < γ v v)
    {S A : _root_.LinearMap.BilinForm ℝ H} (hS : S.IsSymm) (hA : A.flip = -A) :
    TauCeti.Manifold.bilinInner γ hnd S A = 0 := by
  obtain ⟨b, hb⟩ := TauCeti.Manifold.exists_orthonormal_basis_of_posDef hγ hpos
  have h1 := bilinInner_eq_sum_orthonormal hnd S A b hb
  have h2 : TauCeti.Manifold.bilinInner γ hnd S A = -TauCeti.Manifold.bilinInner γ hnd S A := by
    conv_lhs => rw [h1, Finset.sum_comm]
    rw [h1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hAij : A (b j) (b i) = -A (b i) (b j) := by
      have := congr($hA (b i) (b j)); exact this
    rw [hS.eq (b i) (b j), hAij]; ring
  linarith

/-- On a positive-definite space `(H, γ)`, `nullExpansion γ hnd (skewPart B) = 0`. -/
theorem nullExpansion_skewPart {γ : _root_.LinearMap.BilinForm ℝ H} (hγ : γ.IsSymm)
    (hnd : γ.Nondegenerate) (hpos : ∀ v : H, v ≠ 0 → 0 < γ v v)
    (B : _root_.LinearMap.BilinForm ℝ H) :
    TauCeti.Manifold.nullExpansion γ hnd (skewPart B) = 0 := by
  obtain ⟨b, hb⟩ := TauCeti.Manifold.exists_orthonormal_basis_of_posDef hγ hpos
  rw [TauCeti.Manifold.nullExpansion_eq_sum_orthonormal γ hnd (skewPart B) b hb]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [skewPart_apply]

/-- On a positive-definite space `(H, γ)`, `B` and `symmPart B` have equal expansion. -/
theorem nullExpansion_symmPart {γ : _root_.LinearMap.BilinForm ℝ H} (hγ : γ.IsSymm)
    (hnd : γ.Nondegenerate) (hpos : ∀ v : H, v ≠ 0 → 0 < γ v v)
    (B : _root_.LinearMap.BilinForm ℝ H) :
    TauCeti.Manifold.nullExpansion γ hnd (symmPart B) =
      TauCeti.Manifold.nullExpansion γ hnd B := by
  have hsum := congrArg (TauCeti.Manifold.nullExpansion γ hnd) (symmPart_add_skewPart B)
  rwa [TauCeti.Manifold.nullExpansion_add, nullExpansion_skewPart hγ hnd hpos, add_zero] at hsum

/-- **Optical Frobenius Trace Identity**: on a positive-definite `n`-dimensional screen space
`(H, γ)` (`n = dim H ≠ 0`), `tr((γ♯ B)²) = θ² / n + |σ|² - |ω|²`. -/
theorem bilinNormSq_eq_expansion_shear_sub_vorticity {γ : _root_.LinearMap.BilinForm ℝ H}
    (hγ : γ.IsSymm) (hnd : γ.Nondegenerate) (hpos : ∀ v : H, v ≠ 0 → 0 < γ v v)
    (hdim : Module.finrank ℝ H ≠ 0) (B : _root_.LinearMap.BilinForm ℝ H) :
    TauCeti.Manifold.bilinNormSq γ hnd B =
      (TauCeti.Manifold.nullExpansion γ hnd B) ^ 2 / (Module.finrank ℝ H : ℝ) +
        TauCeti.Manifold.bilinNormSq γ hnd (TauCeti.Manifold.traceFreeShear γ hnd (symmPart B)) -
        frobeniusNormSq γ hnd (skewPart B) := by
  have hsplit : TauCeti.Manifold.bilinNormSq γ hnd B =
      TauCeti.Manifold.bilinNormSq γ hnd (symmPart B) +
        TauCeti.Manifold.bilinNormSq γ hnd (skewPart B) := by
    have hSA := bilinInner_eq_zero_of_isSymm_of_skew hγ hnd hpos (isSymm_symmPart B)
      (skewPart_flip B)
    have hAS : TauCeti.Manifold.bilinInner γ hnd (skewPart B) (symmPart B) = 0 := by
      rw [TauCeti.Manifold.bilinInner_comm]; exact hSA
    conv_lhs => rw [← symmPart_add_skewPart B]
    simp only [TauCeti.Manifold.bilinNormSq_def, _root_.LinearMap.BilinForm.metricOp_add,
      _root_.LinearMap.add_comp, _root_.LinearMap.comp_add, map_add]
    rw [TauCeti.Manifold.bilinInner_def] at hSA hAS
    linarith
  rw [hsplit, TauCeti.Manifold.bilinNormSq_eq_traceFreeShear_add γ hnd hdim (symmPart B),
    nullExpansion_symmPart hγ hnd hpos B,
    bilinNormSq_eq_neg_frobeniusNormSq_of_skew hnd (skewPart_flip B)]
  ring

end PositiveDefiniteTrace

end OpticalDecomposition

end PaperLib.LinearMap.BilinForm

/-! ### 3. Lorentzian Spacetime Screen Positivity, Optical Tensors, and Raychaudhuri Equations -/

namespace PaperLib.LorentzianSpacetime

open TauCeti.Manifold

section ManifoldOpticalTensors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_M : Type*} [TopologicalSpace H_M] {I : ModelWithCorners ℝ E H_M}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H_M X] [IsManifold I ∞ X]

/-- Metric-compatibility helper: differentiating a locally constant pairing `g(Y, Z) = c` yields
`g(∇_v Y, Z) + g(Y, ∇_v Z) = 0`. -/
private theorem apply_leviCivita_add_eq_zero_of_const
    (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    {Y Z : Π y : X, TangentSpace I y} {x : X} {c : ℝ}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (hconst : ∀ᶠ y in 𝓝 x, g y (Y y) (Z y) = c) (v : TangentSpace I x) :
    g x (g.leviCivitaConnection Y x v) (Z x) + g x (Y x) (g.leviCivitaConnection Z x v) = 0 := by
  have hm := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hY hZ v
  have heq : (fun y ↦ g y (Y y) (Z y)) =ᶠ[𝓝 x] fun _ ↦ c := hconst
  rw [heq.mvfderiv_eq, mvfderiv_const, zero_apply] at hm
  exact hm.symm

/-- Differentiating a constant-norm smooth vector field `g(K, K) = c` gives `g(∇_v K, K) = 0`. -/
private theorem apply_leviCivita_self_eq_zero_of_const
    (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    {K : Π y : X, TangentSpace I y} {x : X} {c : ℝ}
    (hK : CMDiff ∞ (T% K)) (hconst : ∀ y : X, g y (K y) (K y) = c) (v : TangentSpace I x) :
    g x (g.leviCivitaConnection K x v) (K x) = 0 := by
  have hKd : MDiffAt (T% K) x := (hK x).mdifferentiableAt (by simp)
  have hsum :=
    apply_leviCivita_add_eq_zero_of_const g hKd hKd (Filter.Eventually.of_forall hconst) v
  rw [g.apply_comm x (K x) (g.leviCivitaConnection K x v)] at hsum
  linarith

/-- In a Lorentzian manifold (`IsLorentzianMetric n g`), the induced metric on the ambient screen
subspace `L.ambientScreenSubspace x` of any smooth lightlike hypersurface `L` is positive
definite. -/
theorem posDef_lightlikeHypersurface_screen
    {E_L : Type*} [NormedAddCommGroup E_L] [NormedSpace ℝ E_L]
    {H_L : Type*} [TopologicalSpace H_L] {I_L : ModelWithCorners ℝ E_L H_L}
    {L_M : Type*} [TopologicalSpace L_M] [ChartedSpace H_L L_M] [IsManifold I_L ∞ L_M]
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hg : IsLorentzianMetric n g)
    (L : PseudoRiemannian.LightlikeHypersurface I_L I g L_M) (x : L_M) :
    ((g (L.immersion x)).toBilinForm.restrict
      (L.ambientScreenSubspace x)).toQuadraticMap.PosDef := by
  have := VectorBundle.finiteDimensional ℝ E (TangentSpace I) (L.immersion x)
  have hsig : sigNeg (g (L.immersion x)).toBilinForm.toQuadraticMap = 1 := by
    rw [← ContMDiffNondegenerateMetric.signature_snd g (L.immersion x),
      (isLorentzianMetric_iff n g).mp hg (L.immersion x)]
  exact PaperLib.LinearMap.BilinForm.IsScreenSubspace.posDef_restrict_screen_of_sigNeg_eq_one
    (L.isScreenSubspace x) hsig

/-- The **ambient optical bilinear form** `B_K(u, v) = g_x(∇_u K, v)` of a vector field `K`. -/
def ambientOpticalBilin (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (K : Π y : X, TangentSpace I y) (x : X) :
    _root_.LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (g x).toBilinForm.compLeft (g.leviCivitaConnection K x).toLinearMap

theorem ambientOpticalBilin_def (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (K : Π y : X, TangentSpace I y) (x : X) :
    ambientOpticalBilin g K x =
      (g x).toBilinForm.compLeft (g.leviCivitaConnection K x).toLinearMap := by rfl

@[simp, grind =]
theorem ambientOpticalBilin_apply (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (K : Π y : X, TangentSpace I y) (x : X) (u v : TangentSpace I x) :
    ambientOpticalBilin g K x u v = g x (g.leviCivitaConnection K x u) v := by rfl

/-- The **screen optical bilinear form** `B_{K, S}(u, v) = g_x(∇_u K, v)` restricted to `S`. -/
def nullOpticalBilin (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (K : Π y : X, TangentSpace I y) (x : X) (S : Submodule ℝ (TangentSpace I x)) :
    _root_.LinearMap.BilinForm ℝ S :=
  (ambientOpticalBilin g K x).restrict S

theorem nullOpticalBilin_def (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (K : Π y : X, TangentSpace I y) (x : X) (S : Submodule ℝ (TangentSpace I x)) :
    nullOpticalBilin g K x S = (ambientOpticalBilin g K x).restrict S := by rfl

@[simp, grind =]
theorem nullOpticalBilin_apply (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (K : Π y : X, TangentSpace I y) (x : X) (S : Submodule ℝ (TangentSpace I x)) (u v : S) :
    nullOpticalBilin g K x S u v = g x (g.leviCivitaConnection K x u) v := by rfl

/-- The symmetric **deformation (expansion + shear) tensor** of `K` on `S`. -/
def nullDeformationBilin (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (K : Π y : X, TangentSpace I y) (x : X) (S : Submodule ℝ (TangentSpace I x)) :
    _root_.LinearMap.BilinForm ℝ S :=
  PaperLib.LinearMap.BilinForm.symmPart (nullOpticalBilin g K x S)

theorem nullDeformationBilin_def (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (K : Π y : X, TangentSpace I y) (x : X) (S : Submodule ℝ (TangentSpace I x)) :
    nullDeformationBilin g K x S =
      PaperLib.LinearMap.BilinForm.symmPart (nullOpticalBilin g K x S) := by rfl

/-- The antisymmetric **vorticity (twist) tensor** of `K` on `S`. -/
def nullVorticityBilin (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (K : Π y : X, TangentSpace I y) (x : X) (S : Submodule ℝ (TangentSpace I x)) :
    _root_.LinearMap.BilinForm ℝ S :=
  PaperLib.LinearMap.BilinForm.skewPart (nullOpticalBilin g K x S)

theorem nullVorticityBilin_def (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (K : Π y : X, TangentSpace I y) (x : X) (S : Submodule ℝ (TangentSpace I x)) :
    nullVorticityBilin g K x S =
      PaperLib.LinearMap.BilinForm.skewPart (nullOpticalBilin g K x S) := by rfl

/-- Algebraic optical decomposition
`nullDeformationBilin + nullVorticityBilin = nullOpticalBilin`. -/
theorem nullDeformationBilin_add_nullVorticityBilin
    (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (K : Π y : X, TangentSpace I y) (x : X) (S : Submodule ℝ (TangentSpace I x)) :
    nullDeformationBilin g K x S + nullVorticityBilin g K x S = nullOpticalBilin g K x S :=
  PaperLib.LinearMap.BilinForm.symmPart_add_skewPart (nullOpticalBilin g K x S)

/-- Frobenius twist-free characterization: `nullVorticityBilin = 0 ↔ nullOpticalBilin.IsSymm`. -/
theorem nullVorticityBilin_eq_zero_iff_isSymm
    (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (K : Π y : X, TangentSpace I y) (x : X) (S : Submodule ℝ (TangentSpace I x)) :
    nullVorticityBilin g K x S = 0 ↔ (nullOpticalBilin g K x S).IsSymm :=
  PaperLib.LinearMap.BilinForm.skewPart_eq_zero_iff_isSymm (nullOpticalBilin g K x S)

/-- **Hypersurface-orthogonal twist-free symmetry**: if `U, V` are locally orthogonal to `K`,
`K x ∈ H⊥`, and `[U, V]_x ∈ H`, then
`ambientOpticalBilin g K x (U x) (V x) = ambientOpticalBilin g K x (V x) (U x)`
(via `PseudoRiemannian.lightlikeSecondFF_symm`). -/
theorem ambientOpticalBilin_symm_of_hypersurface_orthogonal
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) {x : X}
    {H : Submodule ℝ (TangentSpace I x)}
    {U V K : Π y : X, TangentSpace I y}
    (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x) (hK : MDiffAt (T% K) x)
    (hKx : K x ∈ (g x).toBilinForm.orthogonal H)
    (hUK : ∀ᶠ y in 𝓝 x, g y (U y) (K y) = 0)
    (hVK : ∀ᶠ y in 𝓝 x, g y (V y) (K y) = 0)
    (hUV : VectorField.mlieBracket I U V x ∈ H) :
    ambientOpticalBilin g K x (U x) (V x) = ambientOpticalBilin g K x (V x) (U x) := by
  have h1 := apply_leviCivita_add_eq_zero_of_const g hV hK hVK (U x)
  have h2 := apply_leviCivita_add_eq_zero_of_const g hU hK hUK (V x)
  have hsymm := PseudoRiemannian.lightlikeSecondFF_symm g hU hV hKx hUV
  rw [PseudoRiemannian.lightlikeSecondFF_def, PseudoRiemannian.lightlikeSecondFF_def] at hsymm
  simp only [ambientOpticalBilin_apply]
  rw [g.apply_comm x (g.leviCivitaConnection K x (U x)) (V x),
    g.apply_comm x (g.leviCivitaConnection K x (V x)) (U x)]
  linarith

end ManifoldOpticalTensors

/-! ### 4. Trace Reductions and Manifold Raychaudhuri Identities -/

section ManifoldRaychaudhuri

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_M : Type*} [TopologicalSpace H_M] {I : ModelWithCorners ℝ E H_M}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H_M X] [T2Space X] [IsManifold I ∞ X]

/-- **Geodesic manifold Raychaudhuri identity**: for any smooth torsion-free connection `cov` on
`TX` and smooth geodesic vector field `K` (`∀ y, ∇_K K = 0`),
`K(div K) = -Ric(K, K) - tr((∇ K)²)`. -/
theorem mvfderiv_divVec_of_geodesic
    (cov : CovariantDerivative I E (fun x : X ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (ht : cov.torsion = 0)
    {K : Π y : X, TangentSpace I y} (hK : CMDiff ∞ (T% K))
    (hgeo : ∀ y : X, cov K y (K y) = 0) (x : X) :
    mvfderiv I (divVec cov K) x (K x) =
      -cov.ricciTensor x (K x) (K x) -
        LinearMap.trace ℝ (TangentSpace I x) ((cov K x).toLinearMap ^ 2) := by
  have hbase := divVec_covariantDerivative_self_sub_mvfderiv_divVec cov ht hK x
  have hzero : divVec cov (fun y ↦ cov K y (K y)) x = 0 := by
    have hfun : (fun y ↦ cov K y (K y)) = (0 : X → ℝ) • K := by
      funext y; simp [hgeo y]
    rw [hfun, divVec_def]
    have hmap : (cov ((0 : X → ℝ) • K) x).toLinearMap = 0 := by
      ext u
      have h0 : MDiffAt (0 : X → ℝ) x := mdifferentiableAt_const
      have h1 := CovariantDerivative.covariantDerivative_smul_section_apply cov h0
        ((hK x).mdifferentiableAt (by simp)) u
      have hmv : mvfderiv I (0 : X → ℝ) x u = 0 := by
        change mvfderiv I (fun _ : X ↦ (0 : ℝ)) x u = 0; rw [mvfderiv_const]; rfl
      rw [ContinuousLinearMap.coe_coe, h1, hmv]; simp
    rw [hmap, map_zero]
  linarith

/-- **Pregeodesic manifold Raychaudhuri identity**: for a smooth vector field `K` satisfying
`∇_K K = κ • K` with smooth inaffinity `κ : X → ℝ`,
`K(div K) = K(κ) + κ * div K - Ric(K, K) - tr((∇ K)²)`. -/
theorem mvfderiv_divVec_of_pregeodesic
    (cov : CovariantDerivative I E (fun x : X ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (ht : cov.torsion = 0)
    {K : Π y : X, TangentSpace I y} (hK : CMDiff ∞ (T% K))
    {κ : X → ℝ} (hκ : CMDiff ∞ κ)
    (hpre : ∀ y : X, cov K y (K y) = κ y • K y) (x : X) :
    mvfderiv I (divVec cov K) x (K x) =
      mvfderiv I κ x (K x) + κ x * divVec cov K x -
        cov.ricciTensor x (K x) (K x) -
        LinearMap.trace ℝ (TangentSpace I x) ((cov K x).toLinearMap ^ 2) := by
  have hbase := divVec_covariantDerivative_self_sub_mvfderiv_divVec cov ht hK x
  have hfun : (fun y ↦ cov K y (K y)) = κ • K := funext hpre
  have hdiv_smul : divVec cov (fun y ↦ cov K y (K y)) x =
      mvfderiv I κ x (K x) + κ x * divVec cov K x := by
    have := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
    rw [hfun, divVec_def]
    have hmap : (cov (κ • K) x).toLinearMap =
        κ x • (cov K x).toLinearMap + (mvfderiv I κ x).toLinearMap.smulRight (K x) := by
      ext u
      exact CovariantDerivative.covariantDerivative_smul_section_apply cov
        ((hκ x).mdifferentiableAt (by simp)) ((hK x).mdifferentiableAt (by simp)) u
    rw [hmap, map_add, map_smul, smul_eq_mul, LinearMap.trace_smulRight, ← divVec_def, add_comm]
    rfl
  linarith

private theorem trace_prod {M N : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N] (L : (M × N) →ₗ[ℝ] (M × N)) :
    LinearMap.trace ℝ (M × N) L =
      LinearMap.trace ℝ M ((LinearMap.fst ℝ M N).comp (L.comp (LinearMap.inl ℝ M N))) +
        LinearMap.trace ℝ N ((LinearMap.snd ℝ M N).comp (L.comp (LinearMap.inr ℝ M N))) := by
  have hdecomp : L = (L.comp (LinearMap.inl ℝ M N)).comp (LinearMap.fst ℝ M N) +
      (L.comp (LinearMap.inr ℝ M N)).comp (LinearMap.snd ℝ M N) := by
    refine LinearMap.ext fun p ↦ Prod.ext ?_ ?_
    · change (L p).1 = (L (p.1, 0)).1 + (L (0, p.2)).1
      rw [← Prod.fst_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    · change (L p).2 = (L (p.1, 0)).2 + (L (0, p.2)).2
      rw [← Prod.snd_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  conv_lhs => rw [hdecomp]
  rw [map_add]
  congr 1
  · exact (LinearMap.trace_comp_comm' (L.comp (LinearMap.inl ℝ M N)) (LinearMap.fst ℝ M N)).symm
  · exact (LinearMap.trace_comp_comm' (L.comp (LinearMap.inr ℝ M N)) (LinearMap.snd ℝ M N)).symm

private theorem trace_real (L : ℝ →ₗ[ℝ] ℝ) : LinearMap.trace ℝ ℝ L = L 1 := by
  have hL : L = (L 1) • LinearMap.id :=
    LinearMap.ext fun x ↦ by simpa [smul_eq_mul, mul_comm] using L.map_smul x 1
  conv_lhs => rw [hL]
  rw [map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

/-- Block-trace reduction for an endomorphism `A : V →ₗ[ℝ] V` preserving a lightlike hyperplane
`H` (`g (A v) ξ = 0`) with eigenvector `A ξ = κ • ξ` (`ξ ∈ H⊥`). -/
private theorem trace_and_trace_sq_of_null_screen {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {g : _root_.LinearMap.BilinForm ℝ V} {H S : Submodule ℝ V}
    (hS : g.IsScreenSubspace H S) {ξ : V} (hξ : ξ ∈ g.orthogonal H) (hξ0 : ξ ≠ 0)
    {A : V →ₗ[ℝ] V} {κ : ℝ} (hAξ : A ξ = κ • ξ) (hAH : ∀ v : V, g (A v) ξ = 0) :
    let γ := g.restrict S
    let hnd := hS.nondegenerate_restrict_screen
    let B : _root_.LinearMap.BilinForm ℝ S := (g.compLeft A).restrict S
    LinearMap.trace ℝ V A = TauCeti.Manifold.nullExpansion γ hnd B + κ ∧
      LinearMap.trace ℝ V (A ^ 2) = TauCeti.Manifold.bilinNormSq γ hnd B + κ ^ 2 := by
  intro γ hnd B
  let N := hS.lightlikeTransversalVec ξ
  have hSymm := hS.isLightlikeHyperplane.isSymm
  let toV : S × ℝ × ℝ →ₗ[ℝ] V :=
    { toFun := fun p ↦ (p.1 : V) + p.2.1 • ξ + p.2.2 • N
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]; abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply, smul_add,
          smul_smul, smul_eq_mul] }
  let fromV : V →ₗ[ℝ] S × ℝ × ℝ :=
    { toFun := fun v ↦
        (⟨hS.ambientScreenProj ξ v, hS.ambientScreenProj_mem_screen hξ hξ0 v⟩, g v N, g v ξ)
      map_add' := fun u v ↦ by ext <;> simp [map_add]
      map_smul' := fun c v ↦ by ext <;> simp [map_smul] }
  have hleft : ∀ v : V, toV (fromV v) = v := fun v ↦ (hS.eq_ambientScreenProj_add ξ v).symm
  have hright : ∀ p : S × ℝ × ℝ, fromV (toV p) = p := fun ⟨w, a, b⟩ ↦ by
    have hcoeff := hS.eq_ambientScreenProj_and_coeff_of_eq hξ hξ0 w.2 (a := a) (b := b)
      (v := (w : V) + a • ξ + b • N) rfl
    ext
    · exact hcoeff.1.symm
    · exact hcoeff.2.1.symm
    · exact hcoeff.2.2.symm
  let e : (S × ℝ × ℝ) ≃ₗ[ℝ] V :=
    LinearEquiv.ofLinearMap toV fromV (LinearMap.ext hleft) (LinearMap.ext hright)
  let A' : (S × ℝ × ℝ) →ₗ[ℝ] (S × ℝ × ℝ) := e.symm.toLinearMap.comp (A.comp e.toLinearMap)
  let Bop : S →ₗ[ℝ] S := γ.metricOp hnd B
  have hBop : ∀ w : S, ⟨hS.ambientScreenProj ξ (A w),
      hS.ambientScreenProj_mem_screen hξ hξ0 (A w)⟩ = Bop w := fun w ↦ by
    apply (γ.toDual hnd).injective; ext u
    have hξu : g ξ u = 0 :=
      hSymm.isRefl.eq_zero (hS.apply_eq_zero_of_mem_screen_of_mem_orthogonal u.1 u.2 ξ hξ)
    have hNu : g (hS.lightlikeTransversalVec ξ) u = 0 :=
      (hS.lightlikeTransversalVec_spec hξ hξ0).2.2 u.1 u.2
    have h1 : γ ⟨hS.ambientScreenProj ξ (A w),
        hS.ambientScreenProj_mem_screen hξ hξ0 (A w)⟩ u = g (A w) u := by
      change g (hS.ambientScreenProj ξ (A w)) u = g (A w) u
      conv_rhs => rw [hS.eq_ambientScreenProj_add ξ (A w)]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hξu, hNu, mul_zero, add_zero]
    change γ ⟨hS.ambientScreenProj ξ (A w), _⟩ u = γ (Bop w) u
    rw [h1, γ.apply_metricOp_apply]; rfl
  have htrace_split : ∀ L : (S × ℝ × ℝ) →ₗ[ℝ] (S × ℝ × ℝ),
      LinearMap.trace ℝ (S × ℝ × ℝ) L =
        LinearMap.trace ℝ S
          ((LinearMap.fst ℝ S (ℝ × ℝ)).comp (L.comp (LinearMap.inl ℝ S (ℝ × ℝ)))) +
        (L (0, 1, 0)).2.1 + (L (0, 0, 1)).2.2 := fun L ↦ by
    rw [trace_prod L, trace_prod, trace_real, trace_real, add_assoc]; rfl
  have hA'_w : ∀ w : S, (A' (w, 0, 0)).1 = Bop w ∧ (A' (w, 0, 0)).2.2 = 0 := fun w ↦
    ⟨by simpa [A', e, toV, fromV] using hBop w, by simpa [A', e, toV, fromV] using hAH w⟩
  have hA'_ξ : A' (0, 1, 0) = (0, κ, 0) := by
    have he1 : e (0, 1, 0) = ξ := by simp [e, toV]
    have h1 : A' (0, 1, 0) = e.symm (κ • ξ) := by simp [A', he1, hAξ]
    rw [h1, map_smul, ← he1, e.symm_apply_apply]; ext <;> simp
  have hA'_N_22 : (A' (0, 0, 1)).2.2 = 0 := by
    have he2 : toV (0, 0, 1) = N := by simp [toV]
    change g (A (toV (0, 0, 1))) ξ = 0; rw [he2]; exact hAH N
  have hA'2_w : ∀ w : S, ((A' ^ 2) (w, 0, 0)).1 = (Bop.comp Bop) w := fun w ↦ by
    have hsplit_w : A' (w, 0, 0) = (Bop w, 0, 0) + (A' (w, 0, 0)).2.1 • (0, 1, 0) := by
      ext <;> simp [(hA'_w w).1, (hA'_w w).2]
    change (A' (A' (w, 0, 0))).1 = Bop (Bop w)
    rw [hsplit_w, map_add, map_smul, hA'_ξ]; simp [(hA'_w (Bop w)).1]
  have hA'2_ξ : (A' ^ 2) (0, 1, 0) = (0, κ ^ 2, 0) := by
    change A' (A' (0, 1, 0)) = (0, κ ^ 2, 0)
    have h0 : (0, κ, 0) = κ • ((0, 1, 0) : S × ℝ × ℝ) := by ext <;> simp
    rw [hA'_ξ, h0, map_smul, hA'_ξ]; ext <;> simp [sq]
  have hA'2_N_22 : ((A' ^ 2) (0, 0, 1)).2.2 = 0 := hAH _
  constructor
  · have hconj : A = e.conj A' := by ext v; simp [A', LinearEquiv.conj_apply]
    rw [hconj, LinearMap.trace_conj', htrace_split A', hA'_ξ, hA'_N_22, add_zero]
    have hblk : (LinearMap.fst ℝ S (ℝ × ℝ)).comp (A'.comp (LinearMap.inl ℝ S (ℝ × ℝ))) = Bop :=
      LinearMap.ext fun w ↦ (hA'_w w).1
    rw [hblk, TauCeti.Manifold.nullExpansion_def, _root_.LinearMap.BilinForm.metricTrace_def]
  · have hconj : A ^ 2 = e.conj (A' ^ 2) := by ext v; simp [A', sq, LinearEquiv.conj_apply]
    rw [hconj, LinearMap.trace_conj', htrace_split (A' ^ 2), hA'2_ξ, hA'2_N_22, add_zero]
    have hblk : (LinearMap.fst ℝ S (ℝ × ℝ)).comp ((A' ^ 2).comp (LinearMap.inl ℝ S (ℝ × ℝ))) =
        Bop.comp Bop := LinearMap.ext fun w ↦ hA'2_w w
    rw [hblk, TauCeti.Manifold.bilinNormSq_def]

/-- **Null Manifold Raychaudhuri Equation**: for a smooth null geodesic vector field `K`
(`g(K, K) = 0`, `∇_K K = 0`) at `x` with `sigNeg (g x) = 1` and screen subspace `S` (`dim S ≠ 0`),
`K(div K) = -Ric(K, K) - (θ² / dim S + |σ|² - |ω|²)`. -/
theorem null_raychaudhuri_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    {K : Π y : X, TangentSpace I y} (hK : CMDiff ∞ (T% K))
    (hnull : ∀ y : X, g y (K y) (K y) = 0)
    (hgeo : ∀ y : X, g.leviCivitaConnection K y (K y) = 0)
    {x : X} {H S : Submodule ℝ (TangentSpace I x)}
    (hS : (g x).toBilinForm.IsScreenSubspace H S)
    (hsig : sigNeg (g x).toBilinForm.toQuadraticMap = 1)
    (hKx : K x ∈ (g x).toBilinForm.orthogonal H) (hKx0 : K x ≠ 0)
    (hdim : Module.finrank ℝ S ≠ 0) :
    let γ := (g x).toBilinForm.restrict S
    let hnd := hS.nondegenerate_restrict_screen
    let B := nullOpticalBilin g K x S
    mvfderiv I (divVec g.leviCivitaConnection K) x (K x) =
      -g.leviCivitaConnection.ricciTensor x (K x) (K x) -
        ((TauCeti.Manifold.nullExpansion γ hnd B) ^ 2 / (Module.finrank ℝ S : ℝ) +
          TauCeti.Manifold.bilinNormSq γ hnd
            (TauCeti.Manifold.traceFreeShear γ hnd (nullDeformationBilin g K x S)) -
          PaperLib.LinearMap.BilinForm.frobeniusNormSq γ hnd (nullVorticityBilin g K x S)) := by
  have := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  intro γ hnd B
  have htr := trace_and_trace_sq_of_null_screen hS hKx hKx0 (κ := 0) (by simpa using hgeo x)
    (fun v ↦ apply_leviCivita_self_eq_zero_of_const g hK hnull v)
  have hpos : ∀ w : S, w ≠ 0 → 0 < γ w w := fun w hw ↦
    PaperLib.LinearMap.BilinForm.IsScreenSubspace.posDef_restrict_screen_of_sigNeg_eq_one hS
      hsig w hw
  have hopt := PaperLib.LinearMap.BilinForm.bilinNormSq_eq_expansion_shear_sub_vorticity (γ := γ)
    ⟨fun u v ↦ g.apply_comm x u v⟩ hnd hpos hdim B
  have hray := mvfderiv_divVec_of_geodesic g.leviCivitaConnection
    g.isLeviCivitaConnection_leviCivitaConnection.torsion hK hgeo x
  rw [hray, htr.2, zero_pow two_ne_zero, add_zero,
    show ((g x).toBilinForm.compLeft (g.leviCivitaConnection K x).toLinearMap).restrict S = B
      from rfl, hopt]
  rfl

/-- **Null Focusing Inequality** (twist-free + Null Convergence Condition):
if `K` is twist-free on `S` and `0 ≤ Ric(K_x, K_x)`, then `K(div K) ≤ -(div K)² / dim S`. -/
theorem null_raychaudhuri_le_of_twistFree_ncc
    (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    {K : Π y : X, TangentSpace I y} (hK : CMDiff ∞ (T% K))
    (hnull : ∀ y : X, g y (K y) (K y) = 0)
    (hgeo : ∀ y : X, g.leviCivitaConnection K y (K y) = 0)
    {x : X} {H S : Submodule ℝ (TangentSpace I x)}
    (hS : (g x).toBilinForm.IsScreenSubspace H S)
    (hsig : sigNeg (g x).toBilinForm.toQuadraticMap = 1)
    (hKx : K x ∈ (g x).toBilinForm.orthogonal H) (hKx0 : K x ≠ 0)
    (hdim : Module.finrank ℝ S ≠ 0)
    (htwist : (nullOpticalBilin g K x S).IsSymm)
    (hncc : 0 ≤ g.leviCivitaConnection.ricciTensor x (K x) (K x)) :
    mvfderiv I (divVec g.leviCivitaConnection K) x (K x) ≤
      -(divVec g.leviCivitaConnection K x) ^ 2 / (Module.finrank ℝ S : ℝ) := by
  have := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let γ := (g x).toBilinForm.restrict S
  let hnd := hS.nondegenerate_restrict_screen
  let B := nullOpticalBilin g K x S
  have htr := trace_and_trace_sq_of_null_screen hS hKx hKx0 (κ := 0) (by simpa using hgeo x)
    (fun v ↦ apply_leviCivita_self_eq_zero_of_const g hK hnull v)
  have hdiv : divVec g.leviCivitaConnection K x = TauCeti.Manifold.nullExpansion γ hnd B := by
    rw [divVec_def, htr.1, add_zero]; rfl
  have heq := null_raychaudhuri_eq g hK hnull hgeo hS hsig hKx hKx0 hdim
  have hvort : nullVorticityBilin g K x S = 0 :=
    (nullVorticityBilin_eq_zero_iff_isSymm g K x S).mpr htwist
  have hpos : ∀ w : S, w ≠ 0 → 0 < γ w w := fun w hw ↦
    PaperLib.LinearMap.BilinForm.IsScreenSubspace.posDef_restrict_screen_of_sigNeg_eq_one hS
      hsig w hw
  have hγ_symm : γ.IsSymm := ⟨fun u v ↦ g.apply_comm x u v⟩
  have hshear_nn : 0 ≤ TauCeti.Manifold.bilinNormSq γ hnd
      (TauCeti.Manifold.traceFreeShear γ hnd (nullDeformationBilin g K x S)) :=
    TauCeti.Manifold.bilinNormSq_nonneg_of_posDef hγ_symm hnd hpos
      (TauCeti.Manifold.isSymm_traceFreeShear hγ_symm hnd
        (PaperLib.LinearMap.BilinForm.isSymm_symmPart B))
  dsimp only at heq
  rw [hdiv, heq, hvort, PaperLib.LinearMap.BilinForm.frobeniusNormSq_zero γ hnd, sub_zero, neg_div]
  linarith

/-- Block-trace reduction for an endomorphism `A : V →ₗ[ℝ] V` orthogonal to a unit timelike
vector `U` (`g U U = -1`, `A U = 0`, `g (A v) U = 0`). -/
private theorem trace_and_trace_sq_of_timelike_screen {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {g : _root_.LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    {U : V} (hU : g U U = -1)
    {A : V →ₗ[ℝ] V} (hAU : A U = 0) (hAorth : ∀ v : V, g (A v) U = 0)
    (hndS : (g.restrict (g.orthogonal (Submodule.span ℝ {U}))).Nondegenerate) :
    let S := g.orthogonal (Submodule.span ℝ {U})
    let γ := g.restrict S
    let B : _root_.LinearMap.BilinForm ℝ S := (g.compLeft A).restrict S
    LinearMap.trace ℝ V A = TauCeti.Manifold.nullExpansion γ hndS B ∧
      LinearMap.trace ℝ V (A ^ 2) = TauCeti.Manifold.bilinNormSq γ hndS B := by
  intro S γ B
  have hUorth : ∀ w : S, g w U = 0 := fun w ↦ hg.isRefl.eq_zero
    (_root_.LinearMap.BilinForm.mem_orthogonal_iff.mp w.2 U (Submodule.mem_span_singleton_self U))
  let toV : S × ℝ →ₗ[ℝ] V :=
    { toFun := fun p ↦ (p.1 : V) + p.2 • U
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]; abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply, smul_add,
          smul_smul, smul_eq_mul] }
  let projS : V →ₗ[ℝ] S :=
    { toFun := fun v ↦ ⟨v + g v U • U, by
        rw [_root_.LinearMap.BilinForm.mem_orthogonal_iff]
        intro x hx
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        simp only [map_add, map_smul, LinearMap.smul_apply, smul_eq_mul, hU, hg.eq U v]; ring⟩
      map_add' := fun u v ↦ by ext; simp [map_add, add_smul]; abel
      map_smul' := fun c v ↦ by ext; simp [map_smul, smul_add, smul_smul] }
  let fromV : V →ₗ[ℝ] S × ℝ :=
    { toFun := fun v ↦ (projS v, -g v U)
      map_add' := fun u v ↦ by ext <;> simp [map_add]; ring
      map_smul' := fun c v ↦ by ext <;> simp [map_smul] }
  have hleft : ∀ v : V, toV (fromV v) = v := fun v ↦ by
    change v + g v U • U + (-g v U) • U = v; rw [neg_smul, add_neg_cancel_right]
  have hright : ∀ p : S × ℝ, fromV (toV p) = p := fun ⟨w, a⟩ ↦ by
    have hgwU : g ((w : V) + a • U) U = -a := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hUorth w, hU]; ring
    ext
    · change (w : V) + a • U + g ((w : V) + a • U) U • U = w
      rw [hgwU, neg_smul, add_neg_cancel_right]
    · change -g ((w : V) + a • U) U = a; rw [hgwU, neg_neg]
  let e : (S × ℝ) ≃ₗ[ℝ] V :=
    LinearEquiv.ofLinearMap toV fromV (LinearMap.ext hleft) (LinearMap.ext hright)
  let A' : (S × ℝ) →ₗ[ℝ] (S × ℝ) := e.symm.toLinearMap.comp (A.comp e.toLinearMap)
  let Bop : S →ₗ[ℝ] S := γ.metricOp hndS B
  have hBop : ∀ w : S, projS (A w) = Bop w := fun w ↦ by
    apply (γ.toDual hndS).injective; ext u
    have h1 : γ (projS (A w)) u = g (A w) u := by
      change g (A w + g (A w) U • U) u = g (A w) u
      rw [hAorth w, zero_smul, add_zero]
    change γ (projS (A w)) u = γ (Bop w) u
    rw [h1, γ.apply_metricOp_apply]; rfl
  have hA'_w : ∀ w : S, A' (w, 0) = (Bop w, 0) := fun w ↦ by
    ext
    · simpa [A', e, toV, fromV] using hBop w
    · simpa [A', e, toV, fromV] using hAorth w
  have hA'_U : A' (0, 1) = 0 := by
    have he1 : e (0, 1) = U := by simp [e, toV]
    simp [A', he1, hAU]
  have htrace_split : ∀ L : (S × ℝ) →ₗ[ℝ] (S × ℝ),
      LinearMap.trace ℝ (S × ℝ) L =
        LinearMap.trace ℝ S ((LinearMap.fst ℝ S ℝ).comp (L.comp (LinearMap.inl ℝ S ℝ))) +
        (L (0, 1)).2 := fun L ↦ by rw [trace_prod L, trace_real]; rfl
  constructor
  · have hconj : A = e.conj A' := by ext v; simp [A', LinearEquiv.conj_apply]
    rw [hconj, LinearMap.trace_conj', htrace_split A', hA'_U, Prod.snd_zero, add_zero]
    have hblk : (LinearMap.fst ℝ S ℝ).comp (A'.comp (LinearMap.inl ℝ S ℝ)) = Bop :=
      LinearMap.ext fun w ↦ by simp [hA'_w w]
    rw [hblk, TauCeti.Manifold.nullExpansion_def, _root_.LinearMap.BilinForm.metricTrace_def]
  · have hconj : A ^ 2 = e.conj (A' ^ 2) := by ext v; simp [A', sq, LinearEquiv.conj_apply]
    rw [hconj, LinearMap.trace_conj', htrace_split (A' ^ 2)]
    have hA'2_U : (A' ^ 2) (0, 1) = 0 := by change A' (A' (0, 1)) = 0; rw [hA'_U, map_zero]
    have hblk : (LinearMap.fst ℝ S ℝ).comp ((A' ^ 2).comp (LinearMap.inl ℝ S ℝ)) = Bop.comp Bop :=
      LinearMap.ext fun w ↦ by
        change (A' (A' (w, 0))).1 = Bop (Bop w); rw [hA'_w w, hA'_w (Bop w)]
    rw [hA'2_U, Prod.snd_zero, add_zero, hblk, TauCeti.Manifold.bilinNormSq_def]

/-- **Timelike Manifold Raychaudhuri Equation**: for a smooth unit timelike geodesic vector field
`U` (`g(U, U) = -1`, `∇_U U = 0`) at `x` with `sigNeg (g x) = 1` and `S = (ℝ U_x)⊥` (`dim S ≠ 0`),
`U(div U) = -Ric(U, U) - (θ² / dim S + |σ|² - |ω|²)`. -/
theorem timelike_raychaudhuri_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    {U : Π y : X, TangentSpace I y} (hU : CMDiff ∞ (T% U))
    (hunit : ∀ y : X, g y (U y) (U y) = -1)
    (hgeo : ∀ y : X, g.leviCivitaConnection U y (U y) = 0)
    {x : X} (hsig : sigNeg (g x).toBilinForm.toQuadraticMap = 1)
    (hdim : Module.finrank ℝ ((g x).toBilinForm.orthogonal (Submodule.span ℝ {U x})) ≠ 0) :
    let S := (g x).toBilinForm.orthogonal (Submodule.span ℝ {U x})
    let γ := (g x).toBilinForm.restrict S
    let hpos : ∀ w : S, w ≠ 0 → 0 < γ w w := fun w hw ↦
      TauCeti.Manifold.pos_of_ortho_timelike_of_sigNeg_eq_one ⟨fun u v ↦ g.apply_comm x u v⟩
        (g.nondegenerate x) hsig (show g x (U x) (U x) < 0 by rw [hunit x]; norm_num)
        (_root_.LinearMap.BilinForm.mem_orthogonal_iff.mp w.2 (U x)
          (Submodule.mem_span_singleton_self (U x)))
        (fun h ↦ hw (Subtype.ext h))
    let hnd : γ.Nondegenerate :=
      _root_.LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun w hw ↦ by
        by_contra hw0; exact (hpos w hw0).ne' (hw w)
    let B := nullOpticalBilin g U x S
    mvfderiv I (divVec g.leviCivitaConnection U) x (U x) =
      -g.leviCivitaConnection.ricciTensor x (U x) (U x) -
        ((TauCeti.Manifold.nullExpansion γ hnd B) ^ 2 / (Module.finrank ℝ S : ℝ) +
          TauCeti.Manifold.bilinNormSq γ hnd
            (TauCeti.Manifold.traceFreeShear γ hnd (nullDeformationBilin g U x S)) -
          PaperLib.LinearMap.BilinForm.frobeniusNormSq γ hnd (nullVorticityBilin g U x S)) := by
  have := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  intro S γ hpos hnd B
  have htr := trace_and_trace_sq_of_timelike_screen ⟨fun u v ↦ g.apply_comm x u v⟩ (hunit x)
    (hgeo x) (fun v ↦ apply_leviCivita_self_eq_zero_of_const g hU hunit v) hnd
  have hopt := PaperLib.LinearMap.BilinForm.bilinNormSq_eq_expansion_shear_sub_vorticity (γ := γ)
    ⟨fun u v ↦ g.apply_comm x u v⟩ hnd hpos hdim B
  have hray := mvfderiv_divVec_of_geodesic g.leviCivitaConnection
    g.isLeviCivitaConnection_leviCivitaConnection.torsion hU hgeo x
  rw [hray, htr.2,
    show ((g x).toBilinForm.compLeft (g.leviCivitaConnection U x).toLinearMap).restrict S = B
      from rfl, hopt]
  rfl

/-- **Timelike Focusing Inequality** (twist-free + Timelike Convergence Condition):
if `U` is twist-free on `S = (ℝ U_x)⊥` and `0 ≤ Ric(U_x, U_x)`, then
`U(div U) ≤ -(div U)² / dim S`. -/
theorem timelike_raychaudhuri_le_of_twistFree_tcc
    (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    {U : Π y : X, TangentSpace I y} (hU : CMDiff ∞ (T% U))
    (hunit : ∀ y : X, g y (U y) (U y) = -1)
    (hgeo : ∀ y : X, g.leviCivitaConnection U y (U y) = 0)
    {x : X} (hsig : sigNeg (g x).toBilinForm.toQuadraticMap = 1)
    (hdim : Module.finrank ℝ ((g x).toBilinForm.orthogonal (Submodule.span ℝ {U x})) ≠ 0)
    (htwist : (nullOpticalBilin g U x
      ((g x).toBilinForm.orthogonal (Submodule.span ℝ {U x}))).IsSymm)
    (htcc : 0 ≤ g.leviCivitaConnection.ricciTensor x (U x) (U x)) :
    mvfderiv I (divVec g.leviCivitaConnection U) x (U x) ≤
      -(divVec g.leviCivitaConnection U x) ^ 2 /
        (Module.finrank ℝ ((g x).toBilinForm.orthogonal (Submodule.span ℝ {U x})) : ℝ) := by
  have := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let S := (g x).toBilinForm.orthogonal (Submodule.span ℝ {U x})
  let γ := (g x).toBilinForm.restrict S
  have hpos : ∀ w : S, w ≠ 0 → 0 < γ w w := fun w hw ↦
    TauCeti.Manifold.pos_of_ortho_timelike_of_sigNeg_eq_one ⟨fun u v ↦ g.apply_comm x u v⟩
      (g.nondegenerate x) hsig (show g x (U x) (U x) < 0 by rw [hunit x]; norm_num)
      (_root_.LinearMap.BilinForm.mem_orthogonal_iff.mp w.2 (U x)
        (Submodule.mem_span_singleton_self (U x)))
      (fun h ↦ hw (Subtype.ext h))
  let hnd : γ.Nondegenerate :=
    _root_.LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun w hw ↦ by
      by_contra hw0; exact (hpos w hw0).ne' (hw w)
  let B := nullOpticalBilin g U x S
  have htr := trace_and_trace_sq_of_timelike_screen ⟨fun u v ↦ g.apply_comm x u v⟩ (hunit x)
    (hgeo x) (fun v ↦ apply_leviCivita_self_eq_zero_of_const g hU hunit v) hnd
  have hdiv : divVec g.leviCivitaConnection U x = TauCeti.Manifold.nullExpansion γ hnd B := by
    rw [divVec_def, htr.1]; rfl
  have heq := timelike_raychaudhuri_eq g hU hunit hgeo hsig hdim
  have hvort : nullVorticityBilin g U x S = 0 :=
    (nullVorticityBilin_eq_zero_iff_isSymm g U x S).mpr htwist
  have hγ_symm : γ.IsSymm := ⟨fun u v ↦ g.apply_comm x u v⟩
  have hshear_nn : 0 ≤ TauCeti.Manifold.bilinNormSq γ hnd
      (TauCeti.Manifold.traceFreeShear γ hnd (nullDeformationBilin g U x S)) :=
    TauCeti.Manifold.bilinNormSq_nonneg_of_posDef hγ_symm hnd hpos
      (TauCeti.Manifold.isSymm_traceFreeShear hγ_symm hnd
        (PaperLib.LinearMap.BilinForm.isSymm_symmPart B))
  dsimp only at heq
  rw [hdiv, heq, hvort, PaperLib.LinearMap.BilinForm.frobeniusNormSq_zero γ hnd, sub_zero, neg_div]
  linarith

end ManifoldRaychaudhuri

/-! ### 5. Riccati Focusing, Finite-Affine-Parameter Blowup, and Trapped-Surface / MOTS Bridges -/

section RiccatiFocusing

/-- **Reciprocal Raychaudhuri Comparison Inequality**: if `θ'(s) ≤ -θ(s)² / n` on `[0, T]` with
`0 < n` and `θ(0) < 0`, then `θ(s) < 0` and `(θ 0)⁻¹ + s / n ≤ (θ s)⁻¹` on `[0, T]`. -/
theorem raychaudhuri_inv_lower_bound {θ θ' : ℝ → ℝ} {n T : ℝ}
    (hn : 0 < n) (hT : 0 ≤ T) (hθ0 : θ 0 < 0)
    (hderiv : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt θ (θ' s) s)
    (hineq : ∀ s ∈ Set.Icc (0 : ℝ) T, θ' s ≤ -θ s ^ 2 / n) :
    ∀ s ∈ Set.Icc (0 : ℝ) T, θ s < 0 ∧ (θ 0)⁻¹ + s / n ≤ (θ s)⁻¹ := by
  have hanti : AntitoneOn θ (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ by
        have hle := hineq s (interior_subset hs); rw [neg_div] at hle
        have hsq : 0 ≤ θ s ^ 2 / n := div_nonneg (sq_nonneg _) hn.le
        linarith)
  have hneg : ∀ s ∈ Set.Icc (0 : ℝ) T, θ s < 0 := fun s hs ↦
    lt_of_le_of_lt (hanti ⟨le_rfl, hT⟩ hs hs.1) hθ0
  let f : ℝ → ℝ := fun s ↦ (θ s)⁻¹ - s / n
  have hfderiv : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt f (-θ' s / θ s ^ 2 - 1 / n) s := fun s hs ↦
    ((hderiv s hs).inv (hneg s hs).ne).sub ((hasDerivAt_id s).div_const n)
  have hfmono : MonotoneOn f (Set.Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun s hs ↦ (hfderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hfderiv s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ by
        have hsq_pos : 0 < θ s ^ 2 := sq_pos_of_ne_zero (hneg s (interior_subset hs)).ne
        have hle := hineq s (interior_subset hs); rw [neg_div] at hle
        have hdiv : 1 / n ≤ -θ' s / θ s ^ 2 := by
          rw [le_div_iff₀ hsq_pos]
          calc (1 / n) * θ s ^ 2 = θ s ^ 2 / n := by ring
            _ ≤ -θ' s := by linarith
        linarith)
  intro s hs
  refine ⟨hneg s hs, ?_⟩
  have hle : f 0 ≤ f s := hfmono ⟨le_rfl, hT⟩ hs hs.1
  dsimp only [f] at hle; rw [zero_div, sub_zero] at hle; linarith

/-- **Finite-Affine-Parameter Focal Bound**: if `θ'(s) ≤ -θ(s)² / n` on `[0, T]` with `0 < n`
and `θ(0) < 0`, then `T < -n / θ(0)`. -/
theorem raychaudhuri_focal_affine_bound {θ θ' : ℝ → ℝ} {n T : ℝ}
    (hn : 0 < n) (hT : 0 ≤ T) (hθ0 : θ 0 < 0)
    (hderiv : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt θ (θ' s) s)
    (hineq : ∀ s ∈ Set.Icc (0 : ℝ) T, θ' s ≤ -θ s ^ 2 / n) :
    T < -n / θ 0 := by
  have ⟨hTneg, hinv⟩ := raychaudhuri_inv_lower_bound hn hT hθ0 hderiv hineq T ⟨hT, le_rfl⟩
  have hsum : (θ 0)⁻¹ + T / n < 0 := lt_of_le_of_lt hinv (inv_lt_zero.mpr hTneg)
  have h2 : T < (-(θ 0)⁻¹) * n := (div_lt_iff₀ hn).mp (by linarith)
  have h3 : (-(θ 0)⁻¹) * n = -n / θ 0 := by ring
  linarith

/-- **Raychaudhuri Riccati Blowup**: no smooth solution on `[0, -n / θ(0)]` with `0 < n` and
`θ(0) < 0` can satisfy `θ'(s) ≤ -θ(s)² / n` throughout `[0, -n / θ(0)]`. -/
theorem raychaudhuri_riccati_blowup {θ θ' : ℝ → ℝ} {n : ℝ}
    (hn : 0 < n) (hθ0 : θ 0 < 0)
    (hderiv : ∀ s ∈ Set.Icc (0 : ℝ) (-n / θ 0), HasDerivAt θ (θ' s) s)
    (hineq : ∀ s ∈ Set.Icc (0 : ℝ) (-n / θ 0), θ' s ≤ -θ s ^ 2 / n) :
    False := by
  have hT : 0 ≤ -n / θ 0 := by
    rw [show -n / θ 0 = n / (-θ 0) by ring]
    exact (div_pos hn (neg_pos.mpr hθ0)).le
  exact lt_irrefl _ (raychaudhuri_focal_affine_bound hn hT hθ0 hderiv hineq)

/-- **Trapped-Surface Focal Affine Bounds**: if `IsTrappedAt (θ 0) (θBar 0)` and both expansions
satisfy the `2`-dimensional null Riccati inequality on `[0, T]` and `[0, TBar]`, then
`T < -2 / θ 0` and `TBar < -2 / θBar 0`. -/
theorem isTrappedAt_focal_affine_bounds {θ θ' θBar θBar' : ℝ → ℝ} {T TBar : ℝ}
    (hT : 0 ≤ T) (hTBar : 0 ≤ TBar)
    (htrap : IsTrappedAt (θ 0) (θBar 0))
    (hderiv : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt θ (θ' s) s)
    (hineq : ∀ s ∈ Set.Icc (0 : ℝ) T, θ' s ≤ -θ s ^ 2 / 2)
    (hderivBar : ∀ s ∈ Set.Icc (0 : ℝ) TBar, HasDerivAt θBar (θBar' s) s)
    (hineqBar : ∀ s ∈ Set.Icc (0 : ℝ) TBar, θBar' s ≤ -θBar s ^ 2 / 2) :
    T < -2 / θ 0 ∧ TBar < -2 / θBar 0 :=
  ⟨raychaudhuri_focal_affine_bound two_pos hT htrap.1 hderiv hineq,
   raychaudhuri_focal_affine_bound two_pos hTBar htrap.2 hderivBar hineqBar⟩

/-- **MOTS Monotonicity under the Null Convergence Condition**: at a marginally outer trapped
point (`θ = 0`), `θ' = -Ric - (θ² / n + |σ|²)` with `Ric ≥ 0` and `|σ|² ≥ 0` yields `θ' ≤ 0`
(and `θ' < 0` strictly whenever `Ric + |σ|² > 0`). -/
theorem isMarginallyOuterTrappedAt_deriv_nonpos {θ θBar θ' ric shearSq n : ℝ}
    (hmots : IsMarginallyOuterTrappedAt θ θBar)
    (hray : θ' = -ric - (θ ^ 2 / n + shearSq))
    (hncc : 0 ≤ ric) (hshear : 0 ≤ shearSq) :
    θ' ≤ 0 ∧ (0 < ric + shearSq → θ' < 0) := by
  rw [hray, hmots.1, zero_pow two_ne_zero, zero_div, zero_add]
  exact ⟨by linarith, fun h ↦ by linarith⟩

/-- **Closed Trapped Surface Focusing Corollary**: at every point of a closed trapped surface
`IsClosedTrappedSurface g τ cov ι`, both initial null expansions are strictly negative and yield
explicit focal affine bounds `T < -2 / θ₀` and `TBar < -2 / θBar₀`. -/
theorem isClosedTrappedSurface_focal_affine_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {S : Type*} [TopologicalSpace S] [ChartedSpace G S] [FiniteDimensional ℝ F]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g}
    {cov : CovariantDerivative I E (fun x : X ↦ TangentSpace I x)}
    {ι : S → X} (hcts : IsClosedTrappedSurface g τ cov (J := J) ι) :
    ∃ (e₃ e₄ : Π x : X, TangentSpace I x), ∀ s : S,
      ∃ hnd : (inducedMetric g (J := J) ι s).Nondegenerate,
        let θ₀ := nullExpansion (inducedMetric g (J := J) ι s) hnd
          (nullSecondFundForm g cov (J := J) ι e₄ s)
        let θBar₀ := nullExpansion (inducedMetric g (J := J) ι s) hnd
          (nullSecondFundForm g cov (J := J) ι e₃ s)
        θ₀ < 0 ∧ θBar₀ < 0 ∧
        (∀ {θ θ' : ℝ → ℝ} {T : ℝ}, 0 ≤ T → θ 0 = θ₀ →
          (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt θ (θ' t) t) →
          (∀ t ∈ Set.Icc (0 : ℝ) T, θ' t ≤ -θ t ^ 2 / 2) → T < -2 / θ₀) ∧
        (∀ {θBar θBar' : ℝ → ℝ} {TBar : ℝ}, 0 ≤ TBar → θBar 0 = θBar₀ →
          (∀ t ∈ Set.Icc (0 : ℝ) TBar, HasDerivAt θBar (θBar' t) t) →
          (∀ t ∈ Set.Icc (0 : ℝ) TBar, θBar' t ≤ -θBar t ^ 2 / 2) → TBar < -2 / θBar₀) := by
  obtain ⟨_, _, _, e₃, e₄, _, _, _, htrap⟩ := hcts
  refine ⟨e₃, e₄, fun s ↦ ?_⟩
  obtain ⟨hnd, hs⟩ := htrap s
  refine ⟨hnd, hs.1, hs.2, ?_, ?_⟩
  · intro θ θ' T hT h0 hd hi
    simpa only [h0] using raychaudhuri_focal_affine_bound two_pos hT (h0 ▸ hs.1) hd hi
  · intro θBar θBar' TBar hT h0 hd hi
    simpa only [h0] using raychaudhuri_focal_affine_bound two_pos hT (h0 ▸ hs.2) hd hi

end RiccatiFocusing

/-! ### 6. Non-Degenerate Concrete Witnesses -/

section ConcreteWitnesses

/-- **Minkowski Null Hyperplane Screen Positivity Witness**: the screen subspace of
`PseudoRiemannian.minkowskiNullHypersurface` carries a strictly positive-definite metric. -/
theorem posDef_minkowskiNullScreen (y : Fin 4 → ℝ) :
    ((PseudoRiemannian.minkowskiFourMetric y).toBilinForm.restrict
      (PseudoRiemannian.minkowskiNullScreen.map
        PseudoRiemannian.minkowskiNullHyperplane.subtype)).toQuadraticMap.PosDef := by
  have hsig : sigNeg (PseudoRiemannian.minkowskiFourMetric y).toBilinForm.toQuadraticMap = 1 := by
    rw [← ContMDiffNondegenerateMetric.signature_snd PseudoRiemannian.minkowskiFourMetric y,
      PseudoRiemannian.signature_minkowskiFourMetric y]
  exact PaperLib.LinearMap.BilinForm.IsScreenSubspace.posDef_restrict_screen_of_sigNeg_eq_one
    (PseudoRiemannian.isScreenSubspace_minkowskiNullHyperplane y) hsig

open VectorField in
private theorem leviCivitaConnection_minkowskiFourMetric_const (a y : Fin 4 → ℝ) :
    PseudoRiemannian.minkowskiFourMetric.leviCivitaConnection
      (fun z : Fin 4 → ℝ ↦ (a : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) z)) y = 0 := by
  let C (b : Fin 4 → ℝ) : Π z : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) z := fun _ ↦ b
  have hC (b : Fin 4 → ℝ) :
      MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent (T% (C b)) y :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const b)
  ext v
  refine (PseudoRiemannian.minkowskiFourMetric.nondegenerate y).1 _ fun w ↦ ?_
  have hk := PseudoRiemannian.minkowskiFourMetric.two_apply_leviCivitaConnection_eq_koszul
    (X := C v) (Y := C a) (Z := C w) (hC v) (hC a) (hC w)
  have hbr (b₁ b₂ : Fin 4 → ℝ) : mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (C b₁) (C b₂) y = 0 :=
    mlieBracket_const_model_space b₁ b₂ y
  have hd (b₁ b₂ : Fin 4 → ℝ) (u : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y) :
      mvfderiv 𝓘(ℝ, Fin 4 → ℝ)
        (fun z ↦ PseudoRiemannian.minkowskiFourMetric z (C b₁ z) (C b₂ z)) y u = 0 := by
    have hfun : (fun z : Fin 4 → ℝ ↦ PseudoRiemannian.minkowskiFourMetric z (C b₁ z) (C b₂ z)) =
        fun _ ↦ -b₁ 0 * b₂ 0 + b₁ 1 * b₂ 1 + b₁ 2 * b₂ 2 + b₁ 3 * b₂ 3 :=
      funext fun z ↦ PseudoRiemannian.minkowskiFourMetric_apply z b₁ b₂
    rw [hfun, mvfderiv_const, zero_apply]
  rw [ContMDiffNondegenerateMetric.koszul_apply] at hk
  rw [hd a w v, hd w v a, hd v a w, hbr v a, hbr v w, hbr a w] at hk
  simp only [map_zero, zero_apply, add_zero, sub_zero] at hk
  rw [ContinuousLinearMap.toBilinForm_apply]
  change 2 * PseudoRiemannian.minkowskiFourMetric y
    (PseudoRiemannian.minkowskiFourMetric.leviCivitaConnection
      (fun z : Fin 4 → ℝ ↦ (a : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) z)) y v) w = 0 at hk
  linarith

/-- **Minkowski Null Hyperplane Zero Optical Tensor Witness**: for `ξ(y) = ![1, 1, 0, 0]`, the
screen optical bilinear form, expansion, shear, and vorticity vanish identically. -/
theorem nullOpticalBilin_minkowskiNull_eq_zero (y : Fin 4 → ℝ) :
    let ξ : Π z : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) z := fun _ ↦ ![1, 1, 0, 0]
    let S : Submodule ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y) :=
      PseudoRiemannian.minkowskiNullScreen.map PseudoRiemannian.minkowskiNullHyperplane.subtype
    let γ : _root_.LinearMap.BilinForm ℝ S :=
      (PseudoRiemannian.minkowskiFourMetric y).toBilinForm.restrict S
    let hnd : γ.Nondegenerate :=
      (PseudoRiemannian.isScreenSubspace_minkowskiNullHyperplane y).nondegenerate_restrict_screen
    nullOpticalBilin PseudoRiemannian.minkowskiFourMetric ξ y S = 0 ∧
      nullExpansion γ hnd (nullOpticalBilin PseudoRiemannian.minkowskiFourMetric ξ y S) = 0 ∧
      traceFreeShear γ hnd
        (nullDeformationBilin PseudoRiemannian.minkowskiFourMetric ξ y S) = 0 ∧
      nullVorticityBilin PseudoRiemannian.minkowskiFourMetric ξ y S = 0 := by
  intro ξ S γ hnd
  have hcov := leviCivitaConnection_minkowskiFourMetric_const ![1, 1, 0, 0] y
  have hopt : nullOpticalBilin PseudoRiemannian.minkowskiFourMetric ξ y S = 0 := by
    refine _root_.LinearMap.ext fun u ↦ _root_.LinearMap.ext fun v ↦ ?_
    change nullOpticalBilin PseudoRiemannian.minkowskiFourMetric ξ y S u v = 0
    rw [nullOpticalBilin_apply]
    dsimp only [ξ]
    rw [hcov]
    simp
  have hdef0 : nullDeformationBilin PseudoRiemannian.minkowskiFourMetric ξ y S = 0 := by
    rw [nullDeformationBilin_def, hopt]
    refine _root_.LinearMap.ext fun u ↦ _root_.LinearMap.ext fun v ↦ ?_; simp
  have hvort0 : nullVorticityBilin PseudoRiemannian.minkowskiFourMetric ξ y S = 0 := by
    rw [nullVorticityBilin_def, hopt]
    refine _root_.LinearMap.ext fun u ↦ _root_.LinearMap.ext fun v ↦ ?_; simp
  refine ⟨hopt, by rw [hopt, nullExpansion_zero], by rw [hdef0, traceFreeShear_zero], hvort0⟩

/-- **Minkowski Spherical Null Congruence Witness**: `θ(r) = 2 / r` satisfies `θ'(r) = -θ(r)² / 2`
for `r ≠ 0`, and the ingoing congruence `s ↦ -2 / (r₀ - s)` attains the exact focal bound
`-2 / θ_in(0) = r₀`. -/
theorem hasDerivAt_minkowskiSphericalNullExpansion {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ 2 / s) (-(2 / r) ^ 2 / 2) r ∧
      (0 < r → ∀ s < r,
        HasDerivAt (fun t : ℝ ↦ -2 / (r - t)) (-(-2 / (r - s)) ^ 2 / 2) s ∧
          -2 / (-2 / (r - 0)) = r) := by
  refine ⟨?_, fun _ s hs ↦ ⟨?_, ?_⟩⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) * s⁻¹) ((2 : ℝ) * -(r ^ 2)⁻¹) r :=
      (hasDerivAt_inv hr).const_mul 2
    convert hd using 1
    · ext s; rw [div_eq_mul_inv]
    · field_simp [hr]
  · have hne : r - s ≠ 0 := sub_ne_zero.mpr hs.ne'
    have hsub : HasDerivAt (fun t : ℝ ↦ r - t) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub r
    have hmul : HasDerivAt (fun t : ℝ ↦ (-2 : ℝ) * (r - t)⁻¹)
        ((-2 : ℝ) * (-(-1) / (r - s) ^ 2)) s := (hsub.inv hne).const_mul (-2)
    convert hmul using 1
    · ext t; rw [div_eq_mul_inv]
    · field_simp [hne]
  · rw [sub_zero]; field_simp [hr]

/-- **Schwarzschild Eddington--Finkelstein Horizon MOTS Witness**: at `r = 2M` (`0 < M`), the
horizon `2`-sphere is marginally outer trapped with `θ_out = 0`, `θ_in = -1 / M < 0`, and zero
trace-free shear. -/
private theorem schwarzschild_horizon_mots_witness {M : ℝ} (hM : 0 < M) {x : Fin 4 → ℝ}
    (hx : x ∈ Lorentzian.efExteriorDomain) (heq : x 1 = 2 * M) :
    let γ := efSphereMetric x
    let hnd := efSphereMetric_nondegenerate hx
    let χOut := efSphereNullSecondFundForm (schwarzschildLapse M) schwarzschildLapseDt
      (schwarzschildLapseDr M) x (schwarzschildNullOut M (x 1))
    let χIn := efSphereNullSecondFundForm (schwarzschildLapse M) schwarzschildLapseDt
      (schwarzschildLapseDr M) x schwarzschildNullIn
    nullExpansion γ hnd χOut = 0 ∧
      nullExpansion γ hnd χIn = -1 / M ∧
      traceFreeShear γ hnd χOut = 0 ∧
      IsMarginallyOuterTrappedAt (nullExpansion γ hnd χOut) (nullExpansion γ hnd χIn) := by
  intro γ hnd χOut χIn
  refine ⟨?_, ?_, (traceFreeShear_schwarzschildNull_eq_zero M hx).1,
    isMarginallyOuterTrappedAt_schwarzschild_horizon hM hx heq⟩
  · rw [nullExpansion_schwarzschildNullOut M hx, heq,
      div_self (mul_ne_zero two_ne_zero hM.ne')]; ring
  · rw [nullExpansion_schwarzschildNullIn M hx, heq]; field_simp [hM.ne']

/-- **Schwarzschild Eddington--Finkelstein Interior Trapped Sphere Witness**: for `0 < r < 2M`,
both null expansions are strictly negative (`IsTrappedAt`) with explicit positive focal affine
bounds `-2 / θ_out = r² / (2M - r)` and `-2 / θ_in = r`. -/
private theorem schwarzschild_interior_trapped_focal_witness {M : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ Lorentzian.efExteriorDomain) (hlt : x 1 < 2 * M) :
    let γ := efSphereMetric x
    let hnd := efSphereMetric_nondegenerate hx
    let χOut := efSphereNullSecondFundForm (schwarzschildLapse M) schwarzschildLapseDt
      (schwarzschildLapseDr M) x (schwarzschildNullOut M (x 1))
    let χIn := efSphereNullSecondFundForm (schwarzschildLapse M) schwarzschildLapseDt
      (schwarzschildLapseDr M) x schwarzschildNullIn
    IsTrappedAt (nullExpansion γ hnd χOut) (nullExpansion γ hnd χIn) ∧
      -2 / nullExpansion γ hnd χOut = (x 1) ^ 2 / (2 * M - x 1) ∧
      -2 / nullExpansion γ hnd χIn = x 1 ∧
      0 < -2 / nullExpansion γ hnd χOut ∧
      0 < -2 / nullExpansion γ hnd χIn := by
  intro γ hnd χOut χIn
  have hr : 0 < x 1 := hx.1
  have hsub : 0 < 2 * M - x 1 := sub_pos.mpr hlt
  have hbf_out : -2 / nullExpansion γ hnd χOut = (x 1) ^ 2 / (2 * M - x 1) := by
    rw [nullExpansion_schwarzschildNullOut M hx]
    have h1 : 1 - 2 * M / x 1 = -(2 * M - x 1) / x 1 := by field_simp [hr.ne']; ring
    rw [h1]
    field_simp [hr.ne', hsub.ne']
  have hbf_in : -2 / nullExpansion γ hnd χIn = x 1 := by
    rw [nullExpansion_schwarzschildNullIn M hx]; field_simp [hr.ne']
  exact ⟨isTrappedAt_schwarzschild hx hlt, hbf_out, hbf_in,
    hbf_out ▸ div_pos (sq_pos_of_pos hr) hsub, hbf_in ▸ hr⟩

end ConcreteWitnesses

end PaperLib.LorentzianSpacetime

end

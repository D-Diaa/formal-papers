/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.AlgebraicGeometry.HodgeStructure.SiegelSpace.SiegelReductionDomain

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Cuspidal Boundary Strata, Parabolic Heights, Decay Estimates, and Siegel Volume Finiteness

This module builds on `SiegelReductionDomain` to formalize cuspidal geometry and analysis along
Siegel sets following Baily–Borel (1966), Borel (1969, Ch. II), Siegel (1943), and Faltings–Chai
(1990, Ch. V):
- **Cuspidal boundary strata**: `CuspidalStratum`, `IsCuspidalStratum`, complex codimension formula
  `2 * boundaryStratumCodim g S = r * (2g + 1 - r)`, closure poset `StandardStratumLe`, and the
  Siegel `Φ`-block projection `siegelPhiBlock`.
- **Parabolic heights along Siegel sets**: abstract Iwasawa heights `torusParabolicHeight` /
  `iwasawaParabolicHeight`, Siegel determinant and rank-`r` cusp heights `siegelDetHeight` /
  `siegelCuspHeight`, explicit lower bounds on `siegelUpperHalfDomain`, and parabolic invariance.
- **Exponential and polynomial cuspidal decay**: `HasExponentialCuspidalDecay`,
  `HasRapidPolynomialDecay`, factorial transfer, Petersson-weight uniform bounds, classical `SL(2)`
  cusp `q`-series exponential decay, and higher-genus Siegel Fourier mode decay via AM–GM.
- **Volume finiteness of Siegel domains**: exact hyperbolic volume `2u / t` of `upperHalfSiegelSet`,
  finite volume of `ModularGroup.fd` and finite `GL(2, ℝ)`-translate unions, and all-genus Siegel
  Jacobi volume finiteness `∫⁻ d in siegelDiagonalCone g t v, siegelJacobiDensity g d < ⊤`.
- **Ground evaluations and sharpness counterexamples**: closed `0`-binder checks for `SL(2, ℤ)`,
  `Sp(4, ℤ)`, and sharp boundary failure at `t = 0` and for nonzero constant terms.
-/

public section

namespace PaperLib.SiegelSpace

open Matrix UpperHalfPlane ModularGroup MeasureTheory
open scoped MatrixGroups Modular NNReal ENNReal Nat Pointwise

/-! ### 1. Cuspidal Boundary Strata and the Siegel `Φ`-Block Projection -/

/-- Data for a cuspidal boundary stratum of `𝔖_g`: isotropic rank `r` and symplectic twist `M`. -/
structure CuspidalStratum (g : ℕ) where
  /-- Dimension `r` of the isotropic subspace of `ℝ ^ (2 * g)` (rational over `ℚ` in arithmetic
  settings) determining the boundary cusp. -/
  cuspRank : ℕ
  /-- Symplectic element `M ∈ Sp(2g, ℝ)` moving the standard rank-`r` boundary component to this
  cusp (`M · F_r = S`). -/
  parabolicTwist : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ

/-- Predicate stating that `S` defines a valid cuspidal boundary stratum of `𝔖_g`. -/
@[expose]
def IsCuspidalStratum {g : ℕ} (S : CuspidalStratum g) : Prop :=
  S.cuspRank ≤ g ∧ S.parabolicTwist ∈ Matrix.symplecticGroup (Fin g) ℝ

/-- Genus `g - r` of the boundary Siegel component `𝔖_{g - r}` attached to `S`. -/
@[expose]
def boundaryComponentGenus (g : ℕ) (S : CuspidalStratum g) : ℕ :=
  g - S.cuspRank

/-- Complex dimension `g (g + 1) / 2` of the Siegel upper half-space `𝔖_g`. -/
@[expose]
def siegelSpaceComplexDim (g : ℕ) : ℕ :=
  g * (g + 1) / 2

/-- Complex codimension of the boundary component `𝔖_{g - r}` inside the Baily–Borel closure. -/
@[expose]
def boundaryStratumCodim (g : ℕ) (S : CuspidalStratum g) : ℕ :=
  siegelSpaceComplexDim g - siegelSpaceComplexDim (boundaryComponentGenus g S)

/-- Standard rank-`r` cuspidal stratum of `𝔖_g` with trivial symplectic twist `1`. -/
@[expose]
def standardCuspidalStratum (g r : ℕ) : CuspidalStratum g :=
  ⟨r, 1⟩

/-- Closure incidence order among cuspidal strata within the same parabolic twist: higher
isotropic rank lies in the closure of lower isotropic rank. -/
@[expose]
def StandardStratumLe {g : ℕ} (S₁ S₂ : CuspidalStratum g) : Prop :=
  S₁.parabolicTwist = S₂.parabolicTwist ∧ S₂.cuspRank ≤ S₁.cuspRank

/-- The standard rank-`r` stratum is valid whenever `r ≤ g`. -/
@[simp]
theorem isCuspidalStratum_standard {g r : ℕ} (hr : r ≤ g) :
    IsCuspidalStratum (standardCuspidalStratum g r) :=
  ⟨hr, Submonoid.one_mem _⟩

/-- Exact doubled complex dimension `2 * siegelSpaceComplexDim g = g * (g + 1)`. -/
theorem two_mul_siegelSpaceComplexDim (g : ℕ) :
    2 * siegelSpaceComplexDim g = g * (g + 1) := by
  have heven : 2 ∣ g * (g + 1) := by
    rcases Nat.even_or_odd g with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  exact Nat.mul_div_cancel' heven

/-- Exact Baily–Borel complex codimension formula:
`2 * boundaryStratumCodim g S = r * (2g + 1 - r)` whenever `r = S.cuspRank ≤ g`. -/
theorem boundaryStratumCodim_formula {g : ℕ} {S : CuspidalStratum g} (hS : S.cuspRank ≤ g) :
    2 * boundaryStratumCodim g S = S.cuspRank * (2 * g + 1 - S.cuspRank) := by
  have hle : siegelSpaceComplexDim (g - S.cuspRank) ≤ siegelSpaceComplexDim g :=
    Nat.div_le_div_right (Nat.mul_le_mul (Nat.sub_le g S.cuspRank)
      (Nat.add_le_add_right (Nat.sub_le g S.cuspRank) 1))
  zify [boundaryStratumCodim, boundaryComponentGenus, hle, hS,
    show S.cuspRank ≤ 2 * g + 1 by omega]
  have h1 : (2 : ℤ) * (siegelSpaceComplexDim g : ℤ) = (g : ℤ) * ((g : ℤ) + 1) := by
    exact_mod_cast two_mul_siegelSpaceComplexDim g
  have h2 : (2 : ℤ) * (siegelSpaceComplexDim (g - S.cuspRank) : ℤ) =
      ((g : ℤ) - (S.cuspRank : ℤ)) * (((g : ℤ) - (S.cuspRank : ℤ)) + 1) := by
    have hnat := two_mul_siegelSpaceComplexDim (g - S.cuspRank)
    zify [hS] at hnat; exact hnat
  linarith

/-- The open stratum (`r = 0`) has complex codimension `0`. -/
@[simp]
theorem boundaryStratumCodim_zero (g : ℕ) :
    boundaryStratumCodim g (standardCuspidalStratum g 0) = 0 := by
  simp [boundaryStratumCodim, boundaryComponentGenus, standardCuspidalStratum]

/-- The `0`-dimensional cusp (`r = g`) has complex codimension `g (g + 1) / 2`. -/
@[simp]
theorem boundaryStratumCodim_maximal (g : ℕ) :
    boundaryStratumCodim g (standardCuspidalStratum g g) = siegelSpaceComplexDim g := by
  simp [boundaryStratumCodim, boundaryComponentGenus, standardCuspidalStratum,
    siegelSpaceComplexDim]

/-- Complex codimension is order-reversing with respect to boundary closure inclusion. -/
theorem boundaryStratumCodim_anti_of_standardStratumLe {g : ℕ} {S₁ S₂ : CuspidalStratum g}
    (hle : StandardStratumLe S₁ S₂) :
    boundaryStratumCodim g S₂ ≤ boundaryStratumCodim g S₁ := by
  refine Nat.sub_le_sub_left ?_ _
  exact Nat.div_le_div_right (Nat.mul_le_mul (Nat.sub_le_sub_left hle.2 g)
    (Nat.add_le_add_right (Nat.sub_le_sub_left hle.2 g) 1))

/-- Leading `k × k` principal block restriction `𝔖_g → 𝔖_k` (Siegel `Φ`-boundary projection). -/
@[expose]
noncomputable def siegelPhiBlock {g k : ℕ} (hk : k ≤ g)
    (τ : Matrix.SiegelUpperHalfSpace (Fin g)) : Matrix.SiegelUpperHalfSpace (Fin k) :=
  Matrix.SiegelUpperHalfSpace.ofIsSiegelUpperHalf
    (τ := τ.val.submatrix (Fin.castLE hk) (Fin.castLE hk))
    (Matrix.isSiegelUpperHalf_iff.mpr ⟨by
      ext i j
      simpa [Matrix.transpose_apply, Matrix.submatrix_apply] using
        congrFun (congrFun τ.isSymm.eq (Fin.castLE hk i)) (Fin.castLE hk j), by
      have him_symm :
          ((τ.val.submatrix (Fin.castLE hk) (Fin.castLE hk)).map Complex.im).IsSymm := by
        ext i j
        simpa [Matrix.transpose_apply, Matrix.submatrix_apply] using
          congrFun (congrFun τ.isSymm_im.eq (Fin.castLE hk i)) (Fin.castLE hk j)
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (Matrix.isHermitian_iff_isSymm.mpr him_symm) fun x hx ↦ ?_
      let extX : Fin g → ℝ := fun i ↦ if hi : i.1 < k then x ⟨i.1, hi⟩ else 0
      have hext_cast : ∀ i : Fin k, extX (Fin.castLE hk i) = x i := fun i ↦ by
        simp [extX, i.2]
      have hext_ne : extX ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by
        simpa [hext_cast i] using congrFun h0 (Fin.castLE hk i))
      have hpos : 0 < extX ⬝ᵥ (τ.im *ᵥ extX) := by
        simpa [star_trivial] using (τ.im_def.symm ▸ τ.posDef_im).dotProduct_mulVec_pos hext_ne
      have hquad : extX ⬝ᵥ (τ.im *ᵥ extX) =
          x ⬝ᵥ ((τ.val.submatrix (Fin.castLE hk) (Fin.castLE hk)).map Complex.im *ᵥ x) := by
        have hsum_cast : ∀ (f : Fin g → ℝ), (∀ i : Fin g, ¬ i.1 < k → f i = 0) →
            ∑ i : Fin g, f i = ∑ i : Fin k, f (Fin.castLE hk i) := fun f hf ↦ by
          rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hk))
            (Finset.subset_univ _) (fun i _ hi ↦ hf i fun hlt ↦ hi (Finset.mem_image.mpr
              ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)),
            Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hk h)]
        simp only [dotProduct, Matrix.mulVec]
        rw [hsum_cast _ (fun i hi ↦ by simp [extX, hi])]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hext_cast i]
        congr 1
        rw [hsum_cast _ (fun j hj ↦ by simp [extX, hj])]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [hext_cast j]; simp [Matrix.SiegelUpperHalfSpace.im_apply]
      simpa [star_trivial, hquad] using hpos⟩)

/-- Underlying matrix of `siegelPhiBlock hk τ`. -/
@[simp]
theorem val_siegelPhiBlock {g k : ℕ} (hk : k ≤ g) (τ : Matrix.SiegelUpperHalfSpace (Fin g)) :
    (siegelPhiBlock hk τ).val = τ.val.submatrix (Fin.castLE hk) (Fin.castLE hk) :=
  Matrix.SiegelUpperHalfSpace.val_ofIsSiegelUpperHalf _

/-- Imaginary part of `siegelPhiBlock hk τ` is the leading `k × k` principal submatrix of `Im τ`. -/
@[simp]
theorem im_siegelPhiBlock {g k : ℕ} (hk : k ≤ g) (τ : Matrix.SiegelUpperHalfSpace (Fin g)) :
    (siegelPhiBlock hk τ).im = τ.im.submatrix (Fin.castLE hk) (Fin.castLE hk) := by
  ext i j
  simp [Matrix.SiegelUpperHalfSpace.im_apply, Matrix.submatrix_apply]

/-- Leading principal `k × k` submatrix of a Jacobi matrix `Uᵀ diag(d) U` equals the Jacobi matrix
of its leading `k × k` triangular and diagonal blocks. -/
theorem submatrix_jacobiMatrix_castLE {g k : ℕ} (hk : k ≤ g) {U : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hU : IsUnitUpperTriangular U) :
    (jacobiMatrix U d).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      jacobiMatrix (U.submatrix (Fin.castLE hk) (Fin.castLE hk)) (d ∘ Fin.castLE hk) := by
  ext i j
  simp only [Matrix.submatrix_apply, jacobiMatrix_apply, Function.comp_apply]
  rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hk)) (Finset.subset_univ _)
    (fun m _ hm ↦ by
      have hge : k ≤ m.1 := Nat.le_of_not_lt fun hlt ↦ hm (Finset.mem_image.mpr
        ⟨⟨m.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      have hlt : Fin.castLE hk i < m := Fin.lt_def.mpr (lt_of_lt_of_le i.2 hge)
      rw [hU.2 m (Fin.castLE hk i) hlt]; ring),
    Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hk h)]

/-- Determinant of the `Φ`-projected imaginary part in Jacobi coordinates:
`det (Im (siegelPhiBlock hk τ)) = ∏ i : Fin k, d i`. -/
theorem det_im_siegelPhiBlock_of_jacobi {g k : ℕ} (hk : k ≤ g)
    {τ : Matrix.SiegelUpperHalfSpace (Fin g)} {U : Matrix (Fin g) (Fin g) ℝ} {d : Fin g → ℝ}
    (hU : IsUnitUpperTriangular U) (him : τ.im = jacobiMatrix U d) :
    (siegelPhiBlock hk τ).im.det = ∏ i : Fin k, d (Fin.castLE hk i) := by
  have hUsub : IsUnitUpperTriangular (U.submatrix (Fin.castLE hk) (Fin.castLE hk)) :=
    ⟨fun i ↦ hU.1 (Fin.castLE hk i),
      fun i j hji ↦ hU.2 (Fin.castLE hk i) (Fin.castLE hk j) hji⟩
  rw [im_siegelPhiBlock, him, submatrix_jacobiMatrix_castLE hk hU, det_jacobiMatrix hUsub]
  rfl

/-! ### 2. Parabolic Heights Along Siegel Sets -/

/-- Abstract split-torus parabolic height `a ↦ ∏ r, (a^r)^(-w r)` attached to weights `w`. -/
@[expose]
noncomputable def torusParabolicHeight {G α : Type*} [Fintype α]
    (I : IwasawaSplitting G α) (w : α → ℝ) (a : G) : ℝ :=
  ∏ r : α, (I.simpleRoot r a) ^ (-w r)

/-- Abstract Iwasawa parabolic height `g ↦ ∏ r, (a(g)^r)^(-w r)` on `G`. -/
@[expose]
noncomputable def iwasawaParabolicHeight {G α : Type*} [Fintype α]
    (I : IwasawaSplitting G α) (w : α → ℝ) (g : G) : ℝ :=
  torusParabolicHeight I w (I.projA g)

/-- Positivity of `torusParabolicHeight` on the split torus `A`. -/
theorem torusParabolicHeight_pos {G α : Type*} [Group G] [Fintype α]
    {I : IwasawaSplitting G α} (hI : IsIwasawaDecomposition I) (w : α → ℝ)
    {a : G} (ha : a ∈ I.torus) : 0 < torusParabolicHeight I w a :=
  Finset.prod_pos fun r _ ↦ Real.rpow_pos_of_pos (hI.2.2.1 a ha r) _

/-- Positivity of `iwasawaParabolicHeight` on all of `G`. -/
theorem iwasawaParabolicHeight_pos {G α : Type*} [Group G] [Fintype α]
    {I : IwasawaSplitting G α} (hI : IsIwasawaDecomposition I) (w : α → ℝ) (g : G) :
    0 < iwasawaParabolicHeight I w g :=
  torusParabolicHeight_pos hI w (hI.2.1 g).2.1

/-- Multiplicativity of `torusParabolicHeight` on `A`. -/
theorem torusParabolicHeight_mul {G α : Type*} [Group G] [Fintype α]
    {I : IwasawaSplitting G α} (hI : IsIwasawaDecomposition I) (w : α → ℝ)
    {a₁ a₂ : G} (ha₁ : a₁ ∈ I.torus) (ha₂ : a₂ ∈ I.torus) :
    torusParabolicHeight I w (a₁ * a₂) =
      torusParabolicHeight I w a₁ * torusParabolicHeight I w a₂ := by
  simp only [torusParabolicHeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [hI.2.2.2.1 r a₁ a₂ ha₁ ha₂,
    Real.mul_rpow (hI.2.2.1 a₁ ha₁ r).le (hI.2.2.1 a₂ ha₂ r).le]

/-- Lower bound on `torusParabolicHeight` across the split-torus Siegel cone `A_t`:
if `w r ≥ 0` and `0 < t`, then `∏ r, t ^ (-w r) ≤ torusParabolicHeight I w a`. -/
theorem torusParabolicHeight_ge_of_mem_splitTorusCone {G α : Type*} [Group G] [Fintype α]
    {I : IwasawaSplitting G α} (hI : IsIwasawaDecomposition I) {w : α → ℝ}
    (hw : ∀ r, 0 ≤ w r) {t : ℝ} (ht : 0 < t) {a : G} (ha : a ∈ splitTorusCone I t) :
    ∏ r : α, t ^ (-w r) ≤ torusParabolicHeight I w a := by
  refine Finset.prod_le_prod₀ (fun r _ ↦ (Real.rpow_pos_of_pos ht _).le) fun r _ ↦ ?_
  have hpos := hI.2.2.1 a ha.1 r
  rw [Real.rpow_neg ht.le, Real.rpow_neg hpos.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hpos _) (Real.rpow_le_rpow hpos.le (ha.2 r) (hw r))

/-- Lower bound on `iwasawaParabolicHeight` across a general Siegel set `𝔖_{Ω, t}` when
`Ω ⊆ I.unipotent`, `w ≥ 0`, and `0 < t`. -/
theorem iwasawaParabolicHeight_ge_of_mem_siegelSet {G α : Type*} [Group G] [Fintype α]
    {I : IwasawaSplitting G α} (hI : IsIwasawaDecomposition I) {Ω : Set G}
    (hΩ : Ω ⊆ I.unipotent) {w : α → ℝ} (hw : ∀ r, 0 ≤ w r) {t : ℝ} (ht : 0 < t) {g : G}
    (hg : g ∈ siegelSet I Ω t) :
    ∏ r : α, t ^ (-w r) ≤ iwasawaParabolicHeight I w g := by
  rcases hg with ⟨n, hn, a, ha, k, hk, rfl⟩
  rw [iwasawaParabolicHeight, (hI.2.2.2.2.2.2 n (hΩ hn) a ha.1 k hk).2.1]
  exact torusParabolicHeight_ge_of_mem_splitTorusCone hI hw ht ha

/-- For `sl2IwasawaSplitting` with unit weight, `iwasawaParabolicHeight` equals `Im (g • I)`. -/
@[simp]
theorem iwasawaParabolicHeight_sl2_eq_im (g : SL(2, ℝ)) :
    iwasawaParabolicHeight sl2IwasawaSplitting (fun _ ↦ 1) g = (g • UpperHalfPlane.I).im := by
  simp [iwasawaParabolicHeight, torusParabolicHeight, Real.rpow_neg_one]

/-- Total Siegel parabolic height `τ ↦ det (Im τ)` on `𝔖_g`. -/
@[expose]
noncomputable def siegelDetHeight {g : ℕ} (τ : Matrix.SiegelUpperHalfSpace (Fin g)) : ℝ :=
  τ.im.det

/-- Rank-`r` cuspidal parabolic height `det (Im τ) / det (Im (Φ_{g-r}(τ)))` on `𝔖_g`. -/
@[expose]
noncomputable def siegelCuspHeight {g : ℕ} (τ : Matrix.SiegelUpperHalfSpace (Fin g))
    (r : ℕ) : ℝ :=
  τ.im.det / (siegelPhiBlock (Nat.sub_le g r) τ).im.det

/-- Strict positivity of `siegelDetHeight τ`. -/
theorem siegelDetHeight_pos {g : ℕ} (τ : Matrix.SiegelUpperHalfSpace (Fin g)) :
    0 < siegelDetHeight τ :=
  (τ.im_def.symm ▸ τ.posDef_im).det_pos

/-- Strict positivity of `siegelCuspHeight τ r`. -/
theorem siegelCuspHeight_pos {g : ℕ} (τ : Matrix.SiegelUpperHalfSpace (Fin g)) (r : ℕ) :
    0 < siegelCuspHeight τ r :=
  div_pos (siegelDetHeight_pos τ) (siegelDetHeight_pos (siegelPhiBlock (Nat.sub_le g r) τ))

/-- At cusp rank `0`, `siegelCuspHeight τ 0 = 1`. -/
@[simp]
theorem siegelCuspHeight_zero {g : ℕ} (τ : Matrix.SiegelUpperHalfSpace (Fin g)) :
    siegelCuspHeight τ 0 = 1 := by
  have hsub : (siegelPhiBlock (Nat.sub_le g 0) τ).im.det = τ.im.det := by
    rw [im_siegelPhiBlock]
    have hcast : τ.im.submatrix (Fin.castLE (Nat.sub_le g 0)) (Fin.castLE (Nat.sub_le g 0)) =
        τ.im.submatrix (finCongr (Nat.sub_zero g)) (finCongr (Nat.sub_zero g)) := by
      ext i j; rfl
    rw [hcast, Matrix.det_submatrix_equiv_self]
  rw [siegelCuspHeight, hsub]
  exact div_self (siegelDetHeight_pos τ).ne'

/-- At maximal cusp rank `g`, `siegelCuspHeight τ g = siegelDetHeight τ`. -/
@[simp]
theorem siegelCuspHeight_full {g : ℕ} (τ : Matrix.SiegelUpperHalfSpace (Fin g)) :
    siegelCuspHeight τ g = siegelDetHeight τ := by
  have hdet0 : (siegelPhiBlock (Nat.sub_le g g) τ).im.det = 1 := by
    have hempty : IsEmpty (Fin (g - g)) := by rw [Nat.sub_self]; infer_instance
    exact Matrix.det_isEmpty
  rw [siegelCuspHeight, hdet0, div_one, siegelDetHeight]

/-- Jacobi factorization of the rank-`r` cusp height:
`siegelCuspHeight τ r = ∏ i ≥ g - r, d i`. -/
theorem siegelCuspHeight_eq_prod_jacobi {g : ℕ} {τ : Matrix.SiegelUpperHalfSpace (Fin g)}
    {U : Matrix (Fin g) (Fin g) ℝ} {d : Fin g → ℝ} (hU : IsUnitUpperTriangular U)
    (hd : PosDiag d) (him : τ.im = jacobiMatrix U d) (r : ℕ) :
    siegelCuspHeight τ r =
      ∏ i ∈ Finset.univ.filter (fun i : Fin g ↦ g - r ≤ i.1), d i := by
  rw [siegelCuspHeight, him, det_jacobiMatrix hU,
    det_im_siegelPhiBlock_of_jacobi (Nat.sub_le g r) hU him]
  have hsplit := (Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i : Fin g ↦ g - r ≤ i.1) d).symm
  have hlow : ∏ i ∈ Finset.univ.filter (fun i : Fin g ↦ ¬ g - r ≤ i.1), d i =
      ∏ i : Fin (g - r), d (Fin.castLE (Nat.sub_le g r) i) := by
    have hset : Finset.univ.filter (fun i : Fin g ↦ ¬ g - r ≤ i.1) =
        Finset.univ.image (Fin.castLE (Nat.sub_le g r)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Finset.mem_image]
      exact ⟨fun h ↦ ⟨⟨i.1, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
    rw [hset, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castLE_injective _ h)]
  have hpos : ∏ i : Fin (g - r), d (Fin.castLE (Nat.sub_le g r) i) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ hd _).ne'
  rw [hsplit, hlow, mul_div_cancel_right₀ _ hpos]

/-- Explicit lower bound for `siegelCuspHeight τ r` on `siegelUpperHalfDomain g t u v`
(`0 < t`, `0 < v`). -/
theorem siegelCuspHeight_ge_of_mem_siegelUpperHalfDomain {g : ℕ} {t u v : ℝ} (ht : 0 < t)
    (hv : 0 < v) {τ : Matrix.SiegelUpperHalfSpace (Fin g)}
    (hτ : τ ∈ siegelUpperHalfDomain g t u v) {r : ℕ} (hr : r ≤ g) :
    v ^ r * t ^ (-(∑ i ∈ Finset.univ.filter (fun i : Fin g ↦ g - r ≤ i.1), (i.1 : ℤ))) ≤
      siegelCuspHeight τ r := by
  rcases hτ with ⟨_, U, d, hU, hd, him, _, hdb, hdv⟩
  rw [siegelCuspHeight_eq_prod_jacobi hU hd him r]
  have hcard : (Finset.univ.filter (fun i : Fin g ↦ g - r ≤ i.1)).card = r := by
    have himg : (Finset.univ.filter (fun i : Fin g ↦ g - r ≤ i.1)).image Fin.val =
        Finset.Ico (g - r) g := by
      ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ico]
      exact ⟨fun ⟨i, hi, hm⟩ ↦ hm ▸ ⟨hi, i.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨m, h2⟩, h1, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]; omega
  have hterm : ∀ i : Fin g, v * t ^ (-(i.1 : ℤ)) ≤ d i := fun i ↦ by
    have hg : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
    have hstep : d ⟨0, hg⟩ ≤ t ^ i.1 * d i := by
      simpa using diag_le_pow_mul_of_adjacent ht.le hdb (show (⟨0, hg⟩ : Fin g) ≤ i from
        Nat.zero_le i.1)
    rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos ht i.1), mul_comm]
    exact (hdv hg).trans hstep
  have hprod_zpow : ∀ s : Finset (Fin g),
      ∏ i ∈ s, t ^ (-(i.1 : ℤ)) = t ^ (-(∑ i ∈ s, (i.1 : ℤ))) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih => rw [Finset.prod_cons, Finset.sum_cons, ih, neg_add, zpow_add₀ ht.ne']
  calc v ^ r * t ^ (-(∑ i ∈ Finset.univ.filter (fun i : Fin g ↦ g - r ≤ i.1), (i.1 : ℤ)))
      = ∏ i ∈ Finset.univ.filter (fun i : Fin g ↦ g - r ≤ i.1), (v * t ^ (-(i.1 : ℤ))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, hprod_zpow]
    _ ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin g ↦ g - r ≤ i.1), d i :=
        Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg hv.le (zpow_nonneg ht.le _))
          (fun i _ ↦ hterm i)

/-- Invariance of `siegelDetHeight` under real symmetric translations `siegelUnipotent B`. -/
theorem siegelDetHeight_spAct_siegelUnipotent {g : ℕ} {B : Matrix (Fin g) (Fin g) ℝ}
    (hB : B.IsSymm) (τ : Matrix.SiegelUpperHalfSpace (Fin g)) :
    siegelDetHeight (spAct (siegelUnipotent B) (siegelUnipotent_mem_symplecticGroup hB) τ) =
      siegelDetHeight τ := by
  rw [siegelDetHeight, det_im_spAct, spDenom_siegelUnipotent, Matrix.det_one, map_one, div_one,
    siegelDetHeight]

/-- Twisted cuspidal height at an arbitrary cuspidal stratum `S` via the inverse symplectic twist
`S.parabolicTwist⁻¹` sending `S` back to the standard rank-`r` boundary component:
`siegelCuspHeight (spAct S.parabolicTwist⁻¹ (inv_mem_symplecticGroup hS.2) τ) S.cuspRank`. -/
@[expose]
noncomputable def stratumCuspHeight {g : ℕ} (S : CuspidalStratum g) (hS : IsCuspidalStratum S)
    (τ : Matrix.SiegelUpperHalfSpace (Fin g)) : ℝ :=
  siegelCuspHeight (spAct S.parabolicTwist⁻¹ (inv_mem_symplecticGroup hS.2) τ) S.cuspRank

/-- Positivity of the twisted cuspidal height `stratumCuspHeight`. -/
theorem stratumCuspHeight_pos {g : ℕ} {S : CuspidalStratum g} (hS : IsCuspidalStratum S)
    (τ : Matrix.SiegelUpperHalfSpace (Fin g)) : 0 < stratumCuspHeight S hS τ :=
  siegelCuspHeight_pos _ _

/-- On the standard rank-`r` stratum (`parabolicTwist = 1`), `stratumCuspHeight` reduces to
`siegelCuspHeight τ r`. -/
@[simp]
theorem stratumCuspHeight_standard {g r : ℕ} (hr : r ≤ g)
    (τ : Matrix.SiegelUpperHalfSpace (Fin g)) :
    stratumCuspHeight (standardCuspidalStratum g r) (isCuspidalStratum_standard hr) τ =
      siegelCuspHeight τ r := by
  simp [stratumCuspHeight, standardCuspidalStratum]

/-- At any maximal-rank (`0`-dimensional) cusp `S` (`S.cuspRank = g`), the twisted cuspidal
height equals `det (Im τ) / ‖det (Q(M⁻¹, τ))‖ ^ 2`. -/
theorem stratumCuspHeight_maximal {g : ℕ} {S : CuspidalStratum g} (hS : IsCuspidalStratum S)
    (hr : S.cuspRank = g) (τ : Matrix.SiegelUpperHalfSpace (Fin g)) :
    stratumCuspHeight S hS τ =
      τ.im.det / Complex.normSq (spDenom S.parabolicTwist⁻¹ τ).det := by
  rw [stratumCuspHeight, hr, siegelCuspHeight_full, siegelDetHeight, det_im_spAct]

/-- Scaling of `siegelDetHeight` under Levi elements `siegelLevi A`:
`det (Im (siegelLevi A • τ)) = |det A| ^ 2 * det (Im τ)`. -/
theorem siegelDetHeight_spAct_siegelLevi {g : ℕ} (A : Matrix.GeneralLinearGroup (Fin g) ℝ)
    (τ : Matrix.SiegelUpperHalfSpace (Fin g)) :
    siegelDetHeight (spAct (siegelLevi A) (siegelLevi_mem_symplecticGroup A) τ) =
      |A.val.det| ^ 2 * siegelDetHeight τ := by
  rw [siegelDetHeight, det_im_spAct, spDenom_siegelLevi]
  have hmap : ((A.valᵀ)⁻¹.map Complex.ofRealHom).det = (((A.valᵀ)⁻¹).det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom (A.valᵀ)⁻¹).symm
  have hdet_Q : ((A.valᵀ)⁻¹.map Complex.ofRealHom).det = ((A.val.det)⁻¹ : ℂ) := by
    rw [hmap, Matrix.det_nonsing_inv, Matrix.det_transpose, Ring.inverse_eq_inv']
    simp
  rw [hdet_Q, Complex.normSq_inv, Complex.normSq_ofReal, div_inv_eq_mul, sq_abs, sq, mul_comm,
    siegelDetHeight]

/-! ### 3. Exponential and Polynomial Cuspidal Height Decay Estimates -/

/-- Exponential cuspidal height decay on `S`: `‖f x‖ ≤ C * exp (-c * h x)` for `C ≥ 0, c > 0`. -/
@[expose]
def HasExponentialCuspidalDecay {X E : Type*} [Norm E] (S : Set X) (h : X → ℝ)
    (f : X → E) : Prop :=
  ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ x ∈ S, ‖f x‖ ≤ C * Real.exp (-c * h x)

/-- Rapid polynomial decay on `S`: for every `N : ℕ`, `‖f x‖ ≤ C_N * (h x) ^ (-N)` on `h > 0`. -/
@[expose]
def HasRapidPolynomialDecay {X E : Type*} [Norm E] (S : Set X) (h : X → ℝ)
    (f : X → E) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, 0 < h x → ‖f x‖ ≤ C * (h x) ^ (-(N : ℤ))

/-- Explicit factorial-rate polynomial decay bound from exponential cuspidal decay: if
`‖f x‖ ≤ C * exp (-c * h x)` on `S` (`C ≥ 0`, `c > 0`), then for every `N : ℕ` and every `x ∈ S`
with `0 < h x`, `‖f x‖ ≤ (C * N! / c ^ N) * (h x) ^ (-N)`. -/
theorem norm_le_factorial_div_pow_of_exp_decay {X E : Type*} [Norm E]
    {S : Set X} {h : X → ℝ} {f : X → E} {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hbound : ∀ x ∈ S, ‖f x‖ ≤ C * Real.exp (-c * h x)) (N : ℕ) {x : X}
    (hx : x ∈ S) (hh : 0 < h x) :
    ‖f x‖ ≤ (C * (N ! : ℝ) / c ^ N) * (h x) ^ (-(N : ℤ)) := by
  have hpow := Real.pow_div_factorial_le_exp (c * h x) (mul_nonneg hc.le hh.le) N
  have hexp_le : Real.exp (-c * h x) ≤ (N ! : ℝ) / (c * h x) ^ N := by
    rw [show -c * h x = -(c * h x) by ring, Real.exp_neg]
    have hpos_p : 0 < (c * h x) ^ N := pow_pos (mul_pos hc hh) N
    have hpos_f : (0 : ℝ) < (N ! : ℝ) := by positivity
    rw [le_div_iff₀ hpos_p, inv_mul_le_iff₀ (Real.exp_pos _)]
    calc (c * h x) ^ N = (N ! : ℝ) * ((c * h x) ^ N / (N ! : ℝ)) := by field_simp [hpos_f.ne']
      _ ≤ (N ! : ℝ) * Real.exp (c * h x) := mul_le_mul_of_nonneg_left hpow hpos_f.le
      _ = Real.exp (c * h x) * (N ! : ℝ) := mul_comm _ _
  calc ‖f x‖ ≤ C * Real.exp (-c * h x) := hbound x hx
    _ ≤ C * ((N ! : ℝ) / (c * h x) ^ N) := mul_le_mul_of_nonneg_left hexp_le hC
    _ = (C * (N ! : ℝ) / c ^ N) * (h x) ^ (-(N : ℤ)) := by
        rw [mul_pow, _root_.zpow_neg, zpow_natCast]; field_simp [hc.ne', hh.ne']

/-- Exponential cuspidal decay implies rapid polynomial decay of every order `N : ℕ`. -/
theorem hasRapidPolynomialDecay_of_hasExponentialCuspidalDecay {X E : Type*} [Norm E]
    {S : Set X} {h : X → ℝ} {f : X → E} (hdec : HasExponentialCuspidalDecay S h f) :
    HasRapidPolynomialDecay S h f := by
  rcases hdec with ⟨C, c, hC, hc, hbound⟩
  exact fun N ↦ ⟨C * (N ! : ℝ) / c ^ N, by positivity, fun _ hx hh ↦
    norm_le_factorial_div_pow_of_exp_decay hC hc hbound N hx hh⟩

/-- Petersson-weight uniform boundedness: if `f` has exponential cuspidal decay, then
`‖f x‖ * (h x) ^ α` is uniformly bounded on `{x ∈ S | h x > 0}` for every real weight `α ≥ 0`. -/
theorem petersson_weight_bounded_of_exponentialDecay {X E : Type*} [Norm E]
    {S : Set X} {h : X → ℝ} {f : X → E} (hdec : HasExponentialCuspidalDecay S h f)
    {α : ℝ} (hα : 0 ≤ α) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S, 0 < h x → ‖f x‖ * (h x) ^ α ≤ M := by
  rcases hdec with ⟨C, c, hC, hc, hbound⟩
  let N : ℕ := ⌈α⌉₊
  have hαN : α ≤ (N : ℝ) := Nat.le_ceil α
  obtain ⟨CN, hCN, hpoly⟩ :=
    hasRapidPolynomialDecay_of_hasExponentialCuspidalDecay ⟨C, c, hC, hc, hbound⟩ N
  refine ⟨max C CN, le_trans hC (le_max_left _ _), fun x hx hh ↦ ?_⟩
  by_cases h1 : h x ≤ 1
  · have hrp : (h x) ^ α ≤ 1 := Real.rpow_le_one hh.le h1 hα
    have hexp : Real.exp (-c * h x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc ‖f x‖ * (h x) ^ α ≤ (C * Real.exp (-c * h x)) * 1 :=
          mul_le_mul (hbound x hx) hrp (Real.rpow_nonneg hh.le _) (by positivity)
      _ ≤ C := by nlinarith
      _ ≤ max C CN := le_max_left _ _
  · have h1' : 1 < h x := lt_of_not_ge h1
    have hrp : (h x) ^ α ≤ (h x) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le h1'.le hαN
    calc ‖f x‖ * (h x) ^ α ≤ (CN * (h x) ^ (-(N : ℤ))) * (h x) ^ (N : ℝ) :=
          mul_le_mul (hpoly x hx hh) hrp (Real.rpow_nonneg hh.le _) (by positivity)
      _ = CN := by
          rw [Real.rpow_natCast, _root_.zpow_neg, zpow_natCast, mul_assoc,
            inv_mul_cancel₀ (pow_pos hh N).ne', mul_one]
      _ ≤ max C CN := le_max_right _ _

/-- Classical cusp `q`-series `∑'_{n ≥ 0} a_{n+1} exp(2πi(n+1)z)` on `ℍ` (vanishing constant
term `a_0 = 0`). -/
@[expose]
noncomputable def cuspQSeries (a : ℕ → ℂ) (z : ℍ) : ℂ :=
  ∑' n : ℕ, a (n + 1) * Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (z : ℂ))

/-- Exact norm of a classical Fourier mode `exp (2πi n z)` on `ℍ`. -/
@[simp]
theorem norm_exp_two_pi_I_mul_upperHalf (n : ℕ) (z : ℍ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (z : ℂ))‖ =
      Real.exp (-2 * Real.pi * (n : ℝ) * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat]
  change _ = -2 * Real.pi * (n : ℝ) * (z : ℂ).im
  ring

/-- Explicit exponential decay bound with decay rate `2π` for any classical cusp `q`-series with
polynomial Fourier coefficient growth `‖a (n + 1)‖ ≤ M (n + 1)^k` on `upperHalfSiegelSet t u`
(`0 < t`). -/
theorem norm_cuspQSeries_le_exp_two_pi {a : ℕ → ℂ} {M : ℝ} {k : ℕ} (hM : 0 ≤ M)
    (hcoeff : ∀ n : ℕ, ‖a (n + 1)‖ ≤ M * ((n + 1 : ℝ)) ^ k) {t u : ℝ} (ht : 0 < t)
    {z : ℍ} (hz : z ∈ upperHalfSiegelSet t u) :
    ‖cuspQSeries a z‖ ≤
      (M * ∑' n : ℕ, ((n + 1 : ℝ)) ^ k * (Real.exp (-2 * Real.pi * t)) ^ n) *
        Real.exp (-(2 * Real.pi) * z.im) := by
  let r : ℝ := Real.exp (-2 * Real.pi * t)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hsum_base : Summable (fun n : ℕ ↦ (n : ℝ) ^ k * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_of_nonneg hr_pos.le])
  have hsum_shift : Summable (fun n : ℕ ↦ ((n + 1 : ℝ)) ^ k * r ^ n) := by
    have h1 := (summable_nat_add_iff 1).mpr hsum_base
    have h2 : Summable (fun n : ℕ ↦ r⁻¹ * (((n + 1 : ℕ) : ℝ) ^ k * r ^ (n + 1))) :=
      h1.mul_left r⁻¹
    refine h2.congr fun n ↦ ?_
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [hr_pos.ne']
  have hterm_le : ∀ n : ℕ,
      ‖a (n + 1) * Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (z : ℂ))‖ ≤
        (M * Real.exp (-2 * Real.pi * z.im)) * (((n + 1 : ℝ)) ^ k * r ^ n) := fun n ↦ by
    rw [norm_mul, norm_exp_two_pi_I_mul_upperHalf]
    have hexp_split : Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * z.im) =
        Real.exp (-2 * Real.pi * z.im) * (Real.exp (-2 * Real.pi * z.im)) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have hr_mono : (Real.exp (-2 * Real.pi * z.im)) ^ n ≤ r ^ n :=
      pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hz.1])) n
    rw [hexp_split]
    calc ‖a (n + 1)‖ * (Real.exp (-2 * Real.pi * z.im) * Real.exp (-2 * Real.pi * z.im) ^ n)
        ≤ (M * ((n + 1 : ℝ)) ^ k) * (Real.exp (-2 * Real.pi * z.im) * r ^ n) :=
          mul_le_mul (hcoeff n) (mul_le_mul_of_nonneg_left hr_mono (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ = (M * Real.exp (-2 * Real.pi * z.im)) * (((n + 1 : ℝ)) ^ k * r ^ n) := by ring
  have hmaj_sum : Summable (fun n : ℕ ↦
      (M * Real.exp (-2 * Real.pi * z.im)) * (((n + 1 : ℝ)) ^ k * r ^ n)) :=
    hsum_shift.mul_left _
  calc ‖cuspQSeries a z‖
      ≤ ∑' n : ℕ, ‖a (n + 1) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (z : ℂ))‖ :=
        norm_tsum_le_tsum_norm (hmaj_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le)
    _ ≤ ∑' n : ℕ, (M * Real.exp (-2 * Real.pi * z.im)) * (((n + 1 : ℝ)) ^ k * r ^ n) :=
        Summable.tsum_le_tsum hterm_le
          (hmaj_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le) hmaj_sum
    _ = (M * ∑' n : ℕ, ((n + 1 : ℝ)) ^ k * r ^ n) * Real.exp (-(2 * Real.pi) * z.im) := by
        rw [tsum_mul_left]; ring_nf

/-- Exponential cuspidal decay of any classical `q`-series with polynomial Fourier coefficient
growth `‖a (n + 1)‖ ≤ M (n + 1)^k` on `upperHalfSiegelSet t u` (`0 < t`). -/
theorem cuspQSeries_hasExponentialCuspidalDecay {a : ℕ → ℂ} {M : ℝ} {k : ℕ} (hM : 0 ≤ M)
    (hcoeff : ∀ n : ℕ, ‖a (n + 1)‖ ≤ M * ((n + 1 : ℝ)) ^ k) {t u : ℝ} (ht : 0 < t) :
    HasExponentialCuspidalDecay (upperHalfSiegelSet t u) UpperHalfPlane.im (cuspQSeries a) :=
  ⟨M * ∑' n : ℕ, ((n + 1 : ℝ)) ^ k * (Real.exp (-2 * Real.pi * t)) ^ n, 2 * Real.pi,
    mul_nonneg hM (tsum_nonneg fun _ ↦ by positivity), by positivity,
    fun _ hz ↦ norm_cuspQSeries_le_exp_two_pi hM hcoeff ht hz⟩

/-- Rapid polynomial decay corollary for classical cusp `q`-series on any Siegel set (`0 < t`). -/
theorem cuspQSeries_hasRapidPolynomialDecay {a : ℕ → ℂ} {M : ℝ} {k : ℕ} (hM : 0 ≤ M)
    (hcoeff : ∀ n : ℕ, ‖a (n + 1)‖ ≤ M * ((n + 1 : ℝ)) ^ k) {t u : ℝ} (ht : 0 < t) :
    HasRapidPolynomialDecay (upperHalfSiegelSet t u) UpperHalfPlane.im (cuspQSeries a) :=
  hasRapidPolynomialDecay_of_hasExponentialCuspidalDecay
    (cuspQSeries_hasExponentialCuspidalDecay hM hcoeff ht)

/-- Higher-genus Siegel Fourier mode `τ ↦ exp (2πi Tr(T τ))` for `T ∈ Mat_g(ℝ)`. -/
@[expose]
noncomputable def siegelFourierMode {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ)
    (τ : Matrix.SiegelUpperHalfSpace (Fin g)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (T.map Complex.ofRealHom * τ.val).trace)

/-- Exact norm of a higher-genus Siegel Fourier mode: `‖exp(2πi Tr(T τ))‖ = exp(-2π Tr(T Im τ))`. -/
@[simp]
theorem norm_siegelFourierMode {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ)
    (τ : Matrix.SiegelUpperHalfSpace (Fin g)) :
    ‖siegelFourierMode T τ‖ = Real.exp (-2 * Real.pi * (T * τ.im).trace) := by
  rw [siegelFourierMode, Complex.norm_exp]
  congr 1
  have him_tr : (T.map Complex.ofRealHom * τ.val).trace.im = (T * τ.im).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Matrix.SiegelUpperHalfSpace.im_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, him_tr]; ring

/-- Trace lower bound via Jacobi coordinates: if `T` dominates `λ • 1` as a quadratic form and `Y`
is positive definite, then `λ * Tr(Y) ≤ Tr(T * Y)`. -/
theorem trace_mul_ge_of_quadratic_lower {g : ℕ} {T Y : Matrix (Fin g) (Fin g) ℝ} {c : ℝ}
    (hT : ∀ v : Fin g → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (T *ᵥ v)) (hY : Y.PosDef) :
    c * Y.trace ≤ (T * Y).trace := by
  obtain ⟨U, d, _, hd, rfl⟩ := exists_jacobi_decomposition hY
  have htr_TY : (T * jacobiMatrix U d).trace =
      ∑ k : Fin g, d k * ((fun i ↦ U k i) ⬝ᵥ (T *ᵥ fun i ↦ U k i)) := by
    calc (T * jacobiMatrix U d).trace
        = ∑ i : Fin g, ∑ j : Fin g, ∑ k : Fin g, T i j * (U k j * d k * U k i) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, jacobiMatrix_apply,
            Finset.mul_sum]
      _ = ∑ i : Fin g, ∑ k : Fin g, ∑ j : Fin g, T i j * (U k j * d k * U k i) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k : Fin g, ∑ i : Fin g, ∑ j : Fin g, T i j * (U k j * d k * U k i) :=
          Finset.sum_comm
      _ = ∑ k : Fin g, d k * ((fun i ↦ U k i) ⬝ᵥ (T *ᵥ fun i ↦ U k i)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have htr_Y : (jacobiMatrix U d).trace =
      ∑ k : Fin g, d k * ((fun i ↦ U k i) ⬝ᵥ (fun i ↦ U k i)) := by
    calc (jacobiMatrix U d).trace
        = ∑ i : Fin g, ∑ k : Fin g, U k i * d k * U k i := by
          simp only [Matrix.trace, Matrix.diag, jacobiMatrix_apply]
      _ = ∑ k : Fin g, ∑ i : Fin g, U k i * d k * U k i := Finset.sum_comm
      _ = ∑ k : Fin g, d k * ((fun i ↦ U k i) ⬝ᵥ (fun i ↦ U k i)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [htr_TY, htr_Y, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  calc c * (d k * ((fun i ↦ U k i) ⬝ᵥ (fun i ↦ U k i)))
      = d k * (c * ((fun i ↦ U k i) ⬝ᵥ (fun i ↦ U k i))) := by ring
    _ ≤ d k * ((fun i ↦ U k i) ⬝ᵥ (T *ᵥ fun i ↦ U k i)) :=
        mul_le_mul_of_nonneg_left (hT (fun i ↦ U k i)) (hd k).le

/-- AM–GM lower bound between trace and determinant for any positive-definite `g × g` matrix
(`g > 0`): `g * (det Y) ^ (1 / g) ≤ Tr(Y)`. -/
theorem mul_det_rpow_le_trace_of_posDef {g : ℕ} (hg : 0 < g) {Y : Matrix (Fin g) (Fin g) ℝ}
    (hY : Y.PosDef) : (g : ℝ) * Y.det ^ (1 / (g : ℝ)) ≤ Y.trace := by
  obtain ⟨U, d, hU, hd, rfl⟩ := exists_jacobi_decomposition hY
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hw_sum : ∑ _i : Fin g, (1 / (g : ℝ)) = 1 := by
    simp [Finset.sum_const, Fintype.card_fin, hgR.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin g ↦ (1 / (g : ℝ))) d (fun _ _ ↦ by positivity) hw_sum (fun i _ ↦ (hd i).le)
  have hprod : ∏ i : Fin g, d i ^ (1 / (g : ℝ)) = (jacobiMatrix U d).det ^ (1 / (g : ℝ)) := by
    rw [det_jacobiMatrix hU]
    have hfin : ∀ s : Finset (Fin g),
        ∏ i ∈ s, d i ^ (1 / (g : ℝ)) = (∏ i ∈ s, d i) ^ (1 / (g : ℝ)) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s has ih =>
        rw [Finset.prod_cons, Finset.prod_cons, ih,
          Real.mul_rpow (hd a).le (Finset.prod_nonneg fun i _ ↦ (hd i).le)]
    exact hfin Finset.univ
  have hsum_le : ∑ i : Fin g, d i ≤ (jacobiMatrix U d).trace :=
    Finset.sum_le_sum fun i _ ↦ jacobi_diag_le_matrix_diag hU hd i
  rw [hprod, ← Finset.mul_sum] at hamgm
  have h1 : (g : ℝ) * (jacobiMatrix U d).det ^ (1 / (g : ℝ)) ≤ ∑ i : Fin g, d i := by
    rw [mul_comm]; exact (le_div_iff₀ hgR).mp (by simpa [div_eq_inv_mul] using hamgm)
  exact h1.trans hsum_le

/-- Higher-genus Siegel Fourier mode decay in terms of the reduced determinant height
`(det Im τ) ^ (1 / g)`. -/
theorem norm_siegelFourierMode_le_exp_det_rpow {g : ℕ} (hg : 0 < g)
    {T : Matrix (Fin g) (Fin g) ℝ} {c : ℝ} (hc : 0 < c)
    (hT : ∀ v : Fin g → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (T *ᵥ v))
    (τ : Matrix.SiegelUpperHalfSpace (Fin g)) :
    ‖siegelFourierMode T τ‖ ≤
      Real.exp (-(2 * Real.pi * c * (g : ℝ)) * (siegelDetHeight τ) ^ (1 / (g : ℝ))) := by
  rw [norm_siegelFourierMode]
  refine Real.exp_le_exp.mpr ?_
  have hY : τ.im.PosDef := τ.im_def.symm ▸ τ.posDef_im
  have h1 := trace_mul_ge_of_quadratic_lower hT hY
  have h2 := mul_det_rpow_le_trace_of_posDef hg hY
  have h3 : c * ((g : ℝ) * (siegelDetHeight τ) ^ (1 / (g : ℝ))) ≤ (T * τ.im).trace :=
    (mul_le_mul_of_nonneg_left h2 hc.le).trans h1
  nlinarith [Real.pi_pos]

/-- Every positive-definite Siegel Fourier mode has exponential cuspidal decay on any subset
`S ⊆ 𝔖_g` with respect to the reduced height `τ ↦ (det Im τ) ^ (1 / g)`. -/
theorem siegelFourierMode_hasExponentialCuspidalDecay {g : ℕ} (hg : 0 < g)
    {T : Matrix (Fin g) (Fin g) ℝ} {c : ℝ} (hc : 0 < c)
    (hT : ∀ v : Fin g → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (T *ᵥ v))
    (S : Set (Matrix.SiegelUpperHalfSpace (Fin g))) :
    HasExponentialCuspidalDecay S (fun τ ↦ (siegelDetHeight τ) ^ (1 / (g : ℝ)))
      (siegelFourierMode T) :=
  ⟨1, 2 * Real.pi * c * (g : ℝ), zero_le_one, by positivity, fun τ _ ↦ by
    simpa only [one_mul] using norm_siegelFourierMode_le_exp_det_rpow hg hc hT τ⟩

/-! ### 4. Volume Finiteness of Classical and Higher-Genus Siegel Domains -/

/-- Exact 1D improper power Lebesgue integral: for `p > 1` and `c > 0`,
`∫⁻ y in Ici c, ENNReal.ofReal (y ^ (-p)) = ENNReal.ofReal (c ^ (-(p - 1)) / (p - 1))`. -/
theorem lintegral_Ici_rpow_neg {p c : ℝ} (hp : 1 < p) (hc : 0 < c) :
    ∫⁻ y in Set.Ici c, ENNReal.ofReal (y ^ (-p)) =
      ENNReal.ofReal (c ^ (-(p - 1)) / (p - 1)) := by
  rw [MeasureTheory.setLIntegral_congr Ioi_ae_eq_Ici.symm]
  have hint : IntegrableOn (fun y : ℝ ↦ y ^ (-p)) (Set.Ioi c) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hc
  have hnonneg : ∀ᵐ y ∂(volume.restrict (Set.Ioi c)), 0 ≤ y ^ (-p) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
      Real.rpow_nonneg (lt_trans hc hy).le _
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    integral_Ioi_rpow_of_lt (by linarith) hc]
  congr 1
  have hne : p - 1 ≠ 0 := by linarith
  have hexp : -p + 1 = -(p - 1) := by ring
  rw [hexp, div_eq_div_iff (by linarith) hne]; ring

/-- Exact hyperbolic volume of the classical Siegel set `upperHalfSiegelSet t u`:
`volume (upperHalfSiegelSet t u) = ENNReal.ofReal (2 * u / t)` for every `t > 0` and `u : ℝ`. -/
theorem volume_upperHalfSiegelSet {t u : ℝ} (ht : 0 < t) :
    MeasureTheory.volume (upperHalfSiegelSet t u) = ENNReal.ofReal (2 * u / t) := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  have himg : (UpperHalfPlane.coe '' upperHalfSiegelSet t u) =
      Complex.measurableEquivRealProd ⁻¹' (Set.Icc (-u) u ×ˢ Set.Ici t) := by
    ext z; constructor
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      exact ⟨abs_le.mp hw2, hw1⟩
    · rintro ⟨hre, him⟩
      have hpos : 0 < z.im := lt_of_lt_of_le ht him
      exact ⟨⟨z, hpos⟩, ⟨him, abs_le.mpr hre⟩, rfl⟩
  rw [himg]
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hstep :
      ∫⁻ z : ℂ in Complex.measurableEquivRealProd ⁻¹' (Set.Icc (-u) u ×ˢ Set.Ici t),
        ↑((1 / ‖z.im‖₊) ^ 2 : ℝ≥0) =
      ∫⁻ p : ℝ × ℝ in Set.Icc (-u) u ×ˢ Set.Ici t, ENNReal.ofReal (p.2 ^ (-(2 : ℝ))) := by
    have hcomp := hmp.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 ^ (-(2 : ℝ)))) (Set.Icc (-u) u ×ˢ Set.Ici t)
    rw [← hcomp]
    refine setLIntegral_congr_fun
      (Complex.measurableEquivRealProd.measurable (measurableSet_Icc.prod measurableSet_Ici))
      fun z hz ↦ ?_
    have hz_pos : 0 < z.im := lt_of_lt_of_le ht hz.2
    simp only [Complex.measurableEquivRealProd_apply]
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    rw [show (-(2 : ℝ)) = (-((2 : ℕ) : ℝ)) by norm_num, Real.rpow_neg hz_pos.le,
      Real.rpow_natCast]
    simp [Real.nnNorm_of_nonneg hz_pos.le, one_div, inv_pow]
  rw [hstep, Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod _
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 ^ (-(2 : ℝ)))).aemeasurable]
  simp only [MeasureTheory.lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
  rw [lintegral_Ici_rpow_neg (by norm_num : (1 : ℝ) < 2) ht]
  rw [show u - -u = 2 * u by ring, show (2 : ℝ) - 1 = 1 by norm_num, div_one,
    Real.rpow_neg_one, ← ENNReal.ofReal_mul (by positivity), mul_comm, div_eq_mul_inv]

/-- Finiteness of the hyperbolic volume of every Siegel set `upperHalfSiegelSet t u` (`t > 0`). -/
theorem volume_upperHalfSiegelSet_lt_top {t u : ℝ} (ht : 0 < t) :
    MeasureTheory.volume (upperHalfSiegelSet t u) < ⊤ := by
  rw [volume_upperHalfSiegelSet ht]; exact ENNReal.ofReal_lt_top

/-- Quantitative upper bound `volume ModularGroup.fd ≤ ENNReal.ofReal (2 / √3)` on the classical
keyhole fundamental domain. -/
theorem volume_modularGroup_fd_le :
    MeasureTheory.volume ModularGroup.fd ≤ ENNReal.ofReal (2 / Real.sqrt 3) := by
  calc MeasureTheory.volume ModularGroup.fd
      ≤ MeasureTheory.volume (upperHalfSiegelSet (Real.sqrt 3 / 2) (1 / 2)) :=
        measure_mono fd_subset_upperHalfSiegelSet
    _ = ENNReal.ofReal (2 * (1 / 2) / (Real.sqrt 3 / 2)) :=
        volume_upperHalfSiegelSet (by positivity)
    _ = ENNReal.ofReal (2 / Real.sqrt 3) := by
        congr 1; rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_div_div]

/-- Finiteness of the hyperbolic volume of `ModularGroup.fd`. -/
theorem volume_modularGroup_fd_lt_top : MeasureTheory.volume ModularGroup.fd < ⊤ :=
  lt_of_le_of_lt volume_modularGroup_fd_le ENNReal.ofReal_lt_top

/-- Finite-volume covering bound for any finite union of `GL(2, ℝ)`-translates of a Siegel set. -/
theorem volume_biUnion_gl2_translate_upperHalfSiegelSet_lt_top (C : Finset (GL (Fin 2) ℝ))
    {t u : ℝ} (ht : 0 < t) :
    MeasureTheory.volume (⋃ c ∈ C, c • upperHalfSiegelSet t u) < ⊤ := by
  have hle : MeasureTheory.volume (⋃ c ∈ C, c • upperHalfSiegelSet t u) ≤
      ∑ c ∈ C, MeasureTheory.volume (c • upperHalfSiegelSet t u) :=
    measure_biUnion_finset_le C _
  refine lt_of_le_of_lt hle (ENNReal.sum_lt_top.mpr fun c _ ↦ ?_)
  rw [MeasureTheory.measure_smul]
  exact volume_upperHalfSiegelSet_lt_top ht

/-- Higher-genus Siegel Jacobi diagonal cone `D_g(t, v)` of positive vectors `d : Fin g → ℝ`
satisfying `d_i ≤ t d_{i+1}` and `v ≤ d_0`. -/
@[expose]
def siegelDiagonalCone (g : ℕ) (t v : ℝ) : Set (Fin g → ℝ) :=
  {d | PosDiag d ∧ (∀ (i : Fin g) (h : i.1 + 1 < g), d i ≤ t * d ⟨i.1 + 1, h⟩) ∧
    (∀ h : 0 < g, v ≤ d ⟨0, h⟩)}

/-- Siegel invariant Jacobi volume density `d ↦ ∏ i : Fin g, d_i ^ (-(i + 2))` arising from
`(det Y)^(-(g + 1)) dY = (∏ d_i^(-(i + 2))) dU dd` (Siegel 1943; Borel 1969, Ch. II). -/
@[expose]
noncomputable def siegelJacobiDensity (g : ℕ) (d : Fin g → ℝ) : ℝ≥0∞ :=
  ∏ i : Fin g, ENNReal.ofReal ((d i) ^ (-((i.1 : ℝ) + 2)))

/-- Box containment of the Siegel diagonal cone inside `∏ i, [v * t ^ (-i), ∞)` (`0 < t`). -/
theorem siegelDiagonalCone_subset_pi_Ici {g : ℕ} {t v : ℝ} (ht : 0 < t) :
    siegelDiagonalCone g t v ⊆ Set.univ.pi (fun i : Fin g ↦ Set.Ici (v * t ^ (-(i.1 : ℤ)))) := by
  rintro d ⟨_, hdb, hdv⟩ i _
  have hg : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
  have hstep : d ⟨0, hg⟩ ≤ t ^ i.1 * d i := by
    simpa using diag_le_pow_mul_of_adjacent ht.le hdb
      (show (⟨0, hg⟩ : Fin g) ≤ i from Nat.zero_le i.1)
  change v * t ^ (-(i.1 : ℤ)) ≤ d i
  rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos ht i.1), mul_comm]
  exact (hdv hg).trans hstep

/-- Factorized Tonelli identity for separable products over boxes in `Fin g → ℝ`. -/
private theorem setLIntegral_pi_prod_eq_prod :
    ∀ {g : ℕ} (f : Fin g → ℝ → ℝ≥0∞) (s : Fin g → Set ℝ),
      (∀ i, Measurable (f i)) → (∀ i, MeasurableSet (s i)) →
      ∫⁻ d in Set.univ.pi s, ∏ i : Fin g, f i (d i) =
        ∏ i : Fin g, ∫⁻ x in s i, f i x
  | 0, f, s, _, _ => by
    have hbox : Set.univ.pi s = Set.univ := by ext d; simp
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      simpa using volume_pi_pi (fun _ : Fin 0 ↦ (Set.univ : Set ℝ))
    rw [hbox, Measure.restrict_univ]
    simp [hvol]
  | g + 1, f, s, hf, hs => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (g + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (g + 1) ↦ ℝ) 0
    have hpre : Set.univ.pi s = e ⁻¹' (s 0 ×ˢ Set.univ.pi (fun j : Fin g ↦ s j.succ)) := by
      ext d; simp [e, Fin.forall_fin_succ, Fin.tail]
    rw [hpre]
    have hcomp := hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun p : ℝ × (Fin g → ℝ) ↦ f 0 p.1 * ∏ j : Fin g, f j.succ (p.2 j))
      (s 0 ×ˢ Set.univ.pi (fun j : Fin g ↦ s j.succ))
    have hstep :
        ∫⁻ d in e ⁻¹' (s 0 ×ˢ Set.univ.pi (fun j : Fin g ↦ s j.succ)),
          ∏ i : Fin (g + 1), f i (d i) =
        ∫⁻ p in s 0 ×ˢ Set.univ.pi (fun j : Fin g ↦ s j.succ),
          f 0 p.1 * ∏ j : Fin g, f j.succ (p.2 j) := by
      rw [← hcomp]
      congr 1; funext d; simp [e, Fin.prod_univ_succ, Fin.tail]
    have hmeas_g : Measurable (fun d' : Fin g → ℝ ↦ ∏ j : Fin g, f j.succ (d' j)) :=
      Finset.measurable_prod Finset.univ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)
    have hmeas_prod : Measurable (fun p : ℝ × (Fin g → ℝ) ↦
        f 0 p.1 * ∏ j : Fin g, f j.succ (p.2 j)) :=
      ((hf 0).comp measurable_fst).mul (hmeas_g.comp measurable_snd)
    rw [hstep, Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod _ hmeas_prod.aemeasurable]
    simp_rw [MeasureTheory.lintegral_const_mul _ hmeas_g]
    rw [MeasureTheory.lintegral_mul_const _ (hf 0),
      setLIntegral_pi_prod_eq_prod (fun j ↦ f j.succ) (fun j ↦ s j.succ)
        (fun j ↦ hf j.succ) (fun j ↦ hs j.succ),
      Fin.prod_univ_succ]

/-- Exact Lebesgue integral of `siegelJacobiDensity g` over any positive box `∏ i, [c i, ∞)`. -/
theorem lintegral_siegelJacobiDensity_box_eq {g : ℕ} {c : Fin g → ℝ} (hc : ∀ i, 0 < c i) :
    ∫⁻ d in Set.univ.pi (fun i : Fin g ↦ Set.Ici (c i)), siegelJacobiDensity g d =
      ∏ i : Fin g, ENNReal.ofReal ((c i) ^ (-((i.1 : ℝ) + 1)) / ((i.1 : ℝ) + 1)) := by
  have h1 := setLIntegral_pi_prod_eq_prod
    (fun (i : Fin g) (x : ℝ) ↦ ENNReal.ofReal (x ^ (-((i.1 : ℝ) + 2))))
    (fun i : Fin g ↦ Set.Ici (c i)) (fun i ↦ by fun_prop) (fun _ ↦ measurableSet_Ici)
  rw [show (fun d ↦ siegelJacobiDensity g d) =
      fun d ↦ ∏ i : Fin g, ENNReal.ofReal ((d i) ^ (-((i.1 : ℝ) + 2))) from rfl, h1]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hp : (1 : ℝ) < (i.1 : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) i.1]
  have := lintegral_Ici_rpow_neg hp (hc i)
  simpa [show ((i.1 : ℝ) + 2) - 1 = (i.1 : ℝ) + 1 by ring] using this

/-- **All-genus Siegel Jacobi volume finiteness**: for every `g : ℕ`, `0 < t`, and `0 < v`, the
Siegel invariant Jacobi volume over `siegelDiagonalCone g t v` is finite. -/
theorem lintegral_siegelJacobiDensity_lt_top (g : ℕ) {t v : ℝ} (ht : 0 < t) (hv : 0 < v) :
    ∫⁻ d in siegelDiagonalCone g t v, siegelJacobiDensity g d < ⊤ := by
  have hc_pos : ∀ i : Fin g, 0 < v * t ^ (-(i.1 : ℤ)) := fun i ↦ mul_pos hv (zpow_pos ht _)
  refine lt_of_le_of_lt (lintegral_mono_set (siegelDiagonalCone_subset_pi_Ici ht)) ?_
  rw [lintegral_siegelJacobiDensity_box_eq hc_pos]
  exact ENNReal.prod_lt_top fun i _ ↦ ENNReal.ofReal_lt_top

/-! ### 5. Ground Evaluations and Sharpness Counterexamples -/

/-- Closed `0`-binder ground evaluation for `SL(2, ℤ)` volume and parabolic height. -/
theorem sl2Z_keyhole_volume_ground_evaluation :
    MeasureTheory.volume (upperHalfSiegelSet (Real.sqrt 3 / 2) (1 / 2)) =
      ENNReal.ofReal (2 / Real.sqrt 3) ∧
    MeasureTheory.volume ModularGroup.fd < ⊤ ∧
    iwasawaParabolicHeight sl2IwasawaSplitting (fun _ ↦ 1) (sl2Torus 2) = 2 := by
  refine ⟨by
      rw [volume_upperHalfSiegelSet (by positivity)]
      congr 1; rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_div_div],
    volume_modularGroup_fd_lt_top, ?_⟩
  rw [iwasawaParabolicHeight_sl2_eq_im]
  have h1 : (sl2Unipotent 0 * sl2Torus 2) • UpperHalfPlane.I = ⟨⟨0, 2⟩, by norm_num⟩ :=
    sl2Unipotent_mul_sl2Torus_smul_I 0 (by norm_num)
  rw [sl2Unipotent_zero, one_mul] at h1; rw [h1]; rfl

/-- Closed `0`-binder ground evaluation for cusp mode exponential and rapid polynomial decay on
the `SL(2, ℤ)` keyhole Siegel set. -/
theorem sl2_cusp_mode_decay_ground_evaluation :
    HasExponentialCuspidalDecay (upperHalfSiegelSet (Real.sqrt 3 / 2) (1 / 2)) UpperHalfPlane.im
      (fun z : ℍ ↦ Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))) ∧
    HasRapidPolynomialDecay (upperHalfSiegelSet (Real.sqrt 3 / 2) (1 / 2)) UpperHalfPlane.im
      (fun z : ℍ ↦ Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))) := by
  have hexp : HasExponentialCuspidalDecay (upperHalfSiegelSet (Real.sqrt 3 / 2) (1 / 2))
      UpperHalfPlane.im (fun z : ℍ ↦ Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))) :=
    ⟨1, 2 * Real.pi, zero_le_one, by positivity, fun z _ ↦ by
      have h1 := norm_exp_two_pi_I_mul_upperHalf 1 z
      simp only [Nat.cast_one, mul_one, one_mul] at h1 ⊢
      rw [h1]; apply le_of_eq; congr 1; ring⟩
  exact ⟨hexp, hasRapidPolynomialDecay_of_hasExponentialCuspidalDecay hexp⟩

/-- Closed `0`-binder ground evaluation for `Sp(4, ℤ)` cuspidal boundary codimensions, cusp heights
at `sp4ConcretePeriod` (including the non-trivial `J`-twisted cusp `⟨2, J⟩`), and finite genus-`2`
Siegel Jacobi volume. -/
theorem sp4Z_cuspidal_stratum_and_volume_ground_evaluation :
    boundaryStratumCodim 2 (standardCuspidalStratum 2 1) = 2 ∧
    boundaryStratumCodim 2 (standardCuspidalStratum 2 2) = 3 ∧
    siegelCuspHeight sp4ConcretePeriod 1 = 23 / 8 ∧
    siegelCuspHeight sp4ConcretePeriod 2 = 23 / 4 ∧
    stratumCuspHeight ⟨2, Matrix.J (Fin 2) ℝ⟩ ⟨le_rfl, SymplecticGroup.J_mem (Fin 2) ℝ⟩
      Matrix.SiegelUpperHalfSpace.imagOne = 1 ∧
    ∫⁻ d in siegelDiagonalCone 2 (4 / 3) (Real.sqrt 3 / 2), siegelJacobiDensity 2 d < ⊤ := by
  have hdet2 : sp4ConcretePeriod.im.det = 23 / 4 := sp4Z_siegelDomain_ground_evaluation.2.2.1
  have hdet1 : (siegelPhiBlock (Nat.sub_le 2 1) sp4ConcretePeriod).im.det = 2 := by
    rw [im_siegelPhiBlock]
    change (sp4ConcretePeriod.im.submatrix (Fin.castLE (by decide : 1 ≤ 2))
      (Fin.castLE (by decide : 1 ≤ 2))).det = 2
    rw [Matrix.det_fin_one]
    exact sp4ConcretePeriod_im_zero_zero
  have hJ_ht :
      stratumCuspHeight ⟨2, Matrix.J (Fin 2) ℝ⟩ ⟨le_rfl, SymplecticGroup.J_mem (Fin 2) ℝ⟩
        Matrix.SiegelUpperHalfSpace.imagOne = 1 := by
    have hJinv_fix : spAct (Matrix.J (Fin 2) ℝ)⁻¹
        (inv_mem_symplecticGroup (SymplecticGroup.J_mem (Fin 2) ℝ))
        Matrix.SiegelUpperHalfSpace.imagOne = Matrix.SiegelUpperHalfSpace.imagOne := by
      have hJ_fix := sp4Z_siegelDomain_ground_evaluation.2.2.2
      have hmul := spAct_mul (inv_mem_symplecticGroup (SymplecticGroup.J_mem (Fin 2) ℝ))
        (SymplecticGroup.J_mem (Fin 2) ℝ) Matrix.SiegelUpperHalfSpace.imagOne
      have hJinvJ : (Matrix.J (Fin 2) ℝ)⁻¹ * Matrix.J (Fin 2) ℝ = 1 := by
        have hJJ : Matrix.J (Fin 2) ℝ * (-Matrix.J (Fin 2) ℝ) = 1 := by
          simp [Matrix.J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
        rw [Matrix.inv_eq_right_inv hJJ, neg_mul, ← mul_neg, hJJ]
      rw [hJ_fix] at hmul
      rw [← hmul]
      convert spAct_one Matrix.SiegelUpperHalfSpace.imagOne
    dsimp only [stratumCuspHeight]
    rw [hJinv_fix, siegelCuspHeight_full, siegelDetHeight]
    rw [show (Matrix.SiegelUpperHalfSpace.imagOne : Matrix.SiegelUpperHalfSpace (Fin 2)).im = 1 by
      ext i j; by_cases hij : i = j <;>
        simp [Matrix.SiegelUpperHalfSpace.im_apply, Matrix.one_apply, hij],
      Matrix.det_one]
  refine ⟨by decide, by decide, ?_, ?_, hJ_ht,
    lintegral_siegelJacobiDensity_lt_top 2 (by norm_num) (by positivity)⟩
  · rw [siegelCuspHeight, hdet2, hdet1]; norm_num
  · rw [siegelCuspHeight_full, siegelDetHeight, hdet2]

/-- Construct a `1 × 1` point `!![x + i y]` in `Matrix.SiegelUpperHalfSpace (Fin 1)` for `y > 0`. -/
@[expose]
noncomputable def siegelOnePt (x y : ℝ) (hy : 0 < y) : Matrix.SiegelUpperHalfSpace (Fin 1) :=
  Matrix.SiegelUpperHalfSpace.ofIsSiegelUpperHalf
    (τ := !![(x : ℂ) + (y : ℂ) * Complex.I])
    (Matrix.isSiegelUpperHalf_iff.mpr ⟨by ext i j; fin_cases i; fin_cases j; rfl, by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i; fin_cases j; rfl))
        fun v hv ↦ ?_
      have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.map_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero,
        star_trivial]
      nlinarith [sq_pos_of_ne_zero hv0]⟩)

/-- Closed `0`-binder non-involutive cusp orientation test in `Sp(2, ℝ)`: the lower shear
`M = [[1, 0], [1, 1]]` (`M ≠ ±M⁻¹`, mapping `∞` to `1`) gives a twisted cuspidal height that
diverges (`= ε⁻¹`) at `1 + iε` (with value `10` at `ε = 1/10`) and vanishes (`= ε / (4 + ε²)`)
at `-1 + iε` (with value `10 / 401` at `ε = 1/10`). -/
theorem sp2_noninvolutive_cusp_orientation_ground_evaluation :
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks 1 0 1 1
    ∃ hM : M ∈ Matrix.symplecticGroup (Fin 1) ℝ,
      M ≠ M⁻¹ ∧ M ≠ -M⁻¹ ∧
      (∀ ε : ℝ, (hε : 0 < ε) →
        stratumCuspHeight ⟨1, M⟩ ⟨le_rfl, hM⟩ (siegelOnePt 1 ε hε) = ε⁻¹ ∧
        stratumCuspHeight ⟨1, M⟩ ⟨le_rfl, hM⟩ (siegelOnePt (-1) ε hε) = ε / (4 + ε ^ 2)) ∧
      stratumCuspHeight ⟨1, M⟩ ⟨le_rfl, hM⟩ (siegelOnePt 1 (1 / 10) (by norm_num)) = 10 ∧
      stratumCuspHeight ⟨1, M⟩ ⟨le_rfl, hM⟩ (siegelOnePt (-1) (1 / 10) (by norm_num)) =
        10 / 401 := by
  intro M
  have hM : M ∈ Matrix.symplecticGroup (Fin 1) ℝ := by
    rw [SymplecticGroup.mem_iff, Matrix.J, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  have hMinv : M⁻¹ = Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (-1) 1 :=
    Matrix.inv_eq_right_inv (by simp [M, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one])
  have hne1 : M ≠ M⁻¹ := fun h ↦ by
    have h21 := congrFun (congrFun h (Sum.inr 0)) (Sum.inl 0)
    rw [hMinv] at h21; simp [M] at h21; norm_num at h21
  have hne2 : M ≠ -M⁻¹ := fun h ↦ by
    have h11 := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)
    rw [hMinv] at h11; simp [M] at h11; norm_num at h11
  have heval : ∀ (ε : ℝ) (hε : 0 < ε),
      stratumCuspHeight ⟨1, M⟩ ⟨le_rfl, hM⟩ (siegelOnePt 1 ε hε) = ε⁻¹ ∧
      stratumCuspHeight ⟨1, M⟩ ⟨le_rfl, hM⟩ (siegelOnePt (-1) ε hε) = ε / (4 + ε ^ 2) := by
    intro ε hε
    have him : ∀ x : ℝ, (siegelOnePt x ε hε).im.det = ε := fun x ↦ by
      rw [Matrix.det_fin_one]
      simp [siegelOnePt, Matrix.SiegelUpperHalfSpace.im_apply]
    have hneg1 : ((-1 : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofRealHom) = -1 := by
      ext i j; fin_cases i; fin_cases j; simp
    have hone1 : ((1 : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofRealHom) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp
    constructor
    · rw [stratumCuspHeight_maximal ⟨le_rfl, hM⟩ rfl, him, hMinv, spDenom_fromBlocks, hneg1, hone1,
        Matrix.det_fin_one]
      simp only [Matrix.add_apply, Matrix.neg_mul, Matrix.one_mul, Matrix.neg_apply,
        Matrix.one_apply_eq, siegelOnePt, Matrix.SiegelUpperHalfSpace.val_ofIsSiegelUpperHalf,
        Matrix.of_apply, Matrix.cons_val_zero, Complex.ofReal_one]
      have hdet : -(1 + (ε : ℂ) * Complex.I) + 1 = -((ε : ℂ) * Complex.I) := by ring
      rw [hdet, Complex.normSq_neg, map_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one]
      field_simp [hε.ne']
    · rw [stratumCuspHeight_maximal ⟨le_rfl, hM⟩ rfl, him, hMinv, spDenom_fromBlocks, hneg1, hone1,
        Matrix.det_fin_one]
      simp only [Matrix.add_apply, Matrix.neg_mul, Matrix.one_mul, Matrix.neg_apply,
        Matrix.one_apply_eq, siegelOnePt, Matrix.SiegelUpperHalfSpace.val_ofIsSiegelUpperHalf,
        Matrix.of_apply, Matrix.cons_val_zero, Complex.ofReal_neg, Complex.ofReal_one]
      have hdet : -(-1 + (ε : ℂ) * Complex.I) + 1 = (2 : ℂ) + (-ε : ℝ) * Complex.I := by
        push_cast; ring
      rw [hdet, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero,
        Complex.add_im, Complex.im_ofNat, Complex.mul_im, mul_one, zero_add]
      congr 1; ring
  refine ⟨hM, hne1, hne2, heval, ?_, ?_⟩
  · rw [(heval (1 / 10) (by norm_num)).1]; norm_num
  · rw [(heval (1 / 10) (by norm_num)).2]; norm_num

/-- Sharpness counterexample 1: at height threshold `t = 0`, the hyperbolic volume of
`upperHalfSiegelSet 0 (1 / 2)` diverges to `⊤`. -/
theorem volume_upperHalfSiegelSet_zero_half_eq_top :
    MeasureTheory.volume (upperHalfSiegelSet 0 (1 / 2)) = ⊤ := by
  by_contra hne
  let M : ℝ := (MeasureTheory.volume (upperHalfSiegelSet 0 (1 / 2))).toReal
  let ε : ℝ := 1 / (M + 1)
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hε : 0 < ε := by positivity
  have hsub : upperHalfSiegelSet ε (1 / 2) ⊆ upperHalfSiegelSet 0 (1 / 2) :=
    fun z hz ↦ ⟨le_trans hε.le hz.1, hz.2⟩
  have hle := measure_mono (μ := (MeasureTheory.volume : Measure ℍ)) hsub
  rw [volume_upperHalfSiegelSet hε,
    show 2 * (1 / 2 : ℝ) / ε = M + 1 by simp only [ε]; field_simp [(by linarith : M + 1 ≠ 0)]]
    at hle
  have hreal := ENNReal.toReal_mono hne hle
  rw [ENNReal.toReal_ofReal (by linarith)] at hreal
  linarith

/-- Sharpness counterexample 2: a non-vanishing constant function `z ↦ 1` fails rapid polynomial
decay on `upperHalfSiegelSet (√3 / 2) (1 / 2)`. -/
theorem not_hasRapidPolynomialDecay_const_one_keyhole :
    ¬ HasRapidPolynomialDecay (upperHalfSiegelSet (Real.sqrt 3 / 2) (1 / 2))
      UpperHalfPlane.im (fun _ : ℍ ↦ (1 : ℂ)) := by
  intro hdec
  obtain ⟨C, hC, hbound⟩ := hdec 1
  let y : ℝ := max (C + 1) 1
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hy_ge : Real.sqrt 3 / 2 ≤ y := by
    have hsqrt : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact le_trans (by linarith) (le_max_right (C + 1) 1)
  let z : ℍ := ⟨⟨0, y⟩, hy_pos⟩
  have hz : z ∈ upperHalfSiegelSet (Real.sqrt 3 / 2) (1 / 2) := ⟨hy_ge, by simp [z]⟩
  have h1 := hbound z hz hy_pos
  have hzim : z.im = y := rfl
  rw [hzim] at h1
  simp only [norm_one] at h1
  rw [show (-(1 : ℕ) : ℤ) = (-1 : ℤ) from rfl, _root_.zpow_neg_one] at h1
  have h2 : y ≤ C := by
    have := mul_le_mul_of_nonneg_right h1 hy_pos.le
    simpa [mul_assoc, inv_mul_cancel₀ hy_pos.ne'] using this
  linarith [le_max_left (C + 1) 1]

end PaperLib.SiegelSpace

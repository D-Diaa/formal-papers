module

public import PaperLib.AlgebraicTopology.EilenbergMacLane.PuncturedPlane
public import PaperLib.AlgebraicTopology.Sphere.ProjectiveLine
public import Mathlib.Topology.Covering.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.Basic

import PaperLib.AlgebraicTopology.FundamentalGroup.FreeClassification
import PaperLib.AlgebraicTopology.UniversalCover.Functoriality
import PaperLib.AlgebraicTopology.UniversalCover.Homotopy
import TauCeti.AlgebraicTopology.EilenbergMacLane.HomotopyEquiv
import TauCeti.AlgebraicTopology.EilenbergMacLane.OneDimensional
import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.WedgeSum
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Geometry.Manifold.LocallyContractible
import TauCeti.Topology.Algebra.Module.LocallyContractible
import TauCeti.Topology.CWComplex.Classical.DeltaGenerated
import TauCeti.Topology.CWComplex.Classical.WedgeCircles

/-!
# Finitely Punctured Riemann Spheres and Contractibility of Their Universal Covers

For any topological space $X$ and subset $S \subseteq X \cup \{\infty\}$ of the one-point
compactification `OnePoint X` with $\infty \in S$, removing $S$ from `OnePoint X` is canonically
homeomorphic to removing $\{z \in X \mid z \in S\}$ from $X$ (`OnePoint.onePointComplHomeomorph`).
On the Riemann sphere $\widehat{\mathbb{C}} = \mathrm{OnePoint}\,\mathbb{C}$, combining this affine
identification with the explicit Möbius puncture-shift homeomorphism $z \mapsto (z - z_0)^{-1}$
sending any finite puncture $z_0 \in \mathbb{C}$ to $\infty$ (`OnePoint.moebiusInvSubHomeomorph`,
`OnePoint.onePointPunctureToInftyHomeomorph`) reduces every nonempty finitely punctured Riemann
sphere $\widehat{\mathbb{C}} \setminus S$ to a finitely punctured complex plane
$\mathbb{C} \setminus S'$.

Consequently, for any finite subset $S \subseteq \widehat{\mathbb{C}}$ and chosen point $p \in S$,
$\widehat{\mathbb{C}} \setminus S$ is homotopy equivalent to the wedge sum of circles indexed by
$S \setminus \{p\}$, hence is an aspherical $K(F_{S \setminus \{p\}}, 1)$ space with free
fundamental group on $S \setminus \{p\}$ and vanishing higher homotopy groups $\pi_{n+2}$ for all
$n \in \mathbb{N}$. Conversely, $\widehat{\mathbb{C}} \simeq_{\mathrm{t}} \mathbb{CP}^1
\simeq_{\mathrm{t}} S^2$ has nontrivial $\pi_2$ and is neither aspherical nor has contractible
universal cover, yielding the sharp dichotomies `OnePoint.isAspherical_onePoint_compl_iff_nonempty`
and `OnePoint.contractibleSpace_universalCover_onePoint_compl_iff_nonempty`. Lifting homotopy
equivalences to universal covers establishes that the universal cover (and every simply connected,
locally path-connected covering space) of any finitely punctured complex plane or nonempty finitely
punctured Riemann sphere is contractible.

## Main declarations

- Affine complement and Möbius normalization (`OnePoint`): `onePointComplHomeomorph`,
  `onePointPreimageEquivDiffInfty`, `moebiusInvSubHomeomorph`,
  `onePointPunctureToInftyHomeomorph`, `onePointComplHomeomorphComplexCompl`.
- Circle-wedge homotopy equivalence, $K(F, 1)$ structure, and asphericity dichotomy (`OnePoint`):
  `nonempty_onePoint_compl_homotopyEquiv_wedgeSum_circle`,
  `isEilenbergMacLaneSpaceOne_onePoint_compl_of_mem`,
  `nonempty_fundamentalGroup_onePoint_compl_mulEquiv_freeGroup`,
  `subsingleton_homotopyGroup_compl_of_finite`,
  `isAspherical_onePoint_compl_of_mem_infty`, `isAspherical_onePoint_compl_of_finite`,
  `subsingleton_homotopyGroup_onePoint_compl_of_finite`,
  `onePointComplexHomeomorphSphere2`, `nontrivial_homotopyGroup_two_onePoint_complex`,
  `not_isAspherical_onePoint_complex`, `isAspherical_onePoint_compl_iff_nonempty`.
- Strong local contractibility, universal-cover contractibility, and concrete four-punctured
  sphere witnesses (`OnePoint`): `instStronglyLocallyContractibleSpaceOnePointComplex`,
  `instLocallyPathConnectedSpaceOnePointComplex`,
  `instSemilocallySimplyConnectedSpaceOnePointComplex`,
  `contractibleSpace_universalCover_wedgeSum_circle`,
  `contractibleSpace_universalCover_compl_of_finite`,
  `contractibleSpace_of_isCoveringMap_compl_of_finite`,
  `contractibleSpace_universalCover_onePoint_compl_of_finite`,
  `contractibleSpace_of_isCoveringMap_onePoint_compl`,
  `not_contractibleSpace_universalCover_onePoint_complex`,
  `contractibleSpace_universalCover_onePoint_compl_iff_nonempty`,
  `isAspherical_fourPuncturedSphere`, `contractibleSpace_universalCover_fourPuncturedSphere`,
  `isAspherical_fourPuncturedSphere_finite`.
-/

public section

noncomputable section

open Metric Set TauCeti Topology
open scoped ContinuousMap MatrixGroups OnePoint Topology.Homotopy

namespace OnePoint

/-! ### 1. Affine complement homeomorphism on `OnePoint X` and Möbius normalization on `OnePoint ℂ`
-/

section OnePointCompl

variable {X : Type*} [TopologicalSpace X] {S : Set (OnePoint X)}

/-- Explicit homeomorphism identifying `(OnePoint X) \ S` with `X \ {z : X | (z : OnePoint X) ∈ S}`
whenever `∞ ∈ S`, sending each finite point `(z : OnePoint X) ∉ S` to `z` with inverse the
open-embedding coercion `z ↦ (z : OnePoint X)`. -/
def onePointComplHomeomorph (hinf : (∞ : OnePoint X) ∈ S) :
    ↥Sᶜ ≃ₜ ↥{z : X | (z : OnePoint X) ∈ S}ᶜ where
  toFun x := OnePoint.rec (C := fun y ↦ y ∈ Sᶜ → ↥{z : X | (z : OnePoint X) ∈ S}ᶜ)
    (fun h ↦ (h hinf).elim) (fun z hz ↦ ⟨z, hz⟩) x.1 x.2
  invFun z := ⟨(z.1 : OnePoint X), z.2⟩
  left_inv x := by
    rcases x with ⟨y, hy⟩
    induction y using OnePoint.rec with
    | infty => exact (hy hinf).elim
    | coe z => rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [Topology.IsEmbedding.subtypeVal.continuous_iff,
      OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff]
    have heq : (((↑) : X → OnePoint X) ∘ Subtype.val ∘ fun x : ↥Sᶜ ↦
        OnePoint.rec (C := fun y ↦ y ∈ Sᶜ → ↥{z : X | (z : OnePoint X) ∈ S}ᶜ)
          (fun h ↦ (h hinf).elim) (fun z hz ↦ ⟨z, hz⟩) x.1 x.2) = Subtype.val := by
      funext ⟨y, hy⟩
      induction y using OnePoint.rec with
      | infty => exact (hy hinf).elim
      | coe z => rfl
    rw [heq]
    exact continuous_subtype_val
  continuous_invFun := (OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk _

/-- Defining characterization of `OnePoint.onePointComplHomeomorph` on points of `↥Sᶜ`. -/
theorem onePointComplHomeomorph_def (hinf : (∞ : OnePoint X) ∈ S) (x : ↥Sᶜ) :
    onePointComplHomeomorph hinf x =
      OnePoint.rec (C := fun y ↦ y ∈ Sᶜ → ↥{z : X | (z : OnePoint X) ∈ S}ᶜ)
        (fun h ↦ (h hinf).elim) (fun z hz ↦ ⟨z, hz⟩) x.1 x.2 :=
  (rfl)

/-- Forward evaluation of `OnePoint.onePointComplHomeomorph` on a finite point
`(z : OnePoint X)`. -/
@[simp, grind =]
theorem onePointComplHomeomorph_apply (hinf : (∞ : OnePoint X) ∈ S) (z : X)
    (hz : (z : OnePoint X) ∈ Sᶜ) :
    onePointComplHomeomorph hinf ⟨(z : OnePoint X), hz⟩ = ⟨z, hz⟩ :=
  (rfl)

/-- Inverse evaluation of `OnePoint.onePointComplHomeomorph`. -/
@[simp, grind =]
theorem onePointComplHomeomorph_symm_apply (hinf : (∞ : OnePoint X) ∈ S)
    (z : ↥{z : X | (z : OnePoint X) ∈ S}ᶜ) :
    (onePointComplHomeomorph hinf).symm z = ⟨(z.1 : OnePoint X), z.2⟩ :=
  (rfl)

/-- Coercing `onePointComplHomeomorph hinf x` back to `OnePoint X` recovers `x`. -/
@[grind =]
theorem coe_onePointComplHomeomorph_apply (hinf : (∞ : OnePoint X) ∈ S) (x : ↥Sᶜ) :
    (((onePointComplHomeomorph hinf x : ↥{z : X | (z : OnePoint X) ∈ S}ᶜ) : X) : OnePoint X) =
      (x : OnePoint X) :=
  congrArg Subtype.val ((onePointComplHomeomorph hinf).symm_apply_apply x)

end OnePointCompl

section PreimageEquiv

/-- Canonical bijection identifying the finite preimage `{z : X | (z : OnePoint X) ∈ S}` of any
subset `S : Set (OnePoint X)` with `S \ {∞}`. -/
def onePointPreimageEquivDiffInfty {X : Type*} (S : Set (OnePoint X)) :
    ↥{z : X | (z : OnePoint X) ∈ S} ≃ ↥(S \ {(∞ : OnePoint X)}) where
  toFun z := ⟨(z.1 : OnePoint X), z.2, OnePoint.coe_ne_infty z.1⟩
  invFun y := OnePoint.rec
    (C := fun w ↦ w ∈ S \ {(∞ : OnePoint X)} → ↥{z : X | (z : OnePoint X) ∈ S})
    (fun h ↦ (h.2 rfl).elim) (fun z hz ↦ ⟨z, hz.1⟩) y.1 y.2
  left_inv _ := rfl
  right_inv y := by
    rcases y with ⟨w, hw⟩
    induction w using OnePoint.rec with
    | infty => exact (hw.2 rfl).elim
    | coe z => rfl

/-- Defining formula for `OnePoint.onePointPreimageEquivDiffInfty`. -/
theorem onePointPreimageEquivDiffInfty_def {X : Type*} (S : Set (OnePoint X))
    (z : ↥{z : X | (z : OnePoint X) ∈ S}) :
    onePointPreimageEquivDiffInfty S z =
      ⟨(z.1 : OnePoint X), z.2, OnePoint.coe_ne_infty z.1⟩ :=
  (rfl)

/-- Forward evaluation of `OnePoint.onePointPreimageEquivDiffInfty`. -/
@[simp, grind =]
theorem onePointPreimageEquivDiffInfty_apply {X : Type*} (S : Set (OnePoint X))
    (z : ↥{z : X | (z : OnePoint X) ∈ S}) :
    (onePointPreimageEquivDiffInfty S z : OnePoint X) = (z.1 : OnePoint X) :=
  (rfl)

/-- Inverse evaluation of `OnePoint.onePointPreimageEquivDiffInfty` on a finite point
`(z : OnePoint X) ∈ S \ {∞}`. -/
@[simp, grind =]
theorem onePointPreimageEquivDiffInfty_symm_apply_coe {X : Type*} (S : Set (OnePoint X))
    (z : X) (hz : (z : OnePoint X) ∈ S \ {(∞ : OnePoint X)}) :
    (onePointPreimageEquivDiffInfty S).symm ⟨(z : OnePoint X), hz⟩ = ⟨z, hz.1⟩ :=
  (rfl)

end PreimageEquiv

section MoebiusShift

private def moebiusInvSubMatrix (z₀ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => -z₀

private lemma det_moebiusInvSubMatrix (z₀ : ℂ) : (moebiusInvSubMatrix z₀).det = -1 := by
  rw [Matrix.det_fin_two]
  simp [moebiusInvSubMatrix]

private def moebiusInvSubGL (z₀ : ℂ) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (moebiusInvSubMatrix z₀)
    (by rw [det_moebiusInvSubMatrix]; norm_num)

/-- Explicit Möbius self-homeomorphism $z \mapsto (z - z_0)^{-1}$ on the Riemann sphere
`OnePoint ℂ` induced by $\begin{pmatrix} 0 & 1 \\ 1 & -z_0 \end{pmatrix} \in
\mathrm{GL}_2(\mathbb{C})$, sending $z_0 \mapsto \infty$, $\infty \mapsto 0$, and
$z \mapsto (z - z_0)^{-1}$ for $z \neq z_0$. -/
def moebiusInvSubHomeomorph (z₀ : ℂ) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  Homeomorph.smul (moebiusInvSubGL z₀)

/-- `OnePoint.moebiusInvSubHomeomorph z₀` sends the puncture `z₀` to `∞`. -/
@[simp, grind =]
theorem moebiusInvSubHomeomorph_apply_self (z₀ : ℂ) :
    moebiusInvSubHomeomorph z₀ (z₀ : OnePoint ℂ) = ∞ := by
  change moebiusInvSubGL z₀ • (z₀ : OnePoint ℂ) = ∞
  rw [OnePoint.smul_some_eq_ite]
  simp [moebiusInvSubGL, moebiusInvSubMatrix, Matrix.GeneralLinearGroup.mkOfDetNeZero]

/-- Away from `z₀`, `OnePoint.moebiusInvSubHomeomorph z₀` evaluates to `(z - z₀)⁻¹`. -/
theorem moebiusInvSubHomeomorph_apply_coe_of_ne {z z₀ : ℂ} (hz : z ≠ z₀) :
    moebiusInvSubHomeomorph z₀ (z : OnePoint ℂ) = (((z - z₀)⁻¹ : ℂ) : OnePoint ℂ) := by
  change moebiusInvSubGL z₀ • (z : OnePoint ℂ) = (((z - z₀)⁻¹ : ℂ) : OnePoint ℂ)
  rw [OnePoint.smul_some_eq_ite]
  have hden : z + -z₀ ≠ 0 := by simpa [sub_eq_add_neg] using sub_ne_zero.mpr hz
  simp [moebiusInvSubGL, moebiusInvSubMatrix, Matrix.GeneralLinearGroup.mkOfDetNeZero, hden,
    sub_eq_add_neg]

/-- `OnePoint.moebiusInvSubHomeomorph z₀` sends `∞` to `0`. -/
@[simp, grind =]
theorem moebiusInvSubHomeomorph_apply_infty (z₀ : ℂ) :
    moebiusInvSubHomeomorph z₀ ∞ = ((0 : ℂ) : OnePoint ℂ) := by
  change moebiusInvSubGL z₀ • (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)
  rw [OnePoint.smul_infty_eq_ite]
  simp [moebiusInvSubGL, moebiusInvSubMatrix, Matrix.GeneralLinearGroup.mkOfDetNeZero]

/-- The inverse of `OnePoint.moebiusInvSubHomeomorph z₀` sends `∞` back to `z₀`. -/
@[simp, grind =]
theorem moebiusInvSubHomeomorph_symm_apply_infty (z₀ : ℂ) :
    (moebiusInvSubHomeomorph z₀).symm ∞ = (z₀ : OnePoint ℂ) :=
  (moebiusInvSubHomeomorph z₀).symm_apply_eq.mpr (moebiusInvSubHomeomorph_apply_self z₀).symm

/-- The inverse of `OnePoint.moebiusInvSubHomeomorph z₀` sends `0` to `∞`. -/
@[simp, grind =]
theorem moebiusInvSubHomeomorph_symm_apply_zero (z₀ : ℂ) :
    (moebiusInvSubHomeomorph z₀).symm ((0 : ℂ) : OnePoint ℂ) = ∞ :=
  (moebiusInvSubHomeomorph z₀).symm_apply_eq.mpr (moebiusInvSubHomeomorph_apply_infty z₀).symm

/-- Away from `0`, `(moebiusInvSubHomeomorph z₀).symm` evaluates to `z₀ + w⁻¹`. -/
theorem moebiusInvSubHomeomorph_symm_apply_coe_of_ne_zero (z₀ : ℂ) {w : ℂ} (hw : w ≠ 0) :
    (moebiusInvSubHomeomorph z₀).symm (w : OnePoint ℂ) = ((z₀ + w⁻¹ : ℂ) : OnePoint ℂ) := by
  refine (moebiusInvSubHomeomorph z₀).symm_apply_eq.mpr ?_
  have hne : z₀ + w⁻¹ ≠ z₀ := by simp [hw]
  rw [moebiusInvSubHomeomorph_apply_coe_of_ne hne, add_sub_cancel_left, inv_inv]

/-- Explicit self-homeomorphism of `OnePoint ℂ` moving an arbitrary chosen point `p : OnePoint ℂ`
to `∞` (`Homeomorph.refl` when `p = ∞`, and `moebiusInvSubHomeomorph z₀` when `p = z₀`). -/
def onePointPunctureToInftyHomeomorph (p : OnePoint ℂ) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  OnePoint.rec (Homeomorph.refl (OnePoint ℂ)) moebiusInvSubHomeomorph p

/-- Defining formula for `OnePoint.onePointPunctureToInftyHomeomorph`. -/
theorem onePointPunctureToInftyHomeomorph_def (p : OnePoint ℂ) :
    onePointPunctureToInftyHomeomorph p =
      OnePoint.rec (Homeomorph.refl (OnePoint ℂ)) moebiusInvSubHomeomorph p :=
  (rfl)

/-- At `∞`, `onePointPunctureToInftyHomeomorph` is the identity homeomorphism. -/
@[simp, grind =]
theorem onePointPunctureToInftyHomeomorph_infty :
    onePointPunctureToInftyHomeomorph ∞ = Homeomorph.refl (OnePoint ℂ) :=
  (rfl)

/-- At a finite point `(z₀ : OnePoint ℂ)`, `onePointPunctureToInftyHomeomorph` is
`moebiusInvSubHomeomorph z₀`. -/
@[simp, grind =]
theorem onePointPunctureToInftyHomeomorph_coe (z₀ : ℂ) :
    onePointPunctureToInftyHomeomorph (z₀ : OnePoint ℂ) = moebiusInvSubHomeomorph z₀ :=
  (rfl)

/-- For every `p : OnePoint ℂ`, `onePointPunctureToInftyHomeomorph p` maps `p` to `∞`. -/
@[simp, grind =]
theorem onePointPunctureToInftyHomeomorph_apply_self (p : OnePoint ℂ) :
    onePointPunctureToInftyHomeomorph p p = ∞ := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z₀ => exact moebiusInvSubHomeomorph_apply_self z₀

/-- The inverse `(onePointPunctureToInftyHomeomorph p).symm` sends `∞` back to `p`. -/
@[simp, grind =]
theorem onePointPunctureToInftyHomeomorph_symm_infty (p : OnePoint ℂ) :
    (onePointPunctureToInftyHomeomorph p).symm ∞ = p :=
  (onePointPunctureToInftyHomeomorph p).symm_apply_eq.mpr
    (onePointPunctureToInftyHomeomorph_apply_self p).symm

/-- Given any subset `S : Set (OnePoint ℂ)` and chosen point `p ∈ S`,
`onePointPunctureToInftyHomeomorph p` followed by `onePointComplHomeomorph` identifies `↥Sᶜ`
homeomorphically with the punctured complex plane
`ℂ \ {z : ℂ | (z : OnePoint ℂ) ∈ onePointPunctureToInftyHomeomorph p '' S}`. -/
def onePointComplHomeomorphComplexCompl {S : Set (OnePoint ℂ)} {p : OnePoint ℂ} (hp : p ∈ S) :
    ↥Sᶜ ≃ₜ ↥{z : ℂ | (z : OnePoint ℂ) ∈ onePointPunctureToInftyHomeomorph p '' S}ᶜ :=
  (((onePointPunctureToInftyHomeomorph p).image Sᶜ).trans
    (Homeomorph.setCongr ((onePointPunctureToInftyHomeomorph p).image_compl S))).trans
    (onePointComplHomeomorph ⟨p, hp, onePointPunctureToInftyHomeomorph_apply_self p⟩)

/-- Defining formula for `OnePoint.onePointComplHomeomorphComplexCompl`. -/
theorem onePointComplHomeomorphComplexCompl_def {S : Set (OnePoint ℂ)} {p : OnePoint ℂ}
    (hp : p ∈ S) :
    onePointComplHomeomorphComplexCompl hp =
      (((onePointPunctureToInftyHomeomorph p).image Sᶜ).trans
        (Homeomorph.setCongr ((onePointPunctureToInftyHomeomorph p).image_compl S))).trans
        (onePointComplHomeomorph ⟨p, hp, onePointPunctureToInftyHomeomorph_apply_self p⟩) :=
  (rfl)

private def diffEquivComplexPreimage (S : Set (OnePoint ℂ)) (p : OnePoint ℂ) :
    ↥(S \ {p}) ≃ ↥{z : ℂ | (z : OnePoint ℂ) ∈ onePointPunctureToInftyHomeomorph p '' S} :=
  let μ := onePointPunctureToInftyHomeomorph p
  have himg : μ '' (S \ {p}) = (μ '' S) \ {∞} := by
    rw [Set.image_sdiff μ.injective, image_singleton, onePointPunctureToInftyHomeomorph_apply_self]
  ((Equiv.Set.image μ (S \ {p}) μ.injective).trans (Homeomorph.setCongr himg).toEquiv).trans
    (onePointPreimageEquivDiffInfty (μ '' S)).symm

private lemma finite_complexPreimage_of_finite {X : Type*} {S : Set (OnePoint X)} (hS : S.Finite) :
    {z : X | (z : OnePoint X) ∈ S}.Finite :=
  hS.preimage OnePoint.coe_injective.injOn

end MoebiusShift

/-! ### 2. Wedge homotopy equivalence, $K(F, 1)$ structure, and asphericity dichotomy -/

section PuncturedSphereHomotopy

/-- For every finite subset `S ⊆ OnePoint ℂ` and chosen puncture `p ∈ S`, the punctured Riemann
sphere `(OnePoint ℂ) \ S` is homotopy equivalent to the wedge sum of circles indexed by
`S \ {p}`. -/
theorem nonempty_onePoint_compl_homotopyEquiv_wedgeSum_circle {S : Set (OnePoint ℂ)}
    (hS : S.Finite) {p : OnePoint ℂ} (hp : p ∈ S) :
    Nonempty (↥Sᶜ ≃ₕ WedgeSum fun _ : ↥(S \ {p}) ↦ (1 : Circle)) := by
  have hfin : {z : ℂ | (z : OnePoint ℂ) ∈ onePointPunctureToInftyHomeomorph p '' S}.Finite :=
    finite_complexPreimage_of_finite (hS.image _)
  obtain ⟨eW⟩ := nonempty_compl_homotopyEquiv_wedgeSum_circle hfin
  let eIdx := diffEquivComplexPreimage S p
  let eReindex : WedgeSum (fun _ : ↥{z : ℂ |
      (z : OnePoint ℂ) ∈ onePointPunctureToInftyHomeomorph p '' S} ↦ (1 : Circle)) ≃ₜ
      WedgeSum (fun _ : ↥(S \ {p}) ↦ (1 : Circle)) :=
    (WedgeSum.reindexHomeomorph eIdx _).symm
  exact ⟨((onePointComplHomeomorphComplexCompl hp).toHomotopyEquiv.trans eW).trans
    eReindex.toHomotopyEquiv⟩

/-- For every finite subset `S ⊆ OnePoint ℂ`, puncture `p ∈ S`, and basepoint
`x ∈ (OnePoint ℂ) \ S`, `↥Sᶜ` is an Eilenberg--Mac Lane space of type
`K(FreeGroup ↥(S \ {p}), 1)`. -/
theorem isEilenbergMacLaneSpaceOne_onePoint_compl_of_mem {S : Set (OnePoint ℂ)}
    (hS : S.Finite) {p : OnePoint ℂ} (hp : p ∈ S) (x : ↥Sᶜ) :
    IsEilenbergMacLaneSpaceOne (FreeGroup ↥(S \ {p})) ↥Sᶜ x := by
  obtain ⟨e⟩ := nonempty_onePoint_compl_homotopyEquiv_wedgeSum_circle hS hp
  exact (WedgeSum.isEilenbergMacLaneSpaceOne_circle ↥(S \ {p})).of_homotopyEquiv e.symm x

/-- For every finite subset `S ⊆ OnePoint ℂ`, puncture `p ∈ S`, and basepoint
`x ∈ (OnePoint ℂ) \ S`, the fundamental group `π₁(↥Sᶜ, x)` is isomorphic to the free group on
`S \ {p}`. -/
theorem nonempty_fundamentalGroup_onePoint_compl_mulEquiv_freeGroup {S : Set (OnePoint ℂ)}
    (hS : S.Finite) {p : OnePoint ℂ} (hp : p ∈ S) (x : ↥Sᶜ) :
    Nonempty (FundamentalGroup ↥Sᶜ x ≃* FreeGroup ↥(S \ {p})) :=
  (isEilenbergMacLaneSpaceOne_onePoint_compl_of_mem hS hp x).nonempty_fundamentalGroupMulEquiv

/-- Every higher homotopy group `π_{n+2}(ℂ \ s, z)` (`n : ℕ`) of a finitely punctured complex plane
is trivial. -/
theorem subsingleton_homotopyGroup_compl_of_finite {s : Set ℂ} (hs : s.Finite) (n : ℕ)
    (z : ↥sᶜ) : Subsingleton (π_ (n + 2) ↥sᶜ z) :=
  (isAspherical_compl_finite_complex hs z).subsingleton_homotopyGroup n

/-- Removing any finite subset `S ⊆ OnePoint ℂ` containing `∞` produces an aspherical space at
every basepoint `x ∈ ↥Sᶜ`. -/
theorem isAspherical_onePoint_compl_of_mem_infty {S : Set (OnePoint ℂ)} (hS : S.Finite)
    (hinf : (∞ : OnePoint ℂ) ∈ S) (x : ↥Sᶜ) : IsAspherical ↥Sᶜ x :=
  (isAspherical_compl_finite_complex (finite_complexPreimage_of_finite hS)
    (onePointComplHomeomorph hinf x)).of_homotopyEquiv
    (onePointComplHomeomorph hinf).symm.toHomotopyEquiv x

/-- Removing any nonempty finite subset `S ⊆ OnePoint ℂ` from the Riemann sphere produces an
aspherical space at every basepoint `x ∈ ↥Sᶜ`: if `∞ ∉ S`, choosing `p ∈ S` and applying the Möbius
homeomorphism `(z - p)⁻¹` moves `p` to `∞` and reduces to
`isAspherical_onePoint_compl_of_mem_infty`. -/
theorem isAspherical_onePoint_compl_of_finite {S : Set (OnePoint ℂ)} (hS : S.Finite)
    (hne : S.Nonempty) (x : ↥Sᶜ) : IsAspherical ↥Sᶜ x := by
  obtain ⟨p, hp⟩ := hne
  exact (isEilenbergMacLaneSpaceOne_onePoint_compl_of_mem hS hp x).isAspherical

/-- Every higher homotopy group `π_{n+2}((OnePoint ℂ) \ S, x)` (`n : ℕ`) of a nonempty finitely
punctured Riemann sphere is trivial. -/
theorem subsingleton_homotopyGroup_onePoint_compl_of_finite {S : Set (OnePoint ℂ)} (hS : S.Finite)
    (hne : S.Nonempty) (n : ℕ) (x : ↥Sᶜ) : Subsingleton (π_ (n + 2) ↥Sᶜ x) :=
  (isAspherical_onePoint_compl_of_finite hS hne x).subsingleton_homotopyGroup n

/-- Explicit stereographic homeomorphism identifying the Riemann sphere `OnePoint ℂ` with the
Euclidean $2$-sphere $S^2 \subseteq \mathbb{R}^3$ via `ComplexProjectiveSpace 1`. -/
def onePointComplexHomeomorphSphere2 :
    OnePoint ℂ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ComplexProjectiveSpace.homeomorphOnePoint.symm.trans
    ComplexProjectiveSpace.hopfHomeomorphSphere2

/-- Defining composition formula for `OnePoint.onePointComplexHomeomorphSphere2`. -/
theorem onePointComplexHomeomorphSphere2_def :
    onePointComplexHomeomorphSphere2 =
      ComplexProjectiveSpace.homeomorphOnePoint.symm.trans
        ComplexProjectiveSpace.hopfHomeomorphSphere2 :=
  (rfl)

/-- Forward evaluation of `OnePoint.onePointComplexHomeomorphSphere2`. -/
@[simp, grind =]
theorem onePointComplexHomeomorphSphere2_apply (x : OnePoint ℂ) :
    onePointComplexHomeomorphSphere2 x =
      ComplexProjectiveSpace.hopfHomeomorphSphere2
        (ComplexProjectiveSpace.homeomorphOnePoint.symm x) :=
  (rfl)

/-- Inverse evaluation of `OnePoint.onePointComplexHomeomorphSphere2`. -/
@[simp, grind =]
theorem onePointComplexHomeomorphSphere2_symm_apply
    (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    onePointComplexHomeomorphSphere2.symm y =
      ComplexProjectiveSpace.homeomorphOnePoint
        (ComplexProjectiveSpace.hopfHomeomorphSphere2.symm y) :=
  (rfl)

/-- At every basepoint `x : OnePoint ℂ`, the second homotopy group `π₂(OnePoint ℂ, x)` is
nontrivial, since `OnePoint ℂ ≃ₜ S²` and `π₂(S²) ≃+ ℤ`. -/
theorem nontrivial_homotopyGroup_two_onePoint_complex (x : OnePoint ℂ) :
    Nontrivial (π_ 2 (OnePoint ℂ) x) := by
  let h := onePointComplexHomeomorphSphere2
  have : Nontrivial (π_ 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (h x)) :=
    nontrivial_homotopyGroup_sphere (n := 0) (finrank_euclideanSpace_fin (n := 3)) (h x)
  exact (HomotopyGroup.homeomorphEquiv (N := Fin 2) h x).nontrivial

/-- Sharpness of `hne : S.Nonempty`: the unpunctured Riemann sphere `OnePoint ℂ` is not aspherical
at any basepoint `x`, because `π₂(OnePoint ℂ, x)` is nontrivial. -/
theorem not_isAspherical_onePoint_complex (x : OnePoint ℂ) :
    ¬ IsAspherical (OnePoint ℂ) x := by
  intro h
  have := h.subsingleton_homotopyGroup 0
  have := nontrivial_homotopyGroup_two_onePoint_complex x
  exact false_of_nontrivial_of_subsingleton (π_ 2 (OnePoint ℂ) x)

/-- Sharp characterization of asphericity for finitely punctured Riemann spheres: for any finite
subset `S ⊆ OnePoint ℂ` and `x ∈ ↥Sᶜ`, `↥Sᶜ` is aspherical at `x` if and only if `S` is nonempty. -/
theorem isAspherical_onePoint_compl_iff_nonempty {S : Set (OnePoint ℂ)} (hS : S.Finite)
    (x : ↥Sᶜ) : IsAspherical ↥Sᶜ x ↔ S.Nonempty := by
  refine ⟨fun h ↦ ?_, fun hne ↦ isAspherical_onePoint_compl_of_finite hS hne x⟩
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  subst hne
  let e : ↥(∅ : Set (OnePoint ℂ))ᶜ ≃ₜ OnePoint ℂ :=
    (Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ (OnePoint ℂ))
  exact not_isAspherical_onePoint_complex (e x) (h.of_homotopyEquiv e.toHomotopyEquiv (e x))

end PuncturedSphereHomotopy

/-! ### 3. Strong local contractibility, universal-cover contractibility, and concrete witnesses -/

section UniversalCoverContractible

/-- The Riemann sphere `OnePoint ℂ` is strongly locally contractible, being a manifold modelled on
the strongly locally contractible normed space `ℂ`. -/
scoped instance instStronglyLocallyContractibleSpaceOnePointComplex :
    StronglyLocallyContractibleSpace (OnePoint ℂ) :=
  ChartedSpace.stronglyLocallyContractibleSpace ℂ (OnePoint ℂ)

/-- The Riemann sphere `OnePoint ℂ` is locally path-connected. -/
scoped instance instLocallyPathConnectedSpaceOnePointComplex :
    LocallyPathConnectedSpace (OnePoint ℂ) := inferInstance

/-- The Riemann sphere `OnePoint ℂ` is semilocally simply connected. -/
scoped instance instSemilocallySimplyConnectedSpaceOnePointComplex :
    SemilocallySimplyConnectedSpace (OnePoint ℂ) := inferInstance

open scoped OnePoint

/-- For every index type `ι : Type`, the universal cover of the wedge of circles
`WedgeSum (fun _ : ι ↦ (1 : Circle))` based at its wedge point is contractible. -/
theorem contractibleSpace_universalCover_wedgeSum_circle (ι : Type) :
    ContractibleSpace (UniversalCover (WedgeSum.base (fun _ : ι ↦ (1 : Circle)))) :=
  (UniversalCover.isCoveringMap
    (WedgeSum.base (fun _ : ι ↦ (1 : Circle)))).contractibleSpace_of_isAspherical
    (UniversalCover.proj_basepointLift _)
    (WedgeSum.isEilenbergMacLaneSpaceOne_circle ι).isAspherical

private lemma contractibleSpace_universalCover_of_homotopyEquiv_wedgeSum {X : Type}
    [TopologicalSpace X] [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    {ι : Type} (e : X ≃ₕ WedgeSum (fun _ : ι ↦ (1 : Circle))) (x : X) :
    ContractibleSpace (UniversalCover x) := by
  have := contractibleSpace_universalCover_wedgeSum_circle ι
  let γ := PathConnectedSpace.somePath (WedgeSum.base (fun _ : ι ↦ (1 : Circle))) (e x)
  exact ((UniversalCover.homotopyEquiv e x).trans
    (UniversalCover.basepointChangeHomeomorph γ).toHomotopyEquiv).contractibleSpace

/-- For every finite subset `s ⊆ ℂ` and basepoint `z ∈ ℂ \ s`, the based-path universal cover
`UniversalCover z` of `ℂ \ s` is contractible. -/
theorem contractibleSpace_universalCover_compl_of_finite {s : Set ℂ} (hs : s.Finite)
    (z : ↥sᶜ) : ContractibleSpace (UniversalCover z) := by
  have : StronglyLocallyContractibleSpace ↥sᶜ :=
    hs.isClosed.isOpen_compl.stronglyLocallyContractibleSpace
  obtain ⟨e⟩ := nonempty_compl_homotopyEquiv_wedgeSum_circle hs
  exact contractibleSpace_universalCover_of_homotopyEquiv_wedgeSum e z

/-- Every simply connected, locally path-connected covering space `p : E → ℂ \ s` over a finitely
punctured complex plane (`s : Set ℂ` finite) is contractible. -/
theorem contractibleSpace_of_isCoveringMap_compl_of_finite {s : Set ℂ} (hs : s.Finite)
    {E : Type*} [TopologicalSpace E] [LocallyPathConnectedSpace E] [SimplyConnectedSpace E]
    {p : E → ↥sᶜ} (hp : IsCoveringMap p) : ContractibleSpace E := by
  have : StronglyLocallyContractibleSpace ↥sᶜ :=
    hs.isClosed.isOpen_compl.stronglyLocallyContractibleSpace
  let e₀ : E := Classical.arbitrary E
  have := contractibleSpace_universalCover_compl_of_finite hs (p e₀)
  exact (UniversalCover.homeomorphOfSimplyConnected hp e₀).contractibleSpace

/-- For every nonempty finite subset `S ⊆ OnePoint ℂ` and basepoint `x ∈ (OnePoint ℂ) \ S`, the
based-path universal cover `UniversalCover x` of `(OnePoint ℂ) \ S` is contractible. -/
theorem contractibleSpace_universalCover_onePoint_compl_of_finite {S : Set (OnePoint ℂ)}
    (hS : S.Finite) (hne : S.Nonempty) (x : ↥Sᶜ) :
    ContractibleSpace (UniversalCover x) := by
  have : StronglyLocallyContractibleSpace ↥Sᶜ :=
    hS.isClosed.isOpen_compl.stronglyLocallyContractibleSpace
  obtain ⟨p, hp⟩ := hne
  obtain ⟨e⟩ := nonempty_onePoint_compl_homotopyEquiv_wedgeSum_circle hS hp
  exact contractibleSpace_universalCover_of_homotopyEquiv_wedgeSum e x

/-- Every simply connected, locally path-connected covering space `p : E → (OnePoint ℂ) \ S` over a
nonempty finitely punctured Riemann sphere (`S : Set (OnePoint ℂ)` finite and nonempty) is
contractible. -/
theorem contractibleSpace_of_isCoveringMap_onePoint_compl {S : Set (OnePoint ℂ)}
    (hS : S.Finite) (hne : S.Nonempty)
    {E : Type*} [TopologicalSpace E] [LocallyPathConnectedSpace E] [SimplyConnectedSpace E]
    {p : E → ↥Sᶜ} (hp : IsCoveringMap p) : ContractibleSpace E := by
  have : StronglyLocallyContractibleSpace ↥Sᶜ :=
    hS.isClosed.isOpen_compl.stronglyLocallyContractibleSpace
  let e₀ : E := Classical.arbitrary E
  have := contractibleSpace_universalCover_onePoint_compl_of_finite hS hne (p e₀)
  exact (UniversalCover.homeomorphOfSimplyConnected hp e₀).contractibleSpace

/-- Sharpness on universal covers: for every `x : OnePoint ℂ`, the universal cover
`UniversalCover x` of the unpunctured Riemann sphere is not contractible. -/
theorem not_contractibleSpace_universalCover_onePoint_complex (x : OnePoint ℂ) :
    ¬ ContractibleSpace (UniversalCover x) := by
  intro h
  have : ContractibleSpace (UniversalCover x) := h
  obtain ⟨e⟩ := ContractibleSpace.hequiv (UniversalCover x) PUnit.{1}
  obtain ⟨φ⟩ := nonempty_homotopyGroupMulEquiv_of_homotopyEquiv (N := Fin 2) e
    (UniversalCover.basepointLift x) PUnit.unit
  have : Subsingleton (π_ 2 (UniversalCover x) (UniversalCover.basepointLift x)) :=
    φ.toEquiv.subsingleton_congr.mpr inferInstance
  have : Subsingleton (π_ 2 (OnePoint ℂ) x) :=
    (UniversalCover.homotopyGroupPiBasepointMulEquiv x 0).toEquiv.subsingleton_congr.mp
      inferInstance
  have := nontrivial_homotopyGroup_two_onePoint_complex x
  exact false_of_nontrivial_of_subsingleton (π_ 2 (OnePoint ℂ) x)

/-- Sharp characterization of universal-cover contractibility for finitely punctured Riemann
spheres: for any finite subset `S ⊆ OnePoint ℂ` and `x ∈ ↥Sᶜ`, `UniversalCover x` is contractible
if and only if `S` is nonempty. -/
theorem contractibleSpace_universalCover_onePoint_compl_iff_nonempty {S : Set (OnePoint ℂ)}
    (hS : S.Finite) (x : ↥Sᶜ) :
    ContractibleSpace (UniversalCover x) ↔ S.Nonempty := by
  refine ⟨fun h ↦ ?_,
    fun hne ↦ contractibleSpace_universalCover_onePoint_compl_of_finite hS hne x⟩
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  subst hne
  let e : ↥(∅ : Set (OnePoint ℂ))ᶜ ≃ₜ OnePoint ℂ :=
    (Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ (OnePoint ℂ))
  exact not_contractibleSpace_universalCover_onePoint_complex (e x)
    ((UniversalCover.homeomorph e x).contractibleSpace_iff.mp h)

/-- Concrete non-vacuity witness: the four-punctured Riemann sphere
`(OnePoint ℂ) \ {0, 1, 2, ∞}` is inhabited and aspherical at every basepoint (including the
explicit witness `-1`). -/
theorem isAspherical_fourPuncturedSphere
    (x : ↥({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((2 : ℂ) : OnePoint ℂ), ∞} :
      Set (OnePoint ℂ))ᶜ) :
    Nonempty ↥({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((2 : ℂ) : OnePoint ℂ), ∞} :
        Set (OnePoint ℂ))ᶜ ∧
      IsAspherical
        ↥({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((2 : ℂ) : OnePoint ℂ), ∞} :
          Set (OnePoint ℂ))ᶜ x := by
  have hmem : ((-1 : ℂ) : OnePoint ℂ) ∈
      ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((2 : ℂ) : OnePoint ℂ), ∞} :
        Set (OnePoint ℂ))ᶜ := by
    simp
    norm_num
  exact ⟨⟨⟨((-1 : ℂ) : OnePoint ℂ), hmem⟩⟩,
    isAspherical_onePoint_compl_of_mem_infty (by simp) (by simp) x⟩

/-- Concrete universal-cover witness: the universal cover of the four-punctured Riemann sphere
`(OnePoint ℂ) \ {0, 1, 2, ∞}` is contractible at every basepoint. -/
theorem contractibleSpace_universalCover_fourPuncturedSphere
    (x : ↥({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((2 : ℂ) : OnePoint ℂ), ∞} :
      Set (OnePoint ℂ))ᶜ) :
    ContractibleSpace (UniversalCover x) :=
  contractibleSpace_universalCover_onePoint_compl_of_finite (by simp) ⟨∞, by simp⟩ x

/-- Concrete finite-puncture witness exercising the Möbius `∞ ∉ S` branch: the four-punctured
Riemann sphere `(OnePoint ℂ) \ {0, 1, 2, 3}` (where `∞` is unpunctured) is aspherical at every
basepoint. -/
theorem isAspherical_fourPuncturedSphere_finite
    (x : ↥({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((2 : ℂ) : OnePoint ℂ),
      ((3 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))ᶜ) :
    IsAspherical
      ↥({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((2 : ℂ) : OnePoint ℂ),
        ((3 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))ᶜ x :=
  isAspherical_onePoint_compl_of_finite (by simp) ⟨((0 : ℂ) : OnePoint ℂ), by simp⟩ x

end UniversalCoverContractible

end OnePoint

end

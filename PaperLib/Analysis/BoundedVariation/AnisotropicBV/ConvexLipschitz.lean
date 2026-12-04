module

public import PaperLib.Analysis.BoundedVariation.AnisotropicBV.Basic
public import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Uniform Lipschitz Boundary Regularity of Convex Domains and Open Wulff Balls

In Lean with standard axioms, combining the quantitative model-space Lipschitz-domain theorem for
open convex sets (`PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain`) with an
orthonormal coordinate identification `F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)` establishes uniform Lipschitz
boundary regularity for bounded open convex subsets of any finite-dimensional real inner product
space `F` of dimension `Module.finrank ℝ E + 1`.

Specializing to the open Wulff balls `PaperLib.AnisotropicBV.openWulffBall H x₀ R` and symmetrized
Wulff balls `PaperLib.AnisotropicBV.symmetrizedWulffBall H Ω` of any anisotropic norm `H`
(`PaperLib.AnisotropicBV.openWulffBall` is open, bounded, and convex in finite dimensions) shows
that every open Wulff ball and every symmetrized Wulff ball is both a `Set.IsLipschitzDomain` and,
in Euclidean model coordinates, a uniform `Set.IsLipschitzDomainWith`.

## Main declarations

* `PaperLib.Convex.isLipschitzDomain_of_finrank_eq`: for finite-dimensional real inner product
  spaces `F, E` with `Module.finrank ℝ F = Module.finrank ℝ E + 1`, every bounded open convex
  `Ω ⊆ F` satisfies `Ω.IsLipschitzDomain E` and admits `g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)` and
  `L : ℝ≥0` with `(g '' Ω).IsLipschitzDomainWith L`.
* `PaperLib.AnisotropicBV.isLipschitzDomain_openWulffBall`,
  `PaperLib.AnisotropicBV.exists_isLipschitzDomainWith_openWulffBall`,
  `PaperLib.AnisotropicBV.isLipschitzDomain_openWulffBall_of_finrank_eq`,
  `PaperLib.AnisotropicBV.exists_isLipschitzDomainWith_image_openWulffBall`: Lipschitz-domain and
  uniform `Set.IsLipschitzDomainWith` regularity of open Wulff balls on `WithLp 2 (ℝ × E)` and on
  arbitrary finite-dimensional real inner product spaces `F`
  (`Module.finrank ℝ F = Module.finrank ℝ E + 1`).
* `PaperLib.AnisotropicBV.isOpen_symmetrizedWulffBall`,
  `PaperLib.AnisotropicBV.isBounded_symmetrizedWulffBall`,
  `PaperLib.AnisotropicBV.convex_symmetrizedWulffBall`,
  `PaperLib.AnisotropicBV.nonempty_symmetrizedWulffBall`,
  `PaperLib.AnisotropicBV.isLipschitzDomain_symmetrizedWulffBall`,
  `PaperLib.AnisotropicBV.exists_isLipschitzDomainWith_symmetrizedWulffBall`,
  `PaperLib.AnisotropicBV.isLipschitzDomain_symmetrizedWulffBall_of_finrank_eq`,
  `PaperLib.AnisotropicBV.exists_isLipschitzDomainWith_image_symmetrizedWulffBall`: topological,
  convexity, and uniform Lipschitz-domain regularity of symmetrized Wulff balls.
* `PaperLib.AnisotropicBV.convex_normalCylinder`,
  `PaperLib.AnisotropicBV.isLipschitzDomain_normalCylinder`,
  `PaperLib.AnisotropicBV.exists_isLipschitzDomainWith_normalCylinder`,
  `PaperLib.AnisotropicBV.isLipschitzDomain_openWulffBall_anisotropicEllipsoidNorm`, and
  `PaperLib.AnisotropicBV.exists_isLipschitzDomainWith_image_openWulffBall_anisotropicEllipsoidNorm`
  provide concrete non-spherical product-cylinder and non-isotropic ellipsoidal Wulff-ball
  witnesses.
-/

public section

noncomputable section

open PaperLib.AnisotropicBV Bornology MeasureTheory Metric Module Set TauCeti
open scoped ENNReal NNReal Topology

private def affineIsometryEquivOfFinrankEq {F E : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : finrank ℝ F = finrank ℝ E + 1) :
    F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) := by
  have hrank : finrank ℝ F = finrank ℝ (WithLp 2 (ℝ × E)) := by
    rw [hdim, ← (WithLp.linearEquiv 2 ℝ (ℝ × E)).symm.finrank_eq, Module.finrank_prod,
      Module.finrank_self, add_comm]
  exact ((stdOrthonormalBasis ℝ F).equiv
    (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))) (finCongr hrank)).toAffineIsometryEquiv

namespace PaperLib.Convex

/-- In a finite-dimensional real inner product space `F` of dimension `Module.finrank ℝ E + 1`,
every bounded open convex subset `Ω ⊆ F` is a Lipschitz domain modeled on `ℝ × E` and admits an
affine isometry `g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)` and a uniform constant `L : ℝ≥0` such that
`(g '' Ω).IsLipschitzDomainWith L`. -/
theorem isLipschitzDomain_of_finrank_eq {F E : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set F} (hc : Convex ℝ Ω) (hb : IsBounded Ω) (ho : IsOpen Ω)
    (hdim : finrank ℝ F = finrank ℝ E + 1) :
    Ω.IsLipschitzDomain E ∧
      ∃ (g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (L : ℝ≥0), (g '' Ω).IsLipschitzDomainWith L := by
  let g := affineIsometryEquivOfFinrankEq hdim
  obtain ⟨L, hL⟩ := hc.exists_isLipschitzDomainWith_image_of_isBounded ho hb g
  exact ⟨hc.isLipschitzDomain_of_affineIsometryEquiv ho g, g, L, hL⟩

end PaperLib.Convex

namespace PaperLib.AnisotropicBV

/-! ### 1. Open Wulff balls are Lipschitz domains -/

section OpenWulffBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every open Wulff ball `openWulffBall H x₀ R` of an anisotropic norm `H` on `WithLp 2 (ℝ × E)`
is a Lipschitz domain modeled on `ℝ × E`. -/
theorem isLipschitzDomain_openWulffBall {H : WithLp 2 (ℝ × E) → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) (x₀ : WithLp 2 (ℝ × E)) (R : ℝ) :
    (openWulffBall H x₀ R).IsLipschitzDomain E :=
  (convex_openWulffBall hH x₀ R).isLipschitzDomain (isOpen_openWulffBall hH x₀ R)

/-- Every open Wulff ball `openWulffBall H x₀ R` of an anisotropic norm `H` on `WithLp 2 (ℝ × E)`
is a uniform Lipschitz domain (`∃ L : ℝ≥0, (openWulffBall H x₀ R).IsLipschitzDomainWith L`). -/
theorem exists_isLipschitzDomainWith_openWulffBall {H : WithLp 2 (ℝ × E) → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) (x₀ : WithLp 2 (ℝ × E)) (R : ℝ) :
    ∃ L : ℝ≥0, (openWulffBall H x₀ R).IsLipschitzDomainWith L :=
  (convex_openWulffBall hH x₀ R).exists_isLipschitzDomainWith_of_isBounded
    (isOpen_openWulffBall hH x₀ R) (isBounded_openWulffBall hH x₀ R)

end OpenWulffBall

section OpenWulffBallFinrank

variable {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real inner product space `F` with `finrank ℝ F = finrank ℝ E + 1`,
every open Wulff ball `openWulffBall H x₀ R` of an anisotropic norm `H : F → ℝ` is a Lipschitz
domain modeled on `ℝ × E`. -/
theorem isLipschitzDomain_openWulffBall_of_finrank_eq {H : F → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H)
    (hdim : finrank ℝ F = finrank ℝ E + 1) (x₀ : F) (R : ℝ) :
    (openWulffBall H x₀ R).IsLipschitzDomain E :=
  (convex_openWulffBall hH x₀ R).isLipschitzDomain_of_affineIsometryEquiv
    (isOpen_openWulffBall hH x₀ R) (affineIsometryEquivOfFinrankEq hdim)

/-- In a finite-dimensional real inner product space `F` with `finrank ℝ F = finrank ℝ E + 1`,
every open Wulff ball `openWulffBall H x₀ R` of an anisotropic norm `H : F → ℝ` admits an affine
isometry `g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)` and `L : ℝ≥0` such that
`(g '' openWulffBall H x₀ R).IsLipschitzDomainWith L`. -/
theorem exists_isLipschitzDomainWith_image_openWulffBall {H : F → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H)
    (hdim : finrank ℝ F = finrank ℝ E + 1) (x₀ : F) (R : ℝ) :
    ∃ (g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (L : ℝ≥0),
      (g '' openWulffBall H x₀ R).IsLipschitzDomainWith L :=
  (PaperLib.Convex.isLipschitzDomain_of_finrank_eq (convex_openWulffBall hH x₀ R)
    (isBounded_openWulffBall hH x₀ R) (isOpen_openWulffBall hH x₀ R) hdim).2

end OpenWulffBallFinrank

/-! ### 2. Symmetrized Wulff balls are Lipschitz domains -/

section SymmetrizedWulffBallProps

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Every symmetrized Wulff ball `symmetrizedWulffBall H Ω` of an anisotropic norm `H` in finite
dimensions is open. -/
theorem isOpen_symmetrizedWulffBall {H : F → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) (Ω : Set F) :
    IsOpen (symmetrizedWulffBall H Ω) := by
  rw [symmetrizedWulffBall_def]
  exact isOpen_openWulffBall hH 0 (symmetrizedWulffRadius H Ω)

/-- Every symmetrized Wulff ball `symmetrizedWulffBall H Ω` of an anisotropic norm `H` in finite
dimensions is bounded. -/
theorem isBounded_symmetrizedWulffBall {H : F → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) (Ω : Set F) :
    IsBounded (symmetrizedWulffBall H Ω) := by
  rw [symmetrizedWulffBall_def]
  exact isBounded_openWulffBall hH 0 (symmetrizedWulffRadius H Ω)

/-- Every symmetrized Wulff ball `symmetrizedWulffBall H Ω` of an anisotropic norm `H` in finite
dimensions is convex. -/
theorem convex_symmetrizedWulffBall {H : F → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) (Ω : Set F) :
    Convex ℝ (symmetrizedWulffBall H Ω) := by
  rw [symmetrizedWulffBall_def]
  exact convex_openWulffBall hH 0 (symmetrizedWulffRadius H Ω)

/-- When `finrank ℝ F ≠ 0` and `0 < volume Ω < ∞`, `symmetrizedWulffBall H Ω` is nonempty. -/
theorem nonempty_symmetrizedWulffBall {H : F → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {Ω : Set F}
    (hn : finrank ℝ F ≠ 0) (h0 : volume Ω ≠ 0) (htop : volume Ω ≠ ∞) :
    (symmetrizedWulffBall H Ω).Nonempty := by
  rw [symmetrizedWulffBall_def]
  exact nonempty_openWulffBall H 0 (symmetrizedWulffRadius_pos hH hn h0 htop)

end SymmetrizedWulffBallProps

section SymmetrizedWulffBallModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every symmetrized Wulff ball `symmetrizedWulffBall H Ω` of an anisotropic norm `H` on
`WithLp 2 (ℝ × E)` is a Lipschitz domain modeled on `ℝ × E`. -/
theorem isLipschitzDomain_symmetrizedWulffBall {H : WithLp 2 (ℝ × E) → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) (Ω : Set (WithLp 2 (ℝ × E))) :
    (symmetrizedWulffBall H Ω).IsLipschitzDomain E := by
  rw [symmetrizedWulffBall_def]
  exact isLipschitzDomain_openWulffBall hH 0 (symmetrizedWulffRadius H Ω)

/-- Every symmetrized Wulff ball `symmetrizedWulffBall H Ω` of an anisotropic norm `H` on
`WithLp 2 (ℝ × E)` is a uniform Lipschitz domain. -/
theorem exists_isLipschitzDomainWith_symmetrizedWulffBall {H : WithLp 2 (ℝ × E) → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) (Ω : Set (WithLp 2 (ℝ × E))) :
    ∃ L : ℝ≥0, (symmetrizedWulffBall H Ω).IsLipschitzDomainWith L := by
  rw [symmetrizedWulffBall_def]
  exact exists_isLipschitzDomainWith_openWulffBall hH 0 (symmetrizedWulffRadius H Ω)

end SymmetrizedWulffBallModel

section SymmetrizedWulffBallFinrank

variable {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real inner product space `F` with `finrank ℝ F = finrank ℝ E + 1`,
every symmetrized Wulff ball `symmetrizedWulffBall H Ω` of an anisotropic norm `H : F → ℝ` is a
Lipschitz domain modeled on `ℝ × E`. -/
theorem isLipschitzDomain_symmetrizedWulffBall_of_finrank_eq {H : F → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H)
    (hdim : finrank ℝ F = finrank ℝ E + 1) (Ω : Set F) :
    (symmetrizedWulffBall H Ω).IsLipschitzDomain E := by
  rw [symmetrizedWulffBall_def]
  exact isLipschitzDomain_openWulffBall_of_finrank_eq hH hdim 0 (symmetrizedWulffRadius H Ω)

/-- In a finite-dimensional real inner product space `F` with `finrank ℝ F = finrank ℝ E + 1`,
every symmetrized Wulff ball `symmetrizedWulffBall H Ω` of an anisotropic norm `H : F → ℝ` admits
an affine isometry `g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)` and `L : ℝ≥0` such that
`(g '' symmetrizedWulffBall H Ω).IsLipschitzDomainWith L`. -/
theorem exists_isLipschitzDomainWith_image_symmetrizedWulffBall {H : F → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H)
    (hdim : finrank ℝ F = finrank ℝ E + 1) (Ω : Set F) :
    ∃ (g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (L : ℝ≥0),
      (g '' symmetrizedWulffBall H Ω).IsLipschitzDomainWith L := by
  rw [symmetrizedWulffBall_def]
  exact exists_isLipschitzDomainWith_image_openWulffBall hH hdim 0 (symmetrizedWulffRadius H Ω)

end SymmetrizedWulffBallFinrank

/-! ### 3. Product cylinders and concrete non-isotropic Wulff-ball witnesses -/

section Examples

/-- Every normal product cylinder `normalCylinder a b ⊆ WithLp 2 (ℝ × E)` is convex. -/
theorem convex_normalCylinder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) : Convex ℝ (normalCylinder (E := E) a b) := by
  intro x hx y hy u v hu hv huv
  rw [mem_normalCylinder] at hx hy ⊢
  simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd, smul_eq_mul]
  have hfst : u * x.fst + v * y.fst ∈ Ioo (-a) a :=
    convex_Ioo (-a) a ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩ hu hv huv
  have hsnd : u • x.snd + v • y.snd ∈ ball (0 : E) b :=
    convex_ball (0 : E) b (mem_ball_zero_iff.2 hx.2.2) (mem_ball_zero_iff.2 hy.2.2) hu hv huv
  exact ⟨hfst.1, hfst.2, mem_ball_zero_iff.1 hsnd⟩

/-- Every normal product cylinder `normalCylinder a b ⊆ WithLp 2 (ℝ × E)` is a Lipschitz domain
modeled on `ℝ × E`. -/
theorem isLipschitzDomain_normalCylinder {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : ℝ) :
    (normalCylinder (E := E) a b).IsLipschitzDomain E :=
  (convex_normalCylinder a b).isLipschitzDomain (isOpen_normalCylinder a b)

/-- Every normal product cylinder `normalCylinder a b ⊆ WithLp 2 (ℝ × E)` (whose boundary has a
non-`C¹` corner rim `{|x.fst| = a, ‖x.snd‖ = b}` when `0 < a`, `0 < b`, and `E` is nontrivial) is a
uniform Lipschitz domain. -/
theorem exists_isLipschitzDomainWith_normalCylinder {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : ℝ) :
    ∃ L : ℝ≥0, (normalCylinder (E := E) a b).IsLipschitzDomainWith L :=
  (convex_normalCylinder a b).exists_isLipschitzDomainWith_of_isBounded
    (isOpen_normalCylinder a b) (isBounded_normalCylinder a b)

/-- Concrete non-isotropic Wulff-ball witness: for the planar ellipsoidal gauge
`HypersurfaceRigidity.anisotropicEllipsoidNorm` (`anisotropicEllipsoidNorm ≠ norm`), every open
Wulff ball in `EuclideanSpace ℝ (Fin 2)` is a Lipschitz domain modeled on `ℝ × ℝ`. -/
theorem isLipschitzDomain_openWulffBall_anisotropicEllipsoidNorm
    (x₀ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    (openWulffBall HypersurfaceRigidity.anisotropicEllipsoidNorm x₀ R).IsLipschitzDomain ℝ :=
  isLipschitzDomain_openWulffBall_of_finrank_eq
    HypersurfaceRigidity.isAnisotropicNorm_anisotropicEllipsoidNorm
    (by simp) x₀ R

/-- Concrete non-isotropic Wulff-ball witness: every open Wulff ball of
`HypersurfaceRigidity.anisotropicEllipsoidNorm` in `EuclideanSpace ℝ (Fin 2)` admits an affine
isometry `g : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ)` and `L : ℝ≥0` such that its image
satisfies `Set.IsLipschitzDomainWith L`. -/
theorem exists_isLipschitzDomainWith_image_openWulffBall_anisotropicEllipsoidNorm
    (x₀ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    ∃ (g : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ)) (L : ℝ≥0),
      (g '' openWulffBall HypersurfaceRigidity.anisotropicEllipsoidNorm x₀ R).IsLipschitzDomainWith
        L :=
  exists_isLipschitzDomainWith_image_openWulffBall
    HypersurfaceRigidity.isAnisotropicNorm_anisotropicEllipsoidNorm
    (by simp) x₀ R

end Examples

end PaperLib.AnisotropicBV

end

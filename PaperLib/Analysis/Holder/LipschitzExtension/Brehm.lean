/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzExtension.FacetConnectivity

import PaperLib.Analysis.LipschitzExtension.BrehmCore
import PaperLib.Analysis.LipschitzExtension.Triangulation
import Mathlib.Analysis.Normed.Affine.MazurUlam
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.SimplicialComplex.Arrangement
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
import TauCeti.Analysis.Convex.SimplicialComplex.CommonSubdivision
import TauCeti.Analysis.Convex.SimplicialComplex.Relative

/-!
# Brehm's Piecewise Isometric Extension Theorem

Euclidean Brehm extension theorems (equal-dimension, unequal-dimension, and compact polyhedral
restriction) for `1`-Lipschitz maps on finite subsets of finite-dimensional real inner product
spaces, built on `PaperLib.Analysis.LipschitzExtension.BrehmCore`,
`PaperLib.Analysis.LipschitzExtension.FacetConnectivity`, and
`PaperLib.Analysis.LipschitzExtension.Triangulation`.

## Main definitions

- `PaperLib.EuclideanGeometry.IsAffineIsometry`: predicate characterizing maps `E → F` of the
  form `x ↦ a + L x` for `a : F` and `L : E →ₗᵢ[ℝ] F`.
- `PaperLib.EuclideanGeometry.IsAffineIsometryEquiv`: predicate characterizing maps `E → F` of
  the form `x ↦ a + e x` for `a : F` and `e : E ≃ₗᵢ[ℝ] F`.

## Main results

- `PaperLib.EuclideanGeometry.isAffineIsometry_iff`,
  `PaperLib.EuclideanGeometry.isAffineIsometryEquiv_iff`,
  `PaperLib.EuclideanGeometry.IsAffineIsometryEquiv.isAffineIsometry`,
  `PaperLib.EuclideanGeometry.IsAffineIsometry.isometry`,
  `PaperLib.EuclideanGeometry.IsAffineIsometryEquiv.isometry`,
  `PaperLib.EuclideanGeometry.IsAffineIsometry.lipschitzWith`,
  `PaperLib.EuclideanGeometry.IsAffineIsometry.injective`,
  `PaperLib.EuclideanGeometry.IsAffineIsometry.continuous`,
  `PaperLib.EuclideanGeometry.IsAffineIsometryEquiv.continuous`,
  `PaperLib.EuclideanGeometry.IsAffineIsometryEquiv.bijective`,
  `PaperLib.EuclideanGeometry.isAffineIsometryEquiv_id`,
  `PaperLib.EuclideanGeometry.isAffineIsometry_id`,
  `PaperLib.EuclideanGeometry.isAffineIsometryEquiv_constAdd`,
  `PaperLib.EuclideanGeometry.isAffineIsometry_constAdd`,
  `PaperLib.EuclideanGeometry.isAffineIsometryEquiv_of_isometryEquiv`,
  `PaperLib.EuclideanGeometry.isAffineIsometryEquiv_iff_bijective_isometry`,
  `PaperLib.EuclideanGeometry.isAffineIsometry_iff_exists_affineIsometry`,
  `PaperLib.EuclideanGeometry.isAffineIsometryEquiv_iff_exists_affineIsometryEquiv`,
  `PaperLib.EuclideanGeometry.IsAffineIsometry.comp`,
  `PaperLib.EuclideanGeometry.IsAffineIsometryEquiv.comp`,
  `PaperLib.EuclideanGeometry.IsAffineIsometry.comp_linearIsometry`,
  `PaperLib.EuclideanGeometry.IsAffineIsometryEquiv.comp_linearIsometryEquiv`,
  `PaperLib.EuclideanGeometry.not_isAffineIsometry_const`,
  `PaperLib.EuclideanGeometry.not_isAffineIsometryEquiv_const`: API, Mazur–Ulam
  characterization, and `Mathlib` `AffineIsometry` / `AffineIsometryEquiv` bridges.
- `PaperLib.EuclideanGeometry.exists_brehm_extension_of_finrank_eq`: equal-dimension Brehm
  extension theorem on a locally finite triangulation of `Set.univ`.
- `PaperLib.EuclideanGeometry.exists_brehm_extension_of_finrank_le`: unequal-dimension Brehm
  extension theorem on a locally finite triangulation of `Set.univ`.
- `PaperLib.EuclideanGeometry.exists_brehm_finiteTriangulation_on_compactPolyhedral`,
  `PaperLib.EuclideanGeometry.exists_brehm_finiteTriangulation_on_compactPolyhedral_of_finrank_eq`:
  compact polyhedral restrictions on finite triangulations.

## References

- U. Brehm, *Extensions of distance reducing mappings to piecewise congruent mappings on
  $\mathbf{R}^m$*, J. Geometry **16** (1981), 187–193.
- [J. Väisälä, *A Proof of the Mazur-Ulam Theorem*][Vaisala_2003], Amer. Math. Monthly **110**
  (2003), no. 7, 633–635, doi:10.2307/3647749.
- [J. Heinonen, *Lectures on Analysis on Metric Spaces*][heinonen2001], Universitext,
  Springer-Verlag, New York, 2001, doi:10.1007/978-1-4613-0131-8, ISBN 0-387-95104-0, MR1800917.
- [R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*][schneider2014], 2nd expanded ed.,
  Encyclopedia of Mathematics and its Applications **151**, Cambridge University Press, 2014,
  doi:10.1017/CBO9781139003858, ISBN 978-1-107-60101-7, Zbl 1287.52001.

## Tags

Brehm theorem, Lipschitz extension, affine isometry, Mazur–Ulam, triangulation
-/

public section

open Set Finset
open _root_.EuclideanGeometry (IsBoundedPolyhedron IsClosedSimplex IsSimplexFace IsCompactPolyhedral
  IsTriangulation IsFiniteTriangulation unitCube mem_unitCube_iff closedBox mem_closedBox_iff
  IsBoundedHalfSpacePolyhedron isBoundedHalfSpacePolyhedron_unitCube brehm_polyhedral_extension
  exists_finiteTriangulation_refining_of_cover exists_locallyFiniteTriangulation_refining_cubical)
open scoped NNReal RealInnerProductSpace

namespace PaperLib.EuclideanGeometry

section AffineIsometries

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map `f : E → F` is an **affine isometry** (not necessarily surjective) if it has the form
`x ↦ a + L x` for some translation vector `a : F` and linear isometric embedding `L : E →ₗᵢ[ℝ] F`.
-/
def IsAffineIsometry (f : E → F) : Prop :=
  ∃ (a : F) (L : E →ₗᵢ[ℝ] F), ∀ x : E, f x = a + L x

/-- Characterization of `PaperLib.EuclideanGeometry.IsAffineIsometry` in terms of a translation
and a linear isometric embedding. -/
theorem isAffineIsometry_iff {f : E → F} :
    IsAffineIsometry f ↔ ∃ (a : F) (L : E →ₗᵢ[ℝ] F), ∀ x : E, f x = a + L x :=
  Iff.rfl

/-- A map `f : E → F` is an **affine isometric equivalence** if it has the form `x ↦ a + e x` for
some translation vector `a : F` and linear isometric equivalence `e : E ≃ₗᵢ[ℝ] F`. -/
def IsAffineIsometryEquiv (f : E → F) : Prop :=
  ∃ (a : F) (e : E ≃ₗᵢ[ℝ] F), ∀ x : E, f x = a + e x

/-- Characterization of `PaperLib.EuclideanGeometry.IsAffineIsometryEquiv` in terms of a
translation and a linear isometric equivalence. -/
theorem isAffineIsometryEquiv_iff {f : E → F} :
    IsAffineIsometryEquiv f ↔ ∃ (a : F) (e : E ≃ₗᵢ[ℝ] F), ∀ x : E, f x = a + e x :=
  Iff.rfl

/-- Every affine isometric equivalence is an affine isometry. -/
theorem IsAffineIsometryEquiv.isAffineIsometry {f : E → F} (hf : IsAffineIsometryEquiv f) :
    IsAffineIsometry f :=
  let ⟨a, e, h⟩ := hf
  ⟨a, e.toLinearIsometry, h⟩

/-- Every affine isometry is an isometry. -/
theorem IsAffineIsometry.isometry {f : E → F} (hf : IsAffineIsometry f) : Isometry f := by
  obtain ⟨a, L, h⟩ := hf
  refine isometry_iff_dist_eq.mpr fun x y ↦ ?_
  rw [h x, h y, dist_add_left, L.isometry.dist_eq]

/-- Every affine isometric equivalence is an isometry. -/
theorem IsAffineIsometryEquiv.isometry {f : E → F} (hf : IsAffineIsometryEquiv f) :
    Isometry f :=
  hf.isAffineIsometry.isometry

/-- Every affine isometry is `1`-Lipschitz. -/
theorem IsAffineIsometry.lipschitzWith {f : E → F} (hf : IsAffineIsometry f) :
    LipschitzWith 1 f :=
  hf.isometry.lipschitzWith

/-- Every affine isometry is injective. -/
theorem IsAffineIsometry.injective {f : E → F} (hf : IsAffineIsometry f) :
    Function.Injective f :=
  hf.isometry.injective

/-- Every affine isometry is continuous. -/
@[fun_prop]
theorem IsAffineIsometry.continuous {f : E → F} (hf : IsAffineIsometry f) :
    Continuous f :=
  hf.isometry.continuous

/-- Every affine isometric equivalence is continuous. -/
@[fun_prop]
theorem IsAffineIsometryEquiv.continuous {f : E → F} (hf : IsAffineIsometryEquiv f) :
    Continuous f :=
  hf.isometry.continuous

/-- Every affine isometric equivalence is bijective. -/
theorem IsAffineIsometryEquiv.bijective {f : E → F} (hf : IsAffineIsometryEquiv f) :
    Function.Bijective f := by
  obtain ⟨a, e, h⟩ := hf
  have hf_eq : f = (Equiv.addLeft a) ∘ e := funext h
  rw [hf_eq]
  exact (Equiv.addLeft a).bijective.comp e.toEquiv.bijective

/-- The identity map is an affine isometric equivalence. -/
@[simp]
theorem isAffineIsometryEquiv_id : IsAffineIsometryEquiv (id : E → E) :=
  ⟨0, LinearIsometryEquiv.refl ℝ E, fun x ↦ by
    simp only [id_eq, LinearIsometryEquiv.coe_refl, zero_add]⟩

/-- The identity map is an affine isometry. -/
@[simp]
theorem isAffineIsometry_id : IsAffineIsometry (id : E → E) :=
  isAffineIsometryEquiv_id.isAffineIsometry

/-- Every translation `x ↦ a + x` is an affine isometric equivalence. -/
theorem isAffineIsometryEquiv_constAdd (a : E) :
    IsAffineIsometryEquiv (fun x : E ↦ a + x) :=
  ⟨a, LinearIsometryEquiv.refl ℝ E, fun _ ↦ rfl⟩

/-- Every translation `x ↦ a + x` is an affine isometry. -/
theorem isAffineIsometry_constAdd (a : E) :
    IsAffineIsometry (fun x : E ↦ a + x) :=
  (isAffineIsometryEquiv_constAdd a).isAffineIsometry

/-- By the Mazur–Ulam theorem, every surjective isometry `e : E ≃ᵢ F` between real normed spaces
is an affine isometric equivalence `x ↦ e 0 + e.toRealLinearIsometryEquiv x`. -/
theorem isAffineIsometryEquiv_of_isometryEquiv (e : E ≃ᵢ F) :
    IsAffineIsometryEquiv (e : E → F) :=
  ⟨e 0, e.toRealLinearIsometryEquiv, fun x ↦ by
    rw [e.toRealLinearIsometryEquiv_apply, add_sub_cancel]⟩

/-- By the Mazur–Ulam theorem, a map `f : E → F` between real normed spaces is an affine isometric
equivalence if and only if it is a bijective isometry. -/
theorem isAffineIsometryEquiv_iff_bijective_isometry {f : E → F} :
    IsAffineIsometryEquiv f ↔ Function.Bijective f ∧ Isometry f := by
  refine ⟨fun hf ↦ ⟨hf.bijective, hf.isometry⟩, fun ⟨hbij, hiso⟩ ↦ ?_⟩
  let e : E ≃ᵢ F := ⟨Equiv.ofBijective f hbij, hiso⟩
  exact isAffineIsometryEquiv_of_isometryEquiv e

/-- Equivalence with Mathlib's bundled `AffineIsometry ℝ E F`: `IsAffineIsometry f` holds if and
only if `f` agrees pointwise with some `φ : E →ᵃⁱ[ℝ] F`. -/
theorem isAffineIsometry_iff_exists_affineIsometry {f : E → F} :
    IsAffineIsometry f ↔ ∃ φ : E →ᵃⁱ[ℝ] F, ∀ x : E, f x = φ x := by
  constructor
  · rintro ⟨a, L, h⟩
    refine ⟨(AffineIsometryEquiv.constVAdd ℝ F a).toAffineIsometry.comp L.toAffineIsometry,
      fun x ↦ ?_⟩
    simp only [h x, AffineIsometry.coe_comp, Function.comp_apply,
      AffineIsometryEquiv.coe_toAffineIsometry, AffineIsometryEquiv.coe_constVAdd,
      LinearIsometry.coe_toAffineIsometry, vadd_eq_add]
  · rintro ⟨φ, h⟩
    refine ⟨φ 0, φ.linearIsometry, fun x ↦ ?_⟩
    have hx := φ.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at hx
    rw [h x, hx, add_comm]

/-- Equivalence with Mathlib's bundled `AffineIsometryEquiv ℝ E F`: `IsAffineIsometryEquiv f` holds
if and only if `f` agrees pointwise with some `φ : E ≃ᵃⁱ[ℝ] F`. -/
theorem isAffineIsometryEquiv_iff_exists_affineIsometryEquiv {f : E → F} :
    IsAffineIsometryEquiv f ↔ ∃ φ : E ≃ᵃⁱ[ℝ] F, ∀ x : E, f x = φ x := by
  constructor
  · rintro ⟨a, e, h⟩
    refine ⟨e.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ F a), fun x ↦ ?_⟩
    simp only [h x, AffineIsometryEquiv.coe_trans, Function.comp_apply,
      AffineIsometryEquiv.coe_constVAdd, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
      vadd_eq_add]
  · rintro ⟨φ, h⟩
    refine ⟨φ 0, φ.linearIsometryEquiv, fun x ↦ ?_⟩
    have hx := φ.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at hx
    rw [h x, hx, add_comm]

/-- Composition of two affine isometries is an affine isometry. -/
theorem IsAffineIsometry.comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} (hg : IsAffineIsometry g) (hf : IsAffineIsometry f) :
    IsAffineIsometry (g ∘ f) := by
  obtain ⟨b, L₂, hg_eq⟩ := hg
  obtain ⟨a, L₁, hf_eq⟩ := hf
  refine ⟨b + L₂ a, L₂.comp L₁, fun x ↦ ?_⟩
  simp only [Function.comp_apply, hg_eq, hf_eq, map_add, LinearIsometry.coe_comp, add_assoc]

/-- Composition of two affine isometric equivalences is an affine isometric equivalence. -/
theorem IsAffineIsometryEquiv.comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} (hg : IsAffineIsometryEquiv g) (hf : IsAffineIsometryEquiv f) :
    IsAffineIsometryEquiv (g ∘ f) := by
  obtain ⟨b, e₂, hg_eq⟩ := hg
  obtain ⟨a, e₁, hf_eq⟩ := hf
  refine ⟨b + e₂ a, e₁.trans e₂, fun x ↦ ?_⟩
  simp only [Function.comp_apply, hg_eq, hf_eq, map_add, LinearIsometryEquiv.coe_trans, add_assoc]

/-- Composing an affine isometry with a linear isometric embedding yields an affine isometry. -/
theorem IsAffineIsometry.comp_linearIsometry {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} (hf : IsAffineIsometry f) (ι : E →ₗᵢ[ℝ] F) :
    IsAffineIsometry (f ∘ ι) :=
  let ⟨a, L, h⟩ := hf
  ⟨a, L.comp ι, fun x ↦ h (ι x)⟩

/-- Pre- and post-composing an affine isometric equivalence with linear isometric equivalences
produces an affine isometric equivalence. -/
theorem IsAffineIsometryEquiv.comp_linearIsometryEquiv {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {f : E → F} (hf : IsAffineIsometryEquiv f) (e₁ : E' ≃ₗᵢ[ℝ] E) (e₂ : F ≃ₗᵢ[ℝ] F') :
    IsAffineIsometryEquiv (fun x ↦ e₂ (f (e₁ x))) :=
  let ⟨a, L, h⟩ := hf
  ⟨e₂ a, (e₁.trans L).trans e₂, fun x ↦ by
    simp only [h (e₁ x), map_add, LinearIsometryEquiv.coe_trans, Function.comp_apply]⟩

/-- No constant map on a nontrivial normed space is an affine isometry. -/
theorem not_isAffineIsometry_const [Nontrivial E] (c : F) :
    ¬ IsAffineIsometry (fun _ : E ↦ c) := by
  intro hf
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  exact hxy (hf.injective rfl)

/-- No constant map on a nontrivial normed space is an affine isometric equivalence. -/
theorem not_isAffineIsometryEquiv_const [Nontrivial E] (c : F) :
    ¬ IsAffineIsometryEquiv (fun _ : E ↦ c) := fun hf ↦
  not_isAffineIsometry_const c hf.isAffineIsometry

end AffineIsometries

section CoordEmbed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sum_fin_le_eq {α : Type*} [AddCommMonoid α] {m n : ℕ} (hmn : m ≤ n)
    (g : Fin n → α) (hzero : ∀ j : Fin n, ¬ j.1 < m → g j = 0) :
    ∑ j : Fin n, g j = ∑ i : Fin m, g ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩ := by
  let f : Fin m → Fin n := fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩
  have hf : Function.Injective f := fun _ _ h ↦ Fin.ext (by simpa [f] using congrArg Fin.val h)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun j _ hj ↦
    hzero j fun hlt ↦ hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩),
    Finset.sum_image (fun _ _ _ _ h ↦ hf h)]

private noncomputable def coordEmbed {m n : ℕ} (b : OrthonormalBasis (Fin m) ℝ E) (hmn : m ≤ n) :
    E →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearMap :=
    { toFun := fun x ↦ WithLp.toLp 2 fun j : Fin n ↦ if h : j.1 < m then ⟪b ⟨j.1, h⟩, x⟫ else 0
      map_add' := fun x y ↦ by
        ext j
        change (if h : j.1 < m then ⟪b ⟨j.1, h⟩, x + y⟫ else (0 : ℝ)) =
          (if h : j.1 < m then ⟪b ⟨j.1, h⟩, x⟫ else 0) +
            (if h : j.1 < m then ⟪b ⟨j.1, h⟩, y⟫ else 0)
        split_ifs <;> simp only [inner_add_right, add_zero]
      map_smul' := fun c x ↦ by
        ext j
        change (if h : j.1 < m then ⟪b ⟨j.1, h⟩, c • x⟫ else (0 : ℝ)) =
          c * (if h : j.1 < m then ⟪b ⟨j.1, h⟩, x⟫ else 0)
        split_ifs <;> simp only [inner_smul_right, mul_zero] }
  norm_map' := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, ← b.sum_sq_norm_inner_right x]
    change ∑ j : Fin n, ‖if h : j.1 < m then ⟪b ⟨j.1, h⟩, x⟫ else (0 : ℝ)‖ ^ 2 = _
    rw [sum_fin_le_eq hmn _ (fun j hj ↦ by simp only [hj, ↓reduceDIte, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow])]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [i.2, ↓reduceDIte, Fin.eta]

private lemma coordEmbed_apply_lt {m n : ℕ} (b : OrthonormalBasis (Fin m) ℝ E) (hmn : m ≤ n)
    (x : E) (j : Fin n) (hj : j.1 < m) : coordEmbed b hmn x j = ⟪b ⟨j.1, hj⟩, x⟫ := by
  change (if h : j.1 < m then ⟪b ⟨j.1, h⟩, x⟫ else (0 : ℝ)) = _
  simp only [hj, ↓reduceDIte]

private lemma coordEmbed_apply_ge {m n : ℕ} (b : OrthonormalBasis (Fin m) ℝ E) (hmn : m ≤ n)
    (x : E) (j : Fin n) (hj : ¬ j.1 < m) : coordEmbed b hmn x j = 0 := by
  change (if h : j.1 < m then ⟪b ⟨j.1, h⟩, x⟫ else (0 : ℝ)) = 0
  simp only [hj, ↓reduceDIte]

private lemma coordEmbed_apply_castLE {m n : ℕ} (b : OrthonormalBasis (Fin m) ℝ E) (hmn : m ≤ n)
    (x : E) (i : Fin m) :
    coordEmbed b hmn x ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩ = ⟪b i, x⟫ :=
  coordEmbed_apply_lt b hmn x ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩ i.2

private lemma coordEmbed_inner_eq {m n : ℕ} (b : OrthonormalBasis (Fin m) ℝ E) (hmn : m ≤ n)
    (a : EuclideanSpace ℝ (Fin n)) (x : E) :
    ⟪a, coordEmbed b hmn x⟫ = ⟪∑ i : Fin m, a ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩ • b i, x⟫ := by
  rw [PiLp.inner_apply, sum_inner, sum_fin_le_eq hmn _ fun j hj ↦ by
    rw [coordEmbed_apply_ge b hmn x j hj, inner_zero_right]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordEmbed_apply_castLE, inner_smul_left, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma isBoundedPolyhedron_preimage_coordEmbed {m n : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ E) (hmn : m ≤ n)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsBoundedHalfSpacePolyhedron Q) :
    IsBoundedPolyhedron (coordEmbed b hmn ⁻¹' Q) := by
  classical
  obtain ⟨hbdd, ℋ, rfl⟩ := hQ
  refine ⟨?_, ℋ.image fun h ↦
      (∑ i : Fin m, h.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩ • b i, h.2), ?_⟩
  · obtain ⟨R, hR⟩ :=
      Metric.isBounded_iff_subset_closedBall (c := (0 : EuclideanSpace ℝ (Fin n))).mp hbdd
    refine Metric.isBounded_iff_subset_closedBall (c := (0 : E)).mpr ⟨R, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← (coordEmbed b hmn).norm_map x]
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR hx
  · ext x
    simp only [Set.mem_preimage, mem_iInter, mem_ofPred_eq, Finset.mem_image, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun h _ ↦ by rw [coordEmbed_inner_eq]

private lemma preimage_closedBox_coordEmbed {m n : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ E) (hmn : m ≤ n) (N : ℕ) :
    coordEmbed b hmn ⁻¹' closedBox (m := n) N = {x : E | ∀ i : Fin m, |⟪b i, x⟫| ≤ (N : ℝ)} := by
  ext x
  simp only [Set.mem_preimage, mem_closedBox_iff, mem_ofPred_eq, abs_le]
  refine ⟨fun hx i ↦ ?_, fun hx j ↦ ?_⟩
  · simpa only [coordEmbed_apply_castLE] using hx ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩
  · by_cases hj : j.1 < m
    · rw [coordEmbed_apply_lt b hmn x j hj]
      exact hx ⟨j.1, hj⟩
    · rw [coordEmbed_apply_ge b hmn x j hj]
      exact ⟨neg_nonpos.mpr (Nat.cast_nonneg N), Nat.cast_nonneg N⟩

private lemma isBoundedPolyhedron_coordCube {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ E)
    (k : Fin m → ℤ) :
    IsBoundedPolyhedron {x : E | ∀ i : Fin m, (k i : ℝ) ≤ ⟪b i, x⟫ ∧ ⟪b i, x⟫ ≤ (k i : ℝ) + 1} := by
  have heq : coordEmbed b le_rfl ⁻¹' unitCube k =
      {x : E | ∀ i : Fin m, (k i : ℝ) ≤ ⟪b i, x⟫ ∧ ⟪b i, x⟫ ≤ (k i : ℝ) + 1} := by
    ext x
    simp only [Set.mem_preimage, mem_unitCube_iff, mem_ofPred_eq]
    exact forall_congr' fun i ↦ by rw [coordEmbed_apply_castLE]
  exact heq ▸ isBoundedPolyhedron_preimage_coordEmbed b le_rfl
    (isBoundedHalfSpacePolyhedron_unitCube k)

private lemma exists_coord_unitCube_mem {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ E)
    {N : ℕ} (hN : 1 ≤ N) {x : E} (hx : ∀ i : Fin m, |⟪b i, x⟫| ≤ (N : ℝ)) :
    ∃ k : Fin m → ℤ, (∀ i : Fin m, -(N : ℤ) ≤ k i ∧ k i < (N : ℤ)) ∧
      ∀ i : Fin m, (k i : ℝ) ≤ ⟪b i, x⟫ ∧ ⟪b i, x⟫ ≤ (k i : ℝ) + 1 := by
  classical
  refine ⟨fun i ↦ if ⟪b i, x⟫ < (N : ℝ) then ⌊⟪b i, x⟫⌋ else (N : ℤ) - 1, fun i ↦ ?_, fun i ↦ ?_⟩
  · dsimp only
    split_ifs with hlt
    · exact ⟨Int.le_floor.mpr (by simpa only [Int.cast_neg, Int.cast_natCast] using
        (abs_le.mp (hx i)).1), Int.floor_lt.mpr (by simpa only [Int.cast_natCast] using hlt)⟩
    · omega
  · dsimp only
    split_ifs with hlt
    · exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
    · rw [le_antisymm (abs_le.mp (hx i)).2 (not_lt.mp hlt)]
      push_cast
      exact ⟨by linarith, by linarith⟩

private lemma extremePoints_convexHull_of_affineIndependent {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) :
    (convexHull ℝ (s : Set E)).extremePoints ℝ = (s : Set E) :=
  Subset.antisymm extremePoints_convexHull_subset fun x hx ↦ by
    rw [← isExtreme_singleton]
    have him : ((↑) : s → E) '' ({⟨x, hx⟩} : Set s) = {x} := by simp
    have hr : Set.range ((↑) : s → E) = (s : Set E) := Subtype.range_coe
    simpa only [hr, him, convexHull_singleton] using hs.isExtreme_convexHull ({⟨x, hx⟩} : Set s)

private lemma eq_of_convexHull_eq_of_affineIndependent {s t : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (ht : AffineIndependent ℝ ((↑) : t → E))
    (heq : convexHull ℝ (s : Set E) = convexHull ℝ (t : Set E)) : s = t := by
  rw [← Finset.coe_inj, ← extremePoints_convexHull_of_affineIndependent hs,
    ← extremePoints_convexHull_of_affineIndependent ht, heq]

private lemma isConvexPolyhedron_of_isBoundedPolyhedron {P : Set E}
    (hP : IsBoundedPolyhedron P) : TauCeti.IsConvexPolyhedron P := by
  obtain ⟨_, ℋ, rfl⟩ := hP
  let _ : Fintype ℋ := ℋ.fintypeCoeSort
  let g : ℋ → (E →ᴬ[ℝ] ℝ) := fun h ↦
    (innerSL ℝ h.1.1).toContinuousAffineMap - ContinuousAffineMap.const ℝ E h.1.2
  have hg (h : ℋ) (x : E) : g h x = ⟪h.1.1, x⟫ - h.1.2 := rfl
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext x
  simp only [mem_iInter, mem_ofPred_eq, hg, sub_nonpos, Subtype.forall]

private lemma isTriangulation_complexSimplices_aux (K : Geometry.SimplicialComplex ℝ E)
    (hlf : LocallyFinite fun s : K.faces ↦ convexHull ℝ (s : Set E)) :
    IsTriangulation ((fun s : Finset E ↦ convexHull ℝ (s : Set E)) '' K.faces) K.space := by
  refine ⟨fun _ ⟨s, hs, h⟩ ↦ h ▸ ⟨s, K.nonempty_of_mem_faces hs, K.indep hs, rfl⟩, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [mem_iUnion, exists_prop, mem_image, Geometry.SimplicialComplex.mem_space_iff]
    exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, hx⟩ ↦ ⟨s, hs, hx⟩, fun ⟨s, hs, hx⟩ ↦ ⟨_, ⟨s, hs, rfl⟩, hx⟩⟩
  · rintro _ ⟨s, hs, rfl⟩ F hFne ⟨s', hs', heq, t, hts', rfl⟩
    dsimp only at heq
    have hss' : s' = s := eq_of_convexHull_eq_of_affineIndependent hs' (K.indep hs) heq.symm
    have htne : t.Nonempty := by rwa [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact ⟨t, K.down_closed hs (hss' ▸ hts') htne, rfl⟩
  · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ _
    classical
    have hinter := K.convexHull_inter_convexHull hs₁ hs₂
    rw [← Finset.coe_inter] at hinter
    exact ⟨⟨s₁, K.indep hs₁, rfl, s₁ ∩ s₂, Finset.inter_subset_left, hinter⟩,
           ⟨s₂, K.indep hs₂, rfl, s₁ ∩ s₂, Finset.inter_subset_right, hinter⟩⟩
  · intro x
    obtain ⟨U, hU, hfin⟩ := hlf x
    refine ⟨U, hU, ?_⟩
    let 𝔗 := (fun s : Finset E ↦ convexHull ℝ (s : Set E)) '' K.faces
    let φ : {Δ : 𝔗 // ((Δ : Set E) ∩ U).Nonempty} →
        {s : K.faces // (convexHull ℝ (s.1 : Set E) ∩ U).Nonempty} := fun d ↦ by
      have hs : d.1.2.choose ∈ K.faces ∧ convexHull ℝ (d.1.2.choose : Set E) = d.1.1 :=
        d.1.2.choose_spec
      exact ⟨⟨d.1.2.choose, hs.1⟩, hs.2.symm ▸ d.2⟩
    have hφ_inj : Function.Injective φ := fun d₁ d₂ h ↦ Subtype.ext <| Subtype.ext <|
      d₁.1.2.choose_spec.2.symm.trans ((congrArg (fun z ↦ z.1.1) h :
        d₁.1.2.choose = d₂.1.2.choose) ▸ d₂.1.2.choose_spec.2)
    have : Finite {s : K.faces // (convexHull ℝ (s.1 : Set E) ∩ U).Nonempty} := hfin.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_injective φ hφ_inj)

private noncomputable def complexOfTriangulation_aux {𝔗 : Set (Set E)} {T : Set E}
    (h𝔗 : IsTriangulation 𝔗 T) : Geometry.SimplicialComplex ℝ E where
  faces := {s : Finset E | s.Nonempty ∧ AffineIndependent ℝ ((↑) : s → E) ∧
    convexHull ℝ (s : Set E) ∈ 𝔗}
  isRelLowerSet_faces := fun s ⟨hsne, hsind, hs𝔗⟩ ↦
    ⟨hsne, fun t hts htne ↦ ⟨htne,
      hsind.comp_embedding ⟨_, Set.inclusion_injective (Finset.coe_subset.mpr hts)⟩,
      h𝔗.face_mem hs𝔗 (Finset.coe_nonempty.mpr htne).convexHull ⟨s, hsind, rfl, t, hts, rfl⟩⟩⟩
  indep hs := hs.2.1
  inter_subset_convexHull := fun {s₁ s₂} ⟨_, hs₁ind, hs₁𝔗⟩ ⟨_, hs₂ind, hs₂𝔗⟩ x ⟨hx₁, hx₂⟩ ↦ by
    classical
    obtain ⟨⟨s', hs', heq₁, t₁, ht₁s', h₁⟩, ⟨s'', hs'', heq₂, t₂, ht₂s'', h₂⟩⟩ :=
      h𝔗.inter_isSimplexFace hs₁𝔗 hs₂𝔗 ⟨x, hx₁, hx₂⟩
    have hss' : s' = s₁ := eq_of_convexHull_eq_of_affineIndependent hs' hs₁ind heq₁.symm
    have hss'' : s'' = s₂ := eq_of_convexHull_eq_of_affineIndependent hs'' hs₂ind heq₂.symm
    have ht₁_ind : AffineIndependent ℝ ((↑) : t₁ → E) :=
      hs₁ind.comp_embedding ⟨_, Set.inclusion_injective (Finset.coe_subset.mpr (hss' ▸ ht₁s'))⟩
    have ht₂_ind : AffineIndependent ℝ ((↑) : t₂ → E) :=
      hs₂ind.comp_embedding ⟨_, Set.inclusion_injective (Finset.coe_subset.mpr (hss'' ▸ ht₂s''))⟩
    have ht₁₂ : t₁ = t₂ :=
      eq_of_convexHull_eq_of_affineIndependent ht₁_ind ht₂_ind (h₁.symm.trans h₂)
    have ht_sub : (t₁ : Set E) ⊆ (s₁ : Set E) ∩ (s₂ : Set E) := by
      rw [← Finset.coe_inter]
      exact Finset.coe_subset.mpr (Finset.subset_inter (hss' ▸ ht₁s') (ht₁₂ ▸ hss'' ▸ ht₂s''))
    exact convexHull_mono ht_sub (h₁ ▸ ⟨hx₁, hx₂⟩)

private lemma abs_inner_le_of_mem_coordCube_of_mem_intrinsicInterior
    {u : Finset E} {v : E} {N : ℕ} {k : ℤ} {x y : E}
    (hku : ∀ z ∈ convexHull ℝ (u : Set E), (k : ℝ) ≤ ⟪v, z⟫ ∧ ⟪v, z⟫ ≤ (k : ℝ) + 1)
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (u : Set E)))
    (hxB : |⟪v, x⟫| ≤ (N : ℝ))
    (hy : y ∈ convexHull ℝ (u : Set E)) :
    |⟪v, y⟫| ≤ (N : ℝ) := by
  have hx_mem := intrinsicInterior_subset hx
  have hx_cube := hku x hx_mem
  have hy_cube := hku y hy
  have hxB' := abs_le.mp hxB
  rw [abs_le]
  rcases lt_or_ge k (-(N : ℤ)) with hlt | hge
  · have hle : (k : ℝ) + 1 ≤ -(N : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    let g : E →ᵃ[ℝ] ℝ :=
      AffineMap.const ℝ E (-(N : ℝ)) - (innerSL ℝ v).toLinearMap.toAffineMap
    have hgy0 : g y = 0 := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior
      (fun z hz ↦ show 0 ≤ -(N : ℝ) - ⟪v, z⟫ by linarith [(hku z hz).2])
      hx (show -(N : ℝ) - ⟪v, x⟫ = 0 by linarith) hy
    change -(N : ℝ) - ⟪v, y⟫ = 0 at hgy0
    exact ⟨by linarith, by linarith⟩
  · have hge_r : -(N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
    rcases le_or_gt (k + 1) (N : ℤ) with hle' | hgt
    · have hle_r : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hle'
      exact ⟨by linarith, by linarith⟩
    · have hge_N : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (N : ℤ) ≤ k)
      let g : E →ᵃ[ℝ] ℝ :=
        (innerSL ℝ v).toLinearMap.toAffineMap - AffineMap.const ℝ E (N : ℝ)
      have hgy0 : g y = 0 := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior
        (fun z hz ↦ show 0 ≤ ⟪v, z⟫ - (N : ℝ) by linarith [(hku z hz).1])
        hx (show ⟪v, x⟫ - (N : ℝ) = 0 by linarith) hy
      change ⟪v, y⟫ - (N : ℝ) = 0 at hgy0
      exact ⟨by linarith, by linarith⟩

end CoordEmbed

section BrehmTheorems

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private lemma exists_brehm_coord_pullback (hdim : Module.finrank ℝ E ≤ Module.finrank ℝ F)
    {P : Set E} (hP : P.Finite) {u : E → F} (hu : LipschitzOnWith 1 u P) :
    let m := Module.finrank ℝ E
    let b : OrthonormalBasis (Fin m) ℝ E := stdOrthonormalBasis ℝ E
    ∃ (u' : E → F) (N : ℕ) (𝔓 : Finset (Set E)),
      1 ≤ N ∧ LipschitzWith 1 u' ∧ EqOn u' u P ∧ (∀ Q ∈ 𝔓, IsBoundedPolyhedron Q) ∧
      {x : E | ∀ i : Fin m, |⟪b i, x⟫| ≤ (N : ℝ)} ⊆ ⋃ Q ∈ 𝔓, Q ∧
      (∀ Q ∈ 𝔓, ∃ (a : F) (L : E →ₗᵢ[ℝ] F),
        (Module.finrank ℝ E = Module.finrank ℝ F → Function.Surjective L) ∧
        ∀ x ∈ Q, u' x = a + L x) ∧
      (∀ k : Fin m → ℤ,
        ¬ ({x : E | ∀ i : Fin m, (k i : ℝ) ≤ ⟪b i, x⟫ ∧ ⟪b i, x⟫ ≤ (k i : ℝ) + 1} ⊆
          {x : E | ∀ i : Fin m, |⟪b i, x⟫| ≤ (N : ℝ)}) →
        ∃ (a : F) (L : E →ₗᵢ[ℝ] F),
          (Module.finrank ℝ E = Module.finrank ℝ F → Function.Surjective L) ∧
          ∀ x ∈ {x : E | ∀ i : Fin m, (k i : ℝ) ≤ ⟪b i, x⟫ ∧ ⟪b i, x⟫ ≤ (k i : ℝ) + 1},
            u' x = a + L x) := by
  classical
  -- Step 1: Embed `E` into `EuclideanSpace ℝ (Fin n)` and transport `u|_P` to `P'`.
  intro m b
  let n := Module.finrank ℝ F
  let eF : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ F).repr.symm
  let ι : E →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := coordEmbed b hdim
  let P_fin : Finset E := hP.toFinset
  let P' : Finset (EuclideanSpace ℝ (Fin n)) := P_fin.image ι
  let u'₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦
    if h : ∃ x ∈ P_fin, ι x = y then eF.symm (u h.choose) else 0
  have hu'₀_eq : ∀ x ∈ P_fin, u'₀ (ι x) = eF.symm (u x) := fun x hx ↦ by
    have hex : ∃ z ∈ P_fin, ι z = ι x := ⟨x, hx, rfl⟩
    simp only [u'₀, hex, ↓reduceDIte]
    rw [ι.injective hex.choose_spec.2]
  have hu'₀_lip : LipschitzOnWith 1 u'₀ (P' : Set (EuclideanSpace ℝ (Fin n))) := by
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy₁)
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy₂)
    rw [hu'₀_eq x₁ hx₁, hu'₀_eq x₂ hx₂, eF.symm.isometry.dist_eq, ι.isometry.dist_eq]
    exact hu.dist_le_mul x₁ (hP.mem_toFinset.mp hx₁) x₂ (hP.mem_toFinset.mp hx₂)
  -- Step 2: Apply the Euclidean polyhedral Brehm extension theorem in `ℝⁿ`.
  obtain ⟨f, N, Ps, hN, hf_lip, hf_eq, hPs_poly, hPs_cov, hPs_iso, h_out⟩ :=
    brehm_polyhedral_extension P' hu'₀_lip
  let u' : E → F := fun x ↦ eF (f (ι x))
  have hlift : ∀ (e : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)),
      ∃ (a : F) (L : E →ₗᵢ[ℝ] F),
        (Module.finrank ℝ E = Module.finrank ℝ F → Function.Surjective L) ∧
        ∀ x : E, eF (e (ι x)) = a + L x := fun e ↦ by
    let L : E →ₗᵢ[ℝ] F :=
      (eF.toLinearIsometry.comp e.toRealLinearIsometryEquiv.toLinearIsometry).comp ι
    refine ⟨eF (e 0), L, fun hEq ↦
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hEq).mp L.injective, fun x ↦ ?_⟩
    have he : e (ι x) = e 0 + e.toRealLinearIsometryEquiv (ι x) := by
      rw [e.toRealLinearIsometryEquiv_apply, add_sub_cancel]
    rw [he, map_add]
    rfl
  -- Step 3: Pull back the Lipschitz bound, `P`-agreement, polyhedral cover, and exterior cubes.
  refine ⟨u', N, Ps.image fun Q ↦ ι ⁻¹' Q, hN, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [u', NNReal.coe_one, one_mul, eF.isometry.dist_eq]
    simpa only [NNReal.coe_one, one_mul, ι.isometry.dist_eq] using hf_lip.dist_le_mul (ι x) (ι y)
  · intro x hx
    have hx' : x ∈ P_fin := hP.mem_toFinset.mpr hx
    simp only [u', hf_eq (Finset.mem_coe.mpr (Finset.mem_image_of_mem ι hx')), hu'₀_eq x hx',
      LinearIsometryEquiv.apply_symm_apply]
  · intro R hR
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hR
    exact isBoundedPolyhedron_preimage_coordEmbed b hdim (hPs_poly Q hQ)
  · intro x hx
    have hbox : ι x ∈ closedBox (m := n) N := by
      rw [← Set.mem_preimage, preimage_closedBox_coordEmbed b hdim N]
      exact hx
    obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.mp (hPs_cov hbox)
    exact mem_iUnion₂.mpr ⟨ι ⁻¹' Q, Finset.mem_image_of_mem _ hQ, hxQ⟩
  · intro R hR
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨e, he⟩ := hPs_iso Q hQ
    obtain ⟨a, L, hsurj, hL⟩ := hlift e
    exact ⟨a, L, hsurj, fun x hx ↦ by simp only [u', he hx, hL x]⟩
  · intro k hk_not
    let k' : Fin n → ℤ := fun j ↦ if h : j.1 < m then k ⟨j.1, h⟩ else 0
    have hmem_cube : ∀ {x : E},
        (∀ i : Fin m, (k i : ℝ) ≤ ⟪b i, x⟫ ∧ ⟪b i, x⟫ ≤ (k i : ℝ) + 1) →
        ι x ∈ unitCube k' := fun {x} hx j ↦ by
      by_cases hj : j.1 < m
      · simp only [k', hj, ↓reduceDIte, ι, coordEmbed_apply_lt b hdim x j hj]
        exact hx ⟨j.1, hj⟩
      · simp only [k', hj, ↓reduceDIte, ι, coordEmbed_apply_ge b hdim x j hj]
        norm_num
    have hk'_not : ¬ (unitCube k' ⊆ closedBox (m := n) N) := fun hsub ↦
      hk_not fun x hx i ↦ by
        have hxi := hsub (hmem_cube hx) ⟨i.1, Nat.lt_of_lt_of_le i.2 hdim⟩
        rw [coordEmbed_apply_castLE] at hxi
        exact abs_le.mpr hxi
    obtain ⟨e, he⟩ := h_out k' hk'_not
    obtain ⟨a, L, hsurj, hL⟩ := hlift e
    exact ⟨a, L, hsurj, fun x hx ↦ by simp only [u', he (hmem_cube hx), hL x]⟩

private lemma exists_locallyFiniteTriangulation_refining_cubical_exterior
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ E) (N : ℕ) (𝔓 : Finset (Set E))
    (h𝔓 : ∀ P ∈ 𝔓, IsBoundedPolyhedron P)
    (hcov : {x : E | ∀ i, |⟪b i, x⟫| ≤ (N : ℝ)} ⊆ ⋃ P ∈ 𝔓, P) :
    ∃ 𝔗 : Set (Set E), IsTriangulation 𝔗 Set.univ ∧
      ∀ Δ ∈ 𝔗, (∃ P ∈ 𝔓, Δ ⊆ P) ∨ ∃ k : Fin m → ℤ,
        Δ ⊆ {x : E | ∀ i, (k i : ℝ) ≤ ⟪b i, x⟫ ∧ ⟪b i, x⟫ ≤ (k i : ℝ) + 1} ∧
        ¬ ({x : E | ∀ i, (k i : ℝ) ≤ ⟪b i, x⟫ ∧ ⟪b i, x⟫ ≤ (k i : ℝ) + 1} ⊆
          {x : E | ∀ i, |⟪b i, x⟫| ≤ (N : ℝ)}) := by
  classical
  -- Step 1: Build a global cubical triangulation `𝔗₀` with unit-cube cover `K` of `Set.univ`.
  let c₀ : Set E :=
    {x : E | ∀ i : Fin m, ((0 : Fin m → ℤ) i : ℝ) ≤ ⟪b i, x⟫ ∧
      ⟪b i, x⟫ ≤ ((0 : Fin m → ℤ) i : ℝ) + 1}
  have hc₀_cov : {x : E | ∀ i, |⟪b i, x⟫| ≤ ((0 : ℕ) : ℝ)} ⊆ ⋃ P ∈ ({c₀} : Finset (Set E)), P :=
    fun x hx ↦ mem_iUnion₂.mpr ⟨c₀, Finset.mem_singleton_self c₀, fun i ↦ by
      have hi : ⟪b i, x⟫ = 0 := abs_nonpos_iff.mp (by
        simpa only [Nat.cast_zero] using hx i)
      simp only [Pi.zero_apply, Int.cast_zero, hi, le_refl, zero_add, zero_le_one, and_self]⟩
  obtain ⟨𝔗₀, h𝔗₀, h𝔗₀_ref⟩ := exists_locallyFiniteTriangulation_refining_cubical b 0 {c₀}
    (fun P hP ↦ (Finset.mem_singleton.mp hP) ▸ isBoundedPolyhedron_coordCube b 0) hc₀_cov
  let K : Geometry.SimplicialComplex ℝ E := complexOfTriangulation_aux h𝔗₀
  have hK_space : K.space = Set.univ := Subset.antisymm (subset_univ _) fun x _ ↦ by
    obtain ⟨Δ, hΔ, hxΔ⟩ := mem_iUnion₂.mp (h𝔗₀.biUnion_eq.symm ▸ mem_univ x)
    obtain ⟨s, hsne, hsind, rfl⟩ := h𝔗₀.isClosedSimplex hΔ
    exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, ⟨hsne, hsind, hΔ⟩, hxΔ⟩
  have hK_lf : LocallyFinite fun u : K.faces ↦ convexHull ℝ (u : Set E) := fun x ↦ by
    obtain ⟨U, hU, hfin⟩ := h𝔗₀.locallyFinite x
    refine ⟨U, hU, ?_⟩
    let ψ : {u : K.faces // (convexHull ℝ (u.1 : Set E) ∩ U).Nonempty} →
        {Δ : 𝔗₀ // ((Δ : Set E) ∩ U).Nonempty} := fun u ↦ ⟨⟨_, u.1.2.2.2⟩, u.2⟩
    have hψ_inj : Function.Injective ψ := fun u₁ u₂ h ↦ Subtype.ext <| Subtype.ext <|
      eq_of_convexHull_eq_of_affineIndependent u₁.1.2.2.1 u₂.1.2.2.1
        (congrArg (fun z : {Δ : 𝔗₀ // ((Δ : Set E) ∩ U).Nonempty} ↦ (z.1 : Set E)) h)
    have : Finite {Δ : 𝔗₀ // ((Δ : Set E) ∩ U).Nonempty} := hfin.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_injective ψ hψ_inj)
  have hK_cube : ∀ u ∈ K.faces, ∃ k : Fin m → ℤ, convexHull ℝ (u : Set E) ⊆
      {x : E | ∀ i, (k i : ℝ) ≤ ⟪b i, x⟫ ∧ ⟪b i, x⟫ ≤ (k i : ℝ) + 1} := fun u hu ↦ by
    rcases h𝔗₀_ref _ hu.2.2 with ⟨P, hP, hsub⟩ | ⟨k, hk⟩
    · exact ⟨0, by rwa [Finset.mem_singleton.mp hP] at hsub⟩
    · exact ⟨k, hk⟩
  -- Step 2: Restrict `K` to the compact coordinate box `B` and show `A.space = B`.
  let φ_lin : (Fin m → ℝ) ≃ₗ[ℝ] E := b.toBasis.equivFun.symm
  let φ : (Fin m → ℝ) ≃ᵃ[ℝ] E := φ_lin.toAffineEquiv
  have hφ_inner (x : E) (i : Fin m) : φ.symm x i = ⟪b i, x⟫ := by
    change b.toBasis.repr x i = ⟪b i, x⟫
    rw [b.coe_toBasis_repr_apply, b.repr_apply_apply]
  have hφ_apply_inner (y : Fin m → ℝ) (i : Fin m) : ⟪b i, φ y⟫ = y i := by
    rw [← hφ_inner (φ y) i, φ.symm_apply_apply]
  let B : Set E := {x : E | ∀ i, |⟪b i, x⟫| ≤ (N : ℝ)}
  have hB_compact : IsCompact B := by
    have hB_im : B = φ '' (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-(N : ℝ)) (N : ℝ)) := by
      ext x
      exact ⟨fun hx ↦ ⟨φ.symm x, fun i _ ↦ hφ_inner x i ▸ abs_le.mp (hx i),
        φ.apply_symm_apply x⟩, fun ⟨y, hy, hxy⟩ i ↦ hxy ▸ (hφ_apply_inner y i).symm ▸
          abs_le.mpr (hy i trivial)⟩
    rw [hB_im]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (LinearMap.continuous_of_finiteDimensional φ_lin.toLinearMap)
  let A : Geometry.SimplicialComplex ℝ E := K.restrict B
  have hAK : A ≤ K := Geometry.SimplicialComplex.restrict_le
  have hA_fin : A.faces.Finite := Geometry.SimplicialComplex.finite_faces_restrict hK_lf hB_compact
  have hA_space : A.space = B := by
    refine Subset.antisymm ?_ ?_
    · have hB_conv : Convex ℝ B := by
        rw [show B = ⋂ i : Fin m, (innerSL ℝ (b i)) ⁻¹' Set.Icc (-(N : ℝ)) (N : ℝ) by
          ext x
          simp only [B, mem_iInter, Set.mem_preimage, Set.mem_Icc, mem_ofPred_eq, abs_le,
            innerSL_apply_apply]]
        exact convex_iInter fun i ↦ (convex_Icc _ _).linear_preimage (innerSL ℝ (b i)).toLinearMap
      exact (Geometry.SimplicialComplex.space_restrict_subset hB_conv).trans Set.inter_subset_right
    · intro x hxB
      obtain ⟨u, ⟨hu, hxu⟩, -⟩ :=
        Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior (hK_space.symm ▸ mem_univ x)
      obtain ⟨k, hku⟩ := hK_cube u hu
      have hxu_mem := intrinsicInterior_subset hxu
      have hu_sub : (u : Set E) ⊆ B := fun y hyu i ↦
        abs_inner_le_of_mem_coordCube_of_mem_intrinsicInterior
          (fun z hz ↦ hku hz i) hxu (hxB i) (subset_convexHull ℝ _ hyu)
      exact Geometry.SimplicialComplex.mem_space_iff.mpr
        ⟨u, Geometry.SimplicialComplex.mem_restrict_faces.mpr ⟨hu, hu_sub⟩, hxu_mem⟩
  -- Step 3: Subdivide `A` along the bounded polyhedra `𝔓` and extend back to `M` on `Set.univ`.
  let _ : Fintype 𝔓 := 𝔓.fintypeCoeSort
  obtain ⟨L, hLA, hL_fin, hL_sub⟩ :=
    Geometry.SimplicialComplex.exists_isSubdivision_convexHull_subset_of_inter_nonempty hA_fin
      fun P : 𝔓 ↦ isConvexPolyhedron_of_isBoundedPolyhedron (h𝔓 P.1 P.2)
  let _ : Fintype L.faces := hL_fin.fintype
  obtain ⟨M, hMK, hM_res, hM_lf⟩ := hLA.exists_extension hAK hK_lf (locallyFinite_of_finite _)
  refine ⟨(fun s : Finset E ↦ convexHull ℝ (s : Set E)) '' M.faces,
    (hMK.space_eq.trans hK_space) ▸ isTriangulation_complexSimplices_aux M hM_lf, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  by_cases hsB : (s : Set E) ⊆ B
  · left
    have hsL : s ∈ L.faces := by
      rw [← hM_res, hA_space]
      exact Geometry.SimplicialComplex.mem_restrict_faces.mpr ⟨hs, hsB⟩
    obtain ⟨x, hx_int⟩ := ((Finset.coe_nonempty.mpr
      (L.nonempty_of_mem_faces hsL)).convexHull).intrinsicInterior (convex_convexHull ℝ _)
    have hxB : x ∈ B := by
      have hx := Geometry.SimplicialComplex.convexHull_subset_space hsL
        (intrinsicInterior_subset hx_int)
      rwa [hLA.space_eq, hA_space] at hx
    obtain ⟨P, hP, hxP⟩ := mem_iUnion₂.mp (hcov hxB)
    exact ⟨P, hP, hL_sub s hsL ⟨P, hP⟩ ⟨x, hx_int, hxP⟩⟩
  · right
    obtain ⟨u, huK, hsu⟩ := hMK.exists_convexHull_subset hs
    obtain ⟨k, hku⟩ := hK_cube u huK
    exact ⟨k, hsu.trans hku, fun hkB ↦
      hsB ((subset_convexHull ℝ (s : Set E)).trans ((hsu.trans hku).trans hkB))⟩

private lemma exists_brehm_extension_core (hdim : Module.finrank ℝ E ≤ Module.finrank ℝ F)
    {P : Set E} (hP : P.Finite) {u : E → F} (hu : LipschitzOnWith 1 u P) :
    ∃ (u' : E → F) (𝔗 : Set (Set E)), LipschitzWith 1 u' ∧ EqOn u' u P ∧
      IsTriangulation 𝔗 Set.univ ∧ ∀ Δ ∈ 𝔗, ∃ (a : F) (L : E →ₗᵢ[ℝ] F),
        (Module.finrank ℝ E = Module.finrank ℝ F → Function.Surjective L) ∧
        ∀ x ∈ Δ, u' x = a + L x := by
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  obtain ⟨u', N, 𝔓, -, hlip, heq, h𝔓_bp, h𝔓_cov, h𝔓_iso, h_out⟩ :=
    exists_brehm_coord_pullback hdim hP hu
  obtain ⟨𝔗, h𝔗_tri, h𝔗_ref⟩ :=
    exists_locallyFiniteTriangulation_refining_cubical_exterior b N 𝔓 h𝔓_bp h𝔓_cov
  refine ⟨u', 𝔗, hlip, heq, h𝔗_tri, fun Δ hΔ ↦ ?_⟩
  rcases h𝔗_ref Δ hΔ with ⟨Q, hQ, hΔQ⟩ | ⟨k, hΔk, hk_not⟩
  · obtain ⟨a, L, hsurj, hL⟩ := h𝔓_iso Q hQ
    exact ⟨a, L, hsurj, fun x hx ↦ hL x (hΔQ hx)⟩
  · obtain ⟨a, L, hsurj, hL⟩ := h_out k hk_not
    exact ⟨a, L, hsurj, fun x hx ↦ hL x (hΔk hx)⟩

/-- **Brehm's extension theorem (equal dimension)**: if `Module.finrank ℝ E = Module.finrank ℝ F`,
`P ⊆ E` is finite, and `u : E → F` is `1`-Lipschitz on `P`, then there exist a globally
`1`-Lipschitz extension `u' : E → F` agreeing with `u` on `P` and a locally finite simplicial
triangulation `𝔗` of `Set.univ` such that on every simplex `Δ ∈ 𝔗`, `u'` agrees with an affine
isometric equivalence `x ↦ a + e x` (`e : E ≃ₗᵢ[ℝ] F`). -/
theorem exists_brehm_extension_of_finrank_eq (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {P : Set E} (hP : P.Finite) {u : E → F} (hu : LipschitzOnWith 1 u P) :
    ∃ (u' : E → F) (𝔗 : Set (Set E)), LipschitzWith 1 u' ∧ EqOn u' u P ∧
      IsTriangulation 𝔗 Set.univ ∧
      ∀ Δ ∈ 𝔗, ∃ (a : F) (e : E ≃ₗᵢ[ℝ] F), ∀ x ∈ Δ, u' x = a + e x := by
  obtain ⟨u', 𝔗, hlip, heq, htri, hiso⟩ := exists_brehm_extension_core hdim.le hP hu
  exact ⟨u', 𝔗, hlip, heq, htri, fun Δ hΔ ↦ let ⟨a, L, hsurj, hL⟩ := hiso Δ hΔ
    ⟨a, LinearIsometryEquiv.ofSurjective L (hsurj hdim), hL⟩⟩

/-- **Brehm's extension theorem (unequal dimension)**: if `Module.finrank ℝ E ≤ Module.finrank ℝ F`,
`P ⊆ E` is finite, and `u : E → F` is `1`-Lipschitz on `P`, then there exist a globally
`1`-Lipschitz extension `u' : E → F` agreeing with `u` on `P` and a locally finite simplicial
triangulation `𝔗` of `Set.univ` such that on every simplex `Δ ∈ 𝔗`, `u'` agrees with an affine
isometric embedding `x ↦ a + L x` (`L : E →ₗᵢ[ℝ] F`). -/
theorem exists_brehm_extension_of_finrank_le (hdim : Module.finrank ℝ E ≤ Module.finrank ℝ F)
    {P : Set E} (hP : P.Finite) {u : E → F} (hu : LipschitzOnWith 1 u P) :
    ∃ (u' : E → F) (𝔗 : Set (Set E)), LipschitzWith 1 u' ∧ EqOn u' u P ∧
      IsTriangulation 𝔗 Set.univ ∧
      ∀ Δ ∈ 𝔗, ∃ (a : F) (L : E →ₗᵢ[ℝ] F), ∀ x ∈ Δ, u' x = a + L x := by
  obtain ⟨u', 𝔗, hlip, heq, htri, hiso⟩ := exists_brehm_extension_core hdim hP hu
  exact ⟨u', 𝔗, hlip, heq, htri, fun Δ hΔ ↦ let ⟨a, L, _, hL⟩ := hiso Δ hΔ; ⟨a, L, hL⟩⟩

private lemma exists_brehm_finiteTriangulation_core (hdim : Module.finrank ℝ E ≤ Module.finrank ℝ F)
    {P : Set E} (hP : P.Finite) {u : E → F} (hu : LipschitzOnWith 1 u P)
    {T : Set E} (hT : IsCompactPolyhedral T) :
    ∃ (u' : E → F) (𝔗 : Set (Set E)), LipschitzWith 1 u' ∧ EqOn u' u P ∧
      IsFiniteTriangulation 𝔗 T ∧ ∀ Δ ∈ 𝔗, ∃ (a : F) (L : E →ₗᵢ[ℝ] F),
        (Module.finrank ℝ E = Module.finrank ℝ F → Function.Surjective L) ∧
        ∀ x ∈ Δ, u' x = a + L x := by
  classical
  -- Step 1: Pull back the global Brehm extension and choose a bounding box `B N'` containing `T`.
  let m := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin m) ℝ E := stdOrthonormalBasis ℝ E
  obtain ⟨u', N, 𝔓, hN, hlip, heq, h𝔓_bp, h𝔓_cov, h𝔓_iso, h_out⟩ :=
    exists_brehm_coord_pullback hdim hP hu
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).mp hT.isBounded
  let N' : ℕ := max N (Nat.ceil (max R 0) + 1)
  have hNN' : N ≤ N' := le_max_left _ _
  -- Step 2: Cover `T` by the finite family `𝔔` of `𝔓` plus exterior coordinate cubes in `B N'`.
  let cube : (Fin m → ℤ) → Set E :=
    fun k ↦ {x : E | ∀ i : Fin m, (k i : ℝ) ≤ ⟪b i, x⟫ ∧ ⟪b i, x⟫ ≤ (k i : ℝ) + 1}
  let B : ℕ → Set E := fun M ↦ {x : E | ∀ i : Fin m, |⟪b i, x⟫| ≤ (M : ℝ)}
  let extCubes : Finset (Set E) :=
    ((Finset.univ : Finset (Fin m → Finset.Ico (-(N' : ℤ)) (N' : ℤ))).image
      fun g ↦ cube (fun i ↦ (g i : ℤ))).filter fun C ↦ ¬ (C ⊆ B N)
  let 𝔔 : Finset (Set E) := 𝔓 ∪ extCubes
  have h𝔔_bp : ∀ Q ∈ 𝔔, IsBoundedPolyhedron Q := fun Q hQ ↦
    (Finset.mem_union.mp hQ).elim (h𝔓_bp Q) fun h ↦ by
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
      exact isBoundedPolyhedron_coordCube b _
  have h𝔔_cov : T ⊆ ⋃ Q ∈ 𝔔, Q := fun x hxT ↦ by
    have hxB : x ∈ B N' := fun i ↦ by
      have hnorm : ‖x‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hR hxT
      have hinner : |⟪b i, x⟫| ≤ ‖x‖ := by
        simpa only [b.orthonormal.1 i, one_mul] using abs_real_inner_le_norm (b i) x
      have hN' : (Nat.ceil (max R 0) + 1 : ℝ) ≤ (N' : ℝ) := by
        exact_mod_cast le_max_right N (Nat.ceil (max R 0) + 1)
      linarith [Nat.le_ceil (max R 0), le_max_left R 0]
    obtain ⟨k, hk_bnd, hxk⟩ := exists_coord_unitCube_mem b (hN.trans hNN') hxB
    by_cases hkN : cube k ⊆ B N
    · obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.mp (h𝔓_cov (hkN hxk))
      exact mem_iUnion₂.mpr ⟨Q, Finset.mem_union_left _ hQ, hxQ⟩
    · exact mem_iUnion₂.mpr ⟨cube k, Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨fun i ↦ ⟨k i, Finset.mem_Ico.mpr (hk_bnd i)⟩, Finset.mem_univ _,
          rfl⟩, hkN⟩), hxk⟩
  -- Step 3: Refine the finite cover `𝔔` to a finite triangulation `𝔗` of `T`.
  obtain ⟨𝔗, h𝔗_fin, h𝔗_ref⟩ := exists_finiteTriangulation_refining_of_cover hT 𝔔 h𝔔_bp h𝔔_cov
  refine ⟨u', 𝔗, hlip, heq, h𝔗_fin, fun Δ hΔ ↦ ?_⟩
  obtain ⟨Q, hQ, hΔQ⟩ := h𝔗_ref Δ hΔ
  rcases Finset.mem_union.mp hQ with h | h
  · obtain ⟨a, L, hsurj, hL⟩ := h𝔓_iso Q h
    exact ⟨a, L, hsurj, fun x hx ↦ hL x (hΔQ hx)⟩
  · obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
    obtain ⟨a, L, hsurj, hL⟩ := h_out _ (Finset.mem_filter.mp h).2
    exact ⟨a, L, hsurj, fun x hx ↦ hL x (hΔQ hx)⟩

/-- **Brehm's extension theorem on a compact polyhedral set**: if
`Module.finrank ℝ E ≤ Module.finrank ℝ F`, `P ⊆ E` is finite, `u : E → F` is `1`-Lipschitz on `P`,
and `T ⊆ E` is compact polyhedral, then there exist a globally `1`-Lipschitz extension `u' : E → F`
agreeing with `u` on `P` and a finite triangulation `𝔗` of `T` such that on every simplex `Δ ∈ 𝔗`,
`u'` agrees with an affine isometric embedding `x ↦ a + L x` (`L : E →ₗᵢ[ℝ] F`). -/
theorem exists_brehm_finiteTriangulation_on_compactPolyhedral
    (hdim : Module.finrank ℝ E ≤ Module.finrank ℝ F) {P : Set E} (hP : P.Finite)
    {u : E → F} (hu : LipschitzOnWith 1 u P) {T : Set E} (hT : IsCompactPolyhedral T) :
    ∃ (u' : E → F) (𝔗 : Set (Set E)), LipschitzWith 1 u' ∧ EqOn u' u P ∧
      IsFiniteTriangulation 𝔗 T ∧ ∀ Δ ∈ 𝔗, ∃ (a : F) (L : E →ₗᵢ[ℝ] F), ∀ x ∈ Δ, u' x = a + L x := by
  obtain ⟨u', 𝔗, hlip, heq, htri, hiso⟩ := exists_brehm_finiteTriangulation_core hdim hP hu hT
  exact ⟨u', 𝔗, hlip, heq, htri, fun Δ hΔ ↦ let ⟨a, L, _, hL⟩ := hiso Δ hΔ; ⟨a, L, hL⟩⟩

/-- **Equal-dimension Brehm extension on a compact polyhedral set**: when
`Module.finrank ℝ E = Module.finrank ℝ F`, the affine isometric map on each simplex `Δ ∈ 𝔗` of
the finite triangulation of `T` is surjective (`e : E ≃ₗᵢ[ℝ] F`). -/
theorem exists_brehm_finiteTriangulation_on_compactPolyhedral_of_finrank_eq
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) {P : Set E} (hP : P.Finite)
    {u : E → F} (hu : LipschitzOnWith 1 u P) {T : Set E} (hT : IsCompactPolyhedral T) :
    ∃ (u' : E → F) (𝔗 : Set (Set E)), LipschitzWith 1 u' ∧ EqOn u' u P ∧
      IsFiniteTriangulation 𝔗 T ∧ ∀ Δ ∈ 𝔗, ∃ (a : F) (e : E ≃ₗᵢ[ℝ] F), ∀ x ∈ Δ, u' x = a + e x := by
  obtain ⟨u', 𝔗, hlip, heq, htri, hiso⟩ := exists_brehm_finiteTriangulation_core hdim.le hP hu hT
  exact ⟨u', 𝔗, hlip, heq, htri, fun Δ hΔ ↦ let ⟨a, L, hsurj, hL⟩ := hiso Δ hΔ
    ⟨a, LinearIsometryEquiv.ofSurjective L (hsurj hdim), hL⟩⟩

end BrehmTheorems

end PaperLib.EuclideanGeometry

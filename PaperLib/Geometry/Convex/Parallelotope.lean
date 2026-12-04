/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.Homothetic
public import PaperLib.Geometry.Convex.Zonotope

/-!
# Unit Cubes, Full-Dimensional Parallelotopes, and Zonotope Characterizations

Convex-geometric, affine, zonotopal, and volumetric theory of standard Euclidean unit cubes
`Convex.unitCube` and full-dimensional parallelotopes `Convex.IsFullDimParallelotope`, proved
under standard Lean axioms:

- **Unit cube and symmetric-cube affine chart**: `Convex.unitCube d` ($[0, 1]^d \subseteq
  \mathbb{R}^d$), interior $(0, 1)^d$, full-dimensional convex-body and polytope structure across
  all $d \ge 0$, affine equivalence `Convex.symmUnitCubeAffineEquiv d` onto `Convex.symmUnitCube d`
  ($[-1, 1]^d$), and unit Lebesgue volume `Convex.volumeReal_unitCube`.
- **Zonotopes, affine characterizations, permanence, and symmetry**:
  `Convex.IsFullDimParallelotope`, zonotope/parallelepiped equivalences, affine equivariance and
  transitivity, permanence under `vadd`, nonzero `smul`, negation, homothety, and Cartesian
  products, convex-body regularity, central symmetry
  `Convex.IsFullDimParallelotope.isTranslateSet_neg`, and difference-body volume.
- **Simplex collapse vs. separation**: `IsSimplex K ↔ IsFullDimParallelotope K` for
  $\dim_{\mathbb{R}} E \le 1$, and `Convex.not_isFullDimParallelotope_of_isSimplex` for
  $\dim_{\mathbb{R}} E \ge 2$.

## Main definitions

- `Convex.unitCube`: the standard unit cube $[0, 1]^d \subseteq \mathbb{R}^d$.
- `Convex.symmUnitCubeAffineEquiv`: the affine equivalence $x \mapsto 2x - \mathbf{1}_d$ mapping
  `Convex.unitCube d` onto `Convex.symmUnitCube d` ($[-1, 1]^d$).
- `Convex.IsFullDimParallelotope`: predicate asserting that a subset `K ⊆ E` is a translate of
  the $[0, 1]$-coordinate box of a basis of `E`.

## Main results

- **Unit cube**: `Convex.interior_unitCube_eq`, `Convex.isConvexBody_unitCube`,
  `Convex.isPolytope_unitCube`, `Convex.image_symmUnitCubeAffineEquiv_unitCube`,
  `Convex.volume_unitCube`, `Convex.volumeReal_unitCube`.
- **Zonotope and affine characterizations**: `Convex.isFullDimParallelotope_iff_zonotope`,
  `Convex.isFullDimParallelotope_iff_parallelepiped`,
  `Convex.isFullDimParallelotope_image_affineEquiv`,
  `Convex.isFullDimParallelotope_iff_exists_affineEquiv_unitCube`,
  `Convex.isFullDimParallelotope_euclideanSpace_iff`,
  `Convex.IsFullDimParallelotope.exists_affineEquiv_eq`.
- **Permanence, regularity, symmetry, and volume**:
  `Convex.IsFullDimParallelotope.vadd`, `Convex.IsFullDimParallelotope.smul_of_ne_zero`,
  `Convex.IsFullDimParallelotope.neg`, `Convex.IsFullDimParallelotope.prod`,
  `Convex.IsFullDimParallelotope.isConvexBody`,
  `Convex.IsFullDimParallelotope.isTranslateSet_neg`,
  `Convex.volumeReal_vadd_parallelepiped_eq_abs_det`,
  `Convex.IsFullDimParallelotope.volumeReal_sub_self`.
- **Simplex dichotomy**: `Convex.isSimplex_iff_isFullDimParallelotope_of_finrank_le_one`,
  `Convex.not_isFullDimParallelotope_of_isSimplex`,
  `Convex.isFullDimParallelotope_stdEuclideanSimplex_iff`, `Convex.isSimplex_unitCube_iff`,
  `Convex.isSimplex_symmUnitCube_iff`.

## References

- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Encyclopedia of Mathematics
  and its Applications 151, Cambridge University Press, 2014, ISBN 978-1-107-60101-7.
- G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995,
  ISBN 978-0-387-94365-7.
- P. M. Gruber, *Convex and Discrete Geometry*, Grundlehren der mathematischen Wissenschaften 336,
  Springer, 2007, ISBN 978-3-540-71132-2.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Convex
open _root_.PaperLib.Convex

/-! ### 1. Standard unit cube $[0, 1]^d$ and symmetric-cube affine chart -/

section UnitCube

/-- The standard unit cube $Q_d = [0, 1]^d$ in `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `Convex.unitCube`. -/
theorem unitCube_def (d : ℕ) :
    unitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := rfl

/-- Coordinatewise membership characterization of `Convex.unitCube`. -/
@[simp, grind =]
theorem mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- The origin belongs to the standard unit cube `unitCube d`. -/
theorem zero_mem_unitCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCube d :=
  fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- The all-ones corner vector $\mathbf{1}_d = (1, \dots, 1)$ belongs to `unitCube d`. -/
theorem ones_mem_unitCube (d : ℕ) :
    WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)) ∈ unitCube d :=
  fun _ ↦ ⟨zero_le_one, le_rfl⟩

/-- The standard unit cube `unitCube d` is nonempty in every dimension `d`. -/
theorem unitCube_nonempty (d : ℕ) : (unitCube d).Nonempty := ⟨0, zero_mem_unitCube d⟩

/-- The standard unit cube `unitCube d` is convex over `ℝ`. -/
theorem convex_unitCube (d : ℕ) : Convex ℝ (unitCube d) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ convex_Icc (0 : ℝ) 1 (hx i) (hy i) ha hb hab

private lemma unitCube_eq_preimage_homeomorph (d : ℕ) :
    unitCube d = (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹'
      Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
  ext x; simp only [mem_unitCube_iff, mem_preimage, mem_univ_pi]; rfl

/-- The standard unit cube `unitCube d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  rw [unitCube_eq_preimage_homeomorph]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The standard unit cube `unitCube d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_unitCube (d : ℕ) : IsClosed (unitCube d) := (isCompact_unitCube d).isClosed

/-- The topological interior of `unitCube d` is the open coordinate cube $(0, 1)^d$. -/
theorem interior_unitCube_eq (d : ℕ) :
    interior (unitCube d) =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1} := by
  rw [unitCube_eq_preimage_homeomorph,
    ← (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.preimage_interior,
    interior_pi_set Set.finite_univ]
  ext x; simp only [mem_preimage, mem_univ_pi, interior_Icc, mem_ofPred_eq]; rfl

/-- The center $\frac{1}{2}\mathbf{1}_d$ belongs to `interior (unitCube d)` for all `d : ℕ`. -/
theorem half_mem_interior_unitCube (d : ℕ) :
    WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ)) ∈ interior (unitCube d) := by
  rw [interior_unitCube_eq]; intro _; exact ⟨by norm_num, by norm_num⟩

/-- For every `d : ℕ` (including `d = 0`), `unitCube d` has nonempty interior. -/
theorem nonempty_interior_unitCube (d : ℕ) : (interior (unitCube d)).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ)), half_mem_interior_unitCube d⟩

/-- For every `d : ℕ`, `unitCube d` is a full-dimensional convex body. -/
theorem isConvexBody_unitCube (d : ℕ) : IsConvexBody (unitCube d) :=
  isConvexBody_iff.mpr ⟨convex_unitCube d, isCompact_unitCube d, nonempty_interior_unitCube d⟩

/-- `unitCube d` coincides with the zonotope generated by the standard orthonormal basis of
`EuclideanSpace ℝ (Fin d)`. -/
theorem unitCube_eq_zonotope (d : ℕ) :
    unitCube d = zonotope Finset.univ (EuclideanSpace.basisFun (Fin d) ℝ) := by
  classical
  ext x; rw [mem_unitCube_iff, mem_zonotope_iff]
  refine ⟨fun hx ↦ ⟨fun i ↦ x i, fun i _ ↦ hx i, by ext j; simp [EuclideanSpace.basisFun_apply,
    Pi.single_apply]⟩, ?_⟩
  rintro ⟨c, hc, rfl⟩ i
  have hval : (∑ j : Fin d, c j • EuclideanSpace.basisFun (Fin d) ℝ j) i = c i := by
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  exact hval ▸ hc i (Finset.mem_univ i)

/-- For every `d : ℕ`, `unitCube d` is a convex polytope. -/
theorem isPolytope_unitCube (d : ℕ) : IsPolytope (unitCube d) :=
  unitCube_eq_zonotope d ▸ isPolytope_zonotope Finset.univ (EuclideanSpace.basisFun (Fin d) ℝ)

/-- The explicit affine equivalence $\Phi_d \colon x \mapsto 2x - \mathbf{1}_d$ on
`EuclideanSpace ℝ (Fin d)` mapping `unitCube d` onto `symmUnitCube d` ($[-1, 1]^d$). -/
@[expose]
noncomputable def symmUnitCubeAffineEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin d)) 2 two_ne_zero).toAffineEquiv.trans
    (AffineEquiv.vaddConst ℝ (-WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))))

/-- Definitional unfolding of `Convex.symmUnitCubeAffineEquiv`. -/
theorem symmUnitCubeAffineEquiv_def (d : ℕ) :
    symmUnitCubeAffineEquiv d =
      (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin d)) 2 two_ne_zero).toAffineEquiv.trans
        (AffineEquiv.vaddConst ℝ (-WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)))) := rfl

/-- Explicit evaluation formula for `symmUnitCubeAffineEquiv d`: $\Phi_d(x) = 2x - \mathbf{1}_d$.
-/
@[simp, grind =]
theorem symmUnitCubeAffineEquiv_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    symmUnitCubeAffineEquiv d x =
      (2 : ℝ) • x - WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)) := by
  simp only [symmUnitCubeAffineEquiv_def, AffineEquiv.trans_apply,
    LinearEquiv.coe_toAffineEquiv, LinearEquiv.smulOfNeZero_apply, AffineEquiv.vaddConst_apply,
    vadd_eq_add, sub_eq_add_neg]

/-- Explicit inverse formula for `(symmUnitCubeAffineEquiv d).symm`:
$\Phi_d^{-1}(y) = \frac{1}{2}(y + \mathbf{1}_d)$. -/
@[simp, grind =]
theorem symmUnitCubeAffineEquiv_symm_apply (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    (symmUnitCubeAffineEquiv d).symm y =
      (1 / 2 : ℝ) • (y + WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) := by
  apply (symmUnitCubeAffineEquiv d).injective
  rw [AffineEquiv.apply_symm_apply, symmUnitCubeAffineEquiv_apply, smul_smul]
  norm_num

/-- Coordinate formula for `symmUnitCubeAffineEquiv d`: $(\Phi_d x)_i = 2 x_i - 1$. -/
theorem symmUnitCubeAffineEquiv_apply_coord (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    symmUnitCubeAffineEquiv d x i = 2 * x i - 1 := by
  simp [symmUnitCubeAffineEquiv_apply]

/-- Coordinate formula for `(symmUnitCubeAffineEquiv d).symm`:
$(\Phi_d^{-1} y)_i = \frac{1}{2}(y_i + 1)$. -/
theorem symmUnitCubeAffineEquiv_symm_apply_coord (d : ℕ) (y : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    (symmUnitCubeAffineEquiv d).symm y i = (1 / 2 : ℝ) * (y i + 1) := by
  simp only [symmUnitCubeAffineEquiv_symm_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]

/-- `symmUnitCubeAffineEquiv d` maps `unitCube d` ($[0, 1]^d$) onto `symmUnitCube d`
($[-1, 1]^d$). -/
theorem image_symmUnitCubeAffineEquiv_unitCube (d : ℕ) :
    (symmUnitCubeAffineEquiv d : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ''
      unitCube d = symmUnitCube d := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_symmUnitCube_iff]; intro i
    rcases mem_unitCube_iff.mp hx i with ⟨hx0, hx1⟩
    rw [symmUnitCubeAffineEquiv_apply_coord, abs_le]
    exact ⟨by linarith, by linarith⟩
  · intro hy
    refine ⟨(symmUnitCubeAffineEquiv d).symm y, ?_,
      (symmUnitCubeAffineEquiv d).apply_symm_apply y⟩
    rw [mem_unitCube_iff]; intro i
    have hyi := abs_le.mp (mem_symmUnitCube_iff.mp hy i)
    rw [symmUnitCubeAffineEquiv_symm_apply_coord]
    exact ⟨by linarith, by linarith⟩

/-- `(symmUnitCubeAffineEquiv d).symm` maps `symmUnitCube d` ($[-1, 1]^d$) onto
`unitCube d` ($[0, 1]^d$). -/
theorem image_symmUnitCubeAffineEquiv_symm_symmUnitCube (d : ℕ) :
    ((symmUnitCubeAffineEquiv d).symm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ''
      symmUnitCube d = unitCube d := by
  rw [← image_symmUnitCubeAffineEquiv_unitCube d]
  exact (symmUnitCubeAffineEquiv d).toEquiv.symm_image_image (unitCube d)

/-- The Lebesgue measure of `unitCube d` is `1`. -/
@[simp]
theorem volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  have hpre : unitCube d = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; simp only [mem_unitCube_iff, mem_preimage, mem_univ_pi]; rfl
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc]

/-- The real Lebesgue volume of `unitCube d` is `1`. -/
@[simp]
theorem volumeReal_unitCube (d : ℕ) : volume.real (unitCube d) = 1 := by simp [Measure.real]

end UnitCube

/-! ### 2. Full-dimensional parallelotopes and zonotope characterizations -/

section BasisZonotope

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]

/-- Over a finite index type `ι`, `zonotope Finset.univ v` coincides with `_root_.parallelepiped v`.
-/
theorem zonotope_univ_eq_parallelepiped (v : ι → E) :
    zonotope Finset.univ v = _root_.parallelepiped v := by
  ext x; rw [mem_zonotope_iff, mem_parallelepiped_iff]
  refine exists_congr fun t ↦ ?_
  rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
  exact ⟨fun ⟨ht, hx⟩ ↦ ⟨⟨fun i ↦ (ht i (Finset.mem_univ i)).1,
      fun i ↦ (ht i (Finset.mem_univ i)).2⟩, hx.symm⟩,
    fun ⟨⟨h0, h1⟩, hx⟩ ↦ ⟨fun i _ ↦ ⟨h0 i, h1 i⟩, hx.symm⟩⟩

/-- For any finite basis `b` of `E`, the unit coordinate box `{v | ∀ i, b.repr v i ∈ [0, 1]}`
equals `zonotope Finset.univ b`. -/
theorem setOf_repr_mem_Icc_eq_zonotope (b : Module.Basis ι ℝ E) :
    {v : E | ∀ i : ι, b.repr v i ∈ Set.Icc (0 : ℝ) 1} = zonotope Finset.univ b := by
  rw [zonotope_univ_eq_parallelepiped, parallelepiped_basis_eq]

/-- For any finite basis `b` of `E`, the unit coordinate box `{v | ∀ i, b.repr v i ∈ [0, 1]}`
equals `_root_.parallelepiped b`. -/
theorem setOf_repr_mem_Icc_eq_parallelepiped (b : Module.Basis ι ℝ E) :
    {v : E | ∀ i : ι, b.repr v i ∈ Set.Icc (0 : ℝ) 1} = _root_.parallelepiped b :=
  (parallelepiped_basis_eq b).symm

end BasisZonotope

section ParallelotopeModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A subset `K` of a real vector space `E` is a **full-dimensional parallelotope** if `K` is a
translate of the `[0, 1]`-coordinate box of a basis of `E` indexed by `Fin (Module.finrank ℝ E)`.
-/
@[expose]
def IsFullDimParallelotope (K : Set E) : Prop :=
  ∃ (x₀ : E) (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E),
    K = x₀ +ᵥ {v : E | ∀ i, b.repr v i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `Convex.IsFullDimParallelotope`. -/
theorem isFullDimParallelotope_def (K : Set E) :
    IsFullDimParallelotope K =
      ∃ (x₀ : E) (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E),
        K = x₀ +ᵥ {v : E | ∀ i, b.repr v i ∈ Set.Icc (0 : ℝ) 1} := rfl

/-- Characterization of `Convex.IsFullDimParallelotope`. -/
@[simp, grind =]
theorem isFullDimParallelotope_iff {K : Set E} :
    IsFullDimParallelotope K ↔
      ∃ (x₀ : E) (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E),
        K = x₀ +ᵥ {v : E | ∀ i, b.repr v i ∈ Set.Icc (0 : ℝ) 1} := Iff.rfl

/-- **Zonotope characterization of parallelotopes**: `K` is a full-dimensional parallelotope if and
only if `K = x₀ +ᵥ zonotope Finset.univ b` for some `x₀ : E` and basis `b` of `E`. -/
theorem isFullDimParallelotope_iff_zonotope {K : Set E} :
    IsFullDimParallelotope K ↔
      ∃ (x₀ : E) (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E),
        K = x₀ +ᵥ zonotope Finset.univ b := by
  rw [isFullDimParallelotope_iff]
  exact exists_congr fun x₀ ↦ exists_congr fun b ↦ by rw [setOf_repr_mem_Icc_eq_zonotope]

/-- **Parallelepiped characterization of parallelotopes**: `K` is a full-dimensional parallelotope
if and only if `K = x₀ +ᵥ _root_.parallelepiped b` for some `x₀ : E` and basis `b` of `E`. -/
theorem isFullDimParallelotope_iff_parallelepiped {K : Set E} :
    IsFullDimParallelotope K ↔
      ∃ (x₀ : E) (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E),
        K = x₀ +ᵥ _root_.parallelepiped b := by
  rw [isFullDimParallelotope_iff_zonotope]
  exact exists_congr fun x₀ ↦ exists_congr fun b ↦ by rw [zonotope_univ_eq_parallelepiped]

/-- For any finite basis `b : Module.Basis ι ℝ E` and base point `x₀ : E`,
`x₀ +ᵥ _root_.parallelepiped b` is a full-dimensional parallelotope. -/
theorem isFullDimParallelotope_vadd_parallelepiped {ι : Type*} [Fintype ι] (x₀ : E)
    (b : Module.Basis ι ℝ E) :
    IsFullDimParallelotope (x₀ +ᵥ _root_.parallelepiped b) := by
  let e : ι ≃ Fin (Module.finrank ℝ E) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  refine isFullDimParallelotope_iff_parallelepiped.mpr ⟨x₀, b.reindex e, ?_⟩
  rw [show (b.reindex e : Fin (Module.finrank ℝ E) → E) = b ∘ e.symm from b.coe_reindex e,
    parallelepiped_comp_equiv]

/-- For any finite basis `b : Module.Basis ι ℝ E`, `_root_.parallelepiped b` is a full-dimensional
parallelotope. -/
theorem isFullDimParallelotope_parallelepiped {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) :
    IsFullDimParallelotope (_root_.parallelepiped b) := by
  simpa using isFullDimParallelotope_vadd_parallelepiped 0 b

/-- Every full-dimensional parallelotope is nonempty. -/
theorem IsFullDimParallelotope.nonempty {K : Set E} (hK : IsFullDimParallelotope K) :
    K.Nonempty := by
  obtain ⟨x₀, b, rfl⟩ := isFullDimParallelotope_iff_zonotope.mp hK
  exact ⟨x₀, ⟨0, zero_mem_zonotope Finset.univ b, add_zero x₀⟩⟩

/-- Every full-dimensional parallelotope is convex. -/
theorem IsFullDimParallelotope.convex {K : Set E} (hK : IsFullDimParallelotope K) :
    Convex ℝ K := by
  obtain ⟨x₀, b, rfl⟩ := isFullDimParallelotope_iff_zonotope.mp hK
  exact (convex_zonotope Finset.univ b).vadd x₀

/-- Every full-dimensional parallelotope is a convex polytope. -/
theorem IsFullDimParallelotope.isPolytope {K : Set E} (hK : IsFullDimParallelotope K) :
    IsPolytope K := by
  obtain ⟨x₀, b, rfl⟩ := isFullDimParallelotope_iff_zonotope.mp hK
  have himg : (fun x : E ↦ x + x₀) '' zonotope Finset.univ b = x₀ +ᵥ zonotope Finset.univ b := by
    ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, hz, (add_comm x₀ z).trans h⟩,
      fun ⟨z, hz, h⟩ ↦ ⟨z, hz, (add_comm z x₀).trans h⟩⟩
  exact himg ▸ (isPolytope_zonotope Finset.univ b).translate x₀

/-! ### 3. Affine equivariance, model cube parameterizations, and transitivity -/

/-- The image of a full-dimensional parallelotope under an affine equivalence is a full-dimensional
parallelotope. -/
theorem IsFullDimParallelotope.image_affineEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    {K : Set E} (hK : IsFullDimParallelotope K) (e : E ≃ᵃ[ℝ] F) :
    IsFullDimParallelotope (e '' K) := by
  obtain ⟨x₀, b, rfl⟩ := isFullDimParallelotope_iff_parallelepiped.mp hK
  have he (v : E) : e (x₀ +ᵥ v) = e x₀ +ᵥ e.linear v := by
    have hv : x₀ +ᵥ v = v +ᵥ x₀ := add_comm x₀ v
    simpa [hv, vadd_eq_add, add_comm] using e.map_vadd x₀ v
  have himg : (e : E → F) '' (x₀ +ᵥ _root_.parallelepiped b) =
      e x₀ +ᵥ (e.linear.toLinearMap : E → F) '' _root_.parallelepiped b := by
    ext y; simp only [mem_image, mem_vadd_set]; constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨e.linear v, ⟨v, hv, rfl⟩, (he v).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨x₀ +ᵥ v, ⟨v, hv, rfl⟩, he v⟩
  rw [himg, image_parallelepiped e.linear.toLinearMap,
    show (e.linear.toLinearMap ∘ b) = (b.map e.linear : Fin (Module.finrank ℝ E) → F) by
      ext i; simp]
  exact isFullDimParallelotope_vadd_parallelepiped (e x₀) (b.map e.linear)

/-- Affine equivalences reflect and preserve `Convex.IsFullDimParallelotope`. -/
theorem isFullDimParallelotope_image_affineEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    (e : E ≃ᵃ[ℝ] F) (K : Set E) :
    IsFullDimParallelotope (e '' K) ↔ IsFullDimParallelotope K := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_affineEquiv e⟩
  have hK : (e.symm : F → E) '' (e '' K) = K := by ext x; simp
  exact hK ▸ h.image_affineEquiv e.symm

/-- The image of a full-dimensional parallelotope under a linear equivalence is a full-dimensional
parallelotope. -/
theorem IsFullDimParallelotope.image_linearEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    {K : Set E} (hK : IsFullDimParallelotope K) (e : E ≃ₗ[ℝ] F) :
    IsFullDimParallelotope (e '' K) :=
  hK.image_affineEquiv e.toAffineEquiv

/-- Linear equivalences reflect and preserve `Convex.IsFullDimParallelotope`. -/
theorem isFullDimParallelotope_image_linearEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) (K : Set E) :
    IsFullDimParallelotope (e '' K) ↔ IsFullDimParallelotope K :=
  isFullDimParallelotope_image_affineEquiv e.toAffineEquiv K

end ParallelotopeModule

section ModelCubeCharacterization

/-- For every `d : ℕ`, the standard unit cube `unitCube d` is a full-dimensional parallelotope in
`EuclideanSpace ℝ (Fin d)`. -/
theorem isFullDimParallelotope_unitCube (d : ℕ) : IsFullDimParallelotope (unitCube d) := by
  rw [unitCube_eq_zonotope, zonotope_univ_eq_parallelepiped]
  exact isFullDimParallelotope_parallelepiped (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

/-- For every `d : ℕ`, the symmetric unit cube `symmUnitCube d` ($[-1, 1]^d$) is a full-dimensional
parallelotope in `EuclideanSpace ℝ (Fin d)`. -/
theorem isFullDimParallelotope_symmUnitCube (d : ℕ) :
    IsFullDimParallelotope (symmUnitCube d) := by
  rw [← image_symmUnitCubeAffineEquiv_unitCube]
  exact (isFullDimParallelotope_unitCube d).image_affineEquiv (symmUnitCubeAffineEquiv d)

section GeneralModel

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A subset `K ⊆ E` is a full-dimensional parallelotope if and only if `K` is the image of
`unitCube (Module.finrank ℝ E)` under an affine equivalence
`EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ᵃ[ℝ] E`. -/
theorem isFullDimParallelotope_iff_exists_affineEquiv_unitCube {K : Set E} :
    IsFullDimParallelotope K ↔
      ∃ e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ᵃ[ℝ] E,
        e '' unitCube (Module.finrank ℝ E) = K := by
  constructor
  · intro hK
    obtain ⟨x₀, b, rfl⟩ := isFullDimParallelotope_iff.mp hK
    let L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗ[ℝ] E :=
      (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).toLinearEquiv.trans b.equivFun.symm
    let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ᵃ[ℝ] E :=
      L.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ x₀)
    have hL_repr (u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (i : Fin (Module.finrank ℝ E)) : b.repr (L u) i = u i := by
      rw [← Module.Basis.equivFun_apply]
      exact congrFun (b.equivFun.apply_symm_apply u.ofLp) i
    refine ⟨e, ?_⟩
    ext y
    simp only [e, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
      AffineEquiv.vaddConst_apply, vadd_eq_add, mem_image, mem_unitCube_iff, mem_vadd_set,
      mem_ofPred_eq]
    exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨L u, fun i ↦ (hL_repr u i).symm ▸ hu i, (add_comm x₀ (L u)).trans h⟩,
      fun ⟨v, hv, h⟩ ↦ ⟨L.symm v, fun i ↦ by simpa [← hL_repr (L.symm v) i] using hv i,
        by simpa [add_comm] using h⟩⟩
  · rintro ⟨e, rfl⟩
    exact (isFullDimParallelotope_unitCube (Module.finrank ℝ E)).image_affineEquiv e

/-- A subset `K ⊆ E` is a full-dimensional parallelotope if and only if `K` is the image of
`symmUnitCube (Module.finrank ℝ E)` under an affine equivalence
`EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ᵃ[ℝ] E`. -/
theorem isFullDimParallelotope_iff_exists_affineEquiv_symmUnitCube {K : Set E} :
    IsFullDimParallelotope K ↔
      ∃ e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ᵃ[ℝ] E,
        e '' symmUnitCube (Module.finrank ℝ E) = K := by
  rw [isFullDimParallelotope_iff_exists_affineEquiv_unitCube]
  refine ⟨fun ⟨e, h⟩ ↦ ⟨(symmUnitCubeAffineEquiv _).symm.trans e, ?_⟩,
    fun ⟨e, h⟩ ↦ ⟨(symmUnitCubeAffineEquiv _).trans e, ?_⟩⟩
  · rw [AffineEquiv.coe_trans, image_comp, image_symmUnitCubeAffineEquiv_symm_symmUnitCube, h]
  · rw [AffineEquiv.coe_trans, image_comp, image_symmUnitCubeAffineEquiv_unitCube, h]

/-- **Affine transitivity across spaces of equal dimension**: any two full-dimensional
parallelotopes `K₁ ⊆ E` and `K₂ ⊆ F` with `Module.finrank ℝ E = Module.finrank ℝ F` are mapped onto
each other by an affine equivalence `E ≃ᵃ[ℝ] F`. -/
theorem IsFullDimParallelotope.exists_affineEquiv_eq_of_finrank_eq {F : Type*} [AddCommGroup F]
    [Module ℝ F] {K₁ : Set E} {K₂ : Set F}
    (hK₁ : IsFullDimParallelotope K₁) (hK₂ : IsFullDimParallelotope K₂)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    ∃ e : E ≃ᵃ[ℝ] F, e '' K₁ = K₂ := by
  obtain ⟨e₁, rfl⟩ := isFullDimParallelotope_iff_exists_affineEquiv_unitCube.mp hK₁
  obtain ⟨e₂, rfl⟩ := isFullDimParallelotope_iff_exists_affineEquiv_unitCube.mp hK₂
  let cE : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).toLinearEquiv.trans
      ((LinearEquiv.funCongrLeft ℝ ℝ (finCongr hdim.symm)).trans
        (EuclideanSpace.equiv (Fin (Module.finrank ℝ F)) ℝ).symm.toLinearEquiv)
  have hcE : (cE.toAffineEquiv : _ → _) '' unitCube (Module.finrank ℝ E) =
      unitCube (Module.finrank ℝ F) := by
    ext y
    simp only [cE, LinearEquiv.coe_toAffineEquiv, LinearEquiv.trans_apply, mem_image,
      mem_unitCube_iff]
    exact ⟨fun ⟨x, hx, h⟩ i ↦ h ▸ hx (Fin.cast hdim.symm i),
      fun hy ↦ ⟨WithLp.toLp 2 (fun j ↦ y (Fin.cast hdim j)),
        fun j ↦ hy (Fin.cast hdim j), by ext i; simp⟩⟩
  refine ⟨e₁.symm.trans (cE.toAffineEquiv.trans e₂), ?_⟩
  have hsymm : (e₁.symm : E → _) '' (e₁ '' unitCube (Module.finrank ℝ E)) =
      unitCube (Module.finrank ℝ E) := by ext x; simp
  rw [AffineEquiv.coe_trans, AffineEquiv.coe_trans, image_comp, image_comp, hsymm, hcE]

/-- **Affine transitivity on parallelotopes**: for any two full-dimensional parallelotopes
`K₁, K₂ ⊆ E`, there exists an affine self-equivalence `e : E ≃ᵃ[ℝ] E` such that `e '' K₁ = K₂`. -/
theorem IsFullDimParallelotope.exists_affineEquiv_eq {K₁ K₂ : Set E}
    (hK₁ : IsFullDimParallelotope K₁) (hK₂ : IsFullDimParallelotope K₂) :
    ∃ e : E ≃ᵃ[ℝ] E, e '' K₁ = K₂ :=
  hK₁.exists_affineEquiv_eq_of_finrank_eq hK₂ rfl

end GeneralModel

/-- **Affine characterization of parallelotopes in `EuclideanSpace ℝ (Fin d)` via `unitCube d`**:
`K` is a full-dimensional parallelotope if and only if `K = e '' unitCube d` for some
`e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)`. -/
theorem isFullDimParallelotope_euclideanSpace_iff {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} :
    IsFullDimParallelotope K ↔
      ∃ e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
        e '' unitCube d = K :=
  ⟨fun hK ↦ (isFullDimParallelotope_unitCube d).exists_affineEquiv_eq hK,
    fun ⟨e, h⟩ ↦ h ▸ (isFullDimParallelotope_unitCube d).image_affineEquiv e⟩

/-- **Affine characterization of parallelotopes in `EuclideanSpace ℝ (Fin d)` via
`symmUnitCube d`**: `K` is a full-dimensional parallelotope if and only if
`K = e '' symmUnitCube d` for some
`e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)`. -/
theorem isFullDimParallelotope_euclideanSpace_symmUnitCube_iff {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} :
    IsFullDimParallelotope K ↔
      ∃ e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
        e '' symmUnitCube d = K :=
  ⟨fun hK ↦ (isFullDimParallelotope_symmUnitCube d).exists_affineEquiv_eq hK,
    fun ⟨e, h⟩ ↦ h ▸ (isFullDimParallelotope_symmUnitCube d).image_affineEquiv e⟩

end ModelCubeCharacterization

/-! ### 4. Permanence, convex-body regularity, central symmetry, and volume -/

section PermanenceAndSymmetry

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Translation preserves `Convex.IsFullDimParallelotope`. -/
theorem IsFullDimParallelotope.vadd {K : Set E} (hK : IsFullDimParallelotope K) (v : E) :
    IsFullDimParallelotope (v +ᵥ K) := by
  obtain ⟨x₀, b, rfl⟩ := isFullDimParallelotope_iff.mp hK
  exact isFullDimParallelotope_iff.mpr ⟨v + x₀, b, vadd_vadd v x₀ _⟩

/-- Translation invariance of `Convex.IsFullDimParallelotope`. -/
theorem isFullDimParallelotope_vadd_iff {v : E} {K : Set E} :
    IsFullDimParallelotope (v +ᵥ K) ↔ IsFullDimParallelotope K :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd (-v), fun h ↦ h.vadd v⟩

/-- Any translate of a full-dimensional parallelotope is a full-dimensional parallelotope. -/
theorem IsFullDimParallelotope.of_isTranslateSet {K L : Set E} (hK : IsFullDimParallelotope K)
    (hKL : IsTranslateSet K L) : IsFullDimParallelotope L := by
  obtain ⟨v, rfl⟩ := isTranslateSet_iff.mp hKL
  exact hK.vadd v

/-- Nonzero scalar dilation preserves `Convex.IsFullDimParallelotope`. -/
theorem IsFullDimParallelotope.smul_of_ne_zero {K : Set E} (hK : IsFullDimParallelotope K)
    {r : ℝ} (hr : r ≠ 0) : IsFullDimParallelotope (r • K) := by
  have himg : ((LinearEquiv.smulOfNeZero ℝ E r hr : E ≃ₗ[ℝ] E) : E → E) '' K = r • K := by
    ext x; simp [mem_smul_set]
  exact himg ▸ hK.image_linearEquiv (LinearEquiv.smulOfNeZero ℝ E r hr)

/-- Nonzero scalar dilation invariance of `Convex.IsFullDimParallelotope`. -/
theorem isFullDimParallelotope_smul_iff_of_ne_zero {K : Set E} {r : ℝ} (hr : r ≠ 0) :
    IsFullDimParallelotope (r • K) ↔ IsFullDimParallelotope K :=
  ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hr] using h.smul_of_ne_zero (inv_ne_zero hr),
    fun h ↦ h.smul_of_ne_zero hr⟩

/-- Negation preserves `Convex.IsFullDimParallelotope`. -/
theorem IsFullDimParallelotope.neg {K : Set E} (hK : IsFullDimParallelotope K) :
    IsFullDimParallelotope (-K) := by
  simpa using hK.smul_of_ne_zero (r := -1) (by norm_num)

/-- Negation invariance of `Convex.IsFullDimParallelotope`. -/
theorem isFullDimParallelotope_neg_iff {K : Set E} :
    IsFullDimParallelotope (-K) ↔ IsFullDimParallelotope K :=
  ⟨fun h ↦ by simpa using h.neg, IsFullDimParallelotope.neg⟩

/-- Positive homothety preserves `Convex.IsFullDimParallelotope`. -/
theorem IsFullDimParallelotope.of_isHomotheticSet {K L : Set E} (hK : IsFullDimParallelotope K)
    (hKL : IsHomotheticSet K L) : IsFullDimParallelotope L := by
  obtain ⟨v, r, hr, rfl⟩ := isHomotheticSet_iff.mp hKL
  exact (hK.smul_of_ne_zero hr.ne').vadd v

/-- The Cartesian product of two full-dimensional parallelotopes is a full-dimensional
parallelotope. -/
theorem IsFullDimParallelotope.prod {F : Type*} [AddCommGroup F] [Module ℝ F]
    {K₁ : Set E} {K₂ : Set F} (hK₁ : IsFullDimParallelotope K₁)
    (hK₂ : IsFullDimParallelotope K₂) :
    IsFullDimParallelotope (K₁ ×ˢ K₂) := by
  obtain ⟨x₁, b₁, rfl⟩ := isFullDimParallelotope_iff_parallelepiped.mp hK₁
  obtain ⟨x₂, b₂, rfl⟩ := isFullDimParallelotope_iff_parallelepiped.mp hK₂
  let b := b₁.prod b₂
  have hprod : _root_.parallelepiped b =
      _root_.parallelepiped b₁ ×ˢ _root_.parallelepiped b₂ := by
    ext ⟨u, v⟩
    simp only [b, mem_prod, ← setOf_repr_mem_Icc_eq_parallelepiped, mem_ofPred_eq,
      Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr, Sum.forall]
  have hvadd : (x₁ +ᵥ _root_.parallelepiped b₁) ×ˢ (x₂ +ᵥ _root_.parallelepiped b₂) =
      (x₁, x₂) +ᵥ _root_.parallelepiped b := by
    rw [hprod]; ext ⟨u, v⟩; simp only [mem_prod, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨⟨p, hp, hp'⟩, ⟨q, hq, hq'⟩⟩ ↦ ⟨(p, q), ⟨hp, hq⟩, Prod.ext hp' hq'⟩,
      fun ⟨⟨p, q⟩, ⟨hp, hq⟩, hpq⟩ ↦
        ⟨⟨p, hp, congrArg Prod.fst hpq⟩, ⟨q, hq, congrArg Prod.snd hpq⟩⟩⟩
  exact hvadd ▸ isFullDimParallelotope_vadd_parallelepiped (x₁, x₂) b

/-- Every full-dimensional parallelotope `K` is centrally symmetric:
`∃ w, w +ᵥ (-K) = K`. -/
theorem IsFullDimParallelotope.exists_vadd_neg_eq {K : Set E} (hK : IsFullDimParallelotope K) :
    ∃ w : E, w +ᵥ (-K) = K := by
  obtain ⟨x₀, b, rfl⟩ := isFullDimParallelotope_iff_zonotope.mp hK
  let s : E := ∑ i : Fin (Module.finrank ℝ E), b i
  refine ⟨(2 : ℝ) • x₀ + s, ?_⟩
  ext y; simp only [mem_vadd_set, mem_neg, vadd_eq_add, two_smul]
  refine ⟨?_, fun ⟨z, hz, h⟩ ↦ ⟨-(x₀ + (s - z)), ?_, by rw [← h]; abel⟩⟩
  · rintro ⟨_, ⟨z, hz, hneg⟩, rfl⟩
    refine ⟨s - z, sub_mem_zonotope_iff.mpr hz, ?_⟩
    calc x₀ + (s - z) = (x₀ + x₀ + s) - (x₀ + z) := by abel
      _ = (x₀ + x₀ + s) + _ := by rw [hneg, sub_neg_eq_add]
  · rw [neg_neg]; exact ⟨s - z, sub_mem_zonotope_iff.mpr hz, rfl⟩

/-- **Central symmetry of parallelotopes**: for every full-dimensional parallelotope `K`, `-K` is a
translate of `K`. -/
theorem IsFullDimParallelotope.isTranslateSet_neg {K : Set E} (hK : IsFullDimParallelotope K) :
    IsTranslateSet K (-K) :=
  let ⟨w, hw⟩ := hK.exists_vadd_neg_eq; (isTranslateSet_iff.mpr ⟨w, hw.symm⟩).symm

/-- **Higher-dimensional separation (`2 ≤ finrank`)**: in dimension at least `2`, no
full-dimensional simplex is a full-dimensional parallelotope. -/
theorem not_isFullDimParallelotope_of_isSimplex {K : Set E} (hdim : 2 ≤ Module.finrank ℝ E)
    (hK : IsSimplex K) : ¬ IsFullDimParallelotope K :=
  fun hP ↦ not_isTranslateSet_neg_of_isSimplex hdim hK hP.isTranslateSet_neg

/-- **Higher-dimensional separation (`2 ≤ finrank`)**: in dimension at least `2`, no
full-dimensional parallelotope is a full-dimensional simplex. -/
theorem not_isSimplex_of_isFullDimParallelotope {K : Set E} (hdim : 2 ≤ Module.finrank ℝ E)
    (hK : IsFullDimParallelotope K) : ¬ IsSimplex K :=
  fun hS ↦ not_isFullDimParallelotope_of_isSimplex hdim hS hK

end PermanenceAndSymmetry

section NormedParallelotope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real normed space, every full-dimensional parallelotope is a full-dimensional convex body.
-/
theorem IsFullDimParallelotope.isConvexBody {K : Set E} (hK : IsFullDimParallelotope K) :
    IsConvexBody K := by
  obtain ⟨e, rfl⟩ := isFullDimParallelotope_iff_exists_affineEquiv_unitCube.mp hK
  exact (isConvexBody_unitCube (Module.finrank ℝ E)).image_affineEquiv e

/-- In a real normed space, every full-dimensional parallelotope is compact. -/
theorem IsFullDimParallelotope.isCompact {K : Set E} (hK : IsFullDimParallelotope K) :
    IsCompact K :=
  hK.isConvexBody.isCompact

/-- In a real normed space, every full-dimensional parallelotope is closed. -/
theorem IsFullDimParallelotope.isClosed {K : Set E} (hK : IsFullDimParallelotope K) :
    IsClosed K :=
  hK.isConvexBody.isClosed

/-- In a real normed space, every full-dimensional parallelotope is bounded. -/
theorem IsFullDimParallelotope.isBounded {K : Set E} (hK : IsFullDimParallelotope K) :
    Bornology.IsBounded K :=
  hK.isConvexBody.isBounded

/-- In a real normed space, every full-dimensional parallelotope has nonempty interior. -/
theorem IsFullDimParallelotope.nonempty_interior {K : Set E} (hK : IsFullDimParallelotope K) :
    (interior K).Nonempty :=
  hK.isConvexBody.nonempty_interior

end NormedParallelotope

section InnerProductVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In a finite-dimensional real inner product space, the real Lebesgue volume of a translated
`Fin n`-indexed basis parallelepiped `x₀ +ᵥ _root_.parallelepiped b` equals `|u.toBasis.det b|`
with respect to any `Fin n`-indexed orthonormal basis `u`. -/
theorem volumeReal_vadd_parallelepiped_eq_abs_det {n : ℕ} (x₀ : E)
    (u : OrthonormalBasis (Fin n) ℝ E) (b : Module.Basis (Fin n) ℝ E) :
    volume.real (x₀ +ᵥ _root_.parallelepiped b) = |u.toBasis.det b| := by
  rw [Measure.real, measure_vadd, ← u.addHaar_eq_volume, Measure.addHaar_parallelepiped,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- In a finite-dimensional real inner product space, the real Lebesgue volume of any translated
orthonormal-basis parallelepiped `x₀ +ᵥ _root_.parallelepiped u` equals `1`. -/
theorem volumeReal_vadd_parallelepiped_orthonormalBasis {ι : Type*} [Fintype ι] (x₀ : E)
    (u : OrthonormalBasis ι ℝ E) :
    volume.real (x₀ +ᵥ _root_.parallelepiped u) = 1 := by
  rw [Measure.real, measure_vadd, u.volume_parallelepiped, ENNReal.toReal_one]

/-- Every full-dimensional parallelotope attains the Brunn–Minkowski lower bound on its difference
body with equality: `volume.real (K - K) = 2 ^ Module.finrank ℝ E * volume.real K`. -/
theorem IsFullDimParallelotope.volumeReal_sub_self {K : Set E} (hK : IsFullDimParallelotope K) :
    volume.real (K - K) = 2 ^ Module.finrank ℝ E * volume.real K :=
  volumeReal_sub_self_eq_two_pow_mul_of_centrally_symmetric hK.convex hK.exists_vadd_neg_eq

end InnerProductVolume

/-! ### 5. Dimension-$\le 1$ collapse vs. dimension-$\ge 2$ separation from simplices -/

section LowDimSimplexCollapse

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

private lemma eq_singleton_zero_of_nonempty {α : Type*} [Zero α] [Subsingleton α]
    {K : Set α} (hK : K.Nonempty) : K = {0} :=
  Set.eq_singleton_iff_unique_mem.mpr
    ⟨let ⟨x, hx⟩ := hK; Subsingleton.elim x 0 ▸ hx, fun x _ ↦ Subsingleton.elim x 0⟩

private lemma vadd_segment_zero {α : Type*} [AddCommGroup α] [Module ℝ α] (a v : α) :
    a +ᵥ segment ℝ 0 v = segment ℝ a (a + v) := by
  ext y; simp only [mem_vadd_set, segment_eq_image, mem_image, vadd_eq_add]
  refine ⟨?_, fun ⟨t, ht, h⟩ ↦ ⟨t • v, ⟨t, ht, by simp⟩,
    by rw [← h, sub_smul, one_smul, smul_add]; abel⟩⟩
  rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  exact ⟨t, ht, by simp only [smul_zero, zero_add]; rw [sub_smul, one_smul, smul_add]; abel⟩

/-- When `Module.finrank ℝ E ≤ 1`, every full-dimensional simplex in `E` is a full-dimensional
parallelotope. -/
theorem isFullDimParallelotope_of_isSimplex {K : Set E} (hdim : Module.finrank ℝ E ≤ 1)
    (hK : IsSimplex K) : IsFullDimParallelotope K := by
  obtain ⟨s, rfl⟩ := isSimplex_iff_of_finiteDimensional.mp hK
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdim with h0 | h1
  · -- Case 1: `finrank ℝ E = 0` (`E` is a subsingleton, so both sets equal `{0}`).
    have : Subsingleton E := Module.finrank_zero_iff.mp h0
    have hs : s.closedSimplex = {0} := eq_singleton_zero_of_nonempty s.closedSimplex_nonempty
    have hp : (0 : E) +ᵥ _root_.parallelepiped (Module.finBasis ℝ E) = {0} :=
      eq_singleton_zero_of_nonempty
        (isFullDimParallelotope_vadd_parallelepiped 0 (Module.finBasis ℝ E)).nonempty
    exact (hs.trans hp.symm) ▸
      isFullDimParallelotope_vadd_parallelepiped 0 (Module.finBasis ℝ E)
  · -- Case 2: `finrank ℝ E = 1` (the `1`-simplex `[p 0, p 1]` is `p 0 +ᵥ [0, p 1 - p 0]`).
    have hrank1 : 1 + 1 = Module.finrank ℝ E + 1 := congrArg (· + 1) h1.symm
    let p : Fin 2 → E := s.points ∘ Fin.cast hrank1
    have hp_indep : AffineIndependent ℝ p :=
      s.independent.comp_embedding (finCongr hrank1).toEmbedding
    have hv_ne : p 1 - p 0 ≠ 0 := fun hsub ↦
      (by decide : (1 : Fin 2) ≠ 0) (hp_indep.injective (sub_eq_zero.mp hsub))
    let b₁ : Module.Basis (Fin 1) ℝ E :=
      basisOfLinearIndependentOfCardEqFinrank
        ((linearIndependent_unique_iff (v := fun _ : Fin 1 ↦ p 1 - p 0)).mpr hv_ne)
        (by simp [h1])
    have hb₁ : b₁ 0 = p 1 - p 0 := by simp [b₁]
    have hrange : Set.range s.points = {p 0, p 1} := by
      ext x; simp only [Set.mem_range, mem_insert_iff, mem_singleton_iff]; refine ⟨?_, ?_⟩
      · rintro ⟨i, rfl⟩
        rcases (by have := i.isLt; omega : i.val = 0 ∨ i.val = 1) with hi0 | hi1
        · exact Or.inl (congrArg s.points (Fin.ext (by simpa using hi0)))
        · exact Or.inr (congrArg s.points (Fin.ext (by simpa using hi1)))
      · rintro (rfl | rfl)
        · exact ⟨Fin.cast hrank1 0, rfl⟩
        · exact ⟨Fin.cast hrank1 1, rfl⟩
    have hseg : s.closedSimplex = p 0 +ᵥ _root_.parallelepiped b₁ := by
      rw [Affine.Simplex.closedSimplex_def, hrange, convexHull_pair,
        ← zonotope_univ_eq_parallelepiped, show (Finset.univ : Finset (Fin 1)) = {0} from rfl,
        zonotope_singleton, hb₁, vadd_segment_zero, add_sub_cancel]
    exact hseg ▸ isFullDimParallelotope_vadd_parallelepiped (p 0) b₁

/-- When `Module.finrank ℝ E ≤ 1`, every full-dimensional parallelotope in `E` is a
full-dimensional simplex. -/
theorem isSimplex_of_isFullDimParallelotope {K : Set E} (hdim : Module.finrank ℝ E ≤ 1)
    (hK : IsFullDimParallelotope K) : IsSimplex K := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdim with h0 | h1
  · -- Case 1: `finrank ℝ E = 0` (`E` is a subsingleton, so both sets equal `{0}`).
    have : Subsingleton E := Module.finrank_zero_iff.mp h0
    have hK0 : K = {0} := eq_singleton_zero_of_nonempty hK.nonempty
    have hrank0 : Module.finrank ℝ E + 1 = 0 + 1 := congrArg (· + 1) h0
    let p₀ : Fin 1 → E := fun _ ↦ 0
    let s : Affine.Simplex ℝ E (Module.finrank ℝ E) :=
      ⟨p₀ ∘ Fin.cast hrank0,
        (affineIndependent_of_subsingleton ℝ p₀).comp_embedding (finCongr hrank0).toEmbedding⟩
    exact isSimplex_iff_of_finiteDimensional.mpr
      ⟨s, hK0.trans (eq_singleton_zero_of_nonempty s.closedSimplex_nonempty).symm⟩
  · -- Case 2: `finrank ℝ E = 1` (`x₀ +ᵥ [0, b i₀]` equals `conv {x₀, x₀ + b i₀}`).
    obtain ⟨x₀, b, rfl⟩ := isFullDimParallelotope_iff_zonotope.mp hK
    let i₀ : Fin (Module.finrank ℝ E) := Fin.cast h1.symm 0
    have huniv : (Finset.univ : Finset (Fin (Module.finrank ℝ E))) = {i₀} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Fin.ext; have hj := j.isLt; simp [i₀] at hj ⊢; omega
    let p₀ : Fin (1 + 1) → E := fun k ↦ if k.val = 0 then x₀ else x₀ + b i₀
    have hp₀_lin : LinearIndependent ℝ (fun k : Fin 1 ↦ p₀ k.succ - p₀ 0) := by
      rw [show (fun k : Fin 1 ↦ p₀ k.succ - p₀ 0) = fun _ ↦ b i₀ by ext k; simp [p₀]]
      exact linearIndependent_unique_iff.mpr (b.ne_zero i₀)
    have hrank1 : Module.finrank ℝ E + 1 = 1 + 1 := congrArg (· + 1) h1
    let p : Fin (Module.finrank ℝ E + 1) → E := p₀ ∘ Fin.cast hrank1
    refine isSimplex_iff_of_finiteDimensional.mpr
      ⟨⟨p, ((affineIndependent_iff_linearIndependent_sub_zero p₀).mpr
        hp₀_lin).comp_embedding (finCongr hrank1).toEmbedding⟩, ?_⟩
    have hrange : Set.range p = {x₀, x₀ + b i₀} := by
      ext y; simp only [p, p₀, Set.mem_range, mem_insert_iff, mem_singleton_iff]; refine ⟨?_, ?_⟩
      · rintro ⟨k, rfl⟩; dsimp; split_ifs <;> simp
      · rintro (rfl | rfl)
        · exact ⟨Fin.cast hrank1.symm 0, by simp⟩
        · exact ⟨Fin.cast hrank1.symm 1, by simp⟩
    rw [huniv, zonotope_singleton, Affine.Simplex.closedSimplex_def, hrange, convexHull_pair,
      vadd_segment_zero]

/-- **Low-dimensional collapse (`finrank ≤ 1`)**: when `Module.finrank ℝ E ≤ 1`, a subset `K ⊆ E`
is a full-dimensional simplex if and only if it is a full-dimensional parallelotope. -/
theorem isSimplex_iff_isFullDimParallelotope_of_finrank_le_one {K : Set E}
    (hdim : Module.finrank ℝ E ≤ 1) :
    IsSimplex K ↔ IsFullDimParallelotope K :=
  ⟨isFullDimParallelotope_of_isSimplex hdim, isSimplex_of_isFullDimParallelotope hdim⟩

/-- **One-dimensional equivalence (`finrank = 1`)**: when `Module.finrank ℝ E = 1`, a subset `K ⊆ E`
is a full-dimensional simplex if and only if it is a full-dimensional parallelotope. -/
theorem isSimplex_iff_isFullDimParallelotope_of_finrank_eq_one {K : Set E}
    (hdim : Module.finrank ℝ E = 1) :
    IsSimplex K ↔ IsFullDimParallelotope K :=
  isSimplex_iff_isFullDimParallelotope_of_finrank_le_one hdim.le

end LowDimSimplexCollapse

section ConcreteSimplexDichotomy

/-- Every nontrivial closed interval `[a, b] ⊆ ℝ` (`a < b`) is a full-dimensional parallelotope in
`ℝ`. -/
theorem isFullDimParallelotope_Icc {a b : ℝ} (hab : a < b) :
    IsFullDimParallelotope (Set.Icc a b) :=
  isFullDimParallelotope_of_isSimplex (by simp) (isSimplex_Icc hab)

/-- For `2 ≤ d`, the standard Euclidean `d`-simplex `(stdEuclideanSimplex d).closedSimplex` is not a
full-dimensional parallelotope in `EuclideanSpace ℝ (Fin d)`. -/
theorem not_isFullDimParallelotope_stdEuclideanSimplex {d : ℕ} (hd : 2 ≤ d) :
    ¬ IsFullDimParallelotope (Affine.Simplex.stdEuclideanSimplex d).closedSimplex :=
  not_isFullDimParallelotope_of_isSimplex (by simpa using hd) (isSimplex_stdEuclideanSimplex d)

/-- For `2 ≤ d`, `TauCeti.fullSimplex d` is not a full-dimensional parallelotope in
`EuclideanSpace ℝ (Fin d)`. -/
theorem not_isFullDimParallelotope_fullSimplex {d : ℕ} (hd : 2 ≤ d) :
    ¬ IsFullDimParallelotope (TauCeti.fullSimplex d) :=
  not_isFullDimParallelotope_of_isSimplex (by simpa using hd)
    (Affine.Simplex.stdEuclideanSimplex_closedSimplex d ▸ isSimplex_stdEuclideanSimplex d)

/-- For `2 ≤ d`, the standard unit cube `unitCube d` is not a full-dimensional simplex in
`EuclideanSpace ℝ (Fin d)`. -/
theorem not_isSimplex_unitCube {d : ℕ} (hd : 2 ≤ d) : ¬ IsSimplex (unitCube d) :=
  not_isSimplex_of_isFullDimParallelotope (by simpa using hd)
    (isFullDimParallelotope_unitCube d)

/-- For `2 ≤ d`, the symmetric unit cube `symmUnitCube d` is not a full-dimensional simplex in
`EuclideanSpace ℝ (Fin d)`. -/
theorem not_isSimplex_symmUnitCube {d : ℕ} (hd : 2 ≤ d) : ¬ IsSimplex (symmUnitCube d) :=
  not_isSimplex_of_isFullDimParallelotope (by simpa using hd)
    (isFullDimParallelotope_symmUnitCube d)

/-- Across all dimensions `d : ℕ`, `(stdEuclideanSimplex d).closedSimplex` is a full-dimensional
parallelotope if and only if `d ≤ 1`. -/
theorem isFullDimParallelotope_stdEuclideanSimplex_iff {d : ℕ} :
    IsFullDimParallelotope (Affine.Simplex.stdEuclideanSimplex d).closedSimplex ↔ d ≤ 1 :=
  ⟨fun h ↦ not_lt.mp fun hlt ↦ not_isFullDimParallelotope_stdEuclideanSimplex hlt h,
    fun hd ↦
      isFullDimParallelotope_of_isSimplex (by simpa using hd) (isSimplex_stdEuclideanSimplex d)⟩

/-- Across all dimensions `d : ℕ`, `unitCube d` is a full-dimensional simplex if and only if
`d ≤ 1`. -/
theorem isSimplex_unitCube_iff {d : ℕ} : IsSimplex (unitCube d) ↔ d ≤ 1 :=
  ⟨fun h ↦ not_lt.mp fun hlt ↦ not_isSimplex_unitCube hlt h,
    fun hd ↦
      isSimplex_of_isFullDimParallelotope (by simpa using hd) (isFullDimParallelotope_unitCube d)⟩

/-- Across all dimensions `d : ℕ`, `symmUnitCube d` is a full-dimensional simplex if and only if
`d ≤ 1`. -/
theorem isSimplex_symmUnitCube_iff {d : ℕ} : IsSimplex (symmUnitCube d) ↔ d ≤ 1 :=
  ⟨fun h ↦ not_lt.mp fun hlt ↦ not_isSimplex_symmUnitCube hlt h,
    fun hd ↦ isSimplex_of_isFullDimParallelotope (by simpa using hd)
      (isFullDimParallelotope_symmUnitCube d)⟩

end ConcreteSimplexDichotomy

end Convex

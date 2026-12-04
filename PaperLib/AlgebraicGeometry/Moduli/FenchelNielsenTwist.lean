module

public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure

import Mathlib.MeasureTheory.Measure.Prod

/-!
# Fenchel--Nielsen Coordinates, Wolpert Symplectic Phase Space, and Twist Shears

Symplectic, coordinate, and twist-periodicity foundations for Fenchel--Nielsen Teichmüller cells
under standard Lean axioms (`namespace PaperLib.Teichmuller`):

1. **Stable moduli complex dimension and Wolpert Darboux phase space**:
   `PaperLib.Teichmuller.moduliComplexDim`, `PaperLib.Teichmuller.moduliComplexDim_coe_int`,
   `PaperLib.Teichmuller.WolpertDarbouxSpace`, `PaperLib.Teichmuller.wolpertForm`,
   `PaperLib.Teichmuller.isSymplectic_wolpertForm`, and
   `PaperLib.Teichmuller.liouvilleMeasure_wolpertForm`.
2. **Open Fenchel--Nielsen cell and Wolpert Liouville volume dichotomy**:
   `PaperLib.Teichmuller.fenchelNielsenCell`, `PaperLib.Teichmuller.FenchelNielsenSpace`,
   `PaperLib.Teichmuller.fenchelNielsenMeasure`,
   `PaperLib.Teichmuller.fenchelNielsenMeasure_ne_zero`,
   `PaperLib.Teichmuller.fenchelNielsenMeasure_zero_univ`, and
   `PaperLib.Teichmuller.fenchelNielsenMeasure_univ_eq_top_of_pos`.
3. **Wolpert twist-length duality, Dehn-twist shears, and primitive twist periodicity**:
   `PaperLib.Teichmuller.stdSymplecticForm_twistDirection_right`,
   `PaperLib.Teichmuller.fenchelNielsenTwistShear`,
   `PaperLib.Teichmuller.stdSymplecticForm_fenchelNielsenTwistShear`,
   `PaperLib.Teichmuller.fenchelNielsenTwistAction`,
   `PaperLib.Teichmuller.HasPrimitiveTwistPeriod`,
   `PaperLib.Teichmuller.hasPrimitiveTwistPeriod_fenchelNielsenTwistAction`, and
   `PaperLib.Teichmuller.eq_one_or_neg_one_of_primitiveTwistPeriod_rescale`.
4. **Wolpert Darboux complex structure and Kähler compatibility**:
   `PaperLib.Teichmuller.wolpertComplexStruct`,
   `PaperLib.Teichmuller.wolpertComplexStruct_eq_product`,
   `PaperLib.Teichmuller.wolpertComplexStruct_apply_apply`,
   `PaperLib.Teichmuller.norm_wolpertComplexStruct`,
   `PaperLib.Teichmuller.stdSymplecticForm_wolpertComplexStruct_invariant`,
   `PaperLib.Teichmuller.stdSymplecticForm_wolpertComplexStruct_right`, and
   `PaperLib.Teichmuller.stdSymplecticForm_wolpertComplexStruct_self`.

## Main definitions

* `PaperLib.Teichmuller.moduliComplexDim`, `PaperLib.Teichmuller.WolpertDarbouxSpace`,
  `PaperLib.Teichmuller.wolpertForm`, `PaperLib.Teichmuller.fenchelNielsenTwistShear`
* `PaperLib.Teichmuller.fenchelNielsenCell`, `PaperLib.Teichmuller.FenchelNielsenSpace`,
  `PaperLib.Teichmuller.fenchelNielsenMeasure`
* `PaperLib.Teichmuller.fenchelNielsenTwistAction`, `PaperLib.Teichmuller.HasPrimitiveTwistPeriod`,
  `PaperLib.Teichmuller.wolpertComplexStruct`

## Main results

* `PaperLib.Teichmuller.moduliComplexDim_coe_int`,
  `PaperLib.Teichmuller.isSymplectic_wolpertForm`,
  `PaperLib.Teichmuller.liouvilleMeasure_wolpertForm`
* `PaperLib.Teichmuller.fenchelNielsenMeasure_ne_zero`,
  `PaperLib.Teichmuller.fenchelNielsenMeasure_zero_univ`,
  `PaperLib.Teichmuller.fenchelNielsenMeasure_univ_eq_top_of_pos`
* `PaperLib.Teichmuller.stdSymplecticForm_twistDirection_right`,
  `PaperLib.Teichmuller.stdSymplecticForm_fenchelNielsenTwistShear`,
  `PaperLib.Teichmuller.hasPrimitiveTwistPeriod_fenchelNielsenTwistAction`,
  `PaperLib.Teichmuller.eq_one_or_neg_one_of_primitiveTwistPeriod_rescale`
* `PaperLib.Teichmuller.wolpertComplexStruct_eq_product`,
  `PaperLib.Teichmuller.wolpertComplexStruct_apply_apply`,
  `PaperLib.Teichmuller.norm_wolpertComplexStruct`,
  `PaperLib.Teichmuller.stdSymplecticForm_wolpertComplexStruct_invariant`,
  `PaperLib.Teichmuller.stdSymplecticForm_wolpertComplexStruct_right`,
  `PaperLib.Teichmuller.stdSymplecticForm_wolpertComplexStruct_self`

## References

* Scott A. Wolpert, *The Fenchel-Nielsen Deformation*, Annals of Mathematics 115 (1982), no. 3,
  501–528 (`doi:10.2307/2007011`).
* Scott A. Wolpert, *On the Symplectic Geometry of Deformations of a Hyperbolic Surface*, Annals of
  Mathematics 117 (1983), no. 2, 207–234 (`doi:10.2307/2007075`).
* Scott A. Wolpert, *On the Weil-Petersson Geometry of the Moduli Space of Curves*, American
  Journal of Mathematics 107 (1985), no. 4, 969–997 (`doi:10.2307/2374363`).
* Yoichi Imayoshi and Masahiko Taniguchi, *An Introduction to Teichmüller Spaces*, Springer, 1992
  (`doi:10.1007/978-4-431-68174-8`).
* Benson Farb and Dan Margalit, *A Primer on Mapping Class Groups*, Princeton University Press,
  2011 (`doi:10.1515/9781400839049`).
-/

public section

noncomputable section

open MeasureTheory Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Pointwise Real

namespace PaperLib.Teichmuller

/-! ### 1. Stable Complex Moduli Dimension and Wolpert Darboux Phase Space -/

/-- Complex dimension `max(3g + n - 3, 0)` of the Fenchel--Nielsen Teichmüller cell of
`n`-bordered genus-`g` hyperbolic surfaces in the Deligne--Mumford stable range
`2 < 2 * g + n`. -/
@[expose] def moduliComplexDim (g n : ℕ) : ℕ :=
  3 * g + n - 3

/-- Definitional equality for `PaperLib.Teichmuller.moduliComplexDim`. -/
theorem moduliComplexDim_def (g n : ℕ) : moduliComplexDim g n = 3 * g + n - 3 := by rfl

/-- Three-punctured sphere moduli have complex dimension `moduliComplexDim 0 3 = 0`. -/
@[simp, grind =]
theorem moduliComplexDim_zero_three : moduliComplexDim 0 3 = 0 := rfl

/-- One-punctured torus moduli have complex dimension `moduliComplexDim 1 1 = 1`. -/
@[simp, grind =]
theorem moduliComplexDim_one_one : moduliComplexDim 1 1 = 1 := rfl

/-- Closed genus-`2` moduli space has complex dimension `moduliComplexDim 2 0 = 3`. -/
@[simp, grind =]
theorem moduliComplexDim_two_zero : moduliComplexDim 2 0 = 3 := rfl

private lemma three_le_three_mul_add_of_stable {g n : ℕ} (hst : 2 < 2 * g + n) :
    3 ≤ 3 * g + n := by
  omega

/-- Exact integer formula `(moduliComplexDim g n : ℤ) = 3 * g + n - 3` in the hyperbolic stable
range `2 < 2 * g + n`. -/
theorem moduliComplexDim_coe_int {g n : ℕ} (hst : 2 < 2 * g + n) :
    (moduliComplexDim g n : ℤ) = 3 * (g : ℤ) + (n : ℤ) - 3 := by
  have hle := three_le_three_mul_add_of_stable hst
  rw [moduliComplexDim_def]
  omega

/-- The `2d`-dimensional real Euclidean Darboux phase space `ℝ^d × ℝ^d` of Fenchel--Nielsen
length-twist coordinates `(ℓ, τ)`. -/
abbrev WolpertDarbouxSpace (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

/-- Real vector-space dimension `finrank ℝ (WolpertDarbouxSpace d) = 2 * d`. -/
theorem fact_finrank_wolpertDarbouxSpace (d : ℕ) :
    Fact (Module.finrank ℝ (WolpertDarbouxSpace d) = 2 * d) :=
  ⟨by simpa using (TauCeti.fact_finrank_euclideanSpace_prod (ι := Fin d)).out⟩

local instance instFactFinrankWolpertDarbouxSpace (d : ℕ) :
    Fact (Module.finrank ℝ (WolpertDarbouxSpace d) = 2 * d) :=
  fact_finrank_wolpertDarbouxSpace d

/-- Wolpert's canonical constant smooth symplectic two-form `∑_{i=1}^d dℓ_i ∧ dτ_i` on
`WolpertDarbouxSpace d`. -/
def wolpertForm (d : ℕ) :
    TauCeti.SmoothTwoForm 𝓘(ℝ, WolpertDarbouxSpace d) (WolpertDarbouxSpace d) :=
  (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin d))).constSmooth

/-- Definitional equality for `PaperLib.Teichmuller.wolpertForm`. -/
theorem wolpertForm_def (d : ℕ) :
    wolpertForm d = (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin d))).constSmooth := by
  rfl

/-- `wolpertForm d` is a closed, fiberwise nondegenerate symplectic form on
`WolpertDarbouxSpace d`. -/
theorem isSymplectic_wolpertForm (d : ℕ) : (wolpertForm d).IsSymplectic :=
  (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin d))).isSymplectic_constSmooth

/-- The symplectic Liouville measure `|(wolpertForm d)^d / d!|` coincides with Lebesgue `volume`
on `WolpertDarbouxSpace d`. -/
@[simp]
theorem liouvilleMeasure_wolpertForm (d : ℕ) :
    (wolpertForm d).liouvilleMeasure d = (volume : Measure (WolpertDarbouxSpace d)) := by
  simpa [wolpertForm_def] using
    (TauCeti.SymplecticForm.liouvilleMeasure_constSmooth_stdSymplecticForm (ι := Fin d))

/-! ### 2. Wolpert Twist-Length Duality and Fenchel--Nielsen Twist Shears -/

/-- **Wolpert twist-length duality**: pairing `TauCeti.stdSymplecticForm` on the right with the
`i`-th unit twist tangent vector `(0, e_i)` extracts the `i`-th length variation `v.1 i`. -/
@[grind =]
theorem stdSymplecticForm_twistDirection_right (d : ℕ) (i : Fin d) (v : WolpertDarbouxSpace d) :
    TauCeti.stdSymplecticForm v (0, (EuclideanSpace.basisFun (Fin d) ℝ) i) = v.1 i := by
  rw [TauCeti.stdSymplecticForm_apply]
  dsimp only
  rw [inner_zero_right, sub_zero, real_inner_comm, EuclideanSpace.basisFun_inner]

/-- Continuous linear Fenchel--Nielsen Dehn-twist shear `S_{i,t}(δℓ, δτ) = (δℓ, δτ + t δℓ_i e_i)`
on `WolpertDarbouxSpace d`. -/
def fenchelNielsenTwistShear (d : ℕ) (i : Fin d) (t : ℝ) :
    WolpertDarbouxSpace d ≃L[ℝ] WolpertDarbouxSpace d where
  toLinearEquiv :=
    { toFun := fun v ↦ (v.1, v.2 + (t * v.1 i) • (EuclideanSpace.basisFun (Fin d) ℝ) i)
      invFun := fun v ↦ (v.1, v.2 - (t * v.1 i) • (EuclideanSpace.basisFun (Fin d) ℝ) i)
      map_add' := fun u v ↦ by
        ext j
        · rfl
        · simp only [Prod.snd_add, Prod.fst_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
      map_smul' := fun c v ↦ by
        ext j
        · rfl
        · simp only [Prod.smul_snd, Prod.smul_fst, RingHom.id_apply, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul]
          ring
      left_inv := fun v ↦ by ext j <;> simp
      right_inv := fun v ↦ by ext j <;> simp }
  continuous_toFun := by
    refine Continuous.prodMk continuous_fst (continuous_snd.add ?_)
    exact (continuous_const.mul ((PiLp.continuous_apply 2 _ i).comp continuous_fst)).smul
      continuous_const
  continuous_invFun := by
    refine Continuous.prodMk continuous_fst (continuous_snd.sub ?_)
    exact (continuous_const.mul ((PiLp.continuous_apply 2 _ i).comp continuous_fst)).smul
      continuous_const

/-- Pointwise evaluation of `PaperLib.Teichmuller.fenchelNielsenTwistShear`. -/
@[simp, grind =]
theorem fenchelNielsenTwistShear_apply (d : ℕ) (i : Fin d) (t : ℝ) (v : WolpertDarbouxSpace d) :
    fenchelNielsenTwistShear d i t v =
      (v.1, v.2 + (t * v.1 i) • (EuclideanSpace.basisFun (Fin d) ℝ) i) := by rfl

/-- Pointwise inverse evaluation of `PaperLib.Teichmuller.fenchelNielsenTwistShear`. -/
@[simp, grind =]
theorem fenchelNielsenTwistShear_symm_apply (d : ℕ) (i : Fin d) (t : ℝ)
    (v : WolpertDarbouxSpace d) :
    (fenchelNielsenTwistShear d i t).symm v =
      (v.1, v.2 - (t * v.1 i) • (EuclideanSpace.basisFun (Fin d) ℝ) i) := by rfl

/-- **Wolpert twist-shear symplecticity**: every linear Fenchel--Nielsen twist shear
`fenchelNielsenTwistShear d i t` preserves `TauCeti.stdSymplecticForm`. -/
theorem stdSymplecticForm_fenchelNielsenTwistShear (d : ℕ) (i : Fin d) (t : ℝ)
    (u v : WolpertDarbouxSpace d) :
    TauCeti.stdSymplecticForm (fenchelNielsenTwistShear d i t u)
      (fenchelNielsenTwistShear d i t v) = TauCeti.stdSymplecticForm u v := by
  rw [fenchelNielsenTwistShear_apply, fenchelNielsenTwistShear_apply,
    TauCeti.stdSymplecticForm_apply, TauCeti.stdSymplecticForm_apply,
    inner_add_right, inner_add_left, inner_smul_right, inner_smul_left,
    EuclideanSpace.basisFun_inner, real_inner_comm ((EuclideanSpace.basisFun (Fin d) ℝ) i),
    EuclideanSpace.basisFun_inner]
  simp only [RCLike.conj_to_real]
  ring

/-! ### 3. Open Fenchel--Nielsen Cell and Wolpert Liouville Measure -/

/-- The open Fenchel--Nielsen positive-length cone `{ (ℓ, τ) ∈ ℝ^d × ℝ^d | ∀ i, 0 < ℓ_i }`. -/
@[expose] def fenchelNielsenCell (d : ℕ) : Set (WolpertDarbouxSpace d) :=
  {p | ∀ i : Fin d, 0 < p.1 i}

/-- Definitional equality for `PaperLib.Teichmuller.fenchelNielsenCell`. -/
theorem fenchelNielsenCell_def (d : ℕ) :
    fenchelNielsenCell d = {p | ∀ i : Fin d, 0 < p.1 i} := by rfl

/-- Membership characterization for `PaperLib.Teichmuller.fenchelNielsenCell`. -/
@[grind =]
theorem mem_fenchelNielsenCell_iff {d : ℕ} {p : WolpertDarbouxSpace d} :
    p ∈ fenchelNielsenCell d ↔ ∀ i : Fin d, 0 < p.1 i := by rfl

/-- `fenchelNielsenCell d` is an open subset of `WolpertDarbouxSpace d`. -/
theorem isOpen_fenchelNielsenCell (d : ℕ) : IsOpen (fenchelNielsenCell d) := by
  have heq : fenchelNielsenCell d = ⋂ i : Fin d, {p : WolpertDarbouxSpace d | 0 < p.1 i} := by
    ext p; simp [fenchelNielsenCell_def]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ i).comp continuous_fst)

/-- `fenchelNielsenCell d` is measurable in `WolpertDarbouxSpace d`. -/
theorem measurableSet_fenchelNielsenCell (d : ℕ) : MeasurableSet (fenchelNielsenCell d) :=
  (isOpen_fenchelNielsenCell d).measurableSet

/-- `fenchelNielsenCell d` is nonempty for every `d : ℕ`, witnessed by `ℓ_i = 1, τ_i = 0`. -/
theorem nonempty_fenchelNielsenCell (d : ℕ) : (fenchelNielsenCell d).Nonempty :=
  ⟨((EuclideanSpace.equiv (Fin d) ℝ).symm (fun _ ↦ 1), 0), fun _ ↦ zero_lt_one⟩

/-- At `d = 0`, `fenchelNielsenCell 0` is the entire one-point space `Set.univ`. -/
@[simp, grind =]
theorem fenchelNielsenCell_zero : fenchelNielsenCell 0 = Set.univ := by
  ext p; simp [fenchelNielsenCell_def]

/-- The Fenchel--Nielsen coordinate carrier `ℝ_{>0}^d × ℝ^d` of complex dimension `d`. -/
abbrev FenchelNielsenSpace (d : ℕ) : Type :=
  ↥(fenchelNielsenCell d)

/-- `FenchelNielsenSpace d` is nonempty for every `d : ℕ`. -/
instance instNonemptyFenchelNielsenSpace (d : ℕ) : Nonempty (FenchelNielsenSpace d) :=
  (nonempty_fenchelNielsenCell d).to_subtype

/-- At `d = 0`, `FenchelNielsenSpace 0` has a unique inhabitant. -/
instance instUniqueFenchelNielsenSpaceZero : Unique (FenchelNielsenSpace 0) where
  default := ⟨0, by rw [mem_fenchelNielsenCell_iff]; exact fun i ↦ i.elim0⟩
  uniq x := Subtype.ext (Subsingleton.elim x.1 0)

/-- The canonical Wolpert Liouville measure on `FenchelNielsenSpace d`, induced via subspace
pullback of `(wolpertForm d).liouvilleMeasure d`. -/
def fenchelNielsenMeasure (d : ℕ) : Measure (FenchelNielsenSpace d) :=
  Measure.comap Subtype.val ((wolpertForm d).liouvilleMeasure d)

/-- Definitional equality for `PaperLib.Teichmuller.fenchelNielsenMeasure`. -/
theorem fenchelNielsenMeasure_def (d : ℕ) :
    fenchelNielsenMeasure d =
      Measure.comap Subtype.val ((wolpertForm d).liouvilleMeasure d) := by rfl

/-- Evaluation of `fenchelNielsenMeasure d` on a measurable subset `s ⊆ FenchelNielsenSpace d`
equals the Lebesgue volume of `Subtype.val '' s` in `WolpertDarbouxSpace d`. -/
theorem fenchelNielsenMeasure_apply {d : ℕ} {s : Set (FenchelNielsenSpace d)}
    (_hs : MeasurableSet s) :
    fenchelNielsenMeasure d s = volume (Subtype.val '' s) := by
  rw [fenchelNielsenMeasure_def, liouvilleMeasure_wolpertForm]
  exact (MeasurableEmbedding.subtype_coe (measurableSet_fenchelNielsenCell d)).comap_apply volume s

/-- Evaluation of `fenchelNielsenMeasure d` on `Set.univ` equals `volume (fenchelNielsenCell d)`. -/
@[simp, grind =]
theorem fenchelNielsenMeasure_univ (d : ℕ) :
    fenchelNielsenMeasure d Set.univ = volume (fenchelNielsenCell d) := by
  rw [fenchelNielsenMeasure_apply MeasurableSet.univ, Subtype.coe_image_univ]

/-- For every `d : ℕ`, `fenchelNielsenMeasure d` is nonzero. -/
theorem fenchelNielsenMeasure_ne_zero (d : ℕ) : fenchelNielsenMeasure d ≠ 0 := by
  intro hzero
  have huniv : fenchelNielsenMeasure d Set.univ = 0 := by simp [hzero]
  rw [fenchelNielsenMeasure_univ] at huniv
  exact (isOpen_fenchelNielsenCell d).measure_ne_zero volume (nonempty_fenchelNielsenCell d) huniv

/-- At complex dimension `d = 0` (`(g, n) = (0, 3)`), `fenchelNielsenMeasure 0` assigns measure
`1` to the one-point space `FenchelNielsenSpace 0`. -/
@[grind =]
theorem fenchelNielsenMeasure_zero_univ :
    fenchelNielsenMeasure 0 Set.univ = 1 := by
  rw [fenchelNielsenMeasure_univ, fenchelNielsenCell_zero, Measure.volume_eq_prod]
  have h1 : (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 := by
    rw [← (EuclideanSpace.basisFun (Fin 0) ℝ).addHaar_eq_volume]
    have hsub : (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) =
        parallelepiped (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis := by
      ext x; simp [Subsingleton.elim x 0, mem_parallelepiped_iff]
    rw [hsub, Basis.addHaar_self]
  rw [← Set.univ_prod_univ, Measure.prod_prod, h1, mul_one]

/-- For every positive complex dimension `1 ≤ d`, `FenchelNielsenSpace d` has infinite total
Wolpert Liouville measure (`⊤`). -/
theorem fenchelNielsenMeasure_univ_eq_top_of_pos {d : ℕ} (hd : 1 ≤ d) :
    fenchelNielsenMeasure d Set.univ = ⊤ := by
  rw [fenchelNielsenMeasure_univ, Measure.volume_eq_prod]
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin d, 0 < x i}
  have hprod : A ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = fenchelNielsenCell d := by
    ext p; simp [A, fenchelNielsenCell_def]
  rw [← hprod, Measure.prod_prod]
  have hA_open : IsOpen A := by
    have heq : A = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | 0 < x i} := by ext x; simp [A]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
  have hA_ne : A.Nonempty :=
    ⟨(EuclideanSpace.equiv (Fin d) ℝ).symm (fun _ ↦ 1), fun _ ↦ zero_lt_one⟩
  have hA_pos : 0 < volume A := hA_open.measure_pos volume hA_ne
  have huniv : (volume : Measure (EuclideanSpace ℝ (Fin d))) Set.univ = ⊤ := by
    let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    let i₀ : Fin d := ⟨0, by omega⟩
    let T : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
      fun m ↦ ((2 * (m : ℝ)) • b i₀) +ᵥ parallelepiped b
    have hb_vol : (volume : Measure (EuclideanSpace ℝ (Fin d))) = b.addHaar :=
      (EuclideanSpace.basisFun (Fin d) ℝ).addHaar_eq_volume.symm
    have hb_par : parallelepiped b =
        {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 1} := by
      rw [parallelepiped_basis_eq b]
      ext x; simp [b]
    have hT_meas : ∀ m : ℕ, MeasurableSet (T m) := by
      intro m
      have hpar_closed : IsClosed (parallelepiped b) := by
        have heq : parallelepiped b = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) |
            0 ≤ x i ∧ x i ≤ 1} := by
          ext x; simp [hb_par]
        rw [heq]
        exact isClosed_iInter fun i ↦ IsClosed.inter
          (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i))
          (isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const)
      have hce := (Homeomorph.vadd (α := EuclideanSpace ℝ (Fin d))
        ((2 * (m : ℝ)) • b i₀)).isClosedEmbedding
      exact (hce.isClosed_iff_image_isClosed.mp hpar_closed).measurableSet
    have hT_vol : ∀ m : ℕ, volume (T m) = 1 := by
      intro m; dsimp [T]; rw [measure_vadd, hb_vol, Basis.addHaar_self]
    have hT_disj : Pairwise fun m₁ m₂ ↦ Disjoint (T m₁) (T m₂) := by
      intro m₁ m₂ hne
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
      rw [hb_par] at hx₁ hx₂
      have hx₁_i₀ : 0 ≤ x₁ i₀ ∧ x₁ i₀ ≤ 1 := hx₁ i₀
      have hx₂_i₀ : 0 ≤ x₂ i₀ ∧ x₂ i₀ ≤ 1 := hx₂ i₀
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₀) heq
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b,
        OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, PiLp.single_apply,
        ↓reduceIte, mul_one] at hcoord
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
        linarith
      · have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hgt
        linarith
    have htop : (∑' m : ℕ, volume (T m)) ≤ volume (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
      (measure_iUnion hT_disj hT_meas).symm.trans_le (measure_mono (Set.subset_univ _))
    rw [ENNReal.tsum_eq_iSup_nat] at htop
    have hiSup : (⨆ i, ∑ a ∈ Finset.range i, volume (T a)) = ⊤ := by
      refine iSup_eq_top.mpr fun r hr ↦ ?_
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hr.ne
      exact ⟨N, by simpa [hT_vol] using hN⟩
    exact eq_top_iff.mpr (hiSup.symm.le.trans htop)
  rw [huniv, ENNReal.mul_top hA_pos.ne']

/-! ### 4. Elementary Dehn-Twist Action and Primitive Periodicity -/

/-- Elementary Fenchel--Nielsen Dehn-twist `MulAction` of `Multiplicative ℤ` on
`FenchelNielsenSpace d` along coordinate `i : Fin d`, sending `(ℓ, τ)` under `m : ℤ` to
`(ℓ, τ + (m * ℓ_i) e_i)`. -/
@[instance_reducible] def fenchelNielsenTwistAction (d : ℕ) (i : Fin d) :
    MulAction (Multiplicative ℤ) (FenchelNielsenSpace d) where
  smul m x :=
    ⟨(x.1.1, x.1.2 + ((Multiplicative.toAdd m : ℤ) : ℝ) •
      (x.1.1 i • (EuclideanSpace.basisFun (Fin d) ℝ) i)), x.2⟩
  one_smul x := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · change x.1.2 + ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) •
        (x.1.1 i • (EuclideanSpace.basisFun (Fin d) ℝ) i) = x.1.2
      rw [toAdd_one, Int.cast_zero, zero_smul, add_zero]
  mul_smul m₁ m₂ x := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · change x.1.2 + ((Multiplicative.toAdd (m₁ * m₂) : ℤ) : ℝ) •
          (x.1.1 i • (EuclideanSpace.basisFun (Fin d) ℝ) i) =
        (x.1.2 + ((Multiplicative.toAdd m₂ : ℤ) : ℝ) •
          (x.1.1 i • (EuclideanSpace.basisFun (Fin d) ℝ) i)) +
          ((Multiplicative.toAdd m₁ : ℤ) : ℝ) •
            (x.1.1 i • (EuclideanSpace.basisFun (Fin d) ℝ) i)
      rw [toAdd_mul, Int.cast_add, add_comm ((Multiplicative.toAdd m₁ : ℤ) : ℝ), add_smul,
        ← add_assoc]

/-- Underlying coordinate formula for `fenchelNielsenTwistAction` evaluated at `m : ℤ`. -/
theorem fenchelNielsenTwistAction_smul_val (d : ℕ) (i : Fin d) (m : ℤ)
    (x : FenchelNielsenSpace d) :
    ((fenchelNielsenTwistAction d i).smul (Multiplicative.ofAdd m) x).1 =
      (x.1.1, x.1.2 + ((m : ℝ) * x.1.1 i) • (EuclideanSpace.basisFun (Fin d) ℝ) i) := by
  change (x.1.1, x.1.2 + ((Multiplicative.toAdd (Multiplicative.ofAdd m) : ℤ) : ℝ) •
    (x.1.1 i • (EuclideanSpace.basisFun (Fin d) ℝ) i)) = _
  rw [toAdd_ofAdd, mul_smul]

/-- Predicate stating that an action `act` of `G` on `FenchelNielsenSpace d` has **primitive Dehn
twist period `x.1.1 i`** along coordinate `i : Fin d`: some element of `G` shifts the `i`-th twist
coordinate by `+x.1.1 i` while fixing all lengths and other twists, and every element of `G` fixing
all lengths and all other twists shifts the `i`-th twist by an integer multiple of `x.1.1 i`. -/
@[expose] def HasPrimitiveTwistPeriod (G : Type*) [Group G] (d : ℕ)
    (act : MulAction G (FenchelNielsenSpace d)) (i : Fin d) : Prop :=
  (∃ δ : G, ∀ x : FenchelNielsenSpace d,
    (act.smul δ x).1 = (x.1.1, x.1.2 + x.1.1 i • (EuclideanSpace.basisFun (Fin d) ℝ) i)) ∧
  (∀ γ : G,
    (∀ x : FenchelNielsenSpace d,
      (act.smul γ x).1.1 = x.1.1 ∧ ∀ j : Fin d, j ≠ i → (act.smul γ x).1.2 j = x.1.2 j) →
    ∃ m : ℤ, ∀ x : FenchelNielsenSpace d, (act.smul γ x).1.2 i = x.1.2 i + (m : ℝ) * x.1.1 i)

/-- Definitional equality for `PaperLib.Teichmuller.HasPrimitiveTwistPeriod`. -/
theorem hasPrimitiveTwistPeriod_def (G : Type*) [Group G] (d : ℕ)
    (act : MulAction G (FenchelNielsenSpace d)) (i : Fin d) :
    HasPrimitiveTwistPeriod G d act i =
      ((∃ δ : G, ∀ x : FenchelNielsenSpace d,
        (act.smul δ x).1 = (x.1.1, x.1.2 + x.1.1 i • (EuclideanSpace.basisFun (Fin d) ℝ) i)) ∧
      (∀ γ : G,
        (∀ x : FenchelNielsenSpace d,
          (act.smul γ x).1.1 = x.1.1 ∧ ∀ j : Fin d, j ≠ i → (act.smul γ x).1.2 j = x.1.2 j) →
        ∃ m : ℤ, ∀ x : FenchelNielsenSpace d,
          (act.smul γ x).1.2 i = x.1.2 i + (m : ℝ) * x.1.1 i)) := by rfl

/-- In every positive dimension `d ≥ 1`, `fenchelNielsenTwistAction d i` satisfies
`HasPrimitiveTwistPeriod` along coordinate `i : Fin d`. -/
theorem hasPrimitiveTwistPeriod_fenchelNielsenTwistAction (d : ℕ) (i : Fin d) :
    HasPrimitiveTwistPeriod (Multiplicative ℤ) d (fenchelNielsenTwistAction d i) i := by
  refine ⟨⟨Multiplicative.ofAdd 1, fun x ↦ ?_⟩, fun γ _ ↦ ⟨Multiplicative.toAdd γ, fun x ↦ ?_⟩⟩
  · simpa using fenchelNielsenTwistAction_smul_val d i 1 x
  · have h := congrArg (fun p : WolpertDarbouxSpace d ↦ p.2 i)
      (fenchelNielsenTwistAction_smul_val d i (Multiplicative.toAdd γ) x)
    simpa [EuclideanSpace.basisFun_apply] using h

/-- **Twist-coordinate scaling rigidity**: if conjugating a `MulAction G (FenchelNielsenSpace d)`
by rescaling the `i`-th twist coordinate `τ_i ↦ c * τ_i` (`c ≠ 0`) preserves
`HasPrimitiveTwistPeriod`, then `c = 1 ∨ c = -1`. -/
theorem eq_one_or_neg_one_of_primitiveTwistPeriod_rescale {G : Type*} [Group G] {d : ℕ}
    {act₁ act₂ : MulAction G (FenchelNielsenSpace d)} {i : Fin d} {c : ℝ} (hc : c ≠ 0)
    (h₁ : HasPrimitiveTwistPeriod G d act₁ i)
    (h₂ : HasPrimitiveTwistPeriod G d act₂ i)
    (hrel : ∀ (γ : G) (x y : FenchelNielsenSpace d),
      y.1.1 = x.1.1 → (∀ j : Fin d, j ≠ i → y.1.2 j = x.1.2 j) → y.1.2 i = c * x.1.2 i →
      (act₂.smul γ y).1.1 = (act₁.smul γ x).1.1 ∧
      (∀ j : Fin d, j ≠ i → (act₂.smul γ y).1.2 j = (act₁.smul γ x).1.2 j) ∧
      (act₂.smul γ y).1.2 i = c * (act₁.smul γ x).1.2 i) :
    c = 1 ∨ c = -1 := by
  rcases h₁ with ⟨⟨δ₁, hδ₁⟩, hint₁⟩
  rcases h₂ with ⟨⟨δ₂, hδ₂⟩, hint₂⟩
  let mkScale (r : ℝ) (x : FenchelNielsenSpace d) : FenchelNielsenSpace d :=
    ⟨(x.1.1, (EuclideanSpace.equiv (Fin d) ℝ).symm
      fun j ↦ if j = i then r * x.1.2 i else x.1.2 j), x.2⟩
  have hmk_fst : ∀ r (x : FenchelNielsenSpace d), (mkScale r x).1.1 = x.1.1 := fun _ _ ↦ rfl
  have hmk_snd_ne : ∀ r (x : FenchelNielsenSpace d) (j : Fin d), j ≠ i →
      (mkScale r x).1.2 j = x.1.2 j := fun _ _ _ hj ↦ by simp [mkScale, hj]
  have hmk_snd_eq : ∀ r (x : FenchelNielsenSpace d), (mkScale r x).1.2 i = r * x.1.2 i :=
    fun _ _ ↦ by simp [mkScale]
  have hbasis_self : ((EuclideanSpace.basisFun (Fin d) ℝ) i) i = 1 := by
    simp [EuclideanSpace.basisFun_apply]
  have hbasis_ne : ∀ j : Fin d, j ≠ i → ((EuclideanSpace.basisFun (Fin d) ℝ) i) j = 0 :=
    fun j hj ↦ by simp [EuclideanSpace.basisFun_apply, hj]
  have hδ₁_act₂ : ∀ y : FenchelNielsenSpace d,
      (act₂.smul δ₁ y).1.1 = y.1.1 ∧
      (∀ j : Fin d, j ≠ i → (act₂.smul δ₁ y).1.2 j = y.1.2 j) ∧
      (act₂.smul δ₁ y).1.2 i = y.1.2 i + c * y.1.1 i := by
    intro y
    have hyx : y.1.2 i = c * (mkScale c⁻¹ y).1.2 i := by
      rw [hmk_snd_eq, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    have hr := hrel δ₁ (mkScale c⁻¹ y) y (hmk_fst c⁻¹ y).symm
      (fun j hj ↦ (hmk_snd_ne c⁻¹ y j hj).symm) hyx
    have hx_smul := hδ₁ (mkScale c⁻¹ y)
    have hx1 : (act₁.smul δ₁ (mkScale c⁻¹ y)).1.1 = y.1.1 := by rw [hx_smul]
    have hx_snd : (act₁.smul δ₁ (mkScale c⁻¹ y)).1.2 =
        (mkScale c⁻¹ y).1.2 +
          (mkScale c⁻¹ y).1.1 i • (EuclideanSpace.basisFun (Fin d) ℝ) i := by rw [hx_smul]
    have hx2_ne : ∀ j : Fin d, j ≠ i → (act₁.smul δ₁ (mkScale c⁻¹ y)).1.2 j = y.1.2 j := by
      intro j hj
      rw [hx_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hbasis_ne j hj, mul_zero,
        add_zero, hmk_snd_ne c⁻¹ y j hj]
    have hx2_eq : c * (act₁.smul δ₁ (mkScale c⁻¹ y)).1.2 i = y.1.2 i + c * y.1.1 i := by
      rw [hx_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hbasis_self, mul_one,
        hmk_fst, hmk_snd_eq, mul_add, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    exact ⟨hr.1.trans hx1, fun j hj ↦ (hr.2.1 j hj).trans (hx2_ne j hj), hr.2.2.trans hx2_eq⟩
  obtain ⟨m₁, hm₁⟩ := hint₂ δ₁ (fun y ↦ ⟨(hδ₁_act₂ y).1, (hδ₁_act₂ y).2.1⟩)
  have hδ₂_act₁ : ∀ x : FenchelNielsenSpace d,
      (act₁.smul δ₂ x).1.1 = x.1.1 ∧
      (∀ j : Fin d, j ≠ i → (act₁.smul δ₂ x).1.2 j = x.1.2 j) ∧
      (act₁.smul δ₂ x).1.2 i = x.1.2 i + c⁻¹ * x.1.1 i := by
    intro x
    have hr := hrel δ₂ x (mkScale c x) (hmk_fst c x)
      (fun j hj ↦ hmk_snd_ne c x j hj) (hmk_snd_eq c x)
    have hy_smul := hδ₂ (mkScale c x)
    have hy1 : (act₂.smul δ₂ (mkScale c x)).1.1 = x.1.1 := by rw [hy_smul]
    have hy_snd : (act₂.smul δ₂ (mkScale c x)).1.2 =
        (mkScale c x).1.2 +
          (mkScale c x).1.1 i • (EuclideanSpace.basisFun (Fin d) ℝ) i := by rw [hy_smul]
    have hy2_ne : ∀ j : Fin d, j ≠ i → (act₂.smul δ₂ (mkScale c x)).1.2 j = x.1.2 j := by
      intro j hj
      rw [hy_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hbasis_ne j hj, mul_zero,
        add_zero, hmk_snd_ne c x j hj]
    have hy2_eq : (act₁.smul δ₂ x).1.2 i = x.1.2 i + c⁻¹ * x.1.1 i := by
      have hmul : c * (act₁.smul δ₂ x).1.2 i = c * (x.1.2 i + c⁻¹ * x.1.1 i) := by
        rw [← hr.2.2, hy_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hbasis_self,
          mul_one, hmk_fst, hmk_snd_eq, mul_add, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
      exact mul_left_cancel₀ hc hmul
    exact ⟨hr.1.symm.trans hy1, fun j hj ↦ (hr.2.1 j hj).symm.trans (hy2_ne j hj), hy2_eq⟩
  obtain ⟨m₂, hm₂⟩ := hint₁ δ₂ (fun x ↦ ⟨(hδ₂_act₁ x).1, (hδ₂_act₁ x).2.1⟩)
  let x₀ : FenchelNielsenSpace d :=
    ⟨((EuclideanSpace.equiv (Fin d) ℝ).symm (fun _ ↦ 1), 0), fun _ ↦ zero_lt_one⟩
  have hx₀_1 : x₀.1.1 i = 1 := by simp [x₀]
  have hx₀_2 : x₀.1.2 i = 0 := by simp [x₀]
  have hc_eq : c = (m₁ : ℝ) := by
    have hA := (hδ₁_act₂ x₀).2.2; have hB := hm₁ x₀
    rw [hx₀_1, hx₀_2] at hA hB; linarith
  have hcinv_eq : c⁻¹ = (m₂ : ℝ) := by
    have hA := (hδ₂_act₁ x₀).2.2; have hB := hm₂ x₀
    rw [hx₀_1, hx₀_2] at hA hB; linarith
  have hprodR : ((m₁ * m₂ : ℤ) : ℝ) = 1 := by
    push_cast; rw [← hc_eq, ← hcinv_eq, mul_inv_cancel₀ hc]
  have hprodZ : m₁ * m₂ = 1 := by exact_mod_cast hprodR
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hprodZ with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact Or.inl (by simpa using hc_eq)
  · exact Or.inr (by simpa using hc_eq)

/-! ### 5. Wolpert Darboux Complex Structure and Kähler Compatibility -/

section WolpertKahler

/-- Standard complex-Darboux continuous linear equivalence `J(δℓ, δτ) = (-δτ, δℓ)` on
`WolpertDarbouxSpace d`. -/
def wolpertComplexStruct (d : ℕ) : WolpertDarbouxSpace d ≃L[ℝ] WolpertDarbouxSpace d where
  toLinearEquiv :=
    { toFun := fun v ↦ (-v.2, v.1)
      invFun := fun v ↦ (v.2, -v.1)
      map_add' := fun v w ↦ by ext <;> simp [add_comm]
      map_smul' := fun c v ↦ by ext <;> simp
      left_inv := fun v ↦ by ext <;> simp
      right_inv := fun v ↦ by ext <;> simp }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Forward evaluation of `PaperLib.Teichmuller.wolpertComplexStruct`. -/
@[simp, grind =]
theorem wolpertComplexStruct_apply (d : ℕ) (v : WolpertDarbouxSpace d) :
    wolpertComplexStruct d v = (-v.2, v.1) := by rfl

/-- Inverse evaluation of `PaperLib.Teichmuller.wolpertComplexStruct`. -/
@[simp, grind =]
theorem wolpertComplexStruct_symm_apply (d : ℕ) (v : WolpertDarbouxSpace d) :
    (wolpertComplexStruct d).symm v = (v.2, -v.1) := by rfl

/-- Agreement of `wolpertComplexStruct d` with `TauCeti.AlmostComplexStructure.product`. -/
theorem wolpertComplexStruct_eq_product (d : ℕ) (v : WolpertDarbouxSpace d) :
    wolpertComplexStruct d v =
      TauCeti.AlmostComplexStructure.product (EuclideanSpace ℝ (Fin d)) v := by
  rw [wolpertComplexStruct_apply, TauCeti.AlmostComplexStructure.product_apply]

/-- Complex-structure identity `J(J v) = -v` on `WolpertDarbouxSpace d`. -/
@[grind =]
theorem wolpertComplexStruct_apply_apply (d : ℕ) (v : WolpertDarbouxSpace d) :
    wolpertComplexStruct d (wolpertComplexStruct d v) = -v := by
  ext <;> simp

/-- Product-norm isometric invariance `‖J v‖ = ‖v‖` on `WolpertDarbouxSpace d`. -/
theorem norm_wolpertComplexStruct (d : ℕ) (v : WolpertDarbouxSpace d) :
    ‖wolpertComplexStruct d v‖ = ‖v‖ := by
  simp [Prod.norm_def, max_comm]

/-- Symplectic invariance `ω₀(J u, J v) = ω₀(u, v)` of `TauCeti.stdSymplecticForm` under
`wolpertComplexStruct d`. -/
theorem stdSymplecticForm_wolpertComplexStruct_invariant (d : ℕ)
    (u v : WolpertDarbouxSpace d) :
    TauCeti.stdSymplecticForm (wolpertComplexStruct d u) (wolpertComplexStruct d v) =
      TauCeti.stdSymplecticForm u v := by
  simp [add_comm, sub_eq_add_neg]

/-- **Wolpert--Darboux Kähler compatibility**: pairing `TauCeti.stdSymplecticForm` with
`wolpertComplexStruct d` recovers `⟪u.1, v.1⟫_ℝ + ⟪u.2, v.2⟫_ℝ` on `WolpertDarbouxSpace d`. -/
theorem stdSymplecticForm_wolpertComplexStruct_right (d : ℕ) (u v : WolpertDarbouxSpace d) :
    TauCeti.stdSymplecticForm u (wolpertComplexStruct d v) = ⟪u.1, v.1⟫_ℝ + ⟪u.2, v.2⟫_ℝ := by
  simp [sub_eq_add_neg]

/-- Self-pairing positivity identity `ω₀(v, J v) = ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2` on
`WolpertDarbouxSpace d`. -/
theorem stdSymplecticForm_wolpertComplexStruct_self (d : ℕ) (v : WolpertDarbouxSpace d) :
    TauCeti.stdSymplecticForm v (wolpertComplexStruct d v) = ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by
  rw [stdSymplecticForm_wolpertComplexStruct_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

end WolpertKahler

end PaperLib.Teichmuller

end

module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Projectivization
public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.RepresentationTheory.FDRep.Semisimple

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.TensorProduct.Pi
import TauCeti.CategoryTheory.Semisimple.Finrank
import TauCeti.RepresentationTheory.Pi.Basic

/-!
# Projective and Proper Joint Spectra of Operator Pencils

Algebraic, topological, algebro-geometric, and representation-theoretic foundations of operator
pencils and their projective and proper joint spectra.

## Main definitions

* `PaperLib.OperatorPencil.linearPencil`, `PaperLib.OperatorPencil.properPencil`: homogeneous
  linear and monic affine operator pencils in unital algebras.
* `PaperLib.OperatorPencil.projectiveJointSpectrum`, `PaperLib.OperatorPencil.properJointSpectrum`:
  Yang's projective joint spectrum and its proper (affine) counterpart.
* `PaperLib.OperatorPencil.properChartPoint`, `PaperLib.OperatorPencil.pairEmbed`: standard affine
  chart bridge and coordinate two-plane slice embedding.
* `PaperLib.OperatorPencil.properPencilDet`, `PaperLib.OperatorPencil.properPencilPoly`:
  basis-independent proper pencil determinant and multivariable determinantal polynomial.
* `PaperLib.Representation.properJointSpectrum`, `PaperLib.Representation.properPencilDet`,
  `PaperLib.Representation.properPencilPoly`, `PaperLib.FDRep.properJointSpectrum`,
  `PaperLib.FDRep.properPencilDet`, `PaperLib.FDRep.properPencilPoly`,
  `PaperLib.SimpleFDRepClasses.repr`: representation-theoretic joint spectra and simple-class
  representatives.

## Main results

* `PaperLib.OperatorPencil.isOpen_compl_properJointSpectrum`,
  `PaperLib.OperatorPencil.isClosed_properJointSpectrum`,
  `PaperLib.OperatorPencil.isClosed_projectiveJointSpectrum`,
  `PaperLib.OperatorPencil.isCompact_projectiveJointSpectrum`,
  `PaperLib.OperatorPencil.mem_properJointSpectrum_clm_iff_not_bijective`: Banach-algebra and
  bounded operator topological and bijectivity theorems.
* `PaperLib.OperatorPencil.aeval_properPencilPoly`,
  `PaperLib.OperatorPencil.mem_properJointSpectrum_end_iff`,
  `PaperLib.OperatorPencil.properJointSpectrum_eq_zeroLocus`,
  `PaperLib.OperatorPencil.isClosed_affineZariski_properJointSpectrum`: determinantal polynomial
  evaluation and affine Zariski closedness.
* `PaperLib.FDRep.properJointSpectrum_eq_biUnion_simpleFDRepClasses`,
  `PaperLib.FDRep.properPencilPoly_eq_finprod_simpleFDRepClasses`: Maschke semisimple constituent
  union and multiplicity factorization theorems.
* `PaperLib.OperatorPencil.properJointSpectrum_diagInvolutions`,
  `PaperLib.OperatorPencil.properJointSpectrum_pauliReflections`,
  `PaperLib.OperatorPencil.properJointSpectrum_pauliReflections_ne_diagInvolutions`,
  `PaperLib.OperatorPencil.isIrreducible_affineZariski_pauliReflections`: `2 × 2` separation
  benchmarks.

## References

* R. Yang, *Projective spectrum in Banach algebras*, J. Topol. Anal. **1** (2009), 289–306.
  DOI: `10.1142/S1793525309000126`.
* I. Chagouel, M. Stessin, and K. Zhu, *Geometric spectral theory for compact operators*,
  Trans. Amer. Math. Soc. **368** (2016), 1559–1582. DOI: `10.1090/tran/6588`.
-/

public section

open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators LinearAlgebra.Projectivization TensorProduct

namespace PaperLib.OperatorPencil

/-! ### 1. Linear and proper operator pencils in unital algebras -/

section Pencils
variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] [Fintype ι]

/-- The homogeneous linear operator pencil `∑ i, x i • T i` in a unital `R`-algebra `A`. -/
def linearPencil (T : ι → A) (x : ι → R) : A := ∑ i, x i • T i

/-- Explicit unfolding equation for `PaperLib.OperatorPencil.linearPencil`. -/
theorem linearPencil_def (T : ι → A) (x : ι → R) : linearPencil T x = ∑ i, x i • T i := by rfl

@[simp, grind =] theorem linearPencil_zero (T : ι → A) : linearPencil T (0 : ι → R) = 0 := by
  simp [linearPencil_def]

@[simp, grind =] theorem linearPencil_add (T : ι → A) (x y : ι → R) :
    linearPencil T (x + y) = linearPencil T x + linearPencil T y := by
  simp [linearPencil_def, add_smul, Finset.sum_add_distrib]

@[simp, grind =] theorem linearPencil_smul (T : ι → A) (c : R) (x : ι → R) :
    linearPencil T (c • x) = c • linearPencil T x := by
  simp [linearPencil_def, mul_smul, Finset.smul_sum]

@[simp] theorem linearPencil_single [DecidableEq ι] (T : ι → A) (i : ι) (r : R) :
    linearPencil T (Pi.single i r) = r • T i := by
  rw [linearPencil_def, Fintype.sum_eq_single i (fun j hj ↦ by simp [hj])]; simp

/-- Unital `R`-algebra homomorphisms and equivalences commute with `linearPencil`. -/
theorem map_linearPencil {B F : Type*} [Ring B] [Algebra R B] [FunLike F A B]
    [AlgHomClass F R A B] (φ : F) (T : ι → A) (x : ι → R) :
    φ (linearPencil T x) = linearPencil (fun i ↦ φ (T i)) x := by simp [linearPencil_def]

/-- Reindexing `T` along `σ : κ ≃ ι` reindexes the coordinate vector by `σ.symm`. -/
theorem linearPencil_reindex {κ : Type*} [Fintype κ] (σ : κ ≃ ι) (T : ι → A) (x : κ → R) :
    linearPencil (T ∘ σ) x = linearPencil T (x ∘ σ.symm) :=
  Fintype.sum_equiv σ _ _ fun _ ↦ by simp

/-- The proper (monic affine) operator pencil `-1 + linearPencil T x` in a unital `R`-algebra. -/
def properPencil (T : ι → A) (x : ι → R) : A := -1 + linearPencil T x

/-- Explicit unfolding equation for `PaperLib.OperatorPencil.properPencil`. -/
theorem properPencil_def (T : ι → A) (x : ι → R) :
    properPencil T x = -1 + linearPencil T x := by rfl

@[simp, grind =] theorem properPencil_zero (T : ι → A) : properPencil T (0 : ι → R) = -1 := by
  simp [properPencil_def]

/-- `properPencil T x` is a unit if and only if `linearPencil T x - 1` is a unit. -/
theorem isUnit_properPencil_iff_sub_one (T : ι → A) (x : ι → R) :
    IsUnit (properPencil T x) ↔ IsUnit (linearPencil T x - 1) := by
  rw [properPencil_def, add_comm, sub_eq_add_neg]

/-- `properPencil T x` is a unit if and only if `1 - linearPencil T x` is a unit. -/
theorem isUnit_properPencil_iff_one_sub (T : ι → A) (x : ι → R) :
    IsUnit (properPencil T x) ↔ IsUnit (1 - linearPencil T x) := by
  rw [isUnit_properPencil_iff_sub_one, ← neg_sub, IsUnit.neg_iff]

/-- Unital `R`-algebra homomorphisms and equivalences commute with `properPencil`. -/
theorem map_properPencil {B F : Type*} [Ring B] [Algebra R B] [FunLike F A B]
    [AlgHomClass F R A B] (φ : F) (T : ι → A) (x : ι → R) :
    φ (properPencil T x) = properPencil (fun i ↦ φ (T i)) x := by
  rw [properPencil_def, map_add, map_neg, map_one, map_linearPencil, properPencil_def]

/-- Reindexing `T` along `σ : κ ≃ ι` transforms `properPencil` by precomposing with `σ.symm`. -/
theorem properPencil_reindex {κ : Type*} [Fintype κ] (σ : κ ≃ ι) (T : ι → A) (x : κ → R) :
    properPencil (T ∘ σ) x = properPencil T (x ∘ σ.symm) := by
  rw [properPencil_def, linearPencil_reindex, properPencil_def]

end Pencils

/-! ### 2. Projective joint spectrum, proper joint spectrum, affine charts, and slices -/

section ProjectiveJointSpectrum
variable {𝕜 A ι : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] [Fintype ι]

/-- Nonzero scalar multiples of `v : ι → 𝕜` preserve invertibility of `linearPencil T`. -/
@[simp, grind =] theorem isUnit_linearPencil_smul_iff (T : ι → A) (c : 𝕜ˣ) (v : ι → 𝕜) :
    IsUnit (linearPencil T (c • v)) ↔ IsUnit (linearPencil T v) := by
  rw [Units.smul_def, linearPencil_smul, Algebra.smul_def]
  exact Units.isUnit_units_mul (Units.map (algebraMap 𝕜 A).toMonoidHom c) (linearPencil T v)

/-- Yang's projective joint spectrum of `T : ι → A` in `Projectivization 𝕜 (ι → 𝕜)`. -/
def projectiveJointSpectrum (T : ι → A) : Set (ℙ 𝕜 (ι → 𝕜)) :=
  {p | ¬ IsUnit (linearPencil T p.rep)}

/-- Explicit unfolding equation for `PaperLib.OperatorPencil.projectiveJointSpectrum`. -/
theorem projectiveJointSpectrum_def (T : ι → A) :
    projectiveJointSpectrum (𝕜 := 𝕜) T = {p | ¬ IsUnit (linearPencil T p.rep)} := by rfl

/-- Representative-independent membership criterion for `projectiveJointSpectrum`. -/
@[simp, grind =] theorem mem_projectiveJointSpectrum_mk (T : ι → A) {v : ι → 𝕜} (hv : v ≠ 0) :
    Projectivization.mk 𝕜 v hv ∈ projectiveJointSpectrum T ↔ ¬ IsUnit (linearPencil T v) := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep 𝕜 v hv
  rw [projectiveJointSpectrum_def, Set.mem_ofPred_eq, ← hc, isUnit_linearPencil_smul_iff]

/-- Membership criterion for `Projectivization.mk'` in `projectiveJointSpectrum`. -/
@[grind =] theorem mem_projectiveJointSpectrum_mk' (T : ι → A) (v : {w : ι → 𝕜 // w ≠ 0}) :
    Projectivization.mk' 𝕜 v ∈ projectiveJointSpectrum T ↔ ¬ IsUnit (linearPencil T v.1) := by
  rw [Projectivization.mk'_eq_mk, mem_projectiveJointSpectrum_mk]

private lemma projectiveJointSpectrum_algHom_subset {B : Type*} [Ring B] [Algebra 𝕜 B]
    (φ : A →ₐ[𝕜] B) (T : ι → A) :
    projectiveJointSpectrum (𝕜 := 𝕜) (fun i ↦ φ (T i)) ⊆ projectiveJointSpectrum T := by
  intro p; induction p using Projectivization.ind with | h v hv => ?_
  rw [mem_projectiveJointSpectrum_mk, mem_projectiveJointSpectrum_mk]
  exact mt fun hu ↦ map_linearPencil φ T v ▸ hu.map φ

/-- Unital `𝕜`-algebra equivalences preserve `projectiveJointSpectrum`. -/
@[simp] theorem projectiveJointSpectrum_algEquiv {B : Type*} [Ring B] [Algebra 𝕜 B]
    (e : A ≃ₐ[𝕜] B) (T : ι → A) :
    projectiveJointSpectrum (𝕜 := 𝕜) (fun i ↦ e (T i)) = projectiveJointSpectrum T :=
  Subset.antisymm (projectiveJointSpectrum_algHom_subset e.toAlgHom T)
    (by simpa using projectiveJointSpectrum_algHom_subset e.symm.toAlgHom (fun i ↦ e (T i)))

end ProjectiveJointSpectrum

section ProperJointSpectrum
variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] [Fintype ι]

/-- The proper joint spectrum `{x : ι → R | ¬ IsUnit (properPencil T x)}` of `T : ι → A`. -/
def properJointSpectrum (T : ι → A) : Set (ι → R) := {x | ¬ IsUnit (properPencil T x)}

/-- Explicit unfolding equation for `PaperLib.OperatorPencil.properJointSpectrum`. -/
theorem properJointSpectrum_def (T : ι → A) :
    properJointSpectrum (R := R) T = {x | ¬ IsUnit (properPencil T x)} := by rfl

@[simp, grind =] theorem mem_properJointSpectrum_iff (T : ι → A) (x : ι → R) :
    x ∈ properJointSpectrum T ↔ ¬ IsUnit (properPencil T x) := Iff.rfl

/-- Membership in `properJointSpectrum T` in terms of `∑ i, x i • T i - 1`. -/
theorem mem_properJointSpectrum_iff_sub_one (T : ι → A) (x : ι → R) :
    x ∈ properJointSpectrum T ↔ ¬ IsUnit (∑ i, x i • T i - 1) := by
  rw [mem_properJointSpectrum_iff, isUnit_properPencil_iff_sub_one, linearPencil_def]

/-- Membership in `properJointSpectrum T` in terms of `1 - ∑ i, x i • T i`. -/
theorem mem_properJointSpectrum_iff_one_sub (T : ι → A) (x : ι → R) :
    x ∈ properJointSpectrum T ↔ ¬ IsUnit (1 - ∑ i, x i • T i) := by
  rw [mem_properJointSpectrum_iff, isUnit_properPencil_iff_one_sub, linearPencil_def]

/-- The origin `0 : ι → R` never belongs to `properJointSpectrum T`. -/
theorem zero_notMem_properJointSpectrum (T : ι → A) : (0 : ι → R) ∉ properJointSpectrum T := by
  simp [isUnit_one]

private lemma properJointSpectrum_algHom_subset {B : Type*} [Ring B] [Algebra R B]
    (φ : A →ₐ[R] B) (T : ι → A) :
    properJointSpectrum (R := R) (fun i ↦ φ (T i)) ⊆ properJointSpectrum T :=
  fun x hx hu ↦ hx (map_properPencil φ T x ▸ hu.map φ)

/-- Unital `R`-algebra equivalences preserve `properJointSpectrum`. -/
@[simp] theorem properJointSpectrum_algEquiv {B : Type*} [Ring B] [Algebra R B]
    (e : A ≃ₐ[R] B) (T : ι → A) :
    properJointSpectrum (R := R) (fun i ↦ e (T i)) = properJointSpectrum T :=
  Subset.antisymm (properJointSpectrum_algHom_subset e.toAlgHom T)
    (by simpa using properJointSpectrum_algHom_subset e.symm.toAlgHom (fun i ↦ e (T i)))

/-- Reindexing `T` along `σ : κ ≃ ι` pulls back `properJointSpectrum T` along `x ↦ x ∘ σ.symm`. -/
theorem properJointSpectrum_reindex {κ : Type*} [Fintype κ] (σ : κ ≃ ι) (T : ι → A) :
    properJointSpectrum (R := R) (T ∘ σ) =
      (fun x : κ → R ↦ x ∘ σ.symm) ⁻¹' properJointSpectrum T := by
  ext x; simp [properPencil_reindex]

end ProperJointSpectrum

section ClassicalSpectrumAndAffineChart
variable {𝕜 A ι : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]

/-- Over a one-element index type, `properJointSpectrum (fun _ ↦ a)` consists of the nonzero
scalars whose reciprocals belong to `spectrum 𝕜 a`. -/
theorem mem_properJointSpectrum_const_unique_iff [Fintype ι] [Unique ι] (a : A) (x : ι → 𝕜) :
    x ∈ properJointSpectrum (fun _ : ι ↦ a) ↔
      x default ≠ 0 ∧ (x default)⁻¹ ∈ spectrum 𝕜 a := by
  by_cases hx : x default = 0
  · have hx0 : x = 0 := funext fun i ↦ by rw [Unique.eq_default i, hx, Pi.zero_apply]
    simp [hx0, isUnit_one]
  · simp only [hx, ne_eq, not_false_eq_true, true_and, mem_properJointSpectrum_iff,
      properPencil_def, linearPencil_def, Fintype.sum_unique, spectrum.mem_iff, not_iff_not]
    have hfac : -1 + x default • a =
        algebraMap 𝕜 A (-x default) * (algebraMap 𝕜 A (x default)⁻¹ - a) := by
      rw [mul_sub, ← map_mul, neg_mul, mul_inv_cancel₀ hx, map_neg, map_one, map_neg,
        neg_mul, sub_neg_eq_add, Algebra.smul_def]
    rw [hfac]
    exact Units.isUnit_units_mul
      (Units.map (algebraMap 𝕜 A).toMonoidHom (Units.mk0 (-x default) (neg_ne_zero.mpr hx))) _

/-- The extended affine chart vector `Option.elim · 1 x` is nonzero over a field `𝕜`. -/
theorem properChartVec_ne_zero (x : ι → 𝕜) : (fun o : Option ι ↦ Option.elim o 1 x) ≠ 0 :=
  fun h ↦ one_ne_zero (congrFun h none)

/-- Standard affine chart embedding `(ι → 𝕜) → Projectivization 𝕜 (Option ι → 𝕜)` sending `x` to
the projective class of `Option.elim · 1 x`. -/
def properChartPoint (x : ι → 𝕜) : ℙ 𝕜 (Option ι → 𝕜) :=
  Projectivization.mk 𝕜 (fun o ↦ Option.elim o 1 x) (properChartVec_ne_zero x)

/-- Explicit unfolding equation for `PaperLib.OperatorPencil.properChartPoint`. -/
theorem properChartPoint_def (x : ι → 𝕜) :
    properChartPoint x =
      Projectivization.mk 𝕜 (fun o ↦ Option.elim o 1 x) (properChartVec_ne_zero x) := by rfl

/-- The affine chart map `properChartPoint` is injective. -/
theorem properChartPoint_injective : Function.Injective (properChartPoint (𝕜 := 𝕜) (ι := ι)) := by
  intro x y hxy
  rw [properChartPoint_def, properChartPoint_def, Projectivization.mk_eq_mk_iff] at hxy
  obtain ⟨c, hc⟩ := hxy
  have hc1 : (c : 𝕜) = 1 := by simpa [Units.smul_def] using congrFun hc none
  funext i; simpa [Units.smul_def, hc1] using (congrFun hc (some i)).symm

/-- **Affine chart bridge**: `x ∈ properJointSpectrum T` iff `properChartPoint x` belongs to
`projectiveJointSpectrum (Option.elim · (-1) T)`. -/
theorem mem_properJointSpectrum_iff_properChartPoint [Fintype ι] (T : ι → A) (x : ι → 𝕜) :
    x ∈ properJointSpectrum T ↔
      properChartPoint x ∈ projectiveJointSpectrum (Option.elim · (-1 : A) T) := by
  rw [properChartPoint_def, mem_projectiveJointSpectrum_mk, mem_properJointSpectrum_iff]
  have hlin : linearPencil (fun o : Option ι ↦ Option.elim o (-1 : A) T)
      (fun o ↦ Option.elim o 1 x) = properPencil T x := by
    rw [linearPencil_def, Fintype.sum_option, Option.elim_none, Option.elim_none, one_smul,
      properPencil_def, linearPencil_def]; rfl
  rw [hlin]

end ClassicalSpectrumAndAffineChart

section CoordinateSlices

/-- Coordinate two-plane embedding `(Fin 2 → R₀) → (ι₀ → R₀)` placing `x 0` at `i`, `x 1` at `j`,
and `0` elsewhere. -/
def pairEmbed {R₀ ι₀ : Type*} [Zero R₀] [DecidableEq ι₀] (i j : ι₀) (x : Fin 2 → R₀) : ι₀ → R₀ :=
  fun k ↦ if k = i then x 0 else if k = j then x 1 else 0

/-- Explicit unfolding equation for `PaperLib.OperatorPencil.pairEmbed`. -/
theorem pairEmbed_def {R₀ ι₀ : Type*} [Zero R₀] [DecidableEq ι₀] (i j : ι₀) (x : Fin 2 → R₀) :
    pairEmbed i j x = fun k ↦ if k = i then x 0 else if k = j then x 1 else 0 := by rfl

@[simp, grind =] theorem pairEmbed_left {R₀ ι₀ : Type*} [Zero R₀] [DecidableEq ι₀] (i j : ι₀)
    (x : Fin 2 → R₀) : pairEmbed i j x i = x 0 := by simp [pairEmbed_def]

@[simp, grind =] theorem pairEmbed_right {R₀ ι₀ : Type*} [Zero R₀] [DecidableEq ι₀] {i j : ι₀}
    (hij : i ≠ j) (x : Fin 2 → R₀) : pairEmbed i j x j = x 1 := by simp [pairEmbed_def, hij.symm]

@[simp, grind =] theorem pairEmbed_of_ne {R₀ ι₀ : Type*} [Zero R₀] [DecidableEq ι₀] {i j k : ι₀}
    (hki : k ≠ i) (hkj : k ≠ j) (x : Fin 2 → R₀) : pairEmbed i j x k = 0 := by
  simp [pairEmbed_def, hki, hkj]

private lemma injective_pair {ι₀ : Type*} {i j : ι₀} (hij : i ≠ j) :
    Function.Injective ![i, j] := fun a b hab ↦ by
  fin_cases a <;> fin_cases b
  · rfl
  · exact (hij (by simpa using hab)).elim
  · exact (hij (by simpa using hab.symm)).elim
  · rfl

private lemma pairEmbed_eq_extend {R₀ ι₀ : Type*} [Zero R₀] [DecidableEq ι₀] {i j : ι₀}
    (hij : i ≠ j) (x : Fin 2 → R₀) : pairEmbed i j x = Function.extend ![i, j] x 0 := by
  funext k
  by_cases hki : k = i
  · subst hki; simpa [pairEmbed_left] using ((injective_pair hij).extend_apply x 0 0).symm
  · by_cases hkj : k = j
    · subst hkj; simpa [pairEmbed_right hij] using ((injective_pair hij).extend_apply x 0 1).symm
    · rw [pairEmbed_of_ne hki hkj]; symm
      refine Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ ?_
      fin_cases a
      · exact hki ha.symm
      · exact hkj ha.symm

variable {R A ι κ : Type*} [CommRing R] [Ring A] [Algebra R A] [Fintype ι] [Fintype κ]

/-- Extending `y : κ → R` by `0` outside the range of injective `f : κ → ι` restricts
`linearPencil T` to `T ∘ f`. -/
theorem linearPencil_extend_zero {f : κ → ι} (hf : Function.Injective f) (T : ι → A)
    (y : κ → R) : linearPencil T (Function.extend f y 0) = linearPencil (T ∘ f) y := by
  classical
  rw [linearPencil_def, linearPencil_def,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨f, hf⟩))]
  · rw [Finset.sum_map]; exact Finset.sum_congr rfl fun k _ ↦ by simp [hf.extend_apply]
  · intro i _ hi
    have hnot : ¬ ∃ k, f k = i := by simpa [Finset.mem_map] using hi
    rw [Function.extend_apply' _ _ _ hnot, Pi.zero_apply, zero_smul]

/-- **Coordinate subspace slice**: `Function.extend f y 0 ∈ properJointSpectrum T` iff
`y ∈ properJointSpectrum (T ∘ f)`. -/
@[grind =] theorem extend_zero_mem_properJointSpectrum_iff {f : κ → ι}
    (hf : Function.Injective f) (T : ι → A) (y : κ → R) :
    Function.extend f y 0 ∈ properJointSpectrum T ↔ y ∈ properJointSpectrum (T ∘ f) := by
  rw [mem_properJointSpectrum_iff, properPencil_def, linearPencil_extend_zero hf,
    ← properPencil_def, mem_properJointSpectrum_iff]

/-- **Two-plane slice reduction**: when `i ≠ j`, `pairEmbed i j x ∈ properJointSpectrum T` iff
`x ∈ properJointSpectrum ![T i, T j]`. -/
@[grind =] theorem pairEmbed_mem_properJointSpectrum_iff [DecidableEq ι] {i j : ι}
    (hij : i ≠ j) (T : ι → A) (x : Fin 2 → R) :
    pairEmbed i j x ∈ properJointSpectrum T ↔ x ∈ properJointSpectrum ![T i, T j] := by
  rw [pairEmbed_eq_extend hij, extend_zero_mem_properJointSpectrum_iff (injective_pair hij)]
  have hpair : T ∘ ![i, j] = ![T i, T j] := by funext a; fin_cases a <;> rfl
  rw [hpair]

end CoordinateSlices

/-! ### 3. Banach-algebra topology and bounded operators on Banach and Hilbert spaces -/

section BanachAlgebra
variable {𝕜 A ι : Type*} [NormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [Fintype ι]

/-- In a normed algebra, `linearPencil T : (ι → 𝕜) → A` is continuous. -/
@[fun_prop] theorem continuous_linearPencil (T : ι → A) :
    Continuous (linearPencil T : (ι → 𝕜) → A) := by unfold linearPencil; fun_prop

/-- In a normed algebra, `properPencil T : (ι → 𝕜) → A` is continuous. -/
@[fun_prop] theorem continuous_properPencil (T : ι → A) :
    Continuous (properPencil T : (ι → 𝕜) → A) := by unfold properPencil; fun_prop

variable [HasSummableGeomSeries A]

/-- Neumann-series exclusion: if `‖linearPencil T x‖ < 1`, then `x ∉ properJointSpectrum T`. -/
theorem notMem_properJointSpectrum_of_norm_linearPencil_lt_one {T : ι → A} {x : ι → 𝕜}
    (h : ‖linearPencil T x‖ < 1) : x ∉ properJointSpectrum T := by
  rw [mem_properJointSpectrum_iff, isUnit_properPencil_iff_one_sub, Classical.not_not]
  exact (Units.oneSub (linearPencil T x) h).isUnit

/-- In a normed algebra with summable geometric series, `(properJointSpectrum T)ᶜ` is open. -/
theorem isOpen_compl_properJointSpectrum (T : ι → A) :
    IsOpen (properJointSpectrum T : Set (ι → 𝕜))ᶜ := by
  have hpre : (properJointSpectrum T : Set (ι → 𝕜))ᶜ = properPencil T ⁻¹' {a : A | IsUnit a} := by
    ext x; simp
  rw [hpre]; exact Units.isOpen.preimage (continuous_properPencil T)

/-- In a normed algebra with summable geometric series, `properJointSpectrum T` is closed. -/
theorem isClosed_properJointSpectrum (T : ι → A) :
    IsClosed (properJointSpectrum T : Set (ι → 𝕜)) :=
  isOpen_compl_iff.mp (isOpen_compl_properJointSpectrum T)

/-- In a normed algebra with summable geometric series, `projectiveJointSpectrum T` is closed in
`Projectivization 𝕜 (ι → 𝕜)`. -/
theorem isClosed_projectiveJointSpectrum (T : ι → A) :
    IsClosed (projectiveJointSpectrum (𝕜 := 𝕜) T) := by
  rw [← Projectivization.isQuotientMap_mk'.isClosed_preimage]
  have hpre : Projectivization.mk' 𝕜 ⁻¹' projectiveJointSpectrum T =
      (fun v : {w : ι → 𝕜 // w ≠ 0} ↦ linearPencil T v.1) ⁻¹' nonunits A := by
    ext v; simp [mem_nonunits_iff]
  rw [hpre]
  exact nonunits.isClosed.preimage ((continuous_linearPencil T).comp continuous_subtype_val)

end BanachAlgebra

section CompactAndBoundedOperators

/-- Over `ℝ` or `ℂ` (`RCLike 𝕜`), Yang's projective joint spectrum `projectiveJointSpectrum T` in a
Banach algebra is compact. -/
theorem isCompact_projectiveJointSpectrum {𝕜 A ι : Type*} [RCLike 𝕜] [NormedRing A]
    [HasSummableGeomSeries A] [NormedAlgebra 𝕜 A] [Fintype ι] (T : ι → A) :
    IsCompact (projectiveJointSpectrum (𝕜 := 𝕜) T) := by
  by_cases hι : IsEmpty ι
  · have : IsEmpty (ℙ 𝕜 (ι → 𝕜)) := ⟨fun p ↦ p.rep_ne_zero (Subsingleton.elim _ _)⟩
    exact Set.Subsingleton.isCompact Set.subsingleton_of_subsingleton
  · rw [not_isEmpty_iff] at hι
    have hne : ∀ w : Metric.sphere (0 : ι → 𝕜) 1, (w : ι → 𝕜) ≠ 0 := fun w hw ↦ by
      have hnorm : ‖(w : ι → 𝕜)‖ = 1 := by simp
      simp [hw] at hnorm
    let q : Metric.sphere (0 : ι → 𝕜) 1 → ℙ 𝕜 (ι → 𝕜) := fun w ↦ Projectivization.mk 𝕜 w.1 (hne w)
    have hq_cont : Continuous q := Projectivization.continuous_mk continuous_subtype_val hne
    have hq_surj : Function.Surjective q := fun p ↦ by
      induction p using Projectivization.ind with | h v hv => ?_
      have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hc : (‖v‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hnv
      refine ⟨⟨(‖v‖ : 𝕜)⁻¹ • v, ?_⟩, ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, RCLike.norm_ofReal,
          abs_norm, inv_mul_cancel₀ hnv]
      · dsimp [q]; rw [Projectivization.mk_eq_mk_iff]
        exact ⟨(Units.mk0 (‖v‖ : 𝕜) hc)⁻¹, rfl⟩
    have huniv : IsCompact (Set.univ : Set (ℙ 𝕜 (ι → 𝕜))) :=
      Set.range_eq_univ.mpr hq_surj ▸ isCompact_range hq_cont
    exact huniv.of_isClosed_subset (isClosed_projectiveJointSpectrum T) (Set.subset_univ _)

private lemma isUnit_clm_iff_isInvertible {R E : Type*} [Semiring R] [TopologicalSpace E]
    [AddCommMonoid E] [Module R E] [ContinuousAdd E] (f : E →L[R] E) : IsUnit f ↔ f.IsInvertible :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨ContinuousLinearEquiv.unitsEquiv R E u, hu ▸ rfl⟩,
    fun ⟨e, he⟩ ↦ ⟨(ContinuousLinearEquiv.unitsEquiv R E).symm e, he ▸ rfl⟩⟩

/-- Characterization of `properJointSpectrum T` for continuous linear operators via
`ContinuousLinearMap.IsInvertible`. -/
theorem mem_properJointSpectrum_clm_iff_not_isInvertible {R E ι : Type*} [CommRing R]
    [TopologicalSpace E] [AddCommGroup E] [Module R E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul R E] [Fintype ι] (T : ι → (E →L[R] E)) (x : ι → R) :
    x ∈ properJointSpectrum T ↔ ¬ (properPencil T x).IsInvertible := by
  rw [mem_properJointSpectrum_iff, isUnit_clm_iff_isInvertible]

section BanachSpace
variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [Fintype ι]

/-- On a Banach or Hilbert space `E`, `(properJointSpectrum T)ᶜ` is open in `ι → 𝕜`. -/
theorem isOpen_compl_properJointSpectrum_clm (T : ι → (E →L[𝕜] E)) :
    IsOpen (properJointSpectrum T : Set (ι → 𝕜))ᶜ :=
  isOpen_compl_properJointSpectrum T

/-- On a Banach or Hilbert space `E`, `x ∈ properJointSpectrum T` iff `properPencil T x` fails to
be bijective. -/
theorem mem_properJointSpectrum_clm_iff_not_bijective (T : ι → (E →L[𝕜] E)) (x : ι → 𝕜) :
    x ∈ properJointSpectrum T ↔ ¬ Function.Bijective ⇑(properPencil T x) := by
  rw [mem_properJointSpectrum_clm_iff_not_isInvertible]
  exact not_congr ⟨ContinuousLinearMap.IsInvertible.bijective, fun hbij ↦
    ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hbij.1)
      (LinearMap.range_eq_top.mpr hbij.2), by ext v; rfl⟩⟩

end BanachSpace

/-- Unitary / linear-isometry-equivalence conjugation invariance of `properJointSpectrum` on
normed and Hilbert spaces. -/
theorem properJointSpectrum_conjLinearIsometryEquiv {𝕜 H₁ H₂ ι : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [SeminormedAddCommGroup H₂] [NormedSpace 𝕜 H₂] [Fintype ι]
    (U : H₁ ≃ₗᵢ[𝕜] H₂) (T : ι → (H₁ →L[𝕜] H₁)) :
    properJointSpectrum (R := 𝕜)
        (fun i ↦ (U.toContinuousLinearEquiv : H₁ →L[𝕜] H₂) ∘L T i ∘L
          (U.symm.toContinuousLinearEquiv : H₂ →L[𝕜] H₁)) =
      properJointSpectrum T := by
  let e := U.toContinuousLinearEquiv
  let conjAlg : (H₁ →L[𝕜] H₁) ≃ₐ[𝕜] (H₂ →L[𝕜] H₂) :=
    AlgEquiv.ofLinearEquiv
      { toFun := fun S ↦ (e : H₁ →L[𝕜] H₂) ∘L S ∘L (e.symm : H₂ →L[𝕜] H₁)
        map_add' := fun _ _ ↦ by ext x; simp
        map_smul' := fun _ _ ↦ by ext x; simp
        invFun := fun S ↦ (e.symm : H₂ →L[𝕜] H₁) ∘L S ∘L (e : H₁ →L[𝕜] H₂)
        left_inv := fun _ ↦ by ext x; simp [e]
        right_inv := fun _ ↦ by ext x; simp [e] }
      (by ext x; simp [e]) (fun _ _ ↦ by ext x; simp [e])
  exact properJointSpectrum_algEquiv conjAlg T

end CompactAndBoundedOperators

/-! ### 4. Determinantal polynomials, Zariski closedness, similarity, and direct sums -/

section DeterminantalPolynomial
variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Fintype ι]

/-- The proper pencil determinant `LinearMap.det (properPencil T x)` of `T : ι → Module.End R V`. -/
noncomputable def properPencilDet (T : ι → Module.End R V) (x : ι → R) : R :=
  LinearMap.det (properPencil T x)

/-- Explicit unfolding equation for `PaperLib.OperatorPencil.properPencilDet`. -/
theorem properPencilDet_def (T : ι → Module.End R V) (x : ι → R) :
    properPencilDet T x = LinearMap.det (properPencil T x) := by rfl

/-- Basis-independent determinantal polynomial of `T : ι → Module.End R V` in `MvPolynomial ι R`. -/
noncomputable def properPencilPoly (T : ι → Module.End R V) : MvPolynomial ι R :=
  LinearMap.det (properPencil (fun i ↦ (T i).baseChange (MvPolynomial ι R))
    (MvPolynomial.X : ι → MvPolynomial ι R))

/-- Explicit unfolding equation for `PaperLib.OperatorPencil.properPencilPoly`. -/
theorem properPencilPoly_def (T : ι → Module.End R V) :
    properPencilPoly T = LinearMap.det (properPencil (fun i ↦ (T i).baseChange (MvPolynomial ι R))
      (MvPolynomial.X : ι → MvPolynomial ι R)) := by rfl

/-- Matrix-determinant presentation of `properPencilPoly T` in any finite `R`-basis `b` of `V`. -/
theorem properPencilPoly_eq_det_toMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ R V) (T : ι → Module.End R V) :
    properPencilPoly T = Matrix.det (properPencil
      (fun i ↦ (LinearMap.toMatrix b b (T i)).map MvPolynomial.C)
      (MvPolynomial.X : ι → MvPolynomial ι R)) := by
  rw [properPencilPoly_def, ← LinearMap.det_toMatrix (b.baseChange (MvPolynomial ι R))]
  congr 1
  refine (map_properPencil (LinearMap.toMatrixAlgEquiv (b.baseChange (MvPolynomial ι R)))
    (fun i ↦ (T i).baseChange (MvPolynomial ι R)) (MvPolynomial.X : ι → MvPolynomial ι R)).trans ?_
  congr 1; funext i; ext p q
  simp [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply,
    ← Algebra.algebraMap_eq_smul_one]

/-- At `x = 0`, `properPencilDet T 0 = (-1) ^ Module.finrank R V` on any free `R`-module. -/
@[simp] theorem properPencilDet_zero [Module.Free R V] (T : ι → Module.End R V) :
    properPencilDet T (0 : ι → R) = (-1 : R) ^ Module.finrank R V := by
  rw [properPencilDet_def, properPencil_zero]
  have hneg : (-1 : Module.End R V) = (-1 : R) • (1 : Module.End R V) := by simp
  rw [hneg, LinearMap.det_smul, Module.End.one_eq_id, LinearMap.det_id, mul_one]

section FiniteFree
variable [Module.Free R V] [Module.Finite R V]

/-- Evaluating `properPencilPoly T` via `MvPolynomial.aeval x` recovers `properPencilDet T x`. -/
@[simp, grind =] theorem aeval_properPencilPoly (T : ι → Module.End R V) (x : ι → R) :
    MvPolynomial.aeval x (properPencilPoly T) = properPencilDet T x := by
  classical
  let b := Module.Free.chooseBasis R V
  rw [properPencilPoly_eq_det_toMatrix b, ← AlgHom.coe_toRingHom, RingHom.map_det,
    properPencilDet_def, ← LinearMap.det_toMatrix b]
  congr 1; ext p q
  simp [properPencil_def, linearPencil_def, Matrix.sum_apply, Matrix.one_apply, apply_ite]

/-- Evaluating `properPencilPoly T` via `MvPolynomial.eval x` recovers `properPencilDet T x`. -/
@[simp, grind =] theorem eval_properPencilPoly (T : ι → Module.End R V) (x : ι → R) :
    MvPolynomial.eval x (properPencilPoly T) = properPencilDet T x := by
  simpa [MvPolynomial.aeval_def] using aeval_properPencilPoly T x

/-- The constant coefficient of `properPencilPoly T` is `(-1) ^ Module.finrank R V`. -/
@[simp] theorem constantCoeff_properPencilPoly (T : ι → Module.End R V) :
    MvPolynomial.constantCoeff (properPencilPoly T) = (-1 : R) ^ Module.finrank R V := by
  rw [← MvPolynomial.eval_zero, eval_properPencilPoly, properPencilDet_zero]

/-- The total degree of `properPencilPoly T` is at most `Module.finrank R V`. -/
theorem totalDegree_properPencilPoly_le (T : ι → Module.End R V) :
    (properPencilPoly T).totalDegree ≤ Module.finrank R V := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · simp [Subsingleton.elim (properPencilPoly T) 0]
  classical
  let κ := Module.Free.ChooseBasisIndex R V
  let b : Module.Basis κ R V := Module.Free.chooseBasis R V
  rw [properPencilPoly_eq_det_toMatrix b, Matrix.det_apply,
    Module.finrank_eq_card_chooseBasisIndex]
  refine MvPolynomial.totalDegree_finsetSum_le fun σ _ ↦ ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans
    ((MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_)
  refine (Finset.sum_le_sum (f := fun k ↦ (properPencil (fun i ↦ (LinearMap.toMatrix b b
      (T i)).map MvPolynomial.C) (MvPolynomial.X : ι → MvPolynomial ι R) (σ k) k).totalDegree)
      (g := fun _ ↦ 1) fun k _ ↦ ?_).trans (by rw [Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_univ])
  have hentry : properPencil (fun i ↦ (LinearMap.toMatrix b b (T i)).map MvPolynomial.C)
      (MvPolynomial.X : ι → MvPolynomial ι R) (σ k) k =
      (if σ k = k then (-1 : MvPolynomial ι R) else 0) +
        ∑ i, MvPolynomial.C (LinearMap.toMatrix b b (T i) (σ k) k) * MvPolynomial.X i := by
    by_cases hsk : σ k = k <;>
      simp [hsk, properPencil_def, linearPencil_def, Matrix.sum_apply, smul_eq_mul, mul_comm]
  rw [hentry]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · split_ifs
    · refine (show (-1 : MvPolynomial ι R) = (-1 : R) • 1 by simp) ▸
        (MvPolynomial.totalDegree_smul_le (-1 : R) 1).trans ?_
      rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le 1
    · rw [MvPolynomial.totalDegree_zero]; exact Nat.zero_le 1
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]

end FiniteFree
end DeterminantalPolynomial

section FiniteDimensionalField
variable {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V] [Fintype ι]

/-- Over a field `𝕜` on finite-dimensional `V`, `x ∈ properJointSpectrum T` iff
`properPencilDet T x = 0`. -/
theorem mem_properJointSpectrum_end_iff (T : ι → Module.End 𝕜 V) (x : ι → 𝕜) :
    x ∈ properJointSpectrum T ↔ properPencilDet T x = 0 := by
  rw [mem_properJointSpectrum_iff, LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_ne_iff]; rfl

/-- Over a field `𝕜` on finite-dimensional `V`, `properJointSpectrum T` equals the affine zero
locus of `Ideal.span {properPencilPoly T}`. -/
theorem properJointSpectrum_eq_zeroLocus (T : ι → Module.End 𝕜 V) :
    properJointSpectrum (R := 𝕜) T =
      MvPolynomial.zeroLocus 𝕜 (Ideal.span {properPencilPoly T}) := by
  ext x; simp [MvPolynomial.zeroLocus_span, ← mem_properJointSpectrum_end_iff]

/-- Over a field `𝕜` on finite-dimensional `V`, `properJointSpectrum T` is closed in
`AlgebraicGeometry.affineZariskiTopology 𝕜 ι`. -/
theorem isClosed_affineZariski_properJointSpectrum (T : ι → Module.End 𝕜 V) :
    @IsClosed (ι → 𝕜) (AlgebraicGeometry.affineZariskiTopology 𝕜 ι) (properJointSpectrum T) := by
  rw [properJointSpectrum_eq_zeroLocus]
  exact AlgebraicGeometry.isClosed_affineZariski_zeroLocus _

end FiniteDimensionalField

section SimilarityAndProducts
variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- Conjugating `T` by `e : V₁ ≃ₗ[R] V₂` preserves `properJointSpectrum`. -/
@[simp] theorem properJointSpectrum_conj {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁]
    [AddCommGroup V₂] [Module R V₂] (e : V₁ ≃ₗ[R] V₂) (T : ι → Module.End R V₁) :
    properJointSpectrum (R := R) (fun i ↦ e.conj (T i)) = properJointSpectrum T :=
  properJointSpectrum_algEquiv (e.conjAlgEquiv R) T

/-- Conjugating `T` by `e : V₁ ≃ₗ[R] V₂` preserves `properPencilDet`. -/
@[simp] theorem properPencilDet_conj {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁]
    [AddCommGroup V₂] [Module R V₂] (e : V₁ ≃ₗ[R] V₂) (T : ι → Module.End R V₁) (x : ι → R) :
    properPencilDet (fun i ↦ e.conj (T i)) x = properPencilDet T x := by
  have hmap := map_properPencil (e.conjAlgEquiv R) T x
  change properPencilDet (fun i ↦ e.conjAlgEquiv R (T i)) x = _
  rw [properPencilDet_def, ← hmap, LinearEquiv.conjAlgEquiv_apply, LinearMap.det_conj,
    properPencilDet_def]

/-- Conjugating `T` by `e : V₁ ≃ₗ[R] V₂` preserves `properPencilPoly`. -/
@[simp] theorem properPencilPoly_conj {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁]
    [AddCommGroup V₂] [Module R V₂] (e : V₁ ≃ₗ[R] V₂) (T : ι → Module.End R V₁) :
    properPencilPoly (fun i ↦ e.conj (T i)) = properPencilPoly T := by
  let P := MvPolynomial ι R
  let eP : P ⊗[R] V₁ ≃ₗ[P] P ⊗[R] V₂ := LinearEquiv.baseChange R P V₁ V₂ e
  have hbc : (fun i ↦ (e.conj (T i)).baseChange P) = fun i ↦ eP.conj ((T i).baseChange P) := by
    funext i; refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul p v => simp [eP, LinearEquiv.conj_apply]
    | add x y hx hy => simp [map_add, hx, hy]
  rw [properPencilPoly_def, hbc, ← properPencilDet_def, properPencilDet_conj,
    properPencilDet_def, properPencilPoly_def]

private lemma isUnit_end_iff_bijective {M : Type*} [AddCommGroup M] [Module R M]
    (f : Module.End R M) : IsUnit f ↔ Function.Bijective ⇑f := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hbij ↦ ?_⟩
  · rw [← hu]
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨u.inv y, ?_⟩⟩
    · have h := congrArg u.inv hxy
      rwa [← mul_apply_eq_comp, ← mul_apply_eq_comp, u.inv_val, one_apply_eq_self,
        one_apply_eq_self] at h
    · rw [← mul_apply_eq_comp, u.val_inv, one_apply_eq_self]
  · let e := LinearEquiv.ofBijective f hbij
    exact ⟨⟨e.toLinearMap, e.symm.toLinearMap,
      LinearMap.ext e.apply_symm_apply, LinearMap.ext e.symm_apply_apply⟩, rfl⟩

private lemma properPencil_prodMap {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁]
    [AddCommGroup V₂] [Module R V₂]
    (T₁ : ι → Module.End R V₁) (T₂ : ι → Module.End R V₂) (x : ι → R) :
    properPencil (fun i ↦ (T₁ i).prodMap (T₂ i)) x =
      (properPencil T₁ x).prodMap (properPencil T₂ x) := by
  apply LinearMap.ext; rintro ⟨v₁, v₂⟩
  ext <;> simp [properPencil_def, linearPencil_def, LinearMap.sum_apply, Prod.fst_sum, Prod.snd_sum]

/-- `properJointSpectrum` of `(T₁ i).prodMap (T₂ i)` is the union of the two proper joint
spectra. -/
@[simp] theorem properJointSpectrum_prodMap {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁]
    [AddCommGroup V₂] [Module R V₂]
    (T₁ : ι → Module.End R V₁) (T₂ : ι → Module.End R V₂) :
    properJointSpectrum (R := R) (fun i ↦ (T₁ i).prodMap (T₂ i)) =
      properJointSpectrum (R := R) T₁ ∪ properJointSpectrum (R := R) T₂ := by
  ext x
  rw [Set.mem_union, mem_properJointSpectrum_iff, mem_properJointSpectrum_iff,
    mem_properJointSpectrum_iff, properPencil_prodMap, isUnit_end_iff_bijective,
    isUnit_end_iff_bijective, isUnit_end_iff_bijective]
  have hbij : Function.Bijective ⇑((properPencil T₁ x).prodMap (properPencil T₂ x)) ↔
      Function.Bijective ⇑(properPencil T₁ x) ∧ Function.Bijective ⇑(properPencil T₂ x) :=
    ⟨fun ⟨hinj, hsurj⟩ ↦
      ⟨⟨fun a b hab ↦ (Prod.mk.inj (@hinj (a, 0) (b, 0) (Prod.ext hab rfl))).1,
        fun y ↦ let ⟨p, hp⟩ := hsurj (y, 0); ⟨p.1, (Prod.mk.inj hp).1⟩⟩,
       ⟨fun a b hab ↦ (Prod.mk.inj (@hinj (0, a) (0, b) (Prod.ext rfl hab))).2,
        fun y ↦ let ⟨p, hp⟩ := hsurj (0, y); ⟨p.2, (Prod.mk.inj hp).2⟩⟩⟩,
     fun ⟨h₁, h₂⟩ ↦ h₁.prodMap h₂⟩
  rw [hbij, not_and_or]

/-- `properPencilDet` multiplies across `LinearMap.prodMap` on finite free `R`-modules. -/
@[simp] theorem properPencilDet_prodMap {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁]
    [Module.Free R V₁] [Module.Finite R V₁] [AddCommGroup V₂] [Module R V₂]
    [Module.Free R V₂] [Module.Finite R V₂]
    (T₁ : ι → Module.End R V₁) (T₂ : ι → Module.End R V₂) (x : ι → R) :
    properPencilDet (fun i ↦ (T₁ i).prodMap (T₂ i)) x =
      properPencilDet T₁ x * properPencilDet T₂ x := by
  rw [properPencilDet_def, properPencil_prodMap, LinearMap.det_prodMap,
    properPencilDet_def, properPencilDet_def]

/-- `properPencilPoly` multiplies across `LinearMap.prodMap` on finite free `R`-modules. -/
@[simp] theorem properPencilPoly_prodMap {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁]
    [Module.Free R V₁] [Module.Finite R V₁] [AddCommGroup V₂] [Module R V₂]
    [Module.Free R V₂] [Module.Finite R V₂]
    (T₁ : ι → Module.End R V₁) (T₂ : ι → Module.End R V₂) :
    properPencilPoly (fun i ↦ (T₁ i).prodMap (T₂ i)) =
      properPencilPoly T₁ * properPencilPoly T₂ := by
  classical
  let b₁ := Module.Free.chooseBasis R V₁
  let b₂ := Module.Free.chooseBasis R V₂
  rw [properPencilPoly_eq_det_toMatrix (b₁.prod b₂), properPencilPoly_eq_det_toMatrix b₁,
    properPencilPoly_eq_det_toMatrix b₂, ← Matrix.det_fromBlocks_zero₂₁
      (properPencil (fun i ↦ (LinearMap.toMatrix b₁ b₁ (T₁ i)).map MvPolynomial.C)
        (MvPolynomial.X : ι → MvPolynomial ι R)) 0
      (properPencil (fun i ↦ (LinearMap.toMatrix b₂ b₂ (T₂ i)).map MvPolynomial.C)
        (MvPolynomial.X : ι → MvPolynomial ι R))]
  congr 1; ext (p | p) (q | q) <;>
    simp [properPencil_def, linearPencil_def, LinearMap.toMatrix_prodMap,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.sum_apply]

private lemma properPencil_piMap {κ : Type*} {V : κ → Type*} [∀ j, AddCommGroup (V j)]
    [∀ j, Module R (V j)] (T : ∀ j, ι → Module.End R (V j)) (x : ι → R) :
    properPencil (fun i ↦ LinearMap.piMap fun j ↦ T j i) x =
      LinearMap.piMap fun j ↦ properPencil (T j) x :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [properPencil_def, linearPencil_def,
    LinearMap.sum_apply]

/-- `properJointSpectrum` of `LinearMap.piMap` is `⋃ j, properJointSpectrum (T j)`. -/
theorem properJointSpectrum_piMap {κ : Type*} {V : κ → Type*} [∀ j, AddCommGroup (V j)]
    [∀ j, Module R (V j)] (T : ∀ j, ι → Module.End R (V j)) :
    properJointSpectrum (R := R) (fun i ↦ LinearMap.piMap fun j ↦ T j i) =
      ⋃ j, properJointSpectrum (R := R) (T j) := by
  classical
  ext x
  rw [Set.mem_iUnion, mem_properJointSpectrum_iff, properPencil_piMap, isUnit_end_iff_bijective]
  simp_rw [mem_properJointSpectrum_iff, isUnit_end_iff_bijective]
  have hbij : Function.Bijective ⇑(LinearMap.piMap fun j ↦ properPencil (T j) x) ↔
      ∀ j, Function.Bijective ⇑(properPencil (T j) x) := by
    refine ⟨fun ⟨hinj, hsurj⟩ j ↦ ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩,
      fun h ↦ ⟨fun u v huv ↦ funext fun j ↦ (h j).1 (congrFun huv j), fun w ↦
        ⟨fun j ↦ ((h j).2 (w j)).choose, funext fun j ↦ ((h j).2 (w j)).choose_spec⟩⟩⟩
    · have heq : Pi.single j a = Pi.single j b := hinj <| funext fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; simpa using hab
        · simp [hkj]
      simpa using congrFun heq j
    · obtain ⟨u, hu⟩ := hsurj (Pi.single j y)
      exact ⟨u j, by simpa using congrFun hu j⟩
  rw [hbij, not_forall]

private lemma det_piMap_fin :
    ∀ (n : ℕ) {S : Type*} [CommRing S] (W : Fin n → Type*)
      [∀ j, AddCommGroup (W j)] [∀ j, Module S (W j)]
      [∀ j, Module.Free S (W j)] [∀ j, Module.Finite S (W j)] (f : ∀ j, Module.End S (W j)),
      LinearMap.det (LinearMap.piMap f) = ∏ j, LinearMap.det (f j)
  | 0, _, _, W, _, _, _, _, _ => by
    have : Subsingleton (∀ j : Fin 0, W j) := inferInstance
    simp [LinearMap.det_eq_one_of_subsingleton]
  | n + 1, S, _, W, _, _, _, _, f => by
    let e : (W 0 × ∀ j : Fin n, W j.succ) ≃ₗ[S] ∀ j : Fin (n + 1), W j :=
      { toFun := fun p j ↦ Fin.cases p.1 p.2 j
        map_add' := fun _ _ ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
        map_smul' := fun _ _ ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
        invFun := fun g ↦ (g 0, fun j ↦ g j.succ)
        left_inv := fun _ ↦ Prod.ext rfl rfl
        right_inv := fun _ ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j }
    have hconj : LinearMap.piMap f = (e : _ →ₗ[S] _) ∘ₗ
        (f 0).prodMap (LinearMap.piMap fun j : Fin n ↦ f j.succ) ∘ₗ (e.symm : _ →ₗ[S] _) :=
      LinearMap.ext fun _ ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
    rw [hconj, LinearMap.det_conj, LinearMap.det_prodMap, det_piMap_fin n, Fin.prod_univ_succ]

private lemma det_piMap {S κ : Type*} [CommRing S] [Fintype κ] {W : κ → Type*}
    [∀ j, AddCommGroup (W j)] [∀ j, Module S (W j)] [∀ j, Module.Free S (W j)]
    [∀ j, Module.Finite S (W j)] (f : ∀ j, Module.End S (W j)) :
    LinearMap.det (LinearMap.piMap f) = ∏ j, LinearMap.det (f j) := by
  let σ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let e : (∀ i : Fin (Fintype.card κ), W (σ.symm i)) ≃ₗ[S] ∀ j : κ, W j :=
    LinearEquiv.piCongrLeft S W σ.symm
  have hconj : LinearMap.piMap f = (e : _ →ₗ[S] _) ∘ₗ
      LinearMap.piMap (fun i ↦ f (σ.symm i)) ∘ₗ (e.symm : _ →ₗ[S] _) :=
    LinearMap.ext fun g ↦ funext fun j ↦ by
      obtain ⟨i, rfl⟩ := σ.symm.surjective j
      change f (σ.symm i) (g (σ.symm i)) =
        Equiv.piCongrLeft W σ.symm (fun k ↦ f (σ.symm k) (g (σ.symm k))) (σ.symm i)
      exact (Equiv.piCongrLeft_apply_apply W σ.symm (fun k ↦ f (σ.symm k) (g (σ.symm k))) i).symm
  rw [hconj, LinearMap.det_conj, det_piMap_fin]
  exact Fintype.prod_equiv σ.symm _ _ fun _ ↦ rfl

/-- `properPencilDet` multiplies across finite `LinearMap.piMap` families of finite free
`R`-modules. -/
theorem properPencilDet_piMap {κ : Type*} [Fintype κ] {V : κ → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module R (V j)] [∀ j, Module.Free R (V j)]
    [∀ j, Module.Finite R (V j)] (T : ∀ j, ι → Module.End R (V j)) (x : ι → R) :
    properPencilDet (fun i ↦ LinearMap.piMap fun j ↦ T j i) x =
      ∏ j, properPencilDet (T j) x := by
  rw [properPencilDet_def, properPencil_piMap, det_piMap]; rfl

/-- `properPencilPoly` multiplies across finite `LinearMap.piMap` families of finite free
`R`-modules. -/
theorem properPencilPoly_piMap {κ : Type*} [Fintype κ] {V : κ → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module R (V j)] [∀ j, Module.Free R (V j)]
    [∀ j, Module.Finite R (V j)] (T : ∀ j, ι → Module.End R (V j)) :
    properPencilPoly (fun i ↦ LinearMap.piMap fun j ↦ T j i) =
      ∏ j, properPencilPoly (T j) := by
  classical
  let P := MvPolynomial ι R
  let e : P ⊗[R] (∀ j, V j) ≃ₗ[P] ∀ j, P ⊗[R] V j := TensorProduct.piRight R P P V
  have hbc : (fun i ↦ (LinearMap.piMap fun j ↦ T j i).baseChange P) =
      fun i ↦ e.symm.conj (LinearMap.piMap fun j ↦ (T j i).baseChange P) := by
    funext i; refine LinearMap.ext fun z ↦ e.injective ?_
    induction z using TensorProduct.inductionOn with
    | tmul p v => ext j; simp [e, LinearEquiv.conj_apply]
    | add x y hx hy => simp [map_add, hx, hy]
  rw [properPencilPoly_def, hbc, ← properPencilDet_def, properPencilDet_conj,
    properPencilDet_piMap]; rfl

end SimilarityAndProducts

section MatrixAndDiagonal
variable {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- `properPencilDet` of `Matrix.toLin' (M i)` equals `(properPencil M x).det`. -/
theorem properPencilDet_toLin' (M : ι → Matrix κ κ R) (x : ι → R) :
    properPencilDet (fun i ↦ Matrix.toLin' (M i)) x = (properPencil M x).det := by
  rw [properPencilDet_def, ← LinearMap.det_toMatrix']
  congr 1; ext p q
  simp [properPencil_def, linearPencil_def, Matrix.sum_apply, Matrix.one_apply, Pi.single_apply]

/-- `properPencilPoly` of `Matrix.toLin' (M i)` equals the matrix determinant of the polynomial
proper pencil. -/
theorem properPencilPoly_toLin' (M : ι → Matrix κ κ R) :
    properPencilPoly (fun i ↦ Matrix.toLin' (M i)) =
      (properPencil (fun i ↦ (M i).map MvPolynomial.C)
        (MvPolynomial.X : ι → MvPolynomial ι R)).det := by
  rw [properPencilPoly_eq_det_toMatrix (Pi.basisFun R κ)]
  congr 2; funext i; congr 1; ext p q; simp [Matrix.toLin'_apply]

/-- Explicit linear-factor product formula for `properPencilPoly` of a diagonal matrix tuple. -/
theorem properPencilPoly_diagonal (d : ι → κ → R) :
    properPencilPoly (fun i ↦ Matrix.toLin' (Matrix.diagonal (d i))) =
      ∏ k : κ, (-1 + ∑ i, MvPolynomial.C (d i k) * MvPolynomial.X i) := by
  rw [properPencilPoly_toLin']
  have hdiag : properPencil (fun i ↦ (Matrix.diagonal (d i)).map MvPolynomial.C)
        (MvPolynomial.X : ι → MvPolynomial ι R) =
      Matrix.diagonal (fun k ↦ -1 + ∑ i, MvPolynomial.C (d i k) * MvPolynomial.X i) := by
    ext p q; by_cases hpq : p = q
    · subst hpq; simp [properPencil_def, linearPencil_def, Matrix.sum_apply, smul_eq_mul, mul_comm]
    · simp [properPencil_def, linearPencil_def, Matrix.sum_apply, hpq]
  rw [hdiag, Matrix.det_diagonal]

/-- Over a field `𝕜`, `properJointSpectrum` of a diagonal operator tuple is the union of the
affine hyperplanes `{x | ∑ i, d i k * x i = 1}`. -/
theorem properJointSpectrum_diagonal {𝕜 : Type*} [Field 𝕜] (d : ι → κ → 𝕜) :
    properJointSpectrum (R := 𝕜) (fun i ↦ Matrix.toLin' (Matrix.diagonal (d i))) =
      ⋃ k : κ, {x : ι → 𝕜 | ∑ i, d i k * x i = 1} := by
  ext x
  rw [mem_properJointSpectrum_end_iff, ← aeval_properPencilPoly, properPencilPoly_diagonal,
    map_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Set.mem_iUnion, Set.mem_ofPred_eq, map_add, map_neg,
    map_one, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_self,
    RingHom.id_apply]
  exact exists_congr fun _ ↦ by rw [neg_add_eq_zero, eq_comm]

end MatrixAndDiagonal
end PaperLib.OperatorPencil

/-! ### 5. Group representations, `FDRep`, biproducts, and Maschke constituent decomposition -/

namespace PaperLib.Representation

section Basic
variable {R G V ι : Type*} [CommRing R] [Monoid G] [AddCommGroup V] [Module R V] [Fintype ι]

/-- Proper joint spectrum of a representation `ρ : Representation R G V` along `s : ι → G`. -/
def properJointSpectrum (ρ : Representation R G V) (s : ι → G) : Set (ι → R) :=
  OperatorPencil.properJointSpectrum (R := R) (fun i ↦ ρ (s i))

/-- Explicit unfolding equation for `PaperLib.Representation.properJointSpectrum`. -/
theorem properJointSpectrum_def (ρ : Representation R G V) (s : ι → G) :
    properJointSpectrum ρ s = OperatorPencil.properJointSpectrum (R := R) (fun i ↦ ρ (s i)) := by
  rfl

/-- Proper pencil determinant of `ρ : Representation R G V` along `s : ι → G`. -/
noncomputable def properPencilDet (ρ : Representation R G V) (s : ι → G) (x : ι → R) : R :=
  OperatorPencil.properPencilDet (fun i ↦ ρ (s i)) x

/-- Explicit unfolding equation for `PaperLib.Representation.properPencilDet`. -/
theorem properPencilDet_def (ρ : Representation R G V) (s : ι → G) (x : ι → R) :
    properPencilDet ρ s x = OperatorPencil.properPencilDet (fun i ↦ ρ (s i)) x := by rfl

/-- Proper determinantal polynomial of `ρ : Representation R G V` along `s : ι → G`. -/
noncomputable def properPencilPoly (ρ : Representation R G V) (s : ι → G) : MvPolynomial ι R :=
  OperatorPencil.properPencilPoly (fun i ↦ ρ (s i))

/-- Explicit unfolding equation for `PaperLib.Representation.properPencilPoly`. -/
theorem properPencilPoly_def (ρ : Representation R G V) (s : ι → G) :
    properPencilPoly ρ s = OperatorPencil.properPencilPoly (fun i ↦ ρ (s i)) := by rfl

end Basic

section InvarianceAndProducts
variable {R G ι : Type*} [CommRing R] [Monoid G]

private lemma conj_apply_of_equiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁]
    [AddCommGroup V₂] [Module R V₂] {ρ₁ : Representation R G V₁} {ρ₂ : Representation R G V₂}
    (e : Representation.Equiv ρ₁ ρ₂) (s : ι → G) :
    (fun i ↦ ρ₂ (s i)) = fun i ↦ e.toLinearEquiv.conj (ρ₁ (s i)) := by
  funext i; refine LinearMap.ext fun v ↦ ?_
  have h := LinearMap.congr_fun (e.isIntertwining' (s i)) (e.toLinearEquiv.symm v)
  change e.toLinearEquiv (ρ₁ (s i) (e.toLinearEquiv.symm v)) =
    ρ₂ (s i) (e.toLinearEquiv (e.toLinearEquiv.symm v)) at h
  rw [e.toLinearEquiv.apply_symm_apply] at h; exact h.symm

private lemma pi_comp_eq_piMap {κ : Type*} {V : κ → Type*} [∀ j, AddCommGroup (V j)]
    [∀ j, Module R (V j)] (ρ : ∀ j, Representation R G (V j)) (s : ι → G) :
    (fun i ↦ Representation.pi ρ (s i)) = fun i ↦ LinearMap.piMap fun j ↦ ρ j (s i) :=
  funext fun i ↦ LinearMap.ext fun v ↦ funext fun j ↦ Representation.pi_apply ρ (s i) v j

variable [Fintype ι]

/-- `Representation.Equiv` preserves `PaperLib.Representation.properJointSpectrum`. -/
theorem properJointSpectrum_equiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁]
    [AddCommGroup V₂] [Module R V₂] {ρ₁ : Representation R G V₁} {ρ₂ : Representation R G V₂}
    (e : Representation.Equiv ρ₁ ρ₂) (s : ι → G) :
    properJointSpectrum ρ₁ s = properJointSpectrum ρ₂ s := by
  rw [properJointSpectrum_def, properJointSpectrum_def, conj_apply_of_equiv e,
    OperatorPencil.properJointSpectrum_conj]

/-- Any intertwining `LinearEquiv` preserves `PaperLib.Representation.properJointSpectrum`. -/
theorem properJointSpectrum_of_intertwining_linearEquiv {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module R V₁] [AddCommGroup V₂] [Module R V₂] {ρ₁ : Representation R G V₁}
    {ρ₂ : Representation R G V₂} (e : V₁ ≃ₗ[R] V₂)
    (he : ∀ g, e.toLinearMap ∘ₗ ρ₁ g = ρ₂ g ∘ₗ e.toLinearMap) (s : ι → G) :
    properJointSpectrum ρ₁ s = properJointSpectrum ρ₂ s :=
  properJointSpectrum_equiv (Representation.Equiv.mk e he) s

/-- `Representation.Equiv` preserves `PaperLib.Representation.properPencilDet`. -/
theorem properPencilDet_equiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁]
    [AddCommGroup V₂] [Module R V₂] {ρ₁ : Representation R G V₁} {ρ₂ : Representation R G V₂}
    (e : Representation.Equiv ρ₁ ρ₂) (s : ι → G) (x : ι → R) :
    properPencilDet ρ₁ s x = properPencilDet ρ₂ s x := by
  rw [properPencilDet_def, properPencilDet_def, conj_apply_of_equiv e,
    OperatorPencil.properPencilDet_conj]

/-- `Representation.Equiv` preserves `PaperLib.Representation.properPencilPoly`. -/
theorem properPencilPoly_equiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁]
    [AddCommGroup V₂] [Module R V₂] {ρ₁ : Representation R G V₁} {ρ₂ : Representation R G V₂}
    (e : Representation.Equiv ρ₁ ρ₂) (s : ι → G) :
    properPencilPoly ρ₁ s = properPencilPoly ρ₂ s := by
  rw [properPencilPoly_def, properPencilPoly_def, conj_apply_of_equiv e,
    OperatorPencil.properPencilPoly_conj]

private lemma properJointSpectrum_pi {κ : Type*} {V : κ → Type*} [∀ j, AddCommGroup (V j)]
    [∀ j, Module R (V j)] (ρ : ∀ j, Representation R G (V j)) (s : ι → G) :
    properJointSpectrum (Representation.pi ρ) s = ⋃ j, properJointSpectrum (ρ j) s := by
  rw [properJointSpectrum_def, pi_comp_eq_piMap, OperatorPencil.properJointSpectrum_piMap]; rfl

private lemma properPencilDet_pi {κ : Type*} [Fintype κ] {V : κ → Type*} [∀ j, AddCommGroup (V j)]
    [∀ j, Module R (V j)] [∀ j, Module.Free R (V j)] [∀ j, Module.Finite R (V j)]
    (ρ : ∀ j, Representation R G (V j)) (s : ι → G) (x : ι → R) :
    properPencilDet (Representation.pi ρ) s x = ∏ j, properPencilDet (ρ j) s x := by
  rw [properPencilDet_def, pi_comp_eq_piMap, OperatorPencil.properPencilDet_piMap]; rfl

private lemma properPencilPoly_pi {κ : Type*} [Fintype κ] {V : κ → Type*} [∀ j, AddCommGroup (V j)]
    [∀ j, Module R (V j)] [∀ j, Module.Free R (V j)] [∀ j, Module.Finite R (V j)]
    (ρ : ∀ j, Representation R G (V j)) (s : ι → G) :
    properPencilPoly (Representation.pi ρ) s = ∏ j, properPencilPoly (ρ j) s := by
  rw [properPencilPoly_def, pi_comp_eq_piMap, OperatorPencil.properPencilPoly_piMap]; rfl

end InvarianceAndProducts
end PaperLib.Representation

namespace PaperLib.SimpleFDRepClasses
universe u v
variable {R : Type u} {M : Type v} [Ring R] [Monoid M]

/-- Chosen simple representative in `FDRep R M` of a simple isomorphism class
`S : TauCeti.SimpleFDRepClasses R M`. -/
noncomputable def repr (S : TauCeti.SimpleFDRepClasses R M) : FDRep R M :=
  (TauCeti.simpleFDRepClassesEquivSimpleClasses R M S).repr

/-- Explicit unfolding equation for `PaperLib.SimpleFDRepClasses.repr`. -/
theorem repr_def (S : TauCeti.SimpleFDRepClasses R M) :
    repr S = (TauCeti.simpleFDRepClassesEquivSimpleClasses R M S).repr := by rfl

/-- The chosen representative `repr S` of `S : TauCeti.SimpleFDRepClasses R M` is simple. -/
instance instSimpleRepr (S : TauCeti.SimpleFDRepClasses R M) : Simple (repr S) :=
  inferInstanceAs (Simple (TauCeti.simpleFDRepClassesEquivSimpleClasses R M S).repr)

/-- The chosen representative `repr (mk X)` is isomorphic to `X`. -/
noncomputable def mkReprIso (X : FDRep R M) [Simple X] :
    repr (TauCeti.SimpleFDRepClasses.mk X) ≅ X := by
  rw [repr_def]
  exact eqToIso (congrArg TauCeti.SimpleClasses.repr
      (TauCeti.simpleFDRepClassesEquivSimpleClasses_mk X)) ≪≫
    TauCeti.SimpleClasses.classOfReprIso X

@[simp, grind =] theorem mk_repr (S : TauCeti.SimpleFDRepClasses R M) :
    TauCeti.SimpleFDRepClasses.mk (repr S) = S := by
  induction S using TauCeti.SimpleFDRepClasses.ind with
  | h X _ => exact (TauCeti.SimpleFDRepClasses.mk_eq_mk_iff _ X).mpr ⟨mkReprIso X⟩

@[simp] theorem finrank_repr {k : Type u} {N : Type v} [Field k] [Monoid N]
    (S : TauCeti.SimpleFDRepClasses k N) : Module.finrank k (repr S) = S.finrank :=
  TauCeti.SimpleFDRepClasses.finrank_equiv_eq S

end PaperLib.SimpleFDRepClasses

namespace PaperLib.FDRep
universe u v

section Basic
variable {R : Type u} {G : Type v} {ι : Type*} [CommRing R] [Monoid G] [Fintype ι]

/-- Proper joint spectrum of `W : FDRep R G` along `s : ι → G`. -/
noncomputable def properJointSpectrum (W : FDRep R G) (s : ι → G) : Set (ι → R) :=
  Representation.properJointSpectrum W.ρ s

/-- Explicit unfolding equation for `PaperLib.FDRep.properJointSpectrum`. -/
theorem properJointSpectrum_def (W : FDRep R G) (s : ι → G) :
    FDRep.properJointSpectrum W s = Representation.properJointSpectrum W.ρ s := by rfl

/-- Proper pencil determinant of `W : FDRep R G` along `s : ι → G`. -/
noncomputable def properPencilDet (W : FDRep R G) (s : ι → G) (x : ι → R) : R :=
  Representation.properPencilDet W.ρ s x

/-- Explicit unfolding equation for `PaperLib.FDRep.properPencilDet`. -/
theorem properPencilDet_def (W : FDRep R G) (s : ι → G) (x : ι → R) :
    FDRep.properPencilDet W s x = Representation.properPencilDet W.ρ s x := by rfl

/-- Proper determinantal polynomial of `W : FDRep R G` along `s : ι → G`. -/
noncomputable def properPencilPoly (W : FDRep R G) (s : ι → G) : MvPolynomial ι R :=
  Representation.properPencilPoly W.ρ s

/-- Explicit unfolding equation for `PaperLib.FDRep.properPencilPoly`. -/
theorem properPencilPoly_def (W : FDRep R G) (s : ι → G) :
    FDRep.properPencilPoly W s = Representation.properPencilPoly W.ρ s := by rfl

@[simp] theorem properJointSpectrum_of {V : Type u} [AddCommGroup V] [Module R V]
    [Module.Finite R V] (ρ : Representation R G V) (s : ι → G) :
    FDRep.properJointSpectrum (FDRep.of ρ) s = Representation.properJointSpectrum ρ s := by rfl

@[simp] theorem properJointSpectrum_ofShrink {V : Type*} [AddCommGroup V] [Module R V]
    [Module.Finite R V] (ρ : Representation R G V) (s : ι → G) :
    FDRep.properJointSpectrum (FDRep.ofShrink ρ) s = Representation.properJointSpectrum ρ s :=
  Representation.properJointSpectrum_equiv (FDRep.ofShrinkEquiv ρ) s

/-- Isomorphic objects in `FDRep R G` have identical proper joint spectra. -/
theorem properJointSpectrum_iso {W₁ W₂ : FDRep R G} (i : W₁ ≅ W₂) (s : ι → G) :
    FDRep.properJointSpectrum W₁ s = FDRep.properJointSpectrum W₂ s :=
  Representation.properJointSpectrum_equiv (FDRep.isoToEquiv i) s

/-- Isomorphic objects in `FDRep R G` have identical proper pencil determinants. -/
theorem properPencilDet_iso {W₁ W₂ : FDRep R G} (i : W₁ ≅ W₂) (s : ι → G) (x : ι → R) :
    FDRep.properPencilDet W₁ s x = FDRep.properPencilDet W₂ s x :=
  Representation.properPencilDet_equiv (FDRep.isoToEquiv i) s x

/-- Isomorphic objects in `FDRep R G` have identical proper determinantal polynomials. -/
theorem properPencilPoly_iso {W₁ W₂ : FDRep R G} (i : W₁ ≅ W₂) (s : ι → G) :
    FDRep.properPencilPoly W₁ s = FDRep.properPencilPoly W₂ s :=
  Representation.properPencilPoly_equiv (FDRep.isoToEquiv i) s

private noncomputable def biprodRepEquiv (W₁ W₂ : FDRep R G) [HasBinaryBiproduct W₁ W₂] :
    Representation.Equiv (W₁ ⊞ W₂).ρ (Representation.prod W₁.ρ W₂.ρ) :=
  Representation.Equiv.mk
    { toFun := fun w ↦ ((biprod.fst : W₁ ⊞ W₂ ⟶ W₁).hom.hom.hom w,
        (biprod.snd : W₁ ⊞ W₂ ⟶ W₂).hom.hom.hom w)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp
      invFun := fun p ↦ (biprod.inl : W₁ ⟶ W₁ ⊞ W₂).hom.hom.hom p.1 +
        (biprod.inr : W₂ ⟶ W₁ ⊞ W₂).hom.hom.hom p.2
      left_inv := fun w ↦
        congrArg (fun t : (W₁ ⊞ W₂) ⟶ (W₁ ⊞ W₂) ↦ t.hom.hom.hom w)
          (biprod.total (X := W₁) (Y := W₂))
      right_inv := fun ⟨w₁, w₂⟩ ↦ by
        have h11 : (biprod.fst : W₁ ⊞ W₂ ⟶ W₁).hom.hom.hom
            ((biprod.inl : W₁ ⟶ W₁ ⊞ W₂).hom.hom.hom w₁) = w₁ :=
          congrArg (fun t : W₁ ⟶ W₁ ↦ t.hom.hom.hom w₁) (biprod.inl_fst (X := W₁) (Y := W₂))
        have h12 : (biprod.snd : W₁ ⊞ W₂ ⟶ W₂).hom.hom.hom
            ((biprod.inl : W₁ ⟶ W₁ ⊞ W₂).hom.hom.hom w₁) = 0 :=
          congrArg (fun t : W₁ ⟶ W₂ ↦ t.hom.hom.hom w₁) (biprod.inl_snd (X := W₁) (Y := W₂))
        have h21 : (biprod.fst : W₁ ⊞ W₂ ⟶ W₁).hom.hom.hom
            ((biprod.inr : W₂ ⟶ W₁ ⊞ W₂).hom.hom.hom w₂) = 0 :=
          congrArg (fun t : W₂ ⟶ W₁ ↦ t.hom.hom.hom w₂) (biprod.inr_fst (X := W₁) (Y := W₂))
        have h22 : (biprod.snd : W₁ ⊞ W₂ ⟶ W₂).hom.hom.hom
            ((biprod.inr : W₂ ⟶ W₁ ⊞ W₂).hom.hom.hom w₂) = w₂ :=
          congrArg (fun t : W₂ ⟶ W₂ ↦ t.hom.hom.hom w₂) (biprod.inr_snd (X := W₁) (Y := W₂))
        ext <;> simp [h11, h12, h21, h22] }
    fun g ↦ LinearMap.ext fun w ↦ Prod.ext
      (LinearMap.congr_fun (FDRep.hom_hom_hom_comm (biprod.fst : W₁ ⊞ W₂ ⟶ W₁) g) w)
      (LinearMap.congr_fun (FDRep.hom_hom_hom_comm (biprod.snd : W₁ ⊞ W₂ ⟶ W₂) g) w)

private noncomputable def biproductRepEquiv {κ : Type*} [Finite κ] (F : κ → FDRep R G)
    [HasBiproduct F] : Representation.Equiv (⨁ F).ρ (Representation.pi fun j ↦ (F j).ρ) := by
  classical
  let _ := Fintype.ofFinite κ
  refine Representation.Equiv.mk
    { toFun := fun w j ↦ (biproduct.π F j).hom.hom.hom w
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp
      invFun := fun u ↦ ∑ j, (biproduct.ι F j).hom.hom.hom (u j)
      left_inv := fun w ↦ by
        let B : FDRep R G := ⨁ F
        let ev : (B ⟶ B) →+ B.V :=
          { toFun := fun t ↦ t.hom.hom.hom w, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        have h := congrArg ev (biproduct.total (f := F))
        rw [map_sum] at h; exact h
      right_inv := fun u ↦ funext fun k ↦ by
        dsimp only; rw [map_sum]
        have hterm (j : κ) :
            (biproduct.π F k).hom.hom.hom ((biproduct.ι F j).hom.hom.hom (u j)) =
              if j = k then u k else 0 := by
          by_cases hjk : j = k
          · subst hjk; simp only [↓reduceIte]
            exact congrArg (fun t : F j ⟶ F j ↦ t.hom.hom.hom (u j)) (biproduct.ι_π_self F j)
          · simp only [hjk, ↓reduceIte]
            exact congrArg (fun t : F j ⟶ F k ↦ t.hom.hom.hom (u j)) (biproduct.ι_π_ne F hjk)
        simp [hterm] }
    fun g ↦ LinearMap.ext fun w ↦ funext fun j ↦ by
      simp only [LinearMap.comp_apply, Representation.pi_apply]
      exact LinearMap.congr_fun (FDRep.hom_hom_hom_comm (biproduct.π F j) g) w

/-- `PaperLib.FDRep.properJointSpectrum` distributes as union across binary biproducts
`W₁ ⊞ W₂`. -/
theorem properJointSpectrum_biprod (W₁ W₂ : FDRep R G) [HasBinaryBiproduct W₁ W₂] (s : ι → G) :
    FDRep.properJointSpectrum (W₁ ⊞ W₂) s =
      FDRep.properJointSpectrum W₁ s ∪ FDRep.properJointSpectrum W₂ s := by
  have h : (fun i ↦ (Representation.prod W₁.ρ W₂.ρ) (s i)) =
      fun i ↦ (W₁.ρ (s i)).prodMap (W₂.ρ (s i)) := rfl
  rw [properJointSpectrum_def, Representation.properJointSpectrum_equiv (biprodRepEquiv W₁ W₂),
    Representation.properJointSpectrum_def, h, OperatorPencil.properJointSpectrum_prodMap]; rfl

/-- `PaperLib.FDRep.properJointSpectrum` distributes as indexed union across finite biproducts
`⨁ F`. -/
theorem properJointSpectrum_biproduct {κ : Type*} [Finite κ] (F : κ → FDRep R G) [HasBiproduct F]
    (s : ι → G) :
    FDRep.properJointSpectrum (⨁ F) s = ⋃ j, FDRep.properJointSpectrum (F j) s := by
  rw [properJointSpectrum_def, Representation.properJointSpectrum_equiv (biproductRepEquiv F),
    Representation.properJointSpectrum_pi]; simp_rw [← properJointSpectrum_def]

end Basic

section FieldBiproducts
variable {𝕜 : Type u} {G : Type v} {ι : Type*} [Field 𝕜] [Monoid G] [Fintype ι]

/-- `PaperLib.FDRep.properPencilDet` multiplies across binary biproducts `W₁ ⊞ W₂`. -/
theorem properPencilDet_biprod (W₁ W₂ : FDRep 𝕜 G) (s : ι → G) (x : ι → 𝕜) :
    FDRep.properPencilDet (W₁ ⊞ W₂) s x =
      FDRep.properPencilDet W₁ s x * FDRep.properPencilDet W₂ s x := by
  have h : (fun i ↦ (Representation.prod W₁.ρ W₂.ρ) (s i)) =
      fun i ↦ (W₁.ρ (s i)).prodMap (W₂.ρ (s i)) := rfl
  rw [properPencilDet_def, Representation.properPencilDet_equiv (biprodRepEquiv W₁ W₂),
    Representation.properPencilDet_def, h, OperatorPencil.properPencilDet_prodMap]; rfl

/-- `PaperLib.FDRep.properPencilPoly` multiplies across binary biproducts `W₁ ⊞ W₂`. -/
theorem properPencilPoly_biprod (W₁ W₂ : FDRep 𝕜 G) (s : ι → G) :
    FDRep.properPencilPoly (W₁ ⊞ W₂) s =
      FDRep.properPencilPoly W₁ s * FDRep.properPencilPoly W₂ s := by
  have h : (fun i ↦ (Representation.prod W₁.ρ W₂.ρ) (s i)) =
      fun i ↦ (W₁.ρ (s i)).prodMap (W₂.ρ (s i)) := rfl
  rw [properPencilPoly_def, Representation.properPencilPoly_equiv (biprodRepEquiv W₁ W₂),
    Representation.properPencilPoly_def, h, OperatorPencil.properPencilPoly_prodMap]; rfl

/-- `PaperLib.FDRep.properPencilDet` multiplies across finite biproducts `⨁ F`. -/
theorem properPencilDet_biproduct {κ : Type*} [Fintype κ] (F : κ → FDRep 𝕜 G) [HasBiproduct F]
    (s : ι → G) (x : ι → 𝕜) :
    FDRep.properPencilDet (⨁ F) s x = ∏ j, FDRep.properPencilDet (F j) s x := by
  rw [properPencilDet_def, Representation.properPencilDet_equiv (biproductRepEquiv F),
    Representation.properPencilDet_pi]; simp_rw [← properPencilDet_def]

/-- `PaperLib.FDRep.properPencilPoly` multiplies across finite biproducts `⨁ F`. -/
theorem properPencilPoly_biproduct {κ : Type*} [Fintype κ] (F : κ → FDRep 𝕜 G) [HasBiproduct F]
    (s : ι → G) :
    FDRep.properPencilPoly (⨁ F) s = ∏ j, FDRep.properPencilPoly (F j) s := by
  rw [properPencilPoly_def, Representation.properPencilPoly_equiv (biproductRepEquiv F),
    Representation.properPencilPoly_pi]; simp_rw [← properPencilPoly_def]

end FieldBiproducts

section SemisimpleDecomposition

/-- **Maschke constituent union formula (`NeZero` form)**: when `G` is a finite group with
`(Nat.card G : 𝕜) ≠ 0`, `PaperLib.FDRep.properJointSpectrum W s` is the union of
`PaperLib.FDRep.properJointSpectrum (SimpleFDRepClasses.repr S) s` over all simple classes `S`
with `0 < Module.finrank 𝕜 (SimpleFDRepClasses.repr S ⟶ W)`. -/
theorem properJointSpectrum_eq_biUnion_simpleFDRepClasses_of_neZero
    {𝕜 : Type u} {G : Type v} {ι : Type*} [Field 𝕜] [Group G]
    [NeZero (Nat.card G : 𝕜)] [Fintype ι] (W : FDRep 𝕜 G) (s : ι → G) :
    FDRep.properJointSpectrum W s =
      ⋃ (S : TauCeti.SimpleFDRepClasses 𝕜 G)
        (_ : 0 < Module.finrank 𝕜 (SimpleFDRepClasses.repr S ⟶ W)),
        FDRep.properJointSpectrum (SimpleFDRepClasses.repr S) s := by
  obtain ⟨κ, hκ, f, hf, hbf, ⟨e⟩⟩ := FDRep.exists_biproduct_simples W
  let _ := hκ; let _ := hf; let _ := hbf
  rw [properJointSpectrum_iso e s, properJointSpectrum_biproduct f s]
  ext x; simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    let S := TauCeti.SimpleFDRepClasses.mk (f j)
    have hiso : SimpleFDRepClasses.repr S ≅ f j := SimpleFDRepClasses.mkReprIso (f j)
    refine ⟨S, Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨hiso.hom ≫ biproduct.ι f j ≫ e.inv, fun h0 ↦ ?_⟩,
      (properJointSpectrum_iso hiso s).symm ▸ hj⟩
    exact TauCeti.biproduct_ι_comp_inv_ne_zero e j
      ((Iso.cancel_iso_hom_left hiso _ 0).mp (by simpa using h0))
  · rintro ⟨S, hpos, hx⟩
    obtain ⟨φ, hφ⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    obtain ⟨j, hj⟩ : ∃ j, φ ≫ e.hom ≫ biproduct.π f j ≠ 0 := by
      by_contra! hall
      exact hφ <| (cancel_mono e.hom).mp <| biproduct.hom_ext _ _ fun j ↦ by simpa using hall j
    have _ : IsIso (φ ≫ e.hom ≫ biproduct.π f j) := isIso_of_hom_simple hj
    exact ⟨j, properJointSpectrum_iso (asIso (φ ≫ e.hom ≫ biproduct.π f j)) s ▸ hx⟩

/-- **Semisimple constituent decomposition (`CharZero` form)**: over any characteristic-zero field
`𝕜` and finite group `G`, `PaperLib.FDRep.properJointSpectrum W s` equals the union of
`PaperLib.FDRep.properJointSpectrum (SimpleFDRepClasses.repr S) s` over all simple classes `S`
occurring in `W`. -/
theorem properJointSpectrum_eq_biUnion_simpleFDRepClasses
    {𝕜 : Type u} {G : Type v} {ι : Type*} [Field 𝕜] [CharZero 𝕜] [Group G] [Finite G] [Fintype ι]
    (W : FDRep 𝕜 G) (s : ι → G) :
    FDRep.properJointSpectrum W s =
      ⋃ (S : TauCeti.SimpleFDRepClasses 𝕜 G)
        (_ : 0 < Module.finrank 𝕜 (SimpleFDRepClasses.repr S ⟶ W)),
        FDRep.properJointSpectrum (SimpleFDRepClasses.repr S) s := by
  have : NeZero (Nat.card G : 𝕜) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  exact properJointSpectrum_eq_biUnion_simpleFDRepClasses_of_neZero W s

/-- **Algebraically closed determinantal polynomial factorization (`finprod` form)**: over an
algebraically closed field `𝕜` with `(Nat.card G : 𝕜) ≠ 0`, `PaperLib.FDRep.properPencilPoly W s`
factors over `TauCeti.SimpleFDRepClasses 𝕜 G` with exponent
`Module.finrank 𝕜 (SimpleFDRepClasses.repr S ⟶ W)`. -/
theorem properPencilPoly_eq_finprod_simpleFDRepClasses
    {𝕜 : Type u} {G : Type v} {ι : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [Group G]
    [NeZero (Nat.card G : 𝕜)] [Fintype ι] (W : FDRep 𝕜 G) (s : ι → G) :
    FDRep.properPencilPoly W s =
      ∏ᶠ S : TauCeti.SimpleFDRepClasses 𝕜 G,
        FDRep.properPencilPoly (SimpleFDRepClasses.repr S) s ^
          Module.finrank 𝕜 (SimpleFDRepClasses.repr S ⟶ W) := by
  classical
  let _ : Fintype (TauCeti.SimpleFDRepClasses 𝕜 G) := Fintype.ofFinite _
  rw [finprod_eq_prod_of_fintype]
  obtain ⟨κ, hκ, f, hf, hbf, ⟨e⟩⟩ := FDRep.exists_biproduct_simples W
  let _ := hκ; let _ := hf; let _ := hbf
  rw [properPencilPoly_iso e s, properPencilPoly_biproduct f s]
  have hterm (j : κ) : FDRep.properPencilPoly (f j) s =
      FDRep.properPencilPoly (SimpleFDRepClasses.repr (TauCeti.SimpleFDRepClasses.mk (f j))) s :=
    (properPencilPoly_iso (SimpleFDRepClasses.mkReprIso (f j)) s).symm
  simp_rw [hterm]
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun j ↦ TauCeti.SimpleFDRepClasses.mk (f j))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun S _ ↦ ?_
  have hcongr : (∏ i ∈ Finset.univ.filter (fun j ↦ TauCeti.SimpleFDRepClasses.mk (f j) = S),
        FDRep.properPencilPoly
          (SimpleFDRepClasses.repr (TauCeti.SimpleFDRepClasses.mk (f i))) s) =
      ∏ _i ∈ Finset.univ.filter (fun j ↦ TauCeti.SimpleFDRepClasses.mk (f j) = S),
        FDRep.properPencilPoly (SimpleFDRepClasses.repr S) s :=
    Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hcongr, Finset.prod_const]
  congr 1
  rw [TauCeti.finrank_hom_simple_eq_simpleMultiplicities 𝕜 (SimpleFDRepClasses.repr S) W,
    TauCeti.simpleMultiplicities_apply_classOf_eq_sum f e (SimpleFDRepClasses.repr S),
    Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : (TauCeti.SimpleFDRepClasses.mk (f j) = S) ↔
      Nonempty (SimpleFDRepClasses.repr S ≅ f j) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← h]; exact ⟨SimpleFDRepClasses.mkReprIso (f j)⟩
    · rcases h with ⟨i⟩
      rw [← SimpleFDRepClasses.mk_repr S, TauCeti.SimpleFDRepClasses.mk_eq_mk_iff]
      exact ⟨i.symm⟩
  exact if_congr hiff rfl rfl

end SemisimpleDecomposition
end PaperLib.FDRep

/-! ### 6. Concrete `2 × 2` complex separation benchmarks -/

namespace PaperLib.OperatorPencil

/-- The `2 × 2` complex diagonal involution `diag(1, -1)` as an endomorphism of `Fin 2 → ℂ`. -/
noncomputable def diagInvolutionPos : Module.End ℂ (Fin 2 → ℂ) :=
  Matrix.toLin' (Matrix.diagonal ![1, -1])

/-- The `2 × 2` complex diagonal involution `diag(-1, 1)` as an endomorphism of `Fin 2 → ℂ`. -/
noncomputable def diagInvolutionNeg : Module.End ℂ (Fin 2 → ℂ) :=
  Matrix.toLin' (Matrix.diagonal ![-1, 1])

/-- The `2 × 2` Pauli reflection `[[0, 1], [1, 0]]` on `Fin 2 → ℂ`. -/
noncomputable def pauliReflectionX : Module.End ℂ (Fin 2 → ℂ) :=
  Matrix.toLin' (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℂ) else 1)

/-- The `2 × 2` Pauli reflection `[[0, i], [-i, 0]]` on `Fin 2 → ℂ`. -/
noncomputable def pauliReflectionY : Module.End ℂ (Fin 2 → ℂ) :=
  Matrix.toLin' (Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 1 then Complex.I else if i = 1 ∧ j = 0 then -Complex.I else 0)

/-- Determinantal polynomial of `![diagInvolutionPos, diagInvolutionNeg]`. -/
theorem properPencilPoly_diagInvolutions :
    properPencilPoly ![diagInvolutionPos, diagInvolutionNeg] =
      1 - (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 := by
  have hd : (![diagInvolutionPos, diagInvolutionNeg] : Fin 2 → Module.End ℂ (Fin 2 → ℂ)) =
      fun i ↦ Matrix.toLin' (Matrix.diagonal (![![1, -1], ![-1, 1]] i)) := by
    funext i; fin_cases i <;> rfl
  rw [hd, properPencilPoly_diagonal, Fin.prod_univ_two]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_neg]; ring

/-- The proper joint spectrum of `![diagInvolutionPos, diagInvolutionNeg]` is the union of the two
parallel affine lines `x 0 - x 1 = 1` and `x 1 - x 0 = 1`. -/
theorem properJointSpectrum_diagInvolutions :
    properJointSpectrum (R := ℂ) ![diagInvolutionPos, diagInvolutionNeg] =
      {x : Fin 2 → ℂ | x 0 - x 1 = 1 ∨ x 1 - x 0 = 1} := by
  ext x
  rw [mem_properJointSpectrum_end_iff, ← aeval_properPencilPoly, properPencilPoly_diagInvolutions]
  simp only [map_sub, map_one, map_pow, MvPolynomial.aeval_X, Set.mem_ofPred_eq]
  have hfac : (1 : ℂ) - (x 0 - x 1) ^ 2 = (x 0 - x 1 - 1) * (x 1 - x 0 - 1) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Determinantal polynomial of the non-commuting Pauli reflections
`![pauliReflectionX, pauliReflectionY]`. -/
theorem properPencilPoly_pauliReflections :
    properPencilPoly ![pauliReflectionX, pauliReflectionY] =
      1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 := by
  let M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![Matrix.of (fun i j : Fin 2 ↦ if i = j then (0 : ℂ) else 1),
      Matrix.of (fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then Complex.I else if i = 1 ∧ j = 0 then -Complex.I else 0)]
  have hM : (![pauliReflectionX, pauliReflectionY] : Fin 2 → Module.End ℂ (Fin 2 → ℂ)) =
      fun k ↦ Matrix.toLin' (M k) := by funext k; fin_cases k <;> rfl
  let P : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ) := properPencil
    (fun i ↦ (M i).map MvPolynomial.C) (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℂ)
  rw [hM, properPencilPoly_toLin']; change P.det = _; rw [Matrix.det_fin_two]
  have h00 : P 0 0 = -1 := by simp [P, M, properPencil_def, linearPencil_def, Fin.sum_univ_two]
  have h11 : P 1 1 = -1 := by simp [P, M, properPencil_def, linearPencil_def, Fin.sum_univ_two]
  have h01 : P 0 1 = MvPolynomial.X 0 + MvPolynomial.X 1 * MvPolynomial.C Complex.I := by
    simp [P, M, properPencil_def, linearPencil_def, Fin.sum_univ_two, smul_eq_mul]
  have h10 : P 1 0 = MvPolynomial.X 0 - MvPolynomial.X 1 * MvPolynomial.C Complex.I := by
    simp [P, M, properPencil_def, linearPencil_def, Fin.sum_univ_two, smul_eq_mul, sub_eq_add_neg]
  have hI : (MvPolynomial.C Complex.I : MvPolynomial (Fin 2) ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  rw [h00, h11, h01, h10]; linear_combination (MvPolynomial.X (1 : Fin 2) ^ 2) * hI

/-- The proper joint spectrum of `![pauliReflectionX, pauliReflectionY]` is the complex unit circle
`{x | x 0 ^ 2 + x 1 ^ 2 = 1}`. -/
theorem properJointSpectrum_pauliReflections :
    properJointSpectrum (R := ℂ) ![pauliReflectionX, pauliReflectionY] =
      {x : Fin 2 → ℂ | x 0 ^ 2 + x 1 ^ 2 = 1} := by
  ext x
  rw [mem_properJointSpectrum_end_iff, ← aeval_properPencilPoly, properPencilPoly_pauliReflections]
  simp only [map_sub, map_one, map_pow, MvPolynomial.aeval_X, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

/-- Separation benchmark: the proper joint spectrum of `![pauliReflectionX, pauliReflectionY]`
differs from that of `![diagInvolutionPos, diagInvolutionNeg]`. -/
theorem properJointSpectrum_pauliReflections_ne_diagInvolutions :
    properJointSpectrum (R := ℂ) ![pauliReflectionX, pauliReflectionY] ≠
      properJointSpectrum (R := ℂ) ![diagInvolutionPos, diagInvolutionNeg] := by
  intro h
  have hmem : (![(3 / 5 : ℂ), (4 / 5 : ℂ)] : Fin 2 → ℂ) ∈
      properJointSpectrum (R := ℂ) ![pauliReflectionX, pauliReflectionY] := by
    rw [properJointSpectrum_pauliReflections]; norm_num
  rw [h, properJointSpectrum_diagInvolutions] at hmem; norm_num at hmem

/-- The proper joint spectrum of `![diagInvolutionPos, diagInvolutionNeg]` is Zariski-reducible in
`Fin 2 → ℂ`. -/
theorem not_isIrreducible_affineZariski_diagInvolutions :
    ¬ @IsIrreducible (Fin 2 → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2))
      (properJointSpectrum ![diagInvolutionPos, diagInvolutionNeg]) := by
  rw [properJointSpectrum_diagInvolutions,
    AlgebraicGeometry.isIrreducible_affineZariski_iff_isPrime_vanishingIdeal]
  intro hprime
  have hmul : (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1 - 1) *
        (MvPolynomial.X 1 - MvPolynomial.X 0 - 1) ∈
      MvPolynomial.vanishingIdeal ℂ {x : Fin 2 → ℂ | x 0 - x 1 = 1 ∨ x 1 - x 0 = 1} := by
    intro x hx; rcases hx with hx | hx <;> simp [map_mul, sub_eq_zero.mpr hx]
  rcases hprime.mem_or_mem hmul with h1 | h2
  · have h0 := h1 ![0, 1] (by simp); norm_num at h0
  · have h0 := h2 ![1, 0] (by simp); norm_num at h0

/-- The proper joint spectrum of `![pauliReflectionX, pauliReflectionY]` (the complex unit circle)
is Zariski-irreducible in `Fin 2 → ℂ`. -/
theorem isIrreducible_affineZariski_pauliReflections :
    @IsIrreducible (Fin 2 → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2))
      (properJointSpectrum ![pauliReflectionX, pauliReflectionY]) := by
  rw [properJointSpectrum_pauliReflections,
    AlgebraicGeometry.isIrreducible_affineZariski_iff_isPrime_vanishingIdeal, Ideal.isPrime_iff]
  let S : Set (Fin 2 → ℂ) := {x | x 0 ^ 2 + x 1 ^ 2 = 1}
  refine ⟨fun htop ↦ ?_, fun {p q} hpq ↦ ?_⟩
  · have h1 : (1 : MvPolynomial (Fin 2) ℂ) ∈ MvPolynomial.vanishingIdeal ℂ S :=
      htop ▸ Submodule.mem_top
    simpa using h1 ![1, 0] (by simp [S])
  · by_contra hnot
    rw [not_or] at hnot
    simp only [MvPolynomial.mem_vanishingIdeal_iff, not_forall] at hnot
    obtain ⟨⟨x₁, hx₁, hpx₁⟩, ⟨x₂, hx₂, hqx₂⟩⟩ := hnot
    let γ : ℂ → Fin 2 → ℂ := fun u ↦ ![(u + u⁻¹) / 2, -Complex.I / 2 * (u - u⁻¹)]
    have hγ_mem {u : ℂ} (hu : u ≠ 0) : γ u ∈ S := by
      change ((u + u⁻¹) / 2) ^ 2 + (-Complex.I / 2 * (u - u⁻¹)) ^ 2 = 1
      have hI2 : (-Complex.I / 2) ^ 2 = (-1 : ℂ) / 4 := by
        rw [div_pow, neg_sq, Complex.I_sq]; norm_num
      rw [mul_pow, hI2]; field_simp [hu]; ring
    have hγ_surj {x : Fin 2 → ℂ} (hx : x ∈ S) : ∃ u : ℂ, u ≠ 0 ∧ γ u = x := by
      have hx' : x 0 ^ 2 + x 1 ^ 2 = 1 := hx
      have hprod : (x 0 + Complex.I * x 1) * (x 0 - Complex.I * x 1) = 1 := by
        rw [← sq_sub_sq, mul_pow, Complex.I_sq]; linear_combination hx'
      have hu : x 0 + Complex.I * x 1 ≠ 0 := left_ne_zero_of_mul_eq_one hprod
      have hinv : (x 0 + Complex.I * x 1)⁻¹ = x 0 - Complex.I * x 1 :=
        inv_eq_of_mul_eq_one_right hprod
      refine ⟨x 0 + Complex.I * x 1, hu, funext fun k ↦ ?_⟩
      fin_cases k
      · dsimp [γ]; rw [hinv]; ring
      · dsimp [γ]; rw [hinv]; linear_combination -x 1 * Complex.I_sq
    let clearPoly (r : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
      ∑ m ∈ r.support, Polynomial.C (r.coeff m) *
        (Polynomial.C (1 / 2 : ℂ) * (Polynomial.X ^ 2 + 1)) ^ m 0 *
        (Polynomial.C (-Complex.I / 2) * (Polynomial.X ^ 2 - 1)) ^ m 1 *
        Polynomial.X ^ (r.totalDegree - m 0 - m 1)
    have hclear (r : MvPolynomial (Fin 2) ℂ) {u : ℂ} (hu : u ≠ 0) :
        (clearPoly r).eval u = u ^ r.totalDegree * MvPolynomial.aeval (γ u) r := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
      dsimp only [clearPoly]; rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Polynomial.coe_evalRingHom, Fin.prod_univ_two]
      have hdeg : m 0 + m 1 ≤ r.totalDegree := by
        simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using MvPolynomial.le_totalDegree hm
      have hsplit : u ^ r.totalDegree = u ^ m 0 * u ^ m 1 * u ^ (r.totalDegree - m 0 - m 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hf0 : u ^ m 0 * ((u + u⁻¹) / 2) ^ m 0 = (1 / 2 * (u ^ 2 + 1)) ^ m 0 := by
        rw [← mul_pow]; congr 1; field_simp [hu]
      have hf1 : u ^ m 1 * (-Complex.I / 2 * (u - u⁻¹)) ^ m 1 =
          (-Complex.I / 2 * (u ^ 2 - 1)) ^ m 1 := by
        rw [← mul_pow]; congr 1; field_simp [hu]
      simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one, Algebra.algebraMap_self, RingHom.id_apply]
      rw [← hf0, ← hf1, hsplit]; ring
    obtain ⟨u₁, hu₁, rfl⟩ := hγ_surj hx₁
    obtain ⟨u₂, hu₂, rfl⟩ := hγ_surj hx₂
    have hP0 : clearPoly p ≠ 0 :=
      fun h0 ↦ mul_ne_zero (pow_ne_zero _ hu₁) hpx₁ (by simpa [h0] using hclear p hu₁)
    have hQ0 : clearPoly q ≠ 0 :=
      fun h0 ↦ mul_ne_zero (pow_ne_zero _ hu₂) hqx₂ (by simpa [h0] using hclear q hu₂)
    exact (mul_ne_zero hP0 hQ0) <| Polynomial.eq_zero_of_infinite_isRoot _ <|
      (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono fun u hu ↦ by
        change Polynomial.IsRoot (clearPoly p * clearPoly q) u
        rw [Polynomial.IsRoot.def, Polynomial.eval_mul, hclear p hu.2, hclear q hu.2]
        have hvan : MvPolynomial.aeval (γ u) (p * q) = 0 := hpq (γ u) (hγ_mem hu.2)
        rw [map_mul] at hvan
        linear_combination (u ^ p.totalDegree * u ^ q.totalDegree) * hvan

end PaperLib.OperatorPencil

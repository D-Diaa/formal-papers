module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Basic
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Comparison
public import PaperLib.GroupTheory.AffineWeyl.Action
import TauCeti.Algebra.AlgebraicGroup.Chevalley.SimplyConnected
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Geck.Basic
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Weyl
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Center
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Equivariance
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Coroot
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Generation
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Elementary
import TauCeti.Algebra.AlgebraicGroup.Chevalley.HomExt
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Weyl.Basic
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Borel
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Positive.Basic
import TauCeti.Algebra.CharP.Frobenius.Fixed
import TauCeti.LinearAlgebra.Span.IntegralDescent
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.GeckLattice.Weyl.Action
import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Quotient
import Mathlib.Algebra.CharP.Quotient

/-!
# Coordinate Weights, Frobenius Sublattices, and Affine Weyl Span Bridges

This module bridges the coordinate-weight span of a Chevalley datum `D` (`D.coordinateWeight`),
its weight lattice `D.weightLattice` under `D.weightLatticeEmbedding`, the `p ^ k`-scaled
Frobenius weight sublattices `frobeniusWeightSublattice D p k` (equal to pointwise `ℤ`-scaling
`((p ^ k : ℕ) : ℤ) • D.weightLattice` rather than additive `nsmul`), the Weyl-group action on
weight and Frobenius sublattices, and integral span invariance under the linear part
`AffineWeyl.reflA n 0` of the affine Weyl action on `Fin (n + 1) → ℝ`.

All results are proved under standard Lean axioms without introducing additional axioms or stubs.

## Main definitions

* `RepresentationTheory.ChevalleyAffineWeylInterop.coordinateWeightLinearEquivWeightLattice`:
  the `ℤ`-linear equivalence `(Fin t.rank → ℤ) ≃ₗ[ℤ] D.weightLattice` sending `D.coordinateWeight j`
  to `⟨D.weight j, D.weight_mem_weightLattice j⟩`.
* `RepresentationTheory.ChevalleyAffineWeylInterop.frobeniusWeightSublattice`:
  the `p ^ k`-scaled integral sublattice spanned by `(p ^ k : ℕ) • D.weight j`.

## Main results

* `coordinateWeight_span_eq_weightLattice_simp`, `rootSpan_le_weightLattice`,
  `coordinateRoot_span_le_coordinateWeight_span`, and weight-lattice inclusion transport along
  `D.weightLatticeInclusion E h`.
* `frobenius_weightLattice_pScaling_simp`, `frobeniusWeightSublattice_eq_map_coordinateWeight`,
  divisibility and exponent laws (`frobeniusWeightSublattice_le_of_dvd`,
  `frobeniusWeightSublattice_zero`, `frobeniusWeightSublattice_add`), torus-annihilator and
  character-map bridges for `D.frobenius`, `D.fullWeightTorusRestriction`, and iterated powers
  `(D.frobenius p k A) ^ m`.
* `weylGroup_smul_mem_weightLattice`, `map_weightHom_weightLattice_eq`,
  `map_weightHom_frobeniusWeightSublattice_eq`, `span_weylOrbit_weight_eq_weightLattice`,
  `affineWeyl_span_image_reflA_intSpan`, `affineWeyl_span_image_reflA_pScaling_intSpan`,
  `affineWeyl_span_applyWordA_mem_pScaling_intSpan`, and `affineWeyl_span_rationalDescent_reflA`.
* `typeA2AffineWeyl_frobenius_witness` and `typeA2AffineWeyl_geck_inclusion_witness`: concrete
  rank-2 witnesses for `DynkinType.A 2` over `Polynomial (ZMod 3)`, `ZMod 3`, `ZMod 7`, a
  non-reduced characteristic-3 quotient ring, `AffineWeyl.reflA 2` on `Fin 3 → ℝ`, and
  `geckChevalleyDatum`.
-/

public section

namespace RepresentationTheory.ChevalleyAffineWeylInterop

open TauCeti TauCeti.DynkinType
open scoped Pointwise

/-! ### Section 1: Coordinate-Weight Span, Root Span, and Inclusion Transport -/

section CoordinateWeight

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- Reconstructing the coordinate-weight span through `D.weightLatticeEmbedding` recovers
`D.weightLattice`. -/
theorem coordinateWeight_span_eq_weightLattice_simp :
    (Submodule.span ℤ (Set.range D.coordinateWeight)).map D.weightLatticeEmbedding =
      D.weightLattice := by
  rw [D.span_range_coordinateWeight_eq_top, Submodule.map_top, D.range_weightLatticeEmbedding]

/-- The `ℤ`-linear equivalence `(Fin t.rank → ℤ) ≃ₗ[ℤ] D.weightLattice` induced by
`D.weightLatticeBasis`, sending `D.coordinateWeight j` to
`⟨D.weight j, D.weight_mem_weightLattice j⟩`. -/
noncomputable def coordinateWeightLinearEquivWeightLattice :
    (Fin t.rank → ℤ) ≃ₗ[ℤ] D.weightLattice :=
  D.weightLatticeBasis.equivFun.symm

/-- Definitional unfolding of `coordinateWeightLinearEquivWeightLattice`. -/
theorem coordinateWeightLinearEquivWeightLattice_def :
    coordinateWeightLinearEquivWeightLattice D = D.weightLatticeBasis.equivFun.symm :=
  (rfl)

/-- Applying `coordinateWeightLinearEquivWeightLattice` yields the linear combination of
`D.weightLatticeBasis` with the given coordinates. -/
@[grind =]
theorem coordinateWeightLinearEquivWeightLattice_apply (x : Fin t.rank → ℤ) :
    coordinateWeightLinearEquivWeightLattice D x =
      ∑ i, x i • D.weightLatticeBasis i := by
  rw [coordinateWeightLinearEquivWeightLattice_def, Module.Basis.equivFun_symm_apply]

/-- The inverse of `coordinateWeightLinearEquivWeightLattice` takes coordinates in
`D.weightLatticeBasis`. -/
@[grind =]
theorem coordinateWeightLinearEquivWeightLattice_symm_apply (μ : D.weightLattice) :
    (coordinateWeightLinearEquivWeightLattice D).symm μ =
      D.weightLatticeBasis.repr μ := by
  ext i
  rw [coordinateWeightLinearEquivWeightLattice_def, LinearEquiv.symm_symm,
    Module.Basis.equivFun_apply]

/-- `coordinateWeightLinearEquivWeightLattice` sends each coordinate weight to its weight. -/
@[simp]
theorem coordinateWeightLinearEquivWeightLattice_coordinateWeight (j : Fin D.dim) :
    coordinateWeightLinearEquivWeightLattice D (D.coordinateWeight j) =
      ⟨D.weight j, D.weight_mem_weightLattice j⟩ := by
  apply Subtype.ext
  rw [coordinateWeightLinearEquivWeightLattice_apply, Submodule.coe_sum]
  simpa only [Submodule.coe_smul] using D.sum_coordinateWeight_smul j

/-- The inverse of `coordinateWeightLinearEquivWeightLattice` sends each weight to its
coordinate weight. -/
@[simp]
theorem coordinateWeightLinearEquivWeightLattice_symm_weight (j : Fin D.dim) :
    (coordinateWeightLinearEquivWeightLattice D).symm
        ⟨D.weight j, D.weight_mem_weightLattice j⟩ =
      D.coordinateWeight j := by
  rw [coordinateWeightLinearEquivWeightLattice_symm_apply, ChevalleyDatum.coordinateWeight_def]

/-- Coercing `coordinateWeightLinearEquivWeightLattice D x` to `Fin t.rank → ℤ` agrees with
`D.weightLatticeEmbedding x`. -/
@[simp]
theorem coordinateWeight_coe_linearEquiv_weightLattice (x : Fin t.rank → ℤ) :
    (coordinateWeightLinearEquivWeightLattice D x : Fin t.rank → ℤ) =
      D.weightLatticeEmbedding x := by
  have hx : (D.weightLatticeBasis.repr (D.weightLatticeBasis.equivFun.symm x) :
      Fin t.rank → ℤ) = x := by
    ext i
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  rw [coordinateWeightLinearEquivWeightLattice_def,
    ← D.weightLatticeEmbedding_repr (D.weightLatticeBasis.equivFun.symm x)]
  exact congrArg D.weightLatticeEmbedding hx

/-- Every integral linear combination of roots of `t.simplyConnectedRootDatum ht` belongs to
`D.weightLattice`. -/
theorem rootSpan_le_weightLattice :
    (t.simplyConnectedRootDatum ht).rootSpan ℤ ≤ D.weightLattice := by
  refine Submodule.span_le.mpr ?_
  rintro μ ⟨γ, rfl⟩
  exact D.root_mem_weightLattice γ

/-- The coordinate-root span is contained in the coordinate-weight span. -/
theorem coordinateRoot_span_le_coordinateWeight_span :
    Submodule.span ℤ (Set.range D.coordinateRoot) ≤
      Submodule.span ℤ (Set.range D.coordinateWeight) := by
  rw [D.span_range_coordinateWeight_eq_top]
  exact le_top

/-- Under `D.weightLatticeEmbedding`, the span of `D.coordinateRoot` maps onto the root span of
`t.simplyConnectedRootDatum ht`. -/
theorem coordinateWeight_rootSpan_eq_map_coordinateRoot :
    (Submodule.span ℤ (Set.range D.coordinateRoot)).map D.weightLatticeEmbedding =
      (t.simplyConnectedRootDatum ht).rootSpan ℤ := by
  rw [Submodule.map_span, ← Set.range_comp]
  have hcomp : D.weightLatticeEmbedding ∘ D.coordinateRoot =
      (t.simplyConnectedRootDatum ht).root := by
    funext γ
    rw [Function.comp_apply, ChevalleyDatum.coordinateRoot_def, D.weightLatticeEmbedding_repr]
  rw [hcomp]

/-- Transport of `weightLatticeEmbedding` across an inclusion `E.weightLattice ≤ D.weightLattice`
via `D.weightLatticeInclusion E h`. -/
theorem coordinateWeight_weightLatticeInclusion_comp (E : ChevalleyDatum t ht)
    (h : E.weightLattice ≤ D.weightLattice) :
    D.weightLatticeEmbedding ∘ₗ D.weightLatticeInclusion E h = E.weightLatticeEmbedding := by
  apply LinearMap.ext
  intro x
  obtain ⟨μ, rfl⟩ := E.weightLatticeBasis.equivFun.surjective x
  have hrep : E.weightLatticeBasis.equivFun μ = E.weightLatticeBasis.repr μ := by
    ext i
    rw [Module.Basis.equivFun_apply]
  rw [hrep]
  simp only [LinearMap.coe_comp, Function.comp_apply,
    ChevalleyDatum.weightLatticeInclusion_repr, ChevalleyDatum.weightLatticeEmbedding_repr,
    Submodule.coe_inclusion]

/-- Under `D.weightLatticeInclusion E h`, the coordinate-weight span of `E` maps to the
comap of `E.weightLattice` along `D.weightLatticeEmbedding`. -/
theorem coordinateWeight_span_map_weightLatticeInclusion (E : ChevalleyDatum t ht)
    (h : E.weightLattice ≤ D.weightLattice) :
    (Submodule.span ℤ (Set.range E.coordinateWeight)).map (D.weightLatticeInclusion E h) =
      Submodule.comap D.weightLatticeEmbedding E.weightLattice := by
  rw [E.span_range_coordinateWeight_eq_top, Submodule.map_top]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [Submodule.mem_comap, ← LinearMap.comp_apply,
      coordinateWeight_weightLatticeInclusion_comp D E h, ← E.range_weightLatticeEmbedding]
    exact LinearMap.mem_range_self E.weightLatticeEmbedding y
  · intro hx
    rw [Submodule.mem_comap] at hx
    have hx' : D.weightLatticeEmbedding x ∈ LinearMap.range E.weightLatticeEmbedding := by
      rwa [E.range_weightLatticeEmbedding]
    obtain ⟨y, hy⟩ := hx'
    refine ⟨y, ?_⟩
    apply D.weightLatticeEmbedding_injective
    rw [← LinearMap.comp_apply, coordinateWeight_weightLatticeInclusion_comp D E h]
    exact hy

/-- Composing the coordinate-weight span of `E` first through `D.weightLatticeInclusion E h` and
then through `D.weightLatticeEmbedding` recovers `E.weightLattice`. -/
theorem coordinateWeight_span_map_weightLatticeInclusion_embedding (E : ChevalleyDatum t ht)
    (h : E.weightLattice ≤ D.weightLattice) :
    ((Submodule.span ℤ (Set.range E.coordinateWeight)).map
        (D.weightLatticeInclusion E h)).map D.weightLatticeEmbedding =
      E.weightLattice := by
  rw [← Submodule.map_comp, coordinateWeight_weightLatticeInclusion_comp D E h,
    coordinateWeight_span_eq_weightLattice_simp]

/-- Compatibility between `coordinateWeightLinearEquivWeightLattice` and
`D.weightLatticeInclusion E h`. -/
theorem coordinateWeight_linearEquiv_comp_weightLatticeInclusion (E : ChevalleyDatum t ht)
    (h : E.weightLattice ≤ D.weightLattice) :
    Submodule.inclusion h ∘ₗ (coordinateWeightLinearEquivWeightLattice E).toLinearMap =
      (coordinateWeightLinearEquivWeightLattice D).toLinearMap ∘ₗ
        D.weightLatticeInclusion E h := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    Submodule.coe_inclusion, coordinateWeight_coe_linearEquiv_weightLattice]
  exact (LinearMap.congr_fun (coordinateWeight_weightLatticeInclusion_comp D E h) x).symm

end CoordinateWeight

/-! ### Section 2: Frobenius Weight Sublattices and Torus Character Bridges -/

section FrobeniusSublattice

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- The `p ^ k`-scaled Frobenius weight sublattice of `D`, spanned over `ℤ` by the weights
`(p ^ k : ℕ) • D.weight j`. -/
def frobeniusWeightSublattice (p k : ℕ) : Submodule ℤ (Fin t.rank → ℤ) :=
  Submodule.span ℤ (Set.range fun j => (p ^ k : ℕ) • D.weight j)

/-- Definitional unfolding of `frobeniusWeightSublattice`. -/
theorem frobeniusWeightSublattice_def (p k : ℕ) :
    frobeniusWeightSublattice D p k =
      Submodule.span ℤ (Set.range fun j => (p ^ k : ℕ) • D.weight j) :=
  (rfl)

private theorem span_nsmul_range_eq_zsmul_span {ι κ : Type*} (f : ι → κ → ℤ) (n : ℕ) :
    Submodule.span ℤ (Set.range fun j => n • f j) =
      (n : ℤ) • Submodule.span ℤ (Set.range f) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [← natCast_zsmul]
    exact Submodule.smul_mem_pointwise_smul _ (n : ℤ) _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro v hv
    rw [Submodule.mem_smul_pointwise_iff_exists] at hv
    rcases hv with ⟨μ, hμ, rfl⟩
    induction hμ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [natCast_zsmul]
      exact Submodule.subset_span ⟨j, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [smul_add]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [smul_comm]
      exact Submodule.smul_mem _ c hx

/-- The `ℤ`-span of the `(p ^ k : ℕ)`-scaled weights equals pointwise `ℤ`-scaling
`((p ^ k : ℕ) : ℤ) • D.weightLattice`. -/
theorem frobeniusWeightSublattice_span_nsmul_eq_pScaling (p k : ℕ) :
    Submodule.span ℤ (Set.range fun j => (p ^ k : ℕ) • D.weight j) =
      ((p ^ k : ℕ) : ℤ) • D.weightLattice :=
  span_nsmul_range_eq_zsmul_span D.weight (p ^ k)

/-- Simp-normal form of `frobeniusWeightSublattice_span_nsmul_eq_pScaling`. -/
theorem frobenius_weightLattice_pScaling_simp (p k : ℕ) :
    Submodule.span ℤ (Set.range fun j => ((p : Fin t.rank → ℤ) ^ k) * D.weight j) =
      ((p ^ k : ℕ) : ℤ) • D.weightLattice := by
  have hr : (fun j => ((p : Fin t.rank → ℤ) ^ k) * D.weight j) =
      fun j => (p ^ k : ℕ) • D.weight j := by
    funext j
    simp [nsmul_eq_mul, Nat.cast_pow]
  rw [hr]
  exact frobeniusWeightSublattice_span_nsmul_eq_pScaling D p k

/-- `frobeniusWeightSublattice D p k` equals pointwise `((p ^ k : ℕ) : ℤ) • D.weightLattice`. -/
@[simp, grind =]
theorem frobeniusWeightSublattice_eq_pScaling (p k : ℕ) :
    frobeniusWeightSublattice D p k = ((p ^ k : ℕ) : ℤ) • D.weightLattice :=
  frobeniusWeightSublattice_span_nsmul_eq_pScaling D p k

/-- Mapping the `(p ^ k : ℕ)`-scaled coordinate-weight span along `D.weightLatticeEmbedding`
yields `((p ^ k : ℕ) : ℤ) • D.weightLattice`. -/
theorem frobeniusWeightSublattice_eq_map_coordinateWeight (p k : ℕ) :
    (Submodule.span ℤ (Set.range fun j => (p ^ k : ℕ) • D.coordinateWeight j)).map
        D.weightLatticeEmbedding =
      ((p ^ k : ℕ) : ℤ) • D.weightLattice := by
  rw [Submodule.map_span, ← Set.range_comp]
  have hcomp : (D.weightLatticeEmbedding ∘ fun j => (p ^ k : ℕ) • D.coordinateWeight j) =
      fun j => (p ^ k : ℕ) • D.weight j := by
    funext j
    rw [Function.comp_apply, map_nsmul, D.weightLatticeEmbedding_coordinateWeight]
  rw [hcomp, frobeniusWeightSublattice_span_nsmul_eq_pScaling]

/-- Every `frobeniusWeightSublattice D p k` is contained in `D.weightLattice`. -/
theorem frobeniusWeightSublattice_le_weightLattice (p k : ℕ) :
    frobeniusWeightSublattice D p k ≤ D.weightLattice := by
  rw [frobeniusWeightSublattice_eq_pScaling]
  exact Submodule.smul_le_self_of_tower ((p ^ k : ℕ) : ℤ) D.weightLattice

/-- Monotonicity of `frobeniusWeightSublattice` in the exponent `k ≤ m`. -/
theorem frobeniusWeightSublattice_le_of_le (p : ℕ) {k m : ℕ} (hkm : k ≤ m) :
    frobeniusWeightSublattice D p m ≤ frobeniusWeightSublattice D p k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [frobeniusWeightSublattice_eq_pScaling, frobeniusWeightSublattice_eq_pScaling,
    pow_add, Nat.cast_mul, mul_smul]
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.smul_mem_pointwise_smul _ ((p ^ k : ℕ) : ℤ) _
    (Submodule.smul_le_self_of_tower ((p ^ d : ℕ) : ℤ) D.weightLattice hx)

/-- Divisibility `p ^ k ∣ p ^ m` yields reverse inclusion of Frobenius weight sublattices. -/
theorem frobeniusWeightSublattice_le_of_pow_dvd {p k m : ℕ} (hdvd : p ^ k ∣ p ^ m) :
    frobeniusWeightSublattice D p m ≤ frobeniusWeightSublattice D p k := by
  obtain ⟨q, hq⟩ := hdvd
  rw [frobeniusWeightSublattice_eq_pScaling, frobeniusWeightSublattice_eq_pScaling,
    hq, Nat.cast_mul, mul_smul]
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.smul_mem_pointwise_smul _ ((p ^ k : ℕ) : ℤ) _
    (Submodule.smul_le_self_of_tower (q : ℤ) D.weightLattice hx)

/-- Exponent divisibility `k ∣ m` (for positive `m`) yields reverse inclusion of Frobenius weight
sublattices. -/
theorem frobeniusWeightSublattice_le_of_dvd (p : ℕ) {k m : ℕ} (hm : 0 < m) (hkm : k ∣ m) :
    frobeniusWeightSublattice D p m ≤ frobeniusWeightSublattice D p k :=
  frobeniusWeightSublattice_le_of_le D p (Nat.le_of_dvd hm hkm)

/-- At exponent `0`, `frobeniusWeightSublattice D p 0` equals `D.weightLattice`. -/
theorem frobeniusWeightSublattice_zero (p : ℕ) :
    frobeniusWeightSublattice D p 0 = D.weightLattice := by
  rw [frobeniusWeightSublattice_eq_pScaling, pow_zero, Nat.cast_one, one_smul]

/-- Addition of Frobenius exponents scales `frobeniusWeightSublattice D p m` by `p ^ k`. -/
theorem frobeniusWeightSublattice_add (p k m : ℕ) :
    frobeniusWeightSublattice D p (k + m) =
      ((p ^ k : ℕ) : ℤ) • frobeniusWeightSublattice D p m := by
  rw [frobeniusWeightSublattice_eq_pScaling, frobeniusWeightSublattice_eq_pScaling,
    pow_add, Nat.cast_mul, mul_smul]

/-- Multiplication of Frobenius exponents nests Frobenius weight sublattices. -/
theorem frobeniusWeightSublattice_mul (p k m : ℕ) :
    frobeniusWeightSublattice D p (k * m) = frobeniusWeightSublattice D (p ^ k) m := by
  rw [frobeniusWeightSublattice_eq_pScaling, frobeniusWeightSublattice_eq_pScaling, pow_mul]

private theorem torusCharacter_pow_eq_nsmul {ι : Type*} [Fintype ι] {A : Type*} [CommRing A]
    (s : ι → Aˣ) (n : ℕ) (μ : ι → ℤ) :
    torusCharacter (s ^ n) μ = torusCharacter s (n • μ) := by
  rw [torusCharacter_nsmul]
  simp only [torusCharacter_def, Pi.pow_apply, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast (s i), ← zpow_mul, mul_comm (n : ℤ) (μ i), zpow_mul, zpow_natCast]

/-- A torus point `D.torusPoints A s` is annihilated by `D.frobenius p k A` if and only if
`torusCharacter s` annihilates every `(p ^ k : ℕ) • D.coordinateWeight j`. -/
theorem frobeniusWeightSublattice_torusPoints_eq_one_iff (p k : ℕ) (A : Type*) [CommRing A]
    [ExpChar A p] (s : Fin t.rank → Aˣ) :
    D.frobenius p k A (D.torusPoints A s) = 1 ↔
      ∀ j, torusCharacter s ((p ^ k : ℕ) • D.coordinateWeight j) = 1 := by
  rw [D.frobenius_torusPoints, ← (D.torusPoints A).map_one,
    (D.torusPoints_injective A).eq_iff]
  have hiff : s ^ p ^ k = 1 ↔ s ^ p ^ k ∈ torusAnnihilator (R := A)
      (Submodule.span ℤ (Set.range D.coordinateWeight)) := by
    rw [D.span_range_coordinateWeight_eq_top]
    constructor
    · intro h
      rw [h, mem_torusAnnihilator]
      intro μ _
      simp
    · intro h
      rw [mem_torusAnnihilator] at h
      funext i
      simpa using h (Pi.single i 1) trivial
  rw [hiff, mem_torusAnnihilator_span_iff]
  refine forall_congr' fun j => ?_
  rw [torusCharacter_pow_eq_nsmul]

/-- A restricted full-weight torus point `D.torusPoints A (D.fullWeightTorusRestriction A s)` is
annihilated by `D.frobenius p k A` if and only if `torusCharacter s` annihilates
`frobeniusWeightSublattice D p k`. -/
theorem frobeniusWeightSublattice_fullWeightTorusRestriction_eq_one_iff (p k : ℕ) (A : Type*)
    [CommRing A] [ExpChar A p] (s : Fin t.rank → Aˣ) :
    D.frobenius p k A (D.torusPoints A (D.fullWeightTorusRestriction A s)) = 1 ↔
      ∀ μ ∈ frobeniusWeightSublattice D p k, torusCharacter s μ = 1 := by
  rw [frobeniusWeightSublattice_torusPoints_eq_one_iff]
  have hchar (j : Fin D.dim) :
      torusCharacter (D.fullWeightTorusRestriction A s) ((p ^ k : ℕ) • D.coordinateWeight j) =
        torusCharacter s ((p ^ k : ℕ) • D.weight j) := by
    rw [torusCharacter_nsmul, ChevalleyDatum.coordinateWeight_def,
      D.torusCharacter_fullWeightTorusRestriction, ← torusCharacter_nsmul]
  simp_rw [hchar]
  rw [← mem_torusAnnihilator_span_iff, ← frobeniusWeightSublattice_def, mem_torusAnnihilator]

/-- Equivalent generator-wise formulation of
`frobeniusWeightSublattice_fullWeightTorusRestriction_eq_one_iff`. -/
theorem frobeniusWeightSublattice_fullWeightTorusRestriction_eq_one_iff_weights (p k : ℕ)
    (A : Type*) [CommRing A] [ExpChar A p] (s : Fin t.rank → Aˣ) :
    D.frobenius p k A (D.torusPoints A (D.fullWeightTorusRestriction A s)) = 1 ↔
      ∀ j, torusCharacter s ((p ^ k : ℕ) • D.weight j) = 1 := by
  rw [frobeniusWeightSublattice_fullWeightTorusRestriction_eq_one_iff,
    ← mem_torusAnnihilator, frobeniusWeightSublattice_def, mem_torusAnnihilator_span_iff]

/-- Compatibility of `D.isCharacterMap_frobenius` with iterated powers `(D.frobenius p k A) ^ m`.
-/
theorem frobeniusWeightSublattice_isCharacterMap_pow (p k m : ℕ) (A : Type*) [CommRing A]
    [ExpChar A p] :
    IsCharacterMap (D.torusPoints A)
      ((show _root_.Monoid.End (D.points A) from D.frobenius p k A) ^ m)
      ((p ^ (k * m) : ℕ) • 1) := by
  have hpow : (((p ^ k : ℕ) • (1 : Module.End ℤ (Fin t.rank → ℤ))) ^ m) =
      (p ^ (k * m) : ℕ) • 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, smul_mul_smul_comm, mul_one, mul_add, mul_one, pow_add]
  have hchar := (D.isCharacterMap_frobenius p k A).pow m
  simpa only [hpow] using hchar

/-- Annihilation of `D.torusPoints A s` under the `m`-th iterate of `D.frobenius p k A`, read via
`D.isCharacterMap_frobenius` and `D.frobenius_pow`. -/
theorem frobeniusWeightSublattice_pow_torusPoints_eq_one_iff (p k m : ℕ) (A : Type*) [CommRing A]
    [ExpChar A p] (s : Fin t.rank → Aˣ) :
    ((show _root_.Monoid.End (D.points A) from D.frobenius p k A) ^ m) (D.torusPoints A s) = 1 ↔
      ∀ j, torusCharacter s ((p ^ (k * m) : ℕ) • D.coordinateWeight j) = 1 := by
  have hpow :
      ((show _root_.Monoid.End (D.points A) from D.frobenius p k A) ^ m) (D.torusPoints A s) =
        D.frobenius p (k * m) A (D.torusPoints A s) :=
    DFunLike.congr_fun (D.frobenius_pow p k A m) (D.torusPoints A s)
  rw [hpow, frobeniusWeightSublattice_torusPoints_eq_one_iff]

/-- Annihilation of `D.torusPoints A (D.fullWeightTorusRestriction A s)` under the `m`-th iterate
of `D.frobenius p k A` corresponds to `frobeniusWeightSublattice D p (k * m)`. -/
theorem frobeniusWeightSublattice_pow_fullWeightTorusRestriction_eq_one_iff (p k m : ℕ)
    (A : Type*) [CommRing A] [ExpChar A p] (s : Fin t.rank → Aˣ) :
    ((show _root_.Monoid.End (D.points A) from D.frobenius p k A) ^ m)
        (D.torusPoints A (D.fullWeightTorusRestriction A s)) = 1 ↔
      ∀ μ ∈ frobeniusWeightSublattice D p (k * m), torusCharacter s μ = 1 := by
  have hpow :
      ((show _root_.Monoid.End (D.points A) from D.frobenius p k A) ^ m)
          (D.torusPoints A (D.fullWeightTorusRestriction A s)) =
        D.frobenius p (k * m) A (D.torusPoints A (D.fullWeightTorusRestriction A s)) :=
    DFunLike.congr_fun (D.frobenius_pow p k A m)
      (D.torusPoints A (D.fullWeightTorusRestriction A s))
  rw [hpow, frobeniusWeightSublattice_fullWeightTorusRestriction_eq_one_iff]

/-- A torus point `D.torusPoints A s` is fixed by `D.frobenius p k A` if and only if each
coordinate lies in the Frobenius fixed subring of `A`. -/
theorem frobeniusWeightSublattice_torusPoints_fixed_iff (p k : ℕ) (A : Type*) [CommRing A]
    [ExpChar A p] (s : Fin t.rank → Aˣ) :
    D.frobenius p k A (D.torusPoints A s) = D.torusPoints A s ↔
      ∀ i, (s i : A) ^ p ^ k = (s i : A) := by
  rw [D.frobenius_torusPoints, (D.torusPoints_injective A).eq_iff]
  constructor
  · intro h i
    have hmem : (s i : A) ∈ frobeniusFixedSubring A p k := by
      rw [mem_frobeniusFixedSubring]
      simpa using congrArg Units.val (congrFun h i)
    exact (mem_frobeniusFixedSubring).mp hmem
  · intro h
    funext i
    apply Units.ext
    simpa using (mem_frobeniusFixedSubring).mp ((mem_frobeniusFixedSubring).mpr (h i))

/-- Conjugation of a Frobenius-annihilated torus point by a simple Weyl representative yields
another Frobenius-annihilated torus point. -/
theorem frobeniusWeightSublattice_weylConjugate_torusPoints (p k : ℕ) (A : Type*) [CommRing A]
    [ExpChar A p] (i : Fin t.rank) (s : Fin t.rank → Aˣ)
    (hs : D.frobenius p k A (D.torusPoints A s) = 1) :
    ∃ s' : Fin t.rank → Aˣ,
      D.weylElement (t.simpleIndex ht i) A 1 * D.torusPoints A s *
          (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ = D.torusPoints A s' ∧
        D.frobenius p k A (D.torusPoints A s') = 1 := by
  refine ⟨ChevalleyDatum.simpleReflectionTorusParameter D i A s,
    ChevalleyDatum.weylElement_conj_torusPoints D i A s, ?_⟩
  rw [← ChevalleyDatum.weylElement_conj_torusPoints D i A s, map_mul, map_mul, map_inv, hs,
    mul_one, mul_inv_cancel]

/-- Compatibility of `D.frobenius` with centralizers of `D.rootTorusSubgroup A` when root
parametrizations are injective. -/
theorem frobeniusWeightSublattice_centralizer_rootTorusSubgroup_iff (p k : ℕ) (A : Type*)
    [CommRing A] [ExpChar A p]
    (hinj : ∀ γ, Function.Injective (D.rootSubgroupPoints γ A)) (s : Fin t.rank → Aˣ) :
    D.frobenius p k A (D.torusPoints A s) ∈
        Subgroup.centralizer (D.rootTorusSubgroup A : Set (D.points A)) ↔
      ∀ γ, torusCharacter s ((p ^ k : ℕ) • D.coordinateRoot γ) = 1 := by
  rw [D.frobenius_torusPoints,
    ChevalleyDatum.torusPoints_mem_centralizer_rootTorusSubgroup_iff D hinj]
  refine forall_congr' fun γ => ?_
  rw [torusCharacter_pow_eq_nsmul]

/-- The Frobenius image of a torus point over an infinite field `K` centralizes the torus
subgroup. -/
theorem frobeniusWeightSublattice_mem_centralizer_range_torusPoints (p k : ℕ) (K : Type*)
    [Field K] [Infinite K] [ExpChar K p] (s : Fin t.rank → Kˣ) :
    D.frobenius p k K (D.torusPoints K s) ∈ Subgroup.centralizer (Set.range (D.torusPoints K)) := by
  rw [D.frobenius_torusPoints, ChevalleyDatum.mem_centralizer_range_torusPoints_iff D K]
  intro i j hij
  rw [D.coe_torusPoints K (s ^ p ^ k)]
  simp [UniversalEnvelopingAlgebra.kostantTorusMatrix_apply, ne_of_apply_ne D.weight hij]

/-- Conjugation by `D.frobenius p k A (D.torusPoints A s)` acts on root subgroups via
`((p ^ k : ℕ) • D.coordinateRoot γ)`. -/
theorem frobeniusWeightSublattice_rootSubgroup_conjugate_eq (p k : ℕ) (A : Type*) [CommRing A]
    [ExpChar A p] (s : Fin t.rank → Aˣ) (γ : Fin t.numRoots) (u : A) :
    D.frobenius p k A (D.torusPoints A s) * D.rootSubgroupPoints γ A (Multiplicative.ofAdd u) *
        (D.frobenius p k A (D.torusPoints A s))⁻¹ =
      D.rootSubgroupPoints γ A
        (Multiplicative.ofAdd ((torusCharacter s ((p ^ k : ℕ) • D.coordinateRoot γ) : A) * u)) := by
  have hact := congrArg Subtype.val
    (ChevalleyDatum.rootGeneratedTorusAction_rootSubgroupPoints D A (s ^ p ^ k) γ u)
  rw [ChevalleyDatum.coe_rootGeneratedTorusAction, ← D.frobenius_torusPoints,
    torusCharacter_pow_eq_nsmul] at hact
  exact hact

/-- Frobenius on a simple-coroot restricted torus parameter scales the unit entry by `p ^ k`. -/
theorem frobeniusWeightSublattice_mulSingle_fullWeightTorusRestriction (p k : ℕ) (A : Type*)
    [CommRing A] [ExpChar A p] (i : Fin t.rank) (u : Aˣ) :
    D.frobenius p k A (D.torusPoints A (D.fullWeightTorusRestriction A (Pi.mulSingle i u))) =
      D.torusPoints A (D.fullWeightTorusRestriction A (Pi.mulSingle i (u ^ p ^ k))) := by
  rw [← ChevalleyDatum.simpleCorootParameter_eq_fullWeightTorusRestriction D i A u,
    ← ChevalleyDatum.simpleCorootPoints_eq_torusPoints D i A u,
    ChevalleyDatum.simpleCorootPoints_eq_torusPoints D i A u, D.frobenius_torusPoints,
    ChevalleyDatum.simpleCorootParameter_eq_fullWeightTorusRestriction, ← map_pow,
    Pi.mulSingle_pow]

/-- Frobenius images of restricted torus points belong to the closure of simple root subgroups. -/
theorem frobeniusWeightSublattice_mem_closure_rootSubgroup (p k : ℕ) (A : Type*) [CommRing A]
    [ExpChar A p] (s : Fin t.rank → Aˣ) :
    D.frobenius p k A (D.torusPoints A (D.fullWeightTorusRestriction A s)) ∈
      Subgroup.closure (⋃ i : Fin t.rank,
        Set.range (D.rootSubgroupPoints (t.simpleIndex ht i) A) ∪
          Set.range (D.rootSubgroupPoints
            ((t.simplyConnectedRootDatum ht).reflectionPerm
              (t.simpleIndex ht i) (t.simpleIndex ht i)) A)) := by
  rw [D.frobenius_torusPoints]
  exact ChevalleyDatum.torusPoints_mem_closure_rootSubgroup_of_mem_range D A _
    ⟨s ^ p ^ k, by rw [map_pow]⟩

/-- Frobenius torus points preserve the extended elementary, Weyl, and positive-Borel subgroup
closures inside `D.points A`, and `D.frobenius` stabilizes the positive-root closure. -/
theorem frobeniusWeightSublattice_subgroup_invariance (p k : ℕ) (A : Type*) [CommRing A]
    [ExpChar A p] (γ : Fin t.numRoots) (u : Multiplicative A) (s : Fin t.rank → Aˣ) :
    (D.rootSubgroupPoints γ A u * D.frobenius p k A (D.torusPoints A s) ∈
        Subgroup.closure (⋃ γ' : Fin t.numRoots, Set.range (D.rootSubgroupPoints γ' A)) ⊔
          (D.torusPoints A).range) ∧
      (D.frobenius p k A (D.torusPoints A s) ∈
        Subgroup.closure (Set.range (D.torusPoints A) ∪
          Set.range fun i => D.weylElement (t.simpleIndex ht i) A 1)) ∧
      (D.frobenius p k A (D.torusPoints A s) ∈
        Subgroup.closure {g | ∃ γ' ∈ posRoots (t.simplyConnectedRootDatum ht)
            (t.simplyConnectedBase ht), ∃ v, D.rootSubgroupPoints γ' A v = g} ⊔
          (D.torusPoints A).range) ∧
      ((Subgroup.closure {g | ∃ γ' ∈ posRoots (t.simplyConnectedRootDatum ht)
          (t.simplyConnectedBase ht), ∃ v, D.rootSubgroupPoints γ' A v = g}).map
            (D.frobenius p k A) ≤
        Subgroup.closure {g | ∃ γ' ∈ posRoots (t.simplyConnectedRootDatum ht)
          (t.simplyConnectedBase ht), ∃ v, D.rootSubgroupPoints γ' A v = g}) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← ChevalleyDatum.elementarySubgroup_def, ← ChevalleyDatum.extendedElementarySubgroup_def]
    exact (ChevalleyDatum.extendedElementarySubgroup D A).mul_mem
      (ChevalleyDatum.elementarySubgroup_le_extendedElementarySubgroup D A
        (ChevalleyDatum.rootSubgroupPoints_mem_elementarySubgroup D A γ u))
      (by
        rw [D.frobenius_torusPoints]
        exact ChevalleyDatum.torusPoints_mem_extendedElementarySubgroup D A _)
  · rw [← ChevalleyDatum.weylSubgroup_def, D.frobenius_torusPoints]
    exact ChevalleyDatum.torusPoints_mem_weylSubgroup D A _
  · rw [← t.posRoots_rationalRootSystem ht, ← ChevalleyDatum.positivePoints_eq_closure,
      ← ChevalleyDatum.borelSubgroup_def, D.frobenius_torusPoints]
    exact ChevalleyDatum.range_torusPoints_le_borelSubgroup D A ⟨_, rfl⟩
  · rw [← t.posRoots_rationalRootSystem ht, ← ChevalleyDatum.positivePoints_eq_closure]
    simpa only [ChevalleyDatum.frobenius_def] using
      ChevalleyDatum.map_positivePoints_le D (iterateFrobenius A p k)

/-- Uniqueness of homomorphisms out of `D.rootTorusSubgroup A` tested on torus points. -/
theorem frobeniusWeightSublattice_rootTorusSubgroup_hom_ext (p k : ℕ) (A : Type*) [CommRing A]
    [ExpChar A p] {G : Type*} [Group G] (f g : D.rootTorusSubgroup A →* G)
    (hroot : ∀ (i : Fin t.rank) (u : Multiplicative A),
      f ⟨D.rootSubgroupPoints (t.simpleIndex ht i) A u,
          D.rootSubgroupPoints_mem_rootTorusSubgroup _ A u⟩ =
        g ⟨D.rootSubgroupPoints (t.simpleIndex ht i) A u,
          D.rootSubgroupPoints_mem_rootTorusSubgroup _ A u⟩)
    (hneg : ∀ (i : Fin t.rank) (u : Multiplicative A),
      f ⟨D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
            (t.simpleIndex ht i) (t.simpleIndex ht i)) A u,
          D.rootSubgroupPoints_mem_rootTorusSubgroup _ A u⟩ =
        g ⟨D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
            (t.simpleIndex ht i) (t.simpleIndex ht i)) A u,
          D.rootSubgroupPoints_mem_rootTorusSubgroup _ A u⟩)
    (htorus : ∀ s, f ⟨D.torusPoints A s, D.torusPoints_mem_rootTorusSubgroup A s⟩ =
      g ⟨D.torusPoints A s, D.torusPoints_mem_rootTorusSubgroup A s⟩) :
    f ⟨D.frobenius p k A (D.torusPoints A 1), by
        rw [D.frobenius_torusPoints, one_pow]
        exact D.torusPoints_mem_rootTorusSubgroup A 1⟩ =
      g ⟨D.frobenius p k A (D.torusPoints A 1), by
        rw [D.frobenius_torusPoints, one_pow]
        exact D.torusPoints_mem_rootTorusSubgroup A 1⟩ := by
  have heq := ChevalleyDatum.rootTorusSubgroup_hom_ext D f g hroot hneg htorus
  rw [heq]

/-- Torus restriction across `E.weightLattice ≤ D.weightLattice` preserves Frobenius annihilation.
-/
theorem frobeniusWeightSublattice_torusRestriction_comm (E : ChevalleyDatum t ht)
    (h : E.weightLattice ≤ D.weightLattice) (p k : ℕ) (A : Type*) [CommRing A] [ExpChar A p]
    (s : Fin t.rank → Aˣ)
    (hs : D.frobenius p k A (D.torusPoints A s) = 1) :
    E.frobenius p k A (E.torusPoints A (D.torusRestriction E h s)) = 1 := by
  rw [frobeniusWeightSublattice_torusPoints_eq_one_iff] at hs ⊢
  intro j
  rw [ChevalleyDatum.torusRestriction_def, torusCharacter_torusPointMap, map_nsmul]
  have hmem : D.weightLatticeInclusion E h (E.coordinateWeight j) ∈
      Submodule.span ℤ (Set.range D.coordinateWeight) := by
    rw [D.span_range_coordinateWeight_eq_top]
    trivial
  rw [← mem_torusAnnihilator_span_iff] at hs
  rw [mem_torusAnnihilator] at hs
  have hscaled : (p ^ k : ℕ) • D.weightLatticeInclusion E h (E.coordinateWeight j) ∈
      Submodule.span ℤ (Set.range fun j => (p ^ k : ℕ) • D.coordinateWeight j) := by
    rw [span_nsmul_range_eq_zsmul_span, ← natCast_zsmul]
    exact Submodule.smul_mem_pointwise_smul _ ((p ^ k : ℕ) : ℤ) _ hmem
  exact hs _ hscaled

end FrobeniusSublattice

/-! ### Section 3: Weyl Invariance and Affine Weyl Integral Span Bridges -/

section WeylAndAffineWeyl

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- Every Weyl-group element preserves `D.weightLattice`. -/
theorem weylGroup_smul_mem_weightLattice
    (w : (t.simplyConnectedRootDatum ht).weylGroup) (μ : Fin t.rank → ℤ)
    (hμ : μ ∈ D.weightLattice) :
    w • μ ∈ D.weightLattice := by
  have hsub : w • μ - μ ∈ (t.simplyConnectedRootDatum ht).rootSpan ℤ :=
    RootPairing.weylGroup.smul_sub_mem_rootSpan w μ
  have hmem : w • μ - μ ∈ D.weightLattice := (rootSpan_le_weightLattice D) hsub
  simpa only [sub_add_cancel] using D.weightLattice.add_mem hmem hμ

/-- Mapping `D.weightLattice` under `RootPairing.Equiv.weightHom _ w.val` fixes
`D.weightLattice`. -/
theorem map_weightHom_weightLattice_eq (w : (t.simplyConnectedRootDatum ht).weylGroup) :
    Submodule.map
        (RootPairing.Equiv.weightHom (t.simplyConnectedRootDatum ht) w.val).toLinearMap
        D.weightLattice =
      D.weightLattice := by
  apply le_antisymm
  · rintro _ ⟨μ, hμ, rfl⟩
    exact weylGroup_smul_mem_weightLattice D w μ hμ
  · intro μ hμ
    refine ⟨w⁻¹ • μ, weylGroup_smul_mem_weightLattice D w⁻¹ μ hμ, ?_⟩
    change w • (w⁻¹ • μ) = μ
    rw [smul_inv_smul]

/-- Mapping `frobeniusWeightSublattice D p k` under `RootPairing.Equiv.weightHom _ w.val` fixes
`frobeniusWeightSublattice D p k`. -/
theorem map_weightHom_frobeniusWeightSublattice_eq
    (w : (t.simplyConnectedRootDatum ht).weylGroup) (p k : ℕ) :
    Submodule.map
        (RootPairing.Equiv.weightHom (t.simplyConnectedRootDatum ht) w.val).toLinearMap
        (frobeniusWeightSublattice D p k) =
      frobeniusWeightSublattice D p k := by
  rw [frobeniusWeightSublattice_eq_pScaling]
  apply le_antisymm
  · rintro _ ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩
    refine ⟨w • μ, weylGroup_smul_mem_weightLattice D w μ hμ, ?_⟩
    exact (map_zsmul _ ((p ^ k : ℕ) : ℤ) μ).symm
  · rintro _ ⟨μ, hμ, rfl⟩
    refine ⟨((p ^ k : ℕ) : ℤ) • (w⁻¹ • μ),
      Submodule.smul_mem_pointwise_smul _ ((p ^ k : ℕ) : ℤ) _
        (weylGroup_smul_mem_weightLattice D w⁻¹ μ hμ), ?_⟩
    rw [map_zsmul]
    congr 1
    change w • (w⁻¹ • μ) = μ
    rw [smul_inv_smul]

/-- The `ℤ`-span of the Weyl orbit of the weights `D.weight` equals `D.weightLattice`. -/
theorem span_weylOrbit_weight_eq_weightLattice :
    Submodule.span ℤ (Set.range fun q :
        (t.simplyConnectedRootDatum ht).weylGroup × Fin D.dim => q.1 • D.weight q.2) =
      D.weightLattice := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨w, j⟩, rfl⟩
    exact weylGroup_smul_mem_weightLattice D w (D.weight j) (D.weight_mem_weightLattice j)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨(1, j), one_smul _ _⟩

/-- Weyl-group invariance of `frobeniusWeightSublattice D p k` yields an orbit point `s'` whose
characters evaluate at `w⁻¹ • μ` and preserve annihilation of `frobeniusWeightSublattice D p k`. -/
theorem weylGroup_smul_weightLattice_torusOrbit_exists (p k : ℕ) (A : Type*) [CommRing A]
    (w : (t.simplyConnectedRootDatum ht).weylGroup) (s : Fin t.rank → Aˣ)
    (hs : ∀ μ ∈ frobeniusWeightSublattice D p k, torusCharacter s μ = 1) :
    ∃ s' : Fin t.rank → Aˣ,
      (∀ μ : Fin t.rank → ℤ, torusCharacter s' μ = torusCharacter s (w⁻¹ • μ)) ∧
      (∀ μ ∈ frobeniusWeightSublattice D p k, torusCharacter s' μ = 1) := by
  refine ⟨t.geckWeylTorusAction ht A w s,
    fun μ => t.torusCharacter_geckWeylTorusAction ht w A s μ, fun μ hμ => ?_⟩
  rw [t.torusCharacter_geckWeylTorusAction ht]
  refine hs (w⁻¹ • μ) ?_
  have hmem : (RootPairing.Equiv.weightHom (t.simplyConnectedRootDatum ht) w⁻¹.val).toLinearMap μ ∈
      Submodule.map
        (RootPairing.Equiv.weightHom (t.simplyConnectedRootDatum ht) w⁻¹.val).toLinearMap
        (frobeniusWeightSublattice D p k) :=
    Submodule.mem_map_of_mem hμ
  rwa [map_weightHom_frobeniusWeightSublattice_eq D w⁻¹ p k] at hmem

/-- Every root index lies in the Weyl orbit of the simple support, so its reflection orbit stays
inside `D.weightLattice`. -/
theorem weylGroup_smul_weightLattice_rootOrbit_mem (γ : Fin t.numRoots)
    (w : (t.simplyConnectedRootDatum ht).weylGroup) :
    w • (t.simplyConnectedRootDatum ht).root γ ∈ D.weightLattice := by
  have hred : (t.simplyConnectedRootDatum ht).IsReduced :=
    t.isReduced_simplyConnectedRootDatum ht
  obtain ⟨i, _, v, hv⟩ := TauCeti.exists_mem_support_weylGroupToPerm_eq
    (t.simplyConnectedBase ht) γ
  rw [← hv, ← RootPairing.weylGroup_apply_root, ← mul_smul]
  exact weylGroup_smul_mem_weightLattice D (w * v) _ (D.root_mem_weightLattice i)

/-- Characterization of membership in the standard integral span of `Fin (n + 1) → ℝ` by
coordinatewise integrality. -/
theorem affineWeyl_span_mem_intSpan_iff {n : ℕ} (σ : Fin (n + 1) → ℝ) :
    σ ∈ Submodule.span ℤ (Set.range fun j : Fin (n + 1) => Pi.single j (1 : ℝ)) ↔
      ∀ j : Fin (n + 1), ∃ z : ℤ, σ j = z := by
  constructor
  · intro hσ
    induction hσ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      intro k
      by_cases hkj : k = j
      · subst hkj
        exact ⟨1, by simp⟩
      · exact ⟨0, by simp [hkj]⟩
    | zero => exact fun _ => ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      intro j
      obtain ⟨a, ha⟩ := hx j
      obtain ⟨b, hb⟩ := hy j
      exact ⟨a + b, by simp [ha, hb]⟩
    | smul c x _ hx =>
      intro j
      obtain ⟨a, ha⟩ := hx j
      exact ⟨c * a, by simp [ha]⟩
  · intro h
    choose z hz using h
    have hsum : σ = ∑ j : Fin (n + 1), z j • Pi.single j (1 : ℝ) := by
      ext k
      simp_rw [Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, Pi.single_apply]
      simp [hz k]
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private noncomputable def affineWeylReflALinear (n : ℕ) (i : Fin (n + 1)) :
    (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun := AffineWeyl.reflA n 0 i
  invFun := AffineWeyl.reflA n 0 i
  left_inv := (AffineWeyl.reflA n 0 i).left_inv
  right_inv := (AffineWeyl.reflA n 0 i).right_inv
  map_add' σ τ := by
    ext j
    simp only [AffineWeyl.reflA_apply, Pi.zero_apply, mul_zero, zero_sub, Pi.add_apply]
    split_ifs with hji
    · simp only [mul_add, Finset.sum_add_distrib]
      ring
    · rfl
  map_smul' c σ := by
    ext j
    simp only [AffineWeyl.reflA_apply, Pi.zero_apply, mul_zero, zero_sub, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    split_ifs with hji
    · have hsum : ∑ t : Fin (n + 1), (AffineWeyl.affineCartanA n i t : ℝ) * (c * σ t) =
          c * ∑ t : Fin (n + 1), (AffineWeyl.affineCartanA n i t : ℝ) * σ t := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [hsum]
      ring
    · rfl

/-- `AffineWeyl.reflA n 0 i` preserves the standard integral span in `Fin (n + 1) → ℝ`. -/
theorem affineWeyl_span_reflA_mem_intSpan {n : ℕ} (i : Fin (n + 1)) {σ : Fin (n + 1) → ℝ}
    (hσ : σ ∈ Submodule.span ℤ (Set.range fun j : Fin (n + 1) => Pi.single j (1 : ℝ))) :
    AffineWeyl.reflA n 0 i σ ∈
      Submodule.span ℤ (Set.range fun j : Fin (n + 1) => Pi.single j (1 : ℝ)) := by
  rw [affineWeyl_span_mem_intSpan_iff] at hσ ⊢
  choose z hz using hσ
  intro j
  rw [AffineWeyl.reflA_apply]
  split_ifs with hji
  · refine ⟨-∑ t : Fin (n + 1), AffineWeyl.affineCartanA n i t * z t + z i, ?_⟩
    simp only [Pi.zero_apply, mul_zero, zero_sub, hz]
    push_cast
    rfl
  · exact ⟨z j, hz j⟩

/-- `AffineWeyl.reflA n 0 i` fixes the standard integral span in `Fin (n + 1) → ℝ` setwise. -/
theorem affineWeyl_span_image_reflA_intSpan (n : ℕ) (i : Fin (n + 1)) :
    AffineWeyl.reflA n 0 i ''
        (Submodule.span ℤ (Set.range fun j : Fin (n + 1) => Pi.single j (1 : ℝ)) :
          Set (Fin (n + 1) → ℝ)) =
      (Submodule.span ℤ (Set.range fun j : Fin (n + 1) => Pi.single j (1 : ℝ)) :
        Set (Fin (n + 1) → ℝ)) := by
  ext σ
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact affineWeyl_span_reflA_mem_intSpan i hτ
  · intro hσ
    refine ⟨AffineWeyl.reflA n 0 i σ, affineWeyl_span_reflA_mem_intSpan i hσ, ?_⟩
    exact (AffineWeyl.reflA n 0 i).left_inv σ

/-- `AffineWeyl.reflA n 0 i` fixes every `((p ^ k : ℕ) : ℤ)`-scaled integral span
setwise. -/
theorem affineWeyl_span_image_reflA_pScaling_intSpan (n p k : ℕ) (i : Fin (n + 1)) :
    AffineWeyl.reflA n 0 i ''
        (↑(((p ^ k : ℕ) : ℤ) •
          Submodule.span ℤ (Set.range fun j : Fin (n + 1) => Pi.single j (1 : ℝ))) :
          Set (Fin (n + 1) → ℝ)) =
      (↑(((p ^ k : ℕ) : ℤ) •
        Submodule.span ℤ (Set.range fun j : Fin (n + 1) => Pi.single j (1 : ℝ))) :
        Set (Fin (n + 1) → ℝ)) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_smul_pointwise_iff_exists] at hy ⊢
    rcases hy with ⟨σ, hσ, rfl⟩
    refine ⟨AffineWeyl.reflA n 0 i σ, affineWeyl_span_reflA_mem_intSpan i hσ, ?_⟩
    exact (map_zsmul (affineWeylReflALinear n i) ((p ^ k : ℕ) : ℤ) σ).symm
  · intro hx
    rw [SetLike.mem_coe, Submodule.mem_smul_pointwise_iff_exists] at hx
    rcases hx with ⟨σ, hσ, rfl⟩
    refine ⟨((p ^ k : ℕ) : ℤ) • AffineWeyl.reflA n 0 i σ, ?_, ?_⟩
    · rw [SetLike.mem_coe, Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨AffineWeyl.reflA n 0 i σ, affineWeyl_span_reflA_mem_intSpan i hσ, rfl⟩
    · change affineWeylReflALinear n i (((p ^ k : ℕ) : ℤ) • AffineWeyl.reflA n 0 i σ) =
        ((p ^ k : ℕ) : ℤ) • σ
      rw [map_zsmul]
      exact congrArg (((p ^ k : ℕ) : ℤ) • ·) ((AffineWeyl.reflA n 0 i).left_inv σ)

/-- Every word in `AffineWeyl.applyWordA n 0 w` preserves the `((p ^ k : ℕ) : ℤ)`-scaled
integral span in `Fin (n + 1) → ℝ`. -/
theorem affineWeyl_span_applyWordA_mem_pScaling_intSpan (n p k : ℕ) (w : List (Fin (n + 1)))
    {σ : Fin (n + 1) → ℝ}
    (hσ : σ ∈ ((p ^ k : ℕ) : ℤ) •
      Submodule.span ℤ (Set.range fun j : Fin (n + 1) => Pi.single j (1 : ℝ))) :
    AffineWeyl.applyWordA n 0 w σ ∈ ((p ^ k : ℕ) : ℤ) •
      Submodule.span ℤ (Set.range fun j : Fin (n + 1) => Pi.single j (1 : ℝ)) := by
  induction w with
  | nil => exact hσ
  | cons i w ih =>
    rw [AffineWeyl.applyWordA_cons]
    have hmem : AffineWeyl.reflA n 0 i (AffineWeyl.applyWordA n 0 w σ) ∈
        AffineWeyl.reflA n 0 i ''
          (↑(((p ^ k : ℕ) : ℤ) •
            Submodule.span ℤ (Set.range fun j : Fin (n + 1) => Pi.single j (1 : ℝ))) :
            Set (Fin (n + 1) → ℝ)) :=
      ⟨AffineWeyl.applyWordA n 0 w σ, ih, rfl⟩
    rwa [affineWeyl_span_image_reflA_pScaling_intSpan] at hmem

/-- Integral/rational span descent along `AffineWeyl.reflA n 0 i`: if a vector with rational
coordinates lies after reflection in the `ℝ`-span of rational-coordinate vectors, it already lies in
their `ℚ`-span. -/
theorem affineWeyl_span_rationalDescent_reflA {n : ℕ} (i : Fin (n + 1))
    {s : Set (Fin (n + 1) → ℝ)} (hs : ∀ w ∈ s, ∀ j, w j ∈ (algebraMap ℚ ℝ).range)
    {v : Fin (n + 1) → ℝ} (hv : ∀ j, v j ∈ (algebraMap ℚ ℝ).range)
    (hrefl : AffineWeyl.reflA n 0 i v ∈ Submodule.span ℝ s) :
    AffineWeyl.reflA n 0 i v ∈ Submodule.span ℚ s := by
  refine TauCeti.mem_span_of_mem_span_of_forall_apply_mem_range hs (fun j => ?_) hrefl
  choose q hq using hv
  rw [AffineWeyl.reflA_apply]
  split_ifs with hji
  · refine ⟨-∑ t : Fin (n + 1), (AffineWeyl.affineCartanA n i t : ℚ) * q t + q i, ?_⟩
    simp only [Pi.zero_apply, mul_zero, zero_sub, ← hq]
    push_cast
    rfl
  · exact ⟨q j, hq j⟩

end WeylAndAffineWeyl

/-! ### Section 4: Concrete Rank-2 Witnesses -/

section Witnesses

private theorem charP_polynomial_zmod (p : ℕ) :
    CharP (Polynomial (ZMod p)) p := by
  refine ⟨fun n => ?_⟩
  have hcast : (n : Polynomial (ZMod p)) = Polynomial.C (n : ZMod p) :=
    (map_natCast (Polynomial.C : ZMod p →+* Polynomial (ZMod p)) n).symm
  rw [hcast, ← Polynomial.C_0, Polynomial.C_inj, ZMod.natCast_eq_zero_iff]

private theorem expChar_polynomial_zmod3 :
    ExpChar (Polynomial (ZMod 3)) 3 :=
  (expChar_prime_iff (R := Polynomial (ZMod 3)) (by decide : Nat.Prime 3)).mpr
    (charP_polynomial_zmod 3)

private theorem polynomial_X_pow_three_ne_X :
    (Polynomial.X ^ 3 : Polynomial (ZMod 3)) ≠ Polynomial.X := by
  intro h
  have hc := congrArg (fun f : Polynomial (ZMod 3) => f.coeff 1) h
  simp at hc

private noncomputable def zmod3CubicQuotIdeal : Ideal (Polynomial (ZMod 3)) :=
  Ideal.span {Polynomial.X ^ 3}

private theorem expChar_zmod3CubicQuot :
    ExpChar (Polynomial (ZMod 3) ⧸ zmod3CubicQuotIdeal) 3 := by
  have : CharP (Polynomial (ZMod 3)) 3 := charP_polynomial_zmod 3
  have hchar : CharP (Polynomial (ZMod 3) ⧸ zmod3CubicQuotIdeal) 3 := by
    refine CharP.quotient' 3 zmod3CubicQuotIdeal fun n hn => ?_
    rw [zmod3CubicQuotIdeal, Ideal.mem_span_singleton] at hn
    rcases hn with ⟨q, hq⟩
    have hc0 := congrArg (fun f : Polynomial (ZMod 3) => f.coeff 0) hq
    have hmul0 : (Polynomial.X ^ 3 * q).coeff 0 = 0 := by
      simp [pow_succ, mul_assoc]
    have hnat0 : ((n : Polynomial (ZMod 3)).coeff 0) = 0 := by
      rw [hc0, hmul0]
    have hn0 : (n : ZMod 3) = 0 := by
      simpa using hnat0
    rw [← map_natCast (Polynomial.C : ZMod 3 →+* Polynomial (ZMod 3)), hn0, map_zero]
  exact (expChar_prime_iff (R := Polynomial (ZMod 3) ⧸ zmod3CubicQuotIdeal)
    (by decide : Nat.Prime 3)).mpr hchar

private theorem typeA2_root_div_three (γ : Fin (2 * (2 + 1))) :
    (3 : ℤ) ∣ (typeASimplyConnectedRootDatum 2).root γ 0 +
      2 * (typeASimplyConnectedRootDatum 2).root γ 1 := by
  obtain ⟨p, rfl⟩ := (typeAIndexEquiv 2).surjective γ
  rw [root_typeAIndexEquiv, root_typeAIndexEquiv]
  rcases p with ⟨⟨a, b⟩, hab⟩
  dsimp only
  have h : ∀ x y : Fin 3, (3 : ℤ) ∣
      ((if x = Fin.castSucc 0 then 1 else 0) - if x = Fin.succ 0 then 1 else 0) -
        ((if y = Fin.castSucc 0 then 1 else 0) - if y = Fin.succ 0 then 1 else 0) +
      2 * (((if x = Fin.castSucc 1 then 1 else 0) - if x = Fin.succ 1 then 1 else 0) -
        ((if y = Fin.castSucc 1 then 1 else 0) - if y = Fin.succ 1 then 1 else 0)) := by
    decide
  exact h a b

private theorem typeA2_scRoot_div_three (ht : (DynkinType.A 2).Valid)
    (γ : Fin (DynkinType.A 2).numRoots) :
    (3 : ℤ) ∣ ((DynkinType.A 2).simplyConnectedRootDatum ht).root γ
        ⟨0, DynkinType.rank_pos ht⟩ +
      2 * ((DynkinType.A 2).simplyConnectedRootDatum ht).root γ
        ⟨1, by rw [DynkinType.rank_A]; decide⟩ := by
  have h0 : ∀ P : RootDatum (Fin (2 * (2 + 1))) (Fin 2 → ℤ) (Fin 2 → ℤ),
      P = typeASimplyConnectedRootDatum 2 →
      (3 : ℤ) ∣ P.root (Fin.cast rfl γ) 0 + 2 * P.root (Fin.cast rfl γ) 1 := by
    rintro _ rfl
    exact typeA2_root_div_three γ
  exact h0 ((DynkinType.A 2).simplyConnectedRootDatum ht)
    (DynkinType.simplyConnectedRootDatum_A 2 ht)

/-- Non-degenerate rank-2 witness for `DynkinType.A 2` (`n = 2`) exhibiting coordinate-weight
spanning, strict `3`-scaling of `D.weightLattice`, Frobenius action on `Polynomial (ZMod 3)` root
subgroups, non-identity Frobenius-fixed torus elements over `ZMod 3`, nontrivial `ZMod 7`
annihilators of `frobeniusWeightSublattice D 3 1`, nontrivial characteristic-3 Frobenius-kernel
torus points over `Polynomial (ZMod 3) ⧸ (X ^ 3)`, and `AffineWeyl.reflA 2` involution and cyclic
shift compatibility on `Fin 3 → ℝ`. -/
theorem typeA2AffineWeyl_frobenius_witness :
    ∃ (ht : (DynkinType.A 2).Valid) (D : ChevalleyDatum (DynkinType.A 2) ht),
      Submodule.span ℤ (Set.range D.coordinateWeight) = ⊤ ∧
      D.weightLattice = ⊤ ∧
      (3 : ℤ) • D.weightLattice < D.weightLattice ∧
      (1 : Fin (DynkinType.A 2).rank → ℤ) ∈ D.weightLattice ∧
      Pi.single ⟨0, DynkinType.rank_pos ht⟩ (1 : ℤ) ∉ (3 : ℤ) • D.weightLattice ∧
      (∃ (A : Type) (_ : CommRing A) (_ : ExpChar A 3) (u : A),
        D.frobenius 3 1 A (D.rootSubgroupPoints
            ((DynkinType.A 2).simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩) A
            (Multiplicative.ofAdd u)) ≠
          D.rootSubgroupPoints ((DynkinType.A 2).simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩) A
            (Multiplicative.ofAdd u) ∧
        D.rootSubgroupPoints ((DynkinType.A 2).simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩) A
            (Multiplicative.ofAdd 1) ≠ 1 ∧
        D.frobenius 3 1 A (D.rootSubgroupPoints
            ((DynkinType.A 2).simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩) A
            (Multiplicative.ofAdd 1)) =
          D.rootSubgroupPoints ((DynkinType.A 2).simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩) A
            (Multiplicative.ofAdd 1)) ∧
      (∃ (B : Type) (_ : CommRing B) (_ : ExpChar B 3) (s : Fin (DynkinType.A 2).rank → Bˣ),
        D.torusPoints B s ≠ 1 ∧
        D.frobenius 3 1 B (D.torusPoints B s) = D.torusPoints B s ∧
        D.frobenius 3 1 B (D.torusPoints B s) ≠ 1) ∧
      (∃ (C : Type) (_ : CommRing C) (s' : Fin (DynkinType.A 2).rank → Cˣ),
        D.torusPoints C s' ≠ 1 ∧
        ∀ μ ∈ frobeniusWeightSublattice D 3 1, torusCharacter s' μ = 1) ∧
      (∃ (R : Type) (_ : CommRing R) (_ : ExpChar R 3) (s'' : Fin (DynkinType.A 2).rank → Rˣ),
        D.torusPoints R s'' ≠ 1 ∧ D.frobenius 3 1 R (D.torusPoints R s'') = 1) ∧
      (∃ (μ σ : Fin 3 → ℝ) (r : Fin 3), σ ≠ 0 ∧
        AffineWeyl.reflA 2 μ 0 σ ≠ σ ∧
        AffineWeyl.reflA 2 μ 0 (AffineWeyl.reflA 2 μ 0 σ) = σ ∧
        AffineWeyl.cycNext 2 0 = 1 ∧
        AffineWeyl.reflA 2 (μ ∘ AffineWeyl.cyclicShiftPerm 2 r) 0
            (σ ∘ AffineWeyl.cyclicShiftPerm 2 r) =
          AffineWeyl.reflA 2 μ (AffineWeyl.cyclicShiftPerm 2 r 0) σ ∘
            AffineWeyl.cyclicShiftPerm 2 r) := by
  have ht : (DynkinType.A 2).Valid := DynkinType.valid_A.mpr (by decide)
  let D : ChevalleyDatum (DynkinType.A 2) ht := (DynkinType.A 2).scChevalleyDatum ht
  let i0 : Fin (DynkinType.A 2).rank := ⟨0, DynkinType.rank_pos ht⟩
  have hwtTop : D.weightLattice = ⊤ := (DynkinType.A 2).scChevalleyDatum_weightLattice ht
  have hnotmem : Pi.single i0 (1 : ℤ) ∉ (3 : ℤ) • D.weightLattice := by
    intro h
    rw [Submodule.mem_smul_pointwise_iff_exists] at h
    obtain ⟨ν, _, hν⟩ := h
    have h0 := congrFun hν i0
    rw [Pi.smul_apply, Pi.single_eq_same] at h0
    change (3 : ℤ) * ν i0 = 1 at h0
    omega
  have hstrict : (3 : ℤ) • D.weightLattice < D.weightLattice := by
    refine lt_of_le_of_ne (Submodule.smul_le_self_of_tower (3 : ℤ) D.weightLattice) ?_
    intro heq
    apply hnotmem
    rw [heq, hwtTop]
    trivial
  have hA : ∃ (A : Type) (_ : CommRing A) (_ : ExpChar A 3) (u : A),
      D.frobenius 3 1 A (D.rootSubgroupPoints ((DynkinType.A 2).simpleIndex ht i0) A
          (Multiplicative.ofAdd u)) ≠
        D.rootSubgroupPoints ((DynkinType.A 2).simpleIndex ht i0) A (Multiplicative.ofAdd u) ∧
      D.rootSubgroupPoints ((DynkinType.A 2).simpleIndex ht i0) A (Multiplicative.ofAdd 1) ≠ 1 ∧
      D.frobenius 3 1 A (D.rootSubgroupPoints ((DynkinType.A 2).simpleIndex ht i0) A
          (Multiplicative.ofAdd 1)) =
        D.rootSubgroupPoints ((DynkinType.A 2).simpleIndex ht i0) A (Multiplicative.ofAdd 1) := by
    refine ⟨Polynomial (ZMod 3), inferInstance, expChar_polynomial_zmod3, Polynomial.X, ?_, ?_, ?_⟩
    · rw [D.frobenius_rootSubgroupPoints, pow_one]
      intro heq
      have hX := congrArg Multiplicative.toAdd
        ((DynkinType.A 2).scChevalleyDatum_rootSubgroupPoints_injective ht _ _ heq)
      exact polynomial_X_pow_three_ne_X (by simpa using hX)
    · intro h1
      rw [← (D.rootSubgroupPoints ((DynkinType.A 2).simpleIndex ht i0)
        (Polynomial (ZMod 3))).map_one] at h1
      have h1' := congrArg Multiplicative.toAdd
        ((DynkinType.A 2).scChevalleyDatum_rootSubgroupPoints_injective ht _ _ h1)
      simp only [toAdd_ofAdd, toAdd_one] at h1'
      exact one_ne_zero h1'
    · rw [D.frobenius_rootSubgroupPoints, one_pow]
  have hB : ∃ (B : Type) (_ : CommRing B) (_ : ExpChar B 3) (s : Fin (DynkinType.A 2).rank → Bˣ),
      D.torusPoints B s ≠ 1 ∧
      D.frobenius 3 1 B (D.torusPoints B s) = D.torusPoints B s ∧
      D.frobenius 3 1 B (D.torusPoints B s) ≠ 1 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have : ExpChar (ZMod 3) 3 :=
      (expChar_prime_iff (R := ZMod 3) (by decide : Nat.Prime 3)).mpr (ZMod.charP 3)
    let s : Fin (DynkinType.A 2).rank → (ZMod 3)ˣ := fun _ => (-1 : (ZMod 3)ˣ)
    have hs_ne : s ≠ 1 := by
      intro h
      have h0 : (-1 : (ZMod 3)ˣ) = 1 := congrFun h i0
      revert h0
      decide
    have htorus_ne : D.torusPoints (ZMod 3) s ≠ 1 := by
      intro h
      rw [← (D.torusPoints (ZMod 3)).map_one] at h
      exact hs_ne (D.torusPoints_injective (ZMod 3) h)
    have hpow : s ^ 3 ^ 1 = s := by
      funext i
      change (-1 : (ZMod 3)ˣ) ^ 3 = -1
      decide
    refine ⟨ZMod 3, inferInstance, inferInstance, s, htorus_ne, ?_, ?_⟩
    · rw [D.frobenius_torusPoints, hpow]
    · rw [D.frobenius_torusPoints, hpow]
      exact htorus_ne
  have hC : ∃ (C : Type) (_ : CommRing C) (s' : Fin (DynkinType.A 2).rank → Cˣ),
      D.torusPoints C s' ≠ 1 ∧
      ∀ μ ∈ frobeniusWeightSublattice D 3 1, torusCharacter s' μ = 1 := by
    let u2 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
    let s' : Fin (DynkinType.A 2).rank → (ZMod 7)ˣ := fun _ => u2
    have hs'_ne : s' ≠ 1 := by
      intro h
      have h0 : u2 = 1 := congrFun h i0
      revert h0
      decide
    have htorus_ne : D.torusPoints (ZMod 7) s' ≠ 1 := by
      intro h
      rw [← (D.torusPoints (ZMod 7)).map_one] at h
      exact hs'_ne (D.torusPoints_injective (ZMod 7) h)
    refine ⟨ZMod 7, inferInstance, s', htorus_ne, fun μ hμ => ?_⟩
    rw [frobeniusWeightSublattice_eq_pScaling, Submodule.mem_smul_pointwise_iff_exists] at hμ
    obtain ⟨ν, _, rfl⟩ := hμ
    rw [pow_one, natCast_zsmul, torusCharacter_nsmul]
    have hpow1 : u2 ^ 3 = 1 := by decide
    rw [torusCharacter_def, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← zpow_natCast (u2 ^ ν i), ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hpow1, one_zpow]
  have hR : ∃ (R : Type) (_ : CommRing R) (_ : ExpChar R 3)
      (s'' : Fin (DynkinType.A 2).rank → Rˣ),
      D.torusPoints R s'' ≠ 1 ∧ D.frobenius 3 1 R (D.torusPoints R s'') = 1 := by
    let R := Polynomial (ZMod 3) ⧸ zmod3CubicQuotIdeal
    have : ExpChar R 3 := expChar_zmod3CubicQuot
    let mk := Ideal.Quotient.mk zmod3CubicQuotIdeal
    let x : R := mk (1 + Polynomial.X)
    let y : R := mk (1 - Polynomial.X + Polynomial.X ^ 2)
    have hxy : x * y = 1 := by
      rw [← map_mul, ← map_one mk, Ideal.Quotient.eq]
      have hdiff : ((1 : Polynomial (ZMod 3)) + Polynomial.X) *
          (1 - Polynomial.X + Polynomial.X ^ 2) - 1 = Polynomial.X ^ 3 := by ring
      rw [hdiff, zmod3CubicQuotIdeal]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hyx : y * x = 1 := mul_comm x y ▸ hxy
    let u : Rˣ := ⟨x, y, hxy, hyx⟩
    have hu_ne : u ≠ 1 := by
      intro h
      have hx1 : x = 1 := congrArg Units.val h
      rw [← map_one mk, Ideal.Quotient.eq] at hx1
      have hsub : (1 + Polynomial.X : Polynomial (ZMod 3)) - 1 = Polynomial.X := by ring
      rw [hsub, zmod3CubicQuotIdeal, Ideal.mem_span_singleton] at hx1
      rcases hx1 with ⟨q, hq⟩
      have hc1 := congrArg (fun f : Polynomial (ZMod 3) => f.coeff 1) hq
      have hmul1 : (Polynomial.X ^ 3 * q).coeff 1 = 0 := by
        simp [pow_succ, mul_assoc]
      have hX1 : (Polynomial.X : Polynomial (ZMod 3)).coeff 1 = 1 := by
        rw [Polynomial.coeff_X_one]
      rw [hX1, hmul1] at hc1
      exact one_ne_zero hc1
    have hu3 : u ^ 3 = 1 := by
      apply Units.ext
      change x ^ 3 = 1
      rw [← map_pow, ← map_one mk, Ideal.Quotient.eq]
      have hexp : (1 + Polynomial.X : Polynomial (ZMod 3)) ^ 3 - 1 =
          Polynomial.X ^ 3 +
            Polynomial.C (3 : ZMod 3) * (Polynomial.X + Polynomial.X ^ 2) := by
        have hC3 : Polynomial.C (3 : ZMod 3) = (3 : Polynomial (ZMod 3)) :=
          map_ofNat Polynomial.C 3
        rw [hC3]
        ring
      have h30 : (3 : ZMod 3) = 0 := by decide
      rw [hexp, h30, map_zero, zero_mul, add_zero, zmod3CubicQuotIdeal]
      exact Ideal.subset_span (Set.mem_singleton _)
    let s'' : Fin (DynkinType.A 2).rank → Rˣ := fun _ => u
    have hs''_ne : s'' ≠ 1 := fun h => hu_ne (congrFun h i0)
    refine ⟨R, inferInstance, inferInstance, s'', ?_, ?_⟩
    · intro h
      rw [← (D.torusPoints R).map_one] at h
      exact hs''_ne (D.torusPoints_injective R h)
    · rw [D.frobenius_torusPoints]
      have hpow : s'' ^ 3 ^ 1 = 1 := by
        rw [pow_one]
        funext i
        exact hu3
      rw [hpow, (D.torusPoints R).map_one]
  have hAW : ∃ (μ σ : Fin 3 → ℝ) (r : Fin 3), σ ≠ 0 ∧
      AffineWeyl.reflA 2 μ 0 σ ≠ σ ∧
      AffineWeyl.reflA 2 μ 0 (AffineWeyl.reflA 2 μ 0 σ) = σ ∧
      AffineWeyl.cycNext 2 0 = 1 ∧
      AffineWeyl.reflA 2 (μ ∘ AffineWeyl.cyclicShiftPerm 2 r) 0
          (σ ∘ AffineWeyl.cyclicShiftPerm 2 r) =
        AffineWeyl.reflA 2 μ (AffineWeyl.cyclicShiftPerm 2 r 0) σ ∘
          AffineWeyl.cyclicShiftPerm 2 r := by
    let μ : Fin 3 → ℝ := ![1, 1, 1]
    let σ : Fin 3 → ℝ := ![2, 0, 0]
    have hσ0 : σ ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      norm_num [σ] at h0
    have hrefl_ne : AffineWeyl.reflA 2 μ 0 σ ≠ σ := by
      intro h
      have h0 := congrFun h 0
      rw [AffineWeyl.reflA_apply_eq_add_cyc (by decide : 2 ≤ 2)] at h0
      have hp : AffineWeyl.cycPrev 2 0 = 2 := by decide
      have hn : AffineWeyl.cycNext 2 0 = 1 := by decide
      rw [hp, hn] at h0
      norm_num [μ, σ] at h0
    refine ⟨μ, σ, 1, hσ0, hrefl_ne, (AffineWeyl.reflA 2 μ 0).left_inv σ, by decide,
      AffineWeyl.reflA_comp_cyclicShiftPerm 2 1 μ σ 0⟩
  exact ⟨ht, D, D.span_range_coordinateWeight_eq_top, hwtTop, hstrict,
    by rw [hwtTop]; trivial, hnotmem, hA, hB, hC, hR, hAW⟩

/-- Concrete rank-2 adjoint vs. simply connected Chevalley inclusion witness using
`DynkinType.geckChevalleyDatum`, `DynkinType.scChevalleyDatum`, and `D.weightLatticeInclusion`. -/
theorem typeA2AffineWeyl_geck_inclusion_witness :
    ∃ (ht : (DynkinType.A 2).Valid)
      (D E : ChevalleyDatum (DynkinType.A 2) ht)
      (h : E.weightLattice ≤ D.weightLattice),
      E.weightLattice < D.weightLattice ∧
      D.weightLatticeEmbedding ∘ₗ D.weightLatticeInclusion E h = E.weightLatticeEmbedding := by
  have ht : (DynkinType.A 2).Valid := DynkinType.valid_A.mpr (by decide)
  let D := (DynkinType.A 2).scChevalleyDatum ht
  let E := (DynkinType.A 2).geckChevalleyDatum ht
  let i0 : Fin (DynkinType.A 2).rank := ⟨0, DynkinType.rank_pos ht⟩
  let i1 : Fin (DynkinType.A 2).rank := ⟨1, by rw [DynkinType.rank_A]; decide⟩
  have hle : E.weightLattice ≤ D.weightLattice := by
    rw [(DynkinType.A 2).scChevalleyDatum_weightLattice ht]
    exact le_top
  have hnot : Pi.single i0 (1 : ℤ) ∉ E.weightLattice := by
    rw [(DynkinType.A 2).geckChevalleyDatum_weightLattice ht]
    intro hmem
    have hdiv : ∀ v ∈ ((DynkinType.A 2).simplyConnectedRootDatum ht).rootSpan ℤ,
        (3 : ℤ) ∣ v i0 + 2 * v i1 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨γ, rfl⟩ := hx
        exact typeA2_scRoot_div_three ht γ
      | zero => simp
      | add x y _ _ hx hy =>
        have hsum : (x + y) i0 + 2 * (x + y) i1 =
            (x i0 + 2 * x i1) + (y i0 + 2 * y i1) := by
          simp only [Pi.add_apply]
          ring
        rw [hsum]
        exact dvd_add hx hy
      | smul c x _ hx =>
        have hsm : (c • x) i0 + 2 * (c • x) i1 = c * (x i0 + 2 * x i1) := by
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        rw [hsm]
        exact dvd_mul_of_dvd_right hx c
    have hd := hdiv _ hmem
    have hne : i1 ≠ i0 := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [i0, i1] at hv
      omega
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, mul_zero, add_zero] at hd
    revert hd
    decide
  have hlt : E.weightLattice < D.weightLattice := by
    refine lt_of_le_of_ne hle ?_
    intro heq
    apply hnot
    rw [heq, (DynkinType.A 2).scChevalleyDatum_weightLattice ht]
    trivial
  exact ⟨ht, D, E, hle, hlt, coordinateWeight_weightLatticeInclusion_comp D E hle⟩

end Witnesses

end RepresentationTheory.ChevalleyAffineWeylInterop

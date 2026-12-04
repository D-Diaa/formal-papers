/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import PaperLib.RingTheory.Jacobian.ZariskiTangent

import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Zero
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Intrinsic Zariski Cones, Smooth Projective Cones, and VMRT Linearity Rigidity

For a finite coordinate index set `σ` and a field `K`, this module develops the directional
polynomial derivation `PaperLib.MvPolynomial.directionalDerivation`, the intrinsic Zariski tangent
subspace `PaperLib.AlgebraicGeometry.zariskiConeTangent Z z ≤ (σ → K)`, the Zariski cone vertex
`PaperLib.AlgebraicGeometry.zariskiConeVertex Z U = ⨅ z ∈ U, zariskiConeTangent Z z`, the
projective cone predicate `PaperLib.AlgebraicGeometry.IsProjectiveCone Z U`, and the faithful
smooth projective cone predicate `PaperLib.AlgebraicGeometry.IsSmoothProjectiveCone Z U`
(irreducibility `IsPrime (vanishingIdeal K Z)` together with smoothness `finrank T_x Z = dim Z`
away from `0`).

## Main declarations

- `PaperLib.MvPolynomial.directionalDerivation`, `PaperLib.MvPolynomial.eval_directionalDerivation`,
  `PaperLib.MvPolynomial.derivative_taylorLinePoly`,
  `PaperLib.MvPolynomial.iterate_derivative_taylorLinePoly`: directional derivation
  `∑ i, v i • pderiv i` and Taylor line derivative chain rules.
- `PaperLib.AlgebraicGeometry.zariskiConeTangent`, `PaperLib.AlgebraicGeometry.zariskiConeVertex`,
  `PaperLib.AlgebraicGeometry.le_zariskiConeVertex_iff`,
  `PaperLib.AlgebraicGeometry.le_zariskiConeVertex`: intrinsic Zariski cone tangent subspace,
  cone vertex, Jacobian identification (`zariskiConeTangent_eq_zariskiTangentSubspace`), and affine
  line tangency (`mem_zariskiConeTangent_of_forall_add_smul_mem`,
  `zariskiConeTangent_submodule`).
- `PaperLib.AlgebraicGeometry.IsProjectiveCone`,
  `PaperLib.AlgebraicGeometry.IsProjectiveCone.add_smul_mem`,
  `PaperLib.AlgebraicGeometry.IsProjectiveCone.zariskiConeVertex_subset`: projective cone axioms
  and characteristic-zero vertex translation invariance.
- `PaperLib.AlgebraicGeometry.IsSmoothProjectiveCone`,
  `PaperLib.AlgebraicGeometry.IsSmoothProjectiveCone.eq_zariskiConeVertex_of_ne_bot_le`,
  `PaperLib.AlgebraicGeometry.eq_of_disjoint_isSmoothProjectiveCone`: irreducible smooth projective
  cone predicate, Kebekus–Hwang–Mok linearity criterion, and single-component collapse of disjoint
  smooth cones.
- `PaperLib.AlgebraicGeometry.isSmoothProjectiveCone_submodule`,
  `PaperLib.AlgebraicGeometry.isSmoothProjectiveCone_univ`,
  `PaperLib.AlgebraicGeometry.quadricConePoly`, `PaperLib.AlgebraicGeometry.quadricConeSet`,
  `PaperLib.AlgebraicGeometry.quadricConeSmoothLocus`,
  `PaperLib.AlgebraicGeometry.isSmoothProjectiveCone_quadricConeSet`,
  `PaperLib.AlgebraicGeometry.zariskiConeVertex_quadricConeSet`,
  `PaperLib.AlgebraicGeometry.quadricConeSet_ne_zariskiConeVertex`: general linear-subspace and
  quadratic cone witnesses over arbitrary fields (`[Field K] [NeZero (2 : K)] [Infinite K]`).
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section DirectionalDerivationSemiring

variable {σ R : Type*} [CommSemiring R] [Fintype σ]

/-- The constant-coefficient directional derivation `∂_v = ∑ i, v i • pderiv i` on
`MvPolynomial σ R` along `v : σ → R`. -/
noncomputable def directionalDerivation (v : σ → R) :
    Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  ∑ i : σ, v i • _root_.MvPolynomial.pderiv i

/-- Definitional expansion of `PaperLib.MvPolynomial.directionalDerivation` as a sum of partial
derivatives. -/
theorem directionalDerivation_def (v : σ → R) :
    directionalDerivation v = ∑ i : σ, v i • _root_.MvPolynomial.pderiv i := by
  simp [directionalDerivation]

/-- Pointwise evaluation formula for `PaperLib.MvPolynomial.directionalDerivation`. -/
@[grind =]
theorem directionalDerivation_apply (v : σ → R) (f : MvPolynomial σ R) :
    directionalDerivation v f = ∑ i : σ, v i • _root_.MvPolynomial.pderiv i f := by
  simp [directionalDerivation_def]

/-- Evaluating `PaperLib.MvPolynomial.directionalDerivation v` on the variable `X j` yields the
constant `C (v j)`. -/
@[simp]
theorem directionalDerivation_X (v : σ → R) (j : σ) :
    directionalDerivation v (X j) = C (v j) := by
  classical
  rw [directionalDerivation_apply, Finset.sum_eq_single j]
  · simp [Algebra.smul_def]
  · exact fun i _ hij ↦ by simp [pderiv_X, Pi.single_eq_of_ne hij.symm]
  · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

/-- Every directional derivation vanishes on constant polynomials `C c`. -/
theorem directionalDerivation_C (v : σ → R) (c : R) :
    directionalDerivation v (C c) = 0 := (directionalDerivation v).map_algebraMap c

/-- The directional derivation along the zero direction vector is the zero derivation. -/
@[simp]
theorem directionalDerivation_zero : directionalDerivation (0 : σ → R) = 0 := by
  ext f; simp [directionalDerivation_apply]

/-- `PaperLib.MvPolynomial.directionalDerivation` preserves addition in the direction vector. -/
theorem directionalDerivation_add (u w : σ → R) :
    directionalDerivation (u + w) = directionalDerivation u + directionalDerivation w := by
  ext f; simp [directionalDerivation_apply, add_smul, Finset.sum_add_distrib]

/-- `PaperLib.MvPolynomial.directionalDerivation` commutes with scalar multiplication in the
direction vector. -/
theorem directionalDerivation_smul (c : R) (v : σ → R) :
    directionalDerivation (c • v) = c • directionalDerivation v := by
  ext f; simp [directionalDerivation_apply, mul_smul, Finset.smul_sum]

/-- Evaluating `directionalDerivation v f` at `z : σ → R` agrees with `directionalDerivAt z v f`. -/
@[simp]
theorem eval_directionalDerivation (z v : σ → R) (f : MvPolynomial σ R) :
    eval z (directionalDerivation v f) = directionalDerivAt z v f := by
  simp [directionalDerivation_apply, directionalDerivAt_apply, Algebra.smul_def]

end DirectionalDerivationSemiring

section DirectionalDerivationRing

variable {σ R : Type*} [CommRing R] [Fintype σ]

/-- Univariate Taylor line derivative chain rule: differentiating `taylorLinePoly z v f` with
respect to the line parameter agrees with `taylorLinePoly z v (directionalDerivation v f)`. -/
theorem derivative_taylorLinePoly (z v : σ → R) (f : MvPolynomial σ R) :
    (taylorLinePoly z v f).derivative = taylorLinePoly z v (directionalDerivation v f) := by
  induction f using _root_.MvPolynomial.induction_on with
  | C c =>
    rw [taylorLinePoly_C, Polynomial.derivative_C, directionalDerivation_C, taylorLinePoly_zero]
  | add p q ihp ihq =>
    rw [taylorLinePoly_add, Polynomial.derivative_add, ihp, ihq, map_add, taylorLinePoly_add]
  | mul_X p j ihp =>
    rw [taylorLinePoly_mul, taylorLinePoly_X, Polynomial.derivative_mul, ihp,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, taylorLinePoly_add,
      taylorLinePoly_mul, taylorLinePoly_mul, directionalDerivation_X, taylorLinePoly_C,
      taylorLinePoly_X]
    simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul,
      Polynomial.derivative_X, zero_add, zero_mul, mul_one]
    ring

/-- Iterated univariate Taylor line derivative chain rule: the `k`-th derivative of
`taylorLinePoly z v f` equals `taylorLinePoly z v ((directionalDerivation v)^[k] f)`. -/
theorem iterate_derivative_taylorLinePoly (z v : σ → R) (f : MvPolynomial σ R) (k : ℕ) :
    Polynomial.derivative^[k] (taylorLinePoly z v f) =
      taylorLinePoly z v ((directionalDerivation v)^[k] f) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← derivative_taylorLinePoly, ih]

end DirectionalDerivationRing

end PaperLib.MvPolynomial

namespace PaperLib.AlgebraicGeometry

open _root_.MvPolynomial

section ZariskiConeDefs

variable {σ τ K : Type*} [Field K] [Fintype σ]

/-- The intrinsic Zariski cone tangent subspace `T_z Z ≤ (σ → K)` of a subset `Z ⊆ (σ → K)` at
`z : σ → K`, consisting of all vectors `v` whose directional derivative at `z` annihilates every
polynomial in `MvPolynomial.vanishingIdeal K Z`. -/
noncomputable def zariskiConeTangent (Z : Set (σ → K)) (z : σ → K) :
    Submodule K (σ → K) where
  carrier := {v | ∀ f ∈ vanishingIdeal K Z, directionalDerivAt z v f = 0}
  add_mem' {u w} hu hw f hf := by
    rw [directionalDerivAt_add_left, LinearMap.add_apply, hu f hf, hw f hf, add_zero]
  zero_mem' f _ := by simp
  smul_mem' c {v} hv f hf := by
    rw [directionalDerivAt_smul_left, LinearMap.smul_apply, hv f hf, smul_zero]

/-- Definitional carrier equality for `PaperLib.AlgebraicGeometry.zariskiConeTangent`. -/
theorem zariskiConeTangent_def (Z : Set (σ → K)) (z : σ → K) :
    (zariskiConeTangent Z z : Set (σ → K)) =
      {v | ∀ f ∈ vanishingIdeal K Z, directionalDerivAt z v f = 0} := by
  ext v
  rfl

/-- Membership characterization for `PaperLib.AlgebraicGeometry.zariskiConeTangent`. -/
@[grind =]
theorem mem_zariskiConeTangent_iff {Z : Set (σ → K)} {z v : σ → K} :
    v ∈ zariskiConeTangent Z z ↔
      ∀ f ∈ vanishingIdeal K Z, directionalDerivAt z v f = 0 := by
  simp [zariskiConeTangent]

/-- `PaperLib.AlgebraicGeometry.zariskiConeTangent` is monotone with respect to subset inclusion on
`Z` (since `MvPolynomial.vanishingIdeal` reverses inclusions). -/
theorem zariskiConeTangent_monotone (z : σ → K) :
    Monotone (fun Z : Set (σ → K) ↦ zariskiConeTangent Z z) :=
  fun _ _ hAB _ hv f hf ↦ hv f (vanishingIdeal_anti_mono hAB hf)

/-- When `MvPolynomial.vanishingIdeal K Z` is generated by a polynomial family `g : τ →
MvPolynomial σ K`, the intrinsic Zariski tangent subspace `zariskiConeTangent Z z` at any point
`z ∈ zeroLocus K (vanishingIdeal K Z)` coincides with the Jacobian kernel
`MvPolynomial.zariskiTangentSubspace g z`. -/
theorem zariskiConeTangent_eq_zariskiTangentSubspace
    {Z : Set (σ → K)} {g : τ → MvPolynomial σ K} (z : σ → K)
    (hz : z ∈ zeroLocus K (vanishingIdeal K Z))
    (hgen : vanishingIdeal K Z = Ideal.span (Set.range g)) :
    zariskiConeTangent Z z = zariskiTangentSubspace g z := by
  ext v
  rw [mem_zariskiConeTangent_iff, hgen, mem_zariskiTangentSubspace_iff, funext_iff]
  refine ⟨fun hv j ↦ ?_, fun hv f hf ↦ ?_⟩
  · rw [Pi.zero_apply, ← directionalDerivAt_eq_mulVec_jacobiMatrixAt]
    exact hv (g j) (Ideal.subset_span ⟨j, rfl⟩)
  · have hzeval : ∀ p ∈ Ideal.span (Set.range g), eval z p = 0 := fun p hp ↦ by
      simpa [aeval_eq_eval] using mem_zeroLocus_iff.mp hz p (hgen ▸ hp)
    refine Submodule.span_induction (p := fun f _ ↦ directionalDerivAt z v f = 0)
      (fun p hp ↦ ?_) (by simp) (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun a b hb_mem hb ↦ by
        rw [smul_eq_mul, directionalDerivAt_mul, hzeval b hb_mem, zero_mul, add_zero, hb,
          mul_zero])
      hf
    obtain ⟨j, rfl⟩ := hp
    rw [directionalDerivAt_eq_mulVec_jacobiMatrixAt]
    exact hv j

/-- Variant of `zariskiConeTangent_eq_zariskiTangentSubspace` for `z ∈ Z`. -/
theorem zariskiConeTangent_eq_zariskiTangentSubspace_of_mem {Z : Set (σ → K)}
    {g : τ → MvPolynomial σ K} {z : σ → K} (hz : z ∈ Z)
    (hgen : vanishingIdeal K Z = Ideal.span (Set.range g)) :
    zariskiConeTangent Z z = zariskiTangentSubspace g z :=
  zariskiConeTangent_eq_zariskiTangentSubspace z (zeroLocus_vanishingIdeal_le Z hz) hgen

/-- Affine line tangency over an infinite field: if the affine line `t ↦ z + t • v` lies inside `Z`
for all `t : K`, then `v ∈ zariskiConeTangent Z z`. -/
theorem mem_zariskiConeTangent_of_forall_add_smul_mem [Infinite K]
    {Z : Set (σ → K)} {z v : σ → K} (hline : ∀ t : K, z + t • v ∈ Z) :
    v ∈ zariskiConeTangent Z z := by
  rw [mem_zariskiConeTangent_iff]
  intro f hf
  have htaylor : taylorLinePoly z v f = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_univ.mono fun t _ ↦ ?_)
    change (taylorLinePoly z v f).eval t = 0
    rw [eval_taylorLinePoly, ← aeval_eq_eval]
    exact mem_vanishingIdeal_iff.mp hf (z + t • v) (hline t)
  have hz0 : eval z f = 0 := by
    have h0 := hline 0
    simp only [zero_smul, add_zero] at h0
    rw [← aeval_eq_eval]
    exact mem_vanishingIdeal_iff.mp hf z h0
  have hdvd := dvd_X_sq_taylorLinePoly_sub z v f
  rw [htaylor, hz0, map_zero, zero_add, zero_sub, dvd_neg] at hdvd
  rcases hdvd with ⟨q, hq⟩
  have hcoeff := congr_arg (fun p : Polynomial K ↦ p.coeff 1) hq
  rw [Polynomial.coeff_C_mul_X] at hcoeff
  simpa [sq, mul_assoc] using hcoeff

/-- Over an infinite field `K`, the Zariski tangent space of the full affine space `Set.univ` at
any point `z` is `⊤`. -/
@[simp]
theorem zariskiConeTangent_univ [Infinite K] (z : σ → K) :
    zariskiConeTangent (Set.univ : Set (σ → K)) z = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_zariskiConeTangent_of_forall_add_smul_mem fun _ ↦ Set.mem_univ _

private noncomputable def linearFunctionalPoly [DecidableEq σ] (φ : Module.Dual K (σ → K)) :
    MvPolynomial σ K :=
  ∑ i : σ, C (φ (Pi.single i 1)) * X i

private theorem eval_linearFunctionalPoly [DecidableEq σ] (φ : Module.Dual K (σ → K))
    (x : σ → K) :
    eval x (linearFunctionalPoly φ) = φ x := by
  have hx : x = ∑ i : σ, x i • Pi.single i (1 : K) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  simp only [linearFunctionalPoly, map_sum, map_mul, eval_C, eval_X, map_smul, smul_eq_mul,
    mul_comm]

private theorem directionalDerivAt_linearFunctionalPoly [DecidableEq σ]
    (φ : Module.Dual K (σ → K)) (z v : σ → K) :
    directionalDerivAt z v (linearFunctionalPoly φ) = φ v := by
  have hv : v = ∑ i : σ, v i • Pi.single i (1 : K) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp only [linearFunctionalPoly, map_sum, directionalDerivAt_mul, directionalDerivAt_C,
    zero_mul, zero_add, directionalDerivAt_X, eval_C, map_smul, smul_eq_mul, mul_comm]

/-- Over an infinite field `K`, the Zariski cone tangent space of a linear subspace
`L : Submodule K (σ → K)` at any point `z ∈ L` is `L` itself. -/
theorem zariskiConeTangent_submodule [Infinite K] (L : Submodule K (σ → K)) {z : σ → K}
    (hz : z ∈ L) :
    zariskiConeTangent (L : Set (σ → K)) z = L := by
  classical
  apply le_antisymm
  · intro v hv
    have hmem : v ∈ (Submodule.dualAnnihilator L).dualCoannihilator := by
      rw [Submodule.mem_dualCoannihilator]
      intro φ hφ
      rw [Submodule.mem_dualAnnihilator] at hφ
      have hf : linearFunctionalPoly φ ∈ vanishingIdeal K (L : Set (σ → K)) := by
        rw [mem_vanishingIdeal_iff]
        intro y hy
        rw [aeval_eq_eval, eval_linearFunctionalPoly]
        exact hφ y hy
      simpa [directionalDerivAt_linearFunctionalPoly] using mem_zariskiConeTangent_iff.mp hv _ hf
    rwa [Subspace.dualAnnihilator_dualCoannihilator_eq] at hmem
  · intro v hv
    exact mem_zariskiConeTangent_of_forall_add_smul_mem fun t ↦ L.add_mem hz (L.smul_mem t hv)

/-- The Zariski cone vertex `Vert(Z, U) = ⨅ z ∈ U, zariskiConeTangent Z z ≤ (σ → K)` of `Z` along
a subset `U ⊆ (σ → K)`. -/
noncomputable def zariskiConeVertex (Z U : Set (σ → K)) : Submodule K (σ → K) :=
  ⨅ z ∈ U, zariskiConeTangent Z z

/-- Definitional infimum formula for `PaperLib.AlgebraicGeometry.zariskiConeVertex`. -/
theorem zariskiConeVertex_def (Z U : Set (σ → K)) :
    zariskiConeVertex Z U = ⨅ z ∈ U, zariskiConeTangent Z z := by
  simp [zariskiConeVertex]

/-- Membership characterization for `PaperLib.AlgebraicGeometry.zariskiConeVertex`. -/
@[grind =]
theorem mem_zariskiConeVertex_iff {Z U : Set (σ → K)} {v : σ → K} :
    v ∈ zariskiConeVertex Z U ↔ ∀ z ∈ U, v ∈ zariskiConeTangent Z z := by
  simp [zariskiConeVertex_def]

/-- For every `z ∈ U`, `zariskiConeVertex Z U` is contained in `zariskiConeTangent Z z`. -/
theorem zariskiConeVertex_le_zariskiConeTangent {Z U : Set (σ → K)} {z : σ → K} (hz : z ∈ U) :
    zariskiConeVertex Z U ≤ zariskiConeTangent Z z := biInf_le _ hz

/-- `zariskiConeVertex Z U` is antitone in the locus `U`. -/
theorem zariskiConeVertex_anti_right (Z : Set (σ → K)) : Antitone (zariskiConeVertex Z) :=
  fun _ _ hUV ↦ biInf_mono hUV

/-- A submodule `W` is contained in `zariskiConeVertex Z U` if and only if
`W ≤ zariskiConeTangent Z z` for every `z ∈ U`. -/
@[grind =]
theorem le_zariskiConeVertex_iff {Z U : Set (σ → K)} {W : Submodule K (σ → K)} :
    W ≤ zariskiConeVertex Z U ↔ ∀ z ∈ U, W ≤ zariskiConeTangent Z z :=
  le_iInf₂_iff

/-- If `W ≤ zariskiConeTangent Z z` for every `z ∈ U`, then `W ≤ zariskiConeVertex Z U`. -/
theorem le_zariskiConeVertex {Z U : Set (σ → K)} {W : Submodule K (σ → K)}
    (hWU : ∀ z ∈ U, W ≤ zariskiConeTangent Z z) :
    W ≤ zariskiConeVertex Z U :=
  le_iInf₂ hWU

end ZariskiConeDefs

section ProjectiveConeNoFintype

variable {σ K : Type*} [Field K]

/-- A pair `(Z, U)` of subsets of `σ → K` is a *projective cone* if `Z` is Zariski-closed,
invariant under scalar multiplication by `K`, and `U ⊆ Z` is a nonempty Zariski-dense subset of
`Z`. -/
structure IsProjectiveCone (Z U : Set (σ → K)) : Prop where
  /-- `Z` is Zariski-closed: `V(I(Z)) = Z`. -/
  zeroLocus_vanishingIdeal : zeroLocus K (vanishingIdeal K Z) = Z
  /-- `Z` is scale-invariant under `K`. -/
  smul_mem : ∀ (c : K) {x : σ → K}, x ∈ Z → c • x ∈ Z
  /-- The dense locus `U` is nonempty. -/
  nonempty : U.Nonempty
  /-- `U` is contained in `Z`. -/
  subset : U ⊆ Z
  /-- `U` is Zariski-dense in `Z`: `I(U) ≤ I(Z)`. -/
  vanishingIdeal_le : vanishingIdeal K U ≤ vanishingIdeal K Z

/-- Characterization of `PaperLib.AlgebraicGeometry.IsProjectiveCone` by its cone axioms. -/
theorem isProjectiveCone_iff {Z U : Set (σ → K)} :
    IsProjectiveCone Z U ↔
      zeroLocus K (vanishingIdeal K Z) = Z ∧
      (∀ (c : K) {x : σ → K}, x ∈ Z → c • x ∈ Z) ∧
      U.Nonempty ∧
      U ⊆ Z ∧
      vanishingIdeal K U ≤ vanishingIdeal K Z :=
  ⟨fun h ↦
      ⟨h.zeroLocus_vanishingIdeal, h.smul_mem, h.nonempty, h.subset, h.vanishingIdeal_le⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Every projective cone contains `0`. -/
theorem IsProjectiveCone.zero_mem {Z U : Set (σ → K)} (hZ : IsProjectiveCone Z U) :
    (0 : σ → K) ∈ Z := by
  obtain ⟨u, hu⟩ := hZ.nonempty
  simpa using hZ.smul_mem 0 (hZ.subset hu)

end ProjectiveConeNoFintype

section SmoothProjectiveConeDef

variable {σ K : Type*} [Field K] [Fintype σ]

/-- A pair `(Z, U)` of subsets of `σ → K` is a *smooth projective cone* if it is a projective cone
whose vanishing ideal `vanishingIdeal K Z` is prime (irreducibility) and whose Zariski cone tangent
space has dimension equal to the Krull dimension of `MvPolynomial σ K ⧸ vanishingIdeal K Z` at
every nonzero point `x ∈ Z \ {0}` (smoothness of the underlying projective variety). -/
structure IsSmoothProjectiveCone (Z U : Set (σ → K)) : Prop extends IsProjectiveCone Z U where
  /-- `I(Z)` is prime, i.e., `Z` is irreducible. -/
  isPrime_vanishingIdeal : (vanishingIdeal K Z).IsPrime
  /-- Smoothness away from the origin: `finrank K (T_x Z) = dim (K[X_σ] / I(Z))` for every
  `x ∈ Z \ {0}`. -/
  finrank_zariskiConeTangent_eq :
    ∀ {x : σ → K}, x ∈ Z → x ≠ 0 →
      Module.finrank K (zariskiConeTangent Z x) =
        ((ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K Z)).unbotD 0).toNat

/-- Characterization of `PaperLib.AlgebraicGeometry.IsSmoothProjectiveCone`. -/
theorem isSmoothProjectiveCone_iff {Z U : Set (σ → K)} :
    IsSmoothProjectiveCone Z U ↔
      IsProjectiveCone Z U ∧
      (vanishingIdeal K Z).IsPrime ∧
      (∀ {x : σ → K}, x ∈ Z → x ≠ 0 →
        Module.finrank K (zariskiConeTangent Z x) =
          ((ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K Z)).unbotD 0).toNat) :=
  ⟨fun h ↦ ⟨h.toIsProjectiveCone, h.isPrime_vanishingIdeal, h.finrank_zariskiConeTangent_eq⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

end SmoothProjectiveConeDef

section ConeLinearity

variable {σ K : Type*} [Field K] [Fintype σ]

/-- For a projective cone `(Z, U)` and any vertex vector `w ∈ zariskiConeVertex Z U`, the
directional derivation `PaperLib.MvPolynomial.directionalDerivation w` preserves
`vanishingIdeal K Z`. -/
theorem IsProjectiveCone.directionalDerivation_mem_vanishingIdeal
    {Z U : Set (σ → K)} (hZ : IsProjectiveCone Z U)
    {w : σ → K} (hw : w ∈ zariskiConeVertex Z U)
    {f : MvPolynomial σ K} (hf : f ∈ vanishingIdeal K Z) :
    PaperLib.MvPolynomial.directionalDerivation w f ∈ vanishingIdeal K Z := by
  apply hZ.vanishingIdeal_le
  rw [mem_vanishingIdeal_iff]
  intro u hu
  rw [aeval_eq_eval, PaperLib.MvPolynomial.eval_directionalDerivation]
  exact mem_zariskiConeTangent_iff.mp (mem_zariskiConeVertex_iff.mp hw u hu) f hf

/-- Iterated directional derivations along `w ∈ zariskiConeVertex Z U` preserve
`vanishingIdeal K Z`. -/
theorem IsProjectiveCone.iterate_directionalDerivation_mem_vanishingIdeal
    {Z U : Set (σ → K)} (hZ : IsProjectiveCone Z U) {w : σ → K}
    (hw : w ∈ zariskiConeVertex Z U) {f : MvPolynomial σ K}
    (hf : f ∈ vanishingIdeal K Z) (k : ℕ) :
    (PaperLib.MvPolynomial.directionalDerivation w)^[k] f ∈ vanishingIdeal K Z := by
  induction k with
  | zero => exact hf
  | succ _ ih =>
    exact Function.iterate_succ_apply' _ _ _ ▸ hZ.directionalDerivation_mem_vanishingIdeal hw ih

/-- Over a field of characteristic zero, any projective cone `(Z, U)` is invariant under affine
translations by scalar multiples of vectors in `zariskiConeVertex Z U`. -/
theorem IsProjectiveCone.add_smul_mem [CharZero K]
    {Z U : Set (σ → K)} (hZ : IsProjectiveCone Z U)
    {w : σ → K} (hw : w ∈ zariskiConeVertex Z U)
    {y : σ → K} (hy : y ∈ Z) (t : K) :
    y + t • w ∈ Z := by
  rw [← hZ.zeroLocus_vanishingIdeal, mem_zeroLocus_iff]
  intro f hf
  have hpoly : taylorLinePoly y w f = 0 := by
    ext k
    rw [Polynomial.coeff_zero]
    have hcoeff := Polynomial.coeff_iterate_derivative (k := k) (taylorLinePoly y w f) 0
    rw [zero_add, Nat.descFactorial_self, PaperLib.MvPolynomial.iterate_derivative_taylorLinePoly,
      Polynomial.coeff_zero_eq_eval_zero, eval_zero_taylorLinePoly, ← aeval_eq_eval] at hcoeff
    have hmem := hZ.iterate_directionalDerivation_mem_vanishingIdeal hw hf k
    have heval : aeval y ((PaperLib.MvPolynomial.directionalDerivation w)^[k] f) = 0 :=
      mem_vanishingIdeal_iff.mp hmem y hy
    rw [heval, nsmul_eq_mul] at hcoeff
    exact (mul_eq_zero.mp hcoeff.symm).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [aeval_eq_eval, ← eval_taylorLinePoly, hpoly, Polynomial.eval_zero]

/-- Over a field of characteristic zero, the Zariski cone vertex `zariskiConeVertex Z U` of a
projective cone `(Z, U)` is contained in `Z`. -/
theorem IsProjectiveCone.zariskiConeVertex_subset [CharZero K]
    {Z U : Set (σ → K)} (hZ : IsProjectiveCone Z U) :
    (zariskiConeVertex Z U : Set (σ → K)) ⊆ Z := by
  intro w hw
  simpa using hZ.add_smul_mem hw hZ.zero_mem 1

end ConeLinearity

section SubmoduleAndKrullHelpers

private theorem submodule_algEquiv {σ K : Type*} [Field K] [Finite σ] [Infinite K]
    (L : Submodule K (σ → K)) :
    Nonempty ((MvPolynomial σ K ⧸ vanishingIdeal K (L : Set (σ → K))) ≃ₐ[K]
      MvPolynomial (Fin (Module.finrank K L)) K) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let d := Module.finrank K L
  let b : Module.Basis (Fin d) K L := Module.finBasis K L
  let ιL : (Fin d → K) →ₗ[K] (σ → K) :=
    { toFun := fun c ↦ ∑ a : Fin d, c a • (b a : σ → K)
      map_add' := fun c₁ c₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hιL_inj : Function.Injective ιL := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have hsub : (∑ a : Fin d, c a • b a : L) = 0 := by
      ext i
      simpa [ιL, Finset.sum_apply] using congr_fun hc i
    have h0 := linearIndependent_iff'.mp b.linearIndependent Finset.univ c hsub
    ext a
    exact h0 a (Finset.mem_univ a)
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective ιL (LinearMap.ker_eq_bot.mpr hιL_inj)
  let φ : MvPolynomial σ K →ₐ[K] MvPolynomial (Fin d) K :=
    aeval fun i ↦ ∑ a : Fin d, C ((b a : σ → K) i) * X a
  have hφ_eval : ∀ (c : Fin d → K) (f : MvPolynomial σ K),
      eval c (φ f) = eval (ιL c) f := fun c f ↦ by
    have hcomp := AlgHom.congr_fun
      (comp_aeval (fun i ↦ ∑ a : Fin d, C ((b a : σ → K) i) * X a) (aeval c)) f
    have hpt : (fun i : σ ↦ (aeval c) (∑ a : Fin d, C ((b a : σ → K) i) * X a)) = ιL c := by
      ext i
      simp [ιL, Finset.sum_apply, mul_comm]
    rw [← aeval_eq_eval, ← aeval_eq_eval, ← AlgHom.comp_apply, hcomp, hpt]
  have hker : RingHom.ker φ.toRingHom = vanishingIdeal K (L : Set (σ → K)) := by
    ext f
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mem_vanishingIdeal_iff]
    constructor
    · intro hf v hv
      have hv_coe : (⟨v, hv⟩ : L) = ∑ a : Fin d, b.repr ⟨v, hv⟩ a • b a :=
        (b.sum_repr ⟨v, hv⟩).symm
      have hv_eq : ιL (b.repr ⟨v, hv⟩) = v := by
        ext i
        have hval := congr_fun (congrArg Subtype.val hv_coe) i
        rw [Submodule.coe_sum, Finset.sum_apply] at hval
        simpa [ιL, Finset.sum_apply] using hval.symm
      rw [aeval_eq_eval, ← hv_eq, ← hφ_eval, hf, map_zero]
    · intro hf
      refine funext fun c ↦ ?_
      rw [hφ_eval, ← aeval_eq_eval]
      refine hf (ιL c) ?_
      change (∑ a : Fin d, c a • (b a : σ → K)) ∈ L
      exact Submodule.sum_mem _ fun a _ ↦ L.smul_mem _ (b a).2
  have hsurj : Function.Surjective φ := by
    let ψ : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial σ K :=
      aeval fun a ↦ ∑ i : σ, C (π (Pi.single i 1) a) * X i
    intro g
    refine ⟨ψ g, ?_⟩
    have hcomp : φ.comp ψ = AlgHom.id K (MvPolynomial (Fin d) K) := by
      apply algHom_ext
      intro a
      have hcoord : ∀ j : Fin d,
          ∑ i : σ, (b j : σ → K) i * π (Pi.single i 1) a = if j = a then 1 else 0 := fun j ↦ by
        have hbj : (b j : σ → K) = ∑ i : σ, (b j : σ → K) i • Pi.single i (1 : K) := by
          ext i
          simp [Finset.sum_apply, Pi.single_apply]
        have hπj := congr_fun (LinearMap.congr_fun hπ (Pi.single j (1 : K))) a
        have hιj : ιL (Pi.single j (1 : K)) = (b j : σ → K) := by
          simp [ιL, Pi.single_apply, ite_smul]
        rw [LinearMap.comp_apply, hιj, hbj, map_sum] at hπj
        simpa [Finset.sum_apply, Pi.single_apply, mul_comm, eq_comm] using hπj
      have hlhs : (φ.comp ψ) (X a) =
          ∑ i : σ, C (π (Pi.single i 1) a) * ∑ j : Fin d, C ((b j : σ → K) i) * X j := by
        simp only [AlgHom.comp_apply, ψ, φ, aeval_X, map_sum, map_mul, aeval_C,
          ← C_eq_algebraMap]
      rw [hlhs, AlgHom.id_apply]
      calc
        ∑ i : σ, C (π (Pi.single i 1) a) * ∑ j : Fin d, C ((b j : σ → K) i) * X j
            = ∑ i : σ, ∑ j : Fin d,
                C (π (Pi.single i 1) a) * (C ((b j : σ → K) i) * X j) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
        _ = ∑ j : Fin d, ∑ i : σ,
                C (π (Pi.single i 1) a) * (C ((b j : σ → K) i) * X j) :=
              Finset.sum_comm
        _ = ∑ j : Fin d, C (∑ i : σ, (b j : σ → K) i * π (Pi.single i 1) a) * X j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← mul_assoc, ← C_mul, mul_comm (π (Pi.single i 1) a)]
        _ = X a := by
              simp [hcoord]
    exact AlgHom.congr_fun hcomp g
  exact ⟨(Ideal.quotientEquivAlgOfEq K hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)⟩

/-- Over an infinite field `K`, the vanishing ideal of any linear subspace
`L : Submodule K (σ → K)` is prime. -/
theorem isPrime_vanishingIdeal_submodule {σ K : Type*} [Field K] [Finite σ] [Infinite K]
    (L : Submodule K (σ → K)) :
    (vanishingIdeal K (L : Set (σ → K))).IsPrime := by
  obtain ⟨e⟩ := submodule_algEquiv L
  rw [← Ideal.Quotient.isDomain_iff_prime]
  exact e.toMulEquiv.isDomain (MvPolynomial (Fin (Module.finrank K L)) K)

/-- Over an infinite field `K`, the Krull dimension of `MvPolynomial σ K ⧸ vanishingIdeal K L`
for any linear subspace `L : Submodule K (σ → K)` equals `Module.finrank K L`. -/
theorem ringKrullDim_quotient_vanishingIdeal_submodule {σ K : Type*} [Field K] [Finite σ]
    [Infinite K] (L : Submodule K (σ → K)) :
    ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K (L : Set (σ → K))) =
      (Module.finrank K L : WithBot ℕ∞) := by
  obtain ⟨e⟩ := submodule_algEquiv L
  rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]

private theorem zeroLocus_vanishingIdeal_submodule {σ K : Type*} [Field K] [Finite σ]
    (L : Submodule K (σ → K)) :
    zeroLocus K (vanishingIdeal K (L : Set (σ → K))) = (L : Set (σ → K)) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (zeroLocus_vanishingIdeal_le (L : Set (σ → K)))
  have hmem : x ∈ (Submodule.dualAnnihilator L).dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator]
    intro φ hφ
    rw [Submodule.mem_dualAnnihilator] at hφ
    have hf : linearFunctionalPoly φ ∈ vanishingIdeal K (L : Set (σ → K)) := by
      rw [mem_vanishingIdeal_iff]
      intro y hy
      rw [aeval_eq_eval, eval_linearFunctionalPoly]
      exact hφ y hy
    simpa [aeval_eq_eval, eval_linearFunctionalPoly] using mem_zeroLocus_iff.mp hx _ hf
  rwa [Subspace.dualAnnihilator_dualCoannihilator_eq] at hmem

private theorem eq_of_isPrime_le_of_ringKrullDim_le {σ K : Type*} [Field K] [Finite σ] {d : ℕ}
    {P Q : Ideal (MvPolynomial σ K)} [P.IsPrime] [Q.IsPrime]
    (hPQ : P ≤ Q)
    (hdimP : ringKrullDim (MvPolynomial σ K ⧸ P) ≤ (d : WithBot ℕ∞))
    (hdimQ : (d : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ K ⧸ Q)) :
    P = Q := by
  let A := MvPolynomial σ K ⧸ P
  have _ : IsDomain A := Ideal.Quotient.isDomain P
  let Q' : Ideal A := Q.map (Ideal.Quotient.mk P)
  have _ : Q'.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hPQ
  have hsum := Ideal.height_add_ringKrullDim_quotient_of_finiteType K Q'
  rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hPQ)] at hsum
  have hQ'_ht : Q'.height = 0 := by
    by_contra hne
    have h1 : (1 : ℕ∞) ≤ Q'.height := Order.one_le_iff_ne_zero.mpr hne
    have hle : ((1 : ℕ∞) : WithBot ℕ∞) + (d : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by
      calc
        ((1 : ℕ∞) : WithBot ℕ∞) + (d : WithBot ℕ∞)
            ≤ (Q'.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial σ K ⧸ Q) :=
              add_le_add (WithBot.coe_le_coe.mpr h1) hdimQ
        _ = ringKrullDim A := hsum
        _ ≤ (d : WithBot ℕ∞) := hdimP
    have hle' : ((1 + d : ℕ) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by
      simpa [Nat.cast_add] using hle
    have hnat : 1 + d ≤ d := by exact_mod_cast hle'
    omega
  have hQ'_bot : Q' = ⊥ := Ideal.height_eq_zero_iff_eq_bot.mp hQ'_ht
  refine le_antisymm hPQ fun x hx ↦ ?_
  have hmem : Ideal.Quotient.mk P x ∈ Q' := Ideal.mem_map_of_mem _ hx
  rw [hQ'_bot, Ideal.mem_bot] at hmem
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmem

private theorem ringKrullDim_quotient_vanishingIdeal_eq_toNat {σ K : Type*} [Field K] [Finite σ]
    {Z : Set (σ → K)} (hZne : Z.Nonempty) :
    ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K Z) =
      (((ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K Z)).unbotD 0).toNat : WithBot ℕ∞) := by
  let _ : Fintype σ := Fintype.ofFinite σ
  let I := vanishingIdeal K Z
  obtain ⟨x, hx⟩ := hZne
  have _ : Nontrivial (MvPolynomial σ K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr fun h ↦ by
    simpa using mem_vanishingIdeal_iff.mp (h.symm ▸ Submodule.mem_top : (1 : _) ∈ I) x hx
  have _ : Algebra.FiniteType K (MvPolynomial σ K ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I) Ideal.Quotient.mk_surjective
  have _ : FiniteRingKrullDim (MvPolynomial σ K ⧸ I) := TauCeti.finiteRingKrullDim_of_finiteType K _
  cases hd : ringKrullDim (MvPolynomial σ K ⧸ I) with
  | bot => exact (ringKrullDim_ne_bot (R := MvPolynomial σ K ⧸ I) hd).elim
  | coe a => cases a with
    | top => exact (ringKrullDim_ne_top (R := MvPolynomial σ K ⧸ I) hd).elim
    | coe n =>
      change ((n : ℕ∞) : WithBot ℕ∞) =
        (((n : ℕ∞) : WithBot ℕ∞).unbotD 0).toNat
      simp [ENat.toNat_natCast]

end SubmoduleAndKrullHelpers

section SmoothConeLinearity

variable {σ K : Type*} [Field K] [Fintype σ]

/-- **Kebekus–Hwang–Mok Smooth Projective Cone Linearity Criterion**: over a field of characteristic
zero, if `(Z, U)` is a smooth projective cone and a nonzero `K`-submodule `W ≠ ⊥` satisfies
`W ≤ zariskiConeTangent Z z` for all `z ∈ U`, then `Z = zariskiConeVertex Z U` (so `Z` is a
`K`-linear subspace). -/
theorem IsSmoothProjectiveCone.eq_zariskiConeVertex_of_ne_bot_le [CharZero K]
    {Z U : Set (σ → K)} (hZ : IsSmoothProjectiveCone Z U)
    {W : Submodule K (σ → K)} (hW : W ≠ ⊥)
    (hWU : ∀ z ∈ U, W ≤ zariskiConeTangent Z z) :
    Z = (zariskiConeVertex Z U : Set (σ → K)) := by
  let _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have hwV : w ∈ zariskiConeVertex Z U := le_zariskiConeVertex hWU hwW
  have hwZ : w ∈ Z := hZ.toIsProjectiveCone.zariskiConeVertex_subset hwV
  let L : Submodule K (σ → K) := zariskiConeTangent Z w
  have hZL : Z ⊆ (L : Set (σ → K)) := by
    intro y hy
    refine mem_zariskiConeTangent_of_forall_add_smul_mem fun t ↦ ?_
    have hty : t • y ∈ Z := hZ.smul_mem t hy
    have hsum : t • y + (1 : K) • w ∈ Z := hZ.toIsProjectiveCone.add_smul_mem hwV hty 1
    simpa [one_smul, add_comm] using hsum
  have hI_le : vanishingIdeal K (L : Set (σ → K)) ≤ vanishingIdeal K Z :=
    vanishingIdeal_anti_mono hZL
  have _ : (vanishingIdeal K (L : Set (σ → K))).IsPrime := isPrime_vanishingIdeal_submodule L
  have _ : (vanishingIdeal K Z).IsPrime := hZ.isPrime_vanishingIdeal
  have hdimL : ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K (L : Set (σ → K))) =
      (Module.finrank K L : WithBot ℕ∞) := ringKrullDim_quotient_vanishingIdeal_submodule L
  have hdimZ : ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K Z) =
      (Module.finrank K L : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient_vanishingIdeal_eq_toNat ⟨w, hwZ⟩,
      hZ.finrank_zariskiConeTangent_eq hwZ hw0]
  have hI_eq : vanishingIdeal K (L : Set (σ → K)) = vanishingIdeal K Z :=
    eq_of_isPrime_le_of_ringKrullDim_le hI_le hdimL.le hdimZ.ge
  have hZ_eq_L : Z = (L : Set (σ → K)) := by
    rw [← hZ.zeroLocus_vanishingIdeal, ← hI_eq, zeroLocus_vanishingIdeal_submodule]
  have hV_eq_L : zariskiConeVertex Z U = L := by
    have htan : ∀ z ∈ U, zariskiConeTangent Z z = L := fun z hz ↦ by
      have hzL : z ∈ L := by
        change z ∈ (L : Set (σ → K))
        rw [← hZ_eq_L]
        exact hZ.subset hz
      calc
        zariskiConeTangent Z z = zariskiConeTangent (L : Set (σ → K)) z := by
          rw [hZ_eq_L]
        _ = L := zariskiConeTangent_submodule L hzL
    obtain ⟨u₀, hu₀⟩ := hZ.nonempty
    refine le_antisymm ?_ (le_iInf₂ fun z hz ↦ (htan z hz).ge)
    exact (zariskiConeVertex_le_zariskiConeTangent hu₀).trans (htan u₀ hu₀).le
  rw [hV_eq_L, hZ_eq_L]

/-- **Single-Component Collapse of Projectively Disjoint Smooth Cones**: over a field of
characteristic zero, if `(Z i, U i)` is a family of smooth projective cones whose tangent spaces on
`U i` all contain a common nonzero submodule `W ≠ ⊥`, and if `Z i ∩ Z j ⊆ {0}` whenever `i ≠ j`,
then any two indices `i, j : ι` are equal. -/
theorem eq_of_disjoint_isSmoothProjectiveCone [CharZero K] {ι : Type*}
    {Z U : ι → Set (σ → K)} (hZ : ∀ i, IsSmoothProjectiveCone (Z i) (U i))
    {W : Submodule K (σ → K)} (hW : W ≠ ⊥)
    (hWU : ∀ i, ∀ z ∈ U i, W ≤ zariskiConeTangent (Z i) z)
    (hdisj : ∀ ⦃i j : ι⦄, i ≠ j → Z i ∩ Z j ⊆ {0}) (i j : ι) : i = j := by
  by_contra hij
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have hmem (k : ι) : w ∈ Z k :=
    (hZ k).eq_zariskiConeVertex_of_ne_bot_le hW (hWU k) ▸
      le_zariskiConeVertex (hWU k) hwW
  exact hw0 (hdisj hij ⟨hmem i, hmem j⟩)

end SmoothConeLinearity

section LinearSubspaceWitnesses

variable {σ K : Type*} [Field K] [Infinite K] [Fintype σ]

/-- Every linear subspace `L : Submodule K (σ → K)` paired with any nonempty Zariski-dense subset
`U ⊆ L` is a smooth projective cone over an infinite field `K`. -/
theorem isSmoothProjectiveCone_submodule (L : Submodule K (σ → K)) {U : Set (σ → K)}
    (hUne : U.Nonempty) (hUL : U ⊆ (L : Set (σ → K)))
    (hUdense : vanishingIdeal K U ≤ vanishingIdeal K (L : Set (σ → K))) :
    IsSmoothProjectiveCone (L : Set (σ → K)) U where
  zeroLocus_vanishingIdeal := zeroLocus_vanishingIdeal_submodule L
  smul_mem c _ hx := L.smul_mem c hx
  nonempty := hUne
  subset := hUL
  vanishingIdeal_le := hUdense
  isPrime_vanishingIdeal := isPrime_vanishingIdeal_submodule L
  finrank_zariskiConeTangent_eq {x} hx _ := by
    rw [zariskiConeTangent_submodule L hx, ringKrullDim_quotient_vanishingIdeal_submodule L]
    rfl

/-- Over an infinite field `K`, `zariskiConeVertex (L : Set (σ → K)) U = L` for any nonempty
subset `U ⊆ L`. -/
theorem zariskiConeVertex_submodule_eq (L : Submodule K (σ → K)) {U : Set (σ → K)}
    (hUne : U.Nonempty) (hUL : U ⊆ (L : Set (σ → K))) :
    zariskiConeVertex (L : Set (σ → K)) U = L := by
  obtain ⟨u₀, hu₀⟩ := hUne
  refine le_antisymm ?_ (le_iInf₂ fun z hz ↦ (zariskiConeTangent_submodule L (hUL hz)).ge)
  exact (zariskiConeVertex_le_zariskiConeTangent hu₀).trans
    (zariskiConeTangent_submodule L (hUL hu₀)).le

/-- Over an infinite field `K`, the full affine space `(Set.univ, Set.univ)` is a smooth
projective cone equal to its Zariski cone vertex. -/
theorem isSmoothProjectiveCone_univ :
    IsSmoothProjectiveCone (Set.univ : Set (σ → K)) (Set.univ : Set (σ → K)) ∧
      (Set.univ : Set (σ → K)) =
        (zariskiConeVertex (Set.univ : Set (σ → K)) (Set.univ : Set (σ → K)) : Set (σ → K)) := by
  refine ⟨?_, by ext; simp [mem_zariskiConeVertex_iff]⟩
  simpa using isSmoothProjectiveCone_submodule (⊤ : Submodule K (σ → K))
    (Set.univ_nonempty) (Set.Subset.refl _) le_rfl

end LinearSubspaceWitnesses

section QuadricConeWitness

/-- The homogeneous quadratic polynomial `X 1 ^ 2 - X 0 * X 2 : MvPolynomial (Fin 3) K` defining
the standard quadratic VMRT cone in `K³`. -/
noncomputable def quadricConePoly (K : Type*) [CommRing K] : MvPolynomial (Fin 3) K :=
  X 1 ^ 2 - X 0 * X 2

/-- Definitional formula for `PaperLib.AlgebraicGeometry.quadricConePoly`. -/
theorem quadricConePoly_def (K : Type*) [CommRing K] :
    quadricConePoly K = (X 1 ^ 2 - X 0 * X 2 : MvPolynomial (Fin 3) K) := by
  simp [quadricConePoly]

/-- Pointwise evaluation of `PaperLib.AlgebraicGeometry.quadricConePoly K` at `v : Fin 3 → K`. -/
@[simp, grind =]
theorem eval_quadricConePoly {K : Type*} [CommRing K] (v : Fin 3 → K) :
    eval v (quadricConePoly K) = v 1 ^ 2 - v 0 * v 2 := by
  simp [quadricConePoly_def]

/-- The quadratic cone `{v : Fin 3 → K | v 1 ^ 2 - v 0 * v 2 = 0}` in `K³`. -/
def quadricConeSet (K : Type*) [CommRing K] : Set (Fin 3 → K) :=
  {v | v 1 ^ 2 - v 0 * v 2 = 0}

/-- Definitional set formula for `PaperLib.AlgebraicGeometry.quadricConeSet`. -/
theorem quadricConeSet_def (K : Type*) [CommRing K] :
    quadricConeSet K = {v : Fin 3 → K | v 1 ^ 2 - v 0 * v 2 = 0} := by
  simp [quadricConeSet]

/-- Membership characterization for `PaperLib.AlgebraicGeometry.quadricConeSet`. -/
@[simp, grind =]
theorem mem_quadricConeSet_iff {K : Type*} [CommRing K] {v : Fin 3 → K} :
    v ∈ quadricConeSet K ↔ v 1 ^ 2 - v 0 * v 2 = 0 := by
  simp [quadricConeSet]

/-- The punctured smooth locus `quadricConeSet K \ {0}` of the quadratic cone in `K³`. -/
def quadricConeSmoothLocus (K : Type*) [CommRing K] : Set (Fin 3 → K) :=
  quadricConeSet K \ {0}

/-- Definitional set formula for `PaperLib.AlgebraicGeometry.quadricConeSmoothLocus`. -/
theorem quadricConeSmoothLocus_def (K : Type*) [CommRing K] :
    quadricConeSmoothLocus K = quadricConeSet K \ {0} := by
  simp [quadricConeSmoothLocus]

/-- Membership characterization for `PaperLib.AlgebraicGeometry.quadricConeSmoothLocus`. -/
@[grind =]
theorem mem_quadricConeSmoothLocus_iff {K : Type*} [CommRing K] {v : Fin 3 → K} :
    v ∈ quadricConeSmoothLocus K ↔ v ∈ quadricConeSet K ∧ v ≠ 0 := by
  simp [quadricConeSmoothLocus_def]

private theorem exists_mod_quadricConePoly {K : Type*} [CommRing K] (f : MvPolynomial (Fin 3) K) :
    ∃ (g : MvPolynomial (Fin 3) K) (r₀ r₁ : MvPolynomial (Fin 2) K),
      f = g * quadricConePoly K + rename ![0, 2] r₀ + rename ![0, 2] r₁ * X 1 := by
  induction f using _root_.MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, 0, by simp⟩
  | add p q ihp ihq =>
    rcases ihp with ⟨gp, r0p, r1p, rfl⟩
    rcases ihq with ⟨gq, r0q, r1q, rfl⟩
    exact ⟨gp + gq, r0p + r0q, r1p + r1q, by simp only [map_add]; ring⟩
  | mul_X p i ihp =>
    rcases ihp with ⟨g, r₀, r₁, rfl⟩
    fin_cases i
    · refine ⟨g * X 0, r₀ * X 0, r₁ * X 0, ?_⟩
      change (g * quadricConePoly K + rename ![0, 2] r₀ + rename ![0, 2] r₁ * X 1) * X 0 = _
      simp only [map_mul, rename_X, Matrix.cons_val_zero]; ring
    · refine ⟨g * X 1 + rename ![0, 2] r₁, r₁ * X 0 * X 1, r₀, ?_⟩
      change (g * quadricConePoly K + rename ![0, 2] r₀ + rename ![0, 2] r₁ * X 1) * X 1 = _
      simp only [quadricConePoly_def, map_mul, rename_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    · refine ⟨g * X 2, r₀ * X 1, r₁ * X 1, ?_⟩
      change (g * quadricConePoly K + rename ![0, 2] r₀ + rename ![0, 2] r₁ * X 1) * X 2 = _
      simp only [map_mul, rename_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

private theorem mvPoly_fin2_eq_zero_of_eval_sq {K : Type*} [Field K] [Infinite K]
    {r : MvPolynomial (Fin 2) K}
    (hr : ∀ s t : K, s ≠ 0 → t ≠ 0 → eval ![s ^ 2, t ^ 2] r = 0) :
    r = 0 := by
  rw [← expand_eq_zero (p := 2) (by positivity)]
  refine funext_set (fun _ ↦ Set.univ \ {0})
    (fun _ ↦ Set.infinite_univ.sdiff (Set.finite_singleton 0)) fun x hx ↦ ?_
  rw [eval_expand, map_zero]
  have hx0 : x 0 ≠ 0 := (hx 0 (Set.mem_univ 0)).2
  have hx1 : x 1 ≠ 0 := (hx 1 (Set.mem_univ 1)).2
  have hvec : x ^ 2 = ![(x 0) ^ 2, (x 1) ^ 2] := by ext i; fin_cases i <;> rfl
  rw [hvec]
  exact hr (x 0) (x 1) hx0 hx1

/-- The vanishing ideal of the punctured quadratic cone `quadricConeSmoothLocus K` in
`MvPolynomial (Fin 3) K` is generated by `quadricConePoly K`. -/
theorem vanishingIdeal_quadricConeSmoothLocus {K : Type*} [Field K] [NeZero (2 : K)] [Infinite K] :
    vanishingIdeal K (quadricConeSmoothLocus K) = Ideal.span {quadricConePoly K} := by
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr ?_)
  · obtain ⟨g, r₀, r₁, rfl⟩ := exists_mod_quadricConePoly f
    have hpar : ∀ s t : K, s ≠ 0 → t ≠ 0 →
        eval ![s ^ 2, t ^ 2] r₀ + s * t * eval ![s ^ 2, t ^ 2] r₁ = 0 := by
      intro s t hs ht
      let pt : Fin 3 → K := ![s ^ 2, s * t, t ^ 2]
      have hpt0 : pt 0 = s ^ 2 := rfl
      have hpt1 : pt 1 = s * t := rfl
      have hpt2 : pt 2 = t ^ 2 := rfl
      have hmem : pt ∈ quadricConeSmoothLocus K := by
        rw [mem_quadricConeSmoothLocus_iff]
        refine ⟨by rw [mem_quadricConeSet_iff, hpt0, hpt1, hpt2]; ring,
          fun h0 ↦ mul_self_ne_zero.mpr hs (by simpa [sq, hpt0] using congr_fun h0 0)⟩
      have hev := mem_vanishingIdeal_iff.mp hf pt hmem
      rw [aeval_eq_eval] at hev
      have hq : eval pt (quadricConePoly K) = 0 := by
        rw [eval_quadricConePoly, hpt0, hpt1, hpt2]; ring
      have hcomp : (pt ∘ ![0, 2] : Fin 2 → K) = ![s ^ 2, t ^ 2] := by ext i; fin_cases i <;> rfl
      simp only [map_add, map_mul, hq, mul_zero, zero_add, eval_rename, hcomp, eval_X, hpt1] at hev
      simpa [add_assoc, mul_comm (eval ![s ^ 2, t ^ 2] r₁)] using hev
    have hr0 : r₀ = 0 := mvPoly_fin2_eq_zero_of_eval_sq fun s t hs ht ↦ by
      have hpos := hpar s t hs ht
      have hneg := hpar (-s) t (neg_ne_zero.mpr hs) ht
      simp only [even_two.neg_pow, neg_mul] at hneg
      have hsum : (2 : K) * eval ![s ^ 2, t ^ 2] r₀ = 0 := by
        calc
          (2 : K) * eval ![s ^ 2, t ^ 2] r₀
              = (eval ![s ^ 2, t ^ 2] r₀ + s * t * eval ![s ^ 2, t ^ 2] r₁) +
                (eval ![s ^ 2, t ^ 2] r₀ + -(s * t * eval ![s ^ 2, t ^ 2] r₁)) := by ring
          _ = 0 := by rw [hpos, hneg, add_zero]
      exact (mul_eq_zero.mp hsum).resolve_left NeZero.out
    have hr1 : r₁ = 0 := mvPoly_fin2_eq_zero_of_eval_sq fun s t hs ht ↦ by
      have hpos := hpar s t hs ht
      rw [hr0, map_zero, zero_add, mul_eq_zero, mul_eq_zero] at hpos
      exact hpos.resolve_left (not_or.mpr ⟨hs, ht⟩)
    rw [hr0, hr1, map_zero, zero_mul, add_zero, add_zero]
    exact Ideal.mul_mem_left _ g (Ideal.subset_span rfl)
  · rintro _ rfl
    exact mem_vanishingIdeal_iff.mpr fun v hv ↦ by
      rw [aeval_eq_eval, eval_quadricConePoly]; exact (mem_quadricConeSmoothLocus_iff.mp hv).1

/-- The vanishing ideal of the quadratic cone `quadricConeSet K` in `MvPolynomial (Fin 3) K` is
generated by `quadricConePoly K`. -/
theorem vanishingIdeal_quadricConeSet {K : Type*} [Field K] [NeZero (2 : K)] [Infinite K] :
    vanishingIdeal K (quadricConeSet K) = Ideal.span {quadricConePoly K} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · rw [← vanishingIdeal_quadricConeSmoothLocus]
    exact vanishingIdeal_anti_mono Set.sdiff_subset
  · rintro _ rfl
    exact mem_vanishingIdeal_iff.mpr fun v hv ↦ by
      rw [aeval_eq_eval, eval_quadricConePoly]; exact hv

/-- `quadricConeSet K` is Zariski-closed in `Fin 3 → K`. -/
theorem zeroLocus_vanishingIdeal_quadricConeSet {K : Type*} [Field K] [NeZero (2 : K)]
    [Infinite K] :
    zeroLocus K (vanishingIdeal K (quadricConeSet K)) = quadricConeSet K := by
  rw [vanishingIdeal_quadricConeSet, zeroLocus_span]; ext v; simp [aeval_eq_eval]

private theorem directionalDerivAt_quadricConePoly {K : Type*} [CommRing K] (z v : Fin 3 → K) :
    directionalDerivAt z v (quadricConePoly K) =
      -z 2 * v 0 + 2 * z 1 * v 1 - z 0 * v 2 := by
  rw [directionalDerivAt_apply]
  simp only [Fin.sum_univ_three, quadricConePoly_def, map_sub, sq, pderiv_mul]
  simp only [pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
    pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0), pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
    pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1), pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
    pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2), map_add, map_mul, eval_X, map_one, map_zero]
  ring

/-- Explicit linear equation for the Zariski cone tangent space of `quadricConeSet K` at any cone
point `z ∈ quadricConeSet K`. -/
theorem mem_zariskiConeTangent_quadricConeSet_iff {K : Type*} [Field K] [NeZero (2 : K)]
    [Infinite K] {z : Fin 3 → K} (hz : z ∈ quadricConeSet K) (v : Fin 3 → K) :
    v ∈ zariskiConeTangent (quadricConeSet K) z ↔
      -z 2 * v 0 + 2 * z 1 * v 1 - z 0 * v 2 = 0 := by
  have hgen : vanishingIdeal K (quadricConeSet K) =
      Ideal.span (Set.range fun _ : Unit ↦ quadricConePoly K) := by
    rw [vanishingIdeal_quadricConeSet]; simp
  rw [zariskiConeTangent_eq_zariskiTangentSubspace_of_mem hz hgen,
    mem_zariskiTangentSubspace_iff, _root_.funext_iff, Unique.forall_iff,
    Pi.zero_apply, ← directionalDerivAt_eq_mulVec_jacobiMatrixAt,
    directionalDerivAt_quadricConePoly]

private theorem isPrime_vanishingIdeal_quadricConeSet {K : Type*} [Field K] [NeZero (2 : K)]
    [Infinite K] :
    (vanishingIdeal K (quadricConeSet K)).IsPrime := by
  let φ : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 2) K :=
    aeval ![X 0 ^ 2, X 0 * X 1, X 1 ^ 2]
  have hker : RingHom.ker φ.toRingHom = vanishingIdeal K (quadricConeSet K) := by
    rw [vanishingIdeal_quadricConeSet]
    refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr ?_)
    · rw [← vanishingIdeal_quadricConeSmoothLocus, mem_vanishingIdeal_iff]
      intro v hv
      obtain ⟨g, r₀, r₁, rfl⟩ := exists_mod_quadricConePoly f
      have hpar : ∀ s t : K, eval ![s ^ 2, t ^ 2] r₀ + s * t * eval ![s ^ 2, t ^ 2] r₁ = 0 := by
        intro s t
        have hcomp := AlgHom.congr_fun
          (comp_aeval ![X 0 ^ 2, X 0 * X 1, X 1 ^ 2] (aeval ![s, t]))
          (g * quadricConePoly K + rename ![0, 2] r₀ + rename ![0, 2] r₁ * X 1)
        have hf0 : (aeval ![s, t]) (φ (g * quadricConePoly K + rename ![0, 2] r₀ +
            rename ![0, 2] r₁ * X 1)) = 0 := by
          rw [AlgHom.toRingHom_eq_coe, RingHom.mem_ker, RingHom.coe_coe] at hf
          rw [hf, map_zero]
        have hvec : (fun i : Fin 3 ↦ (aeval ![s, t]) ((![X 0 ^ 2, X 0 * X 1, X 1 ^ 2] :
            Fin 3 → MvPolynomial (Fin 2) K) i)) = ![s ^ 2, s * t, t ^ 2] := by
          ext i; fin_cases i <;> simp
        rw [← AlgHom.comp_apply, hcomp, hvec] at hf0
        have hq : aeval ![s ^ 2, s * t, t ^ 2] (quadricConePoly K) = 0 := by
          rw [aeval_eq_eval, eval_quadricConePoly]; simp; ring
        have hpt : ((![s ^ 2, s * t, t ^ 2] : Fin 3 → K) ∘ ![0, 2] : Fin 2 → K) =
            ![s ^ 2, t ^ 2] := by
          ext i; fin_cases i <;> rfl
        have hX1 : aeval ![s ^ 2, s * t, t ^ 2] (X 1 : MvPolynomial (Fin 3) K) = s * t := by
          simp
        simp only [map_add, map_mul, hq, mul_zero, zero_add, hX1, aeval_eq_eval, eval_rename,
          hpt] at hf0
        simpa [add_assoc, mul_comm (eval ![s ^ 2, t ^ 2] r₁)] using hf0
      have hr0 : r₀ = 0 := mvPoly_fin2_eq_zero_of_eval_sq fun s t _ _ ↦ by
        have hpos := hpar s t
        have hneg := hpar (-s) t
        simp only [even_two.neg_pow, neg_mul] at hneg
        have hsum : (2 : K) * eval ![s ^ 2, t ^ 2] r₀ = 0 := by
          calc
            (2 : K) * eval ![s ^ 2, t ^ 2] r₀
                = (eval ![s ^ 2, t ^ 2] r₀ + s * t * eval ![s ^ 2, t ^ 2] r₁) +
                  (eval ![s ^ 2, t ^ 2] r₀ + -(s * t * eval ![s ^ 2, t ^ 2] r₁)) := by ring
            _ = 0 := by rw [hpos, hneg, add_zero]
        exact (mul_eq_zero.mp hsum).resolve_left NeZero.out
      have hr1 : r₁ = 0 := mvPoly_fin2_eq_zero_of_eval_sq fun s t hs ht ↦ by
        have hpos := hpar s t
        rw [hr0, map_zero, zero_add, mul_eq_zero, mul_eq_zero] at hpos
        exact hpos.resolve_left (not_or.mpr ⟨hs, ht⟩)
      have hqmem : g * quadricConePoly K ∈ vanishingIdeal K (quadricConeSmoothLocus K) :=
        Ideal.mul_mem_left _ g (mem_vanishingIdeal_iff.mpr fun w hw ↦ by
          rw [aeval_eq_eval, eval_quadricConePoly]; exact (mem_quadricConeSmoothLocus_iff.mp hw).1)
      rw [hr0, hr1, map_zero, zero_mul, add_zero, add_zero]
      exact mem_vanishingIdeal_iff.mp hqmem v hv
    · rintro _ rfl
      change φ (quadricConePoly K) = 0
      rw [quadricConePoly_def, map_sub, map_pow, map_mul, aeval_X, aeval_X, aeval_X]
      have h0 :
          (![X 0 ^ 2, X 0 * X 1, X 1 ^ 2] : Fin 3 → MvPolynomial (Fin 2) K) 0 = X 0 ^ 2 := rfl
      have h1 :
          (![X 0 ^ 2, X 0 * X 1, X 1 ^ 2] : Fin 3 → MvPolynomial (Fin 2) K) 1 = X 0 * X 1 := rfl
      have h2 :
          (![X 0 ^ 2, X 0 * X 1, X 1 ^ 2] : Fin 3 → MvPolynomial (Fin 2) K) 2 = X 1 ^ 2 := rfl
      rw [h0, h1, h2]
      ring
  rw [← hker]
  exact RingHom.ker_isPrime φ.toRingHom

private theorem ringKrullDim_quotient_quadricConeSet {K : Type*} [Field K] [NeZero (2 : K)]
    [Infinite K] :
    ringKrullDim (MvPolynomial (Fin 3) K ⧸ vanishingIdeal K (quadricConeSet K)) =
      ((2 : ℕ) : WithBot ℕ∞) := by
  have _ : (vanishingIdeal K (quadricConeSet K)).IsPrime := isPrime_vanishingIdeal_quadricConeSet
  have hfull : ringKrullDim (MvPolynomial (Fin 3) K) = ((3 : ℕ) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]
  have hne_bot : vanishingIdeal K (quadricConeSet K) ≠ ⊥ := by
    intro hbot
    have hmem : quadricConePoly K ∈ (⊥ : Ideal (MvPolynomial (Fin 3) K)) := by
      rw [← hbot, vanishingIdeal_quadricConeSet]
      exact Ideal.subset_span rfl
    rw [Ideal.mem_bot] at hmem
    have hev := congr_arg (eval ![0, 1, 0]) hmem
    simp at hev
  have hht1 : (1 : ℕ∞) ≤ (vanishingIdeal K (quadricConeSet K)).height :=
    Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp hne_bot)
  have hsum := Ideal.height_add_ringKrullDim_quotient_of_finiteType K
    (vanishingIdeal K (quadricConeSet K))
  rw [hfull] at hsum
  have hle2 : ringKrullDim (MvPolynomial (Fin 3) K ⧸ vanishingIdeal K (quadricConeSet K)) ≤
      ((2 : ℕ) : WithBot ℕ∞) := by
    have h1 : ((1 : ℕ∞) : WithBot ℕ∞) +
        ringKrullDim (MvPolynomial (Fin 3) K ⧸ vanishingIdeal K (quadricConeSet K)) ≤
          ((3 : ℕ) : WithBot ℕ∞) := by
      calc
        ((1 : ℕ∞) : WithBot ℕ∞) +
            ringKrullDim (MvPolynomial (Fin 3) K ⧸ vanishingIdeal K (quadricConeSet K))
            ≤ ((vanishingIdeal K (quadricConeSet K)).height : WithBot ℕ∞) +
              ringKrullDim (MvPolynomial (Fin 3) K ⧸ vanishingIdeal K (quadricConeSet K)) :=
              add_le_add (WithBot.coe_le_coe.mpr hht1) le_rfl
        _ = ((3 : ℕ) : WithBot ℕ∞) := hsum
    cases hq : ringKrullDim (MvPolynomial (Fin 3) K ⧸ vanishingIdeal K (quadricConeSet K)) with
    | bot => exact bot_le
    | coe a => cases a with
      | top =>
        rw [hq] at h1
        have htop : (⊤ : WithBot ℕ∞) ≤ ((3 : ℕ) : WithBot ℕ∞) := by
          simpa using h1
        exact absurd (WithBot.coe_inj.mp (top_le_iff.mp htop)) (ENat.natCast_ne_top 3)
      | coe m =>
        rw [hq] at h1
        have h1' : ((1 + m : ℕ) : WithBot ℕ∞) ≤ ((3 : ℕ) : WithBot ℕ∞) := by
          simpa [Nat.cast_add] using h1
        have hm : 1 + m ≤ 3 := by exact_mod_cast h1'
        exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  let φ₁ : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 1) K :=
    aeval ![X 0, 0, 0]
  let φ₂ : MvPolynomial (Fin 3) K →ₐ[K] K :=
    aeval (0 : Fin 3 → K)
  let P₀ := vanishingIdeal K (quadricConeSet K)
  let P₁ := RingHom.ker φ₁.toRingHom
  let P₂ := RingHom.ker φ₂.toRingHom
  have _ : P₁.IsPrime := RingHom.ker_isPrime φ₁.toRingHom
  have _ : P₂.IsPrime := RingHom.ker_isPrime φ₂.toRingHom
  have hP₀ : P₀ = Ideal.span {quadricConePoly K} := vanishingIdeal_quadricConeSet
  have h01 : P₀ < P₁ := by
    refine lt_of_le_of_ne ?_ ?_
    · rw [hP₀, Ideal.span_le]
      rintro _ rfl
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        quadricConePoly_def, map_sub, map_pow, map_mul, aeval_X, aeval_X, aeval_X]
      simp
    · intro heq
      have hX1 : (X 1 : MvPolynomial (Fin 3) K) ∈ P₁ := by
        simp [P₁, φ₁]
      rw [← heq] at hX1
      have hev := mem_vanishingIdeal_iff.mp hX1 ![1, 1, 1] (by simp [mem_quadricConeSet_iff])
      simp at hev
  have h12 : P₁ < P₂ := by
    refine lt_of_le_of_ne ?_ ?_
    · intro f hf
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hf ⊢
      have hcomp := AlgHom.congr_fun
        (comp_aeval ![X 0, (0 : MvPolynomial (Fin 1) K), 0] (aeval (0 : Fin 1 → K))) f
      have hpt : (fun i : Fin 3 ↦ (aeval (0 : Fin 1 → K))
          ((![X 0, (0 : MvPolynomial (Fin 1) K), 0] :
            Fin 3 → MvPolynomial (Fin 1) K) i)) = (0 : Fin 3 → K) := by
        ext i; fin_cases i <;> simp
      change (aeval (0 : Fin 3 → K)) f = 0
      rw [← hpt, ← hcomp, AlgHom.comp_apply]
      change (aeval (0 : Fin 1 → K)) (φ₁ f) = 0
      rw [hf, map_zero]
    · intro heq
      have hX0 : (X 0 : MvPolynomial (Fin 3) K) ∈ P₂ := by simp [P₂, φ₂]
      rw [← heq] at hX0
      simp only [P₁, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ₁, aeval_X,
        Matrix.cons_val_zero] at hX0
      have hev := congr_arg (eval ![1]) hX0
      simp at hev
  have hge2 : ((2 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin 3) K ⧸ P₀) := by
    let Q₀ : PrimeSpectrum (MvPolynomial (Fin 3) K ⧸ P₀) :=
      ⟨⊥, Ideal.isPrime_bot⟩
    let Q₁ : PrimeSpectrum (MvPolynomial (Fin 3) K ⧸ P₀) :=
      ⟨P₁.map (Ideal.Quotient.mk P₀), Ideal.isPrime_map_quotientMk_of_isPrime h01.le⟩
    let Q₂ : PrimeSpectrum (MvPolynomial (Fin 3) K ⧸ P₀) :=
      ⟨P₂.map (Ideal.Quotient.mk P₀), Ideal.isPrime_map_quotientMk_of_isPrime (h01.trans h12).le⟩
    have hQ01 : Q₀ < Q₁ := by
      refine lt_of_le_of_ne bot_le fun h ↦ h01.ne (le_antisymm h01.le fun x hx ↦ ?_)
      have hmem : Ideal.Quotient.mk P₀ x ∈ Q₁.asIdeal := Ideal.mem_map_of_mem _ hx
      rw [← h] at hmem
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmem
    have hQ12 : Q₁ < Q₂ := by
      refine lt_of_le_of_ne (Ideal.map_mono h12.le)
        fun h ↦ h12.ne (le_antisymm h12.le fun x hx ↦ ?_)
      have hmem : Ideal.Quotient.mk P₀ x ∈ Q₂.asIdeal := Ideal.mem_map_of_mem _ hx
      rw [← h] at hmem
      obtain ⟨y, hy1, hyx⟩ :=
        (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hmem
      have hdiff : x - y ∈ P₀ := Ideal.Quotient.eq.mp hyx.symm
      simpa using P₁.add_mem (h01.le hdiff) hy1
    have hQ02 : Q₀ < Q₂ := hQ01.trans hQ12
    let f : Fin 3 → PrimeSpectrum (MvPolynomial (Fin 3) K ⧸ P₀) := ![Q₀, Q₁, Q₂]
    have hf_strict : StrictMono f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f]
    have hle :=
      Order.le_krullDim_iff.mpr ⟨⟨2, f, fun _ ↦ hf_strict Fin.castSucc_lt_succ⟩, rfl⟩
    simpa [ringKrullDim] using hle
  exact le_antisymm hle2 hge2

/-- Nonlinear VMRT cone witness: `(quadricConeSet K, quadricConeSmoothLocus K)` is a smooth
projective cone in `Fin 3 → K` over any infinite field `K` with `2 ≠ 0`. -/
theorem isSmoothProjectiveCone_quadricConeSet {K : Type*} [Field K] [NeZero (2 : K)] [Infinite K] :
    IsSmoothProjectiveCone (quadricConeSet K) (quadricConeSmoothLocus K) where
  zeroLocus_vanishingIdeal := zeroLocus_vanishingIdeal_quadricConeSet
  smul_mem c x hx := by
    rw [mem_quadricConeSet_iff] at hx ⊢
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination c ^ 2 * hx
  nonempty := ⟨![1, 0, 0], by rw [mem_quadricConeSet_iff]; simp,
    fun h0 ↦ one_ne_zero (congr_fun h0 0)⟩
  subset := Set.sdiff_subset
  vanishingIdeal_le := by rw [vanishingIdeal_quadricConeSmoothLocus, vanishingIdeal_quadricConeSet]
  isPrime_vanishingIdeal := isPrime_vanishingIdeal_quadricConeSet
  finrank_zariskiConeTangent_eq {z} hz hz0 := by
    let ℓ : (Fin 3 → K) →ₗ[K] K :=
      { toFun := fun v ↦ -z 2 * v 0 + 2 * z 1 * v 1 - z 0 * v 2
        map_add' := fun u v ↦ by simp only [Pi.add_apply]; ring
        map_smul' := fun c v ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hker : zariskiConeTangent (quadricConeSet K) z = LinearMap.ker ℓ := by
      ext v
      exact mem_zariskiConeTangent_quadricConeSet_iff hz v
    have hℓne : ℓ ≠ 0 := by
      intro h0
      have e0 : ℓ ![1, 0, 0] = 0 := by rw [h0]; rfl
      have e1 : ℓ ![0, 1, 0] = 0 := by rw [h0]; rfl
      have e2 : ℓ ![0, 0, 1] = 0 := by rw [h0]; rfl
      have hz2 : z 2 = 0 := by
        have h : -z 2 = 0 := by simpa [ℓ] using e0
        exact neg_eq_zero.mp h
      have hz1 : z 1 = 0 := by
        have h : 2 * z 1 = 0 := by
          have c0 : (![0, 1, 0] : Fin 3 → K) 0 = 0 := rfl
          have c1 : (![0, 1, 0] : Fin 3 → K) 1 = 1 := rfl
          have c2 : (![0, 1, 0] : Fin 3 → K) 2 = 0 := rfl
          simpa [ℓ, c0, c1, c2] using e1
        exact (mul_eq_zero.mp h).resolve_left NeZero.out
      have hz0' : z 0 = 0 := by
        have h : -z 0 = 0 := by
          have c0 : (![0, 0, 1] : Fin 3 → K) 0 = 0 := rfl
          have c1 : (![0, 0, 1] : Fin 3 → K) 1 = 0 := rfl
          have c2 : (![0, 0, 1] : Fin 3 → K) 2 = 1 := rfl
          simpa [ℓ, c0, c1, c2] using e2
        exact neg_eq_zero.mp h
      apply hz0
      ext i
      fin_cases i <;> [exact hz0'; exact hz1; exact hz2]
    have hrange : LinearMap.range ℓ = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have h1 : (1 : K) ∈ LinearMap.range ℓ := by
        by_contra hnot
        apply hℓne
        apply LinearMap.ext
        intro v
        by_contra hv0
        refine hnot ⟨(ℓ v)⁻¹ • v, ?_⟩
        simp [map_smul, smul_eq_mul, inv_mul_cancel₀ hv0]
      rcases h1 with ⟨v₁, hv₁⟩
      exact ⟨y • v₁, by simp [map_smul, hv₁]⟩
    have hrk := ℓ.finrank_range_add_finrank_ker
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hrk
    rw [hker, ringKrullDim_quotient_quadricConeSet]
    change Module.finrank K (LinearMap.ker ℓ) = (((2 : ℕ) : ℕ∞)).toNat
    rw [ENat.toNat_natCast]
    omega

/-- The Zariski cone vertex of the quadratic cone along its smooth locus is `⊥` (`{0}`). -/
theorem zariskiConeVertex_quadricConeSet {K : Type*} [Field K] [NeZero (2 : K)] [Infinite K] :
    zariskiConeVertex (quadricConeSet K) (quadricConeSmoothLocus K) = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  have hp1 : (![1, 0, 0] : Fin 3 → K) ∈ quadricConeSmoothLocus K :=
    ⟨by rw [mem_quadricConeSet_iff]; simp, fun h ↦ one_ne_zero (congr_fun h 0)⟩
  have hp2 : (![0, 0, 1] : Fin 3 → K) ∈ quadricConeSmoothLocus K :=
    ⟨by rw [mem_quadricConeSet_iff]; simp, fun h ↦ one_ne_zero (congr_fun h 2)⟩
  have hp3 : (![1, 1, 1] : Fin 3 → K) ∈ quadricConeSmoothLocus K :=
    ⟨by rw [mem_quadricConeSet_iff]; simp, fun h ↦ one_ne_zero (congr_fun h 0)⟩
  have hv1 : -v 2 = 0 := by
    have h := (mem_zariskiConeTangent_quadricConeSet_iff
      (mem_quadricConeSmoothLocus_iff.mp hp1).1 v).mp (mem_zariskiConeVertex_iff.mp hv _ hp1)
    have c0 : (![1, 0, 0] : Fin 3 → K) 0 = 1 := rfl
    have c1 : (![1, 0, 0] : Fin 3 → K) 1 = 0 := rfl
    have c2 : (![1, 0, 0] : Fin 3 → K) 2 = 0 := rfl
    simpa [c0, c1, c2] using h
  have hv2 : -v 0 = 0 := by
    have h := (mem_zariskiConeTangent_quadricConeSet_iff
      (mem_quadricConeSmoothLocus_iff.mp hp2).1 v).mp (mem_zariskiConeVertex_iff.mp hv _ hp2)
    have c0 : (![0, 0, 1] : Fin 3 → K) 0 = 0 := rfl
    have c1 : (![0, 0, 1] : Fin 3 → K) 1 = 0 := rfl
    have c2 : (![0, 0, 1] : Fin 3 → K) 2 = 1 := rfl
    simpa [c0, c1, c2] using h
  have hv3 : -v 0 + 2 * v 1 - v 2 = 0 := by
    have h := (mem_zariskiConeTangent_quadricConeSet_iff
      (mem_quadricConeSmoothLocus_iff.mp hp3).1 v).mp (mem_zariskiConeVertex_iff.mp hv _ hp3)
    have c0 : (![1, 1, 1] : Fin 3 → K) 0 = 1 := rfl
    have c1 : (![1, 1, 1] : Fin 3 → K) 1 = 1 := rfl
    have c2 : (![1, 1, 1] : Fin 3 → K) 2 = 1 := rfl
    simpa [c0, c1, c2] using h
  have hv0 : v 0 = 0 := neg_eq_zero.mp hv2
  have hv2' : v 2 = 0 := neg_eq_zero.mp hv1
  have hv1_eq : v 1 = 0 := by
    have h2 : (2 : K) * v 1 = 0 := by
      calc
        (2 : K) * v 1 = (-v 0 + 2 * v 1 - v 2) + v 0 + v 2 := by ring
        _ = 0 := by rw [hv3, hv0, hv2']; ring
    exact (mul_eq_zero.mp h2).resolve_left NeZero.out
  rw [Submodule.mem_bot]
  exact funext fun i ↦ by fin_cases i <;> [exact hv0; exact hv1_eq; exact hv2']

/-- Because `zariskiConeVertex (quadricConeSet K) (quadricConeSmoothLocus K) = ⊥`, the smooth
quadratic cone is strictly larger than its vertex (`quadricConeSet K ≠ Vert(Q, Q°)`), witnessing
the necessity of a shared nonzero tangent subspace in
`IsSmoothProjectiveCone.eq_zariskiConeVertex_of_ne_bot_le`. -/
theorem quadricConeSet_ne_zariskiConeVertex {K : Type*} [Field K] [NeZero (2 : K)] [Infinite K] :
    quadricConeSet K ≠
      (zariskiConeVertex (quadricConeSet K) (quadricConeSmoothLocus K) : Set (Fin 3 → K)) := by
  intro heq
  have hp1 : (![1, 0, 0] : Fin 3 → K) ∈ quadricConeSet K := by
    rw [mem_quadricConeSet_iff]; simp
  rw [heq, zariskiConeVertex_quadricConeSet, SetLike.mem_coe, Submodule.mem_bot] at hp1
  exact one_ne_zero (congr_fun hp1 0)

end QuadricConeWitness

section NonVacuityExamples

/-! ### Non-vacuity and sharpness witnesses (private / `example`) -/

example :
    IsSmoothProjectiveCone (quadricConeSet ℚ) (quadricConeSmoothLocus ℚ) ∧
      quadricConeSet ℚ ≠
        (zariskiConeVertex (quadricConeSet ℚ) (quadricConeSmoothLocus ℚ) : Set (Fin 3 → ℚ)) :=
  ⟨isSmoothProjectiveCone_quadricConeSet, quadricConeSet_ne_zariskiConeVertex⟩

example :
    IsSmoothProjectiveCone (Set.univ : Set (Fin 2 → ℚ)) (Set.univ : Set (Fin 2 → ℚ)) ∧
      (Set.univ : Set (Fin 2 → ℚ)) =
        (zariskiConeVertex (Set.univ : Set (Fin 2 → ℚ)) (Set.univ : Set (Fin 2 → ℚ)) :
          Set (Fin 2 → ℚ)) :=
  isSmoothProjectiveCone_univ

example :
    let P : Set (Fin 2 → ℚ) := {v | v 1 = (v 0) ^ 2}
    P ≠ (zariskiConeVertex P {0} : Set (Fin 2 → ℚ)) ∧ ¬ IsProjectiveCone P {0} := by
  intro P
  have hp : (![1, 1] : Fin 2 → ℚ) ∈ P := by change (1 : ℚ) = 1 ^ 2; norm_num
  refine ⟨fun heq ↦ ?_, fun hcone ↦ ?_⟩
  · have hmem : (![1, 1] : Fin 2 → ℚ) ∈ zariskiConeTangent P 0 :=
      (mem_zariskiConeVertex_iff.mp (heq ▸ hp)) 0 rfl
    have hpoly : (X 1 - X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) ∈ vanishingIdeal ℚ P :=
      mem_vanishingIdeal_iff.mpr fun y hy ↦ by simp [aeval_eq_eval, show y 1 = (y 0) ^ 2 from hy]
    have hd := mem_zariskiConeTangent_iff.mp hmem _ hpoly
    rw [map_sub, directionalDerivAt_X, sq, directionalDerivAt_mul] at hd
    norm_num at hd
  · have h2 : (2 : ℚ) • (![1, 1] : Fin 2 → ℚ) ∈ P := hcone.smul_mem 2 hp
    change (2 : ℚ) * 1 = (2 * 1) ^ 2 at h2
    norm_num at h2

end NonVacuityExamples

end PaperLib.AlgebraicGeometry

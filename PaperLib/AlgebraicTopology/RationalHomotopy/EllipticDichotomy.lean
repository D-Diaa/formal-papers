module

import PaperLib.Meta.Megatheorem
public import PaperLib.AlgebraicTopology.RationalHomotopy.EllipticSpace
public import PaperLib.AlgebraicTopology.RationalHomotopy.SphereHomotopy
public import TauCeti.Topology.WedgeSum

import PaperLib.AlgebraicTopology.FundamentalGroup.FreeClassification
import PaperLib.AlgebraicTopology.RationalHomotopy.Halperin
import PaperLib.AlgebraicTopology.RationalHomotopy.Rationalization.Basic
import PaperLib.AlgebraicTopology.RationalHomotopy.Rationalization.Hurewicz
import PaperLib.AlgebraicTopology.SingularHomology.WedgeSum
import Mathlib.Analysis.Normed.Module.Ball.Action
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.GroupTheory.Perm.Basic
import TauCeti.AlgebraicTopology.EilenbergMacLane.OneDimensional
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.WedgeSum
import TauCeti.AlgebraicTopology.Sphere.Puncture
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

/-!
# Friedlander–Halperin Euler Characteristic Dichotomy for Elliptic Spaces

This module states the Friedlander–Halperin Euler characteristic dichotomy for simply connected
rationally elliptic topological spaces as a canonical missing-pillar megatheorem together with
its `@[megatheorem_corollary]` consequences, alongside unconditional base cases and sharpness
obstructions proved under standard Lean axioms.

## Main results

* `PaperLib.RationalHomotopy.elliptic_euler_dichotomy_of_contractibleSpace`,
  `PaperLib.RationalHomotopy.elliptic_euler_dichotomy_punit`,
  `PaperLib.RationalHomotopy.elliptic_euler_dichotomy_real`,
  `PaperLib.RationalHomotopy.elliptic_euler_dichotomy_circle`,
  `PaperLib.RationalHomotopy.elliptic_euler_dichotomy_fin_circle`,
  `PaperLib.RationalHomotopy.elliptic_euler_dichotomy_of_isRationalSphere`,
  `PaperLib.RationalHomotopy.elliptic_euler_dichotomy_prod_isRationalSphere`,
  `PaperLib.RationalHomotopy.elliptic_euler_dichotomy_of_halperin_presentation`:
  unconditional base cases under standard Lean axioms.
* `PaperLib.RationalHomotopy.not_simplyConnectedSpace_wedgeCircleBool`,
  `PaperLib.RationalHomotopy.bettiNumber_rat_wedgeCircleBool`,
  `PaperLib.RationalHomotopy.hasFiniteRationalHomology_wedgeCircleBool`,
  `PaperLib.RationalHomotopy.homotopicalBettiNumber_wedgeCircleBool`,
  `PaperLib.RationalHomotopy.hasFiniteRationalHomotopy_wedgeCircleBool`,
  `PaperLib.RationalHomotopy.not_isRationallyElliptic_wedgeCircleBool`,
  `PaperLib.RationalHomotopy.poincarePoly_wedgeCircleBool`,
  `PaperLib.RationalHomotopy.homotopicalPoincarePoly_wedgeCircleBool`,
  `PaperLib.RationalHomotopy.rationalEulerChar_wedgeCircleBool`,
  `PaperLib.RationalHomotopy.homotopicalEulerChar_wedgeCircleBool`,
  `PaperLib.RationalHomotopy.not_elliptic_euler_dichotomy_wedgeCircleBool`:
  unconditional sharpness witness on $S^1 \vee S^1$ showing that homotopy-simplicity and simple
  connectedness cannot be dropped (finite rational homology and finite abelianized rational
  homotopy hold, yet nonabelian $\pi_1 \cong F_2$ obstructs rational ellipticity and the
  dichotomy).
* `PaperLib.RationalHomotopy.simplyConnectedSpace_wedgeSphereThreeBool`,
  `PaperLib.RationalHomotopy.bettiNumber_rat_wedgeSphereThreeBool`,
  `PaperLib.RationalHomotopy.hasFiniteRationalHomology_wedgeSphereThreeBool`,
  `PaperLib.RationalHomotopy.poincarePoly_wedgeSphereThreeBool`,
  `PaperLib.RationalHomotopy.rationalEulerChar_wedgeSphereThreeBool`,
  `PaperLib.RationalHomotopy.not_euler_nonneg_wedgeSphereThreeBool`:
  unconditional sharpness witness on $S^3 \vee S^3$ showing that finite rational homotopy cannot be
  omitted even for simply connected spaces with finite rational homology.
* `PaperLib.RationalHomotopy.elliptic_euler_dichotomy`: canonical `megatheorem`
  (Félix–Halperin–Thomas 2001, Proposition 32.10; Friedlander–Halperin 1979, Theorem 1.2 /
  Corollary 1.3).
* `PaperLib.RationalHomotopy.elliptic_euler_dichotomy_dual`,
  `PaperLib.RationalHomotopy.rationalEulerChar_nonneg_of_elliptic`,
  `PaperLib.RationalHomotopy.homotopicalEulerChar_nonpos_of_elliptic`,
  `PaperLib.RationalHomotopy.homotopicalEulerChar_le_rationalEulerChar_of_elliptic`,
  `PaperLib.RationalHomotopy.rationalEulerChar_pos_iff_homotopicalEulerChar_eq_zero`,
  `PaperLib.RationalHomotopy.homotopicalEulerChar_lt_zero_iff_rationalEulerChar_eq_zero`,
  `PaperLib.RationalHomotopy.eval_neg_one_poincarePoly_nonneg_of_elliptic`,
  `PaperLib.RationalHomotopy.eval_neg_one_homotopicalPoincarePoly_nonpos_of_elliptic`,
  `PaperLib.RationalHomotopy.eval_neg_one_homotopicalPoincarePoly_le_poincarePoly_of_elliptic`,
  `PaperLib.RationalHomotopy.eval_neg_one_poincarePoly_pos_iff_of_elliptic`,
  `PaperLib.RationalHomotopy.eval_neg_one_homotopicalPoincarePoly_lt_zero_iff_of_elliptic`:
  `@[megatheorem_corollary]` consequences and `eval (-1)` polynomial forms.

## Implementation notes

The topological space carrier `X : Type` is restricted to `Type` (`Type 0`) because the upstream
rational homotopy invariants `PaperLib.AlgebraicTopology.RationalHomotopy.IsRationallyElliptic`,
`PaperLib.AlgebraicTopology.RationalHomotopy.rationalEulerChar`, and
`PaperLib.AlgebraicTopology.RationalHomotopy.homotopicalEulerChar` (together with
`PaperLib.AlgebraicTopology.RationalHomotopy.IsRationalSphere`) are defined on `Type` to match
rational singular homology coefficients `ℚ : Type`.

## References

* Y. Félix, S. Halperin, and J.-C. Thomas, *Rational Homotopy Theory*, Graduate Texts in
  Mathematics, vol. 205, Springer-Verlag, New York, 2001, Proposition 32.10,
  `DOI: 10.1007/978-1-4613-0105-9`, `ISBN: 978-0-387-95068-6`.
* J. B. Friedlander and S. Halperin, *An arithmetic characterization of the rational homotopy
  groups of certain spaces*, Invent. Math. **53** (1979), no. 2, 117–133, Theorem 1.2 and
  Corollary 1.3, `DOI: 10.1007/BF01390029`.

## Tags

rational homotopy, elliptic space, Euler characteristic, Friedlander-Halperin dichotomy
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology
open scoped TensorProduct Topology Topology.Homotopy unitInterval

namespace PaperLib.RationalHomotopy

open PaperLib.AlgebraicTopology.RationalHomotopy

/-! ### Part 1: Unconditional Base Cases and Sharpness Witnesses -/

section BaseCasesAndSharpness

private theorem eulerChar_bounds_of_rationalSphere {X : Type} [TopologicalSpace X]
    (hX : IsRationalSphere X) :
    homotopicalEulerChar X ≤ 0 ∧ 0 ≤ rationalEulerChar X ∧
      (0 < rationalEulerChar X ↔ homotopicalEulerChar X = 0) ∧
      (0 < rationalEulerChar X ↔ ∃ k, IsRationalEvenSphere X k) := by
  rcases hX with ⟨k, h⟩ | ⟨k, h⟩
  · have hpi := h.homotopicalEulerChar_eq
    have hrat := h.rationalEulerChar_eq
    refine ⟨by omega, by omega, by omega,
      ⟨fun _ ↦ by omega, fun ⟨_, hm⟩ ↦ by have := hm.rationalEulerChar_eq; omega⟩⟩
  · have hpi := h.homotopicalEulerChar_eq
    have hrat := h.rationalEulerChar_eq
    exact ⟨by omega, by omega, by omega, ⟨fun _ ↦ ⟨k, h⟩, fun _ ↦ by omega⟩⟩

/-- Base case (under standard Lean axioms): every contractible topological space satisfies the
Euler characteristic dichotomy (`χ = 1 > 0` and `χ^π = 0`). -/
theorem elliptic_euler_dichotomy_of_contractibleSpace (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] :
    0 ≤ rationalEulerChar X ∧ homotopicalEulerChar X ≤ 0 ∧
      (0 < rationalEulerChar X ↔ homotopicalEulerChar X = 0) := by
  rw [rationalEulerChar_of_contractibleSpace,
    homotopicalEulerChar_of_contractibleSpace]
  exact ⟨by omega, le_rfl, by simp⟩

/-- Concrete base case on `PUnit` under standard Lean axioms. -/
theorem elliptic_euler_dichotomy_punit :
    0 ≤ rationalEulerChar PUnit ∧ homotopicalEulerChar PUnit ≤ 0 ∧
      (0 < rationalEulerChar PUnit ↔ homotopicalEulerChar PUnit = 0) :=
  elliptic_euler_dichotomy_of_contractibleSpace PUnit

/-- Concrete `[Nontrivial]` base case on `ℝ` under standard Lean axioms. -/
theorem elliptic_euler_dichotomy_real :
    0 ≤ rationalEulerChar ℝ ∧ homotopicalEulerChar ℝ ≤ 0 ∧
      (0 < rationalEulerChar ℝ ↔ homotopicalEulerChar ℝ = 0) :=
  elliptic_euler_dichotomy_of_contractibleSpace ℝ

/-- Base case (under standard Lean axioms): `Circle` satisfies the Euler characteristic dichotomy
(`χ(S¹) = 0`, `χ^π(S¹) = -1 < 0`). -/
theorem elliptic_euler_dichotomy_circle :
    0 ≤ rationalEulerChar Circle ∧ homotopicalEulerChar Circle ≤ 0 ∧
      (0 < rationalEulerChar Circle ↔ homotopicalEulerChar Circle = 0) := by
  rw [rationalEulerChar_circle, homotopicalEulerChar_circle]
  exact ⟨le_rfl, by omega, by simp⟩

/-- Base case (under standard Lean axioms): every finite torus `Fin r → Circle` satisfies the Euler
characteristic dichotomy (`χ = 1, χ^π = 0` for `r = 0`; `χ = 0, χ^π = -r` for `r ≥ 1`). -/
theorem elliptic_euler_dichotomy_fin_circle (r : ℕ) :
    0 ≤ rationalEulerChar (Fin r → Circle) ∧
      homotopicalEulerChar (Fin r → Circle) ≤ 0 ∧
      (0 < rationalEulerChar (Fin r → Circle) ↔
        homotopicalEulerChar (Fin r → Circle) = 0) := by
  rw [rationalEulerChar_fin_fun hasFiniteRationalHomology_circle r,
    homotopicalEulerChar_fin_fun hasFiniteRationalHomotopy_circle r,
    rationalEulerChar_circle, homotopicalEulerChar_circle]
  cases r with
  | zero => simp
  | succ m =>
    rw [zero_pow (Nat.succ_ne_zero m)]
    refine ⟨le_rfl, by omega, ?_⟩
    constructor <;> intro h <;> omega

/-- Base case (under standard Lean axioms): every space realizing a rational odd or even sphere
profile satisfies the Euler characteristic dichotomy. -/
theorem elliptic_euler_dichotomy_of_isRationalSphere {X : Type} [TopologicalSpace X]
    (hX : IsRationalSphere X) :
    0 ≤ rationalEulerChar X ∧ homotopicalEulerChar X ≤ 0 ∧
      (0 < rationalEulerChar X ↔ homotopicalEulerChar X = 0) :=
  let h := eulerChar_bounds_of_rationalSphere hX
  ⟨h.2.1, h.1, h.2.2.1⟩

/-- Base case (under standard Lean axioms): every finite product of rational odd and even spheres
satisfies the Euler characteristic dichotomy. -/
theorem elliptic_euler_dichotomy_prod_isRationalSphere {ι : Type} [Finite ι] {X : ι → Type}
    [∀ i, TopologicalSpace (X i)] (hX : ∀ i, IsRationalSphere (X i)) :
    0 ≤ rationalEulerChar (∀ i, X i) ∧
      homotopicalEulerChar (∀ i, X i) ≤ 0 ∧
      (0 < rationalEulerChar (∀ i, X i) ↔
        homotopicalEulerChar (∀ i, X i) = 0) := by
  classical
  have := Fintype.ofFinite ι
  have hell : ∀ i, IsRationallyElliptic (X i) := fun i ↦ (hX i).isRationallyElliptic
  have : ∀ i, PathConnectedSpace (X i) := fun i ↦ (hell i).pathConnectedSpace
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let p : Fin (Fintype.card ι) → ℕ :=
    fun s ↦ if 0 < rationalEulerChar (X (e.symm s)) then 1 else 0
  let q : Fin (Fintype.card ι) → ℕ := fun _ ↦ 1
  let χ : Fin (Fintype.card ι) → ℤ := fun s ↦ rationalEulerChar (X (e.symm s))
  have hpq : ∀ s, p s ≤ q s := fun s ↦ by dsimp [p, q]; split_ifs <;> omega
  have hχ_nonneg : ∀ s, 0 ≤ χ s :=
    fun s ↦ (eulerChar_bounds_of_rationalSphere (hX (e.symm s))).2.1
  have hχ_pos : ∀ s, 0 < χ s ↔ p s = q s := fun s ↦ by
    dsimp [p, q, χ]; split_ifs with h <;> simp [h]
  have hdiff : ∀ s,
      (p s : ℤ) - (q s : ℤ) = homotopicalEulerChar (X (e.symm s)) := fun s ↦ by
    dsimp [p, q]
    rcases hX (e.symm s) with ⟨_, hk⟩ | ⟨_, hk⟩
    · rw [hk.homotopicalEulerChar_eq, hk.rationalEulerChar_eq]; simp
    · rw [hk.homotopicalEulerChar_eq, hk.rationalEulerChar_eq]; simp
  have hpi_eq : homotopicalEulerChar (∀ i, X i) =
      ∑ s : Fin (Fintype.card ι), ((p s : ℤ) - (q s : ℤ)) := by
    rw [homotopicalEulerChar_pi fun i ↦ (hell i).hasFiniteRationalHomotopy]
    refine (Fintype.sum_equiv e.symm (fun s ↦ homotopicalEulerChar (X (e.symm s)))
      (fun i ↦ homotopicalEulerChar (X i)) (fun _ ↦ rfl)).symm.trans ?_
    exact Finset.sum_congr rfl fun s _ ↦ (hdiff s).symm
  have hrat_eq : rationalEulerChar (∀ i, X i) = ∏ s : Fin (Fintype.card ι), χ s := by
    rw [rationalEulerChar_pi fun i ↦ (hell i).hasFiniteRationalHomology]
    exact (Fintype.prod_equiv e.symm χ (fun i ↦ rationalEulerChar (X i))
      (fun _ ↦ rfl)).symm
  obtain ⟨_, hsum_le, hprod_ge, htfae⟩ := TauCeti.halperin_prod_euler_tfae hpq hχ_nonneg hχ_pos
  refine ⟨by rw [hrat_eq]; exact hprod_ge, by rw [hpi_eq]; exact hsum_le, ?_⟩
  rw [hrat_eq, hpi_eq]
  exact htfae.out 1 5

/-- Base case (under standard Lean axioms): any topological space realizing a pure elliptic Halperin
complete-intersection presentation satisfies the full Euler characteristic dichotomy. -/
theorem elliptic_euler_dichotomy_of_halperin_presentation {X : Type} [TopologicalSpace X]
    {P₀ : Polynomial ℤ} {p r k : ℕ}
    {a : Fin p → ℕ} {b : Fin r → ℕ} {c : Fin k → ℕ}
    (hnonneg : ∀ n, 0 ≤ P₀.coeff n) (h0 : P₀.coeff 0 = 1)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ j, 1 ≤ b j)
    (hrel : P₀ * ∏ i : Fin p, (1 - Polynomial.X ^ (2 * a i)) =
      ∏ j : Fin r, (1 - Polynomial.X ^ (2 * b j)))
    (hP : poincarePoly X = P₀ * ∏ l : Fin k, (1 + Polynomial.X ^ (2 * c l + 1)))
    (hχπ : homotopicalEulerChar X = (p : ℤ) - ((r + k : ℕ) : ℤ)) :
    0 ≤ rationalEulerChar X ∧ homotopicalEulerChar X ≤ 0 ∧
      (0 < rationalEulerChar X ↔ homotopicalEulerChar X = 0) := by
  have hineq := TauCeti.halperin_parity_and_euler_inequalities c hnonneg h0 ha hb hrel
  have hpos := TauCeti.halperin_pos_euler_iff_homotopy_euler_eq_zero c hnonneg h0 ha hb hrel
  have hrat : rationalEulerChar X =
      (P₀ * ∏ l : Fin k, (1 + Polynomial.X ^ (2 * c l + 1))).eval (-1) := by
    rw [rationalEulerChar_def, hP]
  rw [hrat, hχπ]
  exact ⟨hineq.2.2.2.2, hineq.2.2.1, hpos⟩

private def freeAbelianGroupBoolAddEquiv : FreeAbelianGroup Bool ≃+ (Bool → ℤ) where
  toFun := FreeAbelianGroup.lift fun b b' ↦ if b = b' then (1 : ℤ) else 0
  invFun f := f false • FreeAbelianGroup.of false + f true • FreeAbelianGroup.of true
  left_inv x := by
    induction x using FreeAbelianGroup.induction_on with
    | zero => simp
    | of b => cases b <;> simp
    | neg a ha => simp only [map_neg, Pi.neg_apply, neg_smul, ← neg_add, ha]
    | add a b ha hb =>
      simp only [map_add, Pi.add_apply, add_smul]
      dsimp only at ha hb
      rw [add_add_add_comm, ha, hb]
  right_inv f := by
    ext b
    cases b <;> simp
  map_add' _ _ := map_add _ _ _

private def piOneWedgeCircleBoolRatTensorEquiv :
    (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup
      (TauCeti.WedgeSum fun _ : Bool ↦ (1 : Circle)) (TauCeti.WedgeSum.base _)))) ≃ₗ[ℚ]
      (Bool → ℚ) :=
  ((TauCeti.WedgeSum.abelianizationCircleFundamentalGroupAddEquiv Bool).trans
    freeAbelianGroupBoolAddEquiv).ratTensorEquiv.trans (TensorProduct.ratTensorPiIntEquiv Bool)

/-- Sharpness witness $S^1 \vee S^1$ (`WedgeSum (fun _ : Bool ↦ (1 : Circle))`) is not simply
connected: its fundamental group is free on `Bool`. -/
theorem not_simplyConnectedSpace_wedgeCircleBool :
    ¬ SimplyConnectedSpace (TauCeti.WedgeSum fun _ : Bool ↦ (1 : Circle)) := by
  intro hsc
  have hsub : Subsingleton
      (FundamentalGroup (TauCeti.WedgeSum fun _ : Bool ↦ (1 : Circle))
        (TauCeti.WedgeSum.base _)) := inferInstance
  let φ : FreeGroup Bool →* Multiplicative ℤ :=
    FreeGroup.lift fun b ↦ Multiplicative.ofAdd (if b then (1 : ℤ) else 0)
  have h1 : (TauCeti.WedgeSum.circleFundamentalGroupMulEquiv Bool).symm (FreeGroup.of true) = 1 :=
    Subsingleton.elim _ 1
  have hfg : FreeGroup.of true = (1 : FreeGroup Bool) := by
    simpa using congrArg (TauCeti.WedgeSum.circleFundamentalGroupMulEquiv Bool) h1
  have hval := congrArg φ hfg
  simp [φ] at hval

/-- Rational Betti numbers of the figure-eight $S^1 \vee S^1$: $b_0 = 1$, $b_1 = 2$, and $b_n = 0$
for all $n \ge 2$. -/
theorem bettiNumber_rat_wedgeCircleBool (n : ℕ) :
    TauCeti.bettiNumber ℚ (TauCeti.WedgeSum fun _ : Bool ↦ (1 : Circle)) n =
      if n = 0 then 1 else if n = 1 then 2 else 0 := by
  let W := TauCeti.WedgeSum fun _ : Bool ↦ (1 : Circle)
  let x₀ := TauCeti.WedgeSum.base fun _ : Bool ↦ (1 : Circle)
  have hpc : PathConnectedSpace W :=
    (TauCeti.WedgeSum.isEilenbergMacLaneSpaceOne_circle Bool).isAspherical.pathConnectedSpace
  match n with
  | 0 => exact bettiNumber_zero_of_pathConnectedSpace W
  | 1 =>
    rw [← homotopicalBettiNumber_one_eq_bettiNumber W,
      homotopicalBettiNumber_one_eq_finrank x₀,
      piOneWedgeCircleBoolRatTensorEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card]
    simp
  | m + 2 =>
    have hzero : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) (m + 2)).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of W)) :=
      TauCeti.WedgeSum.isZero_singularHomology_circle Bool (ModuleCat.of ℚ ℚ) (by omega)
    have hsub : Subsingleton
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) (m + 2)).obj
          (ModuleCat.of ℚ ℚ)).obj (TopCat.of W)) :=
      ModuleCat.isZero_iff_subsingleton.mp hzero
    rw [TauCeti.bettiNumber_def, Module.finrank_zero_of_subsingleton]
    simp

/-- The figure-eight $S^1 \vee S^1$ has finite rational homology. -/
theorem hasFiniteRationalHomology_wedgeCircleBool :
    HasFiniteRationalHomology (TauCeti.WedgeSum fun _ : Bool ↦ (1 : Circle)) := by
  let W := TauCeti.WedgeSum fun _ : Bool ↦ (1 : Circle)
  let x₀ := TauCeti.WedgeSum.base fun _ : Bool ↦ (1 : Circle)
  have hpc : PathConnectedSpace W :=
    (TauCeti.WedgeSum.isEilenbergMacLaneSpaceOne_circle Bool).isAspherical.pathConnectedSpace
  refine ⟨fun n ↦ ?_, 1, fun n hn ↦ ?_⟩
  · match n with
    | 0 =>
      exact Module.Finite.equiv
        (asIso ((TopCat.of W).singularHomology₀ε (ModuleCat.of ℚ ℚ))).symm.toLinearEquiv
    | 1 =>
      have hfinPi : Module.Finite ℚ
          (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup W x₀))) :=
        Module.Finite.equiv piOneWedgeCircleBoolRatTensorEquiv.symm
      exact Module.Finite.equiv (TauCeti.HurewiczOne.rationalHurewiczOneEquiv W x₀)
    | m + 2 =>
      have hzero : IsZero
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) (m + 2)).obj
            (ModuleCat.of ℚ ℚ)).obj (TopCat.of W)) :=
        TauCeti.WedgeSum.isZero_singularHomology_circle Bool (ModuleCat.of ℚ ℚ) (by omega)
      have hsub : Subsingleton
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) (m + 2)).obj
            (ModuleCat.of ℚ ℚ)).obj (TopCat.of W)) :=
        ModuleCat.isZero_iff_subsingleton.mp hzero
      infer_instance
  · rw [bettiNumber_rat_wedgeCircleBool]
    simp [show n ≠ 0 by omega, show n ≠ 1 by omega]

/-- Homotopical Betti numbers of the figure-eight $S^1 \vee S^1$: $\beta_1^\pi = 2$ and
$\beta_n^\pi = 0$ for all $n \ne 1$. -/
theorem homotopicalBettiNumber_wedgeCircleBool (n : ℕ) :
    homotopicalBettiNumber (TauCeti.WedgeSum fun _ : Bool ↦ (1 : Circle)) n =
      if n = 1 then 2 else 0 := by
  let W := TauCeti.WedgeSum fun _ : Bool ↦ (1 : Circle)
  let x₀ := TauCeti.WedgeSum.base fun _ : Bool ↦ (1 : Circle)
  have hEM := TauCeti.WedgeSum.isEilenbergMacLaneSpaceOne_circle Bool
  have hpc : PathConnectedSpace W := hEM.isAspherical.pathConnectedSpace
  match n with
  | 0 => simp
  | 1 =>
    rw [homotopicalBettiNumber_one_eq_finrank x₀,
      piOneWedgeCircleBoolRatTensorEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card]
    simp
  | m + 2 =>
    have hsub : Subsingleton (π_ (m + 2) W x₀) := hEM.isAspherical.subsingleton_homotopyGroup m
    have hadd : Subsingleton (Additive (π_ (m + 2) W x₀)) :=
      Additive.toMul.subsingleton_congr.mpr hsub
    rw [homotopicalBettiNumber_add_two_eq_finrank x₀ m, Module.finrank_zero_of_subsingleton]
    simp

/-- The figure-eight $S^1 \vee S^1$ has finite rational homotopy. -/
theorem hasFiniteRationalHomotopy_wedgeCircleBool :
    HasFiniteRationalHomotopy (TauCeti.WedgeSum fun _ : Bool ↦ (1 : Circle)) := by
  let W := TauCeti.WedgeSum fun _ : Bool ↦ (1 : Circle)
  let x₀ := TauCeti.WedgeSum.base fun _ : Bool ↦ (1 : Circle)
  have hEM := TauCeti.WedgeSum.isEilenbergMacLaneSpaceOne_circle Bool
  have hpc : PathConnectedSpace W := hEM.isAspherical.pathConnectedSpace
  rw [hasFiniteRationalHomotopy_iff_at x₀]
  refine ⟨Module.Finite.equiv piOneWedgeCircleBoolRatTensorEquiv.symm, fun m ↦ ?_, 1,
    fun n hn ↦ ?_⟩
  · have hsub : Subsingleton (π_ (m + 2) W x₀) := hEM.isAspherical.subsingleton_homotopyGroup m
    have : Subsingleton (Additive (π_ (m + 2) W x₀)) :=
      Additive.toMul.subsingleton_congr.mpr hsub
    infer_instance
  · rw [homotopicalBettiNumber_wedgeCircleBool]
    simp [show n ≠ 1 by omega]

/-- The figure-eight $S^1 \vee S^1$ is not rationally elliptic: its fundamental group $F_2$ is
nonabelian, so it fails homotopy-simplicity despite having finite rational homology and finite
abelianized rational homotopy. -/
theorem not_isRationallyElliptic_wedgeCircleBool :
    ¬ IsRationallyElliptic (TauCeti.WedgeSum fun _ : Bool ↦ (1 : Circle)) := by
  let e := TauCeti.WedgeSum.circleFundamentalGroupMulEquiv Bool
  let φ : FreeGroup Bool →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift fun b ↦ if b then Equiv.swap 1 2 else Equiv.swap 0 1
  refine not_isRationallyElliptic_of_mul_comm_false (TauCeti.WedgeSum.base _)
    (e.symm (FreeGroup.of false)) (e.symm (FreeGroup.of true)) fun hcomm ↦ ?_
  have hfg : FreeGroup.of false * FreeGroup.of true = FreeGroup.of true * FreeGroup.of false := by
    simpa using congrArg e hcomm
  have hfalse : φ (FreeGroup.of false) = Equiv.swap 0 1 := by simp [φ]
  have htrue : φ (FreeGroup.of true) = Equiv.swap 1 2 := by simp [φ]
  have hperm : Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 =
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 := by
    have h := congrArg φ hfg
    rw [map_mul, map_mul, hfalse, htrue] at h
    exact h
  have h0 := Equiv.Perm.ext_iff.mp hperm 0
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 h02,
    Equiv.swap_apply_left] at h0
  exact h12 h0

/-- Rational Poincaré polynomial of $S^1 \vee S^1$: $P_{S^1 \vee S^1}(t) = 1 + 2t$. -/
theorem poincarePoly_wedgeCircleBool :
    poincarePoly (TauCeti.WedgeSum fun _ : Bool ↦ (1 : Circle)) = 1 + 2 * Polynomial.X := by
  ext n
  rw [coeff_poincarePoly hasFiniteRationalHomology_wedgeCircleBool,
    bettiNumber_rat_wedgeCircleBool, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X]
  rcases n with _ | _ | k <;> simp

/-- Homotopical Poincaré polynomial of $S^1 \vee S^1$: $P^\pi_{S^1 \vee S^1}(t) = 2t$. -/
theorem homotopicalPoincarePoly_wedgeCircleBool :
    homotopicalPoincarePoly (TauCeti.WedgeSum fun _ : Bool ↦ (1 : Circle)) =
      2 * Polynomial.X := by
  ext n
  rw [coeff_homotopicalPoincarePoly hasFiniteRationalHomotopy_wedgeCircleBool,
    homotopicalBettiNumber_wedgeCircleBool, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X]
  rcases n with _ | _ | k <;> simp

/-- Rational Euler characteristic of $S^1 \vee S^1$: $\chi(S^1 \vee S^1) = -1$. -/
theorem rationalEulerChar_wedgeCircleBool :
    rationalEulerChar (TauCeti.WedgeSum fun _ : Bool ↦ (1 : Circle)) = -1 := by
  rw [rationalEulerChar_def, poincarePoly_wedgeCircleBool]
  norm_num

/-- Homotopical Euler characteristic of $S^1 \vee S^1$: $\chi^\pi(S^1 \vee S^1) = -2$. -/
theorem homotopicalEulerChar_wedgeCircleBool :
    homotopicalEulerChar (TauCeti.WedgeSum fun _ : Bool ↦ (1 : Circle)) = -2 := by
  rw [homotopicalEulerChar_def, homotopicalPoincarePoly_wedgeCircleBool]
  norm_num

/-- **Unconditional sharpness of homotopy-simplicity / simple connectedness (under standard Lean
axioms)**: the figure-eight $S^1 \vee S^1$ is path-connected with finite rational homology and
finite abelianized rational homotopy, yet is neither rationally elliptic nor simply connected
and violates both $\chi \ge 0$ and the dichotomy $\chi^\pi < 0 \iff \chi = 0$
(with $\chi = -1 < 0$ and $\chi^\pi = -2 < 0$). -/
theorem not_elliptic_euler_dichotomy_wedgeCircleBool :
    PathConnectedSpace (TauCeti.WedgeSum fun _ : Bool ↦ (1 : Circle)) ∧
      HasFiniteRationalHomology (TauCeti.WedgeSum fun _ : Bool ↦ (1 : Circle)) ∧
      HasFiniteRationalHomotopy (TauCeti.WedgeSum fun _ : Bool ↦ (1 : Circle)) ∧
      ¬ IsRationallyElliptic (TauCeti.WedgeSum fun _ : Bool ↦ (1 : Circle)) ∧
      ¬ SimplyConnectedSpace (TauCeti.WedgeSum fun _ : Bool ↦ (1 : Circle)) ∧
      ¬ (0 ≤ rationalEulerChar (TauCeti.WedgeSum fun _ : Bool ↦ (1 : Circle))) ∧
      ¬ (homotopicalEulerChar (TauCeti.WedgeSum fun _ : Bool ↦ (1 : Circle)) < 0 ↔
        rationalEulerChar (TauCeti.WedgeSum fun _ : Bool ↦ (1 : Circle)) = 0) := by
  refine ⟨
    (TauCeti.WedgeSum.isEilenbergMacLaneSpaceOne_circle Bool).isAspherical.pathConnectedSpace,
    hasFiniteRationalHomology_wedgeCircleBool, hasFiniteRationalHomotopy_wedgeCircleBool,
    not_isRationallyElliptic_wedgeCircleBool, not_simplyConnectedSpace_wedgeCircleBool, ?_, ?_⟩
  · rw [rationalEulerChar_wedgeCircleBool]; omega
  · rw [homotopicalEulerChar_wedgeCircleBool, rationalEulerChar_wedgeCircleBool]; simp

/-- Standard basepoint $(1, 0, 0, 0) \in S^3 \subseteq \mathbb{R}^4$. -/
@[expose] def sphereThreeBase : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private lemma sphereThree_chord_ne_zero (x : S3) (hx : x ≠ -sphereThreeBase) (t : I) :
    (1 - (t : ℝ)) • (x : EuclideanSpace ℝ (Fin 4)) +
      (t : ℝ) • (sphereThreeBase : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
  intro h
  have h1 : (1 - (t : ℝ)) • (x : EuclideanSpace ℝ (Fin 4)) =
      (t : ℝ) • (-(sphereThreeBase : EuclideanSpace ℝ (Fin 4))) := by
    rw [smul_neg]; exact eq_neg_of_add_eq_zero_left h
  have habs : |1 - (t : ℝ)| = |(t : ℝ)| := by
    simpa [norm_smul, mem_sphere_zero_iff_norm.mp x.2,
      mem_sphere_zero_iff_norm.mp sphereThreeBase.2, Real.norm_eq_abs] using congrArg norm h1
  rw [abs_of_nonneg (sub_nonneg.mpr t.2.2), abs_of_nonneg t.2.1] at habs
  have ht : (t : ℝ) = 1 / 2 := by linarith
  rw [ht] at h1
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ (2 : ℝ) • v) h1
  simp only [smul_smul] at h2; norm_num at h2
  exact hx (Subtype.ext h2)

private def sphereThreeChord (p : I × {x : S3 | x ≠ -sphereThreeBase}) : S3 :=
  ⟨NormedSpace.normalize ((1 - (p.1 : ℝ)) • (p.2.1 : EuclideanSpace ℝ (Fin 4)) +
      (p.1 : ℝ) • (sphereThreeBase : EuclideanSpace ℝ (Fin 4))),
    mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize
      (sphereThree_chord_ne_zero p.2.1 p.2.2 p.1))⟩

private lemma sphereThreeChord_ne_neg (p : I × {x : S3 | x ≠ -sphereThreeBase}) :
    sphereThreeChord p ≠ -sphereThreeBase := by
  intro h
  set v : EuclideanSpace ℝ (Fin 4) :=
    (1 - (p.1 : ℝ)) • (p.2.1 : EuclideanSpace ℝ (Fin 4)) +
      (p.1 : ℝ) • (sphereThreeBase : EuclideanSpace ℝ (Fin 4))
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr (sphereThree_chord_ne_zero p.2.1 p.2.2 p.1)
  have hv_eq : (1 - (p.1 : ℝ)) • (p.2.1 : EuclideanSpace ℝ (Fin 4)) +
      (p.1 : ℝ) • (sphereThreeBase : EuclideanSpace ℝ (Fin 4)) =
      ‖v‖ • -(sphereThreeBase : EuclideanSpace ℝ (Fin 4)) := by
    have hnorm_eq : NormedSpace.normalize v = -(sphereThreeBase : EuclideanSpace ℝ (Fin 4)) := by
      simpa [sphereThreeChord, v] using congrArg Subtype.val h
    rw [← hnorm_eq, NormedSpace.norm_smul_normalize]
  have hcomb : (1 - (p.1 : ℝ)) • (p.2.1 : EuclideanSpace ℝ (Fin 4)) =
      (‖v‖ + (p.1 : ℝ)) • -(sphereThreeBase : EuclideanSpace ℝ (Fin 4)) := by
    rw [eq_sub_of_add_eq hv_eq, add_smul, sub_eq_add_neg, smul_neg, smul_neg]
  have hpos : 0 < ‖v‖ + (p.1 : ℝ) := add_pos_of_pos_of_nonneg hvn p.1.2.1
  have hcoeff : 1 - (p.1 : ℝ) = ‖v‖ + (p.1 : ℝ) := by
    simpa [norm_smul, mem_sphere_zero_iff_norm.mp p.2.1.2,
      mem_sphere_zero_iff_norm.mp sphereThreeBase.2, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr p.1.2.2), abs_of_pos hpos] using congrArg norm hcomb
  have h1t_pos : 0 < 1 - (p.1 : ℝ) := hcoeff ▸ hpos
  rw [← hcoeff] at hcomb
  have hinv := congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ (1 - (p.1 : ℝ))⁻¹ • w) hcomb
  simp only [smul_smul, inv_mul_cancel₀ h1t_pos.ne', one_smul] at hinv
  exact p.2.2 (Subtype.ext hinv)

private lemma sphereThreeBase_ne_neg : sphereThreeBase ≠ -sphereThreeBase :=
  ne_neg_of_mem_unit_sphere ℝ sphereThreeBase

private def sphereThreeChordHomotopy :
    (ContinuousMap.id {x : S3 | x ≠ -sphereThreeBase}).HomotopyRel
      (.const _ ⟨sphereThreeBase, sphereThreeBase_ne_neg⟩)
      {⟨sphereThreeBase, sphereThreeBase_ne_neg⟩} where
  toFun p := ⟨sphereThreeChord p, sphereThreeChord_ne_neg p⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hc : Continuous fun p : I × {x : S3 | x ≠ -sphereThreeBase} ↦
        (1 - (p.1 : ℝ)) • (p.2.1 : EuclideanSpace ℝ (Fin 4)) +
          (p.1 : ℝ) • (sphereThreeBase : EuclideanSpace ℝ (Fin 4)) :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
    have h0 := fun p : I × {x : S3 | x ≠ -sphereThreeBase} ↦
      sphereThree_chord_ne_zero p.2.1 p.2.2 p.1
    exact (continuous_subtype_val.comp (TauCeti.normalizeToSphere _ hc h0).continuous).congr
      fun p ↦ TauCeti.coe_normalizeToSphere_apply _ hc h0 p
  map_zero_left x := Subtype.ext <| Subtype.ext <| by
    simp [sphereThreeChord, NormedSpace.normalize_eq_self_of_norm_eq_one
      (mem_sphere_zero_iff_norm.mp x.1.2)]
  map_one_left _ := Subtype.ext <| Subtype.ext <| by
    simp [sphereThreeChord, NormedSpace.normalize_eq_self_of_norm_eq_one
      (mem_sphere_zero_iff_norm.mp sphereThreeBase.2)]
  prop' t x hx := by
    rw [mem_singleton_iff] at hx; subst hx
    refine Subtype.ext <| Subtype.ext ?_
    have hsum : (1 - (t : ℝ)) • (sphereThreeBase : EuclideanSpace ℝ (Fin 4)) +
        (t : ℝ) • (sphereThreeBase : EuclideanSpace ℝ (Fin 4)) =
        (sphereThreeBase : EuclideanSpace ℝ (Fin 4)) := by
      rw [← add_smul, sub_add_cancel, one_smul]
    simp [sphereThreeChord, hsum, NormedSpace.normalize_eq_self_of_norm_eq_one
      (mem_sphere_zero_iff_norm.mp sphereThreeBase.2)]

private local instance instPathConnectedSpaceS3 : PathConnectedSpace S3 := by
  have : SimplyConnectedSpace S3 :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 3) (by omega)
  infer_instance

/-- The wedge sum $S^3 \vee S^3$ (`WedgeSum (fun _ : Bool ↦ sphereThreeBase)`) is simply
connected. -/
theorem simplyConnectedSpace_wedgeSphereThreeBool :
    SimplyConnectedSpace (TauCeti.WedgeSum fun _ : Bool ↦ sphereThreeBase) := by
  let W := TauCeti.WedgeSum fun _ : Bool ↦ sphereThreeBase
  let x₀ := TauCeti.WedgeSum.base fun _ : Bool ↦ sphereThreeBase
  have hpc : PathConnectedSpace W := inferInstance
  have hscS3 : SimplyConnectedSpace S3 :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 3) (by omega)
  have hV : ∀ _ : Bool, ∃ V : Set S3, IsOpen V ∧
      ∃ hx : sphereThreeBase ∈ V,
        Nonempty ((ContinuousMap.id V).HomotopyRel (.const V ⟨sphereThreeBase, hx⟩)
          {⟨sphereThreeBase, hx⟩}) := fun _ ↦
    ⟨{x : S3 | x ≠ -sphereThreeBase}, isOpen_ne, sphereThreeBase_ne_neg,
      ⟨sphereThreeChordHomotopy⟩⟩
  have hbij := TauCeti.WedgeSum.fundamentalGroupLift_bijective (x := fun _ : Bool ↦ sphereThreeBase)
    hV
  have hsubCoprod :
      Subsingleton (Monoid.CoprodI fun _ : Bool ↦ FundamentalGroup S3 sphereThreeBase) :=
    ⟨fun a b ↦ by
      have hid :
          MonoidHom.id (Monoid.CoprodI fun _ : Bool ↦ FundamentalGroup S3 sphereThreeBase) =
            1 := Monoid.CoprodI.ext_hom _ _ fun _ ↦ MonoidHom.ext fun g ↦ by
        simp [Subsingleton.elim g 1]
      have ha : a = 1 := congrArg (fun f : _ →* _ ↦ f a) hid
      have hb : b = 1 := congrArg (fun f : _ →* _ ↦ f b) hid
      exact ha.trans hb.symm⟩
  have : Subsingleton (FundamentalGroup W x₀) := hbij.2.subsingleton
  exact TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup x₀

private def reducedHomologyWedgeSphereThreeLinearEquiv (n : ℕ) :
    ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) n).obj
      (TopCat.of (TauCeti.WedgeSum fun _ : Bool ↦ sphereThreeBase))) ≃ₗ[ℚ]
    DirectSum Bool (fun _ : Bool ↦
      (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) n).obj (TopCat.of S3)) :=
  ((TauCeti.WedgeSum.reducedSingularHomologyIso (fun _ : Bool ↦ sphereThreeBase) (ModuleCat.of ℚ ℚ)
    (fun _ ↦ isClosed_singleton) (fun _ ↦ {x : S3 | x ≠ -sphereThreeBase})
    (fun _ ↦ isOpen_ne) (fun _ ↦ sphereThreeBase_ne_neg)
    (fun _ ↦ ⟨sphereThreeChordHomotopy⟩) n) ≪≫
    ModuleCat.coprodIsoDirectSum (fun _ : Bool ↦
      (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) n).obj
        (TopCat.of S3))).toLinearEquiv

private lemma finrank_reducedSingularHomology_rat_sphereThree (n : ℕ) :
    Module.finrank ℚ ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) n).obj
      (TopCat.of S3)) = if n = 3 then 1 else 0 := by
  cases n with
  | zero =>
    have hsub : Subsingleton
        ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) 0).obj (TopCat.of S3)) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (TauCeti.isZero_reducedSingularHomologyFunctor_zero (ModuleCat.of ℚ ℚ) (TopCat.of S3))
    rw [Module.finrank_zero_of_subsingleton]
    simp
  | succ m =>
    have hcoeff := coeff_poincarePoly (hasFiniteRationalHomology_sphere 3) (m + 1)
    rw [poincarePoly_sphere (n := 3) (by omega), Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_one] at hcoeff
    have hb : TauCeti.bettiNumber ℚ S3 (m + 1) = if m + 1 = 3 then 1 else 0 := by
      by_cases hm : m + 1 = 3
      · simp only [hm, ite_true] at hcoeff ⊢; exact_mod_cast hcoeff.symm
      · simp only [hm, ite_false] at hcoeff ⊢; simp at hcoeff; exact_mod_cast hcoeff.symm
    rw [TauCeti.bettiNumber_def] at hb
    rw [((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℚ ℚ) m).app
      (TopCat.of S3)).toLinearEquiv.finrank_eq, hb]

private lemma finite_reducedSingularHomology_rat_sphereThree (n : ℕ) :
    Module.Finite ℚ
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) n).obj (TopCat.of S3)) := by
  cases n with
  | zero =>
    have : Subsingleton
        ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) 0).obj (TopCat.of S3)) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (TauCeti.isZero_reducedSingularHomologyFunctor_zero (ModuleCat.of ℚ ℚ) (TopCat.of S3))
    infer_instance
  | succ m =>
    have := (hasFiniteRationalHomology_sphere 3).finite (m + 1)
    exact Module.Finite.equiv ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℚ ℚ) m).app
      (TopCat.of S3)).symm.toLinearEquiv

/-- Rational Betti numbers of $S^3 \vee S^3$: $b_0 = 1$, $b_3 = 2$, and $b_n = 0$ otherwise. -/
theorem bettiNumber_rat_wedgeSphereThreeBool (n : ℕ) :
    TauCeti.bettiNumber ℚ (TauCeti.WedgeSum fun _ : Bool ↦ sphereThreeBase) n =
      if n = 0 then 1 else if n = 3 then 2 else 0 := by
  let W := TauCeti.WedgeSum fun _ : Bool ↦ sphereThreeBase
  have hfin : ∀ _ : Bool, Module.Finite ℚ
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) n).obj (TopCat.of S3)) :=
    fun _ ↦ finite_reducedSingularHomology_rat_sphereThree n
  have hfin0 : Module.Finite ℚ
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) 0).obj (TopCat.of W)) := by
    have : Subsingleton
        ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) 0).obj (TopCat.of W)) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (TauCeti.isZero_reducedSingularHomologyFunctor_zero (ModuleCat.of ℚ ℚ) (TopCat.of W))
    infer_instance
  rw [TauCeti.bettiNumber_def,
    ModuleCat.finrank_singularHomology_eq_finrank_reducedSingularHomology_add
      (M := ModuleCat.of ℚ ℚ) (X := TopCat.of W) n,
    (reducedHomologyWedgeSphereThreeLinearEquiv n).finrank_eq, Module.finrank_directSum,
    Fintype.sum_bool, finrank_reducedSingularHomology_rat_sphereThree, Module.finrank_self]
  rcases n with _ | _ | _ | _ | k <;> simp

/-- $S^3 \vee S^3$ has finite rational homology. -/
theorem hasFiniteRationalHomology_wedgeSphereThreeBool :
    HasFiniteRationalHomology (TauCeti.WedgeSum fun _ : Bool ↦ sphereThreeBase) := by
  let W := TauCeti.WedgeSum fun _ : Bool ↦ sphereThreeBase
  refine ⟨fun n ↦ ?_, 3, fun n hn ↦ ?_⟩
  · have hfin : ∀ _ : Bool, Module.Finite ℚ
        ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) n).obj (TopCat.of S3)) :=
      fun _ ↦ finite_reducedSingularHomology_rat_sphereThree n
    have hfinRed : Module.Finite ℚ
        ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) n).obj (TopCat.of W)) :=
      Module.Finite.equiv (reducedHomologyWedgeSphereThreeLinearEquiv n).symm
    exact ModuleCat.finite_singularHomology_of_finite_reducedSingularHomology
      (M := ModuleCat.of ℚ ℚ) (X := TopCat.of W) n
  · rw [bettiNumber_rat_wedgeSphereThreeBool]
    simp [show n ≠ 0 by omega, show n ≠ 3 by omega]

/-- Rational Poincaré polynomial of $S^3 \vee S^3$: $P_{S^3 \vee S^3}(t) = 1 + 2t^3$. -/
theorem poincarePoly_wedgeSphereThreeBool :
    poincarePoly (TauCeti.WedgeSum fun _ : Bool ↦ sphereThreeBase) =
      1 + 2 * Polynomial.X ^ 3 := by
  ext n
  rw [coeff_poincarePoly hasFiniteRationalHomology_wedgeSphereThreeBool,
    bettiNumber_rat_wedgeSphereThreeBool, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]
  rcases n with _ | _ | _ | _ | k <;> simp

/-- Rational Euler characteristic of $S^3 \vee S^3$: $\chi(S^3 \vee S^3) = -1$. -/
theorem rationalEulerChar_wedgeSphereThreeBool :
    rationalEulerChar (TauCeti.WedgeSum fun _ : Bool ↦ sphereThreeBase) = -1 := by
  rw [rationalEulerChar_def, poincarePoly_wedgeSphereThreeBool]
  norm_num

/-- **Unconditional sharpness of rational ellipticity (under standard Lean axioms)**: $S^3 \vee S^3$
is simply connected with finite rational homology, yet satisfies $\chi(S^3 \vee S^3) = -1 < 0$,
showing that finite rational homotopy in `IsRationallyElliptic` cannot be dropped. -/
theorem not_euler_nonneg_wedgeSphereThreeBool :
    SimplyConnectedSpace (TauCeti.WedgeSum fun _ : Bool ↦ sphereThreeBase) ∧
      HasFiniteRationalHomology (TauCeti.WedgeSum fun _ : Bool ↦ sphereThreeBase) ∧
      ¬ (0 ≤ rationalEulerChar (TauCeti.WedgeSum fun _ : Bool ↦ sphereThreeBase)) := by
  refine ⟨simplyConnectedSpace_wedgeSphereThreeBool, hasFiniteRationalHomology_wedgeSphereThreeBool,
    ?_⟩
  rw [rationalEulerChar_wedgeSphereThreeBool]; omega

end BaseCasesAndSharpness

/-! ### Part 2: Canonical Friedlander–Halperin Dichotomy Megatheorem and Corollaries -/

section FriedlanderHalperinDichotomy

/-- **Friedlander–Halperin Euler characteristic dichotomy** (Félix–Halperin–Thomas 2001,
*Rational Homotopy Theory*, GTM 205, Springer, Proposition 32.10,
`DOI: 10.1007/978-1-4613-0105-9`; Friedlander–Halperin 1979, *Invent. Math.* 53, 117–133,
Theorem 1.2 / Corollary 1.3, `DOI: 10.1007/BF01390029`): every simply connected rationally
elliptic topological space $X$ satisfies $\chi(X) \ge 0$, $\chi^\pi(X) \le 0$, and
$\chi(X) > 0 \iff \chi^\pi(X) = 0$. -/
megatheorem elliptic_euler_dichotomy
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (hX : IsRationallyElliptic X) :
    0 ≤ rationalEulerChar X ∧ homotopicalEulerChar X ≤ 0 ∧
      (0 < rationalEulerChar X ↔ homotopicalEulerChar X = 0)

/-- Equivalent dual form of the Friedlander–Halperin dichotomy: for every simply connected
rationally elliptic space $X$, $\chi^\pi(X) \le \chi(X)$ and $\chi^\pi(X) < 0 \iff \chi(X) = 0$.
-/
@[megatheorem_corollary]
theorem elliptic_euler_dichotomy_dual
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (hX : IsRationallyElliptic X) :
    homotopicalEulerChar X ≤ rationalEulerChar X ∧
      (homotopicalEulerChar X < 0 ↔ rationalEulerChar X = 0) := by
  obtain ⟨hchi, hchipi, hiff⟩ := elliptic_euler_dichotomy hX
  refine ⟨by omega, ?_⟩
  constructor
  · intro hlt
    by_contra hne
    have hpos : 0 < rationalEulerChar X := by omega
    exact absurd (hiff.mp hpos) (ne_of_lt hlt)
  · intro hzero
    by_contra hge
    have hpi0 : homotopicalEulerChar X = 0 := by omega
    have hpos : 0 < rationalEulerChar X := hiff.mpr hpi0
    omega

/-- Every simply connected rationally elliptic space has non-negative rational Euler characteristic:
$0 \le \chi(X)$. -/
@[megatheorem_corollary]
theorem rationalEulerChar_nonneg_of_elliptic
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (hX : IsRationallyElliptic X) :
    0 ≤ rationalEulerChar X :=
  (elliptic_euler_dichotomy hX).1

/-- Every simply connected rationally elliptic space has non-positive homotopical Euler
characteristic: $\chi^\pi(X) \le 0$. -/
@[megatheorem_corollary]
theorem homotopicalEulerChar_nonpos_of_elliptic
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (hX : IsRationallyElliptic X) :
    homotopicalEulerChar X ≤ 0 :=
  (elliptic_euler_dichotomy hX).2.1

/-- Mirror-Hilali inequality: every simply connected rationally elliptic space satisfies
$\chi^\pi(X) \le \chi(X)$. -/
@[megatheorem_corollary]
theorem homotopicalEulerChar_le_rationalEulerChar_of_elliptic
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (hX : IsRationallyElliptic X) :
    homotopicalEulerChar X ≤ rationalEulerChar X :=
  (elliptic_euler_dichotomy_dual hX).1

/-- Positive rational Euler characteristic equivalence for simply connected rationally elliptic
spaces: $\chi(X) > 0 \iff \chi^\pi(X) = 0$. -/
@[megatheorem_corollary]
theorem rationalEulerChar_pos_iff_homotopicalEulerChar_eq_zero
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (hX : IsRationallyElliptic X) :
    0 < rationalEulerChar X ↔ homotopicalEulerChar X = 0 :=
  (elliptic_euler_dichotomy hX).2.2

/-- Negative homotopical Euler characteristic equivalence for simply connected rationally elliptic
spaces: $\chi^\pi(X) < 0 \iff \chi(X) = 0$. -/
@[megatheorem_corollary]
theorem homotopicalEulerChar_lt_zero_iff_rationalEulerChar_eq_zero
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (hX : IsRationallyElliptic X) :
    homotopicalEulerChar X < 0 ↔ rationalEulerChar X = 0 :=
  (elliptic_euler_dichotomy_dual hX).2

/-- Polynomial `eval (-1)` non-negativity of the rational Poincaré polynomial of a simply connected
rationally elliptic space: $0 \le P_X(-1)$. -/
@[megatheorem_corollary]
theorem eval_neg_one_poincarePoly_nonneg_of_elliptic
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (hX : IsRationallyElliptic X) :
    0 ≤ (poincarePoly X).eval (-1) :=
  rationalEulerChar_nonneg_of_elliptic hX

/-- Polynomial `eval (-1)` non-positivity of the homotopical Poincaré polynomial of a simply
connected rationally elliptic space: $P^\pi_X(-1) \le 0$. -/
@[megatheorem_corollary]
theorem eval_neg_one_homotopicalPoincarePoly_nonpos_of_elliptic
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (hX : IsRationallyElliptic X) :
    (homotopicalPoincarePoly X).eval (-1) ≤ 0 :=
  homotopicalEulerChar_nonpos_of_elliptic hX

/-- Polynomial `eval (-1)` mirror-Hilali inequality for a simply connected rationally elliptic
space: $P^\pi_X(-1) \le P_X(-1)$. -/
@[megatheorem_corollary]
theorem eval_neg_one_homotopicalPoincarePoly_le_poincarePoly_of_elliptic
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (hX : IsRationallyElliptic X) :
    (homotopicalPoincarePoly X).eval (-1) ≤ (poincarePoly X).eval (-1) :=
  homotopicalEulerChar_le_rationalEulerChar_of_elliptic hX

/-- Polynomial `eval (-1)` positive Euler equivalence for a simply connected rationally elliptic
space: $0 < P_X(-1) \iff P^\pi_X(-1) = 0$. -/
@[megatheorem_corollary]
theorem eval_neg_one_poincarePoly_pos_iff_of_elliptic
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (hX : IsRationallyElliptic X) :
    0 < (poincarePoly X).eval (-1) ↔ (homotopicalPoincarePoly X).eval (-1) = 0 :=
  rationalEulerChar_pos_iff_homotopicalEulerChar_eq_zero hX

/-- Polynomial `eval (-1)` vanishing Euler equivalence for a simply connected rationally elliptic
space: $P^\pi_X(-1) < 0 \iff P_X(-1) = 0$. -/
@[megatheorem_corollary]
theorem eval_neg_one_homotopicalPoincarePoly_lt_zero_iff_of_elliptic
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (hX : IsRationallyElliptic X) :
    (homotopicalPoincarePoly X).eval (-1) < 0 ↔ (poincarePoly X).eval (-1) = 0 :=
  homotopicalEulerChar_lt_zero_iff_rationalEulerChar_eq_zero hX

end FriedlanderHalperinDichotomy

end PaperLib.RationalHomotopy

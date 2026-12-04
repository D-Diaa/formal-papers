/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.CWComplex.Classical.Basic
public import PaperLib.Algebra.KTheory.PostnikovHurewicz.CartanSerreExponent
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Basic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Basic
public import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Basic
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Homotopy.NConnectedCover
public import TauCeti.AlgebraicTopology.SerreClass.PowerTorsion
public import TauCeti.AlgebraicTopology.SerreClass.Torsion
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.Topology.ComplexProjectiveSpace.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Exact
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.AlgebraicTopology.EilenbergMacLane.Homology
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Topology.Homotopy.HomotopyGroup.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.Map

/-!
# Topological Whitehead Tower, Arlettaz–Serre Exponents, and Hurewicz Torsion Bounds

Following J.-P. Serre (*Ann. of Math.* (2) **58** (1953), 258–294) and D. Arlettaz
(*Comment. Math. Helv.* **67** (1992), 137–149), this module develops under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) quantitative Whitehead-tower and Hurewicz comparison
theorems directly on topological spaces `X : TopCat.{0}`:

1. **Whitehead Tower and Hurewicz Factorization**: `whiteheadStage`, `whiteheadSpace`,
   `whiteheadStepProj`, `whiteheadTowerProj`, and
   `exists_hurewiczIntHom_eq_whiteheadTowerProj_comp`, factoring `h_{k + 2}` through the Hurewicz
   isomorphism on `whiteheadSpace X x k`.
2. **Arlettaz–Serre Exponents and Mod-Serre Hurewicz Theorems**:
   `hurewiczIntHom_ker_and_coker_nsmul_eq_zero_of_pi_exp`,
   `hurewiczIntHom_ker_and_coker_nsmul_eq_zero_of_homology_exp`,
   `nsmul_homotopyGroup_eq_zero_of_homology_exp`, `serre_hurewicz_isKilledBySomePower`,
   `serre_hurewicz_isTorsion_of_finite_homology`, and `injective_on_coprime_torsion_hurewiczIntHom`.
3. **Finite-Torsion Cardinality Bounds and Direct Integral-Homology Equivalence Receiver**:
   `finite_and_card_pi3_torsion_le_of_cw`, `finite_and_card_pi_torsion_le_of_homology_exp`,
   `finite_and_card_torsion_le_of_homology_filtration`, `plusHurewiczHom`,
   `plusHurewiczHom_ker_coker_pi_nsmul_eq_zero`, `plusHurewiczHom_finite_and_card_torsion_le`, and
   `exists_simplyConnected_higher_homotopy_equiv`.
4. **Sharpness Counterexample on `ℂP¹ ≃ S²`**: `cp1HurewiczKerAddEquivInt` and
   `not_exists_nsmul_ker_hurewicz_cp1_h3_eq_zero` (`ker(h_3 : π_3(ℂP¹) → H_3(ℂP¹; ℤ)) ≃+ ℤ`).
-/

public noncomputable section

open CategoryTheory Limits AlgebraicTopology Topology Set Metric
open PaperLib.Algebra.KTheory.PostnikovHurewicz.SerreFibrationBounds
open PaperLib.Algebra.KTheory.PostnikovHurewicz.CartanSerreExponent
open scoped BigOperators Topology.Homotopy TensorProduct nonZeroDivisors

namespace PaperLib.Algebra.KTheory.PostnikovHurewicz.WhiteheadHurewiczBound

/-! ### 1. The Whitehead Tower and Hurewicz Factorization -/

/-- Recursive stage of the Whitehead tower of a pointed space `(X, x)` in `TopCat.{0}`:
stage `0` is `(X, x, 𝟙 X)` and stage `k + 1` takes the `(k + 2)`-connected cover of the CW
approximation of stage `k` (`\label{def:ph-whb-tower}`). -/
@[expose] def whiteheadStage (X : TopCat.{0}) (x : X) : ℕ → Σ Y : TopCat.{0}, Y × (Y ⟶ X)
  | 0 => ⟨X, (x, 𝟙 X)⟩
  | k + 1 =>
    let s := whiteheadStage X x k
    let C := TauCeti.cwApproximation s.1 s.2.1
    let c₀ := TauCeti.cwApproximationBasepoint s.1 s.2.1
    ⟨TauCeti.nConnectedCover (k + 2) C c₀,
      (TauCeti.nConnectedCoverBasepoint (k + 2) C c₀,
        TauCeti.nConnectedCoverProj (k + 2) C c₀ ≫
          TauCeti.cwApproximationMap s.1 s.2.1 ≫ s.2.2)⟩

/-- The `k`-th Whitehead space `X⟨k + 1⟩` (with `whiteheadSpace X x 0 = X`)
(`\label{def:ph-whb-tower}`). -/
@[expose] def whiteheadSpace (X : TopCat.{0}) (x : X) (k : ℕ) : TopCat.{0} :=
  (whiteheadStage X x k).1

/-- The canonical basepoint of `whiteheadSpace X x k` (`\label{def:ph-whb-tower}`). -/
@[expose] def whiteheadBase (X : TopCat.{0}) (x : X) (k : ℕ) : whiteheadSpace X x k :=
  (whiteheadStage X x k).2.1

/-- The total Whitehead tower projection `whiteheadSpace X x k ⟶ X`
(`\label{def:ph-whb-tower}`). -/
@[expose] def whiteheadTowerProj (X : TopCat.{0}) (x : X) (k : ℕ) : whiteheadSpace X x k ⟶ X :=
  (whiteheadStage X x k).2.2

/-- The single-step Whitehead projection `whiteheadSpace X x (k + 1) ⟶ whiteheadSpace X x k`,
factored through the CW approximation of `whiteheadSpace X x k`
(`\label{def:ph-whb-tower}`). -/
@[expose] def whiteheadStepProj (X : TopCat.{0}) (x : X) (k : ℕ) :
    whiteheadSpace X x (k + 1) ⟶ whiteheadSpace X x k :=
  TauCeti.nConnectedCoverProj (k + 2)
      (TauCeti.cwApproximation (whiteheadSpace X x k) (whiteheadBase X x k))
      (TauCeti.cwApproximationBasepoint (whiteheadSpace X x k) (whiteheadBase X x k)) ≫
    TauCeti.cwApproximationMap (whiteheadSpace X x k) (whiteheadBase X x k)

/-- At stage `0`, `whiteheadTowerProj X x 0 = 𝟙 X` (`\label{prop:ph-whb-tower}`). -/
@[simp]
theorem whiteheadTowerProj_zero (X : TopCat.{0}) (x : X) :
    whiteheadTowerProj X x 0 = 𝟙 X :=
  rfl

/-- Successive Whitehead projections satisfy
`whiteheadTowerProj X x (k + 1) = whiteheadStepProj X x k ≫ whiteheadTowerProj X x k`
(`\label{prop:ph-whb-tower}`). -/
theorem whiteheadTowerProj_succ (X : TopCat.{0}) (x : X) (k : ℕ) :
    whiteheadTowerProj X x (k + 1) = whiteheadStepProj X x k ≫ whiteheadTowerProj X x k := by
  simp only [whiteheadTowerProj, whiteheadStepProj, whiteheadSpace, whiteheadBase,
    whiteheadStage, Category.assoc]

/-- The single-step projection preserves canonical basepoints (`\label{prop:ph-whb-tower}`). -/
@[simp]
theorem whiteheadStepProj_base (X : TopCat.{0}) (x : X) (k : ℕ) :
    whiteheadStepProj X x k (whiteheadBase X x (k + 1)) = whiteheadBase X x k := by
  change TauCeti.cwApproximationMap (whiteheadSpace X x k) (whiteheadBase X x k)
      (TauCeti.nConnectedCoverProj (k + 2) _ _ (TauCeti.nConnectedCoverBasepoint (k + 2) _ _)) =
    whiteheadBase X x k
  rw [TauCeti.nConnectedCoverProj_nConnectedCoverBasepoint,
    TauCeti.cwApproximationMap_cwApproximationBasepoint]

/-- The total Whitehead projection sends `whiteheadBase X x k` to `x`
(`\label{prop:ph-whb-tower}`). -/
@[simp]
theorem whiteheadTowerProj_base (X : TopCat.{0}) (x : X) :
    ∀ k : ℕ, whiteheadTowerProj X x k (whiteheadBase X x k) = x
  | 0 => rfl
  | k + 1 => by
    rw [whiteheadTowerProj_succ]
    change whiteheadTowerProj X x k (whiteheadStepProj X x k (whiteheadBase X x (k + 1))) = x
    rw [whiteheadStepProj_base, whiteheadTowerProj_base X x k]

/-- Every Whitehead stage of a path-connected space is path-connected
(`\label{prop:ph-whb-tower}`). -/
theorem pathConnectedSpace_whiteheadSpace (X : TopCat.{0}) [PathConnectedSpace X] (x : X) :
    ∀ k : ℕ, PathConnectedSpace (whiteheadSpace X x k)
  | 0 => ‹PathConnectedSpace X›
  | k + 1 => by
    have _ : PathConnectedSpace (whiteheadSpace X x k) := pathConnectedSpace_whiteheadSpace X x k
    change PathConnectedSpace (TauCeti.nConnectedCover (k + 2)
      (TauCeti.cwApproximation (whiteheadSpace X x k) (whiteheadBase X x k))
      (TauCeti.cwApproximationBasepoint (whiteheadSpace X x k) (whiteheadBase X x k)))
    infer_instance

/-- For a simply-connected space `X`, `whiteheadSpace X x k` is `(k + 1)`-connected:
`π_q(whiteheadSpace X x k, whiteheadBase X x k)` is trivial for every `q < k + 2`
(`\label{prop:ph-whb-tower}`). -/
theorem subsingleton_homotopyGroup_whiteheadSpace (X : TopCat.{0}) [PathConnectedSpace X]
    (x : X) (hπ1 : Subsingleton (π_ 1 X x)) :
    ∀ (k q : ℕ), q < k + 2 →
      Subsingleton (π_ q (whiteheadSpace X x k) (whiteheadBase X x k))
  | 0, q, hq => by
    rcases eq_or_ne q 0 with rfl | hq0
    · exact (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).1 inferInstance
    · obtain rfl : q = 1 := by omega
      exact hπ1
  | k + 1, q, hq =>
    TauCeti.subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace (k + 2)
      (TauCeti.cwApproximation (whiteheadSpace X x k) (whiteheadBase X x k))
      (TauCeti.cwApproximationBasepoint (whiteheadSpace X x k) (whiteheadBase X x k))
      (TauCeti.nConnectedCoverBasepoint (k + 2) _ _) (by omega)

/-- For `q > k + 2`, the single-step projection induces an isomorphism
`π_q(W_{k+1}) ≃* π_q(W_k)` (`\label{prop:ph-whb-tower}`). -/
@[expose] def whiteheadStepHomotopyGroupMulEquiv (X : TopCat.{0}) [PathConnectedSpace X]
    (x : X) (k q : ℕ) [NeZero q] (hq : k + 2 < q) :
    π_ q (whiteheadSpace X x (k + 1)) (whiteheadBase X x (k + 1)) ≃*
      π_ q (whiteheadSpace X x k) (whiteheadBase X x k) :=
  have _ : PathConnectedSpace (whiteheadSpace X x k) := pathConnectedSpace_whiteheadSpace X x k
  (TauCeti.nConnectedCoverHomotopyGroupMulEquiv (k + 2)
      (TauCeti.cwApproximation (whiteheadSpace X x k) (whiteheadBase X x k))
      (TauCeti.cwApproximationBasepoint (whiteheadSpace X x k) (whiteheadBase X x k))
      q hq).trans
    (MulEquiv.ofBijective
      (HomotopyGroup.mapHom
        (TauCeti.cwApproximationMap (whiteheadSpace X x k) (whiteheadBase X x k)).hom
        (TauCeti.cwApproximationMap_cwApproximationBasepoint
          (whiteheadSpace X x k) (whiteheadBase X x k)))
      ((HomotopyGroup.bijective_map_congr rfl rfl _).1
        ((TauCeti.isWeakHomotopyEquivalence_cwApproximationMap
          (whiteheadSpace X x k) (whiteheadBase X x k)).bijective q
          (TauCeti.cwApproximationBasepoint (whiteheadSpace X x k) (whiteheadBase X x k)))))

/-- Pointwise action of `whiteheadStepHomotopyGroupMulEquiv` equals
`HomotopyGroup.map (whiteheadStepProj X x k).hom` (`\label{prop:ph-whb-tower}`). -/
theorem whiteheadStepHomotopyGroupMulEquiv_apply (X : TopCat.{0}) [PathConnectedSpace X]
    (x : X) (k q : ℕ) [NeZero q] (hq : k + 2 < q)
    (c : π_ q (whiteheadSpace X x (k + 1)) (whiteheadBase X x (k + 1))) :
    whiteheadStepHomotopyGroupMulEquiv X x k q hq c =
      HomotopyGroup.map (whiteheadStepProj X x k).hom (whiteheadStepProj_base X x k) c := by
  have _ : PathConnectedSpace (whiteheadSpace X x k) := pathConnectedSpace_whiteheadSpace X x k
  have h1 := TauCeti.nConnectedCoverHomotopyGroupMulEquiv_apply (k + 2)
    (TauCeti.cwApproximation (whiteheadSpace X x k) (whiteheadBase X x k))
    (TauCeti.cwApproximationBasepoint (whiteheadSpace X x k) (whiteheadBase X x k)) q hq c
  calc whiteheadStepHomotopyGroupMulEquiv X x k q hq c
      = HomotopyGroup.map
          (TauCeti.cwApproximationMap (whiteheadSpace X x k) (whiteheadBase X x k)).hom
          (TauCeti.cwApproximationMap_cwApproximationBasepoint _ _)
          (TauCeti.nConnectedCoverHomotopyGroupMulEquiv (k + 2) _ _ q hq c) := rfl
    _ = HomotopyGroup.map
          (TauCeti.cwApproximationMap (whiteheadSpace X x k) (whiteheadBase X x k)).hom
          (TauCeti.cwApproximationMap_cwApproximationBasepoint _ _)
          (HomotopyGroup.map (TauCeti.nConnectedCoverProj (k + 2) _ _).hom
            (TauCeti.nConnectedCoverProj_nConnectedCoverBasepoint _ _ _) c) := congrArg _ h1
    _ = HomotopyGroup.map (whiteheadStepProj X x k).hom (whiteheadStepProj_base X x k) c :=
        (HomotopyGroup.map_comp_apply _ _ _ _ c).trans (HomotopyGroup.map_congr rfl _ _ c)

/-- For `q > k + 1`, the Whitehead tower projection induces an isomorphism
`π_q(whiteheadSpace X x k) ≃* π_q(X, x)` (`\label{prop:ph-whb-tower}`). -/
@[expose] def whiteheadTowerHomotopyGroupMulEquiv (X : TopCat.{0}) [PathConnectedSpace X]
    (x : X) : ∀ (k q : ℕ) [NeZero q], k + 1 < q →
      π_ q (whiteheadSpace X x k) (whiteheadBase X x k) ≃* π_ q X x
  | 0, _, _, _ => MulEquiv.refl _
  | k + 1, q, _, hq =>
    (whiteheadStepHomotopyGroupMulEquiv X x k q hq).trans
      (whiteheadTowerHomotopyGroupMulEquiv X x k q (by omega))

/-- Pointwise action of `whiteheadTowerHomotopyGroupMulEquiv` equals
`HomotopyGroup.map (whiteheadTowerProj X x k).hom` (`\label{prop:ph-whb-tower}`). -/
theorem whiteheadTowerHomotopyGroupMulEquiv_apply (X : TopCat.{0}) [PathConnectedSpace X]
    (x : X) : ∀ (k q : ℕ) [NeZero q] (hq : k + 1 < q)
      (c : π_ q (whiteheadSpace X x k) (whiteheadBase X x k)),
      whiteheadTowerHomotopyGroupMulEquiv X x k q hq c =
        HomotopyGroup.map (whiteheadTowerProj X x k).hom (whiteheadTowerProj_base X x k) c
  | 0, q, _, _, c => by
    dsimp only [whiteheadTowerHomotopyGroupMulEquiv, MulEquiv.refl_apply]
    exact (HomotopyGroup.map_id_apply c).symm
  | k + 1, q, _, hq, c => by
    dsimp only [whiteheadTowerHomotopyGroupMulEquiv, MulEquiv.trans_apply]
    rw [whiteheadStepHomotopyGroupMulEquiv_apply,
      whiteheadTowerHomotopyGroupMulEquiv_apply X x k q (by omega), HomotopyGroup.map_comp_apply]
    have hcomp : (whiteheadTowerProj X x k).hom.comp (whiteheadStepProj X x k).hom =
        (whiteheadTowerProj X x (k + 1)).hom := by
      rw [whiteheadTowerProj_succ]
      rfl
    exact HomotopyGroup.map_congr hcomp _ _ c

private def cwApproxHomotopyGroupMulEquiv (Y : TopCat.{0}) [PathConnectedSpace Y] (y : Y)
    (q : ℕ) [NeZero q] :
    π_ q (TauCeti.cwApproximation Y y) (TauCeti.cwApproximationBasepoint Y y) ≃* π_ q Y y :=
  MulEquiv.ofBijective
    (HomotopyGroup.mapHom (TauCeti.cwApproximationMap Y y).hom
      (TauCeti.cwApproximationMap_cwApproximationBasepoint Y y))
    ((HomotopyGroup.bijective_map_congr rfl rfl _).1
      ((TauCeti.isWeakHomotopyEquivalence_cwApproximationMap Y y).bijective q
        (TauCeti.cwApproximationBasepoint Y y)))

/-- Every fibre of the `nConnectedCoverProj` factor at Whitehead stage `j` is an Eilenberg–MacLane
space `K(π_{j + 2}(X, x), j + 1)` (`\label{thm:ph-whb-fiber}`). -/
theorem isEilenbergMacLaneSpace_fiber_whiteheadStep (X : TopCat.{0}) [PathConnectedSpace X]
    (x : X) (hπ1 : Subsingleton (π_ 1 X x)) (j : ℕ)
    (b : TauCeti.cwApproximation (whiteheadSpace X x j) (whiteheadBase X x j)) :
    ∃ y, TauCeti.IsEilenbergMacLaneSpace (π_ (j + 2) X x) (j + 1)
      ((TauCeti.nConnectedCoverProj (j + 2)
        (TauCeti.cwApproximation (whiteheadSpace X x j) (whiteheadBase X x j))
        (TauCeti.cwApproximationBasepoint (whiteheadSpace X x j)
          (whiteheadBase X x j))).fiber b) y := by
  have _ : PathConnectedSpace (whiteheadSpace X x j) := pathConnectedSpace_whiteheadSpace X x j
  let W := whiteheadSpace X x j
  let w₀ := whiteheadBase X x j
  let C := TauCeti.cwApproximation W w₀
  let c₀ := TauCeti.cwApproximationBasepoint W w₀
  have hC : ∀ q, q ≠ 0 → q < j + 2 → Subsingleton (π_ q C c₀) := fun q hq0 hq ↦ by
    have _ : NeZero q := ⟨hq0⟩
    have hsubW := subsingleton_homotopyGroup_whiteheadSpace X x hπ1 j q hq
    exact (cwApproxHomotopyGroupMulEquiv W w₀ q).toEquiv.subsingleton_congr.mpr hsubW
  obtain ⟨y, hy⟩ := TauCeti.isEilenbergMacLaneSpace_fiber_nConnectedCoverProj C c₀ j hC b
  let eπ : π_ (j + 2) C c₀ ≃* π_ (j + 2) X x :=
    (cwApproxHomotopyGroupMulEquiv W w₀ (j + 2)).trans
      (whiteheadTowerHomotopyGroupMulEquiv X x j (j + 2) (by omega))
  exact ⟨y, hy.of_mulEquiv eπ⟩

/-- **Whitehead-Tower Hurewicz Factorization Theorem**: for any simply-connected space
`X : TopCat.{0}` and `k : ℕ`, there exists an additive equivalence
`e : Additive (π_{k + 2}(X, x)) ≃+ H_{k + 2}(whiteheadSpace X x k; ℤ)` such that the integral
Hurewicz homomorphism `h_{k + 2}` factors as `(whiteheadTowerProj X x k)_* ∘ e`
(`\label{thm:ph-whb-factor}`). -/
theorem exists_hurewiczIntHom_eq_whiteheadTowerProj_comp (X : TopCat.{0}) [PathConnectedSpace X]
    (x : X) (hπ1 : Subsingleton (π_ 1 X x)) (k : ℕ) :
    ∃ e : Additive (π_ (k + 2) X x) ≃+
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj (ModuleCat.of ℤ ℤ)).obj
          (whiteheadSpace X x k),
      ∀ a : Additive (π_ (k + 2) X x),
        HomotopyGroup.hurewiczIntHom X x (k + 1) a =
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj (ModuleCat.of ℤ ℤ)).map
            (whiteheadTowerProj X x k)).hom (e a) := by
  let eH : Additive (π_ (k + 2) (whiteheadSpace X x k) (whiteheadBase X x k)) ≃+
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj (ModuleCat.of ℤ ℤ)).obj
        (whiteheadSpace X x k) :=
    HomotopyGroup.hurewiczAddEquiv (X := whiteheadSpace X x k) (x := whiteheadBase X x k) (n := k)
      (fun q hq ↦ subsingleton_homotopyGroup_whiteheadSpace X x hπ1 k q hq)
  let eπ : Additive (π_ (k + 2) (whiteheadSpace X x k) (whiteheadBase X x k)) ≃+
      Additive (π_ (k + 2) X x) :=
    (whiteheadTowerHomotopyGroupMulEquiv X x k (k + 2) (by omega)).toAdditive
  refine ⟨eπ.symm.trans eH, fun a ↦ ?_⟩
  let c : π_ (k + 2) (whiteheadSpace X x k) (whiteheadBase X x k) :=
    (whiteheadTowerHomotopyGroupMulEquiv X x k (k + 2) (by omega)).symm a.toMul
  have ha : a = Additive.ofMul (HomotopyGroup.map (whiteheadTowerProj X x k).hom
      (whiteheadTowerProj_base X x k) c) := by
    rw [← whiteheadTowerHomotopyGroupMulEquiv_apply X x k (k + 2) (by omega) c]
    exact (congrArg Additive.ofMul
      ((whiteheadTowerHomotopyGroupMulEquiv X x k (k + 2) (by omega)).apply_symm_apply
        a.toMul)).symm
  have hnat := HomotopyGroup.hurewiczIntHom_map (whiteheadTowerProj X x k).hom
    (whiteheadTowerProj_base X x k) (n := k + 1) c
  have heq : (eπ.symm.trans eH) a =
      HomotopyGroup.hurewiczIntHom (whiteheadSpace X x k) (whiteheadBase X x k) (k + 1)
        (Additive.ofMul c) :=
    HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom _ (Additive.ofMul c)
  rw [heq]
  conv_lhs => rw [ha]
  exact hnat

/-! ### 2. Quantitative Arlettaz–Serre Exponents and Mod-Serre Hurewicz Theorems -/

private theorem sum_emTorsionPower_all {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    ∑ q ∈ Finset.Icc 1 (r - 1), emTorsionPower n q = emTorsionPower (n + 1) r := by
  rcases lt_or_ge r (n + 1) with hlt | hge
  · rw [emTorsionPower_of_lt hlt]
    refine Finset.sum_eq_zero fun q hq ↦ emTorsionPower_of_lt ?_
    have hqle := (Finset.mem_Icc.mp hq).2
    omega
  · exact sum_emTorsionPower_eq hn hge

private theorem prod_emExponent_sub_one_eq {e n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    ∏ q ∈ Finset.Icc 1 (r - 1), emExponent e n q = e ^ emTorsionPower (n + 1) r := by
  simp only [emExponent_eq]
  rw [Finset.prod_pow_eq_pow_sum, sum_emTorsionPower_all hn r]

private theorem prod_emExponent_eq {e n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∏ q ∈ Finset.Icc 1 m, emExponent e n q = e ^ emTorsionPower (n + 1) (m + 1) :=
  Nat.add_sub_cancel m 1 ▸ prod_emExponent_sub_one_eq hn (m + 1)

/-- **Single-Step Whitehead Homology Exponent Bound**: if `e : ℕ` annihilates
`Additive (π_{j + 2}(X, x))` for a simply-connected space `X : TopCat.{0}`, then on integral
singular homology in degree `r`:
1. `e ^ emTorsionPower (j + 2) (r + 1)` annihilates `ker((whiteheadStepProj X x j)_*)`;
2. `e ^ emTorsionPower (j + 2) r` annihilates `coker((whiteheadStepProj X x j)_*)`
   (`\label{thm:ph-whb-step-exp}`). -/
theorem whiteheadStep_ker_and_coker_nsmul_eq_zero (X : TopCat.{0}) [PathConnectedSpace X]
    (x : X) (hπ1 : Subsingleton (π_ 1 X x)) (j e r : ℕ)
    (he : ∀ a : Additive (π_ (j + 2) X x), e • a = 0) :
    (∀ z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj
        (whiteheadSpace X x (j + 1)),
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).map
        (whiteheadStepProj X x j)).hom z = 0 →
      (e ^ emTorsionPower (j + 2) (r + 1)) • z = 0) ∧
    (∀ y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj
        (whiteheadSpace X x j),
      ∃ z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj
        (whiteheadSpace X x (j + 1)),
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).map
        (whiteheadStepProj X x j)).hom z = (e ^ emTorsionPower (j + 2) r) • y) := by
  have _ : PathConnectedSpace (whiteheadSpace X x j) := pathConnectedSpace_whiteheadSpace X x j
  let p := TauCeti.nConnectedCoverProj (j + 2)
    (TauCeti.cwApproximation (whiteheadSpace X x j) (whiteheadBase X x j))
    (TauCeti.cwApproximationBasepoint (whiteheadSpace X x j) (whiteheadBase X x j))
  let g := TauCeti.cwApproximationMap (whiteheadSpace X x j) (whiteheadBase X x j)
  have hp : TauCeti.TopCat.serreFibrations p :=
    TauCeti.serreFibrations_nConnectedCoverProj (j + 2) _ _
  have hconn : ∀ b, PathConnectedSpace (p.fiber b) := fun b ↦
    (isEilenbergMacLaneSpace_fiber_whiteheadStep X x hπ1 j b).choose_spec.pathConnectedSpace
  have hfib : ∀ (b : _) (q : ℕ), 1 ≤ q → q ≤ r →
      ∀ z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
        (p.fiber b), emExponent e (j + 1) q • z = 0 := fun b q hq1 _ z ↦ by
    obtain ⟨y, hy⟩ := isEilenbergMacLaneSpace_fiber_whiteheadStep X x hπ1 j b
    exact nsmul_emSpace_singularHomology_eq_zero he (j + 1)
      (hy.of_mulEquiv (MulEquiv.multiplicativeAdditive (π_ (j + 2) X x)).symm) hq1 z
  obtain ⟨hker, hcok⟩ := serreFibration_ker_and_coker_nsmul_eq_zero hp hconn
    (emExponent e (j + 1)) r hfib
  rw [prod_emExponent_eq (by omega) r] at hker
  rw [prod_emExponent_sub_one_eq (by omega) r] at hcok
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)
  have hgIso : IsIso (H.map g) :=
    (TauCeti.isWeakHomotopyEquivalence_cwApproximationMap
      (whiteheadSpace X x j) (whiteheadBase X x j)).isIso_singularHomologyMap
        (ModuleCat.of ℤ ℤ) r
  let eg := (@asIso _ _ _ _ (H.map g) hgIso).toLinearEquiv
  have hcomp : ∀ z, (H.map (whiteheadStepProj X x j)).hom z = eg ((H.map p).hom z) := fun z ↦ by
    change (H.map (p ≫ g)).hom z = (H.map g).hom ((H.map p).hom z)
    rw [H.map_comp, ModuleCat.hom_comp]
    rfl
  refine ⟨fun z hz ↦ hker z (eg.injective ((hcomp z).symm.trans (hz.trans (map_zero eg).symm))),
    fun y ↦ ?_⟩
  obtain ⟨z, hz⟩ := hcok (eg.symm y)
  exact ⟨z, (hcomp z).trans (by rw [hz, map_nsmul, eg.apply_symm_apply])⟩

/-- **Iterated Whitehead-Tower Homology Exponent Bound**: if `e j` annihilates
`Additive (π_{j + 2}(X, x))` for every `j < k`, then on integral homology in degree `r`:
1. `∏ j ∈ Finset.range k, e j ^ emTorsionPower (j + 2) (r + 1)` kills
   `ker((whiteheadTowerProj X x k)_*)`;
2. `∏ j ∈ Finset.range k, e j ^ emTorsionPower (j + 2) r` kills
   `coker((whiteheadTowerProj X x k)_*)` (`\label{thm:ph-whb-tower-exp}`). -/
theorem whiteheadTowerProj_ker_and_coker_nsmul_eq_zero (X : TopCat.{0}) [PathConnectedSpace X]
    (x : X) (hπ1 : Subsingleton (π_ 1 X x)) (e : ℕ → ℕ) (r : ℕ) :
    ∀ k : ℕ, (∀ j < k, ∀ a : Additive (π_ (j + 2) X x), e j • a = 0) →
      (∀ z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj
          (whiteheadSpace X x k),
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).map
          (whiteheadTowerProj X x k)).hom z = 0 →
        (∏ j ∈ Finset.range k, e j ^ emTorsionPower (j + 2) (r + 1)) • z = 0) ∧
      (∀ y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj X,
        ∃ z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj
          (whiteheadSpace X x k),
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).map
          (whiteheadTowerProj X x k)).hom z =
          (∏ j ∈ Finset.range k, e j ^ emTorsionPower (j + 2) r) • y)
  | 0, _ => by
    refine ⟨fun z hz ↦ ?_, fun y ↦ ⟨y, ?_⟩⟩
    · change (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).map
        (𝟙 X)).hom z = 0 at hz
      rw [CategoryTheory.Functor.map_id] at hz
      rw [Finset.range_zero, Finset.prod_empty, one_smul]
      exact hz
    · change (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).map
        (𝟙 X)).hom y = _
      rw [CategoryTheory.Functor.map_id, Finset.range_zero, Finset.prod_empty, one_smul]
      rfl
  | k + 1, he => by
    let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)
    obtain ⟨hker_prev, hcok_prev⟩ := whiteheadTowerProj_ker_and_coker_nsmul_eq_zero X x hπ1 e r k
      (fun j hj ↦ he j (Nat.lt_succ_of_lt hj))
    obtain ⟨hker_step, hcok_step⟩ := whiteheadStep_ker_and_coker_nsmul_eq_zero X x hπ1 k (e k) r
      (he k (Nat.lt_succ_self k))
    have hcomp : ∀ z, (H.map (whiteheadTowerProj X x (k + 1))).hom z =
        (H.map (whiteheadTowerProj X x k)).hom ((H.map (whiteheadStepProj X x k)).hom z) := by
      intro z
      rw [whiteheadTowerProj_succ, H.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
    constructor
    · intro z hz
      rw [hcomp] at hz
      have h1 := hker_prev _ hz
      rw [← map_nsmul] at h1
      have h2 := hker_step _ h1
      rw [← mul_nsmul', mul_comm, ← Finset.prod_range_succ] at h2
      exact h2
    · intro y
      obtain ⟨w, hw⟩ := hcok_prev y
      obtain ⟨z, hz⟩ := hcok_step w
      refine ⟨z, ?_⟩
      rw [hcomp, hz, map_nsmul, hw, ← mul_nsmul', mul_comm, ← Finset.prod_range_succ]

/-- **Arlettaz–Serre Bounded-Exponent Hurewicz Theorem (Homotopy-Exponent Input)**:
for any simply-connected space `X : TopCat.{0}`, if `e j` annihilates `Additive (π_{j + 2}(X, x))`
for every `j < k`, then the integral Hurewicz homomorphism
`h_{k + 2} : Additive (π_{k + 2}(X, x)) →+ H_{k + 2}(X; ℤ)` satisfies:
1. `∏ j ∈ Finset.range k, e j ^ Nat.choose (k + 2) (j + 1)` annihilates `ker(h_{k + 2})`;
2. `∏ j ∈ Finset.range k, e j ^ Nat.choose (k + 1) (j + 1)` annihilates `coker(h_{k + 2})`
   (`\label{thm:ph-whb-hur-pi-exp}`). -/
theorem hurewiczIntHom_ker_and_coker_nsmul_eq_zero_of_pi_exp (X : TopCat.{0})
    [PathConnectedSpace X] (x : X) (hπ1 : Subsingleton (π_ 1 X x)) (e : ℕ → ℕ) (k : ℕ)
    (he : ∀ j < k, ∀ a : Additive (π_ (j + 2) X x), e j • a = 0) :
    (∀ a : Additive (π_ (k + 2) X x),
      HomotopyGroup.hurewiczIntHom X x (k + 1) a = 0 →
      (∏ j ∈ Finset.range k, e j ^ Nat.choose (k + 2) (j + 1)) • a = 0) ∧
    (∀ y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj (ModuleCat.of ℤ ℤ)).obj X,
      ∃ a : Additive (π_ (k + 2) X x),
        HomotopyGroup.hurewiczIntHom X x (k + 1) a =
          (∏ j ∈ Finset.range k, e j ^ Nat.choose (k + 1) (j + 1)) • y) := by
  obtain ⟨eW, heW⟩ := exists_hurewiczIntHom_eq_whiteheadTowerProj_comp X x hπ1 k
  obtain ⟨hker, hcok⟩ := whiteheadTowerProj_ker_and_coker_nsmul_eq_zero X x hπ1 e (k + 2) k he
  have hprodK : (∏ j ∈ Finset.range k, e j ^ emTorsionPower (j + 2) (k + 2 + 1)) =
      ∏ j ∈ Finset.range k, e j ^ Nat.choose (k + 2) (j + 1) :=
    Finset.prod_congr rfl fun j hj ↦ by
      have hjk : j < k := Finset.mem_range.mp hj
      rw [emTorsionPower_of_le (by omega) (by omega)]
      rfl
  have hprodC : (∏ j ∈ Finset.range k, e j ^ emTorsionPower (j + 2) (k + 2)) =
      ∏ j ∈ Finset.range k, e j ^ Nat.choose (k + 1) (j + 1) :=
    Finset.prod_congr rfl fun j hj ↦ by
      have hjk : j < k := Finset.mem_range.mp hj
      rw [emTorsionPower_of_le (by omega) (by omega)]
      rfl
  rw [hprodK] at hker
  rw [hprodC] at hcok
  constructor
  · intro a ha
    rw [heW] at ha
    apply eW.injective
    rw [map_nsmul, map_zero]
    exact hker (eW a) ha
  · intro y
    obtain ⟨z, hz⟩ := hcok y
    refine ⟨eW.symm z, ?_⟩
    rw [heW, eW.apply_symm_apply]
    exact hz

/-- Recursive homology-driven homotopy exponent `whiteheadPiExp h k`, annihilating `π_{k + 2}(X, x)`
whenever `h r` annihilates `H_r(X; ℤ)` for `2 ≤ r ≤ k + 2` (`\label{def:ph-whb-hexp}`). -/
@[expose] def whiteheadPiExp (h : ℕ → ℕ) (k : ℕ) : ℕ :=
  h (k + 2) * ∏ j : Fin k, (whiteheadPiExp h j.1) ^ Nat.choose (k + 2) (j.1 + 1)
termination_by k
decreasing_by exact j.2

/-- Homology-driven universal kernel exponent annihilating `ker(h_{k + 2})` purely from homology
exponents `h 2, ..., h (k + 1)` (`\label{def:ph-whb-hexp}`). -/
@[expose] def whiteheadKerExp (h : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∏ j ∈ Finset.range k, (whiteheadPiExp h j) ^ Nat.choose (k + 2) (j + 1)

/-- Homology-driven universal cokernel exponent annihilating `coker(h_{k + 2})` purely from homology
exponents `h 2, ..., h (k + 1)` (`\label{def:ph-whb-hexp}`). -/
@[expose] def whiteheadCokerExp (h : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∏ j ∈ Finset.range k, (whiteheadPiExp h j) ^ Nat.choose (k + 1) (j + 1)

/-- Unfolding identity `whiteheadPiExp h k = h (k + 2) * whiteheadKerExp h k`
(`\label{prop:ph-whb-hexp}`). -/
theorem whiteheadPiExp_eq (h : ℕ → ℕ) (k : ℕ) :
    whiteheadPiExp h k = h (k + 2) * whiteheadKerExp h k := by
  conv_lhs => unfold whiteheadPiExp
  rw [whiteheadKerExp,
    Fin.prod_univ_eq_prod_range (fun j ↦ whiteheadPiExp h j ^ Nat.choose (k + 2) (j + 1)) k]

/-- Strict positivity `1 ≤ whiteheadPiExp h k` whenever `1 ≤ h r` for `2 ≤ r ≤ k + 2`
(`\label{prop:ph-whb-hexp}`). -/
theorem one_le_whiteheadPiExp (h : ℕ → ℕ) :
    ∀ k : ℕ, (∀ r, 2 ≤ r → r ≤ k + 2 → 1 ≤ h r) → 1 ≤ whiteheadPiExp h k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hh
    rw [whiteheadPiExp_eq, whiteheadKerExp]
    refine Nat.mul_pos (hh (k + 2) (by omega) le_rfl) ?_
    refine Finset.prod_pos fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    exact Nat.pow_pos (ih j hjk fun r hr1 hr2 ↦ hh r hr1 (by omega))

/-- Strict positivity `1 ≤ whiteheadKerExp h k` whenever `1 ≤ h r` for `2 ≤ r ≤ k + 1`
(`\label{prop:ph-whb-hexp}`). -/
theorem one_le_whiteheadKerExp (h : ℕ → ℕ) (k : ℕ) (hh : ∀ r, 2 ≤ r → r ≤ k + 1 → 1 ≤ h r) :
    1 ≤ whiteheadKerExp h k :=
  Nat.succ_le_iff.mpr (Finset.prod_pos fun j hj ↦
    Nat.pow_pos (one_le_whiteheadPiExp h j fun r hr1 hr2 ↦
      hh r hr1 (Nat.le_trans hr2 (Nat.succ_le_of_lt (Nat.succ_lt_succ (Finset.mem_range.mp hj))))))

/-- Strict positivity `1 ≤ whiteheadCokerExp h k` whenever `1 ≤ h r` for `2 ≤ r ≤ k + 1`
(`\label{prop:ph-whb-hexp}`). -/
theorem one_le_whiteheadCokerExp (h : ℕ → ℕ) (k : ℕ) (hh : ∀ r, 2 ≤ r → r ≤ k + 1 → 1 ≤ h r) :
    1 ≤ whiteheadCokerExp h k :=
  Nat.succ_le_iff.mpr (Finset.prod_pos fun j hj ↦
    Nat.pow_pos (one_le_whiteheadPiExp h j fun r hr1 hr2 ↦
      hh r hr1 (Nat.le_trans hr2 (Nat.succ_le_of_lt (Nat.succ_lt_succ (Finset.mem_range.mp hj))))))

/-- Purely homology-driven homotopy exponent bound: if `X : TopCat.{0}` is simply connected and
`h r` annihilates `H_r(X; ℤ)` for every `2 ≤ r ≤ k + 2`, then `whiteheadPiExp h k` annihilates
`Additive (π_{k + 2}(X, x))` (`\label{thm:ph-whb-hur-hexp}`). -/
theorem nsmul_homotopyGroup_eq_zero_of_homology_exp (X : TopCat.{0}) [PathConnectedSpace X]
    (x : X) (hπ1 : Subsingleton (π_ 1 X x)) (h : ℕ → ℕ) :
    ∀ k : ℕ,
      (∀ r, 2 ≤ r → r ≤ k + 2 →
        ∀ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj X,
          h r • c = 0) →
      ∀ a : Additive (π_ (k + 2) X x), whiteheadPiExp h k • a = 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hh a
    have hprev : ∀ j < k, ∀ b : Additive (π_ (j + 2) X x), whiteheadPiExp h j • b = 0 :=
      fun j hj b ↦ ih j hj (fun r hr1 hr2 ↦ hh r hr1 (by omega)) b
    have hker := (hurewiczIntHom_ker_and_coker_nsmul_eq_zero_of_pi_exp X x hπ1
      (whiteheadPiExp h) k hprev).1
    have hzero : HomotopyGroup.hurewiczIntHom X x (k + 1) (h (k + 2) • a) = 0 := by
      rw [map_nsmul]
      exact hh (k + 2) (by omega) le_rfl _
    have hka := hker (h (k + 2) • a) hzero
    rw [whiteheadPiExp_eq, whiteheadKerExp, mul_comm, mul_nsmul']
    exact hka

/-- **Purely Homology-Driven Arlettaz–Serre Hurewicz Theorem**: for any simply-connected space
`X : TopCat.{0}`, if `h r` annihilates `H_r(X; ℤ)` for `2 ≤ r ≤ k + 1` (with NO assumption on
`H_{k + 2}(X; ℤ)`), then `whiteheadKerExp h k` annihilates `ker(h_{k + 2})` and
`whiteheadCokerExp h k` annihilates `coker(h_{k + 2})` (`\label{thm:ph-whb-hur-hexp}`). -/
theorem hurewiczIntHom_ker_and_coker_nsmul_eq_zero_of_homology_exp (X : TopCat.{0})
    [PathConnectedSpace X] (x : X) (hπ1 : Subsingleton (π_ 1 X x)) (h : ℕ → ℕ) (k : ℕ)
    (hh : ∀ r, 2 ≤ r → r ≤ k + 1 →
      ∀ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj X,
        h r • c = 0) :
    (∀ a : Additive (π_ (k + 2) X x),
      HomotopyGroup.hurewiczIntHom X x (k + 1) a = 0 → whiteheadKerExp h k • a = 0) ∧
    (∀ y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj (ModuleCat.of ℤ ℤ)).obj X,
      ∃ a : Additive (π_ (k + 2) X x),
        HomotopyGroup.hurewiczIntHom X x (k + 1) a = whiteheadCokerExp h k • y) := by
  have hprev : ∀ j < k, ∀ b : Additive (π_ (j + 2) X x), whiteheadPiExp h j • b = 0 :=
    fun j hj b ↦ nsmul_homotopyGroup_eq_zero_of_homology_exp X x hπ1 h j
      (fun r hr1 hr2 ↦ hh r hr1 (by omega)) b
  exact hurewiczIntHom_ker_and_coker_nsmul_eq_zero_of_pi_exp X x hπ1 (whiteheadPiExp h) k hprev

private theorem exists_pow_eq_whiteheadPiExp_of_pow (d : ℕ) (p : ℕ → ℕ) :
    ∀ k : ℕ, ∃ m : ℕ, whiteheadPiExp (fun r ↦ d ^ p r) k = d ^ m := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hch : ∀ j : Fin k, ∃ m : ℕ, whiteheadPiExp (fun r ↦ d ^ p r) j.1 = d ^ m :=
      fun j ↦ ih j.1 j.2
    choose e he using hch
    refine ⟨p (k + 2) + ∑ j : Fin k, e j * Nat.choose (k + 2) (j.1 + 1), ?_⟩
    rw [whiteheadPiExp, pow_add]
    congr 1
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [he j, pow_mul]

private theorem exists_pow_eq_whiteheadKerCoker_of_pow (d : ℕ) (p : ℕ → ℕ) (k : ℕ) :
    (∃ m : ℕ, whiteheadKerExp (fun r ↦ d ^ p r) k = d ^ m) ∧
    (∃ m : ℕ, whiteheadCokerExp (fun r ↦ d ^ p r) k = d ^ m) := by
  choose e he using exists_pow_eq_whiteheadPiExp_of_pow d p
  refine ⟨⟨∑ j ∈ Finset.range k, e j * Nat.choose (k + 2) (j + 1), by
      rw [whiteheadKerExp, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [he j, pow_mul]⟩,
    ⟨∑ j ∈ Finset.range k, e j * Nat.choose (k + 1) (j + 1), by
      rw [whiteheadCokerExp, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [he j, pow_mul]⟩⟩

/-- **Serre Mod-`isKilledBySomePower d` Hurewicz Theorem**: if `X : TopCat.{0}` is simply
connected and `H_r(X; ℤ)` lies in `AddCommGrpCat.isKilledBySomePower d` for `2 ≤ r ≤ k + 1`, then
both `ker(h_{k + 2})` and `coker(h_{k + 2})` lie in `AddCommGrpCat.isKilledBySomePower d`; if
moreover `H_{k + 2}(X; ℤ)` lies in `isKilledBySomePower d`, then so does `π_{k + 2}(X, x)`
(`\label{thm:ph-whb-serre-class}`). -/
theorem serre_hurewicz_isKilledBySomePower (X : TopCat.{0}) [PathConnectedSpace X]
    (x : X) (hπ1 : Subsingleton (π_ 1 X x)) (d k : ℕ)
    (hH : ∀ r, 2 ≤ r → r ≤ k + 1 →
      AddCommGrpCat.isKilledBySomePower d (AddCommGrpCat.of
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj X))) :
    AddCommGrpCat.isKilledBySomePower d
        (AddCommGrpCat.of (HomotopyGroup.hurewiczIntHom X x (k + 1)).ker) ∧
      AddCommGrpCat.isKilledBySomePower d (AddCommGrpCat.of
        ((↥(((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj (ModuleCat.of ℤ ℤ)).obj X)) ⧸
          (HomotopyGroup.hurewiczIntHom X x (k + 1)).range)) ∧
      (AddCommGrpCat.isKilledBySomePower d (AddCommGrpCat.of
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj (ModuleCat.of ℤ ℤ)).obj X)) →
        AddCommGrpCat.isKilledBySomePower d (AddCommGrpCat.of (Additive (π_ (k + 2) X x)))) := by
  classical
  let p : ℕ → ℕ := fun r ↦
    if hr : 2 ≤ r ∧ r ≤ k + 1 then
      ((AddCommGrpCat.prop_isKilledBySomePower_iff d _).mp (hH r hr.1 hr.2)).choose
    else 0
  have hh : ∀ r, 2 ≤ r → r ≤ k + 1 →
      ∀ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj X,
        (d ^ p r) • c = 0 := fun r hr1 hr2 c ↦ by
    have hr : 2 ≤ r ∧ r ≤ k + 1 := ⟨hr1, hr2⟩
    have hspec := ((AddCommGrpCat.prop_isKilledBySomePower_iff d _).mp (hH r hr1 hr2)).choose_spec
    simp only [p, hr, and_self, ↓reduceDIte]
    rw [← natCast_zsmul, Nat.cast_pow]
    exact hspec c
  obtain ⟨hker, hcok⟩ := hurewiczIntHom_ker_and_coker_nsmul_eq_zero_of_homology_exp X x hπ1
    (fun r ↦ d ^ p r) k hh
  obtain ⟨⟨mK, hmK⟩, ⟨mC, hmC⟩⟩ := exists_pow_eq_whiteheadKerCoker_of_pow d p k
  refine ⟨(AddCommGrpCat.prop_isKilledBySomePower_iff d _).mpr ⟨mK, fun z ↦ Subtype.ext ?_⟩,
    (AddCommGrpCat.prop_isKilledBySomePower_iff d _).mpr ⟨mC, fun q ↦ ?_⟩, fun hHk2 ↦ ?_⟩
  · change ((d : ℤ) ^ mK) • z.1 = 0
    rw [← Nat.cast_pow, natCast_zsmul, ← hmK]
    exact hker z.1 z.2
  · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    obtain ⟨a, ha⟩ := hcok y
    rw [← Nat.cast_pow, natCast_zsmul, ← hmC, ← map_nsmul, ← ha, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff]
    exact ⟨a, rfl⟩
  · obtain ⟨m2, hm2⟩ := (AddCommGrpCat.prop_isKilledBySomePower_iff d _).mp hHk2
    refine (AddCommGrpCat.prop_isKilledBySomePower_iff d _).mpr ⟨mK + m2, fun a ↦ ?_⟩
    rw [pow_add, mul_smul, ← Nat.cast_pow, natCast_zsmul, ← hmK]
    have hzero : HomotopyGroup.hurewiczIntHom X x (k + 1) (((d : ℤ) ^ m2) • a) = 0 := by
      rw [map_zsmul]
      exact hm2 _
    exact hker _ hzero

/-- **Serre Torsion Hurewicz Theorem for Finite-Homology Spaces**: if `X : TopCat.{0}` is simply
connected and `H_r(X; ℤ)` is finite for `2 ≤ r ≤ k + 1`, then `ker(h_{k + 2})` and
`coker(h_{k + 2})` lie in `AddCommGrpCat.isTorsion`; if moreover `H_{k + 2}(X; ℤ)` is finite, then
`Additive (π_{k + 2}(X, x))` lies in `AddCommGrpCat.isTorsion`
(`\label{thm:ph-whb-serre-class}`). -/
theorem serre_hurewicz_isTorsion_of_finite_homology (X : TopCat.{0}) [PathConnectedSpace X]
    (x : X) (hπ1 : Subsingleton (π_ 1 X x)) (k : ℕ)
    (hFin : ∀ r, 2 ≤ r → r ≤ k + 1 →
      Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj X)) :
    AddCommGrpCat.isTorsion
        (AddCommGrpCat.of (HomotopyGroup.hurewiczIntHom X x (k + 1)).ker) ∧
      AddCommGrpCat.isTorsion (AddCommGrpCat.of
        ((↥(((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj (ModuleCat.of ℤ ℤ)).obj X)) ⧸
          (HomotopyGroup.hurewiczIntHom X x (k + 1)).range)) ∧
      (Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj (ModuleCat.of ℤ ℤ)).obj X) →
        AddCommGrpCat.isTorsion (AddCommGrpCat.of (Additive (π_ (k + 2) X x)))) := by
  let h : ℕ → ℕ := fun r ↦
    Nat.card (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj X)
  have hh1 : ∀ r, 2 ≤ r → r ≤ k + 1 → 1 ≤ h r := fun r hr1 hr2 ↦
    @Nat.card_pos _ ⟨0⟩ (hFin r hr1 hr2)
  have hh : ∀ r, 2 ≤ r → r ≤ k + 1 →
      ∀ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj X,
        h r • c = 0 := fun r hr1 hr2 c ↦ by
    have _ := hFin r hr1 hr2
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard c)
  obtain ⟨hker, hcok⟩ := hurewiczIntHom_ker_and_coker_nsmul_eq_zero_of_homology_exp X x hπ1 h k hh
  refine ⟨(AddCommGrpCat.prop_isTorsion_iff _).mpr fun z ↦ isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨whiteheadKerExp h k, one_le_whiteheadKerExp h k hh1, Subtype.ext (hker z.1 z.2)⟩,
    (AddCommGrpCat.prop_isTorsion_iff _).mpr fun q ↦ ?_,
    fun hFin2 ↦ (AddCommGrpCat.prop_isTorsion_iff _).mpr fun a ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    obtain ⟨a, ha⟩ := hcok y
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨whiteheadCokerExp h k,
      one_le_whiteheadCokerExp h k hh1, ?_⟩
    rw [← map_nsmul, ← ha, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact ⟨a, rfl⟩
  · have _ := hFin2
    have hpos : 0 < whiteheadPiExp h k := one_le_whiteheadPiExp h k fun r hr1 hr2 ↦
      (lt_or_eq_of_le hr2).elim (fun hlt ↦ hh1 r hr1 (by omega)) (fun hEq ↦ hEq ▸ Nat.card_pos)
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨whiteheadPiExp h k, hpos,
      nsmul_homotopyGroup_eq_zero_of_homology_exp X x hπ1 h k (fun r hr1 hr2 c ↦ ?_) a⟩
    rcases lt_or_eq_of_le hr2 with hlt | rfl
    · exact hh r hr1 (by omega) c
    · exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard c)

/-- **Coprime Prime-Power Torsion Injectivity**: if `M : ℕ` annihilates `ker(hur)` for an additive
homomorphism `hur : A →+ H`, then every finite-order element `a : A` whose additive order is
coprime to `M` satisfies `hur a = 0 → a = 0` (`\label{thm:ph-whb-coprime}`). -/
theorem eq_zero_of_map_eq_zero_of_coprime_addOrderOf {A H : Type*} [AddCommGroup A]
    [AddCommGroup H] (hur : A →+ H) {M : ℕ} (hM : ∀ a : A, hur a = 0 → M • a = 0)
    {a : A} (_hfin : IsOfFinAddOrder a) (hcop : Nat.Coprime (addOrderOf a) M)
    (ha : hur a = 0) : a = 0 := by
  have hdvd : addOrderOf a ∣ M := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hM a ha)
  have h1 : addOrderOf a = 1 := Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd dvd_rfl hdvd)
  have h0 : addOrderOf a • a = 0 := addOrderOf_nsmul_eq_zero a
  rw [h1, one_smul] at h0
  exact h0

/-- **Hurewicz Coprime Torsion Injectivity**: for any simply-connected space `X : TopCat.{0}` whose
low-degree homology `H_r(X; ℤ)` (`2 ≤ r ≤ k + 1`) is annihilated by `h r`, the integral Hurewicz
homomorphism `h_{k + 2}` is injective on all finite-order classes in `π_{k + 2}(X, x)` of order
coprime to `whiteheadKerExp h k` (`\label{thm:ph-whb-coprime}`). -/
theorem injective_on_coprime_torsion_hurewiczIntHom (X : TopCat.{0}) [PathConnectedSpace X]
    (x : X) (hπ1 : Subsingleton (π_ 1 X x)) (h : ℕ → ℕ) (k : ℕ)
    (hh : ∀ r, 2 ≤ r → r ≤ k + 1 →
      ∀ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj X,
        h r • c = 0)
    {a : Additive (π_ (k + 2) X x)} (hfin : IsOfFinAddOrder a)
    (hcop : Nat.Coprime (addOrderOf a) (whiteheadKerExp h k))
    (ha : HomotopyGroup.hurewiczIntHom X x (k + 1) a = 0) : a = 0 :=
  eq_zero_of_map_eq_zero_of_coprime_addOrderOf _
    (hurewiczIntHom_ker_and_coker_nsmul_eq_zero_of_homology_exp X x hπ1 h k hh).1 hfin hcop ha

/-! ### 3. Finite-Torsion Cardinality Bounds and Direct Plus-Space Receiver -/

/-- The torsion subgroup of an additive commutative group, consisting of all elements of finite
additive order (`\label{def:ph-whb-torsion}`). -/
@[expose] def torsionSubgroup (G : Type*) [AddCommGroup G] : AddSubgroup G where
  carrier := {x : G | IsOfFinAddOrder x}
  zero_mem' := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, smul_zero 1⟩
  add_mem' := fun hx hy ↦ hx.add hy
  neg_mem' := fun hx ↦ hx.neg

/-- Membership criterion for `torsionSubgroup G` (`\label{def:ph-whb-torsion}`). -/
@[simp]
theorem mem_torsionSubgroup_iff {G : Type*} [AddCommGroup G] {x : G} :
    x ∈ torsionSubgroup G ↔ IsOfFinAddOrder x :=
  Iff.rfl

private theorem finite_and_card_of_ker_and_target {A H : Type*} [AddCommGroup A] [AddCommGroup H]
    (f : A →+ H) {T B : ℕ} (hFinK : Finite f.ker) (hCardK : Nat.card f.ker ≤ B)
    (hFinH : Finite H) (hCardH : Nat.card H ≤ T) :
    Finite A ∧ Nat.card A ≤ T * B := by
  have _ : Finite f.ker := hFinK
  have _ : Finite H := hFinH
  have _ : Finite f.range := Subtype.finite
  have hCardRng : Nat.card f.range ≤ T :=
    (Nat.card_le_card_of_injective f.range.subtype f.range.subtype_injective).trans hCardH
  let eQ : (A ⧸ f.ker) ≃+ f.range := QuotientAddGroup.quotientKerEquivRange f
  have _ : Finite (A ⧸ f.ker) := Finite.of_equiv _ eQ.toEquiv.symm
  let eP : A ≃ (A ⧸ f.ker) × f.ker := AddSubgroup.addGroupEquivQuotientProdAddSubgroup
  refine ⟨Finite.of_equiv _ eP.symm, ?_⟩
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker, Nat.card_congr eQ.toEquiv]
  exact Nat.mul_le_mul hCardRng hCardK

/-- **Hurewicz Torsion-Cardinality Transfer**: for any additive homomorphism `hur : A →+ H`, if
`ker(hur)` is finite of cardinality `≤ B` and `torsionSubgroup H` is finite of cardinality `≤ T`,
then:
1. `torsionSubgroup A` is finite of cardinality `≤ T * B`;
2. if moreover `H` is finite of cardinality `≤ T`, then `A` itself is finite of cardinality
   `≤ T * B` (`\label{thm:ph-whb-card-transfer}`). -/
theorem finite_and_card_torsion_le_of_ker_card {A H : Type*} [AddCommGroup A] [AddCommGroup H]
    (hur : A →+ H) {T B : ℕ}
    (hFinKer : Finite hur.ker) (hCardKer : Nat.card hur.ker ≤ B)
    (hFinTorH : Finite (torsionSubgroup H)) (hCardTorH : Nat.card (torsionSubgroup H) ≤ T) :
    (Finite (torsionSubgroup A) ∧ Nat.card (torsionSubgroup A) ≤ T * B) ∧
      (∀ _ : Finite H, Nat.card H ≤ T → Finite A ∧ Nat.card A ≤ T * B) := by
  have _ : Finite hur.ker := hFinKer
  let res : torsionSubgroup A →+ torsionSubgroup H :=
    { toFun := fun a ↦ ⟨hur a.1, by
        obtain ⟨m, hm, hma⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp a.2
        exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, by rw [← map_nsmul, hma, map_zero]⟩⟩
      map_zero' := Subtype.ext (map_zero hur)
      map_add' := fun a b ↦ Subtype.ext (map_add hur a.1 b.1) }
  let ιKer : res.ker → hur.ker := fun z ↦ ⟨z.1.1, congrArg Subtype.val z.2⟩
  have hιKer : Function.Injective ιKer := fun _ _ hab ↦
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : hur.ker → A) hab))
  exact ⟨finite_and_card_of_ker_and_target res (Finite.of_injective ιKer hιKer)
      ((Nat.card_le_card_of_injective ιKer hιKer).trans hCardKer) hFinTorH hCardTorH,
    fun hFinH hCardH ↦ finite_and_card_of_ker_and_target hur hFinKer hCardKer hFinH hCardH⟩

/-- **Unconditional Degree-3 Finite-Type CW Hurewicz Cardinality Bound**: for any simply-connected
Hausdorff CW complex `X : TopCat.{0}` with finitely many `m`-cells (`m ≤ 3`) and finite
`H_2(X; ℤ)`, with NO finite-generation assumption on `π_3(X, x)`:
1. `ker(h_3)` and `coker(h_3)` are finite with explicit cardinality bounds in terms of cell counts
   and `T q = Nat.card H_q(K(π_2(X, x), 1); ℤ)`;
2. if `torsionSubgroup H_3(X; ℤ)` is finite of cardinality `≤ T₃`, then `π_3(X, x)_{tor}` is
   finite of cardinality `≤ T₃ * ∏ q ∈ Icc 1 3, T q ^ |cell_{3 - q}(X)|`
   (`\label{thm:ph-whb-cw-pi3}`). -/
theorem finite_and_card_pi3_torsion_le_of_cw (X : TopCat.{0}) [T2Space X] [PathConnectedSpace X]
    [Topology.CWComplex (univ : Set X)] (x : X) (hπ1 : Subsingleton (π_ 1 X x))
    (hcellFin : ∀ m ≤ 3, Finite (Topology.RelCWComplex.cell (univ : Set X) m))
    (hFinH2 : Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj X)) :
    let T : ℕ → ℕ := fun q ↦
      Nat.card (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (TauCeti.classifyingSpace (π_ 2 X x))))
    (Finite (HomotopyGroup.hurewiczIntHom X x 2).ker ∧
      Nat.card (HomotopyGroup.hurewiczIntHom X x 2).ker ≤
        ∏ q ∈ Finset.Icc 1 3,
          (T q) ^ Nat.card (Topology.RelCWComplex.cell (univ : Set X) (3 - q))) ∧
    (Finite ((↥(((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (ModuleCat.of ℤ ℤ)).obj X)) ⧸
        (HomotopyGroup.hurewiczIntHom X x 2).range) ∧
      Nat.card ((↥(((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (ModuleCat.of ℤ ℤ)).obj X)) ⧸
        (HomotopyGroup.hurewiczIntHom X x 2).range) ≤
        ∏ q ∈ Finset.Icc 1 2,
          (T q) ^ Nat.card (Topology.RelCWComplex.cell (univ : Set X) (2 - q))) ∧
    (∀ {T₃ : ℕ},
      Finite (torsionSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj
        (ModuleCat.of ℤ ℤ)).obj X)) →
      Nat.card (torsionSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj
        (ModuleCat.of ℤ ℤ)).obj X)) ≤ T₃ →
      Finite (torsionSubgroup (Additive (π_ 3 X x))) ∧
        Nat.card (torsionSubgroup (Additive (π_ 3 X x))) ≤
          T₃ * ∏ q ∈ Finset.Icc 1 3,
            (T q) ^ Nat.card (Topology.RelCWComplex.cell (univ : Set X) (3 - q))) := by
  intro T
  have hXlow : ∀ k < 2, Subsingleton (π_ k X x) := fun k hk ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · exact (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).1 inferInstance
    · obtain rfl : k = 1 := by omega
      exact hπ1
  let eH2 := HomotopyGroup.hurewiczAddEquiv (X := X) (x := x) (n := 0) hXlow
  have hFinPi2 : Finite (Additive (π_ 2 X x)) := @Finite.of_equiv _ _ hFinH2 eH2.toEquiv.symm
  let p := TauCeti.nConnectedCoverProj 2 X x
  let N := TauCeti.nConnectedCover 2 X x
  let n₀ := TauCeti.nConnectedCoverBasepoint 2 X x
  have hp : TauCeti.TopCat.serreFibrations p := TauCeti.serreFibrations_nConnectedCoverProj 2 X x
  have hXlow' : ∀ k, k ≠ 0 → k < 0 + 2 → Subsingleton (π_ k X x) := fun k _ hk ↦ hXlow k hk
  have hconn : ∀ b : X, PathConnectedSpace (p.fiber b) := fun b ↦
    (TauCeti.isEilenbergMacLaneSpace_fiber_nConnectedCoverProj X x 0
      hXlow' b).choose_spec.pathConnectedSpace
  have hfibFin : ∀ (b : X) (q : ℕ), 1 ≤ q → q ≤ 3 →
      Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
        (p.fiber b)) ∧
      Nat.card (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
        (p.fiber b)) ≤ T q := fun b q hq1 _ ↦ by
    obtain ⟨y, hy⟩ := TauCeti.isEilenbergMacLaneSpace_fiber_nConnectedCoverProj X x 0 hXlow' b
    have hFinBG := @finite_emSpace_one_singularHomology_of_finite (Additive (π_ 2 X x)) _ hFinPi2
      (p.fiber b) _ y (hy.of_mulEquiv (MulEquiv.multiplicativeAdditive (π_ 2 X x)).symm) q hq1
    have h1 : TauCeti.IsEilenbergMacLaneSpaceOne (π_ 2 X x) (p.fiber b) y :=
      TauCeti.isEilenbergMacLaneSpace_one_iff.mp hy
    obtain ⟨f, hf⟩ := h1.exists_isWeakHomotopyEquivalence_classifyingSpace
    let eIso := (@asIso _ _ _ _ (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f))
      (hf.isIso_singularHomologyMap (ModuleCat.of ℤ ℤ) q)).toLinearEquiv
    exact ⟨hFinBG, (Nat.card_congr eIso.toEquiv.symm).le⟩
  obtain ⟨⟨hFinK, hCardK⟩, ⟨hFinC, hCardC⟩⟩ :=
    serreFibration_cw_ker_and_coker_finite_card_le hp hconn 3 hcellFin T hfibFin
  let eH3 := HomotopyGroup.hurewiczAddEquiv (X := N) (x := n₀) (n := 1) fun k hk ↦
    TauCeti.subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace 2 X x n₀ (by omega)
  let eπ3 := (TauCeti.nConnectedCoverHomotopyGroupMulEquiv 2 X x 3 (by omega)).toAdditive
  let eComp := eπ3.symm.trans eH3
  have hfac : ∀ a : Additive (π_ 3 X x),
      HomotopyGroup.hurewiczIntHom X x 2 a =
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (ModuleCat.of ℤ ℤ)).map p).hom
          (eComp a) := fun a ↦ by
    let c : π_ 3 N n₀ :=
      (TauCeti.nConnectedCoverHomotopyGroupMulEquiv 2 X x 3 (by omega)).symm a.toMul
    have ha : a = Additive.ofMul (HomotopyGroup.map p.hom
        (TauCeti.nConnectedCoverProj_nConnectedCoverBasepoint 2 X x) c) := by
      rw [← TauCeti.nConnectedCoverHomotopyGroupMulEquiv_apply 2 X x 3 (by omega) c]
      exact (congrArg Additive.ofMul
        ((TauCeti.nConnectedCoverHomotopyGroupMulEquiv 2 X x 3 (by omega)).apply_symm_apply
          a.toMul)).symm
    have hnat := HomotopyGroup.hurewiczIntHom_map p.hom
      (TauCeti.nConnectedCoverProj_nConnectedCoverBasepoint 2 X x) (n := 2) c
    have heq : eComp a = HomotopyGroup.hurewiczIntHom N n₀ 2 (Additive.ofMul c) :=
      HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom _ (Additive.ofMul c)
    rw [heq]
    conv_lhs => rw [ha]
    exact hnat
  let pHom := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (ModuleCat.of ℤ ℤ)).map
    p).hom.toAddMonoidHom
  let eKer : (HomotopyGroup.hurewiczIntHom X x 2).ker ≃ pHom.ker :=
    { toFun := fun z ↦ ⟨eComp z.1, (hfac z.1).symm.trans z.2⟩
      invFun := fun z ↦ ⟨eComp.symm z.1, by
        rw [AddMonoidHom.mem_ker, hfac, eComp.apply_symm_apply]
        exact z.2⟩
      left_inv := fun z ↦ Subtype.ext (eComp.symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext (eComp.apply_symm_apply z.1) }
  have hRngEq : (HomotopyGroup.hurewiczIntHom X x 2).range = pHom.range := by
    ext y
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨eComp a, (hfac a).symm.trans ha⟩,
      fun ⟨z, hz⟩ ↦ ⟨eComp.symm z, by
        rw [hfac, eComp.apply_symm_apply]
        exact hz⟩⟩
  have hFinK' := @Finite.of_equiv _ _ hFinK eKer.symm
  have hCardK' : Nat.card (HomotopyGroup.hurewiczIntHom X x 2).ker ≤
      ∏ q ∈ Finset.Icc 1 3,
        (T q) ^ Nat.card (Topology.RelCWComplex.cell (univ : Set X) (3 - q)) :=
    (Nat.card_congr eKer).le.trans hCardK
  refine ⟨⟨hFinK', hCardK'⟩, ⟨hRngEq.symm ▸ hFinC, hRngEq.symm ▸ hCardC⟩, fun hFin3 hCard3 ↦
    (finite_and_card_torsion_le_of_ker_card (HomotopyGroup.hurewiczIntHom X x 2)
      hFinK' hCardK' hFin3 hCard3).1⟩

/-- Any abelian group annihilated by `M ≥ 1` and generated as an `AddSubgroup` by at most `g`
elements is finite of cardinality at most `M ^ g` (`\label{prop:ph-whb-fg-exp}`). -/
theorem finite_and_card_le_pow_of_nsmul_eq_zero {K : Type*} [AddCommGroup K] {M g : ℕ}
    (hM : 1 ≤ M) (hKill : ∀ z : K, M • z = 0)
    (hGen : ∃ S : Finset K, S.card ≤ g ∧ AddSubgroup.closure (S : Set K) = ⊤) :
    Finite K ∧ Nat.card K ≤ M ^ g := by
  classical
  obtain ⟨S, hScard, hSclo⟩ := hGen
  let π : (S → Fin M) → K := fun c ↦ ∑ s : S, (c s : ℕ) • (s : K)
  have hπ_surj : Function.Surjective π := fun x ↦ by
    have hx : x ∈ AddSubgroup.closure (S : Set K) := hSclo ▸ AddSubgroup.mem_top x
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      rcases eq_or_lt_of_le hM with rfl | hM2
      · exact ⟨fun _ ↦ ⟨0, Nat.one_pos⟩, by simp [π, show y = 0 by simpa using hKill y]⟩
      · refine ⟨fun s ↦ if s.1 = y then ⟨1, hM2⟩ else ⟨0, by omega⟩, ?_⟩
        dsimp only [π]
        rw [Finset.sum_eq_single (⟨y, hy⟩ : S)]
        · simp
        · intro s _ hsne
          simp [show s.1 ≠ y from fun h ↦ hsne (Subtype.ext h)]
        · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
    | zero => exact ⟨fun _ ↦ ⟨0, hM⟩, by simp [π]⟩
    | add a b _ _ ha hb =>
      obtain ⟨ca, rfl⟩ := ha
      obtain ⟨cb, rfl⟩ := hb
      refine ⟨fun s ↦ ⟨((ca s : ℕ) + (cb s : ℕ)) % M, Nat.mod_lt _ hM⟩, ?_⟩
      dsimp only [π]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← add_nsmul]
      conv_rhs => rw [← Nat.div_add_mod ((ca s : ℕ) + (cb s : ℕ)) M]
      rw [add_nsmul, mul_comm, mul_nsmul', hKill s.1, smul_zero, zero_add]
    | neg a _ ha =>
      obtain ⟨ca, rfl⟩ := ha
      refine ⟨fun s ↦ ⟨(M - (ca s : ℕ)) % M, Nat.mod_lt _ hM⟩, ?_⟩
      dsimp only [π]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ eq_neg_of_add_eq_zero_left ?_
      rw [← add_nsmul]
      have hlt : (ca s : ℕ) < M := (ca s).2
      have hdiv := Nat.div_add_mod (M - (ca s : ℕ)) M
      have hsum : ((M - (ca s : ℕ)) % M + (ca s : ℕ)) + M * ((M - (ca s : ℕ)) / M) = M := by omega
      have h0 : (((M - (ca s : ℕ)) % M + (ca s : ℕ)) + M * ((M - (ca s : ℕ)) / M)) • (s : K) =
          0 := by rw [hsum, hKill s.1]
      rwa [add_nsmul, mul_comm, mul_nsmul', hKill s.1, smul_zero, add_zero] at h0
  refine ⟨Finite.of_surjective π hπ_surj, (Nat.card_le_card_of_surjective π hπ_surj).trans ?_⟩
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact Nat.pow_le_pow_right hM hScard

/-- **General Degree-`(k + 2)` Torsion Cardinality Bound from Low-Degree Homology Exponents**:
for any simply-connected space `X : TopCat.{0}`, if `h r` (`1 ≤ h r`) annihilates `H_r(X; ℤ)` for
`2 ≤ r ≤ k + 1`, `ker(h_{k + 2})` is generated by at most `g` elements, and `H_{k + 2}(X; ℤ)_{tor}`
is finite of cardinality `≤ T`, then:
1. `ker(h_{k + 2})` is finite of cardinality `≤ (whiteheadKerExp h k) ^ g`;
2. `π_{k + 2}(X, x)_{tor}` is finite of cardinality `≤ T * (whiteheadKerExp h k) ^ g`;
3. if `H_{k + 2}(X; ℤ)` is finite of cardinality `≤ T`, then `π_{k + 2}(X, x)` itself is finite of
   cardinality `≤ T * (whiteheadKerExp h k) ^ g` (`\label{thm:ph-whb-gen-card}`). -/
theorem finite_and_card_pi_torsion_le_of_homology_exp (X : TopCat.{0}) [PathConnectedSpace X]
    (x : X) (hπ1 : Subsingleton (π_ 1 X x)) (h : ℕ → ℕ) (k g T : ℕ)
    (hh1 : ∀ r, 2 ≤ r → r ≤ k + 1 → 1 ≤ h r)
    (hh : ∀ r, 2 ≤ r → r ≤ k + 1 →
      ∀ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj X,
        h r • c = 0)
    (hGen : ∃ S : Finset (HomotopyGroup.hurewiczIntHom X x (k + 1)).ker,
      S.card ≤ g ∧ AddSubgroup.closure (S : Set (HomotopyGroup.hurewiczIntHom X x (k + 1)).ker) = ⊤)
    (hFinTor : Finite (torsionSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj
      (ModuleCat.of ℤ ℤ)).obj X)))
    (hCardTor : Nat.card (torsionSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj
      (ModuleCat.of ℤ ℤ)).obj X)) ≤ T) :
    (Finite (HomotopyGroup.hurewiczIntHom X x (k + 1)).ker ∧
      Nat.card (HomotopyGroup.hurewiczIntHom X x (k + 1)).ker ≤ (whiteheadKerExp h k) ^ g) ∧
    (Finite (torsionSubgroup (Additive (π_ (k + 2) X x))) ∧
      Nat.card (torsionSubgroup (Additive (π_ (k + 2) X x))) ≤ T * (whiteheadKerExp h k) ^ g) ∧
    (∀ _ : Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj
        (ModuleCat.of ℤ ℤ)).obj X),
      Nat.card (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj
        (ModuleCat.of ℤ ℤ)).obj X) ≤ T →
      Finite (Additive (π_ (k + 2) X x)) ∧
        Nat.card (Additive (π_ (k + 2) X x)) ≤ T * (whiteheadKerExp h k) ^ g) := by
  have hKill : ∀ z : (HomotopyGroup.hurewiczIntHom X x (k + 1)).ker,
      whiteheadKerExp h k • z = 0 := fun z ↦
    Subtype.ext ((hurewiczIntHom_ker_and_coker_nsmul_eq_zero_of_homology_exp X x hπ1 h k hh).1
      z.1 z.2)
  obtain ⟨hFinK, hCardK⟩ := finite_and_card_le_pow_of_nsmul_eq_zero
    (one_le_whiteheadKerExp h k hh1) hKill hGen
  obtain ⟨hTor, hFull⟩ := finite_and_card_torsion_le_of_ker_card
    (HomotopyGroup.hurewiczIntHom X x (k + 1)) hFinK hCardK hFinTor hCardTor
  exact ⟨⟨hFinK, hCardK⟩, hTor, hFull⟩

/-- The `m`-torsion or modulo-`m` quotient subquotient predicate on abelian groups: `Q` is a
subquotient of either `{z : G // m • z = 0}` or `G ⧸ (m • ⊤)` (`\label{def:ph-whb-subquot}`). -/
@[expose] def IsTorsionOrModQuotSubquotient (Q G : Type) [AddCommGroup Q] [AddCommGroup G]
    (m : ℕ) : Prop :=
  (∃ (H : AddSubgroup G) (π : H →+ Q), (∀ z : H, m • (z : G) = 0) ∧ Function.Surjective π) ∨
    (∃ (H : AddSubgroup (G ⧸ (AddMonoidHom.range (nsmulAddMonoidHom m (α := G)))))
      (π : H →+ Q), Function.Surjective π)

private theorem exists_torsion_prod_free_split (G : Type) [AddCommGroup G] (hFG : AddGroup.FG G) :
    ∃ r : ℕ, Nonempty (G ≃+ torsionSubgroup G × (Fin r → ℤ)) := by
  have _ : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr hFG
  let T : Submodule ℤ G := Submodule.torsion ℤ G
  have hmemT : ∀ x : G, x ∈ T ↔ x ∈ torsionSubgroup G := fun x ↦ by
    rw [Submodule.mem_torsion_iff, mem_torsionSubgroup_iff, isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨fun ⟨⟨a, ha⟩, hax⟩ ↦
        ⟨a.natAbs, Int.natAbs_pos.mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha), ?_⟩,
      fun ⟨n, hn, hnx⟩ ↦ ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne')⟩,
        natCast_zsmul x n ▸ hnx⟩⟩
    rcases Int.natAbs_eq a with h | h
    · exact natCast_zsmul x a.natAbs ▸ (h ▸ (hax : a • x = 0))
    · have hneg : (-(a.natAbs : ℤ)) • x = 0 := h ▸ (hax : a • x = 0)
      rw [neg_smul, neg_eq_zero] at hneg
      exact natCast_zsmul x a.natAbs ▸ hneg
  obtain ⟨r, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := G ⧸ T)
  let π : G →ₗ[ℤ] (Fin r → ℤ) := b.equivFun.toLinearMap.comp T.mkQ
  have hπ_surj : Function.Surjective π := b.equivFun.surjective.comp (Submodule.mkQ_surjective T)
  have hπ_ker : ∀ x : G, π x = 0 ↔ x ∈ torsionSubgroup G := fun x ↦ by
    change b.equivFun (T.mkQ x) = 0 ↔ x ∈ torsionSubgroup G
    rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hmemT x
  let v : Fin r → G := fun i ↦ Classical.choose (hπ_surj (Pi.single i 1))
  have hv : ∀ i : Fin r, π (v i) = Pi.single i 1 := fun i ↦
    Classical.choose_spec (hπ_surj (Pi.single i 1))
  let σ : (Fin r → ℤ) →+ G :=
    { toFun := fun f ↦ ∑ i : Fin r, f i • v i
      map_zero' := by simp
      map_add' := fun f g ↦ by simp [add_smul, Finset.sum_add_distrib] }
  have hπσ : ∀ f : Fin r → ℤ, π (σ f) = f := fun f ↦ funext fun j ↦ by
    simp [σ, map_sum, hv, Pi.single_apply]
  refine ⟨r, ⟨{
    toFun := fun x ↦ (⟨x - σ (π x), (hπ_ker _).mp (by rw [map_sub, hπσ, sub_self])⟩, π x)
    invFun := fun p ↦ p.1.1 + σ p.2
    left_inv := fun x ↦ sub_add_cancel x (σ (π x))
    right_inv := fun p ↦ by
      have hp2 : π (p.1.1 + σ p.2) = p.2 := by
        rw [map_add, (hπ_ker p.1.1).mpr p.1.2, zero_add, hπσ]
      exact Prod.ext (Subtype.ext (by simp [hp2])) hp2
    map_add' := fun x y ↦ Prod.ext (Subtype.ext (by
      change (x + y) - σ (π (x + y)) = (x - σ (π x)) + (y - σ (π y))
      rw [map_add, map_add]
      abel)) (map_add π x y) }⟩⟩

private theorem le_finrank_rat_of_split {G : Type} [AddCommGroup G] [Module ℤ G] {r : ℕ}
    (hFG : AddGroup.FG G) (e : G ≃+ torsionSubgroup G × (Fin r → ℤ)) :
    r ≤ Module.finrank ℚ (ℚ ⊗[ℤ] G) := by
  classical
  have hMod : (inferInstance : Module ℤ G) = AddCommGroup.toIntModule G := Subsingleton.elim _ _
  have hFinQ : Module.Finite ℚ (ℚ ⊗[ℤ] G) := by
    obtain ⟨S, hS⟩ := hFG
    refine ⟨⟨S.image fun s ↦ (1 : ℚ) ⊗ₜ[ℤ] s, eq_top_iff.mpr fun z _ ↦ ?_⟩⟩
    refine TensorProduct.inductionOn z (fun q x ↦ ?_) (fun _ _ ha hb ↦ Submodule.add_mem _ ha hb)
    have hqx : q ⊗ₜ[ℤ] x = q • ((1 : ℚ) ⊗ₜ[ℤ] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hqx]
    clear hqx
    refine Submodule.smul_mem _ q ?_
    have hx : x ∈ AddSubsemigroup.closure (S : Set G) := hS ▸ AddSubsemigroup.mem_top x
    induction hx using AddSubsemigroup.closure_induction with
    | mem y hy => exact Submodule.subset_span (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
    | add _ _ _ _ h₁ h₂ =>
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ h₁ h₂
  have _ : Module.Finite ℚ (ℚ ⊗[ℤ] G) := hFinQ
  let bil : ℚ →ₗ[ℤ] G →ₗ[ℤ] (Fin r → ℚ) :=
    { toFun := fun q ↦
        { toFun := fun x i ↦ q * ((e x).2 i : ℚ)
          map_add' := fun x y ↦ funext fun i ↦ by simp [map_add, mul_add]
          map_smul' := fun c x ↦ funext fun i ↦ by
            have hsmul : @HSMul.hSMul ℤ G G
                (@instHSMul ℤ G (inferInstance : Module ℤ G).toSMul) c x =
                @HSMul.hSMul ℤ G G (@instHSMul ℤ G (AddCommGroup.toIntModule G).toSMul) c x :=
              congrArg (fun m : Module ℤ G ↦ @HSMul.hSMul ℤ G G (@instHSMul ℤ G m.toSMul) c x) hMod
            change q * ((e (@HSMul.hSMul ℤ G G
                (@instHSMul ℤ G (inferInstance : Module ℤ G).toSMul) c x)).2 i : ℚ) =
              (c • (fun j ↦ q * ((e x).2 j : ℚ))) i
            rw [hsmul]
            have hcx : e (@HSMul.hSMul ℤ G G
                (@instHSMul ℤ G (AddCommGroup.toIntModule G).toSMul) c x) = c • e x :=
              map_zsmul e c x
            rw [hcx]
            simp [zsmul_eq_mul]
            ring }
      map_add' := fun q₁ q₂ ↦ LinearMap.ext fun x ↦ funext fun i ↦ by simp [add_mul]
      map_smul' := fun c q ↦ LinearMap.ext fun x ↦ funext fun i ↦ by
        simp [zsmul_eq_mul, mul_assoc] }
  let f₀ : (ℚ ⊗[ℤ] G) →ₗ[ℤ] (Fin r → ℚ) := TensorProduct.lift bil
  let ι : (Fin r → ℚ) →ₗ[ℚ] (ℚ ⊗[ℤ] G) :=
    { toFun := fun v ↦ ∑ i : Fin r, (v i) ⊗ₜ[ℤ] e.symm (0, Pi.single i 1)
      map_add' := fun _ _ ↦ by
        simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
          TensorProduct.smul_tmul', smul_eq_mul] }
  have hright : ∀ v : Fin r → ℚ, f₀ (ι v) = v := fun v ↦ funext fun j ↦ by
    change (f₀ (∑ i : Fin r, (v i) ⊗ₜ[ℤ] e.symm (0, Pi.single i 1))) j = v j
    rw [map_sum, Finset.sum_apply]
    have hterm : ∀ i : Fin r,
        (f₀ ((v i) ⊗ₜ[ℤ] e.symm (0, Pi.single i 1))) j = if i = j then v i else 0 := fun i ↦ by
      change (TensorProduct.lift bil ((v i) ⊗ₜ[ℤ] e.symm (0, Pi.single i 1))) j = _
      rw [TensorProduct.lift.tmul]
      change v i * (((e (e.symm (0, Pi.single i 1))).2 j : ℤ) : ℚ) = _
      rw [e.apply_symm_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    simp [hterm]
  simpa only [Module.finrank_fin_fun] using
    LinearMap.finrank_le_finrank_of_injective (Function.LeftInverse.injective hright)

private theorem finite_and_card_of_subquotient {Q G : Type} [AddCommGroup Q] [AddCommGroup G]
    [Module ℤ G] {T R m : ℕ} (hFG : AddGroup.FG G) (hm : 1 ≤ m)
    (hFinTor : Finite (torsionSubgroup G)) (hCardTor : Nat.card (torsionSubgroup G) ≤ T)
    (hRank : Module.finrank ℚ (ℚ ⊗[ℤ] G) ≤ R) (hSub : IsTorsionOrModQuotSubquotient Q G m) :
    Finite Q ∧ Nat.card Q ≤ T * m ^ R := by
  have _ : Finite (torsionSubgroup G) := hFinTor
  obtain ⟨r, ⟨e⟩⟩ := exists_torsion_prod_free_split G hFG
  have hr : r ≤ R := (le_finrank_rat_of_split hFG e).trans hRank
  rcases hSub with ⟨H, π, hHzero, hSurj⟩ | ⟨H, π, hSurj⟩
  · let emb : H → torsionSubgroup G := fun z ↦
      ⟨z.1, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, hHzero z⟩⟩
    have hemb : Function.Injective emb := fun a b hab ↦ Subtype.ext (Subtype.mk.inj hab)
    have _ : Finite H := Finite.of_injective emb hemb
    exact ⟨Finite.of_surjective π hSurj,
      (Nat.card_le_card_of_surjective π hSurj).trans
        ((Nat.card_le_card_of_injective emb hemb).trans
          (hCardTor.trans (Nat.le_mul_of_pos_right T (Nat.one_le_pow R m hm))))⟩
  · let N := AddMonoidHom.range (nsmulAddMonoidHom m (α := G))
    let qMap : torsionSubgroup G × (Fin r → Fin m) → (G ⧸ N) :=
      fun p ↦ QuotientAddGroup.mk' N (e.symm (p.1, fun i ↦ ((p.2 i : ℕ) : ℤ)))
    have hqSurj : Function.Surjective qMap := fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective N q
      have hrem_nn : ∀ i : Fin r, 0 ≤ (e x).2 i % (m : ℤ) := fun i ↦ Int.emod_nonneg _ (by omega)
      let u : Fin r → Fin m := fun i ↦ ⟨((e x).2 i % (m : ℤ)).toNat, by
        have hlt := Int.emod_lt_of_pos ((e x).2 i) (by omega : (0 : ℤ) < m)
        have hnn := hrem_nn i
        omega⟩
      refine ⟨((e x).1, u), symm (sub_eq_zero.mp ?_)⟩
      rw [← map_sub, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      refine ⟨e.symm (0, fun i ↦ (e x).2 i / (m : ℤ)), e.injective ?_⟩
      change e (m • e.symm (0, fun i ↦ (e x).2 i / (m : ℤ))) =
        e (x - e.symm ((e x).1, fun i ↦ ((u i : ℕ) : ℤ)))
      rw [map_nsmul, map_sub, e.apply_symm_apply, e.apply_symm_apply]
      ext
      · simp
      · rename_i i
        have hdiv := Int.emod_add_mul_ediv ((e x).2 i) (m : ℤ)
        have hcoe : (((e x).2 i % (m : ℤ)).toNat : ℤ) = (e x).2 i % (m : ℤ) :=
          Int.toNat_of_nonneg (hrem_nn i)
        change m • ((e x).2 i / (m : ℤ)) = (e x).2 i - (((e x).2 i % (m : ℤ)).toNat : ℤ)
        rw [nsmul_eq_mul, hcoe]
        linarith
    have _ : Finite (G ⧸ N) := Finite.of_surjective qMap hqSurj
    have _ : Finite H := Subtype.finite
    have hCardMod : Nat.card (G ⧸ N) ≤ T * m ^ R :=
      (Nat.card_le_card_of_surjective qMap hqSurj).trans (by
        rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin]
        exact Nat.mul_le_mul hCardTor (Nat.pow_le_pow_right hm hr))
    exact ⟨Finite.of_surjective π hSurj,
      (Nat.card_le_card_of_surjective π hSurj).trans
        ((Nat.card_le_card_of_injective H.subtype H.subtype_injective).trans hCardMod)⟩

/-- **Homology-Filtration Hurewicz Cardinality Bound**: for any space `X : TopCat.{0}` whose
integral homology `H_q(X; ℤ)` (`q ≤ k + 2`) is finitely generated with `|H_q(X; ℤ)_{tor}| ≤ T`
and `dim_ℚ(ℚ ⊗_ℤ H_q(X; ℤ)) ≤ R`, if `ker(h_{k + 2})` admits a length-`L` ascending subgroup
filtration whose subquotients are `IsTorsionOrModQuotSubquotient`s of `H_q(X; ℤ)` (`q ≤ k + 2`)
with exponent `1 ≤ m ≤ M`, then `ker(h_{k + 2})` is finite of cardinality `≤ (T * M ^ R) ^ L`,
`π_{k + 2}(X, x)_{tor}` is finite of cardinality `≤ T * (T * M ^ R) ^ L`, and if
`H_{k + 2}(X; ℤ)` is finite of cardinality `≤ T` then `π_{k + 2}(X, x)` is finite of cardinality
`≤ T * (T * M ^ R) ^ L` (`\label{thm:ph-whb-filt-card}`). -/
theorem finite_and_card_torsion_le_of_homology_filtration (X : TopCat.{0}) (x : X)
    (k L T R M : ℕ)
    (hFG : ∀ q ≤ k + 2, AddGroup.FG (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
      (ModuleCat.of ℤ ℤ)).obj X))
    (hFinTor : ∀ q ≤ k + 2, Finite (torsionSubgroup
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj X)))
    (hCardTor : ∀ q ≤ k + 2, Nat.card (torsionSubgroup
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj X)) ≤ T)
    (hRank : ∀ q ≤ k + 2, Module.finrank ℚ (ℚ ⊗[ℤ]
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj X)) ≤ R)
    (filt : Fin (L + 1) → AddSubgroup (HomotopyGroup.hurewiczIntHom X x (k + 1)).ker)
    (hbot : filt 0 = ⊥) (htop : filt (Fin.last L) = ⊤)
    (hmono : ∀ s : Fin L, filt s.castSucc ≤ filt s.succ)
    (hstep : ∀ s : Fin L, ∃ q m : ℕ, q ≤ k + 2 ∧ 1 ≤ m ∧ m ≤ M ∧
      IsTorsionOrModQuotSubquotient
        (↥(filt s.succ) ⧸ (filt s.castSucc).comap (filt s.succ).subtype)
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj X) m) :
    (Finite (HomotopyGroup.hurewiczIntHom X x (k + 1)).ker ∧
      Nat.card (HomotopyGroup.hurewiczIntHom X x (k + 1)).ker ≤ (T * M ^ R) ^ L) ∧
    (Finite (torsionSubgroup (Additive (π_ (k + 2) X x))) ∧
      Nat.card (torsionSubgroup (Additive (π_ (k + 2) X x))) ≤ T * (T * M ^ R) ^ L) ∧
    (∀ _ : Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj
        (ModuleCat.of ℤ ℤ)).obj X),
      Nat.card (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj
        (ModuleCat.of ℤ ℤ)).obj X) ≤ T →
      Finite (Additive (π_ (k + 2) X x)) ∧
        Nat.card (Additive (π_ (k + 2) X x)) ≤ T * (T * M ^ R) ^ L) := by
  have hrec : ∀ j : ℕ, (hj : j ≤ L) →
      Finite (filt ⟨j, Nat.lt_succ_of_le hj⟩) ∧
        Nat.card (filt ⟨j, Nat.lt_succ_of_le hj⟩) ≤ (T * M ^ R) ^ j := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : filt ⟨0, Nat.succ_pos L⟩ = ⊥ := hbot
      have hsub : Subsingleton (filt ⟨0, Nat.succ_pos L⟩) := ⟨fun a b ↦ Subtype.ext (by
        have ha : a.1 = 0 := AddSubgroup.mem_bot.mp (h0 ▸ a.2)
        have hb : b.1 = 0 := AddSubgroup.mem_bot.mp (h0 ▸ b.2)
        exact ha.trans hb.symm)⟩
      exact ⟨@Finite.of_subsingleton _ hsub, by
        rw [Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨0⟩⟩, pow_zero]⟩
    | succ j ih =>
      intro hj
      obtain ⟨hFinPrev, hCardPrev⟩ := ih (Nat.le_of_succ_le hj)
      let s : Fin L := ⟨j, hj⟩
      obtain ⟨q, m, hqn, hm1, hmM, hSub⟩ := hstep s
      obtain ⟨hFinQ, hCardQ⟩ := finite_and_card_of_subquotient (hFG q hqn) hm1
        (hFinTor q hqn) (hCardTor q hqn) (hRank q hqn) hSub
      let N := (filt s.castSucc).comap (filt s.succ).subtype
      let eN : N ≃ filt s.castSucc :=
        { toFun := fun z ↦ ⟨z.1.1, z.2⟩
          invFun := fun z ↦ ⟨⟨z.1, hmono s z.2⟩, z.2⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl }
      have _ : Finite N := @Finite.of_equiv _ _ hFinPrev eN.symm
      have _ : Finite (↥(filt s.succ) ⧸ N) := hFinQ
      let eProd : filt s.succ ≃ (↥(filt s.succ) ⧸ N) × N :=
        AddSubgroup.addGroupEquivQuotientProdAddSubgroup
      refine ⟨Finite.of_equiv _ eProd.symm, ?_⟩
      change Nat.card (filt s.succ) ≤ (T * M ^ R) ^ (j + 1)
      rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup N, Nat.card_congr eN, pow_succ']
      exact Nat.mul_le_mul (hCardQ.trans (Nat.mul_le_mul_left T (Nat.pow_le_pow_left hmM R)))
        hCardPrev
  obtain ⟨hFinTop, hCardTop⟩ := hrec L le_rfl
  let eTop : (HomotopyGroup.hurewiczIntHom X x (k + 1)).ker ≃ filt (Fin.last L) :=
    { toFun := fun z ↦ ⟨z, htop.symm ▸ AddSubgroup.mem_top z⟩
      invFun := fun z ↦ z.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hFinK := @Finite.of_equiv _ _ hFinTop eTop.symm
  have hCardK : Nat.card (HomotopyGroup.hurewiczIntHom X x (k + 1)).ker ≤ (T * M ^ R) ^ L :=
    (Nat.card_congr eTop).le.trans hCardTop
  obtain ⟨hTor, hFull⟩ := finite_and_card_torsion_le_of_ker_card
    (HomotopyGroup.hurewiczIntHom X x (k + 1)) hFinK hCardK (hFinTor (k + 2) le_rfl)
    (hCardTor (k + 2) le_rfl)
  exact ⟨⟨hFinK, hCardK⟩, hTor, hFull⟩

/-- **Direct Topological Quillen Plus-Space Hurewicz Homomorphism**: for any integral-homology
equivalence `f : X ⟶ Y` in `TopCat.{0}` (such as `BGL_N(R) → BGL_N(R)^+` or
`BSL_N(R) → BSL_N(R)^+`), composes `h_{k + 2}` on `Y` with `(f_*)⁻¹` into the source homology
`H_{k + 2}(X; ℤ)` (`\label{def:ph-whb-plus-hur}`). -/
@[expose] def plusHurewiczHom {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hf : ∀ r : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj
      (ModuleCat.of ℤ ℤ)).map f))
    (y : Y) (k : ℕ) :
    Additive (π_ (k + 2) Y y) →+
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj (ModuleCat.of ℤ ℤ)).obj X :=
  ((@asIso _ _ _ _ (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj
      (ModuleCat.of ℤ ℤ)).map f) (hf (k + 2))).symm.toLinearEquiv.toAddEquiv.toAddMonoidHom).comp
    (HomotopyGroup.hurewiczIntHom Y y (k + 1))

/-- The kernel of `plusHurewiczHom f hf y k` equals the kernel of `hurewiczIntHom Y y (k + 1)`
(`\label{prop:ph-whb-plus-hur}`). -/
theorem plusHurewiczHom_ker_eq {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hf : ∀ r : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj
      (ModuleCat.of ℤ ℤ)).map f))
    (y : Y) (k : ℕ) :
    (plusHurewiczHom f hf y k).ker = (HomotopyGroup.hurewiczIntHom Y y (k + 1)).ker := by
  ext a
  simp only [AddMonoidHom.mem_ker, plusHurewiczHom, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom]
  exact AddEquiv.map_eq_zero_iff _

/-- **Direct Topological Quillen Plus-Space Hurewicz Receiver**: for any integral-homology
equivalence `f : X ⟶ Y` in `TopCat.{0}` with simply-connected target `Y`, if `h r` annihilates
the SOURCE homology `H_r(X; ℤ)` for `2 ≤ r ≤ k + 1`, then:
1. `whiteheadKerExp h k` kills `ker(plusHurewiczHom f hf y k)`;
2. `whiteheadCokerExp h k` kills `coker(plusHurewiczHom f hf y k)`;
3. if `h (k + 2)` also kills `H_{k + 2}(X; ℤ)`, then `whiteheadPiExp h k` kills
   `Additive (π_{k + 2}(Y, y))`;
4. `plusHurewiczHom f hf y k` is injective on all finite-order classes in `π_{k + 2}(Y, y)` of
   order coprime to `whiteheadKerExp h k` (`\label{thm:ph-whb-plus-receiver}`). -/
theorem plusHurewiczHom_ker_coker_pi_nsmul_eq_zero {X Y : TopCat.{0}} [PathConnectedSpace Y]
    (f : X ⟶ Y)
    (hf : ∀ r : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj
      (ModuleCat.of ℤ ℤ)).map f))
    (y : Y) (hπ1 : Subsingleton (FundamentalGroup Y y)) (h : ℕ → ℕ) (k : ℕ)
    (hh : ∀ r, 2 ≤ r → r ≤ k + 1 →
      ∀ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj X,
        h r • c = 0) :
    (∀ a : Additive (π_ (k + 2) Y y),
      plusHurewiczHom f hf y k a = 0 → whiteheadKerExp h k • a = 0) ∧
    (∀ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj (ModuleCat.of ℤ ℤ)).obj X,
      ∃ a : Additive (π_ (k + 2) Y y), plusHurewiczHom f hf y k a = whiteheadCokerExp h k • c) ∧
    ((∀ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj (ModuleCat.of ℤ ℤ)).obj X,
        h (k + 2) • c = 0) →
      ∀ a : Additive (π_ (k + 2) Y y), whiteheadPiExp h k • a = 0) ∧
    (∀ a : Additive (π_ (k + 2) Y y), IsOfFinAddOrder a →
      Nat.Coprime (addOrderOf a) (whiteheadKerExp h k) →
      plusHurewiczHom f hf y k a = 0 → a = 0) := by
  have hπ1' : Subsingleton (π_ 1 Y y) :=
    HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton_congr.mpr hπ1
  have hkillY : ∀ (r : ℕ),
      (∀ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj X,
        h r • c = 0) →
      ∀ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj Y,
        h r • c = 0 := fun r hr c ↦ by
    let e := (@asIso _ _ _ _ (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj
      (ModuleCat.of ℤ ℤ)).map f) (hf r)).toLinearEquiv
    rw [← e.apply_symm_apply c, ← map_nsmul, hr (e.symm c), map_zero]
  have hhY : ∀ r, 2 ≤ r → r ≤ k + 1 →
      ∀ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj Y,
        h r • c = 0 := fun r hr1 hr2 ↦ hkillY r (hh r hr1 hr2)
  obtain ⟨hkerY, hcokY⟩ :=
    hurewiczIntHom_ker_and_coker_nsmul_eq_zero_of_homology_exp Y y hπ1' h k hhY
  let eK2 := (@asIso _ _ _ _ (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj
    (ModuleCat.of ℤ ℤ)).map f) (hf (k + 2))).toLinearEquiv.toAddEquiv
  have hkerP : ∀ a : Additive (π_ (k + 2) Y y),
      plusHurewiczHom f hf y k a = 0 → whiteheadKerExp h k • a = 0 := fun a ha ↦
    hkerY a (by
      have hm : a ∈ (plusHurewiczHom f hf y k).ker := ha
      rwa [plusHurewiczHom_ker_eq] at hm)
  refine ⟨hkerP, fun c ↦ ?_, fun hh2 a ↦ ?_, fun a hfin hcop ha ↦
    eq_zero_of_map_eq_zero_of_coprime_addOrderOf _ hkerP hfin hcop ha⟩
  · obtain ⟨a, ha⟩ := hcokY (eK2 c)
    exact ⟨a, by
      change eK2.symm (HomotopyGroup.hurewiczIntHom Y y (k + 1) a) = whiteheadCokerExp h k • c
      rw [ha, map_nsmul, eK2.symm_apply_apply]⟩
  · exact nsmul_homotopyGroup_eq_zero_of_homology_exp Y y hπ1' h k (fun r hr1 hr2 ↦
      (lt_or_eq_of_le hr2).elim (fun hlt ↦ hhY r hr1 (by omega))
        (fun hEq ↦ hEq ▸ hkillY (k + 2) hh2)) a

/-- **Direct Topological Plus-Space Torsion Cardinality Bound**: transfers `T * (whiteheadKerExp h
k) ^ g` cardinality control on `π_{k + 2}(Y, y)_{tor}` (and full `π_{k + 2}(Y, y)` when
`H_{k + 2}(X; ℤ)` is finite) directly from the source homology `H_r(X; ℤ)` of an integral-homology
equivalence `f : X ⟶ Y` (`\label{thm:ph-whb-plus-receiver}`). -/
theorem plusHurewiczHom_finite_and_card_torsion_le {X Y : TopCat.{0}} [PathConnectedSpace Y]
    (f : X ⟶ Y)
    (hf : ∀ r : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj
      (ModuleCat.of ℤ ℤ)).map f))
    (y : Y) (hπ1 : Subsingleton (FundamentalGroup Y y)) (h : ℕ → ℕ) (k g T : ℕ)
    (hh1 : ∀ r, 2 ≤ r → r ≤ k + 1 → 1 ≤ h r)
    (hh : ∀ r, 2 ≤ r → r ≤ k + 1 →
      ∀ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj X,
        h r • c = 0)
    (hGen : ∃ S : Finset (plusHurewiczHom f hf y k).ker,
      S.card ≤ g ∧ AddSubgroup.closure (S : Set (plusHurewiczHom f hf y k).ker) = ⊤)
    (hFinTor : Finite (torsionSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj
      (ModuleCat.of ℤ ℤ)).obj X)))
    (hCardTor : Nat.card (torsionSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj
      (ModuleCat.of ℤ ℤ)).obj X)) ≤ T) :
    (Finite (torsionSubgroup (Additive (π_ (k + 2) Y y))) ∧
      Nat.card (torsionSubgroup (Additive (π_ (k + 2) Y y))) ≤ T * (whiteheadKerExp h k) ^ g) ∧
    (∀ _ : Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj
        (ModuleCat.of ℤ ℤ)).obj X),
      Nat.card (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj
        (ModuleCat.of ℤ ℤ)).obj X) ≤ T →
      Finite (Additive (π_ (k + 2) Y y)) ∧
        Nat.card (Additive (π_ (k + 2) Y y)) ≤ T * (whiteheadKerExp h k) ^ g) := by
  have hKill : ∀ z : (plusHurewiczHom f hf y k).ker, whiteheadKerExp h k • z = 0 := fun z ↦
    Subtype.ext ((plusHurewiczHom_ker_coker_pi_nsmul_eq_zero f hf y hπ1 h k hh).1 z.1 z.2)
  obtain ⟨hFinK, hCardK⟩ := finite_and_card_le_pow_of_nsmul_eq_zero
    (one_le_whiteheadKerExp h k hh1) hKill hGen
  exact finite_and_card_torsion_le_of_ker_card (plusHurewiczHom f hf y k) hFinK hCardK
    hFinTor hCardTor

/-- **Simply-Connected Cover Transfer for Higher Homotopy Groups**: for ANY path-connected space
`Y : TopCat.{0}` (including non-simply-connected plus-spaces such as `BGL_N(R)^+` with nontrivial
`K_1(R)`), the `1`-connected cover of its CW approximation is path-connected, simply connected, and
has isomorphic homotopy groups `π_q` for all `q ≥ 2` (`\label{prop:ph-whb-ucover}`). -/
theorem exists_simplyConnected_higher_homotopy_equiv (Y : TopCat.{0}) [PathConnectedSpace Y]
    (y : Y) :
    ∃ (Z : TopCat.{0}) (z : Z),
      PathConnectedSpace Z ∧ Subsingleton (π_ 1 Z z) ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → Nonempty (π_ q Z z ≃* π_ q Y y) :=
  ⟨TauCeti.nConnectedCover 1 (TauCeti.cwApproximation Y y) (TauCeti.cwApproximationBasepoint Y y),
    TauCeti.nConnectedCoverBasepoint 1 _ _, inferInstance,
    TauCeti.subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace 1 _ _ _ le_rfl,
    fun q _ hq ↦ ⟨(TauCeti.nConnectedCoverHomotopyGroupMulEquiv 1 _ _ q (by omega)).trans
      (cwApproxHomotopyGroupMulEquiv Y y q)⟩⟩

/-! ### 4. Sharpness Counterexample on `ℂP¹ ≃ S²` -/

/-- **Sharpness Counterexample (`ℂP¹ ≃ S²`)**: for every unit vector `v` in `ℂ²` and every
orthonormal basis `b` of `ℂ²` over `ℝ`, the kernel of the degree-`3` integral Hurewicz
homomorphism on `ℂP¹` is isomorphic to `ℤ` (`\label{thm:ph-whb-sharpness}`). -/
@[expose] def cp1HurewiczKerAddEquivInt
    (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (b : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℂ (Fin 2))) :
    (HomotopyGroup.hurewiczIntHom (TauCeti.ComplexProjectiveSpace 1)
      (TauCeti.ComplexProjectiveSpace.mk 1 v) 2).ker ≃+ ℤ :=
  let hH3 := ModuleCat.isZero_iff_subsingleton.mp
    (TauCeti.ComplexProjectiveSpace.isZero_singularHomology_of_odd (n := 1)
      (ModuleCat.of ℤ ℤ) ⟨1, rfl⟩)
  let eTop : (HomotopyGroup.hurewiczIntHom (TauCeti.ComplexProjectiveSpace 1)
      (TauCeti.ComplexProjectiveSpace.mk 1 v) 2).ker ≃+
      Additive (π_ 3 (TauCeti.ComplexProjectiveSpace 1)
        (TauCeti.ComplexProjectiveSpace.mk 1 v)) :=
    { toFun := Subtype.val, invFun := fun a ↦ ⟨a, @Subsingleton.elim _ hH3 _ 0⟩,
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let eHopf := (HomotopyGroup.congrMulEquiv (finSuccEquiv 2)).trans
    ((TauCeti.ComplexProjectiveSpace.hopfHomotopyGroupMulEquiv (n := 1) (N := Fin 2) v).trans
      (HomotopyGroup.congrMulEquiv (finSuccEquiv 2)).symm)
  eTop.trans (eHopf.symm.toAdditive.trans (TauCeti.homotopyGroupSphereAddEquiv (n := 1) b v))

/-- **No Universal Exponent Without Lower-Degree Torsion Control**: on `ℂP¹`, no positive integer
`M ≥ 1` annihilates `ker(h_3 : π_3(ℂP¹) → H_3(ℂP¹; ℤ))` (`\label{thm:ph-whb-sharpness}`). -/
theorem not_exists_nsmul_ker_hurewicz_cp1_h3_eq_zero
    (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ¬ ∃ M : ℕ, 1 ≤ M ∧
      ∀ a : (HomotopyGroup.hurewiczIntHom (TauCeti.ComplexProjectiveSpace 1)
        (TauCeti.ComplexProjectiveSpace.mk 1 v) 2).ker, M • a = 0 := by
  rintro ⟨M, hM1, hM⟩
  have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 4 := by
    simpa using TauCeti.finrank_real_euclideanSpace_complex 1
  have _ := Module.finite_of_finrank_eq_succ hfin
  let e := cp1HurewiczKerAddEquivInt v
    ((stdOrthonormalBasis ℝ (EuclideanSpace ℂ (Fin 2))).reindex (finCongr hfin))
  have h1 : M • (1 : ℤ) = 0 := by
    simpa [map_nsmul, e.apply_symm_apply] using congrArg e (hM (e.symm 1))
  exact (Nat.cast_ne_zero.mpr (by omega) : (M : ℤ) ≠ 0) (by simpa [nsmul_eq_mul] using h1)

end PaperLib.Algebra.KTheory.PostnikovHurewicz.WhiteheadHurewiczBound

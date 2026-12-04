/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import PaperLib.AlgebraicTopology.Duality.PoincareDuality
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
public import TauCeti.CategoryTheory.Monoidal.Preadditive

import PaperLib.AlgebraicTopology.Duality.NoncompactPoincareDuality
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality
import TauCeti.Geometry.Manifold.Orientation.Basic

/-!
# Real-Coefficient Singular Homology, Cohomology, and Poincaré Duality

This module establishes the canonical `ℤ`-linear equivalences identifying singular homology and
cohomology with real coefficients viewed over `ℤ` and over `ℝ`, proves naturality on homology and
compatibility with the Alexander–Whitney singular cap product, defines the real fundamental class
of an oriented closed manifold in `H_n(M; ℝ)` over `ℝ`, proves its degree-scaling law under
continuous maps, and derives real-coefficient Poincaré duality for closed oriented manifolds under
standard Lean axioms.

## Main definitions

* `PaperLib.RealHomology.realCoeffHomologyEquiv`: canonical `ℤ`-linear equivalence identifying
  `H_n(X; ℝ)` over `ℤ` and over `ℝ`.
* `PaperLib.RealHomology.realCoeffCohomologyEquiv`: canonical `ℤ`-linear equivalence identifying
  `H^p(X; ℤ → ℝ)` over `ℤ` and `H^p(X; ℝ)` over `ℝ`.
* `PaperLib.RealHomology.realCoeffFundamentalClass`: the real fundamental class of `(M, o)` in
  `H_n(M; ℝ)` over `ℝ`.

## Main results

* `PaperLib.RealHomology.realCoeffHomologyEquiv_apply_naturality`: naturality of
  `realCoeffHomologyEquiv` under morphisms of simplicial sets `f : X ⟶ Y`.
* `PaperLib.RealHomology.realCoeffFundamentalClass_def`: explicit unfolding of
  `realCoeffFundamentalClass`.
* `PaperLib.RealHomology.map_realCoeffFundamentalClass_eq_degree_smul`: pushforward of
  `realCoeffFundamentalClass` along a continuous map scales by `oM.degree oN hE f`.
* `PaperLib.RealHomology.realCoeffHomologyEquiv_singularCap`: compatibility of
  `realCoeffHomologyEquiv` and `realCoeffCohomologyEquiv` with `TopCat.singularCap`.
* `PaperLib.RealHomology.bijective_singularCapWith_realCoeffFundamentalClass`: Poincaré duality for
  closed oriented manifolds with real coefficients under standard Lean axioms.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), ISBN 0-521-79540-0.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology Module
open scoped Simplicial

namespace PaperLib

namespace RealHomology

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

private def realChainIntEquiv (X : SSet.{0}) (n : ℕ) :
    ((X.chainComplex (ModuleCat.of ℝ ℝ)).X n) ≃ₗ[ℤ]
      ((X.chainComplex (ModuleCat.of ℤ ℝ)).X n) :=
  ((X.chainsLinearEquivFinsupp (k := ℝ) ℝ n).restrictScalars ℤ).trans
    (X.chainsLinearEquivFinsupp (k := ℤ) ℝ n).symm

private lemma realChainIntEquiv_ι (X : SSet.{0}) {n : ℕ} (σ : X _⦋n⦌) (v : ℝ) :
    realChainIntEquiv X n (X.ιChainComplex (R := ModuleCat.of ℝ ℝ) σ v) =
      X.ιChainComplex (R := ModuleCat.of ℤ ℝ) σ v := by
  change (X.chainsLinearEquivFinsupp (k := ℤ) ℝ n).symm
    (X.chainsLinearEquivFinsupp (k := ℝ) ℝ n
      (X.ιChainComplex (R := ModuleCat.of ℝ ℝ) σ v)) = _
  rw [X.chainsLinearEquivFinsupp_ιChainComplex (k := ℝ) σ v,
    X.chainsLinearEquivFinsupp_symm_single (k := ℤ) σ v]

private lemma realChainIntEquiv_comm_d (X : SSet.{0}) (i j : ℕ)
    (c : (X.chainComplex (ModuleCat.of ℝ ℝ)).X i) :
    (X.chainComplex (ModuleCat.of ℤ ℝ)).d i j (realChainIntEquiv X i c) =
      realChainIntEquiv X j ((X.chainComplex (ModuleCat.of ℝ ℝ)).d i j c) := by
  by_cases hij : (ComplexShape.down ℕ).Rel i j
  · simp only [ComplexShape.down_Rel] at hij
    subst hij
    let e1 := X.chainsLinearEquivFinsupp (k := ℝ) ℝ (j + 1)
    rw [← e1.symm_apply_apply c]
    generalize e1 c = f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | single τ v =>
      dsimp [e1]
      rw [X.chainsLinearEquivFinsupp_symm_single, realChainIntEquiv_ι,
        ← ConcreteCategory.comp_apply, SSet.ιChainComplex_d, ← ConcreteCategory.comp_apply,
        SSet.ιChainComplex_d]
      simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
        map_sum, map_zsmul]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      change (-1 : ℤ) ^ (idx : ℕ) • X.ιChainComplex (R := ModuleCat.of ℤ ℝ) (X.δ idx τ) v =
        (-1 : ℤ) ^ (idx : ℕ) • realChainIntEquiv X j
          (X.ιChainComplex (R := ModuleCat.of ℝ ℝ) (X.δ idx τ) v)
      rw [realChainIntEquiv_ι]
  · rw [(X.chainComplex (ModuleCat.of ℤ ℝ)).shape i j hij,
      (X.chainComplex (ModuleCat.of ℝ ℝ)).shape i j hij]
    simp

private lemma realChainIntEquiv_map {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ)
    (c : (X.chainComplex (ModuleCat.of ℝ ℝ)).X n) :
    realChainIntEquiv Y n ((SSet.chainComplexMap f (ModuleCat.of ℝ ℝ)).f n c) =
      (SSet.chainComplexMap f (ModuleCat.of ℤ ℝ)).f n (realChainIntEquiv X n c) := by
  let e1 := X.chainsLinearEquivFinsupp (k := ℝ) ℝ n
  rw [← e1.symm_apply_apply c]
  generalize e1 c = g
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | single σ v =>
      dsimp [e1]
      rw [X.chainsLinearEquivFinsupp_symm_single, realChainIntEquiv_ι]
      change realChainIntEquiv Y n ((X.ιChainComplex σ ≫
          (SSet.chainComplexMap f (ModuleCat.of ℝ ℝ)).f n) v) =
        (X.ιChainComplex σ ≫ (SSet.chainComplexMap f (ModuleCat.of ℤ ℝ)).f n) v
      rw [SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, realChainIntEquiv_ι]

private def mapHomologyOfChainEquiv {R S : Type} [CommRing R] [CommRing S] {c : ComplexShape ℕ}
    {K : HomologicalComplex (ModuleCat.{0} R) c} {L : HomologicalComplex (ModuleCat.{0} S) c}
    (n : ℕ) (e : ∀ i, K.X i ≃+ L.X i) (he : ∀ i j x, L.d i j (e i x) = e j (K.d i j x)) :
    K.homology n →+ L.homology n :=
  let fc : K.cycles n →+ L.homology n :=
    { toFun z := L.homologyπ n (L.moduleCatCyclesMk (e n (K.iCycles n z))
        (c.next n) rfl
        (by rw [he, HomologicalComplex.moduleCat_d_iCycles_apply, map_zero]))
      map_zero' := by
        rw [← map_zero (L.homologyπ n).hom]
        congr 1
        apply L.moduleCat_iCycles_injective n
        simp
      map_add' _ _ := by
        rw [← map_add]
        congr 1
        apply L.moduleCat_iCycles_injective n
        simp [map_add] }
  let hp := K.moduleCat_homologyπ_surjective n
  have h0 (z : K.cycles n) (hz : K.homologyπ n z = 0) : fc z = 0 := by
    obtain ⟨w, rfl⟩ := (K.moduleCat_homologyπ_eq_zero_iff (m := c.prev n) rfl z).1 hz
    dsimp [fc]
    rw [L.moduleCat_homologyπ_eq_zero_iff (m := c.prev n) rfl]
    exact ⟨e (c.prev n) w, L.moduleCat_iCycles_injective n (by
      rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
        HomologicalComplex.iCycles_moduleCatCyclesMk,
        HomologicalComplex.moduleCat_iCycles_toCycles_apply, he])⟩
  have hc (z : K.cycles n) : fc (Function.surjInv hp (K.homologyπ n z)) = fc z :=
    sub_eq_zero.1 (map_sub fc _ _ ▸ h0 _ (by rw [map_sub, Function.surjInv_eq hp, sub_self]))
  { toFun b := fc (Function.surjInv hp b)
    map_zero' := by simpa using hc 0
    map_add' b₁ b₂ := by
      obtain ⟨z₁, rfl⟩ := hp b₁
      obtain ⟨z₂, rfl⟩ := hp b₂
      rw [← map_add, hc, hc, hc, map_add] }

private lemma mapHomologyOfChainEquiv_homologyπ {R S : Type} [CommRing R] [CommRing S]
    {c : ComplexShape ℕ} {K : HomologicalComplex (ModuleCat.{0} R) c}
    {L : HomologicalComplex (ModuleCat.{0} S) c} (n : ℕ)
    (e : ∀ i, K.X i ≃+ L.X i) (he : ∀ i j x, L.d i j (e i x) = e j (K.d i j x))
    (z : K.cycles n) :
    mapHomologyOfChainEquiv n e he (K.homologyπ n z) =
      L.homologyπ n (L.moduleCatCyclesMk (e n (K.iCycles n z))
        (c.next n) rfl
        (by rw [he, HomologicalComplex.moduleCat_d_iCycles_apply, map_zero])) := by
  dsimp [mapHomologyOfChainEquiv]
  let hp := K.moduleCat_homologyπ_surjective n
  refine sub_eq_zero.1 ?_
  obtain ⟨w, hw⟩ := (K.moduleCat_homologyπ_eq_zero_iff (m := c.prev n) rfl _).1
    (show K.homologyπ n (Function.surjInv hp (K.homologyπ n z) - z) = 0 by
      rw [map_sub, Function.surjInv_eq hp, sub_self])
  rw [← map_sub (L.homologyπ n).hom, L.moduleCat_homologyπ_eq_zero_iff (m := c.prev n) rfl]
  refine ⟨e (c.prev n) w, L.moduleCat_iCycles_injective n ?_⟩
  rw [map_sub, HomologicalComplex.iCycles_moduleCatCyclesMk,
    HomologicalComplex.iCycles_moduleCatCyclesMk, ← map_sub (e n), ← map_sub (K.iCycles n).hom,
    ← hw, HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    HomologicalComplex.moduleCat_iCycles_toCycles_apply, he]

/-- Canonical `ℤ`-linear equivalence identifying `H_n(X; ℝ)` over `ℤ` and over `ℝ`, natural in
the simplicial set `X`. -/
def realCoeffHomologyEquiv (X : SSet.{0}) (n : ℕ) :
    (X.homology (ModuleCat.of ℤ ℝ) n : ModuleCat.{0} ℤ) ≃ₗ[ℤ]
      (X.homology (ModuleCat.of ℝ ℝ) n : ModuleCat.{0} ℝ) :=
  have hsymm (i j : ℕ) (c : (X.chainComplex (ModuleCat.of ℤ ℝ)).X i) :
      (X.chainComplex (ModuleCat.of ℝ ℝ)).d i j ((realChainIntEquiv X i).symm c) =
        (realChainIntEquiv X j).symm ((X.chainComplex (ModuleCat.of ℤ ℝ)).d i j c) :=
    (realChainIntEquiv X j).injective (by
      rw [LinearEquiv.apply_symm_apply, ← realChainIntEquiv_comm_d, LinearEquiv.apply_symm_apply])
  AddEquiv.toIntLinearEquiv
    { toFun := mapHomologyOfChainEquiv (K := X.chainComplex (ModuleCat.of ℤ ℝ))
        (L := X.chainComplex (ModuleCat.of ℝ ℝ)) n
        (fun i ↦ (realChainIntEquiv X i).symm.toAddEquiv) hsymm
      invFun := mapHomologyOfChainEquiv (K := X.chainComplex (ModuleCat.of ℝ ℝ))
        (L := X.chainComplex (ModuleCat.of ℤ ℝ)) n
        (fun i ↦ (realChainIntEquiv X i).toAddEquiv) (realChainIntEquiv_comm_d X)
      map_add' := AddMonoidHom.map_add _
      left_inv b := by
        obtain ⟨z, rfl⟩ :=
          (X.chainComplex (ModuleCat.of ℤ ℝ)).moduleCat_homologyπ_surjective n b
        rw [mapHomologyOfChainEquiv_homologyπ, mapHomologyOfChainEquiv_homologyπ]
        congr 1
        apply (X.chainComplex (ModuleCat.of ℤ ℝ)).moduleCat_iCycles_injective n
        simp
      right_inv b := by
        obtain ⟨z, rfl⟩ :=
          (X.chainComplex (ModuleCat.of ℝ ℝ)).moduleCat_homologyπ_surjective n b
        rw [mapHomologyOfChainEquiv_homologyπ, mapHomologyOfChainEquiv_homologyπ]
        congr 1
        apply (X.chainComplex (ModuleCat.of ℝ ℝ)).moduleCat_iCycles_injective n
        simp }

/-- Naturality of `realCoeffHomologyEquiv` under morphisms of simplicial sets `f : X ⟶ Y`. -/
theorem realCoeffHomologyEquiv_apply_naturality {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ)
    (b : (X.homology (ModuleCat.of ℤ ℝ) n : ModuleCat.{0} ℤ)) :
    realCoeffHomologyEquiv Y n ((SSet.homologyMap f (ModuleCat.of ℤ ℝ) n).hom b) =
      (SSet.homologyMap f (ModuleCat.of ℝ ℝ) n).hom (realCoeffHomologyEquiv X n b) := by
  obtain ⟨z, rfl⟩ := (X.chainComplex (ModuleCat.of ℤ ℝ)).moduleCat_homologyπ_surjective n b
  change realCoeffHomologyEquiv Y n
      ((HomologicalComplex.homologyMap (SSet.chainComplexMap f (ModuleCat.of ℤ ℝ)) n).hom
        ((X.chainComplex (ModuleCat.of ℤ ℝ)).homologyπ n z)) =
    (HomologicalComplex.homologyMap (SSet.chainComplexMap f (ModuleCat.of ℝ ℝ)) n).hom
      (realCoeffHomologyEquiv X n ((X.chainComplex (ModuleCat.of ℤ ℝ)).homologyπ n z))
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ]
  dsimp [realCoeffHomologyEquiv]
  rw [mapHomologyOfChainEquiv_homologyπ, mapHomologyOfChainEquiv_homologyπ,
    HomologicalComplex.moduleCat_homologyMap_homologyπ]
  congr 1
  apply (Y.chainComplex (ModuleCat.of ℝ ℝ)).moduleCat_iCycles_injective n
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
    HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk]
  apply (realChainIntEquiv Y n).injective
  have h1 : ∀ c, (realChainIntEquiv Y n).symm.toAddEquiv c = (realChainIntEquiv Y n).symm c :=
    fun _ ↦ rfl
  have h2 : ∀ c, (realChainIntEquiv X n).symm.toAddEquiv c = (realChainIntEquiv X n).symm c :=
    fun _ ↦ rfl
  rw [h1, h2, LinearEquiv.apply_symm_apply, realChainIntEquiv_map,
    LinearEquiv.apply_symm_apply]

/-- The real fundamental class of `(M, o)` in `H_n(M; ℝ)` over `ℝ`, equipped with naturality under
continuous maps. -/
@[expose] def realCoeffFundamentalClass {M E : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] {n : ℕ} (o : TauCeti.HomologicalOrientation M E n) (hn : finrank ℝ E = n) :
    (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj (ModuleCat.of ℝ ℝ)).obj
      (TopCat.of M)) :=
  realCoeffHomologyEquiv (TopCat.toSSet.obj (TopCat.of M)) n (o.realFundamentalClass hn)

/-- Explicit definition of `realCoeffFundamentalClass`. -/
theorem realCoeffFundamentalClass_def {M E : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] {n : ℕ} (o : TauCeti.HomologicalOrientation M E n) (hn : finrank ℝ E = n) :
    realCoeffFundamentalClass o hn =
      realCoeffHomologyEquiv (TopCat.toSSet.obj (TopCat.of M)) n
        (o.realFundamentalClass hn) :=
  rfl

/-- Applying `realCoeffHomologyEquiv` to the integral-category real fundamental class yields
`realCoeffFundamentalClass`. -/
@[simp]
theorem realCoeffHomologyEquiv_realFundamentalClass
    {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {n : ℕ} (o : TauCeti.HomologicalOrientation M E n) (hn : finrank ℝ E = n) :
    realCoeffHomologyEquiv (TopCat.toSSet.obj (TopCat.of M)) n (o.realFundamentalClass hn) =
      realCoeffFundamentalClass o hn :=
  rfl

/-- Functorial pushforward of `realCoeffFundamentalClass` along a continuous map `f : C(M, N)`
scales by `oM.degree oN hE f`. -/
theorem map_realCoeffFundamentalClass_eq_degree_smul
    {M N E F : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
    {n : ℕ} (oM : TauCeti.HomologicalOrientation M E n)
    (oN : TauCeti.HomologicalOrientation N F n)
    (hE : finrank ℝ E = n) (hF : finrank ℝ F = n) (f : C(M, N)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj (ModuleCat.of ℝ ℝ)).map
        (TopCat.ofHom f)).hom (realCoeffFundamentalClass oM hE) =
      (oM.degree oN hE f : ℝ) • realCoeffFundamentalClass oN hF := by
  have h1 :
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℝ)).map
          (TopCat.ofHom f)).hom (oM.realFundamentalClass hE) =
        (oM.degree oN hE f) • oN.realFundamentalClass hF := by
    have hnat :
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
            TauCeti.intToRealCoeff).app (TopCat.of N)).hom (oM.mapFundamentalClass hE f) =
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℝ)).map
            (TopCat.ofHom f)).hom (oM.realFundamentalClass hE) := by
      rw [TauCeti.HomologicalOrientation.mapFundamentalClass_def,
        TauCeti.HomologicalOrientation.realFundamentalClass_def]
      exact congrArg (fun g ↦ g.hom (oM.fundamentalClass hE))
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
          TauCeti.intToRealCoeff).naturality (TopCat.ofHom f))
    rw [← hnat, oM.mapFundamentalClass_eq_degree_smul oN hE hF f]
    rw [show (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
            TauCeti.intToRealCoeff).app
          (TopCat.of N)).hom (oM.degree oN hE f • oN.fundamentalClass hF) =
        oM.degree oN hE f • (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
          TauCeti.intToRealCoeff).app
          (TopCat.of N)).hom (oN.fundamentalClass hF) from
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
        TauCeti.intToRealCoeff).app
        (TopCat.of N)).hom.toAddMonoidHom.map_zsmul _ _]
    rw [TauCeti.HomologicalOrientation.realFundamentalClass_def]
    rfl
  have h2 := realCoeffHomologyEquiv_apply_naturality
    (TopCat.toSSet.map (TopCat.ofHom f)) n (oM.realFundamentalClass hE)
  change realCoeffHomologyEquiv (TopCat.toSSet.obj (TopCat.of N)) n
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℝ)).map
        (TopCat.ofHom f)).hom (oM.realFundamentalClass hE)) =
    (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj (ModuleCat.of ℝ ℝ)).map
      (TopCat.ofHom f)).hom (realCoeffFundamentalClass oM hE) at h2
  rw [← h2, h1]
  refine ((realCoeffHomologyEquiv
      (TopCat.toSSet.obj (TopCat.of N)) n).toAddMonoidHom.map_zsmul
    (oM.degree oN hE f) (oN.realFundamentalClass hF)).trans ?_
  rw [realCoeffFundamentalClass_def]
  exact (Int.cast_smul_eq_zsmul ℝ (oM.degree oN hE f) _).symm

private def realCochainToReal (X : TopCat.{0}) (p : ℕ)
    (φ : (X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℝ)).X p) :
    (X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).X p :=
  let S := TopCat.toSSet.obj X
  ModuleCat.ofHom
    ((Finsupp.linearCombination ℝ (fun σ : S _⦋p⦌ ↦
        φ.hom (S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σ (ULift.up 1)))).comp
      (S.chainsLinearEquivFinsupp (k := ℝ) ℝ p).toLinearMap)

private lemma realCochainToReal_ι (X : TopCat.{0}) {p : ℕ}
    (φ : (X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℝ)).X p)
    (σ : (TopCat.toSSet.obj X) _⦋p⦌) (r : ℝ) :
    (realCochainToReal X p φ).hom
        ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ r) =
      r * φ.hom ((TopCat.toSSet.obj X).ιChainComplex
        (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σ (ULift.up 1)) := by
  dsimp [realCochainToReal]
  rw [(TopCat.toSSet.obj X).chainsLinearEquivFinsupp_ιChainComplex (k := ℝ) σ r,
    Finsupp.linearCombination_single, smul_eq_mul]

private def realCochainToInt (X : TopCat.{0}) (p : ℕ)
    (ψ : (X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).X p) :
    (X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℝ)).X p :=
  let S := TopCat.toSSet.obj X
  ModuleCat.ofHom
    ((Finsupp.lsum ℤ (fun σ : S _⦋p⦌ ↦
        { toFun := fun u : ULift.{0} ℤ ↦
            u.down • ψ.hom (S.ιChainComplex (R := ModuleCat.of ℝ ℝ) σ (1 : ℝ))
          map_add' := fun u₁ u₂ ↦ add_zsmul _ _ _
          map_smul' := fun k u ↦ by
            change (k * u.down) • _ = k • (u.down • _)
            rw [mul_zsmul] })).comp
      (S.chainsLinearEquivFinsupp (k := ℤ) (ULift.{0} ℤ) p).toLinearMap)

private lemma realCochainToInt_ι (X : TopCat.{0}) {p : ℕ}
    (ψ : (X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).X p)
    (σ : (TopCat.toSSet.obj X) _⦋p⦌) (u : ULift.{0} ℤ) :
    (realCochainToInt X p ψ).hom
        ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σ u) =
      u.down • ψ.hom ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ (1 : ℝ)) := by
  dsimp [realCochainToInt]
  rw [(TopCat.toSSet.obj X).chainsLinearEquivFinsupp_ιChainComplex (k := ℤ) σ u,
    Finsupp.sum_single_index (by simp)]

private def realCochainEquiv (X : TopCat.{0}) (p : ℕ) :
    ((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℝ)).X p) ≃+
      ((X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).X p) where
  toFun := realCochainToReal X p
  invFun := realCochainToInt X p
  map_add' φ₁ φ₂ := by
    let S := TopCat.toSSet.obj X
    apply ModuleCat.hom_ext
    ext c
    let e := S.chainsLinearEquivFinsupp (k := ℝ) ℝ p
    rw [← e.symm_apply_apply c]
    generalize e c = g
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | single σ r =>
      dsimp [e]
      rw [S.chainsLinearEquivFinsupp_symm_single (k := ℝ) σ r]
      change (realCochainToReal X p (φ₁ + φ₂)).hom
          (S.ιChainComplex (R := ModuleCat.of ℝ ℝ) σ r) =
        (realCochainToReal X p φ₁).hom (S.ιChainComplex (R := ModuleCat.of ℝ ℝ) σ r) +
          (realCochainToReal X p φ₂).hom (S.ιChainComplex (R := ModuleCat.of ℝ ℝ) σ r)
      rw [realCochainToReal_ι, realCochainToReal_ι, realCochainToReal_ι]
      change r * (φ₁.hom _ + φ₂.hom _) = _
      rw [mul_add]
  left_inv φ := by
    let S := TopCat.toSSet.obj X
    apply ModuleCat.hom_ext
    ext c
    let e := S.chainsLinearEquivFinsupp (k := ℤ) (ULift.{0} ℤ) p
    rw [← e.symm_apply_apply c]
    generalize e c = g
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | single σ u =>
      dsimp [e]
      rw [S.chainsLinearEquivFinsupp_symm_single (k := ℤ) σ u, realCochainToInt_ι,
        realCochainToReal_ι, one_mul]
      have hu : u = u.down • ULift.up (1 : ℤ) := by
        cases u with | up m =>
        change ULift.up m = ULift.up (m * 1)
        rw [mul_one]
      conv_rhs => rw [hu, map_zsmul, map_zsmul]
  right_inv ψ := by
    let S := TopCat.toSSet.obj X
    apply ModuleCat.hom_ext
    ext c
    let e := S.chainsLinearEquivFinsupp (k := ℝ) ℝ p
    rw [← e.symm_apply_apply c]
    generalize e c = g
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | single σ r =>
      dsimp [e]
      rw [S.chainsLinearEquivFinsupp_symm_single (k := ℝ) σ r, realCochainToReal_ι,
        realCochainToInt_ι, one_zsmul]
      have hr : (r : ℝ) = r • (1 : ℝ) := (smul_eq_mul r 1).trans (mul_one r) |>.symm
      conv_rhs => rw [hr, map_smul, map_smul, smul_eq_mul]

private lemma realCochainEquiv_comm_d (X : TopCat.{0}) (i j : ℕ)
    (φ : (X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℝ)).X i) :
    (X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).d i j
        (realCochainEquiv X i φ) =
      realCochainEquiv X j
        ((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℝ)).d i j
          φ) := by
  let S := TopCat.toSSet.obj X
  by_cases hij : (ComplexShape.up ℕ).Rel i j
  · simp only [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    ext c
    let e := S.chainsLinearEquivFinsupp (k := ℝ) ℝ (i + 1)
    rw [← e.symm_apply_apply c]
    generalize e c = g
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | single σ r =>
      dsimp [e]
      rw [S.chainsLinearEquivFinsupp_symm_single (k := ℝ) σ r]
      have hL :
          (((X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).d i (i + 1))
            (realCochainEquiv X i φ)).hom
            (S.ιChainComplex (R := ModuleCat.of ℝ ℝ) σ r) =
          (realCochainToReal X i φ).hom
            (((S.chainComplex (ModuleCat.of ℝ ℝ)).d (i + 1) i).hom
              (S.ιChainComplex (R := ModuleCat.of ℝ ℝ) σ r)) := rfl
      have hR :
          (realCochainEquiv X (i + 1)
            (((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
              (ModuleCat.of ℤ ℝ)).d i (i + 1)) φ)).hom
            (S.ιChainComplex (R := ModuleCat.of ℝ ℝ) σ r) =
          r * φ.hom
            (((S.chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).d (i + 1) i).hom
              (S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σ (ULift.up 1))) :=
        realCochainToReal_ι X _ σ r
      rw [hL, hR, ← ConcreteCategory.comp_apply, SSet.ιChainComplex_d,
        ← ConcreteCategory.comp_apply, SSet.ιChainComplex_d]
      simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
        map_sum, map_zsmul, Finset.mul_sum, zsmul_eq_mul]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      let φ0 : (S.chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).X i ⟶ ModuleCat.of ℤ ℝ := φ
      have hidxL :
          (realCochainToReal X i φ).hom
              (S.ιChainComplex (R := ModuleCat.of ℝ ℝ) (S.δ idx σ) r) =
            r * φ0.hom (S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (S.δ idx σ)
              (ULift.up 1)) :=
        realCochainToReal_ι X φ (S.δ idx σ) r
      have hidxR :
          φ0.hom (((-1 : ℤ) ^ (idx : ℕ) •
              (S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (S.δ idx σ)).hom)
              (ULift.up 1)) =
            (((-1 : ℤ) ^ (idx : ℕ) : ℤ) : ℝ) *
              φ0.hom (S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (S.δ idx σ)
                (ULift.up 1)) := by
        exact (map_zsmul φ0.hom ((-1 : ℤ) ^ (idx : ℕ)) _).trans (zsmul_eq_mul _ _)
      calc (((-1 : ℤ) ^ (idx : ℕ) : ℤ) : ℝ) *
            (realCochainToReal X i φ).hom
              (S.ιChainComplex (R := ModuleCat.of ℝ ℝ) (S.δ idx σ) r)
          = (((-1 : ℤ) ^ (idx : ℕ) : ℤ) : ℝ) *
              (r * φ0.hom (S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (S.δ idx σ)
                (ULift.up 1))) := congrArg _ hidxL
        _ = r * ((((-1 : ℤ) ^ (idx : ℕ) : ℤ) : ℝ) *
              φ0.hom (S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (S.δ idx σ)
                (ULift.up 1))) := by ring
        _ = r * φ0.hom (((-1 : ℤ) ^ (idx : ℕ) •
              (S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (S.δ idx σ)).hom)
              (ULift.up 1)) := congrArg (r * ·) hidxR.symm
  · rw [(X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).shape i j hij,
      (X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℝ)).shape i j hij]
    simp

/-- Canonical `ℤ`-linear equivalence identifying singular cohomology with real coefficients
computed over `ℤ` (`H^p(X; ℤ → ℝ)`) and over `ℝ` (`H^p(X; ℝ)`). -/
def realCoeffCohomologyEquiv (X : TopCat.{0}) (p : ℕ) :
    (X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℝ) p) ≃ₗ[ℤ]
      (X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) p) :=
  have hsymm (i j : ℕ)
      (ψ : (X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).X i) :
      (X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℝ)).d i j
          ((realCochainEquiv X i).symm ψ) =
        (realCochainEquiv X j).symm
          ((X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).d i j ψ) :=
    (realCochainEquiv X j).injective (by
      rw [AddEquiv.apply_symm_apply, ← realCochainEquiv_comm_d, AddEquiv.apply_symm_apply])
  AddEquiv.toIntLinearEquiv
    { toFun := mapHomologyOfChainEquiv
        (K := X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℝ))
        (L := X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)) p
        (realCochainEquiv X) (realCochainEquiv_comm_d X)
      invFun := mapHomologyOfChainEquiv
        (K := X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ))
        (L := X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℝ)) p
        (fun i ↦ (realCochainEquiv X i).symm) hsymm
      map_add' := AddMonoidHom.map_add _
      left_inv b := by
        obtain ⟨z, rfl⟩ :=
          (X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
            (ModuleCat.of ℤ ℝ)).moduleCat_homologyπ_surjective p b
        rw [mapHomologyOfChainEquiv_homologyπ, mapHomologyOfChainEquiv_homologyπ]
        congr 1
        apply (X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          (ModuleCat.of ℤ ℝ)).moduleCat_iCycles_injective p
        simp
      right_inv b := by
        obtain ⟨z, rfl⟩ :=
          (X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
            (ModuleCat.of ℝ ℝ)).moduleCat_homologyπ_surjective p b
        rw [mapHomologyOfChainEquiv_homologyπ, mapHomologyOfChainEquiv_homologyπ]
        congr 1
        apply (X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
          (ModuleCat.of ℝ ℝ)).moduleCat_iCycles_injective p
        simp }

private lemma ιChainComplex_intToRealCoeff (S : SSet.{0}) {n : ℕ} (σ : S _⦋n⦌)
    (u : ULift.{0} ℤ) :
    ((((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map TauCeti.intToRealCoeff).app S).f n).hom
        (S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σ u) =
      S.ιChainComplex (R := ModuleCat.of ℤ ℝ) σ (u.down : ℝ) := by
  have hcomp : S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σ ≫
      (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map TauCeti.intToRealCoeff).app S).f n =
      TauCeti.intToRealCoeff ≫ S.ιChainComplex (R := ModuleCat.of ℤ ℝ) σ := by
    simp [SSet.ιChainComplex, SSet.chainComplexFunctor]
  rw [← ConcreteCategory.comp_apply, hcomp, ConcreteCategory.comp_apply,
    TauCeti.intToRealCoeff_apply]

private lemma realChainIntEquiv_symm_capChain (X : TopCat.{0}) (p q n : ℕ) (h : p + q = n)
    (φ : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).X p ⟶
      ModuleCat.of ℤ ℝ)
    (c : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).X n) :
    (realChainIntEquiv (TopCat.toSSet.obj X) q).symm
      ((TauCeti.ChainComplex.capChain ℤ
        (X.alexanderWhitneyDiagonal (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv)
        ((TopCat.toSSet.obj X).chainComplexPairing (ρ_ (ModuleCat.of ℤ ℝ)).hom)
        p q n h φ).hom c) =
    (TauCeti.ChainComplex.capChain ℝ
      (X.alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℝ ℝ)).inv)
      ((TopCat.toSSet.obj X).chainComplexPairing (λ_ (ModuleCat.of ℝ ℝ)).hom)
      p q n h (realCochainToReal X p φ)).hom
      ((realChainIntEquiv (TopCat.toSSet.obj X) n).symm
        (((((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map TauCeti.intToRealCoeff).app
          (TopCat.toSSet.obj X)).f n).hom c)) := by
  let S := TopCat.toSSet.obj X
  let ψ : (S.chainComplex (ModuleCat.of ℝ ℝ)).X p ⟶ ModuleCat.of ℝ ℝ := realCochainToReal X p φ
  let e := S.chainsLinearEquivFinsupp (k := ℤ) (ULift.{0} ℤ) n
  rw [← e.symm_apply_apply c]
  generalize e c = g
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, map_add, map_add, h₁, h₂]
  | single σ u =>
    dsimp [e]
    rw [S.chainsLinearEquivFinsupp_symm_single (k := ℤ) σ u]
    have hL := congrArg (fun f ↦ f.hom u)
      (TopCat.ιChainComplex_capChain_alexanderWhitneyDiagonal (k := ℤ) X
        (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv (ρ_ (ModuleCat.of ℤ ℝ)).hom p q n h φ σ)
    have hR := congrArg (fun f ↦ f.hom (u.down : ℝ))
      (TopCat.ιChainComplex_capChain_alexanderWhitneyDiagonal (k := ℝ) X
        (λ_ (ModuleCat.of ℝ ℝ)).inv (λ_ (ModuleCat.of ℝ ℝ)).hom p q n h ψ σ)
    rw [ιChainComplex_intToRealCoeff]
    have hιn :
        (realChainIntEquiv S n).symm
          (S.ιChainComplex (R := ModuleCat.of ℤ ℝ) σ (u.down : ℝ)) =
        S.ιChainComplex (R := ModuleCat.of ℝ ℝ) σ (u.down : ℝ) :=
      (realChainIntEquiv S n).injective (by rw [LinearEquiv.apply_symm_apply, realChainIntEquiv_ι])
    rw [hιn]
    have hL' :
        ((TauCeti.ChainComplex.capChain ℤ
          (X.alexanderWhitneyDiagonal (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv)
          (S.chainComplexPairing (ρ_ (ModuleCat.of ℤ ℝ)).hom) p q n h φ).hom
          (S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σ u)) =
        S.ιChainComplex (R := ModuleCat.of ℤ ℝ)
          (S.map (SimplexCategory.subinterval p q (by omega)).op σ)
          (φ.hom (S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ))
            (S.map (SimplexCategory.subinterval 0 p (by omega)).op σ) u)) := by
      calc _ = (S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σ ≫ _).hom u := rfl
        _ = _ := hL
        _ = _ := by
          simp only [ConcreteCategory.comp_apply]
          rw [ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
            ModuleCat.MonoidalCategory.whiskerRight_apply,
            ModuleCat.MonoidalCategory.rightUnitor_hom_apply, one_zsmul,
            ConcreteCategory.comp_apply]
    have hR' :
        ((TauCeti.ChainComplex.capChain ℝ
          (X.alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℝ ℝ)).inv)
          (S.chainComplexPairing (λ_ (ModuleCat.of ℝ ℝ)).hom) p q n h ψ).hom
          (S.ιChainComplex (R := ModuleCat.of ℝ ℝ) σ (u.down : ℝ))) =
        S.ιChainComplex (R := ModuleCat.of ℝ ℝ)
          (S.map (SimplexCategory.subinterval p q (by omega)).op σ)
          (ψ.hom (S.ιChainComplex (R := ModuleCat.of ℝ ℝ)
            (S.map (SimplexCategory.subinterval 0 p (by omega)).op σ) (1 : ℝ)) * (u.down : ℝ)) := by
      calc _ = (S.ιChainComplex (R := ModuleCat.of ℝ ℝ) σ ≫ _).hom (u.down : ℝ) := rfl
        _ = _ := hR
        _ = _ := by
          simp only [ConcreteCategory.comp_apply]
          rw [ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
            ModuleCat.MonoidalCategory.whiskerRight_apply,
            ModuleCat.MonoidalCategory.leftUnitor_hom_apply, smul_eq_mul,
            ConcreteCategory.comp_apply]
    rw [hL', hR']
    have hcoeff :
        φ.hom (S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ))
          (S.map (SimplexCategory.subinterval 0 p (by omega)).op σ) u) =
        ψ.hom (S.ιChainComplex (R := ModuleCat.of ℝ ℝ)
          (S.map (SimplexCategory.subinterval 0 p (by omega)).op σ) (1 : ℝ)) * (u.down : ℝ) := by
      have hψ1 :
          ψ.hom (S.ιChainComplex (R := ModuleCat.of ℝ ℝ)
            (S.map (SimplexCategory.subinterval 0 p (by omega)).op σ) (1 : ℝ)) =
          1 * φ.hom (S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ))
            (S.map (SimplexCategory.subinterval 0 p (by omega)).op σ) (ULift.up 1)) :=
        realCochainToReal_ι X φ (S.map (SimplexCategory.subinterval 0 p (by omega)).op σ) 1
      rw [hψ1, one_mul, mul_comm, ← zsmul_eq_mul]
      have hu : u = u.down • ULift.up (1 : ℤ) := by
        cases u with | up m =>
        change ULift.up m = ULift.up (m * 1)
        rw [mul_one]
      conv_lhs => rw [hu, map_zsmul, map_zsmul]
    rw [hcoeff]
    exact (realChainIntEquiv S q).injective
      (by rw [LinearEquiv.apply_symm_apply, realChainIntEquiv_ι])

/-- Compatibility of the real-coefficient homology and cohomology change-of-scalars equivalences
with `TopCat.singularCap`: transferring the `ℤ`-cap product along `realCoeffHomologyEquiv` agrees
with capping in `ℝ`-modules along `realCoeffCohomologyEquiv` and `TauCeti.intToRealCoeff`. -/
theorem realCoeffHomologyEquiv_singularCap
    (X : TopCat.{0}) (p q n : ℕ) (h : p + q = n)
    (α : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℝ) p)
    (μ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) :
    realCoeffHomologyEquiv (TopCat.toSSet.obj X) q
      ((X.singularCap ℤ (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
          (ρ_ (ModuleCat.of ℤ ℝ)).hom p q n h α).hom μ) =
    (X.singularCap ℝ (λ_ (ModuleCat.of ℝ ℝ)).inv (λ_ (ModuleCat.of ℝ ℝ)).hom p q n h
      (realCoeffCohomologyEquiv X p α)).hom
      (realCoeffHomologyEquiv (TopCat.toSSet.obj X) n
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
          TauCeti.intToRealCoeff).app X).hom μ)) := by
  let S := TopCat.toSSet.obj X
  let fInt : S.chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟶ S.chainComplex (ModuleCat.of ℤ ℝ) :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map TauCeti.intToRealCoeff).app S
  obtain ⟨φ, rfl⟩ :=
    (X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ ℝ)).moduleCat_homologyπ_surjective p α
  obtain ⟨z, rfl⟩ :=
    (S.chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).moduleCat_homologyπ_surjective n μ
  let φ' : (X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).cycles p :=
    (X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).moduleCatCyclesMk
      (realCochainEquiv X p
        ((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          (ModuleCat.of ℤ ℝ)).iCycles p φ))
      ((ComplexShape.up ℕ).next p) rfl
      (by rw [realCochainEquiv_comm_d, HomologicalComplex.moduleCat_d_iCycles_apply, map_zero])
  have hα :
      realCoeffCohomologyEquiv X p
        (((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          (ModuleCat.of ℤ ℝ)).homologyπ p).hom φ) =
      ((X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).homologyπ p).hom φ' := by
    dsimp [realCoeffCohomologyEquiv, φ']
    exact mapHomologyOfChainEquiv_homologyπ p _ _ φ
  let z' : (S.chainComplex (ModuleCat.of ℝ ℝ)).cycles n :=
    (S.chainComplex (ModuleCat.of ℝ ℝ)).moduleCatCyclesMk
      ((realChainIntEquiv S n).symm
        ((fInt.f n).hom ((S.chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).iCycles n z)))
      ((ComplexShape.down ℕ).next n) rfl
      (by
        apply (realChainIntEquiv S ((ComplexShape.down ℕ).next n)).injective
        rw [map_zero, ← realChainIntEquiv_comm_d, LinearEquiv.apply_symm_apply,
          ← ConcreteCategory.comp_apply, fInt.comm, ConcreteCategory.comp_apply,
          HomologicalComplex.moduleCat_d_iCycles_apply, map_zero])
  have hμ :
      realCoeffHomologyEquiv S n
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map TauCeti.intToRealCoeff).app X).hom
          (((S.chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ n).hom z)) =
      ((S.chainComplex (ModuleCat.of ℝ ℝ)).homologyπ n).hom z' := by
    dsimp [realCoeffHomologyEquiv]
    change mapHomologyOfChainEquiv (K := S.chainComplex (ModuleCat.of ℤ ℝ))
        (L := S.chainComplex (ModuleCat.of ℝ ℝ)) n _ _
        ((HomologicalComplex.homologyMap fInt n).hom
          (((S.chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ n).hom z)) = _
    rw [HomologicalComplex.moduleCat_homologyMap_homologyπ]
    change mapHomologyOfChainEquiv (K := S.chainComplex (ModuleCat.of ℤ ℝ))
        (L := S.chainComplex (ModuleCat.of ℝ ℝ)) n _ _
        (((S.chainComplex (ModuleCat.of ℤ ℝ)).homologyπ n).hom _) = _
    rw [mapHomologyOfChainEquiv_homologyπ]
    congr 1
    apply (S.chainComplex (ModuleCat.of ℝ ℝ)).moduleCat_iCycles_injective n
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk,
      HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
    rfl
  have hcapL :
      ((X.singularCap ℤ (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
          (ρ_ (ModuleCat.of ℤ ℝ)).hom p q n h
          (((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
            (ModuleCat.of ℤ ℝ)).homologyπ p).hom φ)).hom
        (((S.chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ n).hom z)) =
      ((S.chainComplex (ModuleCat.of ℤ ℝ)).homologyπ q).hom
        ((TauCeti.ChainComplex.capCycles ℤ
          (X.alexanderWhitneyDiagonal (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv)
          (S.chainComplexPairing (ρ_ (ModuleCat.of ℤ ℝ)).hom) p q n h φ).hom z) :=
    congrArg (fun g ↦ g.hom z)
      (TopCat.singularCap_homologyπ X ℤ
        (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv (ρ_ (ModuleCat.of ℤ ℝ)).hom p q n h φ)
  have hcapR :
      ((X.singularCap ℝ (λ_ (ModuleCat.of ℝ ℝ)).inv (λ_ (ModuleCat.of ℝ ℝ)).hom p q n h
          (((X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).homologyπ p).hom
            φ')).hom
        (((S.chainComplex (ModuleCat.of ℝ ℝ)).homologyπ n).hom z')) =
      ((S.chainComplex (ModuleCat.of ℝ ℝ)).homologyπ q).hom
        ((TauCeti.ChainComplex.capCycles ℝ
          (X.alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℝ ℝ)).inv)
          (S.chainComplexPairing (λ_ (ModuleCat.of ℝ ℝ)).hom) p q n h φ').hom z') :=
    congrArg (fun g ↦ g.hom z')
      (TopCat.singularCap_homologyπ X ℝ
        (λ_ (ModuleCat.of ℝ ℝ)).inv (λ_ (ModuleCat.of ℝ ℝ)).hom p q n h φ')
  rw [hα, hμ, hcapL, hcapR]
  dsimp [realCoeffHomologyEquiv]
  rw [mapHomologyOfChainEquiv_homologyπ]
  congr 1
  apply (S.chainComplex (ModuleCat.of ℝ ℝ)).moduleCat_iCycles_injective q
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  have hiL :
      ((S.chainComplex (ModuleCat.of ℤ ℝ)).iCycles q).hom
        ((TauCeti.ChainComplex.capCycles ℤ
          (X.alexanderWhitneyDiagonal (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv)
          (S.chainComplexPairing (ρ_ (ModuleCat.of ℤ ℝ)).hom) p q n h φ).hom z) =
      (TauCeti.ChainComplex.capChain ℤ
        (X.alexanderWhitneyDiagonal (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv)
        (S.chainComplexPairing (ρ_ (ModuleCat.of ℤ ℝ)).hom) p q n h
        (((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          (ModuleCat.of ℤ ℝ)).iCycles p).hom φ)).hom
        (((S.chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).iCycles n).hom z) :=
    congrArg (fun g ↦ g.hom z)
      (TauCeti.ChainComplex.capCycles_i (k := ℤ)
        (X.alexanderWhitneyDiagonal (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv)
        (S.chainComplexPairing (ρ_ (ModuleCat.of ℤ ℝ)).hom) p q n h φ)
  have hiR :
      ((S.chainComplex (ModuleCat.of ℝ ℝ)).iCycles q).hom
        ((TauCeti.ChainComplex.capCycles ℝ
          (X.alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℝ ℝ)).inv)
          (S.chainComplexPairing (λ_ (ModuleCat.of ℝ ℝ)).hom) p q n h φ').hom z') =
      (TauCeti.ChainComplex.capChain ℝ
        (X.alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℝ ℝ)).inv)
        (S.chainComplexPairing (λ_ (ModuleCat.of ℝ ℝ)).hom) p q n h
        (((X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).iCycles p).hom
          φ')).hom
        (((S.chainComplex (ModuleCat.of ℝ ℝ)).iCycles n).hom z') :=
    congrArg (fun g ↦ g.hom z')
      (TauCeti.ChainComplex.capCycles_i (k := ℝ)
        (X.alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℝ ℝ)).inv)
        (S.chainComplexPairing (λ_ (ModuleCat.of ℝ ℝ)).hom) p q n h φ')
  have hφ' :
      ((X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).iCycles p).hom φ' =
        realCochainToReal X p
          (((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
            (ModuleCat.of ℤ ℝ)).iCycles p).hom φ) :=
    HomologicalComplex.iCycles_moduleCatCyclesMk ..
  have hz' :
      ((S.chainComplex (ModuleCat.of ℝ ℝ)).iCycles n).hom z' =
        (realChainIntEquiv S n).symm
          ((fInt.f n).hom (((S.chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).iCycles n).hom z)) :=
    HomologicalComplex.iCycles_moduleCatCyclesMk ..
  calc (realChainIntEquiv S q).symm
        (((S.chainComplex (ModuleCat.of ℤ ℝ)).iCycles q).hom
          ((TauCeti.ChainComplex.capCycles ℤ
            (X.alexanderWhitneyDiagonal (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv)
            (S.chainComplexPairing (ρ_ (ModuleCat.of ℤ ℝ)).hom) p q n h φ).hom z))
      = (realChainIntEquiv S q).symm
          ((TauCeti.ChainComplex.capChain ℤ
            (X.alexanderWhitneyDiagonal (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv)
            (S.chainComplexPairing (ρ_ (ModuleCat.of ℤ ℝ)).hom) p q n h
            (((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
              (ModuleCat.of ℤ ℝ)).iCycles p).hom φ)).hom
            (((S.chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).iCycles n).hom z)) :=
          congrArg (realChainIntEquiv S q).symm hiL
    _ = (TauCeti.ChainComplex.capChain ℝ
          (X.alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℝ ℝ)).inv)
          (S.chainComplexPairing (λ_ (ModuleCat.of ℝ ℝ)).hom) p q n h
          (realCochainToReal X p
            (((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
              (ModuleCat.of ℤ ℝ)).iCycles p).hom φ))).hom
          ((realChainIntEquiv S n).symm
            ((fInt.f n).hom
              (((S.chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).iCycles n).hom z))) :=
          realChainIntEquiv_symm_capChain X p q n h _ _
    _ = (TauCeti.ChainComplex.capChain ℝ
          (X.alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℝ ℝ)).inv)
          (S.chainComplexPairing (λ_ (ModuleCat.of ℝ ℝ)).hom) p q n h
          (((X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).iCycles p).hom
            φ')).hom
          (((S.chainComplex (ModuleCat.of ℝ ℝ)).iCycles n).hom z') := by
          rw [hφ', hz']
    _ = ((S.chainComplex (ModuleCat.of ℝ ℝ)).iCycles q).hom
          ((TauCeti.ChainComplex.capCycles ℝ
            (X.alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℝ ℝ)).inv)
            (S.chainComplexPairing (λ_ (ModuleCat.of ℝ ℝ)).hom) p q n h φ').hom z') :=
          hiR.symm

/-- **Poincaré duality with real coefficients for closed oriented manifolds (Hatcher 2002,
Theorem 3.30)**: for every compact Hausdorff oriented `n`-manifold `(M, o)` without boundary
modeled on `E` with `finrank ℝ E = n`, capping with `realCoeffFundamentalClass o hE` is bijective
in all complementary degrees `p + q = n`. Proved under standard Lean axioms from
`NoncompactPoincareDuality.bijective_dualityMap`. -/
theorem bijective_singularCapWith_realCoeffFundamentalClass
    {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {n : ℕ} (o : TauCeti.HomologicalOrientation M E n) (hE : finrank ℝ E = n)
    {p q : ℕ} (hpq : p + q = n) :
    Function.Bijective
      ((TopCat.of M).singularCapWith ℝ p q n hpq (realCoeffFundamentalClass o hE)) := by
  have hD : Function.Bijective (o.dualityMap hE (ModuleCat.of ℤ ℝ) p q hpq) :=
    PaperLib.AlgebraicTopology.Duality.NoncompactPoincareDuality.bijective_dualityMap hE o
      (ModuleCat.of ℤ ℝ) p q hpq
  have hcInv : Function.Bijective
      (TopCat.compactSupportCohomologyIsoOfCompactSpace (X := TopCat.of M)
        (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ) (M := ModuleCat.of ℤ ℝ) p).inv :=
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  have heH : Function.Bijective
      (realCoeffHomologyEquiv (TopCat.toSSet.obj (TopCat.of M)) q) :=
    (realCoeffHomologyEquiv (TopCat.toSSet.obj (TopCat.of M)) q).bijective
  have hcomp : Function.Bijective
      (((TopCat.of M).singularCapWith ℝ p q n hpq (realCoeffFundamentalClass o hE)) ∘
        (realCoeffCohomologyEquiv (TopCat.of M) p)) := by
    have heq :
        (((TopCat.of M).singularCapWith ℝ p q n hpq (realCoeffFundamentalClass o hE)) ∘
          (realCoeffCohomologyEquiv (TopCat.of M) p)) =
        (fun α ↦
          realCoeffHomologyEquiv (TopCat.toSSet.obj (TopCat.of M)) q
            ((o.dualityMap hE (ModuleCat.of ℤ ℝ) p q hpq).hom
              ((TopCat.compactSupportCohomologyIsoOfCompactSpace (X := TopCat.of M)
                (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ) (M := ModuleCat.of ℤ ℝ) p).inv.hom
                α))) := by
      funext α
      dsimp only [Function.comp_apply]
      rw [TauCeti.HomologicalOrientation.dualityMap_compactSupportCohomologyIsoOfCompactSpace_inv,
        TopCat.singularCapWith_apply, realCoeffFundamentalClass_def,
        TauCeti.HomologicalOrientation.realFundamentalClass_def]
      exact (realCoeffHomologyEquiv_singularCap (TopCat.of M) p q n hpq α
        (o.fundamentalClass hE)).symm
    rw [heq]
    exact heH.comp (hD.comp hcInv)
  have heC : Function.Bijective (realCoeffCohomologyEquiv (TopCat.of M) p) :=
    (realCoeffCohomologyEquiv (TopCat.of M) p).bijective
  exact (Function.Bijective.of_comp_iff _ heC).1 hcomp

end RealHomology

end PaperLib

end

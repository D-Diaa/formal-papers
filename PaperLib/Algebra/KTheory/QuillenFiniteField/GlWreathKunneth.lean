/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomDiag
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomTorus
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlWreathProd
public import PaperLib.RepresentationTheory.Homological.CupProduct.Ring

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Homology.Monoidal.Cup
import TauCeti.Algebra.Homology.Monoidal.Summand
import TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

/-!
# Canonical Cyclic Classes, Exact Slice Künneth Formula, and Top-Slice Multiplicativity

Using `diagProdDiagonal` from `GlWreathProd`, this module defines the canonical cyclic classes
`cyclicBasisClass ℓ t ∈ H^t(C_ℓ; ZMod ℓ)` with `(cyclicBasisClass ℓ (ℓ - 1))^d =
cyclicBasisClass ℓ ((ℓ - 1) * d)`, proves the exact slice Künneth identity
`diagCohomProj (t + q) s (pr_2^*(u_t) ⌣ pr_1^*(β)) = if s = t then β else 0`, the slice detection
criterion `α = 0 ↔ ∀ t ≤ n, diagCohomProj n t α = 0`, and top-slice multiplicativity.

## References

* K. S. Brown, *Cohomology of Groups*, Grad. Texts in Math. **87**, Springer, 1982, Ch. V.
* M. Nakaoka, *Homology of the infinite symmetric group*, Ann. of Math. (2) **73** (1961),
  229–257.
-/

public noncomputable section
open CategoryTheory Limits MonoidalCategory HomologicalComplex
open scoped BigOperators TensorProduct DirectSum
namespace PaperLib.Algebra.KTheory.QuillenFiniteField
section DiagProdKunneth
variable (k : Type) [CommRing k]

private def diagProdFstLin (G : Type) (ℓ : ℕ) (n : ℕ) :
    (CyclicTensorB (NormBar k G) ℓ n →₀ k) →ₗ[k] (NonDegTuple G n →₀ k) :=
  Finsupp.linearCombination k fun b : CyclicTensorB (NormBar k G) ℓ n ↦
    if h : b.1.val = 0 then Finsupp.single ((by omega : n - b.1.val = n) ▸ b.2.2) (1 : k)
    else 0

private lemma diagProdFstLin_equivariant (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (g : G × CyclicGrp ℓ) :
    (diagProdFstLin k G ℓ n).comp (diagProdRep k G ℓ n g) =
      (normBarRep k G n g.1).comp (diagProdFstLin k G ℓ n) := by
  refine Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring <| by
    rcases b with ⟨a, q', x⟩
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [diagProdRep_single]
    unfold diagProdFstLin
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul]
    dsimp only
    by_cases ha : a.val = 0
    · rw [dite_eq_left ha, dite_eq_left ha]
      change Finsupp.single _ 1 = (normBarMulLeftHom k G g.1).toLin n (Finsupp.single _ 1)
      rw [BasisHom.toLin_single, one_smul]
      congr 1
      have hcast : ∀ (m : ℕ) (hm : m = n) (y : NonDegTuple G m),
          (hm ▸ y.mulLeft g.1 : NonDegTuple G n) = (hm ▸ y).mulLeft g.1 := by
        rintro _ rfl _; rfl
      exact hcast _ _ x
    · rw [dite_eq_right ha, dite_eq_right ha, map_zero]

private lemma diagProdFstLin_comm (G : Type) (ℓ : ℕ) [NeZero ℓ] (j : ℕ)
    (b : CyclicTensorB (NormBar k G) ℓ (j + 1)) :
    diagProdFstLin k G ℓ j ((CyclicTensorBasis (NormBar k G) ℓ).diff j b) =
      (NormBar k G).diffLin j (diagProdFstLin k G ℓ (j + 1) (Finsupp.single b 1)) := by
  rcases b with ⟨⟨a, ha_lt⟩, q', x⟩
  unfold diagProdFstLin
  rw [Finsupp.linearCombination_single, one_smul]
  change (Finsupp.linearCombination k _)
      (cyclicTensorHoriz (NormBar k G) ℓ j ⟨⟨a, ha_lt⟩, (q', x)⟩ +
        cyclicTensorVert (NormBar k G) ℓ j ⟨⟨a, ha_lt⟩, (q', x)⟩) = _
  rw [map_add]
  have hH : (Finsupp.linearCombination k fun b : CyclicTensorB (NormBar k G) ℓ j ↦
        if h : b.1.val = 0 then Finsupp.single ((by omega : j - b.1.val = j) ▸ b.2.2) (1 : k)
        else 0)
      (cyclicTensorHoriz (NormBar k G) ℓ j ⟨⟨a, ha_lt⟩, (q', x)⟩) = 0 := by
    simp_rw [cyclicTensorHoriz_eq]
    by_cases ha : 0 < a
    · rw [dite_eq_left ha]
      split_ifs with hev
      · rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
          one_smul, sub_self]
      · rw [map_sum]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [Finsupp.linearCombination_single, one_smul]
        have hne : a - 1 ≠ 0 := fun h0 ↦ absurd Even.zero (by rwa [h0] at hev)
        rw [dite_eq_right hne]
    · rw [dite_eq_right ha, map_zero]
  rw [hH, zero_add]
  simp_rw [cyclicTensorVert_eq]
  cases a with
  | zero =>
    rw [dite_eq_left rfl, dite_eq_left (by omega : 0 < j + 1 - 0), pow_zero, one_zsmul,
      BasisComplex.diffLin_single, one_smul, Finsupp.sum, map_sum]
    refine (Finset.sum_congr rfl fun z _ ↦ ?_).trans (Finsupp.sum_single _)
    rw [Finsupp.linearCombination_single, dite_eq_left rfl, Finsupp.smul_single,
      smul_eq_mul, mul_one]
  | succ a' =>
    rw [dite_eq_right (Nat.succ_ne_zero a'), map_zero]
    by_cases ht : 0 < j + 1 - (a' + 1)
    · rw [dite_eq_left ht, map_zsmul, Finsupp.sum, map_sum,
        Finset.sum_eq_zero fun z _ ↦ by
          rw [Finsupp.linearCombination_single, dite_eq_right (Nat.succ_ne_zero a'), smul_zero],
        smul_zero]
    · rw [dite_eq_right ht, map_zero]

/-- Augmentation-preserving chain map `P_D ⟶ res_{pr_1}(P_G)` computing `pr_1^*`. -/
def diagProdFstChainMap (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] :
    (diagProdResolution k G ℓ).complex ⟶
      ((Rep.resFunctor (MonoidHom.fst G (CyclicGrp ℓ))).mapHomologicalComplex _).obj
        (normBarResolution k G).complex where
  f n := Rep.ofHom ⟨diagProdFstLin k G ℓ n, diagProdFstLin_equivariant k G ℓ n⟩
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
    rw [Functor.mapHomologicalComplex_obj_d, diagProdResolution_d, normBarResolution_d]
    change (NormBar k G).diffLin j (diagProdFstLin k G ℓ (j + 1) (Finsupp.single b 1)) =
      diagProdFstLin k G ℓ j
        ((CyclicTensorBasis (NormBar k G) ℓ).diffLin j (Finsupp.single b 1))
    rw [BasisComplex.diffLin_single, one_smul]
    exact (diagProdFstLin_comm k G ℓ j b).symm

theorem diagProdFstChainMap_aug (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] :
    (diagProdFstChainMap k G ℓ).f 0 ≫
        (Rep.resFunctor (MonoidHom.fst G (CyclicGrp ℓ))).map ((normBarResolution k G).π.f 0) =
      (diagProdResolution k G ℓ).π.f 0 := by
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
  rcases b with ⟨a, q', x⟩
  have ha0 : a.val = 0 := by have := a.isLt; omega
  dsimp only [diagProdFstChainMap]
  change (normBarContraction k G).augLin (diagProdFstLin k G ℓ 0 (Finsupp.single ⟨a, (q', x)⟩ 1)) =
    (cyclicTensorContraction (normBarContraction k G) ℓ).augLin (Finsupp.single ⟨a, (q', x)⟩ 1)
  unfold diagProdFstLin
  rw [Finsupp.linearCombination_single, one_smul, dite_eq_left ha0,
    BasisContraction.augLin_single, BasisContraction.augLin_single]
  simp

/-- Pure cyclic `t`-cocycle on `P_D` over `ZMod ℓ` evaluating to `1` on `a = t` and `0` else. -/
def diagCyclicCochain (G : Type) [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (t : ℕ) :
    (diagProdResolution (ZMod ℓ) G ℓ).complex.X t ⟶
      Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ) :=
  Rep.ofHom
    ⟨Finsupp.linearCombination (ZMod ℓ) fun b : CyclicTensorB (NormBar (ZMod ℓ) G) ℓ t ↦
        if b.1.val = t then (1 : ZMod ℓ) else 0,
      fun g ↦ Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring <| by
        change (Finsupp.linearCombination (ZMod ℓ) _)
            (diagProdRep (ZMod ℓ) G ℓ t g (Finsupp.single b 1)) =
          (Finsupp.linearCombination (ZMod ℓ) _) (Finsupp.single b 1)
        rw [diagProdRep_single, Finsupp.linearCombination_single,
          Finsupp.linearCombination_single, one_smul]⟩

theorem diagCyclicCochain_isCocycle (G : Type) [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (t : ℕ) :
    (diagProdResolution (ZMod ℓ) G ℓ).complex.d (t + 1) t ≫ diagCyclicCochain G ℓ t = 0 := by
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
  rcases b with ⟨a, q', x⟩
  rw [diagProdResolution_d]
  let f : (CyclicTensorB (NormBar (ZMod ℓ) G) ℓ t →₀ ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ :=
    Finsupp.linearCombination (ZMod ℓ) fun b : CyclicTensorB (NormBar (ZMod ℓ) G) ℓ t ↦
      if b.1.val = t then (1 : ZMod ℓ) else 0
  change f ((CyclicTensorBasis (NormBar (ZMod ℓ) G) ℓ).diffLin t (Finsupp.single ⟨a, (q', x)⟩ 1)) =
    0
  rw [BasisComplex.diffLin_single, one_smul]
  change f (cyclicTensorHoriz (NormBar (ZMod ℓ) G) ℓ t ⟨a, (q', x)⟩ +
      cyclicTensorVert (NormBar (ZMod ℓ) G) ℓ t ⟨a, (q', x)⟩) = 0
  rw [map_add]
  have hH : f (cyclicTensorHoriz (NormBar (ZMod ℓ) G) ℓ t ⟨a, (q', x)⟩) = 0 :=
    diagProd_cochain_horiz_eq_zero (G := G) ℓ t (diagCyclicCochain G ℓ t) ⟨a, (q', x)⟩
  rw [hH, zero_add]
  simp_rw [cyclicTensorVert_eq]
  by_cases ht : 0 < t + 1 - a.val
  · rw [dite_eq_left ht, map_zsmul]
    by_cases hat : a.val = t
    · have h1 : t + 1 - a.val = 1 := by omega
      have hstep : ∀ (m : ℕ) (_hm1 : t + 1 - a.val = m + 1) (hm2 : m = t - a.val) (_hm3 : m = 0)
          (y : NonDegTuple G (m + 1)),
          f (((NormBar (ZMod ℓ) G).diff m y).sum fun z c ↦
            Finsupp.single (⟨⟨a.val, by omega⟩, (q', hm2 ▸ z)⟩ :
              CyclicTensorB (NormBar (ZMod ℓ) G) ℓ t) c) = 0 := by
        rintro _ _ hm2 rfl y
        rw [Finsupp.sum, map_sum]
        have heval : ∀ z ∈ ((NormBar (ZMod ℓ) G).diff 0 y).support,
            f (Finsupp.single (⟨⟨a.val, by omega⟩, (q', hm2 ▸ z)⟩ :
              CyclicTensorB (NormBar (ZMod ℓ) G) ℓ t) (((NormBar (ZMod ℓ) G).diff 0 y) z)) =
            (((NormBar (ZMod ℓ) G).diff 0 y) z) * (normBarContraction (ZMod ℓ) G).aug z := fun z _ ↦
              by
          dsimp only [f]
          rw [Finsupp.linearCombination_single, ite_eq_left hat]; rfl
        rw [Finset.sum_congr rfl heval]
        exact (normBarContraction (ZMod ℓ) G).aug_diff y
      rw [hstep (t + 1 - a.val - 1) (by omega) (by omega) (by omega) _, smul_zero]
    · rw [Finsupp.sum, map_sum,
        Finset.sum_eq_zero fun z _ ↦ by
          dsimp only [f]; rw [Finsupp.linearCombination_single, ite_eq_right hat, smul_zero],
        smul_zero]
  · rw [dite_eq_right ht, map_zero]

/-- Canonical nonzero basis class `u_t ∈ H^t(C_ℓ; ZMod ℓ)` defined from `diagCyclicCochain` on
`PUnit × C_ℓ ≃* C_ℓ`. -/
def cyclicBasisClass (ℓ : ℕ) [Fact ℓ.Prime] (t : ℕ) :
    groupCohomology (Rep.trivial (ZMod ℓ) (CyclicGrp ℓ) (ZMod ℓ)) t :=
  let C_U := (diagProdResolution (ZMod ℓ) PUnit ℓ).complex.linearYonedaObj (ZMod ℓ)
    (Rep.trivial (ZMod ℓ) (PUnit × CyclicGrp ℓ) (ZMod ℓ))
  let cls : groupCohomology (Rep.trivial (ZMod ℓ) (PUnit × CyclicGrp ℓ) (ZMod ℓ)) t :=
    (groupCohomologyIso _ t (diagProdResolution (ZMod ℓ) PUnit ℓ)).inv
      (C_U.homologyπ t (C_U.cyclesMk (diagCyclicCochain PUnit ℓ t) (t + 1) (by simp)
        (diagCyclicCochain_isCocycle PUnit ℓ t)))
  groupCohomology.map (MonoidHom.inr PUnit (CyclicGrp ℓ))
    (𝟙 (Rep.trivial (ZMod ℓ) (CyclicGrp ℓ) (ZMod ℓ))) t cls

private def diagProdSndPUnitLin (G : Type) (ℓ : ℕ) (n : ℕ) :
    (CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n →₀ ZMod ℓ) →ₗ[ZMod ℓ]
      (CyclicTensorB (NormBar (ZMod ℓ) PUnit) ℓ n →₀ ZMod ℓ) :=
  Finsupp.linearCombination (ZMod ℓ) fun b : CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n ↦
    if h : b.1.val = n then
      Finsupp.single (⟨b.1, (b.2.1, ⟨fun _ ↦ PUnit.unit, fun i ↦ by
        have h0 : n - b.1.val = 0 := by omega
        rw [h0] at i; exact Fin.elim0 i⟩)⟩ :
        CyclicTensorB (NormBar (ZMod ℓ) PUnit) ℓ n) (1 : ZMod ℓ)
    else 0

private lemma diagProdSndPUnitLin_equivariant (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (g : G × CyclicGrp ℓ) :
    let φ : G × CyclicGrp ℓ →* PUnit × CyclicGrp ℓ :=
      (MonoidHom.inr PUnit (CyclicGrp ℓ)).comp (MonoidHom.snd G (CyclicGrp ℓ))
    (diagProdSndPUnitLin G ℓ n).comp (diagProdRep (ZMod ℓ) G ℓ n g) =
      (diagProdRep (ZMod ℓ) PUnit ℓ n (φ g)).comp (diagProdSndPUnitLin G ℓ n) := by
  intro φ
  refine Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring <| by
    rcases b with ⟨a, q', x⟩
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [diagProdRep_single]
    unfold diagProdSndPUnitLin
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul]
    dsimp only
    by_cases ha : a.val = n
    · rw [dite_eq_left ha, dite_eq_left ha, diagProdRep_single]
      dsimp only; rfl
    · rw [dite_eq_right ha, dite_eq_right ha, map_zero]

private def diagProdSndPUnitChainMap (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] :
    let φ : G × CyclicGrp ℓ →* PUnit × CyclicGrp ℓ :=
      (MonoidHom.inr PUnit (CyclicGrp ℓ)).comp (MonoidHom.snd G (CyclicGrp ℓ))
    (diagProdResolution (ZMod ℓ) G ℓ).complex ⟶
      ((Rep.resFunctor φ).mapHomologicalComplex _).obj
        (diagProdResolution (ZMod ℓ) PUnit ℓ).complex where
  f n := Rep.ofHom ⟨diagProdSndPUnitLin G ℓ n, diagProdSndPUnitLin_equivariant G ℓ n⟩
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
    rcases b with ⟨a, q', x⟩
    rw [Functor.mapHomologicalComplex_obj_d, diagProdResolution_d, diagProdResolution_d]
    change (CyclicTensorBasis (NormBar (ZMod ℓ) PUnit) ℓ).diffLin j
        (diagProdSndPUnitLin G ℓ (j + 1) (Finsupp.single ⟨a, (q', x)⟩ 1)) =
      diagProdSndPUnitLin G ℓ j
        ((CyclicTensorBasis (NormBar (ZMod ℓ) G) ℓ).diffLin j (Finsupp.single ⟨a, (q', x)⟩ 1))
    symm
    unfold diagProdSndPUnitLin
    rw [BasisComplex.diffLin_single, Finsupp.linearCombination_single, one_smul, one_smul]
    change (Finsupp.linearCombination (ZMod ℓ) _)
        (cyclicTensorHoriz (NormBar (ZMod ℓ) G) ℓ j ⟨a, (q', x)⟩ +
          cyclicTensorVert (NormBar (ZMod ℓ) G) ℓ j ⟨a, (q', x)⟩) = _
    rw [map_add]
    by_cases ha : a.val = j + 1
    · rw [dite_eq_left ha, BasisComplex.diffLin_single, one_smul]
      change _ = cyclicTensorHoriz (NormBar (ZMod ℓ) PUnit) ℓ j _ +
        cyclicTensorVert (NormBar (ZMod ℓ) PUnit) ℓ j _
      have hV_zero : ∀ {B : BasisComplex (ZMod ℓ)} (y : B.B (j + 1 - a.val)),
          cyclicTensorVert B ℓ j ⟨a, (q', y)⟩ = 0 := fun y ↦ by
        simp_rw [cyclicTensorVert_eq]; rw [dite_eq_right (by omega)]
      rw [hV_zero, hV_zero, map_zero, add_zero, add_zero]
      simp_rw [cyclicTensorHoriz_eq]
      rw [dite_eq_left (by omega : 0 < a.val), dite_eq_left (by omega : 0 < a.val)]
      split_ifs
      · rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
          one_smul, one_smul]
        dsimp only
        rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      · rw [map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finsupp.linearCombination_single, one_smul]; dsimp only; rw [dite_eq_left (by omega)]
    · rw [dite_eq_right ha, map_zero]
      have hH0 : diagProdSndPUnitLin G ℓ j
          (cyclicTensorHoriz (NormBar (ZMod ℓ) G) ℓ j ⟨a, (q', x)⟩) = 0 := by
        simp_rw [cyclicTensorHoriz_eq]; unfold diagProdSndPUnitLin; dsimp only
        by_cases hpos : 0 < a.val
        · rw [dite_eq_left hpos]
          have hne : a.val - 1 ≠ j := by omega
          split_ifs
          · rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
              one_smul, one_smul, dite_eq_right hne, dite_eq_right hne, sub_self]
          · rw [map_sum]; refine Finset.sum_eq_zero fun r _ ↦ by
              rw [Finsupp.linearCombination_single, one_smul, dite_eq_right hne]
        · rw [dite_eq_right hpos, map_zero]
      change diagProdSndPUnitLin G ℓ j _ + diagProdSndPUnitLin G ℓ j _ = 0
      rw [hH0, zero_add]
      simp_rw [cyclicTensorVert_eq]
      have ht : 0 < j + 1 - a.val := by have := a.isLt; omega
      rw [dite_eq_left ht, map_zsmul]
      by_cases haj : a.val = j
      · have hstep : ∀ (m : ℕ) (_hm1 : j + 1 - a.val = m + 1) (hm2 : m = j - a.val) (_hm3 : m = 0)
            (y : NonDegTuple G (m + 1)),
            diagProdSndPUnitLin G ℓ j (((NormBar (ZMod ℓ) G).diff m y).sum fun z c ↦
              Finsupp.single (⟨⟨a.val, by omega⟩, (q', hm2 ▸ z)⟩ :
                CyclicTensorB (NormBar (ZMod ℓ) G) ℓ j) c) = 0 := by
          rintro _ _ hm2 rfl y
          rw [Finsupp.sum, map_sum]
          let e0 : CyclicTensorB (NormBar (ZMod ℓ) PUnit) ℓ j :=
            ⟨⟨a.val, by omega⟩, (q', ⟨fun _ ↦ PUnit.unit, fun i ↦ by
              have h0 : j - a.val = 0 := by omega
              rw [h0] at i; exact Fin.elim0 i⟩)⟩
          have h1 : ∀ z ∈ ((NormBar (ZMod ℓ) G).diff 0 y).support,
              diagProdSndPUnitLin G ℓ j
                (Finsupp.single (⟨⟨a.val, by omega⟩, (q', hm2 ▸ z)⟩ :
                  CyclicTensorB (NormBar (ZMod ℓ) G) ℓ j)
                  (((NormBar (ZMod ℓ) G).diff 0 y) z)) =
              (((NormBar (ZMod ℓ) G).diff 0 y) z * (normBarContraction (ZMod ℓ) G).aug z) •
                Finsupp.single e0 (1 : ZMod ℓ) := fun z _ ↦ by
            unfold diagProdSndPUnitLin
            rw [Finsupp.linearCombination_single, dite_eq_left haj]
            simp [e0]
          rw [Finset.sum_congr rfl h1, ← Finset.sum_smul]
          change (((NormBar (ZMod ℓ) G).diff 0 y).sum fun z c ↦
            c * (normBarContraction (ZMod ℓ) G).aug z) • Finsupp.single e0 (1 : ZMod ℓ) = 0
          rw [(normBarContraction (ZMod ℓ) G).aug_diff y, zero_smul]
        rw [hstep (j + 1 - a.val - 1) (by omega) (by omega) (by omega) _, smul_zero]
      · have h0 : ∀ (m : ℕ) (hm1 : j + 1 - a.val = m + 1) (hm2 : m = j - a.val)
            (y : NonDegTuple G (m + 1)),
            diagProdSndPUnitLin G ℓ j (((NormBar (ZMod ℓ) G).diff m y).sum fun z c ↦
              Finsupp.single (⟨⟨a.val, by omega⟩, (q', hm2 ▸ z)⟩ :
                CyclicTensorB (NormBar (ZMod ℓ) G) ℓ j) c) = 0 := by
          intro m _ hm2 y
          rw [Finsupp.sum, map_sum]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          unfold diagProdSndPUnitLin
          rw [Finsupp.linearCombination_single, dite_eq_right haj, smul_zero]
        rw [h0 (j + 1 - a.val - 1) (by omega) (by omega) _, smul_zero]

/-- Pullback of `cyclicBasisClass ℓ t` along `pr_2 : G × C_ℓ →* C_ℓ` is represented on `P_D(G)` by
`diagCyclicCochain G ℓ t`. -/
theorem pullback_snd_cyclicBasisClass (G : Type) [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (t : ℕ) :
    (groupCohomologyIso (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ)) t
        (diagProdResolution (ZMod ℓ) G ℓ)).hom
      (groupCohomology.map (MonoidHom.snd G (CyclicGrp ℓ))
        (𝟙 (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))) t (cyclicBasisClass ℓ t)) =
    ((diagProdResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ)
      (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))).homologyπ t
      (((diagProdResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ)
        (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))).cyclesMk
        (diagCyclicCochain G ℓ t) (t + 1) (by simp) (diagCyclicCochain_isCocycle G ℓ t)) := by
  let φ : G × CyclicGrp ℓ →* PUnit × CyclicGrp ℓ :=
    (MonoidHom.inr PUnit (CyclicGrp ℓ)).comp (MonoidHom.snd G (CyclicGrp ℓ))
  let α := diagProdSndPUnitChainMap G ℓ
  have hα_aug : α.f 0 ≫ (Rep.resFunctor φ).map ((diagProdResolution (ZMod ℓ) PUnit ℓ).π.f 0) =
      (diagProdResolution (ZMod ℓ) G ℓ).π.f 0 := by
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
    rcases b with ⟨a, q', x⟩
    have ha0 : a.val = 0 := by have := a.isLt; omega
    dsimp only [α, diagProdSndPUnitChainMap]
    change (cyclicTensorContraction (normBarContraction (ZMod ℓ) PUnit) ℓ).augLin
        (diagProdSndPUnitLin G ℓ 0 (Finsupp.single ⟨a, (q', x)⟩ 1)) =
      (cyclicTensorContraction (normBarContraction (ZMod ℓ) G) ℓ).augLin (Finsupp.single _ 1)
    unfold diagProdSndPUnitLin
    rw [Finsupp.linearCombination_single, one_smul, dite_eq_left ha0,
      BasisContraction.augLin_single, BasisContraction.augLin_single]
    simp
  unfold cyclicBasisClass
  let ψ := trivialResId ℓ φ
  have hcomp : groupCohomology.map (MonoidHom.inr PUnit (CyclicGrp ℓ))
        (trivialResId ℓ (MonoidHom.inr PUnit (CyclicGrp ℓ))) t ≫
      groupCohomology.map (MonoidHom.snd G (CyclicGrp ℓ))
        (trivialResId ℓ (MonoidHom.snd G (CyclicGrp ℓ))) t =
      groupCohomology.map φ ψ t :=
    (groupCohomology.map_comp _ _ _ _ t).symm.trans
      (groupCohomology.map_congr rfl (by ext; rfl) t)
  let T_U := Rep.trivial (ZMod ℓ) (PUnit × CyclicGrp ℓ) (ZMod ℓ)
  let T_D := Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ)
  let P_U := diagProdResolution (ZMod ℓ) PUnit ℓ
  let P_D := diagProdResolution (ZMod ℓ) G ℓ
  let C_U := P_U.complex.linearYonedaObj (ZMod ℓ) T_U
  let C_D := P_D.complex.linearYonedaObj (ZMod ℓ) T_D
  let cycU : C_U.cycles t := C_U.cyclesMk (diagCyclicCochain PUnit ℓ t) (t + 1) (by simp)
    (diagCyclicCochain_isCocycle PUnit ℓ t)
  let cycD : C_D.cycles t := C_D.cyclesMk (diagCyclicCochain G ℓ t) (t + 1) (by simp)
    (diagCyclicCochain_isCocycle G ℓ t)
  change (groupCohomologyIso T_D t P_D).hom
    ((groupCohomology.map (MonoidHom.inr PUnit (CyclicGrp ℓ))
        (trivialResId ℓ (MonoidHom.inr PUnit (CyclicGrp ℓ))) t ≫
      groupCohomology.map (MonoidHom.snd G (CyclicGrp ℓ))
        (trivialResId ℓ (MonoidHom.snd G (CyclicGrp ℓ))) t)
      ((groupCohomologyIso T_U t P_U).inv (C_U.homologyπ t cycU))) = C_D.homologyπ t cycD
  rw [hcomp]
  have hnat := ConcreteCategory.congr_hom
    (φ.groupCohomologyIso_hom_naturality ψ P_D P_U α hα_aug t)
    ((groupCohomologyIso T_U t P_U).inv (C_U.homologyπ t cycU))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
  rw [hnat, Iso.inv_hom_id_apply]
  have hπ := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (φ.linearYonedaObjMap ψ α) t) cycU
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hπ
  rw [hπ]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  have hci := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (φ.linearYonedaObjMap ψ α) t) cycU
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hci
  have hiU : C_U.iCycles t cycU = diagCyclicCochain PUnit ℓ t := C_U.i_cyclesMk _ _ _ _
  have hiD : C_D.iCycles t cycD = diagCyclicCochain G ℓ t := C_D.i_cyclesMk _ _ _ _
  rw [hci, hiU, hiD, MonoidHom.linearYonedaObjMap_f_apply]
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
  rcases b with ⟨a, q', x⟩
  change (diagCyclicCochain PUnit ℓ t).hom
      (diagProdSndPUnitLin G ℓ t (Finsupp.single ⟨a, (q', x)⟩ 1)) =
    (diagCyclicCochain G ℓ t).hom (Finsupp.single ⟨a, (q', x)⟩ 1)
  unfold diagProdSndPUnitLin
  rw [Finsupp.linearCombination_single, one_smul]
  by_cases ha : a.val = t
  · rw [dite_eq_left ha]
    change (Finsupp.linearCombination (ZMod ℓ) _ (Finsupp.single _ 1)) =
      (Finsupp.linearCombination (ZMod ℓ) _ (Finsupp.single _ 1))
    simp [ha]
  · rw [dite_eq_right ha]
    have hL : (diagCyclicCochain PUnit ℓ t).hom (0 : P_U.complex.X t) = 0 := map_zero _
    refine hL.trans ?_
    symm; change (Finsupp.linearCombination (ZMod ℓ) _ (Finsupp.single _ 1)) = 0
    simp [ha]

/-- **Exact Slice Evaluation of Künneth Products**:
`diagCohomProj (t + q) s (pr_2^*(cyclicBasisClass ℓ t) ⌣ pr_1^*(β)) = if s = t then β else 0`. -/
theorem diagCohomProj_cup_cyclicBasis_fst (G : Type) [Group G] (ℓ : ℕ) [Fact ℓ.Prime]
    (t q s : ℕ) (hs : s ≤ t + q)
    (β : groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) q) :
    diagCohomProj G ℓ (t + q) s hs
        (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) t q (t + q) rfl
          (groupCohomology.map (MonoidHom.snd G (CyclicGrp ℓ))
            (𝟙 (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))) t (cyclicBasisClass ℓ t))
          (groupCohomology.map (MonoidHom.fst G (CyclicGrp ℓ))
            (𝟙 (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))) q β)) =
      if h : s = t then (by omega : q = t + q - s) ▸ β else 0 := by
  let T_D := Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ)
  let T_G := Rep.trivial (ZMod ℓ) G (ZMod ℓ)
  let P_D := diagProdResolution (ZMod ℓ) G ℓ
  let P_G := normBarResolution (ZMod ℓ) G
  let C_D := P_D.complex.linearYonedaObj (ZMod ℓ) T_D
  let C_G := P_G.complex.linearYonedaObj (ZMod ℓ) T_G
  obtain ⟨v, hv⟩ := HomologicalComplex.moduleCat_homologyπ_surjective C_G q
    ((groupCohomologyIso T_G q P_G).hom β)
  have hβ_eq : β = (groupCohomologyIso T_G q P_G).inv (C_G.homologyπ q v) := by
    rw [hv, Iso.hom_inv_id_apply]
  let ψ_fst := trivialResId ℓ (MonoidHom.fst G (CyclicGrp ℓ))
  let z_fst : C_D.cycles q := HomologicalComplex.cyclesMap
    ((MonoidHom.fst G (CyclicGrp ℓ)).linearYonedaObjMap ψ_fst
      (diagProdFstChainMap (ZMod ℓ) G ℓ)) q v
  have hfst_eq : (groupCohomologyIso T_D q P_D).hom
      (groupCohomology.map (MonoidHom.fst G (CyclicGrp ℓ)) (𝟙 T_D) q β) =
      C_D.homologyπ q z_fst := by
    have hnat := ConcreteCategory.congr_hom
      ((MonoidHom.fst G (CyclicGrp ℓ)).groupCohomologyIso_hom_naturality ψ_fst
        P_D P_G (diagProdFstChainMap (ZMod ℓ) G ℓ) (diagProdFstChainMap_aug (ZMod ℓ) G ℓ) q) β
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
    change (groupCohomologyIso T_D q P_D).hom
      (groupCohomology.map (MonoidHom.fst G (CyclicGrp ℓ)) ψ_fst q β) = _
    rw [hnat, ← hv]
    have hπ := ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality
        ((MonoidHom.fst G (CyclicGrp ℓ)).linearYonedaObjMap ψ_fst
          (diagProdFstChainMap (ZMod ℓ) G ℓ)) q) v
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hπ
    exact hπ
  let z_cyc : C_D.cycles t := C_D.cyclesMk (diagCyclicCochain G ℓ t) (t + 1) (by simp)
    (diagCyclicCochain_isCocycle G ℓ t)
  let z_cup : C_D.cycles (t + q) :=
    TauCeti.ChainComplex.cupCycles (ZMod ℓ) (diagProdDiagonal (ZMod ℓ) G ℓ)
      (trivialPairing (ZMod ℓ) (G × CyclicGrp ℓ)) t q (t + q) rfl z_cyc z_fst
  have hcup := groupCohomologyIso_trivialCup_eq_cup P_D (diagProdDiagonal (ZMod ℓ) G ℓ)
    (diagProdDiagonal_aug (ZMod ℓ) G ℓ) t q (t + q) rfl
    (groupCohomology.map (MonoidHom.snd G (CyclicGrp ℓ)) (𝟙 T_D) t (cyclicBasisClass ℓ t))
    (groupCohomology.map (MonoidHom.fst G (CyclicGrp ℓ)) (𝟙 T_D) q β)
  rw [pullback_snd_cyclicBasisClass G ℓ t, hfst_eq, TauCeti.ChainComplex.cup_homologyπ] at hcup
  have hcls : groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) t q (t + q) rfl
        (groupCohomology.map (MonoidHom.snd G (CyclicGrp ℓ)) (𝟙 T_D) t (cyclicBasisClass ℓ t))
        (groupCohomology.map (MonoidHom.fst G (CyclicGrp ℓ)) (𝟙 T_D) q β) =
      (groupCohomologyIso T_D (t + q) P_D).inv (C_D.homologyπ (t + q) z_cup) := by
    rw [hcup, Iso.hom_inv_id_apply]
  rw [hcls, diagCohomProj_apply_homologyπ]
  let z_out : C_G.cycles (t + q - s) :=
    ShortComplex.cyclesMap (diagSliceShortHom G ℓ (t + q) s hs) z_cup
  have hz_eval : ∀ x : NonDegTuple G (t + q - s),
      (C_G.iCycles (t + q - s) z_out).hom (Finsupp.single x 1) =
      if h : s = t then
        (C_G.iCycles q v).hom (Finsupp.single ((by omega : t + q - s = q) ▸ x) 1)
      else 0 := fun x ↦ by
    have hsci : C_G.iCycles (t + q - s) z_out =
        diagSliceMap G ℓ (t + q) s hs (C_D.iCycles (t + q) z_cup) := by
      have h := ConcreteCategory.congr_hom
        (ShortComplex.cyclesMap_i (diagSliceShortHom G ℓ (t + q) s hs)) z_cup
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
      exact h.trans (by rw [diagSliceShortHom_τ₂]; rfl)
    rw [hsci]
    let f_cyc : P_D.complex.X t ⟶ T_D := C_D.iCycles t z_cyc
    let f_fst : P_D.complex.X q ⟶ T_D := C_D.iCycles q z_fst
    have hcup_i : C_D.iCycles (t + q) z_cup =
        (diagProdDiagonal (ZMod ℓ) G ℓ).f (t + q) ≫
          TauCeti.ChainComplex.tensorCochain (trivialPairing (ZMod ℓ) (G × CyclicGrp ℓ))
            f_cyc f_fst (t + q) := by
      dsimp only [z_cup, f_cyc, f_fst, C_D, P_D, T_D]
      rw [TauCeti.ChainComplex.iCycles_cupCycles]
      exact TauCeti.ChainComplex.cupCochain_apply (diagProdDiagonal (ZMod ℓ) G ℓ)
        (trivialPairing (ZMod ℓ) (G × CyclicGrp ℓ)) t q (t + q) rfl _ _
    rw [diagSliceMap_single, hcup_i]
    change (TauCeti.ChainComplex.tensorCochain (trivialPairing (ZMod ℓ) (G × CyclicGrp ℓ))
        f_cyc f_fst (t + q)).hom
      ((Finsupp.linearCombination (ZMod ℓ) (diagProdDiagTerm (ZMod ℓ) G ℓ (t + q)))
        (Finsupp.single ⟨⟨s, by omega⟩, (1, x)⟩ 1)) = _
    rw [Finsupp.linearCombination_single, one_smul]
    simp_rw [diagProdDiagTerm_eq]
    rw [map_sum]
    have htc : ∀ (k1 k2 : ℕ) (hk1 : k1 = t) (hk2 : k2 = q) (hsum : k1 + k2 = t + q)
        (z1 : (diagProdResolution (ZMod ℓ) G ℓ).complex.X k1)
        (z2 : (diagProdResolution (ZMod ℓ) G ℓ).complex.X k2),
        (TauCeti.ChainComplex.tensorCochain (trivialPairing (ZMod ℓ) (G × CyclicGrp ℓ))
          f_cyc f_fst (t + q)).hom
          ((ιTensorObj (diagProdResolution (ZMod ℓ) G ℓ).complex
            (diagProdResolution (ZMod ℓ) G ℓ).complex k1 k2 (t + q) hsum).hom
            (z1 ⊗ₜ[ZMod ℓ] z2)) =
        f_cyc.hom (hk1 ▸ z1) * f_fst.hom (hk2 ▸ z2) := by
      rintro k1 k2 rfl rfl hsum z1 z2
      have h0 := congrArg (fun φ ↦ φ.hom (z1 ⊗ₜ[ZMod ℓ] z2))
        (TauCeti.ChainComplex.ιTensorObj_tensorCochain
          (trivialPairing (ZMod ℓ) (G × CyclicGrp ℓ)) f_cyc f_fst (k1 + k2) hsum)
      rw [Rep.hom_comp, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
        Representation.IntertwiningMap.comp_apply, Rep.hom_tensorHom] at h0
      change _ = (trivialPairing (ZMod ℓ) (G × CyclicGrp ℓ)).hom
        (TensorProduct.map _ _ (z1 ⊗ₜ[ZMod ℓ] z2)) at h0
      rw [TensorProduct.map_tmul, trivialPairing_apply] at h0
      exact h0
    have hi_cyc : f_cyc = diagCyclicCochain G ℓ t := C_D.i_cyclesMk _ _ _ _
    have hi_fst : f_fst =
        ((MonoidHom.fst G (CyclicGrp ℓ)).linearYonedaObjMap ψ_fst
          (diagProdFstChainMap (ZMod ℓ) G ℓ)).f q (C_G.iCycles q v) := by
      have h := ConcreteCategory.congr_hom
        (HomologicalComplex.cyclesMap_i
          ((MonoidHom.fst G (CyclicGrp ℓ)).linearYonedaObjMap ψ_fst
            (diagProdFstChainMap (ZMod ℓ) G ℓ)) q) v
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h; exact h
    trans ∑ a : Fin (s + 1), if ha : a.val = t ∧ s = t then
        (C_G.iCycles q v).hom (Finsupp.single ((by omega : t + q - s = q) ▸ x) 1) else 0
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_sum]
      trans ∑ p : Fin (t + q - s + 1), if hcond : a.val = t ∧ p.val = 0 ∧ s = t then
          (C_G.iCycles q v).hom (Finsupp.single ((by omega : t + q - s = q) ▸ x) 1) else 0
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [map_zsmul, map_list_sum]
        by_cases hdeg : a.val + p.val = t
        · have hq' : t + q - (a.val + p.val) = q := by omega
          have heval : ∀ uv : CyclicGrp ℓ × CyclicGrp ℓ,
              (TauCeti.ChainComplex.tensorCochain (trivialPairing (ZMod ℓ) (G × CyclicGrp ℓ))
                f_cyc f_fst (t + q)).hom
                ((ιTensorObj (diagProdResolution (ZMod ℓ) G ℓ).complex
                  (diagProdResolution (ZMod ℓ) G ℓ).complex
                  (a.val + p.val) (t + q - (a.val + p.val)) (t + q)
                  (by have := a.isLt; have := p.isLt; omega)).hom
                  ((Finsupp.single (⟨⟨a.val, by omega⟩,
                      (1 * uv.1, (by omega : p.val = a.val + p.val - a.val) ▸
                        frontNonDeg p x)⟩ :
                      CyclicTensorB (NormBar (ZMod ℓ) G) ℓ (a.val + p.val)) (1 : ZMod ℓ) :
                      (diagProdResolution (ZMod ℓ) G ℓ).complex.X (a.val + p.val)) ⊗ₜ[ZMod ℓ]
                   (Finsupp.single (⟨⟨s - a.val, by have := a.isLt; have := p.isLt; omega⟩,
                      (1 * uv.2, (by have := a.isLt; have := p.isLt; omega : t + q - s - p.val =
                        t + q - (a.val + p.val) - (s - a.val)) ▸
                        backNonDeg p x)⟩ :
                      CyclicTensorB (NormBar (ZMod ℓ) G) ℓ (t + q - (a.val + p.val)))
                      (1 : ZMod ℓ) :
                      (diagProdResolution (ZMod ℓ) G ℓ).complex.X (t + q - (a.val + p.val))))) =
              if hcond : a.val = t ∧ p.val = 0 ∧ s = t then
                (C_G.iCycles q v).hom (Finsupp.single ((by omega : t + q - s = q) ▸ x) 1)
              else 0 := fun uv ↦ by
            refine (htc (a.val + p.val) (t + q - (a.val + p.val)) hdeg hq' _ _ _).trans ?_
            have hi_fst' : f_fst = (diagProdFstChainMap (ZMod ℓ) G ℓ).f q ≫
                (Rep.resFunctor (MonoidHom.fst G (CyclicGrp ℓ))).map (C_G.iCycles q v) ≫
                  ψ_fst := hi_fst.trans (MonoidHom.linearYonedaObjMap_f_apply _ _ _ _ _)
            have hval1 : ∀ (m : ℕ) (hm : m = t) (y : NonDegTuple G (m - a.val))
                (ha_lt : a.val < m + 1),
                (diagCyclicCochain G ℓ t).hom (hm ▸ (Finsupp.single (⟨⟨a.val, ha_lt⟩,
                  (1 * uv.1, y)⟩ : CyclicTensorB (NormBar (ZMod ℓ) G) ℓ m) (1 : ZMod ℓ) :
                  (diagProdResolution (ZMod ℓ) G ℓ).complex.X m)) =
                if a.val = t then 1 else 0 := by
              rintro _ rfl y ha_lt
              change (Finsupp.linearCombination (ZMod ℓ) _) (Finsupp.single _ 1) = _
              rw [Finsupp.linearCombination_single, one_smul]
            have hval2 : ∀ (m : ℕ) (hm : m = q) (y : NonDegTuple G (m - (s - a.val)))
                (hsa_lt : s - a.val < m + 1)
                (_hy : ∀ (h0 : s - a.val = 0),
                  ((by omega : m - (s - a.val) = q) ▸ y) =
                    (by omega : t + q - s - p.val = q) ▸ backNonDeg p x),
                ((diagProdFstChainMap (ZMod ℓ) G ℓ).f q ≫
                  (Rep.resFunctor (MonoidHom.fst G (CyclicGrp ℓ))).map (C_G.iCycles q v) ≫
                    ψ_fst).hom
                  (hm ▸ (Finsupp.single (⟨⟨s - a.val, hsa_lt⟩, (1 * uv.2, y)⟩ :
                    CyclicTensorB (NormBar (ZMod ℓ) G) ℓ m) (1 : ZMod ℓ) :
                    (diagProdResolution (ZMod ℓ) G ℓ).complex.X m)) =
                if h0 : s - a.val = 0 then
                  (C_G.iCycles q v).hom (Finsupp.single
                    ((by omega : t + q - s - p.val = q) ▸ backNonDeg p x) 1)
                else 0 := by
              rintro m rfl y hsa_lt hy
              let fv : P_G.complex.X m ⟶ T_G := C_G.iCycles m v
              change fv.hom ((Finsupp.linearCombination (ZMod ℓ) _)
                (Finsupp.single (⟨⟨s - a.val, hsa_lt⟩, (1 * uv.2, y)⟩ :
                  CyclicTensorB (NormBar (ZMod ℓ) G) ℓ m) 1)) = _
              refine (congrArg fv.hom ((Finsupp.linearCombination_single (ZMod ℓ) _ _).trans
                (one_smul (ZMod ℓ) _))).trans ?_
              by_cases h0 : s - a.val = 0
              · refine (congrArg fv.hom (dite_eq_left h0)).trans ?_
                rw [dite_eq_left h0]
                exact congrArg (fun w ↦ fv.hom (Finsupp.single w 1)) (hy h0)
              · refine (congrArg fv.hom (dite_eq_right h0)).trans ?_
                rw [dite_eq_right h0]
                exact map_zero fv.hom
            have hprod_eq : f_cyc.hom (hdeg ▸ (Finsupp.single (⟨⟨a.val, by omega⟩,
                  (1 * uv.1, (by omega : p.val = a.val + p.val - a.val) ▸ frontNonDeg p x)⟩ :
                  CyclicTensorB (NormBar (ZMod ℓ) G) ℓ (a.val + p.val)) (1 : ZMod ℓ) :
                  (diagProdResolution (ZMod ℓ) G ℓ).complex.X (a.val + p.val))) *
                f_fst.hom (hq' ▸ (Finsupp.single (⟨⟨s - a.val,
                  by have := a.isLt; have := p.isLt; omega⟩,
                  (1 * uv.2, (by have := a.isLt; have := p.isLt; omega : t + q - s - p.val =
                    t + q - (a.val + p.val) - (s - a.val)) ▸ backNonDeg p x)⟩ :
                  CyclicTensorB (NormBar (ZMod ℓ) G) ℓ (t + q - (a.val + p.val))) (1 : ZMod ℓ) :
                  (diagProdResolution (ZMod ℓ) G ℓ).complex.X (t + q - (a.val + p.val)))) =
                (if a.val = t then 1 else 0) *
                (if h0 : s - a.val = 0 then
                  (C_G.iCycles q v).hom (Finsupp.single
                    ((by omega : t + q - s - p.val = q) ▸ backNonDeg p x) 1)
                else 0) := by
              refine congrArg₂ (· * ·) ?_ ?_
              · rw [hi_cyc]; exact hval1 (a.val + p.val) hdeg _ _
              · rw [hi_fst']; refine hval2 (t + q - (a.val + p.val)) hq' _ _ fun h0 ↦ ?_
                have htr : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (h1 : k₁ = q) (h2 : k₂ = q)
                    (y : NonDegTuple G k₁),
                    (h2 ▸ (hk ▸ y : NonDegTuple G k₂) : NonDegTuple G q) = h1 ▸ y := by
                  rintro _ _ rfl _ _ _; rfl
                exact htr _ _ _ _ _ (backNonDeg p x)
            refine hprod_eq.trans ?_
            by_cases hcond : a.val = t ∧ p.val = 0 ∧ s = t
            · rcases hcond with ⟨hat, hp0, hst⟩
              have h0 : s - a.val = 0 := by omega
              rw [ite_eq_left hat, dite_eq_left h0, dite_eq_left ⟨hat, hp0, hst⟩, one_mul]
              congr 2; apply Subtype.ext; funext j
              have hc : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂) (w : NonDegTuple G m₁) (k : Fin (m₂ + 1)),
                  (h ▸ w : NonDegTuple G m₂).1 k = w.1 ⟨k.val, by omega⟩ := by
                rintro _ _ rfl _ _; rfl
              rw [hc _ _ (by omega : t + q - s - p.val = q),
                hc _ _ (by omega : t + q - s = q)]
              exact congrArg x.1 (Fin.ext (by simp [hp0]))
            · rw [dite_eq_right hcond]
              by_cases hat : a.val = t
              · have hp0 : p.val = 0 := by omega
                have hsne : s ≠ t := fun hst ↦ hcond ⟨hat, hp0, hst⟩
                have hne0 : s - a.val ≠ 0 := by have := a.isLt; omega
                rw [ite_eq_left hat, dite_eq_right hne0, mul_zero]
              · rw [ite_eq_right hat, zero_mul]
          by_cases hcond : a.val = t ∧ p.val = 0 ∧ s = t
          · rcases hcond with ⟨hat, hp0, hst⟩
            rw [dite_eq_left ⟨hat, hp0, hst⟩]
            have h0 : s - a.val = 0 := by omega
            have hlen1 : cyclicDiagPairs ℓ a.val (s - a.val) =
                [(1, if Even a.val then 1 else cyclicGrpGen ℓ)] := by
              rw [h0]
              by_cases hev : Even a.val
              · rw [ite_eq_left hev]; exact cyclicDiagPairs_even_left ℓ a.val 0 hev
              · rw [ite_eq_right hev]; exact cyclicDiagPairs_odd_even ℓ a.val 0 hev Even.zero
            dsimp only
            rw [hlen1]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h0,
              zero_mul, pow_zero, one_zsmul]
            exact (heval (1, if Even a.val then 1 else cyclicGrpGen ℓ)).trans
              (dite_eq_left ⟨hat, hp0, hst⟩)
          · rw [dite_eq_right hcond]
            refine (congrArg _ (List.sum_eq_zero fun w hw ↦ ?_)).trans (smul_zero _)
            rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
            rcases List.mem_map.mp hu with ⟨uv, _, rfl⟩
            exact (heval uv).trans (dite_eq_right hcond)
        · have hnot : ¬ (a.val = t ∧ p.val = 0 ∧ s = t) := fun h ↦ hdeg (by omega)
          rw [dite_eq_right hnot]
          refine (congrArg _ (List.sum_eq_zero fun w hw ↦ ?_)).trans (smul_zero _)
          rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
          rcases List.mem_map.mp hu with ⟨uv, _, rfl⟩
          exact (fun z ↦ congrArg (fun φ ↦ φ.hom z)
            (TauCeti.ChainComplex.ιTensorObj_tensorCochain_of_ne_left
              (trivialPairing (ZMod ℓ) (G × CyclicGrp ℓ)) f_cyc f_fst
              (by have := a.isLt; have := p.isLt; omega :
                (a.val + p.val) + (t + q - (a.val + p.val)) = t + q) hdeg)) _
      · by_cases ha : a.val = t ∧ s = t
        · rw [dite_eq_left ha, Finset.sum_eq_single ⟨0, Nat.zero_lt_succ _⟩]
          · rw [dite_eq_left ⟨ha.1, rfl, ha.2⟩]
          · intro p _ hp
            have hp0 : p.val ≠ 0 := fun h ↦ hp (Fin.ext h)
            rw [dite_eq_right (fun h ↦ hp0 h.2.1)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [dite_eq_right ha]
          refine Finset.sum_eq_zero fun p _ ↦
            dite_eq_right fun h ↦ ha ⟨h.1, h.2.2⟩
    · by_cases hst : s = t
      · rw [dite_eq_left hst, Finset.sum_eq_single ⟨t, by omega⟩]
        · rw [dite_eq_left ⟨rfl, hst⟩]
        · intro a _ ha
          have hat : a.val ≠ t := fun h ↦ ha (Fin.ext h)
          rw [dite_eq_right (fun h ↦ hat h.1)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hst]
        refine Finset.sum_eq_zero fun a _ ↦ dite_eq_right fun h ↦ hst h.2
  by_cases hst : s = t
  · rw [dite_eq_left hst]
    have hstep : ∀ (m : ℕ) (hm : q = m) (z : C_G.cycles m),
        (∀ x : NonDegTuple G m,
          (C_G.iCycles m z).hom (Finsupp.single x 1) =
            (C_G.iCycles q v).hom (Finsupp.single (hm.symm ▸ x) 1)) →
        (groupCohomologyIso T_G m P_G).inv (C_G.homologyπ m z) = hm ▸ β := by
      rintro _ rfl z hz
      rw [hβ_eq]; congr 2
      apply HomologicalComplex.moduleCat_iCycles_injective
      refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
        Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring (hz x)
    exact hstep (t + q - s) (by omega) z_out fun x ↦ (hz_eval x).trans (dite_eq_left hst)
  · rw [dite_eq_right hst]
    change (groupCohomologyIso T_G (t + q - s) P_G).inv (C_G.homologyπ (t + q - s) z_out) = 0
    suffices hz0 : z_out = 0 by rw [hz0, map_zero, map_zero]
    apply HomologicalComplex.moduleCat_iCycles_injective
    rw [map_zero]
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring <|
        (hz_eval x).trans (dite_eq_right hst)

/-- Every `cyclicBasisClass ℓ t` is nonzero in `H^t(C_ℓ; ZMod ℓ)`. -/
@[simp]
theorem cyclicBasisClass_ne_zero (ℓ : ℕ) [Fact ℓ.Prime] (t : ℕ) :
    cyclicBasisClass ℓ t ≠ 0 := by
  intro h0
  let u0 : groupCohomology (Rep.trivial (ZMod ℓ) PUnit (ZMod ℓ)) 0 :=
    (groupCohomology.H0IsoOfIsTrivial _).inv 1
  have h1 := diagCohomProj_cup_cyclicBasis_fst PUnit ℓ t 0 t (le_refl t) u0
  rw [h0, map_zero, map_zero, LinearMap.zero_apply, map_zero, dite_eq_left rfl] at h1
  have hu0 : u0 ≠ 0 := fun hu ↦ by
    have := congrArg (groupCohomology.H0IsoOfIsTrivial _).hom hu
    rw [map_zero, ← ConcreteCategory.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply] at this
    exact one_ne_zero this
  have hzero : ∀ (m : ℕ) (hm : 0 = m),
      (hm ▸ u0 : groupCohomology (Rep.trivial (ZMod ℓ) PUnit (ZMod ℓ)) m) = 0 → u0 = 0 := by
    rintro _ rfl h; exact h
  exact hu0 (hzero (t + 0 - t) (by omega) h1.symm)

private lemma cyclicBasisClass_cup_cocycle (ℓ : ℕ) [Fact ℓ.Prime] (a b : ℕ)
    (hlen1 : (cyclicDiagPairs ℓ a b).length = 1) :
    let T_U := Rep.trivial (ZMod ℓ) (PUnit × CyclicGrp ℓ) (ZMod ℓ)
    let P_U := diagProdResolution (ZMod ℓ) PUnit ℓ
    let C_U := P_U.complex.linearYonedaObj (ZMod ℓ) T_U
    TauCeti.ChainComplex.cupCycles (ZMod ℓ) (diagProdDiagonal (ZMod ℓ) PUnit ℓ)
        (trivialPairing (ZMod ℓ) (PUnit × CyclicGrp ℓ)) a b (a + b) rfl
        (C_U.cyclesMk (diagCyclicCochain PUnit ℓ a) (a + 1) (by simp)
          (diagCyclicCochain_isCocycle PUnit ℓ a))
        (C_U.cyclesMk (diagCyclicCochain PUnit ℓ b) (b + 1) (by simp)
          (diagCyclicCochain_isCocycle PUnit ℓ b)) =
      C_U.cyclesMk (diagCyclicCochain PUnit ℓ (a + b)) (a + b + 1) (by simp)
        (diagCyclicCochain_isCocycle PUnit ℓ (a + b)) := by
  intro T_U P_U C_U
  apply HomologicalComplex.moduleCat_iCycles_injective
  let z_a : C_U.cycles a := C_U.cyclesMk (diagCyclicCochain PUnit ℓ a) (a + 1) (by simp)
    (diagCyclicCochain_isCocycle PUnit ℓ a)
  let z_b : C_U.cycles b := C_U.cyclesMk (diagCyclicCochain PUnit ℓ b) (b + 1) (by simp)
    (diagCyclicCochain_isCocycle PUnit ℓ b)
  let z_ab : C_U.cycles (a + b) := C_U.cyclesMk (diagCyclicCochain PUnit ℓ (a + b)) (a + b + 1)
    (by simp) (diagCyclicCochain_isCocycle PUnit ℓ (a + b))
  have hi_ab : C_U.iCycles (a + b) z_ab = diagCyclicCochain PUnit ℓ (a + b) :=
    C_U.i_cyclesMk _ _ _ _
  let fa : P_U.complex.X a ⟶ T_U := C_U.iCycles a z_a
  let fb : P_U.complex.X b ⟶ T_U := C_U.iCycles b z_b
  have hcup_i : C_U.iCycles (a + b)
      (TauCeti.ChainComplex.cupCycles (ZMod ℓ) (diagProdDiagonal (ZMod ℓ) PUnit ℓ)
        (trivialPairing (ZMod ℓ) (PUnit × CyclicGrp ℓ)) a b (a + b) rfl z_a z_b) =
      (diagProdDiagonal (ZMod ℓ) PUnit ℓ).f (a + b) ≫
        TauCeti.ChainComplex.tensorCochain (trivialPairing (ZMod ℓ) (PUnit × CyclicGrp ℓ))
          fa fb (a + b) := by
    dsimp only [fa, fb, C_U, P_U, T_U]
    rw [TauCeti.ChainComplex.iCycles_cupCycles]
    exact TauCeti.ChainComplex.cupCochain_apply (diagProdDiagonal (ZMod ℓ) PUnit ℓ)
      (trivialPairing (ZMod ℓ) (PUnit × CyclicGrp ℓ)) a b (a + b) rfl _ _
  change C_U.iCycles (a + b) (TauCeti.ChainComplex.cupCycles (ZMod ℓ)
      (diagProdDiagonal (ZMod ℓ) PUnit ℓ) (trivialPairing (ZMod ℓ) (PUnit × CyclicGrp ℓ))
      a b (a + b) rfl z_a z_b) = C_U.iCycles (a + b) z_ab
  rw [hcup_i, hi_ab]
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  rcases c with ⟨s, q', x⟩
  change (TauCeti.ChainComplex.tensorCochain (trivialPairing (ZMod ℓ) (PUnit × CyclicGrp ℓ))
      fa fb (a + b)).hom
    ((Finsupp.linearCombination (ZMod ℓ) (diagProdDiagTerm (ZMod ℓ) PUnit ℓ (a + b)))
      (Finsupp.single ⟨s, (q', x)⟩ 1)) =
    (diagCyclicCochain PUnit ℓ (a + b)).hom (Finsupp.single ⟨s, (q', x)⟩ 1)
  rw [Finsupp.linearCombination_single, one_smul]
  have hRHS : (diagCyclicCochain PUnit ℓ (a + b)).hom (Finsupp.single ⟨s, (q', x)⟩ 1) =
      if s.val = a + b then 1 else 0 := by
    change (Finsupp.linearCombination (ZMod ℓ) _)
      (Finsupp.single (⟨s, (q', x)⟩ :
        CyclicTensorB (NormBar (ZMod ℓ) PUnit) ℓ (a + b)) 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
  rw [hRHS]
  simp_rw [diagProdDiagTerm_eq]
  rw [map_sum]
  have htc : ∀ (k1 k2 : ℕ) (hk1 : k1 = a) (hk2 : k2 = b) (hsum : k1 + k2 = a + b)
      (z1 : (diagProdResolution (ZMod ℓ) PUnit ℓ).complex.X k1)
      (z2 : (diagProdResolution (ZMod ℓ) PUnit ℓ).complex.X k2),
      (TauCeti.ChainComplex.tensorCochain (trivialPairing (ZMod ℓ) (PUnit × CyclicGrp ℓ))
        fa fb (a + b)).hom
        ((ιTensorObj (diagProdResolution (ZMod ℓ) PUnit ℓ).complex
          (diagProdResolution (ZMod ℓ) PUnit ℓ).complex k1 k2 (a + b) hsum).hom
          (z1 ⊗ₜ[ZMod ℓ] z2)) =
      fa.hom (hk1 ▸ z1) * fb.hom (hk2 ▸ z2) := by
    rintro k1 k2 rfl rfl hsum z1 z2
    have h0 := congrArg (fun φ ↦ φ.hom (z1 ⊗ₜ[ZMod ℓ] z2))
      (TauCeti.ChainComplex.ιTensorObj_tensorCochain
        (trivialPairing (ZMod ℓ) (PUnit × CyclicGrp ℓ)) fa fb (k1 + k2) hsum)
    rw [Rep.hom_comp, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
      Representation.IntertwiningMap.comp_apply, Rep.hom_tensorHom] at h0
    change _ = (trivialPairing (ZMod ℓ) (PUnit × CyclicGrp ℓ)).hom
      (TensorProduct.map _ _ (z1 ⊗ₜ[ZMod ℓ] z2)) at h0
    rw [TensorProduct.map_tmul, trivialPairing_apply] at h0; exact h0
  have hi_a : fa = diagCyclicCochain PUnit ℓ a := C_U.i_cyclesMk _ _ _ _
  have hi_b : fb = diagCyclicCochain PUnit ℓ b := C_U.i_cyclesMk _ _ _ _
  trans ∑ j : Fin (s.val + 1), if j.val = a ∧ s.val = a + b then (1 : ZMod ℓ) else 0
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum]
    trans ∑ p : Fin (a + b - s.val + 1),
        if j.val = a ∧ p.val = 0 ∧ s.val = a + b then (1 : ZMod ℓ) else 0
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_zsmul, map_list_sum]
      by_cases hdeg : j.val + p.val = a
      · have hqb : a + b - (j.val + p.val) = b := by omega
        have heval_uv : ∀ uv : CyclicGrp ℓ × CyclicGrp ℓ,
            (TauCeti.ChainComplex.tensorCochain (trivialPairing (ZMod ℓ) (PUnit × CyclicGrp ℓ))
              fa fb (a + b)).hom
              ((ιTensorObj (diagProdResolution (ZMod ℓ) PUnit ℓ).complex
                (diagProdResolution (ZMod ℓ) PUnit ℓ).complex
                (j.val + p.val) (a + b - (j.val + p.val)) (a + b)
                (by have := j.isLt; have := p.isLt; omega)).hom
                ((Finsupp.single (⟨⟨j.val, by omega⟩,
                    (q' * uv.1, (by omega : p.val = j.val + p.val - j.val) ▸
                      frontNonDeg p x)⟩ :
                    CyclicTensorB (NormBar (ZMod ℓ) PUnit) ℓ (j.val + p.val)) (1 : ZMod ℓ) :
                    (diagProdResolution (ZMod ℓ) PUnit ℓ).complex.X (j.val + p.val)) ⊗ₜ[ZMod ℓ]
                 (Finsupp.single (⟨⟨s.val - j.val,
                    by have := j.isLt; have := p.isLt; have := s.isLt; omega⟩,
                    (q' * uv.2, (by have := j.isLt; have := p.isLt; have := s.isLt; omega :
                      a + b - s.val - p.val =
                      a + b - (j.val + p.val) - (s.val - j.val)) ▸
                      backNonDeg p x)⟩ :
                    CyclicTensorB (NormBar (ZMod ℓ) PUnit) ℓ (a + b - (j.val + p.val)))
                    (1 : ZMod ℓ) :
                    (diagProdResolution (ZMod ℓ) PUnit ℓ).complex.X
                      (a + b - (j.val + p.val))))) =
            if j.val = a ∧ p.val = 0 ∧ s.val = a + b then 1 else 0 := fun uv ↦ by
          refine (htc (j.val + p.val) (a + b - (j.val + p.val)) hdeg hqb _ _ _).trans ?_
          rw [hi_a, hi_b]
          have hc : ∀ (m r t0 : ℕ) (hm : m = t0) (u : CyclicGrp ℓ) (y : NonDegTuple PUnit (m - r))
              (hr : r < m + 1),
              (diagCyclicCochain PUnit ℓ t0).hom (hm ▸ (Finsupp.single (⟨⟨r, hr⟩, (u, y)⟩ :
                CyclicTensorB (NormBar (ZMod ℓ) PUnit) ℓ m) (1 : ZMod ℓ) :
                (diagProdResolution (ZMod ℓ) PUnit ℓ).complex.X m)) =
              if r = t0 then 1 else 0 := by
            rintro _ _ _ rfl u y hr
            change (Finsupp.linearCombination (ZMod ℓ) _) (Finsupp.single _ 1) = _
            rw [Finsupp.linearCombination_single, one_smul]
          rw [hc (j.val + p.val) j.val a hdeg _ _ _, hc (a + b - (j.val + p.val))
            (s.val - j.val) b hqb _ _ _]
          by_cases hcond : j.val = a ∧ p.val = 0 ∧ s.val = a + b
          · rcases hcond with ⟨hja, hp0, hsab⟩
            rw [ite_eq_left hja, ite_eq_left (by omega : s.val - j.val = b),
              ite_eq_left ⟨hja, hp0, hsab⟩, one_mul]
          · rw [ite_eq_right hcond]
            by_cases hja : j.val = a
            · have hne : s.val - j.val ≠ b := by intro he; exact hcond ⟨hja, by omega, by omega⟩
              rw [ite_eq_left hja, ite_eq_right hne, mul_zero]
            · rw [ite_eq_right hja, zero_mul]
        rw [List.map_map]
        trans ((-1 : ℤ) ^ ((s.val - j.val) * p.val)) •
            (((cyclicDiagPairs ℓ j.val (s.val - j.val)).length : ZMod ℓ) *
              if j.val = a ∧ p.val = 0 ∧ s.val = a + b then 1 else 0)
        · congr 1
          refine (congrArg List.sum (List.map_congr_left fun uv _ ↦ heval_uv uv)).trans ?_
          rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
        · by_cases hcond : j.val = a ∧ p.val = 0 ∧ s.val = a + b
          · rcases hcond with ⟨hja, hp0, hsab⟩
            rw [ite_eq_left ⟨hja, hp0, hsab⟩, mul_one, hp0, mul_zero, pow_zero, one_zsmul, hja,
              show s.val - a = b by omega, hlen1, Nat.cast_one]
          · rw [ite_eq_right hcond, mul_zero, smul_zero]
      · have hnot : ¬ (j.val = a ∧ p.val = 0 ∧ s.val = a + b) := fun h ↦ hdeg (by omega)
        rw [ite_eq_right hnot]
        refine (congrArg _ (List.sum_eq_zero fun w hw ↦ ?_)).trans (smul_zero _)
        rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
        rcases List.mem_map.mp hu with ⟨uv, _, rfl⟩
        exact (fun z ↦ congrArg (fun φ ↦ φ.hom z)
          (TauCeti.ChainComplex.ιTensorObj_tensorCochain_of_ne_left
            (trivialPairing (ZMod ℓ) (PUnit × CyclicGrp ℓ)) fa fb
            (by have := j.isLt; have := p.isLt; omega :
              (j.val + p.val) + (a + b - (j.val + p.val)) = a + b) hdeg)) _
    · by_cases hja : j.val = a ∧ s.val = a + b
      · rw [ite_eq_left hja, Finset.sum_eq_single ⟨0, Nat.zero_lt_succ _⟩]
        · rw [ite_eq_left ⟨hja.1, rfl, hja.2⟩]
        · intro p _ hp; rw [ite_eq_right fun h ↦ hp (Fin.ext h.2.1)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hja]
        exact Finset.sum_eq_zero fun p _ ↦ ite_eq_right fun h ↦ hja ⟨h.1, h.2.2⟩
  · by_cases hsab : s.val = a + b
    · rw [ite_eq_left hsab, Finset.sum_eq_single ⟨a, by omega⟩]
      · rw [ite_eq_left ⟨rfl, hsab⟩]
      · intro j _ hj; rw [ite_eq_right fun h ↦ hj (Fin.ext h.1)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hsab]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hsab h.2

/-- Cup product of `cyclicBasisClass ℓ a` and `cyclicBasisClass ℓ b` when `Even a ∨ Even b ∨ ℓ = 2`
equals `cyclicBasisClass ℓ (a + b)` with coefficient `1`. -/
theorem cyclicBasisClass_cup_eq (ℓ : ℕ) [Fact ℓ.Prime] (a b : ℕ)
    (h : Even a ∨ Even b ∨ ℓ = 2) :
    groupCohomology.trivialCup (ZMod ℓ) (CyclicGrp ℓ) a b (a + b) rfl
        (cyclicBasisClass ℓ a) (cyclicBasisClass ℓ b) =
      cyclicBasisClass ℓ (a + b) := by
  let T_U := Rep.trivial (ZMod ℓ) (PUnit × CyclicGrp ℓ) (ZMod ℓ)
  let P_U := diagProdResolution (ZMod ℓ) PUnit ℓ
  let inr := MonoidHom.inr PUnit (CyclicGrp ℓ)
  let snd := MonoidHom.snd PUnit (CyclicGrp ℓ)
  have hlen1 : (cyclicDiagPairs ℓ a b).length = 1 := by
    by_cases ha : Even a
    · rw [cyclicDiagPairs_even_left _ _ _ ha]; rfl
    · rcases h with ha' | hb | rfl
      · exact absurd ha' ha
      · rw [cyclicDiagPairs_odd_even _ _ _ ha hb]; rfl
      · by_cases hb : Even b
        · rw [cyclicDiagPairs_odd_even _ _ _ ha hb]; rfl
        · rw [cyclicDiagPairs_two_odd_odd _ _ ha hb]; rfl
  let φ_snd := trivialResId ℓ snd
  let φ_inr := trivialResId ℓ inr
  have hsnd_inj : Function.Injective (groupCohomology.map snd φ_snd (a + b)) := by
    intro x y hxy
    have h1 := congrArg (groupCohomology.map inr φ_inr (a + b)) hxy
    have hcomp : groupCohomology.map snd φ_snd (a + b) ≫
        groupCohomology.map inr φ_inr (a + b) = 𝟙 _ := by
      rw [← groupCohomology.map_comp]
      refine (groupCohomology.map_congr (by ext; rfl) (by ext; rfl) (a + b)).trans ?_
      exact groupCohomology.map_id (a + b)
    have hx := congrArg (fun φ ↦ φ x) hcomp
    have hy := congrArg (fun φ ↦ φ y) hcomp
    simpa [ConcreteCategory.comp_apply] using hx.symm.trans (h1.trans hy)
  apply hsnd_inj
  have hmap := groupCohomology.map_trivialCup (k := ZMod ℓ) snd a b (a + b) rfl
    (cyclicBasisClass ℓ a) (cyclicBasisClass ℓ b)
  change groupCohomology.map snd (𝟙 (Rep.trivial (ZMod ℓ) (PUnit × CyclicGrp ℓ) (ZMod ℓ))) (a + b)
      (groupCohomology.trivialCup (ZMod ℓ) (CyclicGrp ℓ) a b (a + b) rfl
        (cyclicBasisClass ℓ a) (cyclicBasisClass ℓ b)) =
    groupCohomology.map snd (𝟙 (Rep.trivial (ZMod ℓ) (PUnit × CyclicGrp ℓ) (ZMod ℓ))) (a + b)
      (cyclicBasisClass ℓ (a + b))
  rw [hmap]
  apply (ModuleCat.mono_iff_injective (groupCohomologyIso T_U (a + b) P_U).hom).mp inferInstance
  rw [← groupCohomologyIso_trivialCup_eq_cup P_U (diagProdDiagonal (ZMod ℓ) PUnit ℓ)
      (diagProdDiagonal_aug (ZMod ℓ) PUnit ℓ) a b (a + b) rfl,
    pullback_snd_cyclicBasisClass PUnit ℓ a, pullback_snd_cyclicBasisClass PUnit ℓ b,
    pullback_snd_cyclicBasisClass PUnit ℓ (a + b), TauCeti.ChainComplex.cup_homologyπ]
  exact congrArg _ (cyclicBasisClass_cup_cocycle ℓ a b hlen1)

private lemma cohomologyRing_of_mul_of (G : Type) [Group G] (p q : ℕ)
    (α : groupCohomology (Rep.trivial k G k) p) (β : groupCohomology (Rep.trivial k G k) q) :
    DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type)) p α *
        DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type)) q β =
      DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type)) (p + q)
        (groupCohomology.trivialCup k G p q (p + q) rfl α β) := by
  rw [DirectSum.of_mul_of]; rfl

private abbrev diagMapSnd (G : Type) [Group G] (ℓ : ℕ) (t : ℕ) :=
  groupCohomology.map (MonoidHom.snd G (CyclicGrp ℓ))
    (trivialResId ℓ (MonoidHom.snd G (CyclicGrp ℓ))) t

private abbrev diagMapFst (G : Type) [Group G] (ℓ : ℕ) (t : ℕ) :=
  groupCohomology.map (MonoidHom.fst G (CyclicGrp ℓ))
    (trivialResId ℓ (MonoidHom.fst G (CyclicGrp ℓ))) t

private lemma diagCohomProj_cup_diagMap (G : Type) [Group G] (ℓ : ℕ) [Fact ℓ.Prime]
    (t q s : ℕ) (hs : s ≤ t + q) (β : groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) q) :
    diagCohomProj G ℓ (t + q) s hs
        (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) t q (t + q) rfl
          (diagMapSnd G ℓ t (cyclicBasisClass ℓ t)) (diagMapFst G ℓ q β)) =
      if h : s = t then (by omega : q = t + q - s) ▸ β else 0 :=
  diagCohomProj_cup_cyclicBasis_fst G ℓ t q s hs β

private lemma diagMapSnd_trivialCup (G : Type) [Group G] (ℓ : ℕ) (p q r : ℕ)
    (hpq : p + q = r) (α : groupCohomology (Rep.trivial (ZMod ℓ) (CyclicGrp ℓ) (ZMod ℓ)) p)
    (β : groupCohomology (Rep.trivial (ZMod ℓ) (CyclicGrp ℓ) (ZMod ℓ)) q) :
    diagMapSnd G ℓ r (groupCohomology.trivialCup (ZMod ℓ) (CyclicGrp ℓ) p q r hpq α β) =
      groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) p q r hpq
        (diagMapSnd G ℓ p α) (diagMapSnd G ℓ q β) :=
  groupCohomology.map_trivialCup (MonoidHom.snd G (CyclicGrp ℓ)) p q r hpq α β

private lemma diagMapFst_trivialCup (G : Type) [Group G] (ℓ : ℕ) (p q r : ℕ)
    (hpq : p + q = r) (α : groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) p)
    (β : groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) q) :
    diagMapFst G ℓ r (groupCohomology.trivialCup (ZMod ℓ) G p q r hpq α β) =
      groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) p q r hpq
        (diagMapFst G ℓ p α) (diagMapFst G ℓ q β) :=
  groupCohomology.map_trivialCup (MonoidHom.fst G (CyclicGrp ℓ)) p q r hpq α β

private lemma cohomologyRingMap_snd_of (G : Type) [Group G] (ℓ : ℕ) (n : ℕ)
    (α : groupCohomology (Rep.trivial (ZMod ℓ) (CyclicGrp ℓ) (ZMod ℓ)) n) :
    groupCohomology.cohomologyRingMap (k := ZMod ℓ) (MonoidHom.snd G (CyclicGrp ℓ))
        (DirectSum.of _ n α) =
      DirectSum.of (fun m ↦ (groupCohomology
        (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ)) m : Type)) n (diagMapSnd G ℓ n α) :=
  groupCohomology.cohomologyRingMap_of (MonoidHom.snd G (CyclicGrp ℓ)) n α

private lemma cohomologyRingMap_fst_of (G : Type) [Group G] (ℓ : ℕ) (n : ℕ)
    (α : groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) n) :
    groupCohomology.cohomologyRingMap (k := ZMod ℓ) (MonoidHom.fst G (CyclicGrp ℓ))
        (DirectSum.of _ n α) =
      DirectSum.of (fun m ↦ (groupCohomology
        (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ)) m : Type)) n (diagMapFst G ℓ n α) :=
  groupCohomology.cohomologyRingMap_of (MonoidHom.fst G (CyclicGrp ℓ)) n α

private lemma cyclicBasisClass_span (ℓ : ℕ) [Fact ℓ.Prime] (t : ℕ)
    (y : groupCohomology (Rep.trivial (ZMod ℓ) (CyclicGrp ℓ) (ZMod ℓ)) t) :
    ∃ c : ZMod ℓ, y = c • cyclicBasisClass ℓ t := by
  have h1d : ∃ b : groupCohomology (Rep.trivial (ZMod ℓ) (CyclicGrp ℓ) (ZMod ℓ)) t,
      ∀ z, ∃ c : ZMod ℓ, z = c • b := by
    rcases Nat.even_or_odd t with ⟨a, ha⟩ | ⟨a, rfl⟩
    · have ht : t = 2 * a := by omega
      subst ht
      refine ⟨cyclicEvenClass (ZMod ℓ) (cyclicGrpGen ℓ) (forall_mem_zpowers_cyclicGrpGen ℓ) a,
        fun z ↦ ?_⟩
      cases a with
      | zero =>
        refine ⟨(groupCohomology.H0IsoOfIsTrivial _).hom z, ?_⟩
        rw [cyclicEvenClass_zero, ← map_smul, smul_eq_mul, mul_one, Iso.hom_inv_id_apply]
      | succ a =>
        obtain ⟨⟨c, _⟩, rfl⟩ := Rep.FiniteCyclicGroup.groupCohomologyπEven_surjective
          (Rep.trivial (ZMod ℓ) (CyclicGrp ℓ) (ZMod ℓ)) (cyclicGrpGen ℓ)
          (forall_mem_zpowers_cyclicGrpGen ℓ) (2 * (a + 1)) (even_two_mul (a + 1)) z
        refine ⟨c, ?_⟩
        rw [cyclicEvenClass_succ, ← map_smul]; congr 1; apply Subtype.ext; simp
    · refine ⟨cyclicOddClass (ZMod ℓ) (cyclicGrpGen ℓ) (forall_mem_zpowers_cyclicGrpGen ℓ)
          (natCard_cyclicGrp_zmod_eq_zero (dvd_refl ℓ)) a, fun z ↦ ?_⟩
      obtain ⟨⟨c, _⟩, rfl⟩ := Rep.FiniteCyclicGroup.groupCohomologyπOdd_surjective
        (Rep.trivial (ZMod ℓ) (CyclicGrp ℓ) (ZMod ℓ)) (cyclicGrpGen ℓ)
        (forall_mem_zpowers_cyclicGrpGen ℓ) (2 * a + 1) ⟨a, rfl⟩ z
      refine ⟨c, ?_⟩
      rw [cyclicOddClass_eq, ← map_smul]; congr 1; apply Subtype.ext; simp
  obtain ⟨b, hb⟩ := h1d
  obtain ⟨cu, hcu⟩ := hb (cyclicBasisClass ℓ t)
  obtain ⟨cy, hcy⟩ := hb y
  have hcu_ne : cu ≠ 0 := fun h0 ↦ cyclicBasisClass_ne_zero ℓ t (by rw [hcu, h0, zero_smul])
  refine ⟨cy * cu⁻¹, ?_⟩
  rw [hcu, hcy, smul_smul, mul_assoc, inv_mul_cancel₀ hcu_ne, mul_one]

/-- In `CohomologyRing (ZMod ℓ) (CyclicGrp ℓ)`, `(u_{ℓ - 1})^d = u_{(ℓ - 1) * d}` for every prime
`ℓ` and every `d : ℕ`. -/
theorem cyclicBasisClass_pow_pred (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) :
    (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod ℓ) (CyclicGrp ℓ) (ZMod ℓ)) m : Type))
        (ℓ - 1) (cyclicBasisClass ℓ (ℓ - 1))) ^ d =
      DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod ℓ) (CyclicGrp ℓ) (ZMod ℓ)) m :
        Type))
        ((ℓ - 1) * d) (cyclicBasisClass ℓ ((ℓ - 1) * d)) := by
  have hp : ℓ.Prime := Fact.out
  have hev_or_two : Even (ℓ - 1) ∨ ℓ = 2 := by
    rcases eq_or_ne ℓ 2 with rfl | hne
    · exact Or.inr rfl
    · obtain ⟨m, hm⟩ := hp.odd_of_ne_two hne
      exact Or.inl ⟨m, by omega⟩
  induction d with
  | zero =>
    rw [pow_zero, mul_zero]
    have h1 : cyclicBasisClass ℓ 0 = (groupCohomology.H0IsoOfIsTrivial _).inv 1 := by
      have hc := cyclicBasisClass_cup_eq ℓ 0 0 (Or.inl Even.zero)
      have hne := cyclicBasisClass_ne_zero ℓ 0
      let e := groupCohomology.H0IsoOfIsTrivial (Rep.trivial (ZMod ℓ) (CyclicGrp ℓ) (ZMod ℓ))
      have hmul : e.hom (groupCohomology.trivialCup (ZMod ℓ) (CyclicGrp ℓ) 0 0 0 rfl
          (cyclicBasisClass ℓ 0) (cyclicBasisClass ℓ 0)) =
          e.hom (cyclicBasisClass ℓ 0) * e.hom (cyclicBasisClass ℓ 0) := by
        have hmul0 : ∀ x y : groupCohomology (Rep.trivial (ZMod ℓ) (CyclicGrp ℓ) (ZMod ℓ)) 0,
            e.hom (groupCohomology.trivialCup (ZMod ℓ) (CyclicGrp ℓ) 0 0 0 rfl x y) =
              e.hom x * e.hom y := fun x y ↦ by
          obtain ⟨a, rfl⟩ : ∃ a : ZMod ℓ, x = a • e.inv 1 :=
            ⟨e.hom x, by rw [← map_smul, smul_eq_mul, mul_one, Iso.hom_inv_id_apply]⟩
          obtain ⟨b, rfl⟩ : ∃ b : ZMod ℓ, y = b • e.inv 1 :=
            ⟨e.hom y, by rw [← map_smul, smul_eq_mul, mul_one, Iso.hom_inv_id_apply]⟩
          rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul, map_smul, map_smul,
            smul_eq_mul, smul_eq_mul]
          have h11 : groupCohomology.trivialCup (ZMod ℓ) (CyclicGrp ℓ) 0 0 0 rfl (e.inv 1)
            (e.inv 1) = e.inv 1 := by
            let of0 := DirectSum.of (fun m ↦ (groupCohomology
              (Rep.trivial (ZMod ℓ) (CyclicGrp ℓ) (ZMod ℓ)) m : Type)) 0
            have h0 := congrArg (fun z : groupCohomology.CohomologyRing (ZMod ℓ) (CyclicGrp ℓ) ↦
              z 0) (show of0 (e.inv 1) * of0 (e.inv 1) = of0 (e.inv 1) from one_mul 1)
            rw [cohomologyRing_of_mul_of, DirectSum.of_eq_same, DirectSum.of_eq_same] at h0
            exact h0
          rw [h11, ← ConcreteCategory.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]; ring
        exact hmul0 _ _
      rw [hc] at hmul
      have hne' : e.hom (cyclicBasisClass ℓ 0) ≠ 0 := fun h0 ↦ hne (by
        have := congrArg e.inv h0; rwa [map_zero, Iso.hom_inv_id_apply] at this)
      have heq1 : e.hom (cyclicBasisClass ℓ 0) = 1 :=
        mul_left_cancel₀ hne' (hmul.symm.trans (mul_one _).symm)
      have := congrArg e.inv heq1; rwa [Iso.hom_inv_id_apply] at this
    rw [h1]; rfl
  | succ d ih =>
    rw [pow_succ, ih, cohomologyRing_of_mul_of,
      cyclicBasisClass_cup_eq ℓ ((ℓ - 1) * d) (ℓ - 1) (by
        rcases hev_or_two with hev | rfl
        · exact Or.inr (Or.inl hev)
        · exact Or.inr (Or.inr rfl))]
    have hmul : (ℓ - 1) * d + (ℓ - 1) = (ℓ - 1) * (d + 1) := by ring
    cases hmul; rfl

/-- For any finite group `G`, a class `α ∈ H^n(G × C_ℓ; ZMod ℓ)` is uniquely determined by its
slices `diagCohomProj G ℓ n t ht α` (`0 ≤ t ≤ n`). -/
theorem diagCohomProj_eq_zero_iff (G : Type) [Group G] [Finite G] (ℓ : ℕ) [Fact ℓ.Prime]
    (n : ℕ) (α : groupCohomology (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ)) n) :
    α = 0 ↔ ∀ t (ht : t ≤ n), diagCohomProj G ℓ n t ht α = 0 := by
  constructor
  · rintro rfl t ht; exact map_zero _
  · intro hall
    have hdecomp : ∃ β : ∀ t : Fin (n + 1),
        groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) (n - t.val),
        α = ∑ t : Fin (n + 1),
          groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) t.val (n - t.val) n
            (by have := t.isLt; omega)
            (diagMapSnd G ℓ t.val (cyclicBasisClass ℓ t.val))
            (diagMapFst G ℓ (n - t.val) (β t)) := by
      let eK := groupCohomologyKunnethEquiv (ZMod ℓ) G (CyclicGrp ℓ)
      obtain ⟨u, hu⟩ := eK.surjective (DirectSum.of _ n α)
      have hrep : ∀ z : groupCohomology.CohomologyRing (ZMod ℓ) G ⊗[ZMod ℓ]
          groupCohomology.CohomologyRing (ZMod ℓ) (CyclicGrp ℓ),
          ∃ β : ∀ t : Fin (n + 1),
            groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) (n - t.val),
            (eK z) n = ∑ t : Fin (n + 1),
              groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) t.val (n - t.val) n
                (by have := t.isLt; omega)
                (diagMapSnd G ℓ t.val (cyclicBasisClass ℓ t.val))
                (diagMapFst G ℓ (n - t.val) (β t)) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul x y =>
          refine DirectSum.induction_on x
            ⟨fun _ ↦ 0, by
              simp only [TensorProduct.zero_tmul, map_zero, DirectSum.zero_apply]
              exact (Finset.sum_eq_zero fun t _ ↦ rfl).symm⟩
            (fun q bx ↦ ?_)
            (fun x₁ x₂ ⟨β₁, h₁⟩ ⟨β₂, h₂⟩ ↦ ⟨fun t ↦ β₁ t + β₂ t, by
              rw [TensorProduct.add_tmul, map_add, DirectSum.add_apply, h₁, h₂,
                ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun t _ ↦ by rw [map_add, LinearMap.map_add]⟩)
          refine DirectSum.induction_on y
            ⟨fun _ ↦ 0, by
              simp only [TensorProduct.tmul_zero, map_zero, DirectSum.zero_apply]
              exact (Finset.sum_eq_zero fun t _ ↦ rfl).symm⟩
            (fun t by_ ↦ ?_)
            (fun y₁ y₂ ⟨β₁, h₁⟩ ⟨β₂, h₂⟩ ↦ ⟨fun s ↦ β₁ s + β₂ s, by
              rw [TensorProduct.tmul_add, map_add, DirectSum.add_apply, h₁, h₂,
                ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s _ ↦ by rw [map_add, LinearMap.map_add]⟩)
          obtain ⟨c, rfl⟩ := cyclicBasisClass_span ℓ t by_
          by_cases hqt : q + t = n
          · refine ⟨fun s ↦ if hst : s.val = t then
                ((-1 : ZMod ℓ) ^ (q * t) * c) • ((by omega : q = n - s.val) ▸ bx) else 0, ?_⟩
            rw [Finset.sum_eq_single ⟨t, by omega⟩]
            · dsimp only
              rw [dite_eq_left rfl]
              dsimp only [eK]
              rw [groupCohomologyKunnethEquiv_apply, groupCohomologyKunnethMap_tmul,
                cohomologyRingMap_fst_of, cohomologyRingMap_snd_of,
                groupCohomology.of_mul_of_gradedComm q t, cohomologyRing_of_mul_of]
              have hcast : ∀ (m : ℕ) (hm : t + q = m) (_hnm : n = m)
                  (w : groupCohomology (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ)) (t + q)),
                  (DirectSum.of (fun r ↦ (groupCohomology (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ)
                    (ZMod ℓ)) r : Type)) (t + q) w) m = hm ▸ w := by
                rintro _ rfl _ w; exact DirectSum.of_eq_same _ _
              rw [map_smul, DirectSum.smul_apply, hcast n (by omega) rfl, map_smul, map_smul,
                LinearMap.smul_apply, map_smul]
              have hstep : ∀ (q' : ℕ) (hq' : q = q') (h1 : t + q = n) (h2 : t + q' = n),
                  ((-1 : ZMod ℓ) ^ (q * t)) • (h1 ▸ (c •
                    groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) t q (t + q) rfl
                      (diagMapSnd G ℓ t (cyclicBasisClass ℓ t)) (diagMapFst G ℓ q bx))) =
                  ((-1 : ZMod ℓ) ^ (q * t) * c) •
                    groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) t q' n h2
                      (diagMapSnd G ℓ t (cyclicBasisClass ℓ t)) (diagMapFst G ℓ q' (hq' ▸ bx)) :=
                by rintro _ rfl rfl _; rw [smul_smul]
              exact hstep (n - t) (by omega) (by omega) (by omega)
            · intro s _ hs
              dsimp only
              rw [dite_eq_right (fun h ↦ hs (Fin.ext h)), map_zero, map_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          · refine ⟨fun _ ↦ 0, ?_⟩
            have hsum0 : (∑ t : Fin (n + 1),
                groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) t.val (n - t.val) n
                  (by have := t.isLt; omega) (diagMapSnd G ℓ t.val (cyclicBasisClass ℓ t.val))
                  (diagMapFst G ℓ (n - t.val) 0)) = 0 :=
              Finset.sum_eq_zero fun t _ ↦ by rw [map_zero, map_zero]
            rw [hsum0]
            dsimp only [eK]
            rw [groupCohomologyKunnethEquiv_apply, groupCohomologyKunnethMap_tmul,
              cohomologyRingMap_fst_of, cohomologyRingMap_snd_of, cohomologyRing_of_mul_of]
            exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hqt)
        | add z₁ z₂ ih₁ ih₂ =>
          rcases ih₁ with ⟨β₁, h₁⟩
          rcases ih₂ with ⟨β₂, h₂⟩
          exact ⟨fun t ↦ β₁ t + β₂ t, by
            rw [map_add, DirectSum.add_apply, h₁, h₂, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ ↦ by rw [map_add, LinearMap.map_add]⟩
      obtain ⟨β, hβ⟩ := hrep u
      refine ⟨β, ?_⟩
      have hα_eq : (eK u) n = α := by
        rw [hu]
        exact DirectSum.of_eq_same (β := fun r ↦ (groupCohomology
          (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ)) r : Type)) n α
      exact hα_eq.symm.trans hβ
    obtain ⟨β, hβ⟩ := hdecomp
    rw [hβ]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have h0 := hall t.val (Nat.le_of_lt_succ t.isLt)
    rw [hβ, map_sum, Finset.sum_eq_single t] at h0
    · have hcast_same : ∀ (m : ℕ) (hm : t.val + (n - t.val) = m) (ht' : t.val ≤ m)
          (hdiff : n - t.val = m - t.val),
          diagCohomProj G ℓ m t.val ht'
            (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) t.val (n - t.val) m hm
              (diagMapSnd G ℓ t.val (cyclicBasisClass ℓ t.val))
              (diagMapFst G ℓ (n - t.val) (β t))) = hdiff ▸ β t := by
        rintro _ rfl _ _
        rw [diagCohomProj_cup_diagMap G ℓ t.val (n - t.val) t.val _ (β t), dite_eq_left rfl]
      rw [hcast_same n (by have := t.isLt; omega) (Nat.le_of_lt_succ t.isLt) rfl] at h0
      dsimp only at h0
      rw [h0, map_zero, map_zero]
    · intro s _ hs
      have hne : t.val ≠ s.val := fun h ↦ hs (Fin.ext h.symm)
      have hc := diagCohomProj_cup_diagMap G ℓ s.val (n - s.val) t.val
        (by have := s.isLt; have := t.isLt; omega) (β s)
      have hcast_eq : ∀ (m : ℕ) (hm : s.val + (n - s.val) = m) (ht' : t.val ≤ m)
          (_ht'' : t.val ≤ s.val + (n - s.val)),
          diagCohomProj G ℓ m t.val ht'
            (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) s.val (n - s.val) m hm
              (diagMapSnd G ℓ s.val (cyclicBasisClass ℓ s.val))
              (diagMapFst G ℓ (n - s.val) (β s))) = 0 := by
        rintro _ rfl _ _; exact hc.trans (dite_eq_right hne)
      exact hcast_eq n (by have := s.isLt; omega) (Nat.le_of_lt_succ t.isLt)
        (by have := s.isLt; have := t.isLt; omega)
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma diagCohomProj_recon (G : Type) [Group G] [Finite G] (ℓ : ℕ) [Fact ℓ.Prime]
    (n : ℕ) (α : groupCohomology (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ)) n) :
    α = ∑ t : Fin (n + 1),
      groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) t.val (n - t.val) n
        (by have := t.isLt; omega)
        (diagMapSnd G ℓ t.val (cyclicBasisClass ℓ t.val))
        (diagMapFst G ℓ (n - t.val) (diagCohomProj G ℓ n t.val (Nat.le_of_lt_succ t.isLt) α)) := by
  apply sub_eq_zero.mp
  rw [diagCohomProj_eq_zero_iff]
  intro s hs
  rw [map_sub, sub_eq_zero, map_sum, Finset.sum_eq_single ⟨s, Nat.lt_succ_of_le hs⟩]
  · have hcast : ∀ (m : ℕ) (hm : s + (n - s) = m) (hs' : s ≤ m) (hdiff : n - s = m - s),
        diagCohomProj G ℓ m s hs'
          (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) s (n - s) m hm
            (diagMapSnd G ℓ s (cyclicBasisClass ℓ s))
            (diagMapFst G ℓ (n - s) (diagCohomProj G ℓ n s hs α))) =
        hdiff ▸ diagCohomProj G ℓ n s hs α := by
      rintro _ rfl _ _
      rw [diagCohomProj_cup_diagMap G ℓ s (n - s) s (by omega)
        (diagCohomProj G ℓ n s hs α), dite_eq_left rfl]
    exact (hcast n (by omega) hs rfl).symm
  · intro t _ ht
    have hne : s ≠ t.val := fun h ↦ ht (Fin.ext h.symm)
    have hc := diagCohomProj_cup_diagMap G ℓ t.val (n - t.val) s
      (by have := t.isLt; omega) (diagCohomProj G ℓ n t.val (Nat.le_of_lt_succ t.isLt) α)
    have hcast : ∀ (m : ℕ) (hm : t.val + (n - t.val) = m) (hs' : s ≤ m)
        (_hs'' : s ≤ t.val + (n - t.val)),
        diagCohomProj G ℓ m s hs'
          (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) t.val (n - t.val) m hm
            (diagMapSnd G ℓ t.val (cyclicBasisClass ℓ t.val))
            (diagMapFst G ℓ (n - t.val)
              (diagCohomProj G ℓ n t.val (Nat.le_of_lt_succ t.isLt) α))) = 0 := by
      rintro _ rfl _ _; exact hc.trans (dite_eq_right hne)
    exact hcast n (by have := t.isLt; omega) hs (by have := t.isLt; omega)
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma diagCohomProj_cup_summand (G : Type) [Group G] (ℓ : ℕ) [Fact ℓ.Prime]
    (n₁ n₂ a b : ℕ) (ha : a ≤ n₁) (hb : b ≤ n₂) (s : ℕ) (hs : s ≤ n₁ + n₂)
    (β : groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) (n₁ - a))
    (γ : groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) (n₂ - b)) :
    (a + b ≠ s →
      diagCohomProj G ℓ (n₁ + n₂) s hs
        (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) n₁ n₂ (n₁ + n₂) rfl
          (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) a (n₁ - a) n₁ (by omega)
            (diagMapSnd G ℓ a (cyclicBasisClass ℓ a)) (diagMapFst G ℓ (n₁ - a) β))
          (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) b (n₂ - b) n₂ (by omega)
            (diagMapSnd G ℓ b (cyclicBasisClass ℓ b)) (diagMapFst G ℓ (n₂ - b) γ))) = 0) ∧
    ((Even b ∨ ℓ = 2) → ∀ hab : a + b = s,
      diagCohomProj G ℓ (n₁ + n₂) s hs
        (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) n₁ n₂ (n₁ + n₂) rfl
          (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) a (n₁ - a) n₁ (by omega)
            (diagMapSnd G ℓ a (cyclicBasisClass ℓ a)) (diagMapFst G ℓ (n₁ - a) β))
          (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) b (n₂ - b) n₂ (by omega)
            (diagMapSnd G ℓ b (cyclicBasisClass ℓ b)) (diagMapFst G ℓ (n₂ - b) γ))) =
        groupCohomology.trivialCup (ZMod ℓ) G (n₁ - a) (n₂ - b) (n₁ + n₂ - s) (by omega) β γ) := by
  have hsign_b : ∀ k : ℕ, (Even b ∨ ℓ = 2) → ((-1 : ZMod ℓ) ^ (k * b)) = 1 := fun k h ↦ by
    rcases h with hb_ev | rfl
    · exact (hb_ev.mul_left k).neg_one_pow
    · rw [CharTwo.neg_eq (1 : ZMod 2), one_pow]
  have hcup_C : ∃ c : ZMod ℓ,
      groupCohomology.trivialCup (ZMod ℓ) (CyclicGrp ℓ) a b (a + b) rfl
        (cyclicBasisClass ℓ a) (cyclicBasisClass ℓ b) = c • cyclicBasisClass ℓ (a + b) ∧
      ((Even b ∨ ℓ = 2) → c = 1) := by
    by_cases h : Even b ∨ ℓ = 2
    · exact ⟨1, by rw [one_smul]; exact cyclicBasisClass_cup_eq ℓ a b (Or.inr h), fun _ ↦ rfl⟩
    · obtain ⟨c, hc⟩ := cyclicBasisClass_span ℓ (a + b)
        (groupCohomology.trivialCup (ZMod ℓ) (CyclicGrp ℓ) a b (a + b) rfl
          (cyclicBasisClass ℓ a) (cyclicBasisClass ℓ b))
      exact ⟨c, hc, fun h' ↦ absurd h' h⟩
  obtain ⟨c, hc, hc1⟩ := hcup_C
  have hring_eq :
      groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) n₁ n₂ (n₁ + n₂) rfl
        (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) a (n₁ - a) n₁ (by omega)
          (diagMapSnd G ℓ a (cyclicBasisClass ℓ a)) (diagMapFst G ℓ (n₁ - a) β))
        (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) b (n₂ - b) n₂ (by omega)
          (diagMapSnd G ℓ b (cyclicBasisClass ℓ b)) (diagMapFst G ℓ (n₂ - b) γ)) =
      (((-1 : ZMod ℓ) ^ ((n₁ - a) * b) * c) •
        groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) (a + b) (n₁ - a + (n₂ - b)) (n₁ + n₂)
          (by omega)
          (diagMapSnd G ℓ (a + b) (cyclicBasisClass ℓ (a + b)))
          (diagMapFst G ℓ (n₁ - a + (n₂ - b))
            (groupCohomology.trivialCup (ZMod ℓ) G (n₁ - a) (n₂ - b) (n₁ - a +
              (n₂ - b)) rfl β γ))) := by
    let ofD := fun m ↦ DirectSum.of
      (fun r ↦ (groupCohomology (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ)) r : Type)) m
    have hof_eq : ∀ (p q m : ℕ) (h : p + q = m) x y,
        ofD m (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) p q m h x y) =
          ofD p x * ofD q y := fun p q m h x y ↦ by
      subst h; exact (cohomologyRing_of_mul_of (ZMod ℓ) (G × CyclicGrp ℓ) p q x y).symm
    have h1 : ofD (n₁ + n₂) (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) n₁ n₂
          (n₁ + n₂) rfl
          (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) a (n₁ - a) n₁ (by omega)
            (diagMapSnd G ℓ a (cyclicBasisClass ℓ a)) (diagMapFst G ℓ (n₁ - a) β))
          (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) b (n₂ - b) n₂ (by omega)
            (diagMapSnd G ℓ b (cyclicBasisClass ℓ b)) (diagMapFst G ℓ (n₂ - b) γ))) =
        ((-1 : ZMod ℓ) ^ ((n₁ - a) * b) * c) •
          ofD (n₁ + n₂) (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ)
            (a + b) (n₁ - a + (n₂ - b)) (n₁ + n₂) (by omega)
            (diagMapSnd G ℓ (a + b) (cyclicBasisClass ℓ (a + b)))
            (diagMapFst G ℓ (n₁ - a + (n₂ - b))
              (groupCohomology.trivialCup (ZMod ℓ) G (n₁ - a) (n₂ - b) (n₁ - a +
                (n₂ - b)) rfl β γ))) := by
      have hof_smul : ∀ m (r : ZMod ℓ) x, ofD m (r • x) = r • ofD m x := fun m r x ↦
        (DirectSum.lof (ZMod ℓ) ℕ
          (fun d ↦ (groupCohomology (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ)) d : Type))
          m).map_smul r x
      rw [hof_eq, hof_eq, hof_eq, hof_eq, mul_assoc, ← mul_assoc (ofD (n₁ - a) _),
        groupCohomology.of_mul_of_gradedComm (n₁ - a) b, smul_mul_assoc, mul_smul_comm,
        ← mul_assoc (ofD a _), ← mul_assoc (ofD a _), cohomologyRing_of_mul_of,
        ← diagMapSnd_trivialCup, hc, map_smul, hof_smul, smul_mul_assoc, smul_mul_assoc,
        smul_smul, mul_assoc (ofD (a + b) _), cohomologyRing_of_mul_of, ← diagMapFst_trivialCup]
    have h2 := congrArg (fun z : groupCohomology.CohomologyRing (ZMod ℓ) (G × CyclicGrp ℓ) ↦ z
      (n₁ + n₂)) h1
    simpa only [ofD, DirectSum.smul_apply, DirectSum.of_eq_same] using h2
  have hproj := diagCohomProj_cup_diagMap G ℓ (a + b) (n₁ - a + (n₂ - b)) s (by omega)
    (groupCohomology.trivialCup (ZMod ℓ) G (n₁ - a) (n₂ - b) (n₁ - a + (n₂ - b)) rfl β γ)
  have hcast : ∀ (m : ℕ) (hm : a + b + (n₁ - a + (n₂ - b)) = m) (hs' : s ≤ m),
      diagCohomProj G ℓ m s hs'
        (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) (a + b) (n₁ - a + (n₂ - b)) m hm
          (diagMapSnd G ℓ (a + b) (cyclicBasisClass ℓ (a + b)))
          (diagMapFst G ℓ (n₁ - a + (n₂ - b))
            (groupCohomology.trivialCup (ZMod ℓ) G (n₁ - a) (n₂ - b) (n₁ - a +
              (n₂ - b)) rfl β γ))) =
      if h : s = a + b then
        groupCohomology.trivialCup (ZMod ℓ) G (n₁ - a) (n₂ - b) (m - s) (by omega) β γ
      else 0 := by
    rintro _ rfl _
    rw [hproj]
    by_cases h : s = a + b
    · rw [dite_eq_left h, dite_eq_left h]
      have htr : ∀ (r : ℕ) (hr : n₁ - a + (n₂ - b) = r) (hsum : (n₁ - a) + (n₂ - b) = r),
          hr ▸ groupCohomology.trivialCup (ZMod ℓ) G (n₁ - a) (n₂ - b) (n₁ - a + (n₂ - b)) rfl β γ =
          groupCohomology.trivialCup (ZMod ℓ) G (n₁ - a) (n₂ - b) r hsum β γ := by
        rintro _ rfl _; rfl
      exact htr _ (by omega) (by omega)
    · rw [dite_eq_right h, dite_eq_right h]
  constructor
  · intro hne
    rw [hring_eq, map_smul, hcast (n₁ + n₂) (by omega) hs, dite_eq_right (Ne.symm hne), smul_zero]
  · intro hev' hab
    rw [hring_eq, map_smul, hcast (n₁ + n₂) (by omega) hs, dite_eq_left hab.symm, hc1 hev',
      hsign_b (n₁ - a) hev', mul_one, one_smul]

/-- **Top-Slice Multiplicativity**: for a finite group `G`, if `α₁ ∈ H^{n₁}(G × C_ℓ)` vanishes in
slices `> t₁` and `α₂ ∈ H^{n₂}(G × C_ℓ)` vanishes in slices `> t₂` with `Even t₂ ∨ ℓ = 2`, then
the `(t₁ + t₂)`-th slice of `α₁ ⌣ α₂` equals the cup product of the top slices! -/
theorem diagCohomProj_top_cup (G : Type) [Group G] [Finite G] (ℓ : ℕ) [Fact ℓ.Prime]
    (n₁ n₂ t₁ t₂ : ℕ) (ht₁ : t₁ ≤ n₁) (ht₂ : t₂ ≤ n₂) (hev : Even t₂ ∨ ℓ = 2)
    (α₁ : groupCohomology (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ)) n₁)
    (α₂ : groupCohomology (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ)) n₂)
    (h1 : ∀ s (hs : s ≤ n₁), t₁ < s → diagCohomProj G ℓ n₁ s hs α₁ = 0)
    (h2 : ∀ s (hs : s ≤ n₂), t₂ < s → diagCohomProj G ℓ n₂ s hs α₂ = 0) :
    (∀ s (hs : s ≤ n₁ + n₂), t₁ + t₂ < s →
      diagCohomProj G ℓ (n₁ + n₂) s hs
        (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) n₁ n₂ (n₁ + n₂) rfl α₁ α₂) = 0) ∧
    diagCohomProj G ℓ (n₁ + n₂) (t₁ + t₂) (by omega)
        (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) n₁ n₂ (n₁ + n₂) rfl α₁ α₂) =
      groupCohomology.trivialCup (ZMod ℓ) G (n₁ - t₁) (n₂ - t₂) (n₁ + n₂ - (t₁ + t₂)) (by omega)
        (diagCohomProj G ℓ n₁ t₁ ht₁ α₁) (diagCohomProj G ℓ n₂ t₂ ht₂ α₂) := by
  have hexpand : ∀ (s : ℕ) (hs : s ≤ n₁ + n₂),
      diagCohomProj G ℓ (n₁ + n₂) s hs
        (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) n₁ n₂ (n₁ + n₂) rfl α₁ α₂) =
      ∑ a : Fin (n₁ + 1), ∑ b : Fin (n₂ + 1),
        diagCohomProj G ℓ (n₁ + n₂) s hs
          (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) n₁ n₂ (n₁ + n₂) rfl
            (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) a.val (n₁ - a.val) n₁ (by
              have := a.isLt; omega) (diagMapSnd G ℓ a.val (cyclicBasisClass ℓ a.val))
              (diagMapFst G ℓ (n₁ - a.val)
                (diagCohomProj G ℓ n₁ a.val (Nat.le_of_lt_succ a.isLt) α₁)))
            (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) b.val (n₂ - b.val) n₂ (by
              have := b.isLt; omega) (diagMapSnd G ℓ b.val (cyclicBasisClass ℓ b.val))
              (diagMapFst G ℓ (n₂ - b.val)
                (diagCohomProj G ℓ n₂ b.val (Nat.le_of_lt_succ b.isLt) α₂)))) := fun s hs ↦ by
    conv_lhs => rw [diagCohomProj_recon G ℓ n₁ α₁, diagCohomProj_recon G ℓ n₂ α₂]
    rw [map_sum, map_sum]
    simp_rw [map_sum, LinearMap.sum_apply, map_sum]
    exact Finset.sum_comm
  constructor
  · intro s hs hgt
    rw [hexpand s hs]; refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases ha : t₁ < a.val
    · rw [h1 a.val (Nat.le_of_lt_succ a.isLt) ha]; simp
    · by_cases hb : t₂ < b.val
      · rw [h2 b.val (Nat.le_of_lt_succ b.isLt) hb]; simp
      · exact (diagCohomProj_cup_summand G ℓ n₁ n₂ a.val b.val (Nat.le_of_lt_succ a.isLt)
          (Nat.le_of_lt_succ b.isLt) s hs _ _).1 (by omega)
  · rw [hexpand (t₁ + t₂) (by omega), Finset.sum_eq_single ⟨t₁, Nat.lt_succ_of_le ht₁⟩]
    · rw [Finset.sum_eq_single ⟨t₂, Nat.lt_succ_of_le ht₂⟩]
      · exact (diagCohomProj_cup_summand G ℓ n₁ n₂ t₁ t₂ ht₁ ht₂ (t₁ + t₂) (by omega) _ _).2
          hev rfl
      · intro b _ hb
        by_cases hbgt : t₂ < b.val
        · rw [h2 b.val (Nat.le_of_lt_succ b.isLt) hbgt]; simp
        · exact (diagCohomProj_cup_summand G ℓ n₁ n₂ t₁ b.val ht₁ (Nat.le_of_lt_succ b.isLt)
            (t₁ + t₂) (by omega) _ _).1
            (by have : b.val ≠ t₂ := fun h ↦ hb (Fin.ext h); omega)
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hagt : t₁ < a.val
      · rw [h1 a.val (Nat.le_of_lt_succ a.isLt) hagt]; simp
      · by_cases hbgt : t₂ < b.val
        · rw [h2 b.val (Nat.le_of_lt_succ b.isLt) hbgt]; simp
        · exact (diagCohomProj_cup_summand G ℓ n₁ n₂ a.val b.val (Nat.le_of_lt_succ a.isLt)
            (Nat.le_of_lt_succ b.isLt) (t₁ + t₂) (by omega) _ _).1
            (by have : a.val ≠ t₁ := fun h ↦ ha (Fin.ext h); omega)
    · intro h; exact absurd (Finset.mem_univ _) h
end DiagProdKunneth
end PaperLib.Algebra.KTheory.QuillenFiniteField

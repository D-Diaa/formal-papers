/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlQuatRes
public import PaperLib.RepresentationTheory.Homological.CupProduct.Ring

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Homology.Monoidal.Cup
import TauCeti.Algebra.Homology.Monoidal.Summand

/-!
# 4-Periodicity and Mod-`2` Bockstein Squaring on `H^*(Q_{4m}; 𝔽₂)`

Using the 4-periodic resolution `GlQuatRes.quatResolution`, establishes:
1. **4-Periodicity (`trivialCup_quat_periodicity_bijective`)**: for any nonzero
   `z ∈ H^4(Q_{4m}; 𝔽₂)`, cup product `· ⌣ z : H^n(Q_{4m}; 𝔽₂) → H^{n+4}(Q_{4m}; 𝔽₂)` is bijective.
2. **Mod-`2` Squaring / Bockstein Isomorphism (`quatSq_degOne_injective`, `quatSqEquiv`)**:
   the natural `𝔽₂`-linear squaring map `x ↦ x ⌣ x : H^1(Q_{4m}; 𝔽₂) ≃ₗ[𝔽₂] H^2(Q_{4m}; 𝔽₂)`.

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton Univ. Press, 1956, Ch. XII, §7.
* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §7.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex Finsupp
open scoped BigOperators DirectSum TensorProduct

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

namespace QuatPresentation

variable {Q : Type} [Group Q] (P : QuatPresentation Q)

include P in
/-- **4-Periodicity of `H^*(Q_{4m}; 𝔽₂)` via Cup Product**:
for ANY nonzero `z ∈ H^4(Q; 𝔽₂)` and every `n : ℕ`, cup product with `z` is a bijection
`H^n(Q; 𝔽₂) → H^{n+4}(Q; 𝔽₂)`. -/
theorem trivialCup_quat_periodicity_bijective
    (z : groupCohomology (Rep.trivial (ZMod 2) Q (ZMod 2)) 4) (hz : z ≠ 0) (n : ℕ) :
    Function.Bijective (fun x ↦ groupCohomology.trivialCup (ZMod 2) Q n 4 (n + 4) rfl x z) := by
  let T := Rep.trivial (ZMod 2) Q (ZMod 2)
  let R := P.quatResolution
  let Y := R.complex.linearYonedaObj (ZMod 2) T
  have hd_zero : ∀ i j : ℕ, Y.d i j = 0 := P.quatResolution_linearYoneda_d
  -- Build an explicit diagonal `D : R.complex ⟶ R.complex ⊗ R.complex` from `barDiagonal`.
  let π0 : R.complex.X 0 ⟶ T := R.π.f 0
  let πB : (Rep.barComplex (ZMod 2) Q).X 0 ⟶ T := (Rep.barResolution (ZMod 2) Q).π.f 0
  let ψ : R.complex ⟶ Rep.barComplex (ZMod 2) Q :=
    ProjectiveResolution.lift (𝟙 T) R (Rep.barResolution (ZMod 2) Q)
  let φ : Rep.barComplex (ZMod 2) Q ⟶ R.complex :=
    ProjectiveResolution.lift (𝟙 T) (Rep.barResolution (ZMod 2) Q) R
  have hψ0 : ψ.f 0 ≫ πB = π0 :=
    (ProjectiveResolution.lift_commutes_zero (𝟙 T) R (Rep.barResolution (ZMod 2) Q)).trans
      (Category.comp_id _)
  have hφ0 : φ.f 0 ≫ π0 = πB :=
    (ProjectiveResolution.lift_commutes_zero (𝟙 T) (Rep.barResolution (ZMod 2) Q) R).trans
      (Category.comp_id _)
  let D : R.complex ⟶ HomologicalComplex.tensorObj R.complex R.complex :=
    ψ ≫ barDiagonal (ZMod 2) Q ≫ HomologicalComplex.tensorHom φ φ
  have hD0 : D.f 0 ≫ HomologicalComplex.mapBifunctorDesc (fun p q h ↦
      have hp : p = 0 := by have hpq : p + q = 0 := h; omega
      have hq : q = 0 := by have hpq : p + q = 0 := h; omega
      ((R.complex.XIsoOfEq hp).hom ⊗ₘ (R.complex.XIsoOfEq hq).hom) ≫
        (π0 ⊗ₘ π0) ≫ (trivialPairing (ZMod 2) Q)) = π0 := by
    let tAugB : (HomologicalComplex.tensorObj (Rep.barComplex (ZMod 2) Q)
        (Rep.barComplex (ZMod 2) Q)).X 0 ⟶ T :=
      HomologicalComplex.mapBifunctorDesc fun p q h ↦
        have hp : p = 0 := by have hpq : p + q = 0 := h; omega
        have hq : q = 0 := by have hpq : p + q = 0 := h; omega
        (((Rep.barComplex (ZMod 2) Q).XIsoOfEq hp).hom ⊗ₘ
          ((Rep.barComplex (ZMod 2) Q).XIsoOfEq hq).hom) ≫
          (πB ⊗ₘ πB) ≫ (trivialPairing (ZMod 2) Q)
    have hbar0 : (barDiagonal (ZMod 2) Q).f 0 ≫ tAugB = πB := by
      have hunique : ∀ α β : (Rep.barComplex (ZMod 2) Q).X 0 ⟶ T,
          α ≠ 0 → β ≠ 0 → α = β := fun α β hα hβ ↦ by
        have hne : ∀ γ : (Rep.barComplex (ZMod 2) Q).X 0 ⟶ T,
            γ ≠ 0 → γ.hom (Finsupp.single (Fin.elim0 : Fin 0 → Q)
              (MonoidAlgebra.single (1 : Q) (1 : ZMod 2))) ≠ 0 := fun γ hγ h0 ↦ hγ <| by
          refine Rep.free_ext (ZMod 2) Q _ _ _ fun g ↦ ?_
          have hg : g = Fin.elim0 := Subsingleton.elim _ _
          subst hg; exact h0
        have h1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := fun x hx ↦ by
          fin_cases x
          · exact absurd rfl hx
          · rfl
        refine Rep.free_ext (ZMod 2) Q _ _ _ fun g ↦ ?_
        have hg : g = Fin.elim0 := Subsingleton.elim _ _
        subst hg
        exact (h1 _ (hne α hα)).trans (h1 _ (hne β hβ)).symm
      let YB := (Rep.barComplex (ZMod 2) Q).linearYonedaObj (ZMod 2) T
      let u0 : groupCohomology T 0 := (groupCohomology.H0IsoOfIsTrivial T).inv (1 : ZMod 2)
      have hu0_ne : u0 ≠ 0 := fun h0 ↦ by
        have h1 := congrArg (groupCohomology.H0IsoOfIsTrivial T).hom h0
        rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply, map_zero] at h1
        exact one_ne_zero h1
      let uB : YB.homology 0 :=
        HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso T).hom 0 u0
      have huB_ne : uB ≠ 0 := fun h0 ↦ hu0_ne <|
        ((ModuleCat.mono_iff_injective (HomologicalComplex.homologyMap
          (groupCohomology.inhomogeneousCochainsIso T).hom 0)).mp inferInstance)
          (h0.trans (map_zero _).symm)
      obtain ⟨cB, hcB⟩ := YB.moduleCat_homologyπ_surjective 0 uB
      have hcB_ne : YB.iCycles 0 cB ≠ 0 := fun h0 ↦ huB_ne <| by
        have hc0 : cB = 0 := YB.moduleCat_iCycles_injective 0 (h0.trans (map_zero _).symm)
        rw [← hcB, hc0, map_zero]
      have hπB_ne : πB ≠ 0 := fun h0 ↦ hu0_ne <| by
        have hz := groupCohomologyIso_zero_unit (Rep.barResolution (ZMod 2) Q)
        have hdB : YB.d 0 1 πB = 0 := by
          change (Rep.barComplex (ZMod 2) Q).d 1 0 ≫ πB = 0
          exact (Rep.barResolution (ZMod 2) Q).complex_d_comp_π_f_zero
        have hcyc0 : YB.cyclesMk πB 1 (by simp) hdB = 0 := by
          apply YB.moduleCat_iCycles_injective 0
          rw [map_zero]
          exact (HomologicalComplex.i_cyclesMk (C := ModuleCat (ZMod 2))
            YB πB 1 (by simp) hdB).trans h0
        change (groupCohomologyIso T 0 (Rep.barResolution (ZMod 2) Q)).hom u0 =
          YB.homologyπ 0 (YB.cyclesMk πB 1 (by simp) hdB) at hz
        rw [hcyc0, map_zero] at hz
        exact ((ModuleCat.mono_iff_injective
          (groupCohomologyIso T 0 (Rep.barResolution (ZMod 2) Q)).hom).mp inferInstance)
          (hz.trans (map_zero _).symm)
      have hcB_eq : YB.iCycles 0 cB = πB := hunique _ _ hcB_ne hπB_ne
      have hcupB : TauCeti.ChainComplex.cup (ZMod 2) (barDiagonal (ZMod 2) Q)
          (trivialPairing (ZMod 2) Q) 0 0 0 rfl uB uB = uB := by
        rw [cup_barDiagonal_eq_trivialCup (k := ZMod 2) (G := Q) 0 0 0 rfl u0 u0,
          groupCohomology.trivialCup_one_left]
      have hdiag_ne : (barDiagonal (ZMod 2) Q).f 0 ≫ tAugB ≠ 0 := fun h0 ↦ huB_ne <| by
        rw [← hcupB, ← hcB]
        rw [TauCeti.ChainComplex.cup_homologyπ (barDiagonal (ZMod 2) Q)
          (trivialPairing (ZMod 2) Q) 0 0 0 rfl cB cB]
        have hcz : YB.iCycles 0 (TauCeti.ChainComplex.cupCycles (ZMod 2) (barDiagonal (ZMod 2) Q)
            (trivialPairing (ZMod 2) Q) 0 0 0 rfl cB cB) = 0 := by
          let gB : (Rep.barComplex (ZMod 2) Q).X 0 ⟶ T := YB.iCycles 0 cB
          have hgB : gB = πB := hcB_eq
          rw [TauCeti.ChainComplex.iCycles_cupCycles]
          change TauCeti.ChainComplex.cupCochain (ZMod 2) (barDiagonal (ZMod 2) Q)
            (trivialPairing (ZMod 2) Q) 0 0 0 rfl gB gB = 0
          rw [TauCeti.ChainComplex.cupCochain_apply, hgB]
          have htc : TauCeti.ChainComplex.tensorCochain (trivialPairing (ZMod 2) Q) πB πB 0 =
              tAugB := by
            refine HomologicalComplex.mapBifunctor.hom_ext fun p q h ↦ ?_
            have hp : p = 0 := by have hpq : p + q = 0 := h; omega
            have hq : q = 0 := by have hpq : p + q = 0 := h; omega
            subst hp; subst hq
            simp only [tAugB, HomologicalComplex.ι_mapBifunctorDesc,
              HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id]
            erw [Category.id_comp]
            exact TauCeti.ChainComplex.ιTensorObj_tensorCochain (trivialPairing (ZMod 2) Q)
              πB πB 0 rfl
          rw [htc]; exact h0
        have hsub0 : TauCeti.ChainComplex.cupCycles (ZMod 2) (barDiagonal (ZMod 2) Q)
            (trivialPairing (ZMod 2) Q) 0 0 0 rfl cB cB = 0 :=
          YB.moduleCat_iCycles_injective 0 (hcz.trans (map_zero _).symm)
        rw [hsub0, map_zero]
      exact hunique _ _ hdiag_ne hπB_ne
    -- Transport `hbar0` via `ψ.f 0` and `φ.f 0 ⊗ φ.f 0`:
    dsimp only [D]
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc]
    have hnat : (HomologicalComplex.tensorHom φ φ).f 0 ≫
        HomologicalComplex.mapBifunctorDesc (fun p q h ↦
          have hp : p = 0 := by have hpq : p + q = 0 := h; omega
          have hq : q = 0 := by have hpq : p + q = 0 := h; omega
          ((R.complex.XIsoOfEq hp).hom ⊗ₘ (R.complex.XIsoOfEq hq).hom) ≫
            (π0 ⊗ₘ π0) ≫ (trivialPairing (ZMod 2) Q)) = tAugB := by
      refine HomologicalComplex.mapBifunctor.hom_ext fun p q h ↦ ?_
      have hp : p = 0 := by have hpq : p + q = 0 := h; omega
      have hq : q = 0 := by have hpq : p + q = 0 := h; omega
      subst hp; subst hq
      change HomologicalComplex.ιTensorObj (Rep.barComplex (ZMod 2) Q)
          (Rep.barComplex (ZMod 2) Q) 0 0 0 rfl ≫ _ = _
      rw [HomologicalComplex.ι_tensorHom_assoc, HomologicalComplex.ι_mapBifunctorDesc,
        HomologicalComplex.ι_mapBifunctorDesc]
      dsimp only [tAugB]
      simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id]
      erw [Category.id_comp, Category.id_comp]
      rw [tensorHom_comp_tensorHom_assoc, hφ0]
    rw [hnat, hbar0, hψ0]
  -- Canonical zero-differential isomorphism `eH m : Y.homology m ≅ Y.X m`:
  let eH : ∀ m : ℕ, Y.homology m ≅ Y.X m := fun m ↦
    (ShortComplex.LeftHomologyData.ofZeros (Y.sc m)
      (hd_zero ((ComplexShape.up ℕ).prev m) m)
      (hd_zero m ((ComplexShape.up ℕ).next m))).homologyIso
  have heH_π : ∀ (m : ℕ) (c : Y.cycles m), (eH m).hom (Y.homologyπ m c) = Y.iCycles m c :=
    fun m c ↦ by
      let hZ := ShortComplex.LeftHomologyData.ofZeros (Y.sc m)
        (hd_zero ((ComplexShape.up ℕ).prev m) m)
        (hd_zero m ((ComplexShape.up ℕ).next m))
      have hcomp := ConcreteCategory.congr_hom hZ.homologyπ_comp_homologyIso_hom c
      have hcyc := ConcreteCategory.congr_hom hZ.cyclesIso_hom_comp_i c
      have hπid : hZ.π = 𝟙 _ := rfl
      have hiid : hZ.i = 𝟙 _ := rfl
      rw [hπid, Category.comp_id] at hcomp
      rw [hiid, Category.comp_id] at hcyc
      exact hcomp.trans hcyc
  have hzero_hom_inj : ∀ (m : ℕ) (c : Y.cycles m),
      Y.homologyπ m c = 0 → Y.iCycles m c = 0 := fun m c h0 ↦ by
    have hval := heH_π m c
    rw [h0, map_zero] at hval
    exact hval.symm
  -- Explicit 4-periodicity identifications on `R.complex` (avoiding implicit-transparency issues):
  have hX4 : ∀ k : ℕ, R.complex.X k = R.complex.X (k + 4) := fun _ ↦ rfl
  have hd4 : ∀ k : ℕ, R.complex.d (k + 1) k ≫ eqToHom (hX4 k) =
      eqToHom (hX4 (k + 1)) ≫ R.complex.d (k + 5) (k + 4) := fun k ↦ by
    rw [P.quatResolution_d k, P.quatResolution_d (k + 4)]
    change P.quatDiff k ≫ 𝟙 _ = 𝟙 _ ≫ P.quatDiff (k + 4)
    rw [Category.comp_id, Category.id_comp]; rfl
  have hπ0_ne : π0 ≠ 0 := fun h0 ↦ by
    let u0 : groupCohomology T 0 := (groupCohomology.H0IsoOfIsTrivial T).inv (1 : ZMod 2)
    have hu0_ne : u0 ≠ 0 := fun hu0 ↦ by
      have h1 := congrArg (groupCohomology.H0IsoOfIsTrivial T).hom hu0
      rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply, map_zero] at h1
      exact one_ne_zero h1
    have h0_d : Y.d 0 1 π0 = 0 := by rw [hd_zero 0 1]; rfl
    have hz := groupCohomologyIso_zero_unit R
    have hcyc0 : Y.cyclesMk π0 1 (by simp) h0_d = 0 := by
      apply Y.moduleCat_iCycles_injective 0
      rw [map_zero]
      exact (HomologicalComplex.i_cyclesMk (C := ModuleCat (ZMod 2)) Y π0 1
        (by simp) h0_d).trans h0
    change (groupCohomologyIso T 0 R).hom u0 =
      Y.homologyπ 0 (Y.cyclesMk π0 1 (by simp) h0_d) at hz
    rw [hcyc0, map_zero] at hz
    exact hu0_ne ((groupCohomologyIso T 0 R).toLinearEquiv.injective (hz.trans (map_zero _).symm))
  -- Since `H^4(Q; 𝔽₂)` is 1-dimensional and `z ≠ 0`, `z` corresponds to `e4 := eqToHom ≫ π0`!
  let e4 : R.complex.X 4 ⟶ T := eqToHom (hX4 0).symm ≫ π0
  have he4_d : Y.d 4 5 e4 = 0 := by rw [hd_zero 4 5]; rfl
  let c4 : Y.cycles 4 := Y.cyclesMk e4 5 (by simp) he4_d
  let z4 : Y.homology 4 := Y.homologyπ 4 c4
  have hz_eq : (groupCohomologyIso T 4 R).hom z = z4 := by
    have h1 : P.quatCohomIsoFun 4 ((groupCohomologyIso T 4 R).hom z) =
        P.quatCohomIsoFun 4 z4 := by
      have hne_z : P.quatCohomIsoFun 4 ((groupCohomologyIso T 4 R).hom z) ≠ 0 := fun h0 ↦
        hz ((groupCohomologyIso T 4 R).toLinearEquiv.injective
          (((P.quatCohomIsoFun 4).injective (h0.trans (map_zero _).symm)).trans (map_zero _).symm))
      have hne_4 : P.quatCohomIsoFun 4 z4 ≠ 0 := by
        intro h0
        have hz40 : z4 = 0 := (P.quatCohomIsoFun 4).injective (h0.trans (map_zero _).symm)
        have he0 : e4 = 0 :=
          (HomologicalComplex.i_cyclesMk (C := ModuleCat (ZMod 2)) Y e4 5
            (by simp) he4_d).symm.trans (hzero_hom_inj 4 c4 hz40)
        apply hπ0_ne
        have hcomp := congrArg (eqToHom (hX4 0) ≫ ·) he0
        dsimp only [e4] at hcomp
        rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, comp_zero] at hcomp
        exact hcomp
      -- Both are nonzero functions `Fin (quatRank 4) → ZMod 2` (`quatRank 4 = 1`), hence equal!
      funext i
      have hi_uniq : ∀ j : Fin (quatRank 4), j = i := fun j ↦ Fin.ext <| by
        have h1 : quatRank 4 = 1 := rfl
        have hj := j.isLt; have hi := i.isLt; omega
      have hne1 : P.quatCohomIsoFun 4 ((groupCohomologyIso T 4 R).hom z) i ≠ 0 := fun h0 ↦
        hne_z (funext fun j ↦ by rw [hi_uniq j]; exact h0)
      have hne2 : P.quatCohomIsoFun 4 z4 i ≠ 0 := fun h0 ↦
        hne_4 (funext fun j ↦ by rw [hi_uniq j]; exact h0)
      generalize ha : P.quatCohomIsoFun 4 ((groupCohomologyIso T 4 R).hom z) i = a at hne1 ⊢
      generalize hb : P.quatCohomIsoFun 4 z4 i = b at hne2 ⊢
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd rfl hne1 | exact absurd rfl hne2
    exact (P.quatCohomIsoFun 4).injective h1
  -- Construct the chain endomorphism `Φ : R.complex ⟶ R.complex` given by `(id ⊗ e4) ∘ D_{k+4}`!
  let rightUnit : ∀ (X : Rep (ZMod 2) Q), (X ⊗ T : Rep (ZMod 2) Q) ⟶ X := fun X ↦ (ρ_ X).hom
  have hrightUnit_nat : ∀ {X Y : Rep (ZMod 2) Q} (f : X ⟶ Y),
      (f ⊗ₘ 𝟙 T) ≫ rightUnit Y = rightUnit X ≫ f := fun f ↦ by
    dsimp only [rightUnit]
    rw [MonoidalCategory.tensorHom_id]
    exact MonoidalCategory.rightUnitor_naturality f
  have hrightUnit_pair : ∀ {X : Rep (ZMod 2) Q} (α : X ⟶ T),
      rightUnit X ≫ α = (α ⊗ₘ 𝟙 T) ≫ trivialPairing (ZMod 2) Q := fun α ↦ by
    dsimp only [rightUnit]
    have heq : trivialPairing (ZMod 2) Q = (ρ_ T).hom := MonoidalCategory.unitors_equal
    rw [heq, MonoidalCategory.tensorHom_id]
    exact (MonoidalCategory.rightUnitor_naturality α).symm
  let projE4 : ∀ k : ℕ, (HomologicalComplex.tensorObj R.complex R.complex).X (k + 4) ⟶
      R.complex.X k := fun k ↦
    HomologicalComplex.mapBifunctorDesc fun p q _ ↦
      if h : p = k ∧ q = 4 then
        ((R.complex.XIsoOfEq h.1).hom ⊗ₘ (R.complex.XIsoOfEq h.2).hom) ≫
          (𝟙 (R.complex.X k) ⊗ₘ e4) ≫ rightUnit (R.complex.X k)
      else 0
  have hprojE4_cup : ∀ (k : ℕ) (α : R.complex.X k ⟶ T),
      projE4 k ≫ α = TauCeti.ChainComplex.tensorCochain (trivialPairing (ZMod 2) Q) α e4 (k + 4) :=
    fun k α ↦ by
      refine HomologicalComplex.mapBifunctor.hom_ext fun p q hpq ↦ ?_
      change HomologicalComplex.ιTensorObj R.complex R.complex p q (k + 4) hpq ≫ _ = _
      rw [HomologicalComplex.ι_mapBifunctorDesc_assoc]
      by_cases h : p = k ∧ q = 4
      · rcases h with ⟨rfl, rfl⟩
        rw [dite_eq_left ⟨rfl, rfl⟩,
          TauCeti.ChainComplex.ιTensorObj_tensorCochain
            (trivialPairing (ZMod 2) Q) α e4 (p + 4) rfl]
        simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id,
          Category.assoc, hrightUnit_pair]
        erw [Category.id_comp]
        rw [tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
      · rw [dite_eq_right h, zero_comp]
        have hne : p ≠ k := fun hpk ↦ h ⟨hpk, by have : p + q = k + 4 := hpq; omega⟩
        rw [TauCeti.ChainComplex.ιTensorObj_tensorCochain_of_ne_left _ _ _ hpq hne]
  let Φ : R.complex ⟶ R.complex :=
    { f := fun k ↦ eqToHom (hX4 k) ≫ D.f (k + 4) ≫ projE4 k
      comm' := fun i j hij ↦ by
        rcases hij with rfl
        change (eqToHom (hX4 (j + 1)) ≫ D.f (j + 5) ≫ projE4 (j + 1)) ≫ R.complex.d (j + 1) j =
          R.complex.d (j + 1) j ≫ eqToHom (hX4 j) ≫ D.f (j + 4) ≫ projE4 j
        rw [Category.assoc, Category.assoc, ← Category.assoc (R.complex.d (j + 1) j), hd4 j,
          Category.assoc]
        congr 1
        rw [← D.comm_assoc (j + 5) (j + 4)]
        congr 1
        symm
        refine HomologicalComplex.mapBifunctor.hom_ext fun p q hpq ↦ ?_
        have hpq' : p + q = j + 5 := hpq
        change HomologicalComplex.ιTensorObj R.complex R.complex p q (j + 5) hpq' ≫
            ((HomologicalComplex.tensorObj R.complex R.complex).d (j + 5) (j + 4) ≫ projE4 j) =
          HomologicalComplex.ιTensorObj R.complex R.complex p q (j + 5) hpq' ≫
            (projE4 (j + 1) ≫ R.complex.d (j + 1) j)
        rw [HomologicalComplex.ι_mapBifunctorDesc_assoc, ← Category.assoc]
        have hd_eq : (HomologicalComplex.tensorObj R.complex R.complex).d (j + 5) (j + 4) =
            HomologicalComplex.mapBifunctor.D₁ R.complex R.complex (curriedTensor (Rep (ZMod 2) Q))
              (ComplexShape.down ℕ) (j + 5) (j + 4) +
            HomologicalComplex.mapBifunctor.D₂ R.complex R.complex (curriedTensor (Rep (ZMod 2) Q))
              (ComplexShape.down ℕ) (j + 5) (j + 4) :=
          HomologicalComplex.mapBifunctor.d_eq _ _ _ _ (j + 5) (j + 4)
        rw [hd_eq, Preadditive.comp_add, Preadditive.add_comp]
        have hD1 : HomologicalComplex.ιTensorObj R.complex R.complex p q (j + 5) hpq' ≫
              HomologicalComplex.mapBifunctor.D₁ R.complex R.complex
                (curriedTensor (Rep (ZMod 2) Q))
                (ComplexShape.down ℕ) (j + 5) (j + 4) ≫ projE4 j =
            (if h : p = j + 1 ∧ q = 4 then
              ((R.complex.XIsoOfEq h.1).hom ⊗ₘ (R.complex.XIsoOfEq h.2).hom) ≫
                (𝟙 (R.complex.X (j + 1)) ⊗ₘ e4) ≫ rightUnit (R.complex.X (j + 1))
            else 0) ≫ R.complex.d (j + 1) j := by
          rw [← Category.assoc]
          rcases p with _ | p'
          · have hq5 : q = j + 5 := by omega
            subst hq5
            rw [ChainComplex.ιTensorObj_D₁_zero R.complex R.complex (j + 4), zero_comp,
              dite_eq_right (by omega), zero_comp]
          · rw [ChainComplex.ιTensorObj_D₁_succ R.complex R.complex p' q (j + 4) hpq',
              Category.assoc, HomologicalComplex.ι_mapBifunctorDesc]
            by_cases h : p' = j ∧ q = 4
            · rcases h with ⟨rfl, rfl⟩
              rw [dite_eq_left ⟨rfl, rfl⟩, dite_eq_left ⟨rfl, rfl⟩]
              simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
                MonoidalCategory.id_tensorHom_id, Category.assoc,
                ← hrightUnit_nat, ← MonoidalCategory.tensorHom_id]
              erw [Category.id_comp, Category.id_comp]
              rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
                Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
            · have hnot : ¬ (p' + 1 = j + 1 ∧ q = 4) := fun ⟨_h1, h2⟩ ↦ h ⟨by omega, h2⟩
              rw [dite_eq_right h, dite_eq_right hnot, comp_zero, zero_comp]
        have hD2 : HomologicalComplex.ιTensorObj R.complex R.complex p q (j + 5) hpq' ≫
              HomologicalComplex.mapBifunctor.D₂ R.complex R.complex
                (curriedTensor (Rep (ZMod 2) Q))
                (ComplexShape.down ℕ) (j + 5) (j + 4) ≫ projE4 j = 0 := by
          rw [← Category.assoc]
          rcases q with _ | q'
          · have hp5 : p = j + 5 := by omega
            subst hp5
            rw [ChainComplex.ιTensorObj_D₂_zero R.complex R.complex (j + 4), zero_comp]
          · rw [ChainComplex.ιTensorObj_D₂_succ R.complex R.complex p q' (j + 4) hpq',
              Preadditive.zsmul_comp, Category.assoc, HomologicalComplex.ι_mapBifunctorDesc]
            by_cases h : p = j ∧ q' = 4
            · rcases h with ⟨rfl, rfl⟩
              rw [dite_eq_left ⟨rfl, rfl⟩]
              have hd5e4 : R.complex.d 5 4 ≫ e4 = 0 := by
                rw [P.quatResolution_d 4]; exact P.quatDiff_comp_trivial_eq_zero 4 e4
              simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
                Category.id_comp, MonoidalCategory.id_tensorHom,
                ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hd5e4,
                MonoidalPreadditive.whiskerLeft_zero, zero_comp, smul_zero]
            · rw [dite_eq_right h, comp_zero, smul_zero]
        rw [Category.assoc, Category.assoc, hD1, hD2, add_zero] }
  -- Prove `Φ.f 0 ≫ π0 = π0` (so `Φ` lifts `𝟙 T`!) via `1 ⌣ z = z`!
  have hΦ0 : Φ.f 0 ≫ π0 = π0 := by
    have hcup_id : eqToHom (hX4 0).symm ≫ Φ.f 0 ≫ π0 =
        TauCeti.ChainComplex.cupCochain (ZMod 2) D (trivialPairing (ZMod 2) Q) 0 4 4 rfl π0 e4 := by
      dsimp only [Φ]
      rw [← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
        Category.assoc, hprojE4_cup 0 π0, TauCeti.ChainComplex.cupCochain_apply]
    have h0_d : Y.d 0 1 π0 = 0 := by rw [hd_zero 0 1]; rfl
    let c0 : Y.cycles 0 := Y.cyclesMk π0 1 (by simp) h0_d
    let z0 : Y.homology 0 := Y.homologyπ 0 c0
    have hz0_eq : z0 = (groupCohomologyIso T 0 R).hom
        ((groupCohomology.H0IsoOfIsTrivial T).inv (1 : ZMod 2)) :=
      (groupCohomologyIso_zero_unit R).symm
    have hcup_eq : TauCeti.ChainComplex.cup (ZMod 2) D (trivialPairing (ZMod 2) Q) 0 4 4 rfl z0 z4 =
        z4 := by
      rw [hz0_eq, ← hz_eq, groupCohomologyIso_trivialCup_eq_cup R D hD0 0 4 4 rfl,
        groupCohomology.trivialCup_one_left]
    have hΦ_d : Y.d 4 5 (eqToHom (hX4 0).symm ≫ Φ.f 0 ≫ π0) = 0 := by rw [hd_zero 4 5]; rfl
    let cΦ : Y.cycles 4 := Y.cyclesMk (eqToHom (hX4 0).symm ≫ Φ.f 0 ≫ π0) 5 (by simp) hΦ_d
    have hπ_eq : Y.homologyπ 4 cΦ = z4 := by
      have hcc := TauCeti.ChainComplex.cup_homologyπ D (trivialPairing (ZMod 2) Q) 0 4 4 rfl c0 c4
      rw [← hcup_eq, hcc]
      congr 1
      apply Y.moduleCat_iCycles_injective 4
      have h1 : Y.iCycles 4 cΦ = eqToHom (hX4 0).symm ≫ Φ.f 0 ≫ π0 :=
        HomologicalComplex.i_cyclesMk (C := ModuleCat (ZMod 2)) Y _ 5 (by simp) hΦ_d
      have h2 : Y.iCycles 0 c0 = π0 :=
        HomologicalComplex.i_cyclesMk (C := ModuleCat (ZMod 2)) Y _ 1 (by simp) h0_d
      have h3 : Y.iCycles 4 c4 = e4 :=
        HomologicalComplex.i_cyclesMk (C := ModuleCat (ZMod 2)) Y _ 5 (by simp) he4_d
      rw [TauCeti.ChainComplex.iCycles_cupCycles]
      exact h1.trans (hcup_id.trans (by rw [← h2, ← h3]))
    have hsub : Y.homologyπ 4 (cΦ - c4) = 0 := by rw [map_sub, hπ_eq, sub_self]
    have hi0 := hzero_hom_inj 4 (cΦ - c4) hsub
    have h1 : Y.iCycles 4 cΦ = eqToHom (hX4 0).symm ≫ Φ.f 0 ≫ π0 :=
      HomologicalComplex.i_cyclesMk (C := ModuleCat (ZMod 2)) Y _ 5 (by simp) hΦ_d
    have h3 : Y.iCycles 4 c4 = e4 :=
      HomologicalComplex.i_cyclesMk (C := ModuleCat (ZMod 2)) Y _ 5 (by simp) he4_d
    rw [map_sub, h1, h3] at hi0
    have heq := congrArg (eqToHom (hX4 0) ≫ ·) (sub_eq_zero.mp hi0)
    dsimp only [e4] at heq
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at heq
    exact heq
  -- Hence `Φ ≃ 𝟙 R.complex` by `ProjectiveResolution.liftHomotopy`!
  have hΦ_homotopy : Nonempty (Homotopy Φ (𝟙 R.complex)) := by
    refine ⟨ProjectiveResolution.liftHomotopy (P := R) (Q := R) (𝟙 T) Φ (𝟙 R.complex) ?_ ?_⟩
    · refine HomologicalComplex.Hom.ext (funext fun i ↦ ?_)
      cases i with
      | zero => exact hΦ0.trans (Category.comp_id _).symm
      | succ r =>
        exact (HomologicalComplex.isZero_single_obj_X _ 0 _ (r + 1) r.succ_ne_zero).eq_of_tgt _ _
    · refine HomologicalComplex.Hom.ext (funext fun i ↦ ?_)
      cases i with
      | zero => exact (Category.id_comp _).trans (Category.comp_id _).symm
      | succ r =>
        exact (HomologicalComplex.isZero_single_obj_X _ 0 _ (r + 1) r.succ_ne_zero).eq_of_tgt _ _
  -- Since `Φ ≃ 𝟙 R.complex` and every coboundary into `T` vanishes, `Φ.f n ≫ α = α` directly!
  have hΦ_act : ∀ (α : R.complex.X n ⟶ T), Φ.f n ≫ α = α := fun α ↦ by
    obtain ⟨h⟩ := hΦ_homotopy
    have hc := congrArg (· ≫ α) (h.comm n)
    rw [Preadditive.add_comp, Preadditive.add_comp, HomologicalComplex.id_f, Category.id_comp] at hc
    have hd_triv : ∀ (k : ℕ) (β : R.complex.X k ⟶ T), R.complex.d (k + 1) k ≫ β = 0 := fun k β ↦ by
      rw [P.quatResolution_d k]; exact P.quatDiff_comp_trivial_eq_zero k β
    have hprev : prevD n h.hom ≫ α = 0 := by
      rw [prevD_eq h.hom (j' := n + 1) (by simp), Category.assoc, hd_triv n α, comp_zero]
    have hnext : dNext n h.hom ≫ α = 0 := by
      cases n with
      | zero =>
        rw [dNext_eq_zero h.hom 0 (fun hrel ↦ by change _ + 1 = 0 at hrel; omega), zero_comp]
      | succ m =>
        rw [dNext_eq h.hom (i' := m) (by simp), Category.assoc, hd_triv m (h.hom m (m + 1) ≫ α)]
    rw [hnext, hprev, zero_add, zero_add] at hc
    exact hc
  -- On cochains via `eH`, `· ⌣ z` equals precomposition by `eqToHom (hX4 n).symm`!
  have hcup_eH : ∀ x : groupCohomology T n,
      (eH (n + 4)).hom ((groupCohomologyIso T (n + 4) R).hom
          (groupCohomology.trivialCup (ZMod 2) Q n 4 (n + 4) rfl x z)) =
        eqToHom (hX4 n).symm ≫ (eH n).hom ((groupCohomologyIso T n R).hom x) := fun x ↦ by
    rw [← groupCohomologyIso_trivialCup_eq_cup R D hD0 n 4 (n + 4) rfl x z, hz_eq]
    obtain ⟨c, hc⟩ := Y.moduleCat_homologyπ_surjective n ((groupCohomologyIso T n R).hom x)
    rw [← hc, TauCeti.ChainComplex.cup_homologyπ, heH_π (n + 4),
      TauCeti.ChainComplex.iCycles_cupCycles, heH_π n]
    let α : R.complex.X n ⟶ T := Y.iCycles n c
    let β : R.complex.X 4 ⟶ T := Y.iCycles 4 c4
    have h3 : β = e4 :=
      HomologicalComplex.i_cyclesMk (C := ModuleCat (ZMod 2)) Y _ 5 (by simp) he4_d
    change TauCeti.ChainComplex.cupCochain (ZMod 2) D (trivialPairing (ZMod 2) Q) n 4 (n + 4) rfl
      α β = eqToHom (hX4 n).symm ≫ α
    rw [TauCeti.ChainComplex.cupCochain_apply, h3, ← hprojE4_cup n α]
    have hpre := congrArg (eqToHom (hX4 n).symm ≫ ·) (hΦ_act α)
    dsimp only [Φ] at hpre
    rw [← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.assoc] at hpre
    exact hpre
  -- Hence `· ⌣ z` is a composition of bijections!
  let shiftHom : (R.complex.X n ⟶ T) → (R.complex.X (n + 4) ⟶ T) :=
    fun α ↦ eqToHom (hX4 n).symm ≫ α
  have hshift_bij : Function.Bijective shiftHom := by
    refine ⟨fun α β h ↦ ?_, fun β ↦ ⟨eqToHom (hX4 n) ≫ β, ?_⟩⟩
    · have h' := congrArg (eqToHom (hX4 n) ≫ ·) h
      dsimp only [shiftHom] at h'
      rwa [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h'
    · dsimp only [shiftHom]
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hfun_eq : (fun x ↦ groupCohomology.trivialCup (ZMod 2) Q n 4 (n + 4) rfl x z) =
      fun x ↦ (groupCohomologyIso T (n + 4) R).inv
        ((eH (n + 4)).inv (shiftHom ((eH n).hom ((groupCohomologyIso T n R).hom x)))) := by
    funext x
    have h1 := congrArg (eH (n + 4)).inv (hcup_eH x)
    rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply] at h1
    have h2 := congrArg (groupCohomologyIso T (n + 4) R).inv h1
    simpa [shiftHom] using h2
  rw [hfun_eq]
  exact ((groupCohomologyIso T (n + 4) R).symm.toLinearEquiv.bijective.comp
    ((eH (n + 4)).symm.toLinearEquiv.bijective.comp
      (hshift_bij.comp ((eH n).toLinearEquiv.bijective.comp
        (groupCohomologyIso T n R).toLinearEquiv.bijective))))

/-! ### 5. Mod-`2` Squaring / Bockstein Isomorphism `H^1(Q; 𝔽₂) ≃ₗ H^2(Q; 𝔽₂)` -/

include P in
/-- **Bockstein / Squaring Injectivity on `H^1(Q_{4m}; 𝔽₂)`**:
for any `x ∈ H^1(Q; 𝔽₂)`, if `x ⌣ x = 0` in `H^2(Q; 𝔽₂)`, then `x = 0`.
Proved directly on inhomogeneous cochains by lifting `x` to `Q → Additive (ZMod 4)`
and using `Q^{ab} ≅ C_2 × C_2` (exponent `2`). -/
theorem quatSq_degOne_injective
    (x : groupCohomology (Rep.trivial (ZMod 2) Q (ZMod 2)) 1)
    (hx2 : groupCohomology.trivialCup (ZMod 2) Q 1 1 2 rfl x x = 0) :
    x = 0 := by
  let T := Rep.trivial (ZMod 2) Q (ZMod 2)
  obtain ⟨c, rfl⟩ := (groupCohomology.inhomogeneousCochains T).moduleCat_homologyπ_surjective 1 x
  -- Extract the 1-cocycle function `f : Q → ZMod 2` (an additive group homomorphism `Q → ZMod 2`)!
  let c1 : (Fin 1 → Q) → ZMod 2 := groupCohomology.iCocycles T 1 c
  let f : Q → ZMod 2 := fun g ↦ c1 (fun _ ↦ g)
  have hf_hom : ∀ g h : Q, f (g * h) = f g + f h := fun g h ↦ by
    have hd : inhomogeneousCochains.d T 1 c1 = 0 := by
      rw [← groupCohomology.inhomogeneousCochains.d_def]
      exact (groupCohomology.inhomogeneousCochains T).moduleCat_d_iCycles_apply 1 2 c
    have hd_gh := congrFun hd ![g, h]
    change (inhomogeneousCochains.d T 1 c1) ![g, h] = 0 at hd_gh
    rw [inhomogeneousCochains.d_hom_apply, Rep.trivial_ρ_apply, Fin.sum_univ_two] at hd_gh
    have h0 : c1 (fun i ↦ ![g, h] i.succ) + c1 (Fin.contractNth 0 (· * ·) ![g, h]) +
        c1 (Fin.contractNth 1 (· * ·) ![g, h]) = 0 := by
      simpa [add_assoc, CharTwo.neg_eq] using hd_gh
    have ha : c1 (fun i ↦ ![g, h] i.succ) = f h :=
      congrArg c1 (funext fun i ↦ by fin_cases i; rfl)
    have hb : c1 (Fin.contractNth 0 (· * ·) ![g, h]) = f (g * h) :=
      congrArg c1 (funext fun i ↦ by fin_cases i; rfl)
    have hc : c1 (Fin.contractNth 1 (· * ·) ![g, h]) = f g :=
      congrArg c1 (funext fun i ↦ by fin_cases i; rfl)
    rw [ha, hb, hc] at h0
    have h2 : ∀ a b c : ZMod 2, a + b + c = 0 → b = c + a := by decide
    exact h2 _ _ _ h0
  -- From `trivialCup 1 1 2 rfl (π c) (π c) = 0`, extract a 1-cochain `b : Q → ZMod 2` with
  -- `f g * f h = b h + b (g * h) + b g`!
  have hd1 : inhomogeneousCochains.d T 1 c1 = 0 := by
    rw [← groupCohomology.inhomogeneousCochains.d_def]
    exact (groupCohomology.inhomogeneousCochains T).moduleCat_d_iCycles_apply 1 2 c
  have hcup_cocyc : inhomogeneousCochains.d T 2
      (groupCohomology.cochainCupWith (trivialPairing (ZMod 2) Q) 1 1 2 rfl c1 c1) = 0 := by
    rw [groupCohomology.d_cochainCupWith, hd1, LinearMap.map_zero₂, map_zero, smul_zero, add_zero]
  rw [groupCohomology.trivialCup_def, groupCohomology.cupWith_π_π] at hx2
  have hcob : ∃ b : (Fin 1 → Q) → ZMod 2,
      inhomogeneousCochains.d T 1 b =
        groupCohomology.cochainCupWith (trivialPairing (ZMod 2) Q) 1 1 2 rfl c1 c1 := by
    obtain ⟨b, hb⟩ :=
      ((groupCohomology.inhomogeneousCochains T).moduleCat_homologyπ_eq_zero_iff (m := 1)
        (by simp) _).mp hx2
    refine ⟨b, ?_⟩
    have hi := congrArg ((groupCohomology.inhomogeneousCochains T).iCycles 2) hb
    rw [(groupCohomology.inhomogeneousCochains T).moduleCat_iCycles_toCycles_apply,
      groupCohomology.inhomogeneousCochains.d_def] at hi
    exact hi.trans (groupCohomology.iCocycles_mk _ _)
  rcases hcob with ⟨b1, hb1⟩
  let b : Q → ZMod 2 := fun g ↦ b1 (fun _ ↦ g)
  have hfg : ∀ g h : Q, f g * f h = b g + b h + b (g * h) := fun g h ↦ by
    have h2 := congrFun hb1 ![g, h]
    have hL : (inhomogeneousCochains.d T 1 b1) ![g, h] = b g + b h + b (g * h) := by
      rw [inhomogeneousCochains.d_hom_apply, Rep.trivial_ρ_apply, Fin.sum_univ_two]
      have ha : b1 (fun i ↦ ![g, h] i.succ) = b h :=
        congrArg b1 (funext fun i ↦ by fin_cases i; rfl)
      have hb' : b1 (Fin.contractNth 0 (· * ·) ![g, h]) = b (g * h) :=
        congrArg b1 (funext fun i ↦ by fin_cases i; rfl)
      have hc : b1 (Fin.contractNth 1 (· * ·) ![g, h]) = b g :=
        congrArg b1 (funext fun i ↦ by fin_cases i; rfl)
      simp only [Fin.val_zero, Fin.val_one, ha, hb', hc, CharTwo.neg_eq, one_pow, one_smul]
      abel
    have hR : groupCohomology.cochainCupWith (trivialPairing (ZMod 2) Q) 1 1 2 rfl c1 c1 ![g, h] =
        f g * f h := by
      rw [groupCohomology.cochainCupWith_apply, groupCohomology.cochainCup_apply,
        Rep.trivial_ρ_apply, trivialPairing_apply]
      congr 1
      · exact congrArg c1 (funext fun i ↦ by fin_cases i; rfl)
      · exact congrArg c1 (funext fun i ↦ by fin_cases i; rfl)
    rw [hL, hR] at h2
    exact h2.symm
  -- Lift `f` to an additive group homomorphism `φ : Q → ZMod 4`, `g ↦ f(g).val + 2 * b(g).val`!
  let liftVal : Q → ZMod 4 := fun g ↦ ((f g).val : ZMod 4) + 2 * ((b g).val : ZMod 4)
  have h4_id : ∀ x y u v : ZMod 2,
      (((x + y).val : ZMod 4) + 2 * (((u + v + x * y).val : ZMod 4))) =
        ((x.val : ZMod 4) + 2 * (u.val : ZMod 4)) +
        ((y.val : ZMod 4) + 2 * (v.val : ZMod 4)) := by
    decide
  have hlift_mul : ∀ g h : Q, liftVal (g * h) = liftVal g + liftVal h := fun g h ↦ by
    dsimp only [liftVal]
    have hb_eq : b (g * h) = b g + b h + f g * f h := by
      have := congrArg (· + b (g * h) + f g * f h) (hfg g h)
      simpa [add_assoc, add_comm, add_left_comm, CharTwo.add_self_eq_zero] using this
    rw [hf_hom g h, hb_eq]
    exact h4_id (f g) (f h) (b g) (b h)
  have hlift_one : liftVal 1 = 0 := by
    have h := hlift_mul 1 1; rw [one_mul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hlift_inv : ∀ g : Q, liftVal g⁻¹ = -liftVal g := fun g ↦ by
    have h := hlift_mul g g⁻¹; rw [mul_inv_cancel, hlift_one] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hlift_pow : ∀ (g : Q) (k : ℕ), liftVal (g ^ k) = (k : ZMod 4) * liftVal g := fun g k ↦ by
    induction k with
    | zero => simp [hlift_one]
    | succ k ih => rw [pow_succ, hlift_mul, ih, Nat.cast_succ, add_mul, one_mul]
  -- Since `j a j⁻¹ = a⁻¹` and `ZMod 4` is abelian, `2 * liftVal a = 0`!
  have h2a : (2 : ZMod 4) * liftVal P.a = 0 := by
    have h := congrArg liftVal P.hja
    rw [hlift_mul, hlift_mul, hlift_inv, hlift_inv] at h
    have h1 : liftVal P.a = -liftVal P.a := by
      have : liftVal P.j + liftVal P.a + -liftVal P.j = liftVal P.a := by ring
      rwa [this] at h
    have h2 : liftVal P.a + liftVal P.a = 0 := by
      conv_rhs => rw [← add_neg_cancel (liftVal P.a)]
      rw [← h1]
    simpa [two_mul] using h2
  -- Since `j² = a^m` with `m` even, `2 * liftVal j = m * liftVal a = 0`!
  have h2j : (2 : ZMod 4) * liftVal P.j = 0 := by
    have h := congrArg liftVal P.hj_sq
    rw [hlift_pow, hlift_pow] at h
    rcases P.hm_even with ⟨r, hr⟩
    rw [hr, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_left_comm (2 : ZMod 4),
      h2a, mul_zero] at h
    exact h
  -- For any `g`, `2 * liftVal g = 0` implies `f g = 0`!
  have h2_imp_f0 : ∀ g : Q, (2 : ZMod 4) * liftVal g = 0 → f g = 0 := fun g hg ↦ by
    dsimp only [liftVal] at hg
    have hdec : ∀ (x u : ZMod 2), (2 : ZMod 4) * ((x.val : ZMod 4) + 2 * (u.val : ZMod 4)) = 0 →
        x = 0 := by decide
    exact hdec (f g) (b g) hg
  have hfa : f P.a = 0 := h2_imp_f0 P.a h2a
  have hfj : f P.j = 0 := h2_imp_f0 P.j h2j
  have hf_pow : ∀ k : ℕ, f (P.a ^ k) = 0 := fun k ↦ by
    induction k with
    | zero =>
      rw [pow_zero]
      have h := hf_hom 1 1; rw [one_mul] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    | succ k ih => rw [pow_succ, hf_hom, ih, hfa, add_zero]
  have hf_zero : ∀ g : Q, f g = 0 := fun g ↦ by
    rcases P.hgen g with ⟨s, rfl | rfl⟩
    · exact hf_pow s.val
    · rw [hf_hom, hf_pow, hfj, add_zero]
  -- Hence `c = 0` as a 1-cocycle, so `π c = 0`!
  have hc0 : c = 0 := by
    apply (groupCohomology.inhomogeneousCochains T).moduleCat_iCycles_injective 1
    rw [map_zero]
    funext v
    have hv : v = fun _ : Fin 1 ↦ v 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hv]
    exact hf_zero (v 0)
  rw [hc0, map_zero]

/-- **Bockstein / Squaring Linear Isomorphism `H^1(Q_{4m}; 𝔽₂) ≃ₗ H^2(Q_{4m}; 𝔽₂)`**:
`x ↦ x ⌣ x` is `𝔽₂`-linear and bijective on `Q_{4m}`! -/
def quatSqEquiv :
    (groupCohomology (Rep.trivial (ZMod 2) Q (ZMod 2)) 1 : Type) ≃ₗ[ZMod 2]
      (groupCohomology (Rep.trivial (ZMod 2) Q (ZMod 2)) 2 : Type) := by
  let T := Rep.trivial (ZMod 2) Q (ZMod 2)
  let sqLin : (groupCohomology T 1 : Type) →ₗ[ZMod 2] (groupCohomology T 2 : Type) :=
    { toFun := fun x ↦ groupCohomology.trivialCup (ZMod 2) Q 1 1 2 rfl x x
      map_add' := fun x y ↦ by
        rw [map_add (groupCohomology.trivialCup (ZMod 2) Q 1 1 2 rfl), LinearMap.add_apply,
          map_add, map_add]
        have hcomm : groupCohomology.trivialCup (ZMod 2) Q 1 1 2 rfl x y =
            groupCohomology.trivialCup (ZMod 2) Q 1 1 2 rfl y x := by
          rw [groupCohomology.trivialCup_gradedComm rfl x y]
          simp [CharTwo.neg_eq]
        rw [hcomm]
        have hc : ∀ a b c : groupCohomology T 2, a + b + (b + c) = a + c := fun a b c ↦ by
          have hbb : b + b = 0 := by
            rw [← two_smul (ZMod 2) b, show (2 : ZMod 2) = 0 from rfl, zero_smul]
          have : a + b + (b + c) = a + (b + b) + c := by abel
          rw [this, hbb, add_zero]
        exact hc _ _ _
      map_smul' := fun c x ↦ by
        rw [map_smul (groupCohomology.trivialCup (ZMod 2) Q 1 1 2 rfl), LinearMap.smul_apply,
          map_smul, smul_smul, RingHom.id_apply]
        have hc2 : c * c = c := by fin_cases c <;> rfl
        rw [hc2] }
  have hinj : Function.Injective sqLin := fun x y hxy ↦
    sub_eq_zero.mp (P.quatSq_degOne_injective (x - y) (by
      change sqLin (x - y) = 0; rw [map_sub, hxy, sub_self]))
  have hfin1 : Module.Finite (ZMod 2) (groupCohomology T 1 : Type) :=
    Module.Finite.equiv ((groupCohomologyIso T 1 P.quatResolution).toLinearEquiv ≪≫ₗ
      P.quatCohomIsoFun 1).symm
  have hfin2 : Module.Finite (ZMod 2) (groupCohomology T 2 : Type) :=
    Module.Finite.equiv ((groupCohomologyIso T 2 P.quatResolution).toLinearEquiv ≪≫ₗ
      P.quatCohomIsoFun 2).symm
  have hdim : Module.finrank (ZMod 2) (groupCohomology T 1 : Type) =
      Module.finrank (ZMod 2) (groupCohomology T 2 : Type) := by
    rw [P.finrank_groupCohomology_quat 1, P.finrank_groupCohomology_quat 2]; rfl
  exact LinearEquiv.ofBijective sqLin
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

lemma quatSqEquiv_apply (x : groupCohomology (Rep.trivial (ZMod 2) Q (ZMod 2)) 1) :
    P.quatSqEquiv x = groupCohomology.trivialCup (ZMod 2) Q 1 1 2 rfl x x := by rfl

end QuatPresentation

end PaperLib.Algebra.KTheory.QuillenFiniteField

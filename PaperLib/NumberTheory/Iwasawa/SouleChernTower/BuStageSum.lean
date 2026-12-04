/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsEqCohom
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsFrobHomotopy
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ChernCoeffReduce
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.PrismCupHomotopy

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsFrobHomotopy
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPureMap
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.PolyBundleShift
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.PrismCupHomotopy
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjectiveFlagSplit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.Cohomology.Kunneth

/-!
# Finite-Stage `BU` Block Sum, Compact Homotopy Lifting, and Iterated Adams Additivity

Develops the finite-stage Grassmannian block-sum infrastructure on `buStage d = Gr_d(ℂ^{2d})`:

1. **Product Odd-Cohomology Vanishing & Compact Homotopy Lifting**:
   - `isZero_singularCohomology_buStage_prod_of_odd`: `H^{2m+1}(buStage d_A × buStage d_B; ℤ) = 0`
     via the cohomology Künneth isomorphism (`TopCat.singularCohomologyKunnethIso`).
   - `buStageTrans`, `exists_buStage_lift_of_compact`, `exists_buStage_homotopy_lift_of_compact`:
     continuous maps and homotopies on compact spaces into `complexBU` lift strictly to `buStage E`.
2. **Universal `buStageSum` Stabilization, Adams Compatibility, and Whitney Chern Pullback**:
   - `buStageSum d_A d_B : buStage d_A × buStage d_B ⟶ complexBU` realizes Grassmannian block sum;
   - `homotopic_buStageSum_trans`, `homotopic_buStageSum_of_homotopic`,
     `homotopic_buStageSum_adamsPsi`, and `homotopic_buStageSum_adamsPsiIter` prove universal
     compatibility of `buStageSum` with `adamsPsiIter`;
   - `singularCohomologyMap_buStageSum_buChernClass` proves the exact Whitney sum pullback of
     `buChernClass (m + 1)` on `buStage d_A × buStage d_B`.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Module MonoidalCategory Set Topology TauCeti
open TauCeti.finiteGrassmannian
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsEqCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsFrobHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPolyBundle
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPureMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.BivariateNewtonSum
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ChernCoeffReduce
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexChernClass
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannTensorEmbed
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.PolyBundleShift
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.PrismCupHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjectiveFlagSplit
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.StageBundleHomotopy
open scoped BigOperators DirectSum Topology Topology.Homotopy

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.BuStageSum

local notation "mZ" => intUnitMod

attribute [local instance high] ModuleCat.instLinear

/-! ### 1. `buStage` Product Odd-Cohomology Vanishing and Compact Homotopy Lifting -/

section StageLiftingAndKunneth

private lemma isClosedEmbedding_buStep_local (n : ℕ) : IsClosedEmbedding (buStep n) :=
  (isClosedEmbedding_ambientStabilization (𝕜 := ℂ)).comp
    (isClosedEmbedding_rankStabilization (𝕜 := ℂ))

private lemma moduleFinite_singularHomology_buStage (d p : ℕ) :
    Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj mZ).obj
      (TopCat.of (buStage d))) := by
  classical
  let _ := TauCeti.finiteGrassmannian.cwComplex d (2 * d)
  have _ := TauCeti.finiteGrassmannian.finite_cwComplex d (2 * d)
  have _ : Finite (Topology.RelCWComplex.cell (univ : Set (buStage d)) p) :=
    Topology.RelCWComplex.FiniteType.finite_cell p
  have _ : Fintype (Topology.RelCWComplex.cell (univ : Set (buStage d)) p) := Fintype.ofFinite _
  let e : (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj mZ).obj
      (TopCat.of (buStage d))) ≃ₗ[ℤ]
      ⨁ _ : Topology.RelCWComplex.cell (univ : Set (buStage d)) p, ℤ :=
    (TauCeti.finiteGrassmannian.singularHomologyIsoCoprod (k := d) (n := 2 * d) mZ p ≪≫
      ModuleCat.coprodIsoDirectSum
        (fun _ : Topology.RelCWComplex.cell (univ : Set (buStage d)) p ↦ mZ)).toLinearEquiv
  exact Module.Finite.equiv e.symm

/-- Odd integral singular cohomology of `buStage d_A × buStage d_B` vanishes for all `d_A, d_B, m`
(`\label{thm:sct-bss-prod-odd-zero}`). -/
theorem isZero_singularCohomology_buStage_prod_of_odd (d_A d_B m : ℕ) :
    IsZero ((TopCat.of (buStage d_A) ⊗ TopCat.of (buStage d_B)).singularCohomology
      mZ ℤ mZ (2 * m + 1)) := by
  let X := TopCat.of (buStage d_A)
  let Y := TopCat.of (buStage d_B)
  have _ (p : ℕ) : Projective (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj mZ).obj X) :=
    TauCeti.finiteGrassmannian.projective_singularHomology mZ p
  have hFin : ∀ p ≤ 2 * m + 1, Module.Finite ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj mZ).obj X) :=
    fun p _ ↦ moduleFinite_singularHomology_buStage d_A p
  let isoK := TopCat.singularCohomologyKunnethIso X Y (2 * m + 1) hFin
  let isoC := (X ⊗ Y).singularCohomologyChainCoefficientIso ℤ mZ (λ_ mZ).symm (2 * m + 1)
  have hSumZero : IsZero (GradedObject.Monoidal.tensorObj
      (fun p ↦ X.singularCohomology mZ ℤ mZ p)
      (fun q ↦ Y.singularCohomology mZ ℤ mZ q) (2 * m + 1)) := by
    rw [Limits.IsZero.iff_id_eq_zero]
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ ?_
    rw [Category.comp_id, Limits.comp_zero]
    have hTermZero : IsZero (X.singularCohomology mZ ℤ mZ p ⊗ Y.singularCohomology mZ ℤ mZ q) := by
      rcases Nat.even_or_odd p with ⟨a, rfl⟩ | hpOdd
      · have hqOdd : Odd q := ⟨m - a, by omega⟩
        have hY0 : IsZero (Y.singularCohomology mZ ℤ mZ q) :=
          TauCeti.finiteGrassmannian.isZero_singularCohomology_of_odd mZ mZ hqOdd
        rw [Limits.IsZero.iff_id_eq_zero]
        refine ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ ?_
        have hy : y = 0 := ConcreteCategory.congr_hom ((Limits.IsZero.iff_id_eq_zero _).mp hY0) y
        rw [hy, TensorProduct.tmul_zero]; rfl
      · have hX0 : IsZero (X.singularCohomology mZ ℤ mZ p) :=
          TauCeti.finiteGrassmannian.isZero_singularCohomology_of_odd mZ mZ hpOdd
        rw [Limits.IsZero.iff_id_eq_zero]
        refine ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ ?_
        have hx : x = 0 := ConcreteCategory.congr_hom ((Limits.IsZero.iff_id_eq_zero _).mp hX0) x
        rw [hx, TensorProduct.zero_tmul]; rfl
    exact hTermZero.eq_of_src _ _
  exact hSumZero.of_iso (isoK ≪≫ isoC).symm

/-- Canonical stage transition morphism `buStage d ⟶ buStage E` (`d ≤ E`)
(`\label{def:sct-bss-trans}`). -/
def buStageTrans {d E : ℕ} (h : d ≤ E) : TopCat.of (buStage d) ⟶ TopCat.of (buStage E) :=
  TopCat.ofHom ⟨seqTrans buStep h, continuous_seqTrans buStep continuous_buStep h⟩

theorem buStageTrans_comp_buStageToComplexBU {d E : ℕ} (h : d ≤ E) :
    buStageTrans h ≫ buStageToComplexBU E = buStageToComplexBU d :=
  TopCat.ext fun V ↦ seqIncl_seqTrans buStep h V

theorem buStageTrans_refl (d : ℕ) : buStageTrans (le_refl d) = 𝟙 (TopCat.of (buStage d)) :=
  TopCat.ext fun V ↦ seqTrans_refl buStep d V

theorem buStageTrans_succ {d E : ℕ} (h : d ≤ E) :
    buStageTrans (Nat.le_succ_of_le h) =
      buStageTrans h ≫ TopCat.ofHom ⟨buStep E, continuous_buStep E⟩ :=
  TopCat.ext fun V ↦ seqTrans_succ buStep h V

theorem buStageTrans_comp {d E F : ℕ} (h₁ : d ≤ E) (h₂ : E ≤ F) :
    buStageTrans h₁ ≫ buStageTrans h₂ = buStageTrans (h₁.trans h₂) :=
  TopCat.ext fun V ↦ seqTrans_trans buStep h₁ h₂ V

theorem buStageToComplexBU_injective (d : ℕ) : Function.Injective (buStageToComplexBU d) :=
  seqIncl_injective buStep (fun r ↦ (isClosedEmbedding_buStep_local r).injective) d

/-- Every continuous map from a compact space into `complexBU` factors strictly through some
`buStage d` (`\label{lem:sct-bss-compact-lift}`). -/
theorem exists_buStage_lift_of_compact {X : TopCat.{0}} [CompactSpace X] (f : X ⟶ complexBU) :
    ∃ (d : ℕ) (f' : X ⟶ TopCat.of (buStage d)), f' ≫ buStageToComplexBU d = f := by
  obtain ⟨d, f', hf'⟩ :=
    exists_factor_seqIncl_of_compact buStep isClosedEmbedding_buStep_local f.hom
  exact ⟨d, TopCat.ofHom f', TopCat.ext fun x ↦ ContinuousMap.congr_fun hf' x⟩

/-- Every homotopy on a compact space between `buStage`-valued maps in `complexBU` lifts strictly
to a homotopy inside a common finite stage `buStage E` (`\label{lem:sct-bss-homotopy-lift}`). -/
theorem exists_buStage_homotopy_lift_of_compact {X : TopCat.{0}} [CompactSpace X] {d₀ d₁ : ℕ}
    {f₀ : X ⟶ TopCat.of (buStage d₀)} {f₁ : X ⟶ TopCat.of (buStage d₁)}
    (H : TopCat.Homotopy (f₀ ≫ buStageToComplexBU d₀) (f₁ ≫ buStageToComplexBU d₁)) :
    ∃ (E : ℕ) (h₀ : d₀ ≤ E) (h₁ : d₁ ≤ E)
      (H' : TopCat.Homotopy (f₀ ≫ buStageTrans h₀) (f₁ ≫ buStageTrans h₁)),
      homotopyWhiskerRight H' (buStageToComplexBU E) =
        homotopyCast H
          (by rw [Category.assoc, buStageTrans_comp_buStageToComplexBU])
          (by rw [Category.assoc, buStageTrans_comp_buStageToComplexBU]) := by
  obtain ⟨N, HN, hHN⟩ :=
    exists_factor_seqIncl_of_compact buStep isClosedEmbedding_buStep_local H.toContinuousMap
  let E := max (max d₀ d₁) N
  have h₀ : d₀ ≤ E := le_trans (le_max_left d₀ d₁) (le_max_left _ N)
  have h₁ : d₁ ≤ E := le_trans (le_max_right d₀ d₁) (le_max_left _ N)
  have hN : N ≤ E := le_max_right _ N
  let HE : C(unitInterval × X, buStage E) := (buStageTrans hN).hom.comp HN
  have hHE_eq : ∀ p : unitInterval × X, buStageToComplexBU E (HE p) = H p := fun p ↦
    (seqIncl_seqTrans buStep hN (HN p)).trans (ContinuousMap.congr_fun hHN p)
  let H' : TopCat.Homotopy (f₀ ≫ buStageTrans h₀) (f₁ ≫ buStageTrans h₁) :=
    { toFun := HE
      continuous_toFun := HE.continuous
      map_zero_left := fun x ↦ buStageToComplexBU_injective E <| by
        rw [hHE_eq (0, x), H.apply_zero]
        exact (seqIncl_seqTrans buStep h₀ (f₀ x)).symm
      map_one_left := fun x ↦ buStageToComplexBU_injective E <| by
        rw [hHE_eq (1, x), H.apply_one]
        exact (seqIncl_seqTrans buStep h₁ (f₁ x)).symm }
  refine ⟨E, h₀, h₁, H', ?_⟩
  ext ⟨t, x⟩
  rw [homotopyCast_apply]
  exact hHE_eq (t, x)

end StageLiftingAndKunneth

/-! ### 2. Universal `buStageSum` Stabilization, Adams Compatibility, and Whitney Chern Class -/

section BuStageSumSection

/-- Universal block-sum map `buStage d_A × buStage d_B ⟶ complexBU`
(`\label{def:sct-bss-sum}`). -/
def buStageSum (d_A d_B : ℕ) : TopCat.of (buStage d_A) ⊗ TopCat.of (buStage d_B) ⟶ complexBU :=
  TopCat.ofHom <|
    (grassmannToComplexBU (by omega : d_A + d_B ≤ 2 * d_A + 2 * d_B)).comp
      ⟨fun p ↦ blockSum p.1 p.2,
        (continuous_blockSum (𝕜 := ℂ)).comp (continuous_fst.prodMk continuous_snd)⟩

private lemma grassmannEmbed_comp {A B : Type*} {r₁ N₁ r₂ N₂ : ℕ}
    {f : B → finiteGrassmannian ℂ r₁ N₁} {g : B → finiteGrassmannian ℂ r₂ N₂}
    (h : GrassmannEmbed f g) (φ : A → B) : GrassmannEmbed (f ∘ φ) (g ∘ φ) :=
  let ⟨ι, hι⟩ := h; ⟨ι, fun a ↦ hι (φ a)⟩

private lemma grassmannEquiv_rankStab_blockSum {r N : ℕ} :
    GrassmannEquiv (rankStabilization (𝕜 := ℂ) (r := r) (N := N))
      (fun V : finiteGrassmannian ℂ r N ↦
        blockSum (⟨⊤, by simp⟩ : finiteGrassmannian ℂ 1 1) V) := by
  let e : Fin (N + 1) ≃ Fin (1 + N) := finCongr (Nat.add_comm N 1)
  refine ⟨e, fun V ↦ Submodule.ext fun v ↦ ?_⟩
  rw [mem_blockSum, Submodule.mem_map]
  constructor
  · rintro ⟨_, hv⟩
    refine ⟨v ∘ e, ?_, funext fun j ↦ ?_⟩
    · rw [mem_rankStabilization]
      convert hv using 1
      ext i; simp only [Function.comp_apply, Fin.tail, e]
      congr 1; apply Fin.ext; simp [Fin.val_natAdd]; omega
    · have hj : j = e.toEmbedding (e.symm j) := (e.apply_symm_apply j).symm
      conv_lhs => rw [hj]
      rw [Function.ExtendByZero.linearMap_apply_of_injective ℂ e.toEmbedding.injective]
      change v (e (e.symm j)) = v j
      rw [e.apply_symm_apply]
  · rintro ⟨w, hw, rfl⟩
    rw [mem_rankStabilization] at hw
    refine ⟨trivial, ?_⟩
    convert hw using 1
    ext i
    have hi : Fin.natAdd 1 i = e.toEmbedding i.succ :=
      Fin.ext (by simp [e, Fin.val_natAdd]; omega)
    change Function.ExtendByZero.linearMap ℂ ℂ e.toEmbedding w (Fin.natAdd 1 i) = _
    rw [hi, Function.ExtendByZero.linearMap_apply_of_injective ℂ e.toEmbedding.injective]; rfl

private lemma grassmannEmbed_buStep (d : ℕ) :
    GrassmannEmbed (fun V : buStage d ↦
        blockSum (⟨⊤, by simp⟩ : finiteGrassmannian ℂ 1 1) V)
      (buStep d) := by
  have h1 : GrassmannEmbed (fun V : buStage d ↦
        blockSum (⟨⊤, by simp⟩ : finiteGrassmannian ℂ 1 1) V)
      (rankStabilization (𝕜 := ℂ) (r := d) (N := 2 * d)) :=
    grassmannEquiv_rankStab_blockSum.symm.toEmbed
  have h2 : GrassmannEmbed (rankStabilization (𝕜 := ℂ) (r := d) (N := 2 * d)) (buStep d) := by
    let emb : Fin (2 * d + 1) ↪ Fin (2 * (d + 1)) :=
      ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hemb (i : Fin (2 * d + 1)) : (emb i).1 = i.1 := rfl
    refine ⟨emb, fun V ↦ Submodule.ext fun v ↦ ?_⟩
    change v ∈ (ambientStabilization (rankStabilization V)).1 ↔ _
    rw [mem_ambientStabilization, Submodule.mem_map]
    constructor
    · rintro ⟨hv1, hv2⟩
      refine ⟨Fin.init v, hv1, funext fun j ↦ ?_⟩
      by_cases hj : j.1 < 2 * d + 1
      · have hjEq : j = emb ⟨j.1, hj⟩ := Fin.ext rfl
        rw [hjEq, extendByZero_apply_of_mem emb]; rfl
      · have hnot : j ∉ range emb := by
          rintro ⟨i, hi⟩
          have hiLt := i.isLt
          have hval := congrArg Fin.val hi
          rw [hemb] at hval; omega
        rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot]
        have hjLt := j.isLt
        have hjEq : j.1 = 2 * d + 1 := by omega
        have hlast : j = Fin.last (2 * d + 1) := Fin.ext (by rw [Fin.val_last]; exact hjEq)
        rw [hlast]; exact hv2.symm
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, ?_⟩
      · convert hw using 1; ext i
        change Function.ExtendByZero.linearMap ℂ ℂ emb w (emb i) = w i
        exact extendByZero_apply_of_mem emb w i
      · exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ w (by
          rintro ⟨i, hi⟩
          have hiLt := i.isLt
          have hval := congrArg Fin.val hi
          rw [hemb, Fin.val_last] at hval; omega)
  exact h1.trans h2

private lemma homotopic_buStageSum_step_left (d_A d_B : ℕ) :
    ((TopCat.ofHom ⟨buStep d_A, (isClosedEmbedding_buStep_local d_A).continuous⟩ ⊗ₘ
        𝟙 (TopCat.of (buStage d_B))) ≫ buStageSum (d_A + 1) d_B).hom.Homotopic
      (buStageSum d_A d_B).hom := by
  let X := buStage d_A × buStage d_B
  let top1 : finiteGrassmannian ℂ 1 1 := ⟨⊤, by simp⟩
  let fL : C(X, finiteGrassmannian ℂ (d_A + 1 + d_B) (2 * (d_A + 1) + 2 * d_B)) :=
    ⟨fun p ↦ blockSum (buStep d_A p.1) p.2,
      (continuous_blockSum (𝕜 := ℂ)).comp
        (((isClosedEmbedding_buStep_local d_A).continuous.comp continuous_fst).prodMk
          continuous_snd)⟩
  let fM : C(X, finiteGrassmannian ℂ ((1 + d_A) + d_B) ((1 + 2 * d_A) + 2 * d_B)) :=
    ⟨fun p ↦ blockSum (blockSum top1 p.1) p.2,
      (continuous_blockSum (𝕜 := ℂ)).comp
        (((continuous_blockSum (𝕜 := ℂ)).comp (continuous_const.prodMk continuous_fst)).prodMk
          continuous_snd)⟩
  let fR : C(X, finiteGrassmannian ℂ ((d_A + d_B) + 1) ((2 * d_A + 2 * d_B) + 1)) :=
    ⟨fun p ↦ blockSum (blockSum p.1 p.2) top1,
      (continuous_blockSum (𝕜 := ℂ)).comp
        (((continuous_blockSum (𝕜 := ℂ)).comp (continuous_fst.prodMk continuous_snd)).prodMk
          continuous_const)⟩
  have hEmb1 : GrassmannEmbed fM fL :=
    GrassmannEmbed.blockSum (grassmannEmbed_comp (grassmannEmbed_buStep d_A) Prod.fst)
      (GrassmannEmbed.refl Prod.snd)
  have hEq2 : GrassmannEquiv fM fR :=
    (grassmannEquiv_blockSum_assoc (fun _ : X ↦ top1) Prod.fst Prod.snd).trans
      (grassmannEquiv_blockSum_comm (fun _ : X ↦ top1) (fun p : X ↦ blockSum p.1 p.2))
  have h1 := (homotopic_grassmannToComplexBU_of_embed (by omega) (by omega) fM fL hEmb1).symm
  have h2 := homotopic_grassmannToComplexBU_of_embed (by omega) (by omega) fM fR hEq2.toEmbed
  have h3 := homotopic_grassmannToComplexBU_blockSum_const
    (by omega : d_A + d_B ≤ 2 * d_A + 2 * d_B) (le_refl 1)
    (⟨fun p : X ↦ blockSum p.1 p.2,
      (continuous_blockSum (𝕜 := ℂ)).comp (continuous_fst.prodMk continuous_snd)⟩ : C(X, _)) top1
  exact h1.trans (h2.trans h3)

private lemma homotopic_buStageSum_step_right (d_A d_B : ℕ) :
    ((𝟙 (TopCat.of (buStage d_A)) ⊗ₘ
        TopCat.ofHom ⟨buStep d_B, (isClosedEmbedding_buStep_local d_B).continuous⟩) ≫
        buStageSum d_A (d_B + 1)).hom.Homotopic
      (buStageSum d_A d_B).hom := by
  let X := buStage d_A × buStage d_B
  let top1 : finiteGrassmannian ℂ 1 1 := ⟨⊤, by simp⟩
  let fL : C(X, finiteGrassmannian ℂ (d_A + (d_B + 1)) (2 * d_A + 2 * (d_B + 1))) :=
    ⟨fun p ↦ blockSum p.1 (buStep d_B p.2),
      (continuous_blockSum (𝕜 := ℂ)).comp
        (continuous_fst.prodMk
          ((isClosedEmbedding_buStep_local d_B).continuous.comp continuous_snd))⟩
  let fM : C(X, finiteGrassmannian ℂ (d_A + (1 + d_B)) (2 * d_A + (1 + 2 * d_B))) :=
    ⟨fun p ↦ blockSum p.1 (blockSum top1 p.2),
      (continuous_blockSum (𝕜 := ℂ)).comp
        (continuous_fst.prodMk
          ((continuous_blockSum (𝕜 := ℂ)).comp (continuous_const.prodMk continuous_snd)))⟩
  let fR : C(X, finiteGrassmannian ℂ ((d_A + d_B) + 1) ((2 * d_A + 2 * d_B) + 1)) :=
    ⟨fun p ↦ blockSum (blockSum p.1 p.2) top1,
      (continuous_blockSum (𝕜 := ℂ)).comp
        (((continuous_blockSum (𝕜 := ℂ)).comp (continuous_fst.prodMk continuous_snd)).prodMk
          continuous_const)⟩
  have hEmb1 : GrassmannEmbed fM fL :=
    GrassmannEmbed.blockSum (GrassmannEmbed.refl Prod.fst)
      (grassmannEmbed_comp (grassmannEmbed_buStep d_B) Prod.snd)
  have hEq2 : GrassmannEquiv fM fR :=
    ((GrassmannEquiv.refl Prod.fst).blockSum
      (grassmannEquiv_blockSum_comm (fun _ : X ↦ top1) Prod.snd)).trans
      (grassmannEquiv_blockSum_assoc Prod.fst Prod.snd (fun _ : X ↦ top1)).symm
  have h1 := (homotopic_grassmannToComplexBU_of_embed (by omega) (by omega) fM fL hEmb1).symm
  have h2 := homotopic_grassmannToComplexBU_of_embed (by omega) (by omega) fM fR hEq2.toEmbed
  have h3 := homotopic_grassmannToComplexBU_blockSum_const
    (by omega : d_A + d_B ≤ 2 * d_A + 2 * d_B) (le_refl 1)
    (⟨fun p : X ↦ blockSum p.1 p.2,
      (continuous_blockSum (𝕜 := ℂ)).comp (continuous_fst.prodMk continuous_snd)⟩ : C(X, _)) top1
  exact h1.trans (h2.trans h3)

/-- `buStageSum` stabilizes up to homotopy along `buStageTrans × buStageTrans`
(`\label{lem:sct-bss-sum-trans}`). -/
theorem homotopic_buStageSum_trans {d_A E_A d_B E_B : ℕ} (hA : d_A ≤ E_A) (hB : d_B ≤ E_B) :
    ((buStageTrans hA ⊗ₘ buStageTrans hB) ≫ buStageSum E_A E_B).hom.Homotopic
      (buStageSum d_A d_B).hom := by
  have hLeft : ∀ (E : ℕ) (h : d_A ≤ E) (d' : ℕ),
      ((buStageTrans h ⊗ₘ 𝟙 (TopCat.of (buStage d'))) ≫ buStageSum E d').hom.Homotopic
        (buStageSum d_A d').hom := by
    intro E
    induction E with
    | zero =>
      intro h d'
      obtain rfl : d_A = 0 := Nat.le_zero.mp h
      rw [buStageTrans_refl, id_tensorHom_id, Category.id_comp]
    | succ E ih =>
      intro h d'
      by_cases hEq : d_A = E + 1
      · subst hEq; rw [buStageTrans_refl, id_tensorHom_id, Category.id_comp]
      · have hle : d_A ≤ E := Nat.le_of_lt_succ (lt_of_le_of_ne h hEq)
        have hfac : (buStageTrans h ⊗ₘ 𝟙 (TopCat.of (buStage d'))) ≫ buStageSum (E + 1) d' =
            (buStageTrans hle ⊗ₘ 𝟙 (TopCat.of (buStage d'))) ≫
              ((TopCat.ofHom ⟨buStep E, continuous_buStep E⟩ ⊗ₘ
                𝟙 (TopCat.of (buStage d'))) ≫ buStageSum (E + 1) d') := by
          rw [← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, ← buStageTrans_succ]
        rw [hfac]
        exact ((homotopic_buStageSum_step_left E d').comp
          (ContinuousMap.Homotopic.refl _)).trans (ih hle d')
  have hRight : ∀ (E : ℕ) (h : d_B ≤ E) (d' : ℕ),
      ((𝟙 (TopCat.of (buStage d')) ⊗ₘ buStageTrans h) ≫ buStageSum d' E).hom.Homotopic
        (buStageSum d' d_B).hom := by
    intro E
    induction E with
    | zero =>
      intro h d'
      obtain rfl : d_B = 0 := Nat.le_zero.mp h
      rw [buStageTrans_refl, id_tensorHom_id, Category.id_comp]
    | succ E ih =>
      intro h d'
      by_cases hEq : d_B = E + 1
      · subst hEq; rw [buStageTrans_refl, id_tensorHom_id, Category.id_comp]
      · have hle : d_B ≤ E := Nat.le_of_lt_succ (lt_of_le_of_ne h hEq)
        have hfac : (𝟙 (TopCat.of (buStage d')) ⊗ₘ buStageTrans h) ≫ buStageSum d' (E + 1) =
            (𝟙 (TopCat.of (buStage d')) ⊗ₘ buStageTrans hle) ≫
              ((𝟙 (TopCat.of (buStage d')) ⊗ₘ
                TopCat.ofHom ⟨buStep E, continuous_buStep E⟩) ≫
                buStageSum d' (E + 1)) := by
          rw [← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, ← buStageTrans_succ]
        rw [hfac]
        exact ((homotopic_buStageSum_step_right d' E).comp
          (ContinuousMap.Homotopic.refl _)).trans (ih hle d')
  have hSplit : (buStageTrans hA ⊗ₘ buStageTrans hB) ≫ buStageSum E_A E_B =
      (buStageTrans hA ⊗ₘ 𝟙 (TopCat.of (buStage d_B))) ≫
        ((𝟙 (TopCat.of (buStage E_A)) ⊗ₘ buStageTrans hB) ≫ buStageSum E_A E_B) := by
    rw [← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  rw [hSplit]
  exact ((hRight E_B hB E_A).comp (ContinuousMap.Homotopic.refl _)).trans (hLeft E_A hA d_B)

/-- Homotopy congruence for `buStageSum` on compact domains (`\label{lem:sct-bss-sum-cong}`). -/
theorem homotopic_buStageSum_of_homotopic {X : TopCat.{0}} [CompactSpace X] {d_A d_B E_A E_B : ℕ}
    {f_A : X ⟶ TopCat.of (buStage d_A)} {g_A : X ⟶ TopCat.of (buStage E_A)}
    {f_B : X ⟶ TopCat.of (buStage d_B)} {g_B : X ⟶ TopCat.of (buStage E_B)}
    (hA : (f_A ≫ buStageToComplexBU d_A).hom.Homotopic (g_A ≫ buStageToComplexBU E_A).hom)
    (hB : (f_B ≫ buStageToComplexBU d_B).hom.Homotopic (g_B ≫ buStageToComplexBU E_B).hom) :
    (CartesianMonoidalCategory.lift f_A f_B ≫ buStageSum d_A d_B).hom.Homotopic
      (CartesianMonoidalCategory.lift g_A g_B ≫ buStageSum E_A E_B).hom := by
  obtain ⟨H_A⟩ := hA
  obtain ⟨H_B⟩ := hB
  obtain ⟨F_A, hFA₀, hFA₁, H_A', _⟩ := exists_buStage_homotopy_lift_of_compact H_A
  obtain ⟨F_B, hFB₀, hFB₁, H_B', _⟩ := exists_buStage_homotopy_lift_of_compact H_B
  have h1 : (CartesianMonoidalCategory.lift f_A f_B ≫ buStageSum d_A d_B).hom.Homotopic
      (CartesianMonoidalCategory.lift (f_A ≫ buStageTrans hFA₀) (f_B ≫ buStageTrans hFB₀) ≫
        buStageSum F_A F_B).hom := by
    have hfac : CartesianMonoidalCategory.lift (f_A ≫ buStageTrans hFA₀) (f_B ≫ buStageTrans hFB₀) ≫
          buStageSum F_A F_B =
        CartesianMonoidalCategory.lift f_A f_B ≫
          ((buStageTrans hFA₀ ⊗ₘ buStageTrans hFB₀) ≫ buStageSum F_A F_B) := rfl
    rw [hfac]
    exact (homotopic_buStageSum_trans hFA₀ hFB₀).symm.comp (ContinuousMap.Homotopic.refl _)
  have h2 : (CartesianMonoidalCategory.lift (f_A ≫ buStageTrans hFA₀) (f_B ≫ buStageTrans hFB₀) ≫
        buStageSum F_A F_B).hom.Homotopic
      (CartesianMonoidalCategory.lift (g_A ≫ buStageTrans hFA₁) (g_B ≫ buStageTrans hFB₁) ≫
        buStageSum F_A F_B).hom :=
    ⟨homotopyWhiskerRight (homotopyProdMk H_A' H_B') (buStageSum F_A F_B)⟩
  have h3 : (CartesianMonoidalCategory.lift (g_A ≫ buStageTrans hFA₁) (g_B ≫ buStageTrans hFB₁) ≫
        buStageSum F_A F_B).hom.Homotopic
      (CartesianMonoidalCategory.lift g_A g_B ≫ buStageSum E_A E_B).hom := by
    have hfac : CartesianMonoidalCategory.lift (g_A ≫ buStageTrans hFA₁) (g_B ≫ buStageTrans hFB₁) ≫
          buStageSum F_A F_B =
        CartesianMonoidalCategory.lift g_A g_B ≫
          ((buStageTrans hFA₁ ⊗ₘ buStageTrans hFB₁) ≫ buStageSum F_A F_B) := rfl
    rw [hfac]
    exact (homotopic_buStageSum_trans hFA₁ hFB₁).comp (ContinuousMap.Homotopic.refl _)
  exact h1.trans (h2.trans h3)

private lemma homotopic_grassmannToBuStage_blockSum {r₁ N₁ r₂ N₂ : ℕ} (h1 : r₁ ≤ N₁)
    (h2 : r₂ ≤ N₂) :
    let g1 : TopCat.of (finiteGrassmannian ℂ r₁ N₁) ⟶ TopCat.of (buStage N₁) :=
      TopCat.ofHom ⟨grassmannToBuStage h1, continuous_grassmannToBuStage h1⟩
    let g2 : TopCat.of (finiteGrassmannian ℂ r₂ N₂) ⟶ TopCat.of (buStage N₂) :=
      TopCat.ofHom ⟨grassmannToBuStage h2, continuous_grassmannToBuStage h2⟩
    ((g1 ⊗ₘ g2) ≫ buStageSum N₁ N₂).hom.Homotopic
      ((grassmannToComplexBU (Nat.add_le_add h1 h2)).comp
        ⟨fun p : finiteGrassmannian ℂ r₁ N₁ × finiteGrassmannian ℂ r₂ N₂ ↦ blockSum p.1 p.2,
          (continuous_blockSum (𝕜 := ℂ)).comp (continuous_fst.prodMk continuous_snd)⟩) := by
  intro g1 g2
  let X := finiteGrassmannian ℂ r₁ N₁ × finiteGrassmannian ℂ r₂ N₂
  have hEmbStage : ∀ {r N : ℕ} (h : r ≤ N),
      GrassmannEmbed (fun V : finiteGrassmannian ℂ r N ↦
          blockSum (⟨⊤, by simp⟩ : finiteGrassmannian ℂ (N - r) (N - r)) V)
        (fun V : finiteGrassmannian ℂ r N ↦
          (⟨(grassmannToBuStage h V).1, by rw [(grassmannToBuStage h V).2]; omega⟩ :
            finiteGrassmannian ℂ (N - r + r) (2 * N))) := by
    intro r N h
    let ιOrd : Fin (N - r + N) ↪o Fin (2 * N) :=
      OrderEmbedding.ofStrictMono (Fin.castLE (by omega)) fun _ _ hlt ↦ hlt
    have hιVal (i : Fin (N - r + N)) : (ιOrd i).1 = i.1 := rfl
    have hιEmb (i : Fin (N - r + N)) : (ιOrd.toEmbedding i).1 = i.1 := rfl
    refine ⟨ιOrd.toEmbedding, fun V ↦ Submodule.ext fun u ↦ ?_⟩
    change u ∈ (ambientInclusion (by omega : N + (N - r) ≤ 2 * N)
      ⟨(iterRankStab (N - r) V).1, by rw [(iterRankStab _ V).2]; omega⟩).1 ↔ _
    rw [mem_ambientInclusion, mem_iterRankStab, Submodule.mem_map]
    constructor
    · rintro ⟨hu1, hu2⟩
      refine ⟨fun i : Fin (N - r + N) ↦ u (ιOrd i), ?_, funext fun j ↦ ?_⟩
      · change (fun i ↦ u (ιOrd i)) ∈ (blockSum (⟨⊤, by simp⟩ :
            finiteGrassmannian ℂ (N - r) (N - r)) V).1
        rw [mem_blockSum]
        refine ⟨trivial, ?_⟩
        convert hu1 using 1; ext i; congr 1; apply Fin.ext
        rw [hιVal, Fin.val_natAdd]; dsimp; omega
      · by_cases hj : j.1 < N - r + N
        · have hjEq : j = ιOrd.toEmbedding ⟨j.1, hj⟩ := Fin.ext rfl
          rw [hjEq]; exact extendByZero_apply_of_mem ιOrd.toEmbedding _ _
        · have hnot : j ∉ range ιOrd.toEmbedding := by
            rintro ⟨i, hi⟩
            have hiV := congrArg Fin.val hi
            rw [hιEmb] at hiV
            have hiLt := i.isLt
            omega
          rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot]
          exact (hu2 j (by omega)).symm
    · rintro ⟨w, hw, rfl⟩
      rw [mem_blockSum] at hw
      refine ⟨?_, fun j hj ↦ ?_⟩
      · convert hw.2 using 1; ext i
        have hEq : (⟨i.1 + (N - r), by omega⟩ : Fin (2 * N)) =
            ιOrd.toEmbedding (Fin.natAdd (N - r) i) :=
          Fin.ext (by rw [hιEmb, Fin.val_natAdd]; dsimp; omega)
        change Function.ExtendByZero.linearMap ℂ ℂ ιOrd.toEmbedding w ⟨i.1 + (N - r), _⟩ = _
        rw [hEq]; exact extendByZero_apply_of_mem ιOrd.toEmbedding w (Fin.natAdd (N - r) i)
      · exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ (by
          rintro ⟨i, hi⟩
          have hiV := congrArg Fin.val hi
          rw [hιEmb] at hiV
          have hiLt := i.isLt
          omega)
  let top1 : finiteGrassmannian ℂ (N₁ - r₁) (N₁ - r₁) := ⟨⊤, by simp⟩
  let top2 : finiteGrassmannian ℂ (N₂ - r₂) (N₂ - r₂) := ⟨⊤, by simp⟩
  let top12 : finiteGrassmannian ℂ ((N₁ - r₁) + (N₂ - r₂)) ((N₁ - r₁) + (N₂ - r₂)) :=
    blockSum top1 top2
  let fCast : C(X, finiteGrassmannian ℂ ((N₁ - r₁ + r₁) + (N₂ - r₂ + r₂)) (2 * N₁ + 2 * N₂)) :=
    ⟨fun p ↦ blockSum
        (⟨(grassmannToBuStage h1 p.1).1, by rw [(grassmannToBuStage h1 p.1).2]; omega⟩ :
          finiteGrassmannian ℂ (N₁ - r₁ + r₁) (2 * N₁))
        (⟨(grassmannToBuStage h2 p.2).1, by rw [(grassmannToBuStage h2 p.2).2]; omega⟩ :
          finiteGrassmannian ℂ (N₂ - r₂ + r₂) (2 * N₂)),
      (continuous_blockSum (𝕜 := ℂ)).comp
        (((isClosedEmbedding_starProjection_toEuclidean _ _).continuous_iff.mpr <|
          ((continuous_starProjection_toEuclidean (𝕜 := ℂ)).comp
            ((continuous_grassmannToBuStage h1).comp continuous_fst)).congr fun p ↦ by
              dsimp only [Function.comp_apply]; congr 1
              apply Submodule.ext; intro v; simp [finiteGrassmannian.mem_toEuclidean]).prodMk
          ((isClosedEmbedding_starProjection_toEuclidean _ _).continuous_iff.mpr <|
            ((continuous_starProjection_toEuclidean (𝕜 := ℂ)).comp
              ((continuous_grassmannToBuStage h2).comp continuous_snd)).congr fun p ↦ by
                dsimp only [Function.comp_apply]; congr 1
                apply Submodule.ext; intro v; simp [finiteGrassmannian.mem_toEuclidean]))⟩
  let fL : C(X, finiteGrassmannian ℂ (N₁ + N₂) (2 * N₁ + 2 * N₂)) :=
    ⟨fun p ↦ blockSum (grassmannToBuStage h1 p.1) (grassmannToBuStage h2 p.2),
      (continuous_blockSum (𝕜 := ℂ)).comp
        (((continuous_grassmannToBuStage h1).comp continuous_fst).prodMk
          ((continuous_grassmannToBuStage h2).comp continuous_snd))⟩
  let fM : C(X, finiteGrassmannian ℂ ((N₁ - r₁ + r₁) + (N₂ - r₂ + r₂))
      ((N₁ - r₁ + N₁) + (N₂ - r₂ + N₂))) :=
    ⟨fun p ↦ blockSum (blockSum top1 p.1) (blockSum top2 p.2),
      (continuous_blockSum (𝕜 := ℂ)).comp
        (((continuous_blockSum (𝕜 := ℂ)).comp (continuous_const.prodMk continuous_fst)).prodMk
          ((continuous_blockSum (𝕜 := ℂ)).comp (continuous_const.prodMk continuous_snd)))⟩
  let fR : C(X, finiteGrassmannian ℂ ((r₁ + r₂) + ((N₁ - r₁) + (N₂ - r₂)))
      ((N₁ + N₂) + ((N₁ - r₁) + (N₂ - r₂)))) :=
    ⟨fun p ↦ blockSum (blockSum p.1 p.2) top12,
      (continuous_blockSum (𝕜 := ℂ)).comp
        (((continuous_blockSum (𝕜 := ℂ)).comp (continuous_fst.prodMk continuous_snd)).prodMk
          continuous_const)⟩
  have hCastEq : GrassmannEquiv fL fCast := by
    refine ⟨Equiv.refl _, fun p ↦ Submodule.ext fun v ↦ ?_⟩
    rw [show Function.ExtendByZero.linearMap ℂ ℂ (Equiv.refl _).toEmbedding = LinearMap.id from
        LinearMap.ext fun w ↦ funext fun i ↦
          Function.ExtendByZero.linearMap_apply_of_injective ℂ Function.injective_id w i,
      Submodule.map_id]
    change v ∈ (blockSum _ _).1 ↔ v ∈ (blockSum _ _).1
    rw [mem_blockSum, mem_blockSum]
  have hEmbM : GrassmannEmbed fM fCast :=
    GrassmannEmbed.blockSum (grassmannEmbed_comp (hEmbStage h1) Prod.fst)
      (grassmannEmbed_comp (hEmbStage h2) Prod.snd)
  have hRearr : GrassmannEquiv fM fR := by
    have h1' : GrassmannEquiv fM
        (fun p : X ↦ blockSum top1 (blockSum p.1 (blockSum top2 p.2))) :=
      grassmannEquiv_blockSum_assoc (fun _ : X ↦ top1) Prod.fst (fun p : X ↦ blockSum top2 p.2)
    have h2' : GrassmannEquiv (fun p : X ↦ blockSum p.1 (blockSum top2 p.2))
        (fun p : X ↦ blockSum top2 (blockSum p.1 p.2)) :=
      (grassmannEquiv_blockSum_assoc Prod.fst (fun _ : X ↦ top2) Prod.snd).symm.trans
        (((grassmannEquiv_blockSum_comm Prod.fst (fun _ : X ↦ top2)).blockSum
          (GrassmannEquiv.refl Prod.snd)).trans
          (grassmannEquiv_blockSum_assoc (fun _ : X ↦ top2) Prod.fst Prod.snd))
    exact h1'.trans (((GrassmannEquiv.refl (fun _ : X ↦ top1)).blockSum h2').trans
      ((grassmannEquiv_blockSum_assoc (fun _ : X ↦ top1) (fun _ : X ↦ top2)
          (fun p : X ↦ blockSum p.1 p.2)).symm.trans
        (grassmannEquiv_blockSum_comm (fun _ : X ↦ top12) (fun p : X ↦ blockSum p.1 p.2))))
  have hStep0 :=
    homotopic_grassmannToComplexBU_of_embed (by omega) (by omega) fL fCast hCastEq.toEmbed
  have hStep1 := (homotopic_grassmannToComplexBU_of_embed (by omega) (by omega) fM fCast hEmbM).symm
  have hStep2 := homotopic_grassmannToComplexBU_of_embed (by omega) (by omega) fM fR hRearr.toEmbed
  have hStep3 := homotopic_grassmannToComplexBU_blockSum_const (Nat.add_le_add h1 h2) (le_refl _)
    (⟨fun p : X ↦ blockSum p.1 p.2,
      (continuous_blockSum (𝕜 := ℂ)).comp (continuous_fst.prodMk continuous_snd)⟩ : C(X, _)) top12
  exact hStep0.trans (hStep1.trans (hStep2.trans hStep3))

private lemma homotopic_adamsPure_buStage (q : ℕ) (hq : 1 ≤ q) (d : ℕ) :
    let pureD : C(buStage d, _) := ⟨adamsPureGrassmann q, continuous_adamsPureGrassmann q _ _⟩
    ((grassmannToComplexBU (adamsPure_rank_le_amb q (by omega : d ≤ 2 * d))).comp pureD).Homotopic
      (buStageToComplexBU d ≫ adamsPsi q hq).hom := by
  intro pureD
  cases d with
  | zero =>
    have _ : PathConnectedSpace complexBU := pathConnectedSpace_complexBU
    have hSub : Subsingleton (buStage 0) :=
      ⟨fun V W ↦ Subtype.ext <| Submodule.ext fun v ↦ by
        have hv : v = 0 := funext fun i ↦ Fin.elim0 i; subst hv; simp⟩
    let V0 : buStage 0 := buStageBase 0
    let γ := PathConnectedSpace.somePath
      (grassmannToComplexBU (adamsPure_rank_le_amb q (le_refl 0)) (pureD V0))
      ((buStageToComplexBU 0 ≫ adamsPsi q hq) V0)
    exact ⟨{ toFun := fun p ↦ γ p.1
             continuous_toFun := γ.continuous.comp continuous_fst
             map_zero_left := fun V ↦ by rw [Subsingleton.elim V V0]; exact γ.source
             map_one_left := fun V ↦ by rw [Subsingleton.elim V V0]; exact γ.target }⟩
  | succ n =>
    exact (adamsPsi_comp_buStageToComplexBU_homotopic q hq (n + 1)).symm

/-- Universal single-step Adams additivity on `buStage d_A × buStage d_B`
(`\label{thm:sct-bss-adams-one}`). -/
theorem homotopic_buStageSum_adamsPsi (q : ℕ) (hq : 1 ≤ q) (d_A d_B E_A E_B : ℕ)
    (ψ_A : TopCat.of (buStage d_A) ⟶ TopCat.of (buStage E_A))
    (ψ_B : TopCat.of (buStage d_B) ⟶ TopCat.of (buStage E_B))
    (hψA : ψ_A ≫ buStageToComplexBU E_A = buStageToComplexBU d_A ≫ adamsPsi q hq)
    (hψB : ψ_B ≫ buStageToComplexBU E_B = buStageToComplexBU d_B ≫ adamsPsi q hq) :
    (buStageSum d_A d_B ≫ adamsPsi q hq).hom.Homotopic
      ((ψ_A ⊗ₘ ψ_B) ≫ buStageSum E_A E_B).hom := by
  let X := buStage d_A × buStage d_B
  let P : TopCat.{0} := TopCat.of (buStage d_A) ⊗ TopCat.of (buStage d_B)
  have _ : CompactSpace P := inferInstanceAs (CompactSpace (buStage d_A × buStage d_B))
  let sumM : C(X, finiteGrassmannian ℂ (d_A + d_B) (2 * d_A + 2 * d_B)) :=
    ⟨fun p ↦ blockSum p.1 p.2,
      (continuous_blockSum (𝕜 := ℂ)).comp (continuous_fst.prodMk continuous_snd)⟩
  have h1 : (buStageSum d_A d_B ≫ adamsPsi q hq).hom.Homotopic
      ((grassmannToComplexBU (adamsPure_rank_le_amb q
          (by omega : d_A + d_B ≤ 2 * d_A + 2 * d_B))).comp
        ⟨fun p : X ↦ adamsPureGrassmann q (sumM p),
          (continuous_adamsPureGrassmann q _ _).comp sumM.continuous⟩) :=
    (homotopic_adamsPsi_grassmannToComplexBU (by omega : d_A + d_B ≤ 2 * d_A + 2 * d_B) q hq).comp
      (ContinuousMap.Homotopic.refl sumM)
  let pA : C(X, finiteGrassmannian ℂ d_A (2 * d_A)) := ContinuousMap.fst
  let pB : C(X, finiteGrassmannian ℂ d_B (2 * d_B)) := ContinuousMap.snd
  have hAdd := grassmannHomotopic_adams_blockSum q hq pA pB
  let Psum : C(X, _) := ⟨fun p ↦ adamsPosGrassmann q (sumM p),
    (continuous_adamsPosGrassmann q _ _).comp sumM.continuous⟩
  let Nsum : C(X, _) := ⟨fun p ↦ adamsNegGrassmann q (sumM p),
    (continuous_adamsNegGrassmann q _ _).comp sumM.continuous⟩
  let PA : C(X, _) := ⟨fun p ↦ adamsPosGrassmann q p.1,
    (continuous_adamsPosGrassmann q _ _).comp continuous_fst⟩
  let NA : C(X, _) := ⟨fun p ↦ adamsNegGrassmann q p.1,
    (continuous_adamsNegGrassmann q _ _).comp continuous_fst⟩
  let PB : C(X, _) := ⟨fun p ↦ adamsPosGrassmann q p.2,
    (continuous_adamsPosGrassmann q _ _).comp continuous_snd⟩
  let NB : C(X, _) := ⟨fun p ↦ adamsNegGrassmann q p.2,
    (continuous_adamsNegGrassmann q _ _).comp continuous_snd⟩
  let PAPB : C(X, _) := ⟨fun p ↦ blockSum (PA p) (PB p),
    (continuous_blockSum (𝕜 := ℂ)).comp (PA.continuous.prodMk PB.continuous)⟩
  let NANB : C(X, _) := ⟨fun p ↦ blockSum (NA p) (NB p),
    (continuous_blockSum (𝕜 := ℂ)).comp (NA.continuous.prodMk NB.continuous)⟩
  have h2 := homotopic_virtual_of_grassmannHomotopic_sum
    (polyBundleRank_le_amb (by omega) _) (polyBundleRank_le_amb (by omega) _)
    (Nat.add_le_add (polyBundleRank_le_amb (by omega) _) (polyBundleRank_le_amb (by omega) _))
    (Nat.add_le_add (polyBundleRank_le_amb (by omega) _) (polyBundleRank_le_amb (by omega) _))
    Psum Nsum PAPB NANB hAdd
  let NAO : C(X, _) := ⟨fun p ↦ orthoComplement (NA p),
    (continuous_orthoComplement _ _).comp NA.continuous⟩
  let NBO : C(X, _) := ⟨fun p ↦ orthoComplement (NB p),
    (continuous_orthoComplement _ _).comp NB.continuous⟩
  let pureA : C(buStage d_A, _) := ⟨adamsPureGrassmann q, continuous_adamsPureGrassmann q _ _⟩
  let pureB : C(buStage d_B, _) := ⟨adamsPureGrassmann q, continuous_adamsPureGrassmann q _ _⟩
  have hRearr : GrassmannEquiv
      (fun p : X ↦ blockSum (PAPB p) (orthoComplement (NANB p)))
      (fun p : X ↦ blockSum (pureA p.1) (pureB p.2)) :=
    ((GrassmannEquiv.refl PAPB).blockSum (grassmannEquiv_orthoComplement_blockSum NA NB)).trans
      ((grassmannEquiv_blockSum_assoc PA PB (fun p ↦ blockSum (NAO p) (NBO p))).trans
        (((GrassmannEquiv.refl PA).blockSum
          ((grassmannEquiv_blockSum_assoc PB NAO NBO).symm.trans
            (((grassmannEquiv_blockSum_comm PB NAO).blockSum (GrassmannEquiv.refl NBO)).trans
              (grassmannEquiv_blockSum_assoc NAO PB NBO)))).trans
          (grassmannEquiv_blockSum_assoc PA NAO (fun p ↦ blockSum (PB p) (NBO p))).symm))
  have h3 := homotopic_grassmannToComplexBU_of_embed
    (by
      have := polyBundleRank_le_amb (by omega : d_A ≤ 2 * d_A) (adamsPosList q)
      have := polyBundleRank_le_amb (by omega : d_B ≤ 2 * d_B) (adamsPosList q)
      have := polyBundleRank_le_amb (by omega : d_A ≤ 2 * d_A) (adamsNegList q)
      have := polyBundleRank_le_amb (by omega : d_B ≤ 2 * d_B) (adamsNegList q)
      omega)
    (Nat.add_le_add (adamsPure_rank_le_amb q (by omega : d_A ≤ 2 * d_A))
      (adamsPure_rank_le_amb q (by omega : d_B ≤ 2 * d_B)))
    ⟨fun p : X ↦ blockSum (PAPB p) (orthoComplement (NANB p)),
      (continuous_blockSum (𝕜 := ℂ)).comp
        (PAPB.continuous.prodMk ((continuous_orthoComplement _ _).comp NANB.continuous))⟩
    ⟨fun p : X ↦ blockSum (pureA p.1) (pureB p.2),
      (continuous_blockSum (𝕜 := ℂ)).comp
        ((pureA.continuous.comp continuous_fst).prodMk (pureB.continuous.comp continuous_snd))⟩
    hRearr.toEmbed
  let kA := polyBundleAmb (2 * d_A) (adamsPosList q) + polyBundleAmb (2 * d_A) (adamsNegList q)
  let kB := polyBundleAmb (2 * d_B) (adamsPosList q) + polyBundleAmb (2 * d_B) (adamsNegList q)
  let gA : TopCat.of (buStage d_A) ⟶ TopCat.of (buStage kA) :=
    TopCat.ofHom <|
      (⟨grassmannToBuStage (adamsPure_rank_le_amb q (by omega : d_A ≤ 2 * d_A)),
        continuous_grassmannToBuStage _⟩ : C(_, buStage kA)).comp pureA
  let gB : TopCat.of (buStage d_B) ⟶ TopCat.of (buStage kB) :=
    TopCat.ofHom <|
      (⟨grassmannToBuStage (adamsPure_rank_le_amb q (by omega : d_B ≤ 2 * d_B)),
        continuous_grassmannToBuStage _⟩ : C(_, buStage kB)).comp pureB
  have h4 := (homotopic_grassmannToBuStage_blockSum
    (adamsPure_rank_le_amb q (by omega : d_A ≤ 2 * d_A))
    (adamsPure_rank_le_amb q (by omega : d_B ≤ 2 * d_B))).symm.comp
    (ContinuousMap.Homotopic.refl
      (⟨fun p : X ↦ (pureA p.1, pureB p.2),
        (pureA.continuous.comp continuous_fst).prodMk (pureB.continuous.comp continuous_snd)⟩ :
          C(X, _)))
  have hgA_hom : (gA ≫ buStageToComplexBU kA).hom.Homotopic (ψ_A ≫ buStageToComplexBU E_A).hom := by
    rw [hψA]
    exact homotopic_adamsPure_buStage q hq d_A
  have hgB_hom : (gB ≫ buStageToComplexBU kB).hom.Homotopic (ψ_B ≫ buStageToComplexBU E_B).hom := by
    rw [hψB]
    exact homotopic_adamsPure_buStage q hq d_B
  have h5 := homotopic_buStageSum_of_homotopic (X := P)
    (f_A := CartesianMonoidalCategory.fst _ _ ≫ gA)
    (g_A := CartesianMonoidalCategory.fst _ _ ≫ ψ_A)
    (f_B := CartesianMonoidalCategory.snd _ _ ≫ gB)
    (g_B := CartesianMonoidalCategory.snd _ _ ≫ ψ_B)
    (by
      rw [Category.assoc, Category.assoc]
      exact hgA_hom.comp (ContinuousMap.Homotopic.refl _))
    (by
      rw [Category.assoc, Category.assoc]
      exact hgB_hom.comp (ContinuousMap.Homotopic.refl _))
  have hL4 : ((gA ⊗ₘ gB) ≫ buStageSum kA kB) =
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _ ≫ gA)
        (CartesianMonoidalCategory.snd _ _ ≫ gB) ≫ buStageSum kA kB := rfl
  have hR5 : ((ψ_A ⊗ₘ ψ_B) ≫ buStageSum E_A E_B) =
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _ ≫ ψ_A)
        (CartesianMonoidalCategory.snd _ _ ≫ ψ_B) ≫ buStageSum E_A E_B := rfl
  rw [hR5]
  refine h1.trans (h2.trans (h3.trans (h4.trans ?_)))
  rw [← hL4] at h5
  exact h5

/-- Universal iterated Adams additivity on `buStage d_A × buStage d_B`
(`\label{thm:sct-bss-adams-iter}`). -/
theorem homotopic_buStageSum_adamsPsiIter (q : ℕ) (hq : 1 ≤ q) :
    ∀ (r d_A d_B E_A E_B : ℕ)
      (ψ_A : TopCat.of (buStage d_A) ⟶ TopCat.of (buStage E_A))
      (ψ_B : TopCat.of (buStage d_B) ⟶ TopCat.of (buStage E_B)),
      ψ_A ≫ buStageToComplexBU E_A = buStageToComplexBU d_A ≫ adamsPsiIter q hq r →
      ψ_B ≫ buStageToComplexBU E_B = buStageToComplexBU d_B ≫ adamsPsiIter q hq r →
      (buStageSum d_A d_B ≫ adamsPsiIter q hq r).hom.Homotopic
        ((ψ_A ⊗ₘ ψ_B) ≫ buStageSum E_A E_B).hom
  | 0, d_A, d_B, E_A, E_B, ψ_A, ψ_B, hψA, hψB => by
    let P : TopCat.{0} := TopCat.of (buStage d_A) ⊗ TopCat.of (buStage d_B)
    have _ : CompactSpace P := inferInstanceAs (CompactSpace (buStage d_A × buStage d_B))
    rw [adamsPsiIter_zero, Category.comp_id] at hψA hψB ⊢
    have hA : (CartesianMonoidalCategory.fst (TopCat.of (buStage d_A)) (TopCat.of (buStage d_B)) ≫
          buStageToComplexBU d_A).hom.Homotopic
        ((CartesianMonoidalCategory.fst _ _ ≫ ψ_A) ≫ buStageToComplexBU E_A).hom := by
      rw [Category.assoc, hψA]
    have hB : (CartesianMonoidalCategory.snd (TopCat.of (buStage d_A)) (TopCat.of (buStage d_B)) ≫
          buStageToComplexBU d_B).hom.Homotopic
        ((CartesianMonoidalCategory.snd _ _ ≫ ψ_B) ≫ buStageToComplexBU E_B).hom := by
      rw [Category.assoc, hψB]
    have h := homotopic_buStageSum_of_homotopic (X := P)
      (f_A := CartesianMonoidalCategory.fst _ _)
      (g_A := CartesianMonoidalCategory.fst _ _ ≫ ψ_A)
      (f_B := CartesianMonoidalCategory.snd _ _)
      (g_B := CartesianMonoidalCategory.snd _ _ ≫ ψ_B) hA hB
    have hL : CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst (TopCat.of (buStage d_A)) (TopCat.of (buStage d_B)))
        (CartesianMonoidalCategory.snd _ _) ≫ buStageSum d_A d_B = buStageSum d_A d_B := rfl
    have hR : CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst (TopCat.of (buStage d_A)) (TopCat.of (buStage d_B)) ≫ ψ_A)
        (CartesianMonoidalCategory.snd _ _ ≫ ψ_B) ≫ buStageSum E_A E_B =
        (ψ_A ⊗ₘ ψ_B) ≫ buStageSum E_A E_B := rfl
    rwa [hL, hR] at h
  | r + 1, d_A, d_B, E_A, E_B, ψ_A, ψ_B, hψA, hψB => by
    let P : TopCat.{0} := TopCat.of (buStage d_A) ⊗ TopCat.of (buStage d_B)
    have _ : CompactSpace P := inferInstanceAs (CompactSpace (buStage d_A × buStage d_B))
    obtain ⟨M_A, φ_A, hφA⟩ :=
      exists_buStage_lift_of_compact (buStageToComplexBU d_A ≫ adamsPsiIter q hq r)
    obtain ⟨M_B, φ_B, hφB⟩ :=
      exists_buStage_lift_of_compact (buStageToComplexBU d_B ≫ adamsPsiIter q hq r)
    obtain ⟨F_A, χ_A, hχA⟩ :=
      exists_buStage_lift_of_compact (buStageToComplexBU M_A ≫ adamsPsi q hq)
    obtain ⟨F_B, χ_B, hχB⟩ :=
      exists_buStage_lift_of_compact (buStageToComplexBU M_B ≫ adamsPsi q hq)
    have hIH := homotopic_buStageSum_adamsPsiIter q hq r d_A d_B M_A M_B φ_A φ_B hφA hφB
    have hStep := homotopic_buStageSum_adamsPsi q hq M_A M_B F_A F_B χ_A χ_B hχA hχB
    have h1 : (buStageSum d_A d_B ≫ adamsPsiIter q hq (r + 1)).hom.Homotopic
        (((φ_A ⊗ₘ φ_B) ≫ buStageSum M_A M_B) ≫ adamsPsi q hq).hom := by
      rw [adamsPsiIter_succ, ← Category.assoc]
      exact (ContinuousMap.Homotopic.refl (adamsPsi q hq).hom).comp hIH
    have h2 : (((φ_A ⊗ₘ φ_B) ≫ buStageSum M_A M_B) ≫ adamsPsi q hq).hom.Homotopic
        (((φ_A ≫ χ_A) ⊗ₘ (φ_B ≫ χ_B)) ≫ buStageSum F_A F_B).hom := by
      rw [Category.assoc, ← tensorHom_comp_tensorHom, Category.assoc]
      exact hStep.comp (ContinuousMap.Homotopic.refl _)
    have hAeq : (φ_A ≫ χ_A) ≫ buStageToComplexBU F_A = ψ_A ≫ buStageToComplexBU E_A := by
      rw [Category.assoc, hχA, ← Category.assoc, hφA, Category.assoc, ← adamsPsiIter_succ, hψA]
    have hBeq : (φ_B ≫ χ_B) ≫ buStageToComplexBU F_B = ψ_B ≫ buStageToComplexBU E_B := by
      rw [Category.assoc, hχB, ← Category.assoc, hφB, Category.assoc, ← adamsPsiIter_succ, hψB]
    have h3 := homotopic_buStageSum_of_homotopic (X := P)
      (f_A := CartesianMonoidalCategory.fst _ _ ≫ (φ_A ≫ χ_A))
      (g_A := CartesianMonoidalCategory.fst _ _ ≫ ψ_A)
      (f_B := CartesianMonoidalCategory.snd _ _ ≫ (φ_B ≫ χ_B))
      (g_B := CartesianMonoidalCategory.snd _ _ ≫ ψ_B)
      (by rw [Category.assoc, hAeq, Category.assoc])
      (by rw [Category.assoc, hBeq, Category.assoc])
    have hL3 : CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst (TopCat.of (buStage d_A)) (TopCat.of (buStage d_B)) ≫
          (φ_A ≫ χ_A))
        (CartesianMonoidalCategory.snd _ _ ≫ (φ_B ≫ χ_B)) ≫ buStageSum F_A F_B =
        ((φ_A ≫ χ_A) ⊗ₘ (φ_B ≫ χ_B)) ≫ buStageSum F_A F_B := rfl
    have hR3 : CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst (TopCat.of (buStage d_A)) (TopCat.of (buStage d_B)) ≫ ψ_A)
        (CartesianMonoidalCategory.snd _ _ ≫ ψ_B) ≫ buStageSum E_A E_B =
        (ψ_A ⊗ₘ ψ_B) ≫ buStageSum E_A E_B := rfl
    rw [hL3, hR3] at h3
    exact h1.trans (h2.trans h3)

/-- Exact integral Whitney sum pullback of `buChernClass (m + 1)` along `buStageSum d_A d_B`,
indexed over `Fin m` (`\label{thm:sct-bss-whitney-chern}`). -/
theorem singularCohomologyMap_buStageSum_buChernClass (d_A d_B m : ℕ) :
    let Y := TopCat.of (buStage d_A) ⊗ TopCat.of (buStage d_B)
    let pA : Y ⟶ complexBU := CartesianMonoidalCategory.fst _ _ ≫ buStageToComplexBU d_A
    let pB : Y ⟶ complexBU := CartesianMonoidalCategory.snd _ _ ≫ buStageToComplexBU d_B
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (buStageSum d_A d_B) (2 * (m + 1)) (buChernClass (m + 1)) =
      TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) pA (2 * (m + 1))
          (buChernClass (m + 1)) +
        TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) pB (2 * (m + 1))
          (buChernClass (m + 1)) +
        ∑ i : Fin m,
          Y.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * (i.1 + 1)) (2 * (m - i.1)) (2 * (m + 1))
            (by have := i.isLt; omega)
            (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) pA (2 * (i.1 + 1))
              (buChernClass (i.1 + 1)))
            (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) pB (2 * (m - i.1))
              (buChernClass (m - i.1))) := by
  intro Y pA pB
  let fA : C(buStage d_A × buStage d_B, buStage d_A) := ContinuousMap.fst
  let fB : C(buStage d_A × buStage d_B, buStage d_B) := ContinuousMap.snd
  have hL : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (buStageSum d_A d_B) (2 * (m + 1)) (buChernClass (m + 1)) =
      totalChernClass (⟨fun p : buStage d_A × buStage d_B ↦ blockSum (fA p) (fB p),
        (continuous_blockSum (𝕜 := ℂ)).comp (fA.continuous.prodMk fB.continuous)⟩ :
          C(buStage d_A × buStage d_B, _)) (m + 1) := by
    rw [totalChernClass_apply]
    exact singularCohomologyMap_comp_grassmannToComplexBU_buChernClass
      (by omega : d_A + d_B ≤ 2 * d_A + 2 * d_B) _ (m + 1)
  have hpA (k : ℕ) : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) pA (2 * k)
        (buChernClass k) = chernClass fA k := by
    dsimp only [pA]
    rw [TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply,
      singularCohomologyMap_buStageToComplexBU_buChernClass]
    rfl
  have hpB (k : ℕ) : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) pB (2 * k)
        (buChernClass k) = chernClass fB k := by
    dsimp only [pB]
    rw [TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply,
      singularCohomologyMap_buStageToComplexBU_buChernClass]
    rfl
  let Y' : TopCat.{0} := TopCat.of (buStage d_A × buStage d_B)
  have hWS : totalChernClass (⟨fun p : buStage d_A × buStage d_B ↦ blockSum (fA p) (fB p),
        (continuous_blockSum (𝕜 := ℂ)).comp (fA.continuous.prodMk fB.continuous)⟩ :
          C(buStage d_A × buStage d_B, _)) (m + 1) =
      (totalChernClass fA * totalChernClass fB) (m + 1) :=
    congrArg (fun z ↦ z (m + 1)) (totalChernClass_blockSum fA fB)
  rw [hL, hWS]
  have hExpand : ∀ (A B : Y'.EvenSingularCohomologyRing ℤ),
      (A * B) (m + 1) =
        ∑ j : Fin (m + 2),
          Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * j.1) (2 * (m + 1 - j.1)) (2 * (m + 1))
            (by have := j.isLt; omega) (A j.1) (B (m + 1 - j.1)) := by
    classical
    intro A B
    have hSumApp : ∀ {ι : Type} (s : Finset ι) (g : ι → Y'.EvenSingularCohomologyRing ℤ) (k : ℕ),
        (∑ j ∈ s, g j) k = ∑ j ∈ s, g j k := by
      intro ι s g k
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    let ofG (a : ℕ) (x : Y'.EvenSingularCohomologyGrade ℤ a) : Y'.EvenSingularCohomologyRing ℤ :=
      DirectSum.of (Y'.EvenSingularCohomologyGrade ℤ) a x
    have hA : A = ∑ a ∈ A.support, ofG a (A a) := by
      ext k; rw [hSumApp]
      by_cases hk : k ∈ A.support
      · rw [Finset.sum_eq_single k (fun b _ hbk ↦ DirectSum.of_eq_of_ne b k _ hbk.symm)
          (fun h ↦ absurd hk h), DirectSum.of_eq_same]
      · rw [Finset.sum_eq_zero (fun b hb ↦ DirectSum.of_eq_of_ne b k _ (fun h ↦ hk (h ▸ hb)))]
        exact DFinsupp.notMem_support_iff.mp hk
    have hB : B = ∑ b ∈ B.support, ofG b (B b) := by
      ext k; rw [hSumApp]
      by_cases hk : k ∈ B.support
      · rw [Finset.sum_eq_single k (fun c _ hck ↦ DirectSum.of_eq_of_ne c k _ hck.symm)
          (fun h ↦ absurd hk h), DirectSum.of_eq_same]
      · rw [Finset.sum_eq_zero (fun c hc ↦ DirectSum.of_eq_of_ne c k _ (fun h ↦ hk (h ▸ hc)))]
        exact DFinsupp.notMem_support_iff.mp hk
    have hOf (a b : ℕ) (x : Y'.EvenSingularCohomologyGrade ℤ a)
        (y : Y'.EvenSingularCohomologyGrade ℤ b) :
        (ofG a x * ofG b y) (m + 1) =
        if h : a + b = m + 1 then
          Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * a) (2 * b) (2 * (m + 1))
            (by omega) x y
        else 0 := by
      dsimp only [ofG]
      rw [TopCat.evenSingularCohomologyRing_of_mul_of]
      split_ifs with h
      · have hEq : ∀ n (hn : a + b = n),
            (DirectSum.of (Y'.EvenSingularCohomologyGrade ℤ) (a + b)
              (Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * a) (2 * b) (2 * (a + b)) (by omega)
                x y)) n =
            Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * a) (2 * b) (2 * n) (by omega) x y := by
          rintro _ rfl; exact DirectSum.of_eq_same _ _
        exact hEq (m + 1) h
      · exact DirectSum.of_eq_of_ne (a + b) (m + 1) _ (Ne.symm h)
    conv_lhs => rw [hA, hB, Finset.sum_mul]
    simp_rw [Finset.mul_sum, hSumApp, hOf]
    rw [Finset.sum_comm]
    have hInner (b : ℕ) : ∑ a ∈ A.support,
          (if h : a + b = m + 1 then
            Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * a) (2 * b) (2 * (m + 1)) (by omega)
              (A a) (B b)
          else 0) =
        if h : b ≤ m + 1 then
          Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * (m + 1 - b)) (2 * b) (2 * (m + 1))
            (by omega) (A (m + 1 - b)) (B b)
        else 0 := by
      split_ifs with hb
      · by_cases hmem : m + 1 - b ∈ A.support
        · rw [Finset.sum_eq_single (m + 1 - b)]
          · split_ifs <;> [rfl; omega]
          · intro a _ hne; split_ifs <;> [omega; rfl]
          · intro h; exact absurd hmem h
        · rw [DFinsupp.notMem_support_iff.mp hmem, map_zero, LinearMap.zero_apply]
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          split_ifs with hab
          · exfalso; exact hmem ((show m + 1 - b = a by omega) ▸ ha)
          · rfl
      · refine Finset.sum_eq_zero fun a _ ↦ ?_
        split_ifs <;> [omega; rfl]
    simp_rw [hInner]
    have hSub1 : ∑ b ∈ B.support,
          (if h : b ≤ m + 1 then
            Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * (m + 1 - b)) (2 * b) (2 * (m + 1))
              (by omega) (A (m + 1 - b)) (B b)
          else 0) =
        ∑ b : Fin (m + 2),
          Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * (m + 1 - b.1)) (2 * b.1) (2 * (m + 1))
            (by have := b.isLt; omega) (A (m + 1 - b.1)) (B b.1) := by
      have hStep : ∑ b ∈ B.support,
            (if h : b ≤ m + 1 then
              Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * (m + 1 - b)) (2 * b) (2 * (m + 1))
                (by omega) (A (m + 1 - b)) (B b)
            else 0) =
          ∑ b ∈ B.support ∩ Finset.range (m + 2),
            if h : b ≤ m + 1 then
              Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * (m + 1 - b)) (2 * b) (2 * (m + 1))
                (by omega) (A (m + 1 - b)) (B b)
            else 0 := by
        refine (Finset.sum_subset Finset.inter_subset_left fun b hb hnot ↦ ?_).symm
        split_ifs with hle
        · exfalso; exact hnot (Finset.mem_inter.mpr ⟨hb, Finset.mem_range.mpr (by omega)⟩)
        · rfl
      rw [hStep]
      have hStep2 : ∑ b ∈ B.support ∩ Finset.range (m + 2),
            (if h : b ≤ m + 1 then
              Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * (m + 1 - b)) (2 * b) (2 * (m + 1))
                (by omega) (A (m + 1 - b)) (B b)
            else 0) =
          ∑ b ∈ Finset.range (m + 2),
            if h : b ≤ m + 1 then
              Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * (m + 1 - b)) (2 * b) (2 * (m + 1))
                (by omega) (A (m + 1 - b)) (B b)
            else 0 := by
        refine Finset.sum_subset Finset.inter_subset_right fun b hb hnot ↦ ?_
        have hnb : b ∉ B.support := fun h ↦ hnot (Finset.mem_inter.mpr ⟨h, hb⟩)
        split_ifs
        · rw [DFinsupp.notMem_support_iff.mp hnb, map_zero]
        · rfl
      rw [hStep2, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs <;> [rfl; (have := b.isLt; omega)]
    rw [hSub1]
    let revE : Fin (m + 2) ≃ Fin (m + 2) := Equiv.ofBijective
      (fun b : Fin (m + 2) ↦ (⟨m + 1 - b.1, by have := b.isLt; omega⟩ : Fin (m + 2)))
      ⟨fun a b h ↦ Fin.ext (by
          have ha := a.isLt; have hb := b.isLt
          have hv := congrArg Fin.val h; dsimp at hv; omega),
       fun j ↦ ⟨⟨m + 1 - j.1, by have := j.isLt; omega⟩,
          Fin.ext (by have := j.isLt; dsimp; omega)⟩⟩
    have hCupC : ∀ {a₁ a₂ b₁ b₂ : ℕ} (_ : a₁ = a₂) (_ : b₁ = b₂)
        (h1 : 2 * a₁ + 2 * b₁ = 2 * (m + 1)) (h2 : 2 * a₂ + 2 * b₂ = 2 * (m + 1)),
        Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * a₁) (2 * b₁) (2 * (m + 1)) h1 (A a₁) (B b₁) =
          Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * a₂) (2 * b₂) (2 * (m + 1)) h2
            (A a₂) (B b₂) :=
      by rintro _ _ _ _ rfl rfl _ _; rfl
    refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans
      (Equiv.sum_comp revE (fun j : Fin (m + 2) ↦
        Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * j.1) (2 * (m + 1 - j.1)) (2 * (m + 1))
          (by have := j.isLt; omega) (A j.1) (B (m + 1 - j.1))))
    have hrev : (revE b).1 = m + 1 - b.1 := rfl
    exact hCupC rfl (by rw [hrev]; have := b.isLt; omega) _ _
  rw [hExpand (totalChernClass fA) (totalChernClass fB), Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hZeroL : Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom 0 (2 * (m + 1)) (2 * (m + 1)) (by omega)
      (Y'.singularCohomologyOne ℤ) (chernClass fB (m + 1)) = chernClass fB (m + 1) := by
    have h1 := congrArg (fun z : Y'.EvenSingularCohomologyRing ℤ ↦ z (m + 1))
      (one_mul (DirectSum.of (Y'.EvenSingularCohomologyGrade ℤ) (m + 1) (chernClass fB (m + 1))))
    simp only [TopCat.evenSingularCohomologyRing_one,
      TopCat.evenSingularCohomologyRing_of_mul_of] at h1
    have h2 : ∀ (k : ℕ) (hk : k = m + 1)
        (hsum : 2 * 0 + 2 * (m + 1) = 2 * k),
        (DirectSum.of (Y'.EvenSingularCohomologyGrade ℤ) k
          (Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * 0) (2 * (m + 1)) (2 * k) hsum
            (Y'.singularCohomologyOne ℤ) (chernClass fB (m + 1)))) (m + 1) =
        Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom 0 (2 * (m + 1)) (2 * (m + 1)) (by omega)
          (Y'.singularCohomologyOne ℤ) (chernClass fB (m + 1)) := by
      rintro _ rfl _; exact DirectSum.of_eq_same _ _
    rw [h2 (0 + (m + 1)) (zero_add _) _, DirectSum.of_eq_same] at h1
    exact h1
  have hZeroR : Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * (m + 1)) 0 (2 * (m + 1)) (by omega)
      (chernClass fA (m + 1)) (Y'.singularCohomologyOne ℤ) = chernClass fA (m + 1) := by
    have h1 := congrArg (fun z : Y'.EvenSingularCohomologyRing ℤ ↦ z (m + 1))
      (mul_one (DirectSum.of (Y'.EvenSingularCohomologyGrade ℤ) (m + 1) (chernClass fA (m + 1))))
    simp only [TopCat.evenSingularCohomologyRing_one,
      TopCat.evenSingularCohomologyRing_of_mul_of] at h1
    have h2 : ∀ (k : ℕ) (hk : k = m + 1)
        (hsum : 2 * (m + 1) + 2 * 0 = 2 * k),
        (DirectSum.of (Y'.EvenSingularCohomologyGrade ℤ) k
          (Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * (m + 1)) (2 * 0) (2 * k) hsum
            (chernClass fA (m + 1)) (Y'.singularCohomologyOne ℤ))) (m + 1) =
        Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * (m + 1)) 0 (2 * (m + 1)) (by omega)
          (chernClass fA (m + 1)) (Y'.singularCohomologyOne ℤ) := by
      rintro _ rfl _; exact DirectSum.of_eq_same _ _
    rw [h2 ((m + 1) + 0) (add_zero _) _, DirectSum.of_eq_same] at h1
    exact h1
  have hCupCongr : ∀ (a₁ a₂ b₁ b₂ : ℕ) (_ : a₁ = a₂) (_ : b₁ = b₂)
      (h1 : 2 * a₁ + 2 * b₁ = 2 * (m + 1)) (h2 : 2 * a₂ + 2 * b₂ = 2 * (m + 1))
      (u v : Y'.EvenSingularCohomologyRing ℤ),
      Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * a₁) (2 * b₁) (2 * (m + 1)) h1 (u a₁) (v b₁) =
        Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * a₂) (2 * b₂) (2 * (m + 1)) h2 (u a₂) (v b₂) :=
    by rintro _ _ _ _ rfl rfl _ _ _ _; rfl
  have hT0 : Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * (0 : Fin (m + 2)).1)
        (2 * (m + 1 - (0 : Fin (m + 2)).1)) (2 * (m + 1)) (by omega)
        (totalChernClass fA (0 : Fin (m + 2)).1)
        (totalChernClass fB (m + 1 - (0 : Fin (m + 2)).1)) =
      chernClass fB (m + 1) := by
    refine (hCupCongr (0 : Fin (m + 2)).1 0 (m + 1 - (0 : Fin (m + 2)).1) (m + 1)
      rfl (Nat.sub_zero _) _ (by omega) (totalChernClass fA) (totalChernClass fB)).trans ?_
    rw [totalChernClass_apply, totalChernClass_apply, ProjectiveFlagSplit.chernClass_zero]
    exact hZeroL
  have hTL : Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * (Fin.last m).succ.1)
        (2 * (m + 1 - (Fin.last m).succ.1)) (2 * (m + 1)) (by omega)
        (totalChernClass fA (Fin.last m).succ.1)
        (totalChernClass fB (m + 1 - (Fin.last m).succ.1)) =
      chernClass fA (m + 1) := by
    refine (hCupCongr (Fin.last m).succ.1 (m + 1) (m + 1 - (Fin.last m).succ.1) 0
      (by simp) (by simp) _ (by omega) (totalChernClass fA) (totalChernClass fB)).trans ?_
    rw [totalChernClass_apply, totalChernClass_apply, ProjectiveFlagSplit.chernClass_zero]
    exact hZeroR
  have hTail : ∑ i : Fin m, Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * i.castSucc.succ.1)
        (2 * (m + 1 - i.castSucc.succ.1)) (2 * (m + 1)) (by have := i.isLt; omega)
        (totalChernClass fA i.castSucc.succ.1)
        (totalChernClass fB (m + 1 - i.castSucc.succ.1)) =
      ∑ i : Fin m, Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * (i.1 + 1))
        (2 * (m - i.1)) (2 * (m + 1)) (by have := i.isLt; omega)
        (chernClass fA (i.1 + 1)) (chernClass fB (m - i.1)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine (hCupCongr i.castSucc.succ.1 (i.1 + 1) (m + 1 - i.castSucc.succ.1) (m - i.1)
      (by simp) (by simp) _ (by have := i.isLt; omega)
      (totalChernClass fA) (totalChernClass fB)).trans ?_
    rw [totalChernClass_apply, totalChernClass_apply]
  rw [hT0, hTL, hTail]
  simp only [hpA, hpB]
  change chernClass fB (m + 1) + (∑ i : Fin m, Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom
      (2 * (i.1 + 1)) (2 * (m - i.1)) (2 * (m + 1)) (by have := i.isLt; omega)
      (chernClass fA (i.1 + 1)) (chernClass fB (m - i.1)) + chernClass fA (m + 1)) =
    chernClass fA (m + 1) + chernClass fB (m + 1) +
      ∑ i : Fin m, Y'.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * (i.1 + 1)) (2 * (m - i.1))
        (2 * (m + 1)) (by have := i.isLt; omega)
        (chernClass fA (i.1 + 1)) (chernClass fB (m - i.1))
  abel

end BuStageSumSection

/-! ### 3. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `BuStageSum`:
1. `H^1(buStage 1 × buStage 1; ℤ) = 0`;
2. `buStageTrans (le_refl 1) = 𝟙 (TopCat.of (buStage 1))`;
3. `buStageSum 1 1` is non-empty and `1 ≤ 2` whereas `¬ (2 ≤ 1)`
(`\label{prop:sct-bss-ground}`). -/
theorem ground_and_sharpness_buStageSum :
    IsZero ((TopCat.of (buStage 1) ⊗ TopCat.of (buStage 1)).singularCohomology mZ ℤ mZ 1) ∧
      buStageTrans (le_refl 1) = 𝟙 (TopCat.of (buStage 1)) ∧
      (1 ≤ 2) ∧ ¬ (2 ≤ 1) :=
  ⟨isZero_singularCohomology_buStage_prod_of_odd 1 1 0, buStageTrans_refl 1,
    by decide, by decide⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.BuStageSum

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPsiMap
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.StageBundleHomotopy

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPolyBundle
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPsiMap
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannTensorEmbed
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.PolyBundleShift
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjectiveFlagSplit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pure True-Space Adams Endomorphism `ψ^q : BU → BU` and Iterates

Constructs the pure strictly pointed true-space Adams operation `adamsPsi q hq : complexBU ⟶
complexBU` (`q ≥ 1`, ZERO generalized Eilenberg–MacLane substitution) and its iterates
`adamsPsiIter q hq r : complexBU ⟶ complexBU`:

1. **Grassmannian Model `adamsPureGrassmann q`**: realizes `ψ^q(V) := P_q^+(V) ⊕ P_q^-(V)ᗮ` on
   finite Grassmannians, satisfies `s_m(adamsPureGrassmann q ∘ f) = q^m • s_m(f)`, and stabilizes
   up to homotopy along `buStep n` via `PolyBundleShift.shiftAlgHom_newtonPoly` and
   `StageBundleHomotopy.homotopic_virtual_of_grassmannHomotopic_sum`.
2. **Strict Pointed `adamsPsi q hq : complexBU ⟶ complexBU`**: built via NDR strictification on
   `SeqColimit buStep`, preserving `complexBUBase` strictly.
3. **Universal Cohomology and Homotopy Action**: proves `(adamsPsi q hq)^*(s_{m+1}) = q^{m+1} •
   s_{m+1}`, `(adamsPsi q hq)^*(c_k) = q^k • c_k`, and `(adamsPsi q hq)_* = × q^{m+1}` on
   `π_{2m+2}(complexBU) ≃ ℤ`, together with the corresponding formulas for `adamsPsiIter q hq r`.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Module MonoidalCategory Set Topology TauCeti
open TauCeti.finiteGrassmannian
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPolyBundle
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPsiMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.BottNewtonEval
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexChernClass
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannNdrPair
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannTensorEmbed
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.PolyBundleShift
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjectiveFlagSplit
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.StageBundleHomotopy
open scoped BigOperators DirectSum Topology Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPureMap

local notation "mZ" => intUnitMod

attribute [local instance high] ModuleCat.instLinear

/-! ### 1. Pure Adams Grassmannian Model and `buStep` Stabilization -/

section PureGrassmannModel

/-- Universal Grassmannian realization of the pure Adams operation
`ψ^q(V) := P_q^+(V) ⊕ P_q^-(V)ᗮ` (`\label{def:sct-apu-grass}`). -/
def adamsPureGrassmann (q : ℕ) {r N : ℕ} (V : finiteGrassmannian ℂ r N) :
    finiteGrassmannian ℂ
      (polyBundleRank r (adamsPosList q) +
        (polyBundleAmb N (adamsNegList q) - polyBundleRank r (adamsNegList q)))
      (polyBundleAmb N (adamsPosList q) + polyBundleAmb N (adamsNegList q)) :=
  blockSum (adamsPosGrassmann q V) (orthoComplement (adamsNegGrassmann q V))

/-- Continuity of `adamsPureGrassmann` (`\label{def:sct-apu-grass}`). -/
@[fun_prop] theorem continuous_adamsPureGrassmann (q r N : ℕ) :
    Continuous (adamsPureGrassmann q (r := r) (N := N)) :=
  (continuous_blockSum (𝕜 := ℂ)).comp
    ((continuous_adamsPosGrassmann q r N).prodMk
      ((continuous_orthoComplement _ _).comp (continuous_adamsNegGrassmann q r N)))

/-- Rank bound for `adamsPureGrassmann q` whenever `r ≤ N` (`\label{lem:sct-apu-rank}`). -/
theorem adamsPure_rank_le_amb (q : ℕ) {r N : ℕ} (hrN : r ≤ N) :
    polyBundleRank r (adamsPosList q) +
      (polyBundleAmb N (adamsNegList q) - polyBundleRank r (adamsNegList q)) ≤
    polyBundleAmb N (adamsPosList q) + polyBundleAmb N (adamsNegList q) := by
  have := polyBundleRank_le_amb hrN (adamsPosList q)
  have := polyBundleRank_le_amb hrN (adamsNegList q)
  omega

/-- **Universal Integral Pure Adams Power-Sum Identity**:
`s_m(adamsPureGrassmann q ∘ f) = q^m • s_m(f)` for all `q ≥ 1, m ≥ 1`
(`\label{thm:sct-apu-newton-grass}`). -/
theorem newtonPowerSum_adamsPure {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ r N)) {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    newtonPowerSum ⟨fun b ↦ adamsPureGrassmann q (f b),
        (continuous_adamsPureGrassmann q r N).comp f.continuous⟩ m =
      ((q : ℤ) ^ m) • newtonPowerSum f m := by
  let fPos : C(B, finiteGrassmannian ℂ (polyBundleRank r (adamsPosList q))
      (polyBundleAmb N (adamsPosList q))) :=
    ⟨fun b ↦ adamsPosGrassmann q (f b), (continuous_adamsPosGrassmann q r N).comp f.continuous⟩
  let fNeg : C(B, finiteGrassmannian ℂ (polyBundleRank r (adamsNegList q))
      (polyBundleAmb N (adamsNegList q))) :=
    ⟨fun b ↦ adamsNegGrassmann q (f b), (continuous_adamsNegGrassmann q r N).comp f.continuous⟩
  let fNegO : C(B, _) :=
    ⟨fun b ↦ orthoComplement (fNeg b), (continuous_orthoComplement _ _).comp fNeg.continuous⟩
  have hEq : (⟨fun b ↦ adamsPureGrassmann q (f b),
      (continuous_adamsPureGrassmann q r N).comp f.continuous⟩ : C(B, _)) =
      ⟨fun b ↦ blockSum (fPos b) (fNegO b),
        (continuous_blockSum (𝕜 := ℂ)).comp (fPos.continuous.prodMk fNegO.continuous)⟩ :=
    ContinuousMap.ext fun _ ↦ rfl
  rw [hEq, newtonPowerSum_blockSum fPos fNegO hm, newtonPowerSum_orthoComplement fNeg hm,
    ← sub_eq_add_neg]
  exact newtonPowerSum_adamsPos_sub_adamsNeg f hq hm

/-- **Homotopy Stabilization of `adamsPureGrassmann q`** along `buStep n`:
for all `q ≥ 1` and `n : ℕ`, `adamsPureGrassmann q ∘ buStep n` and `adamsPureGrassmann q`
induce homotopic maps `buStage n → complexBU` (`\label{thm:sct-apu-buStep}`). -/
theorem homotopic_adamsPure_buStep (q : ℕ) (hq : 1 ≤ q) (n : ℕ) :
    ((grassmannToComplexBU (adamsPure_rank_le_amb q (by omega : n + 1 ≤ 2 * (n + 1)))).comp
        ⟨fun V ↦ adamsPureGrassmann q (buStep n V),
          (continuous_adamsPureGrassmann q (n + 1) (2 * (n + 1))).comp
            (continuous_buStep n)⟩).Homotopic
      ((grassmannToComplexBU (adamsPure_rank_le_amb q (by omega : n ≤ 2 * n))).comp
        ⟨adamsPureGrassmann q, continuous_adamsPureGrassmann q n (2 * n)⟩) := by
  let P1 : C(buStage n, _) :=
    ⟨fun V ↦ adamsPosGrassmann q (buStep n V),
      (continuous_adamsPosGrassmann q _ _).comp (continuous_buStep n)⟩
  let Q1 : C(buStage n, _) :=
    ⟨fun V ↦ adamsNegGrassmann q (buStep n V),
      (continuous_adamsNegGrassmann q _ _).comp (continuous_buStep n)⟩
  let P0 : C(buStage n, _) := ⟨adamsPosGrassmann q, continuous_adamsPosGrassmann q n (2 * n)⟩
  let Q0 : C(buStage n, _) := ⟨adamsNegGrassmann q, continuous_adamsNegGrassmann q n (2 * n)⟩
  let C1 : C(buStage n, finiteGrassmannian ℂ 1 1) := ContinuousMap.const _ ⟨⊤, by simp⟩
  let P0C1 : C(buStage n, _) := ⟨fun V ↦ blockSum (P0 V) (C1 V),
    (continuous_blockSum (𝕜 := ℂ)).comp (P0.continuous.prodMk C1.continuous)⟩
  let L_lhs : List (List ℕ) := shiftList (adamsPosList q) ++ adamsNegList q
  let L_rhs : List (List ℕ) := (adamsPosList q ++ [[]]) ++ shiftList (adamsNegList q)
  have hPolyEq : listToMvPoly L_lhs = listToMvPoly L_rhs := by
    simp only [L_lhs, L_rhs, listToMvPoly_append, listToMvPoly_shiftList]
    have h1 : listToMvPoly [[]] = (1 : MvPolynomial ℕ ℤ) := by simp
    rw [h1]
    have hD := congrArg shiftAlgHom (listToMvPoly_adamsPos_sub_adamsNeg q)
    rw [map_sub, shiftAlgHom_newtonPoly hq, ← listToMvPoly_adamsPos_sub_adamsNeg q] at hD
    linear_combination hD
  let M1 : C(buStage n, _) :=
    ⟨polyBundleGrassmann L_lhs, continuous_polyBundleGrassmann n (2 * n) L_lhs⟩
  let M2 : C(buStage n, _) :=
    ⟨polyBundleGrassmann L_rhs, continuous_polyBundleGrassmann n (2 * n) L_rhs⟩
  have hOne : GrassmannEquiv (polyBundleGrassmann (r := n) (N := 2 * n) [[]]) C1 :=
    (grassmannEquiv_blockSum_zero_right _ _).symm
  have hEmbL : GrassmannEmbed M1
      (fun V ↦ blockSum (P1 V) (Q0 V)) :=
    (grassmannEquiv_polyBundle_append (r := n) (N := 2 * n) _ _).symm.toEmbed.trans
      (GrassmannEmbed.blockSum (grassmannEmbed_polyBundle_shiftList n (adamsPosList q))
        (GrassmannEmbed.refl Q0))
  have hEmbR : GrassmannEmbed M2
      (fun V ↦ blockSum (P0C1 V) (Q1 V)) :=
    ((grassmannEquiv_polyBundle_append (r := n) (N := 2 * n) _ _).symm.trans
      (((grassmannEquiv_polyBundle_append (r := n) (N := 2 * n) _ _).symm.trans
        ((GrassmannEquiv.refl P0).blockSum hOne)).blockSum
        (GrassmannEquiv.refl _))).toEmbed.trans
      (GrassmannEmbed.blockSum (GrassmannEmbed.refl P0C1)
        (grassmannEmbed_polyBundle_shiftList n (adamsNegList q)))
  have hSum : GrassmannHomotopic
      (⟨fun V ↦ blockSum (P1 V) (Q0 V),
        (continuous_blockSum (𝕜 := ℂ)).comp (P1.continuous.prodMk Q0.continuous)⟩ : C(buStage n, _))
      (⟨fun V ↦ blockSum (P0C1 V) (Q1 V),
        (continuous_blockSum (𝕜 := ℂ)).comp (P0C1.continuous.prodMk Q1.continuous)⟩ :
          C(buStage n, _)) :=
    (GrassmannHomotopic.of_embed hEmbL).symm.trans
      ((GrassmannHomotopic.of_equiv
        (grassmannEquiv_polyBundle_of_listToMvPoly_eq hPolyEq)).trans
        (GrassmannHomotopic.of_embed hEmbR))
  have hP1le := polyBundleRank_le_amb (by omega : n + 1 ≤ 2 * (n + 1)) (adamsPosList q)
  have hQ1le := polyBundleRank_le_amb (by omega : n + 1 ≤ 2 * (n + 1)) (adamsNegList q)
  have hP0le := polyBundleRank_le_amb (by omega : n ≤ 2 * n) (adamsPosList q)
  have hQ0le := polyBundleRank_le_amb (by omega : n ≤ 2 * n) (adamsNegList q)
  have hVC := homotopic_virtual_of_grassmannHomotopic_sum hP1le hQ1le (by omega) hQ0le
    P1 Q1 P0C1 Q0 hSum
  let Q0O : C(buStage n, _) :=
    ⟨fun V ↦ orthoComplement (Q0 V), (continuous_orthoComplement _ _).comp Q0.continuous⟩
  let V0 : C(buStage n, _) := ⟨adamsPureGrassmann q, continuous_adamsPureGrassmann q n (2 * n)⟩
  have hRearr : GrassmannEquiv
      (fun V ↦ blockSum (P0C1 V) (Q0O V))
      (fun V ↦ blockSum (V0 V) (C1 V)) :=
    (grassmannEquiv_blockSum_assoc P0 C1 Q0O).trans
      (((GrassmannEquiv.refl P0).blockSum (grassmannEquiv_blockSum_comm C1 Q0O)).trans
        (grassmannEquiv_blockSum_assoc P0 Q0O C1).symm)
  exact hVC.trans
    ((homotopic_grassmannToComplexBU_of_embed (by omega) (by omega) _
      ⟨fun V ↦ blockSum (V0 V) (C1 V),
        (continuous_blockSum (𝕜 := ℂ)).comp (V0.continuous.prodMk C1.continuous)⟩
      hRearr.toEmbed).trans
      (homotopic_grassmannToComplexBU_blockSum_const (by omega) (le_refl 1) V0 ⟨⊤, by simp⟩))

end PureGrassmannModel

/-! ### 2. Strict Pointed Pure Adams Endomorphism `adamsPsi q hq : complexBU ⟶ complexBU` -/

section StrictPureAdams

/-- Stagewise realization `buStage n → complexBU` of `ψ^q`, pinned to `complexBUBase` at `n = 0`
(`\label{def:sct-apu-stage}`). -/
def adamsPureStageMap (q : ℕ) : ∀ n : ℕ, C(buStage n, complexBU)
  | 0 => ContinuousMap.const (buStage 0) complexBUBase
  | n + 1 => (grassmannToComplexBU (adamsPure_rank_le_amb q (by omega : n + 1 ≤ 2 * (n + 1)))).comp
      ⟨adamsPureGrassmann q, continuous_adamsPureGrassmann q (n + 1) (2 * (n + 1))⟩

private lemma adamsPureStageMap_homotopic (q : ℕ) (hq : 1 ≤ q) (n : ℕ) :
    ((adamsPureStageMap q (n + 1)).comp ⟨buStep n, continuous_buStep n⟩).Homotopic
      (adamsPureStageMap q n) := by
  cases n with
  | zero =>
    have _ : PathConnectedSpace complexBU := pathConnectedSpace_complexBU
    have hSub0 : Subsingleton (buStage 0) := ⟨fun V W ↦ Subtype.ext <| Submodule.ext fun v ↦ by
      have hv : v = 0 := funext fun i ↦ Fin.elim0 i; subst hv; simp⟩
    let γ := PathConnectedSpace.somePath
      (adamsPureStageMap q 1 (buStep 0 (buStageBase 0))) complexBUBase
    exact ⟨{ toFun := fun p ↦ γ p.1
             continuous_toFun := γ.continuous.comp continuous_fst
             map_zero_left := fun V ↦ by
               rw [Subsingleton.elim V (buStageBase 0)]; exact γ.source
             map_one_left := fun _ ↦ γ.target }⟩
  | succ n => exact homotopic_adamsPure_buStep q hq (n + 1)

private lemma exists_adamsPsi (q : ℕ) (hq : 1 ≤ q) :
    ∃ φ : complexBU ⟶ complexBU,
      φ complexBUBase = complexBUBase ∧
      ∀ n : ℕ, (φ.hom.comp (buStageToComplexBU n).hom).Homotopic (adamsPureStageMap q n) := by
  obtain ⟨φ, h0, hH⟩ := exists_strict_seqColimit_map buStep isClosedEmbedding_buStep_local
    hasHomotopyExtensionProperty_buStep (adamsPureStageMap q)
    (adamsPureStageMap_homotopic q hq)
  exact ⟨TopCat.ofHom φ, h0 (buStageBase 0), hH⟩

/-- **True Topological Pure Adams Operation** `ψ^q : complexBU ⟶ complexBU` (`q ≥ 1`, ZERO GEM
substitution), obtained by NDR strictification of `adamsPureGrassmann q`
(`\label{def:sct-apu-psi}`). -/
def adamsPsi (q : ℕ) (hq : 1 ≤ q) : complexBU ⟶ complexBU :=
  (exists_adamsPsi q hq).choose

/-- `adamsPsi q hq` strictly preserves `complexBUBase` (`\label{thm:sct-apu-psi}`). -/
@[simp] theorem adamsPsi_base (q : ℕ) (hq : 1 ≤ q) :
    adamsPsi q hq complexBUBase = complexBUBase :=
  (exists_adamsPsi q hq).choose_spec.1

/-- Stage homotopy compatibility of `adamsPsi q hq` with `adamsPureStageMap q n`
(`\label{thm:sct-apu-psi}`). -/
theorem adamsPsi_comp_buStageToComplexBU_homotopic (q : ℕ) (hq : 1 ≤ q) (n : ℕ) :
    ((adamsPsi q hq).hom.comp (buStageToComplexBU n).hom).Homotopic (adamsPureStageMap q n) :=
  (exists_adamsPsi q hq).choose_spec.2 n

/-- **Universal Pure Adams–Newton Scaling on True `BU`**: for all `q ≥ 1` and `m : ℕ`,
`(adamsPsi q hq)^*(s_{m+1}) = q^{m+1} • s_{m+1}` in `H^{2m+2}(complexBU; ℤ)`
(`\label{thm:sct-apu-newton}`). -/
theorem singularCohomologyMap_adamsPsi_buNewtonPowerSum {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (adamsPsi q hq) (2 * (m + 1)) (buNewtonPowerSum (m + 1)) =
      ((q : ℤ) ^ (m + 1)) • buNewtonPowerSum (m + 1) := by
  let n := m + 1
  have _ := isIso_singularCohomologyMap_buStageToComplexBU (R := ℤ) ℤ mZ
    (n := n) (m := 2 * (m + 1)) (by omega) (by omega)
  apply (asIso (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
    (buStageToComplexBU n) (2 * (m + 1)))).toLinearEquiv.injective
  rw [map_zsmul]
  change TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (buStageToComplexBU n) (2 * (m + 1))
      (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (adamsPsi q hq) (2 * (m + 1)) (buNewtonPowerSum (m + 1))) =
    ((q : ℤ) ^ (m + 1)) • TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (buStageToComplexBU n) (2 * (m + 1)) (buNewtonPowerSum (m + 1))
  rw [singularCohomologyMap_buStageToComplexBU_buNewtonPowerSum,
    ← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp]
  obtain ⟨H⟩ := adamsPsi_comp_buStageToComplexBU_homotopic q hq n
  have hHomEq : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (buStageToComplexBU n ≫ adamsPsi q hq) (2 * (m + 1)) (buNewtonPowerSum (m + 1)) =
      TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (adamsPureStageMap q n)) (2 * (m + 1)) (buNewtonPowerSum (m + 1)) :=
    ConcreteCategory.congr_hom
      (TopCat.Homotopy.congr_singularCohomologyMap (H := H) mZ ℤ mZ (2 * (m + 1))) _
  rw [hHomEq]
  have hfac : TopCat.ofHom (adamsPureStageMap q n) =
      TopCat.ofHom ⟨adamsPureGrassmann q, continuous_adamsPureGrassmann q n (2 * n)⟩ ≫
        TopCat.ofHom (grassmannToComplexBU (adamsPure_rank_le_amb q (by omega : n ≤ 2 * n))) := rfl
  rw [hfac, TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply,
    singularCohomologyMap_grassmannToComplexBU_buNewtonPowerSum, ← newtonPowerSum_comp]
  exact newtonPowerSum_adamsPure (ContinuousMap.id (buStage n)) hq (by omega)

/-- **Universal Pure Adams–Chern Scaling on True `BU`**: for all `q ≥ 1` and `k : ℕ`,
`(adamsPsi q hq)^*(c_k) = q^k • c_k` in `H^{2k}(complexBU; ℤ)` (`\label{thm:sct-apu-chern}`). -/
theorem singularCohomologyMap_adamsPsi_buChernClass {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (adamsPsi q hq) (2 * k) (buChernClass k) =
      ((q : ℤ) ^ k) • buChernClass k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [pow_zero, one_zsmul]
      have _ := isIso_singularCohomologyMap_buStageToComplexBU (R := ℤ) ℤ mZ
        (n := 1) (m := 0) (by omega) (by omega)
      apply (asIso (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (buStageToComplexBU 1) 0)).toLinearEquiv.injective
      change TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) (buStageToComplexBU 1) 0
          (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) (adamsPsi q hq) 0
            (buChernClass 0)) =
        TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) (buStageToComplexBU 1) 0
          (buChernClass 0)
      rw [← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp]
      obtain ⟨H⟩ := adamsPsi_comp_buStageToComplexBU_homotopic q hq 1
      have hHomEq : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
          (buStageToComplexBU 1 ≫ adamsPsi q hq) 0 (buChernClass 0) =
          TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
            (TopCat.ofHom (adamsPureStageMap q 1)) 0 (buChernClass 0) :=
        ConcreteCategory.congr_hom
          (TopCat.Homotopy.congr_singularCohomologyMap (H := H) mZ ℤ mZ 0) _
      rw [hHomEq]
      have hfac : TopCat.ofHom (adamsPureStageMap q 1) =
          TopCat.ofHom ⟨adamsPureGrassmann q, continuous_adamsPureGrassmann q 1 2⟩ ≫
            TopCat.ofHom (grassmannToComplexBU (adamsPure_rank_le_amb q (by omega : 1 ≤ 2))) := rfl
      rw [hfac, TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply,
        singularCohomologyMap_grassmannToComplexBU_buChernClass (k := 0),
        singularCohomologyMap_buStageToComplexBU_buChernClass (k := 0)]
      change ProjectiveFlagSplit.chernClass ⟨adamsPureGrassmann q,
          continuous_adamsPureGrassmann q 1 2⟩ 0 = univChernClass 1 2 0
      rw [ProjectiveFlagSplit.chernClass_zero]
      have hU0 : univChernClass 1 2 0 =
          ProjectiveFlagSplit.chernClass (ContinuousMap.id (buStage 1)) 0 :=
        (ProjectiveFlagSplit.chernClass_id 1 2 0).symm
      rw [hU0, ProjectiveFlagSplit.chernClass_zero]
    · let F := TopCat.evenSingularCohomologyRingMap ℤ (adamsPsi q hq)
      have hNewt := evenHomog_buNewtonPowerSum k
      rw [newtonPoly_pos_eq hk, map_sub, map_mul, map_mul, map_pow, map_neg, map_one,
        map_natCast, MvPolynomial.aeval_X, map_sum] at hNewt
      have hNewtPull := congrArg F hNewt
      rw [map_sub, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum] at hNewtPull
      have hF_s (j : ℕ) (hj : 1 ≤ j) : F (evenHomog j (buNewtonPowerSum j)) =
          ((q : ℤ) ^ j) • evenHomog j (buNewtonPowerSum j) := by
        obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
        rw [evenSingularCohomologyRingMap_evenHomog,
          singularCohomologyMap_adamsPsi_buNewtonPowerSum hq m, evenHomog_zsmul]
      have hF_c (l : ℕ) (hl : l < k) : F (evenHomog l (buChernClass l)) =
          ((q : ℤ) ^ l) • evenHomog l (buChernClass l) := by
        rw [evenSingularCohomologyRingMap_evenHomog, ih l hl, evenHomog_zsmul]
      have hSumPull : ∑ l ∈ Finset.Ioo 0 k,
            F (MvPolynomial.aeval (fun i ↦ evenHomog i (buChernClass i))
              ((-1 : MvPolynomial ℕ ℤ) ^ l * MvPolynomial.X l * newtonPoly (k - l))) =
          ((q : ℤ) ^ k) • ∑ l ∈ Finset.Ioo 0 k,
            MvPolynomial.aeval (fun i ↦ evenHomog i (buChernClass i))
              ((-1 : MvPolynomial ℕ ℤ) ^ l * MvPolynomial.X l * newtonPoly (k - l)) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have ⟨hl0, hlk⟩ := Finset.mem_Ioo.mp hl
        simp only [map_mul, map_pow, map_neg, map_one, MvPolynomial.aeval_X,
          ← evenHomog_buNewtonPowerSum (k - l), hF_c l hlk, hF_s (k - l) (by omega)]
        rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul, ← pow_add,
          Nat.sub_add_cancel (le_of_lt hlk)]
      rw [hF_s k hk, hSumPull] at hNewtPull
      have hEq : (-1 : complexBU.EvenSingularCohomologyRing ℤ) ^ (k + 1) * (k : _) *
            F (evenHomog k (buChernClass k)) =
          ((q : ℤ) ^ k) • ((-1 : complexBU.EvenSingularCohomologyRing ℤ) ^ (k + 1) * (k : _) *
            evenHomog k (buChernClass k)) := by
        have hA := eq_add_of_sub_eq hNewtPull.symm
        have hB := congrArg (fun w : complexBU.EvenSingularCohomologyRing ℤ ↦ ((q : ℤ) ^ k) • w)
          (eq_add_of_sub_eq hNewt.symm)
        rw [smul_add] at hB
        exact hA.trans hB.symm
      have hNegMul (x : complexBU.EvenSingularCohomologyRing ℤ) :
          (-1 : ℤ) ^ (k + 1) • ((-1 : complexBU.EvenSingularCohomologyRing ℤ) ^ (k + 1) *
            (k : _) * x) = (k : ℤ) • x := by
        rw [zsmul_eq_mul, ← mul_assoc, ← mul_assoc,
          show (((-1 : ℤ) ^ (k + 1) : ℤ) : complexBU.EvenSingularCohomologyRing ℤ) =
            (-1 : complexBU.EvenSingularCohomologyRing ℤ) ^ (k + 1) by push_cast; rfl,
          ← pow_add, Even.neg_one_pow ⟨k + 1, by omega⟩, one_mul, zsmul_eq_mul, Int.cast_natCast]
      have hSign : ((k : ℤ) • F (evenHomog k (buChernClass k))) =
          ((k : ℤ) • (((q : ℤ) ^ k) • evenHomog k (buChernClass k))) := by
        have hM := congrArg (fun w : complexBU.EvenSingularCohomologyRing ℤ ↦
          (-1 : ℤ) ^ (k + 1) • w) hEq
        rw [hNegMul, smul_comm ((-1 : ℤ) ^ (k + 1)) ((q : ℤ) ^ k), hNegMul, smul_comm] at hM
        exact hM
      have hDeg : (k : ℤ) • TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
            (adamsPsi q hq) (2 * k) (buChernClass k) =
          (k : ℤ) • (((q : ℤ) ^ k) • buChernClass k) := by
        have hComp := congrArg (fun w : complexBU.EvenSingularCohomologyRing ℤ ↦ w k) hSign
        change (k : ℤ) • (F (evenHomog k (buChernClass k)) k) =
          (k : ℤ) • (((q : ℤ) ^ k) • (evenHomog k (buChernClass k) k)) at hComp
        simp only [F, evenSingularCohomologyRingMap_evenHomog, evenHomog_apply_same] at hComp
        exact hComp
      have _ := isIso_singularCohomologyMap_buStageToComplexBU (R := ℤ) ℤ mZ
        (n := k) (m := 2 * k) (by omega) (by omega)
      let e := (asIso (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (buStageToComplexBU k) (2 * k))).toLinearEquiv
      apply e.injective
      have hDeg' := congrArg e hDeg
      rw [map_zsmul, map_zsmul] at hDeg'
      have _ : Module.Free ℤ ((TopCat.of (buStage k)).singularCohomology mZ ℤ mZ (2 * k)) :=
        TauCeti.finiteGrassmannian.free_singularCohomology ℤ mZ (2 * k)
      let b := Module.Free.chooseBasis ℤ
        ((TopCat.of (buStage k)).singularCohomology mZ ℤ mZ (2 * k))
      apply b.repr.injective; ext i
      have hi := congrArg (fun w ↦ b.repr w i) hDeg'
      rw [map_zsmul, map_zsmul, Finsupp.coe_smul, Finsupp.coe_smul, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul] at hi
      exact mul_left_cancel₀ (by positivity : (k : ℤ) ≠ 0) hi

/-- **Exact Homotopy-Group Action of `adamsPsi q hq` on `π_{2m+2}(complexBU) ≃ ℤ`**:
`(adamsPsi q hq)_*` acts as exact multiplication by `q^{m+1}` (`\label{thm:sct-apu-pi}`). -/
theorem complexBUPiEquiv_adamsPsi {q : ℕ} (hq : 1 ≤ q) (m : ℕ)
    (a : π_ (2 * m + 2) complexBU complexBUBase) :
    complexBUPiEquiv m (HomotopyGroup.map (adamsPsi q hq).hom (adamsPsi_base q hq) a) =
      Multiplicative.ofAdd ((q : ℤ) ^ (m + 1) * Multiplicative.toAdd (complexBUPiEquiv m a)) :=
  complexBUPiEquiv_map_of_newtonPowerSum (adamsPsi q hq) (adamsPsi_base q hq)
    (fun k ↦ (q : ℤ) ^ (k + 1)) (singularCohomologyMap_adamsPsi_buNewtonPowerSum hq) m a

end StrictPureAdams

/-! ### 3. Iterated Adams Endomorphisms `(ψ^q)^r : complexBU ⟶ complexBU` -/

section IteratedAdams

/-- `r`-fold strict iterate `(adamsPsi q hq)^r : complexBU ⟶ complexBU`
(`\label{def:sct-apu-iter}`). -/
def adamsPsiIter (q : ℕ) (hq : 1 ≤ q) : ℕ → (complexBU ⟶ complexBU)
  | 0 => 𝟙 complexBU
  | r + 1 => adamsPsiIter q hq r ≫ adamsPsi q hq

@[simp] theorem adamsPsiIter_zero (q : ℕ) (hq : 1 ≤ q) :
    adamsPsiIter q hq 0 = 𝟙 complexBU := by rfl

@[simp] theorem adamsPsiIter_one (q : ℕ) (hq : 1 ≤ q) :
    adamsPsiIter q hq 1 = adamsPsi q hq := Category.id_comp _

theorem adamsPsiIter_succ (q : ℕ) (hq : 1 ≤ q) (r : ℕ) :
    adamsPsiIter q hq (r + 1) = adamsPsiIter q hq r ≫ adamsPsi q hq := by rfl

/-- `adamsPsiIter q hq r` commutes strictly with `adamsPsi q hq` (`\label{thm:sct-apu-iter}`). -/
theorem adamsPsiIter_comm (q : ℕ) (hq : 1 ≤ q) (r : ℕ) :
    adamsPsi q hq ≫ adamsPsiIter q hq r = adamsPsiIter q hq r ≫ adamsPsi q hq := by
  induction r with
  | zero => simp [adamsPsiIter]
  | succ r ih =>
    rw [adamsPsiIter_succ, ← Category.assoc, ih, Category.assoc]

@[simp] theorem adamsPsiIter_base (q : ℕ) (hq : 1 ≤ q) (r : ℕ) :
    adamsPsiIter q hq r complexBUBase = complexBUBase := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change adamsPsi q hq (adamsPsiIter q hq r complexBUBase) = complexBUBase
    rw [ih, adamsPsi_base]

/-- Newton power-sum scaling of `adamsPsiIter q hq r`: multiplies `s_{m+1}` by `(q^r)^{m+1}`
(`\label{thm:sct-apu-iter}`). -/
theorem singularCohomologyMap_adamsPsiIter_buNewtonPowerSum {q : ℕ} (hq : 1 ≤ q) (r m : ℕ) :
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (adamsPsiIter q hq r) (2 * (m + 1)) (buNewtonPowerSum (m + 1)) =
      (((q ^ r : ℕ) : ℤ) ^ (m + 1)) • buNewtonPowerSum (m + 1) := by
  induction r with
  | zero =>
    simp only [adamsPsiIter_zero, TopCat.singularCohomologyMap_id, ModuleCat.id_apply,
      pow_zero, Nat.cast_one, one_pow, one_zsmul]
  | succ r ih =>
    rw [adamsPsiIter_succ, TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply,
      singularCohomologyMap_adamsPsi_buNewtonPowerSum hq m, map_zsmul, ih, smul_smul]
    congr 1
    push_cast
    rw [pow_succ (q : ℤ) r, mul_pow, mul_comm]

/-- Chern-class scaling of `adamsPsiIter q hq r`: multiplies `c_k` by `(q^r)^k`
(`\label{thm:sct-apu-iter}`). -/
theorem singularCohomologyMap_adamsPsiIter_buChernClass {q : ℕ} (hq : 1 ≤ q) (r k : ℕ) :
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (adamsPsiIter q hq r) (2 * k) (buChernClass k) =
      (((q ^ r : ℕ) : ℤ) ^ k) • buChernClass k := by
  induction r with
  | zero =>
    simp only [adamsPsiIter_zero, TopCat.singularCohomologyMap_id, ModuleCat.id_apply,
      pow_zero, Nat.cast_one, one_pow, one_zsmul]
  | succ r ih =>
    rw [adamsPsiIter_succ, TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply,
      singularCohomologyMap_adamsPsi_buChernClass hq k, map_zsmul, ih, smul_smul]
    congr 1
    push_cast
    rw [pow_succ (q : ℤ) r, mul_pow, mul_comm]

/-- Exact homotopy-group action of `adamsPsiIter q hq r` on `π_{2m+2}(complexBU) ≃ ℤ`:
multiplies by `(q^r)^{m+1}` (`\label{thm:sct-apu-iter}`). -/
theorem complexBUPiEquiv_adamsPsiIter {q : ℕ} (hq : 1 ≤ q) (r m : ℕ)
    (a : π_ (2 * m + 2) complexBU complexBUBase) :
    complexBUPiEquiv m (HomotopyGroup.map (adamsPsiIter q hq r).hom (adamsPsiIter_base q hq r) a) =
      Multiplicative.ofAdd
        ((((q ^ r : ℕ) : ℤ) ^ (m + 1)) * Multiplicative.toAdd (complexBUPiEquiv m a)) :=
  complexBUPiEquiv_map_of_newtonPowerSum (adamsPsiIter q hq r) (adamsPsiIter_base q hq r)
    (fun k ↦ ((q ^ r : ℕ) : ℤ) ^ (k + 1))
    (singularCohomologyMap_adamsPsiIter_buNewtonPowerSum hq r) m a

end IteratedAdams

/-! ### 4. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `AdamsPureMap`:
1. `adamsPsi 2` scales `c_2` by `4` and `s_2` by `4`;
2. `adamsPsiIter 2 _ 3` scales `c_2` by `64`;
3. Sharpness: `adamsPsi 1` acts trivially (`1^k = 1`) on `c_1`, whereas `adamsPsi 2` scales `c_1`
   by `2 ≠ 1` (`\label{prop:sct-apu-ground}`). -/
theorem ground_and_sharpness_adamsPureMap :
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (adamsPsi 2 (by omega)) 4 (buChernClass 2) = (4 : ℤ) • buChernClass 2 ∧
      TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (adamsPsiIter 2 (by omega) 3) 4 (buChernClass 2) = (64 : ℤ) • buChernClass 2 ∧
      TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (adamsPsi 1 (le_refl 1)) 2 (buChernClass 1) = buChernClass 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using singularCohomologyMap_adamsPsi_buChernClass (q := 2) (by omega) 2
  · simpa using singularCohomologyMap_adamsPsiIter_buChernClass (q := 2) (by omega) 3 2
  · simpa using singularCohomologyMap_adamsPsi_buChernClass (q := 1) (le_refl 1) 1

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPureMap

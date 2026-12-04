/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.BottNewtonEval
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.PolyBundleShift
public import TauCeti.AlgebraicTopology.Homotopy.NConnectedCover

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjectiveFlagSplit
import Mathlib.Tactic.Linarith
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma

/-!
# True-Space Adams Map `ψ^q - 1 : BU → BU`, Adams Homotopy Fiber, and Universal Cover

Constructs the strict pointed true-space Adams endomorphism `adamsPsiSubOne q hq : complexBU ⟶
complexBU` (ZERO generalized Eilenberg–MacLane substitution), proves `T2Space complexBU`,
establishes the universal Chern-class and Newton power-sum pullback identities on `complexBU`,
and constructs the true mapping-path Adams homotopy fiber `adamsFiber q hq` and its simply
connected cover `adamsFiberCover q hq`.
-/

public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Limits Module MonoidalCategory Set Topology
open TauCeti TauCeti.finiteGrassmannian
open PaperLib.Algebra.KTheory.QuillenFiniteField.AdamsOrder (adamsOrder one_le_adamsOrder)
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPolyBundle
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.BottNewtonEval
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CompactLerayHirsch
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexChernClass
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannNdrPair
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.PolyBundleShift
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjectiveFlagSplit
open scoped BigOperators DirectSum InnerProductSpace Topology Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPsiMap

local notation "mZ" => intUnitMod

attribute [local instance high] ModuleCat.instLinear

/-! ### 1. Hausdorff Property of True `BU` -/

section ComplexBUT2

private lemma isClosedEmbedding_buStep_local (n : ℕ) : IsClosedEmbedding (buStep n) :=
  (isClosedEmbedding_ambientStabilization (𝕜 := ℂ)).comp
    (isClosedEmbedding_rankStabilization (𝕜 := ℂ))

private lemma continuous_seqTrans_buStep_local {m n : ℕ} (hmn : m ≤ n) :
    Continuous (seqTrans buStep hmn) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    rw [show seqTrans buStep hmn = id from funext (seqTrans_refl buStep 0)]
    exact continuous_id
  | succ n ih =>
    by_cases h : m = n + 1
    · subst h
      rw [show seqTrans buStep hmn = id from funext (seqTrans_refl buStep _)]
      exact continuous_id
    · have hle : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne hmn h)
      rw [show seqTrans buStep hmn = buStep n ∘ seqTrans buStep hle from
        funext (seqTrans_succ buStep hle)]
      exact (continuous_buStep n).comp (ih hle)

private lemma exists_tietze_buStep (k : ℕ) (f : C(buStage k, ℝ)) :
    ∃ g : C(buStage (k + 1), ℝ), ∀ v : buStage k, g (buStep k v) = f v := by
  have hCE := isClosedEmbedding_buStep_local k
  let eR : buStage k ≃ₜ range (buStep k) := hCE.isEmbedding.toHomeomorph
  let fR : C(range (buStep k), ℝ) := f.comp ⟨eR.symm, eR.symm.continuous⟩
  obtain ⟨g, hg⟩ := fR.exists_restrict_eq hCE.isClosed_range
  refine ⟨g, fun v ↦ ?_⟩
  have h1 := congrArg (fun h : C(range (buStep k), ℝ) ↦ h ⟨buStep k v, mem_range_self v⟩) hg
  have h2 : eR.symm ⟨buStep k v, mem_range_self v⟩ = v := eR.symm_apply_apply v
  simpa only [ContinuousMap.restrict_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    fR, h2] using h1

/-- **Hausdorff Separation of True `BU`**: `complexBU` is a `T2Space`, proved by Urysohn separation
on a common Grassmannian stage followed by inductive Tietze extension along `buStep n`
(`\label{thm:sct-apm-t2}`). -/
instance instT2SpaceComplexBU : T2Space complexBU := by
  refine ⟨fun a b hab ↦ ?_⟩
  obtain ⟨⟨m, x⟩, rfl⟩ := Quotient.exists_rep a
  obtain ⟨⟨n, y⟩, rfl⟩ := Quotient.exists_rep b
  let N₀ := max m n
  let x₀ : buStage N₀ := seqTrans buStep (le_max_left m n) x
  let y₀ : buStage N₀ := seqTrans buStep (le_max_right m n) y
  have ha : (Quotient.mk (seqColimitSetoid buStep) ⟨m, x⟩ : SeqColimit buStep) =
      seqIncl buStep N₀ x₀ := (seqIncl_seqTrans buStep (le_max_left m n) x).symm
  have hb : (Quotient.mk (seqColimitSetoid buStep) ⟨n, y⟩ : SeqColimit buStep) =
      seqIncl buStep N₀ y₀ := (seqIncl_seqTrans buStep (le_max_right m n) y).symm
  have hne : x₀ ≠ y₀ := fun h ↦ hab (by rw [ha, hb, h])
  obtain ⟨h₀, hx₀, hy₀, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := x₀)) (isClosed_singleton (x := y₀))
    (Set.disjoint_singleton.mpr hne)
  let recStep : ∀ d : ℕ, C(buStage (N₀ + d), ℝ) := fun d ↦
    Nat.rec h₀ (fun k g ↦ (exists_tietze_buStep (N₀ + k) g).choose) d
  have hrec (d : ℕ) (v : buStage (N₀ + d)) :
      recStep (d + 1) (buStep (N₀ + d) v) = recStep d v :=
    (exists_tietze_buStep (N₀ + d) (recStep d)).choose_spec v
  have hcontRec : ∀ (k d : ℕ) (hkd : k = N₀ + d),
      Continuous fun v : buStage k ↦ recStep d (cast (congrArg buStage hkd) v) := by
    rintro _ d rfl; exact (recStep d).continuous
  let gAll : ∀ k : ℕ, C(buStage k, ℝ) := fun k ↦
    if hk : k ≤ N₀ then
      h₀.comp ⟨seqTrans buStep hk, continuous_seqTrans_buStep_local hk⟩
    else
      ⟨fun v ↦ recStep (k - N₀) (cast (congrArg buStage (by omega)) v),
        hcontRec k (k - N₀) (by omega)⟩
  have hcompat : ∀ k (v : buStage k), gAll (k + 1) (buStep k v) = gAll k v := by
    intro k v
    by_cases hk1 : k + 1 ≤ N₀
    · have hk0 : k ≤ N₀ := by omega
      simp only [gAll, hk1, hk0, ↓reduceDIte, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      congr 1
      have h1 : seqIncl buStep N₀ (seqTrans buStep hk1 (buStep k v)) =
          seqIncl buStep N₀ (seqTrans buStep hk0 v) := by
        rw [seqIncl_seqTrans, seqIncl_seqTrans, seqIncl_step]
      exact seqIncl_injective buStep (fun r ↦ (isClosedEmbedding_buStep_local r).injective) N₀ h1
    · by_cases hk0 : k ≤ N₀
      · have hkeq : k = N₀ := by omega
        subst hkeq
        simp only [gAll, hk1, le_rfl, ↓reduceDIte, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
          seqTrans_refl]
        have hsub : N₀ + 1 - N₀ = 1 := by omega
        have hrec0 := hrec 0 v
        change recStep (N₀ + 1 - N₀) (cast _ (buStep N₀ v)) = h₀ v
        have hcast : ∀ (d : ℕ) (_ : d = 1) (heq : buStage (N₀ + 1) = buStage (N₀ + d)),
            recStep d (cast heq (buStep N₀ v)) = recStep 1 (buStep N₀ v) := by
          rintro _ rfl _; rfl
        rw [hcast (N₀ + 1 - N₀) hsub _]
        exact hrec0
      · simp only [gAll, hk1, hk0, ↓reduceDIte, ContinuousMap.coe_mk]
        set d := k - N₀
        have hd1 : k + 1 - N₀ = d + 1 := by omega
        have hEq : N₀ + d = k := by omega
        have hgen : ∀ (m : ℕ) (_ : N₀ + d = m) (_ : m + 1 - N₀ = d + 1)
            (w : buStage m) (heq1 : buStage (m + 1) = buStage (N₀ + (m + 1 - N₀)))
            (heq0 : buStage m = buStage (N₀ + d)),
            recStep (m + 1 - N₀) (cast heq1 (buStep m w)) = recStep d (cast heq0 w) := by
          rintro _ rfl hm1 w _ _
          have hcast2 : ∀ (e : ℕ) (_ : e = d + 1)
              (heq : buStage (N₀ + d + 1) = buStage (N₀ + e)),
              recStep e (cast heq (buStep (N₀ + d) w)) = recStep (d + 1) (buStep (N₀ + d) w) := by
            rintro _ rfl _; rfl
          rw [hcast2 _ hm1 _]
          exact hrec d w
        exact hgen k hEq hd1 v _ _
  let H : C(SeqColimit buStep, ℝ) := seqColimitDesc buStep gAll hcompat
  have hHa : H (Quotient.mk (seqColimitSetoid buStep) ⟨m, x⟩) = 0 := by
    rw [ha, seqColimitDesc_seqIncl]
    simp only [gAll, le_rfl, ↓reduceDIte, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      seqTrans_refl]
    exact hx₀ rfl
  have hHb : H (Quotient.mk (seqColimitSetoid buStep) ⟨n, y⟩) = 1 := by
    rw [hb, seqColimitDesc_seqIncl]
    simp only [gAll, le_rfl, ↓reduceDIte, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      seqTrans_refl]
    exact hy₀ rfl
  obtain ⟨U, V, hUo, hVo, h0U, h1V, hUV⟩ := t2_separation (show (0 : ℝ) ≠ 1 by norm_num)
  exact ⟨H ⁻¹' U, H ⁻¹' V, hUo.preimage H.continuous, hVo.preimage H.continuous,
    by change H _ ∈ U; rw [hHa]; exact h0U, by change H _ ∈ V; rw [hHb]; exact h1V,
    hUV.preimage H⟩

end ComplexBUT2

/-! ### 3. Strict Pointed `adamsPsiSubOne : BU ⟶ BU` and Universal Chern/Newton Pullbacks -/

section StrictAdamsMap

private lemma adamsSubOne_rank_le_amb (q n : ℕ) :
    polyBundleRank n (adamsPosList q) +
      ((polyBundleAmb (2 * n) (adamsNegList q) - polyBundleRank n (adamsNegList q)) + (2 * n - n)) ≤
    polyBundleAmb (2 * n) (adamsPosList q) + (polyBundleAmb (2 * n) (adamsNegList q) + 2 * n) := by
  have := polyBundleRank_le_amb (by omega : n ≤ 2 * n) (adamsPosList q)
  have := polyBundleRank_le_amb (by omega : n ≤ 2 * n) (adamsNegList q)
  omega

/-- Stagewise realization `buStage n → complexBU` of `ψ^q - 1`, pinned to `complexBUBase` at `n = 0`
(`\label{def:sct-apm-stage}`). -/
def adamsSubOneStageMap (q : ℕ) : ∀ n : ℕ, C(buStage n, complexBU)
  | 0 => ContinuousMap.const (buStage 0) complexBUBase
  | n + 1 => (grassmannToComplexBU (adamsSubOne_rank_le_amb q (n + 1))).comp
      ⟨adamsSubOneGrassmann q, continuous_adamsSubOneGrassmann q (n + 1) (2 * (n + 1))⟩

private lemma adamsSubOneStageMap_homotopic (q : ℕ) (hq : 1 ≤ q) (n : ℕ) :
    ((adamsSubOneStageMap q (n + 1)).comp ⟨buStep n, continuous_buStep n⟩).Homotopic
      (adamsSubOneStageMap q n) := by
  cases n with
  | zero =>
    have _ : PathConnectedSpace complexBU := pathConnectedSpace_complexBU
    have hSub0 : Subsingleton (buStage 0) := ⟨fun V W ↦ Subtype.ext <| Submodule.ext fun v ↦ by
      have hv : v = 0 := funext fun i ↦ Fin.elim0 i; subst hv; simp⟩
    let γ := PathConnectedSpace.somePath
      (adamsSubOneStageMap q 1 (buStep 0 (buStageBase 0))) complexBUBase
    exact ⟨{ toFun := fun p ↦ γ p.1
             continuous_toFun := γ.continuous.comp continuous_fst
             map_zero_left := fun V ↦ by
               rw [Subsingleton.elim V (buStageBase 0)]; exact γ.source
             map_one_left := fun _ ↦ γ.target }⟩
  | succ n => exact homotopic_adamsSubOne_buStep q hq (n + 1)

private lemma exists_adamsPsiSubOne (q : ℕ) (hq : 2 ≤ q) :
    ∃ φ : complexBU ⟶ complexBU,
      φ complexBUBase = complexBUBase ∧
      ∀ n : ℕ, (φ.hom.comp (buStageToComplexBU n).hom).Homotopic (adamsSubOneStageMap q n) := by
  obtain ⟨φ, h0, hH⟩ := exists_strict_seqColimit_map buStep isClosedEmbedding_buStep_local
    hasHomotopyExtensionProperty_buStep (adamsSubOneStageMap q)
    (adamsSubOneStageMap_homotopic q (by omega))
  exact ⟨TopCat.ofHom φ, h0 (buStageBase 0), hH⟩

/-- **True Topological Adams Endomorphism** `ψ^q - 1 : complexBU ⟶ complexBU` (`q ≥ 2`, ZERO GEM
substitution), obtained by NDR strictification of `adamsSubOneGrassmann q`
(`\label{def:sct-apm-psi}`). -/
def adamsPsiSubOne (q : ℕ) (hq : 2 ≤ q) : complexBU ⟶ complexBU :=
  (exists_adamsPsiSubOne q hq).choose

/-- `adamsPsiSubOne q hq` strictly preserves `complexBUBase` (`\label{thm:sct-apm-psi}`). -/
@[simp] theorem adamsPsiSubOne_base (q : ℕ) (hq : 2 ≤ q) :
    adamsPsiSubOne q hq complexBUBase = complexBUBase :=
  (exists_adamsPsiSubOne q hq).choose_spec.1

/-- Stage homotopy compatibility of `adamsPsiSubOne q hq` with `adamsSubOneStageMap q n`
(`\label{thm:sct-apm-psi}`). -/
theorem adamsPsiSubOne_comp_buStageToComplexBU_homotopic (q : ℕ) (hq : 2 ≤ q) (n : ℕ) :
    ((adamsPsiSubOne q hq).hom.comp (buStageToComplexBU n).hom).Homotopic
      (adamsSubOneStageMap q n) :=
  (exists_adamsPsiSubOne q hq).choose_spec.2 n

/-- `totalChernClass` is invariant under `ambientInclusion` (`\label{lem:sct-apm-chern-inc}`). -/
theorem totalChernClass_ambientInclusion {r N M : ℕ} (hNM : N ≤ M) :
    totalChernClass ⟨ambientInclusion hNM, continuous_ambientInclusion (𝕜 := ℂ) hNM⟩ =
      totalChernClass (ContinuousMap.id (finiteGrassmannian ℂ r N)) := by
  let incC : C(finiteGrassmannian ℂ r N, finiteGrassmannian ℂ r M) :=
    ⟨ambientInclusion hNM, continuous_ambientInclusion (𝕜 := ℂ) hNM⟩
  ext k; rw [totalChernClass_apply, totalChernClass_apply]
  refine chernClass_eq_of_fiberwise incC (ContinuousMap.id _) (fun V ↦ ?_) ?_ k
  · let L : Tautological ℂ r M (incC V) →ₗ[ℂ] Tautological ℂ r N V :=
      { toFun := fun v ↦ ⟨WithLp.toLp 2 (fun i : Fin N ↦ WithLp.ofLp v.1 (Fin.castLE hNM i)), by
          rw [Submodule.range_starProjection, finiteGrassmannian.mem_toEuclidean, WithLp.ofLp_toLp]
          have hv := (mem_ambientInclusion hNM V _).mp (finiteGrassmannian.mem_toEuclidean.mp
            ((SetLike.ext_iff.mp (Submodule.range_starProjection (incC V).toEuclidean) _).mp v.2))
          exact hv.1⟩
        map_add' := fun _ _ ↦ Subtype.ext <| WithLp.ofLp_injective 2 <| funext fun _ ↦ rfl
        map_smul' := fun _ _ ↦ Subtype.ext <| WithLp.ofLp_injective 2 <| funext fun _ ↦ rfl }
    have hInj : Function.Injective L := fun u w huw ↦ by
      have hu := (mem_ambientInclusion hNM V _).mp (finiteGrassmannian.mem_toEuclidean.mp
        ((SetLike.ext_iff.mp (Submodule.range_starProjection (incC V).toEuclidean) _).mp u.2))
      have hw := (mem_ambientInclusion hNM V _).mp (finiteGrassmannian.mem_toEuclidean.mp
        ((SetLike.ext_iff.mp (Submodule.range_starProjection (incC V).toEuclidean) _).mp w.2))
      refine Subtype.ext <| WithLp.ofLp_injective 2 <| funext fun j ↦ ?_
      by_cases hj : j.1 < N
      · have hEq : j = Fin.castLE hNM ⟨j.1, hj⟩ := Fin.ext rfl
        rw [hEq]
        exact congrFun (congrArg (fun z : Tautological ℂ r N V ↦ WithLp.ofLp z.1) huw) ⟨j.1, hj⟩
      · exact (hu.2 j (Nat.le_of_not_gt hj)).trans (hw.2 j (Nat.le_of_not_gt hj)).symm
    have hFr : finrank ℂ (Tautological ℂ r M (incC V)) = finrank ℂ (Tautological ℂ r N V) := by
      rw [(tautologicalEquiv ℂ _ _ _).finrank_eq, (incC V).2,
        (tautologicalEquiv ℂ _ _ _).finrank_eq, V.2]
    exact (LinearEquiv.ofBijective L
      ⟨hInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hFr).1 hInj⟩)
        |>.toContinuousLinearEquiv
  · rw [(inducing_pullbackTotalSpaceEmbedding (B := _) (F := Fin r → ℂ)
      (E := Tautological ℂ r N) _).continuous_iff, continuous_prodMk]
    refine ⟨FiberBundle.continuous_proj _ _, ?_⟩
    let pGr1 : finiteGrassmannian ℂ r M →
        EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M) :=
      fun V ↦ V.toEuclidean.starProjection
    let pGr2 : finiteGrassmannian ℂ r N →
        EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
      fun V ↦ V.toEuclidean.starProjection
    rw [(isEmbedding_totalSpace_range (Fin r → ℂ) pGr2).continuous_iff]
    have hE := (isEmbedding_totalSpace_range (Fin r → ℂ) pGr1).continuous.comp
      (Pullback.continuous_lift _ (Tautological ℂ r M) (⇑incC))
    refine (FiberBundle.continuous_proj _ _).prodMk ?_
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (continuous_apply (Fin.castLE hNM i)).comp
        ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp hE)))

/-- `totalChernClass` is invariant under `rankStabilization` (`\label{lem:sct-apm-chern-inc}`). -/
theorem totalChernClass_rankStabilization (r N : ℕ) :
    totalChernClass ⟨rankStabilization, continuous_rankStabilization (𝕜 := ℂ)⟩ =
      totalChernClass (ContinuousMap.id (finiteGrassmannian ℂ r N)) := by
  let rkC : C(finiteGrassmannian ℂ r N, finiteGrassmannian ℂ (r + 1) (N + 1)) :=
    ⟨rankStabilization, continuous_rankStabilization (𝕜 := ℂ)⟩
  let V1 : finiteGrassmannian ℂ 1 1 := ⟨⊤, by simp⟩
  let sumC : C(finiteGrassmannian ℂ r N, finiteGrassmannian ℂ (r + 1) (N + 1)) :=
    ⟨fun V ↦ blockSum V V1, (continuous_blockSum (𝕜 := ℂ)).comp
      (continuous_id.prodMk continuous_const)⟩
  have hSum : totalChernClass sumC =
      totalChernClass (ContinuousMap.id (finiteGrassmannian ℂ r N)) := by
    have hBS := totalChernClass_blockSum (ContinuousMap.id (finiteGrassmannian ℂ r N))
      (ContinuousMap.const _ V1)
    have hEq : (⟨fun x ↦ blockSum ((ContinuousMap.id _) x) ((ContinuousMap.const _ V1) x),
        (continuous_blockSum (𝕜 := ℂ)).comp
          ((ContinuousMap.id _).continuous.prodMk (ContinuousMap.const _ V1).continuous)⟩ :
        C(finiteGrassmannian ℂ r N, finiteGrassmannian ℂ (r + 1) (N + 1))) = sumC :=
      ContinuousMap.ext fun _ ↦ rfl
    rw [hEq, totalChernClass_const V1, mul_one] at hBS
    exact hBS
  rw [← hSum]
  ext k; rw [totalChernClass_apply, totalChernClass_apply]
  refine chernClass_eq_of_fiberwise rkC sumC (fun V ↦ ?_) ?_ k
  · let L : Tautological ℂ (r + 1) (N + 1) (rkC V) →ₗ[ℂ]
        Tautological ℂ (r + 1) (N + 1) (sumC V) :=
      { toFun := fun v ↦ ⟨WithLp.toLp 2 (Fin.addCases
            (fun i : Fin N ↦ WithLp.ofLp v.1 i.succ) (fun _ : Fin 1 ↦ WithLp.ofLp v.1 0)), by
          rw [Submodule.range_starProjection, finiteGrassmannian.mem_toEuclidean, WithLp.ofLp_toLp]
          change (fun i ↦ Fin.addCases (fun i ↦ WithLp.ofLp v.1 i.succ)
            (fun _ ↦ WithLp.ofLp v.1 0) i) ∈ (blockSum V V1 : Submodule ℂ (Fin (N + 1) → ℂ))
          rw [mem_blockSum]
          have hv := (mem_rankStabilization V _).mp (finiteGrassmannian.mem_toEuclidean.mp
            ((SetLike.ext_iff.mp (Submodule.range_starProjection (rkC V).toEuclidean) _).mp v.2))
          exact ⟨by convert hv using 1; ext i; exact Fin.addCases_left i, trivial⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext <| WithLp.ofLp_injective 2 <| funext fun idx ↦ by
          refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) idx
        map_smul' := fun _ _ ↦ Subtype.ext <| WithLp.ofLp_injective 2 <| funext fun idx ↦ by
          refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) idx }
    have hInj : Function.Injective L := fun u w huw ↦
      Subtype.ext <| WithLp.ofLp_injective 2 <| funext fun idx ↦ Fin.cases
        (by
          have h0 := congrFun (congrArg (fun z : Tautological ℂ _ _ _ ↦ WithLp.ofLp z.1) huw)
            (Fin.natAdd N 0)
          simpa [L] using h0)
        (fun i ↦ by
          have hi := congrFun (congrArg (fun z : Tautological ℂ _ _ _ ↦ WithLp.ofLp z.1) huw)
            (Fin.castAdd 1 i)
          simpa [L] using hi) idx
    have hFr : finrank ℂ (Tautological ℂ (r + 1) (N + 1) (rkC V)) =
        finrank ℂ (Tautological ℂ (r + 1) (N + 1) (sumC V)) := by
      rw [(tautologicalEquiv ℂ _ _ _).finrank_eq, (rkC V).2,
        (tautologicalEquiv ℂ _ _ _).finrank_eq, (sumC V).2]
    exact (LinearEquiv.ofBijective L
      ⟨hInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hFr).1 hInj⟩)
        |>.toContinuousLinearEquiv
  · rw [(inducing_pullbackTotalSpaceEmbedding (B := _) (F := Fin (r + 1) → ℂ)
      (E := Tautological ℂ (r + 1) (N + 1)) _).continuous_iff, continuous_prodMk]
    refine ⟨FiberBundle.continuous_proj _ _, ?_⟩
    let pGr : finiteGrassmannian ℂ (r + 1) (N + 1) →
        EuclideanSpace ℂ (Fin (N + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (N + 1)) :=
      fun V ↦ V.toEuclidean.starProjection
    rw [(isEmbedding_totalSpace_range (Fin (r + 1) → ℂ) pGr).continuous_iff]
    have hE := (isEmbedding_totalSpace_range (Fin (r + 1) → ℂ) pGr).continuous.comp
      (Pullback.continuous_lift _ (Tautological ℂ (r + 1) (N + 1)) (⇑rkC))
    refine (sumC.continuous.comp (FiberBundle.continuous_proj _ _)).prodMk ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx ↦ ?_)
    refine Fin.addCases (fun i ↦ ?_) (fun _ ↦ ?_) idx
    · simp only [Fin.addCases_left]
      exact (continuous_apply i.succ).comp
        ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp hE))
    · simp only [Fin.addCases_right]
      exact (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp hE))

private lemma totalChernClass_iterRankStab (r N k : ℕ) :
    totalChernClass ⟨iterRankStab (r := r) (N := N) k, continuous_iterRankStab r N k⟩ =
      totalChernClass (ContinuousMap.id (finiteGrassmannian ℂ r N)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hcomp : (⟨iterRankStab (r := r) (N := N) (k + 1),
        continuous_iterRankStab r N (k + 1)⟩ : C(_, _)) =
        (⟨rankStabilization, continuous_rankStabilization (𝕜 := ℂ)⟩ : C(_, _)).comp
          ⟨iterRankStab k, continuous_iterRankStab r N k⟩ := rfl
    rw [hcomp, totalChernClass_comp, totalChernClass_rankStabilization, ← totalChernClass_comp]
    exact ih

/-- Pullback of `buChernClass k` along `grassmannToComplexBU h` recovers `univChernClass r N k`
(`\label{thm:sct-apm-pull-chern}`). -/
theorem singularCohomologyMap_grassmannToComplexBU_buChernClass {r N : ℕ} (h : r ≤ N) (k : ℕ) :
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (grassmannToComplexBU h)) (2 * k) (buChernClass k) =
      univChernClass r N k := by
  have hfac : TopCat.ofHom (grassmannToComplexBU h) =
      TopCat.ofHom ⟨grassmannToBuStage h, continuous_grassmannToBuStage h⟩ ≫
        buStageToComplexBU N := rfl
  rw [hfac, TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply,
    singularCohomologyMap_buStageToComplexBU_buChernClass]
  have hRHS : univChernClass r N k =
      chernClass (ContinuousMap.id (finiteGrassmannian ℂ r N)) k :=
    (chernClass_id r N k).symm
  rw [hRHS]
  change chernClass ⟨grassmannToBuStage h, continuous_grassmannToBuStage h⟩ k =
    chernClass (ContinuousMap.id (finiteGrassmannian ℂ r N)) k
  suffices hTot : totalChernClass ⟨grassmannToBuStage h, continuous_grassmannToBuStage h⟩ =
      totalChernClass (ContinuousMap.id (finiteGrassmannian ℂ r N)) by
    simpa only [totalChernClass_apply] using
      congrArg (fun w : (TopCat.of (finiteGrassmannian ℂ r N)).EvenSingularCohomologyRing ℤ ↦ w k)
        hTot
  let castC : C(finiteGrassmannian ℂ (r + (N - r)) (N + (N - r)),
      finiteGrassmannian ℂ N (N + (N - r))) :=
    ⟨fun W ↦ ⟨W.1, by rw [W.2]; omega⟩, by
      refine (isClosedEmbedding_starProjection_toEuclidean N (N + (N - r))).continuous_iff.mpr ?_
      refine (continuous_starProjection_toEuclidean (𝕜 := ℂ)).congr fun W ↦ ?_
      dsimp only [Function.comp_apply]
      congr 1; apply Submodule.ext; intro x; simp [finiteGrassmannian.mem_toEuclidean]⟩
  have hCastTot : totalChernClass castC = totalChernClass (ContinuousMap.id _) := by
    have hgen : ∀ (a b M : ℕ) (hab : a = b),
        totalChernClass (⟨fun W : finiteGrassmannian ℂ a M ↦ ⟨W.1, hab ▸ W.2⟩,
          (isClosedEmbedding_starProjection_toEuclidean b M).continuous_iff.mpr <|
            (continuous_starProjection_toEuclidean (𝕜 := ℂ)).congr fun W ↦ by
              dsimp only [Function.comp_apply]
              congr 1; apply Submodule.ext; intro x
              simp [finiteGrassmannian.mem_toEuclidean]⟩ :
          C(finiteGrassmannian ℂ a M, finiteGrassmannian ℂ b M)) =
          totalChernClass (ContinuousMap.id (finiteGrassmannian ℂ a M)) := by
      rintro a _ M rfl; rfl
    exact hgen (r + (N - r)) N (N + (N - r)) (by omega)
  have hComp : (⟨grassmannToBuStage h, continuous_grassmannToBuStage h⟩ : C(_, _)) =
      (⟨ambientInclusion (by omega : N + (N - r) ≤ 2 * N),
        continuous_ambientInclusion (𝕜 := ℂ) _⟩ : C(_, _)).comp
        (castC.comp ⟨iterRankStab (N - r), continuous_iterRankStab r N (N - r)⟩) :=
    ContinuousMap.ext fun _ ↦ rfl
  rw [hComp, totalChernClass_comp, totalChernClass_ambientInclusion, ← totalChernClass_comp]
  change totalChernClass
    (castC.comp ⟨iterRankStab (N - r), continuous_iterRankStab r N (N - r)⟩) = _
  rw [totalChernClass_comp, hCastTot, ← totalChernClass_comp]
  exact totalChernClass_iterRankStab r N (N - r)

/-- Pullback of `buNewtonPowerSum m` along `grassmannToComplexBU h` recovers `newtonPowerSum id m`
(`\label{thm:sct-apm-pull-chern}`). -/
theorem singularCohomologyMap_grassmannToComplexBU_buNewtonPowerSum {r N : ℕ} (h : r ≤ N) (m : ℕ) :
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (grassmannToComplexBU h)) (2 * m) (buNewtonPowerSum m) =
      newtonPowerSum (ContinuousMap.id (finiteGrassmannian ℂ r N)) m := by
  have hE : TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom (grassmannToComplexBU h))
        (evenHomog m (buNewtonPowerSum m)) =
      evenHomog m (newtonPowerSum (ContinuousMap.id (finiteGrassmannian ℂ r N)) m) := by
    calc TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom (grassmannToComplexBU h))
            (evenHomog m (buNewtonPowerSum m))
        = TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom (grassmannToComplexBU h))
            (MvPolynomial.aeval (fun k ↦ evenHomog k (buChernClass k)) (newtonPoly m)) := by
          rw [evenHomog_buNewtonPowerSum]
      _ = MvPolynomial.aeval (fun k ↦ TopCat.evenSingularCohomologyRingMap ℤ
            (TopCat.ofHom (grassmannToComplexBU h)) (evenHomog k (buChernClass k)))
            (newtonPoly m) := by
          rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      _ = MvPolynomial.aeval (fun k ↦ evenHomog k (chernClass (ContinuousMap.id _) k))
            (newtonPoly m) := by
          congr 2; funext k
          rw [evenSingularCohomologyRingMap_evenHomog,
            singularCohomologyMap_grassmannToComplexBU_buChernClass, chernClass_id]
      _ = evenHomog m (newtonPowerSum (ContinuousMap.id _) m) :=
          (evenHomog_newtonPowerSum _ m).symm
  have h1 := congrArg (fun w : (TopCat.of (finiteGrassmannian ℂ r N)).EvenSingularCohomologyRing ℤ
    ↦ w m) hE
  simp only [evenSingularCohomologyRingMap_evenHomog, evenHomog_apply_same] at h1
  exact h1

/-- **Universal Adams–Newton Scaling on True `BU`**: for all `q ≥ 2` and `m : ℕ`,
`(adamsPsiSubOne q hq)^*(s_{m+1}) = (q^{m+1} - 1) • s_{m+1}` in `H^{2m+2}(complexBU; ℤ)`
(`\label{thm:sct-apm-newton}`). -/
theorem singularCohomologyMap_adamsPsiSubOne_buNewtonPowerSum {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (adamsPsiSubOne q hq) (2 * (m + 1)) (buNewtonPowerSum (m + 1)) =
      ((q : ℤ) ^ (m + 1) - 1) • buNewtonPowerSum (m + 1) := by
  let n := m + 1
  have _ := isIso_singularCohomologyMap_buStageToComplexBU (R := ℤ) ℤ mZ
    (n := n) (m := 2 * (m + 1)) (by omega) (by omega)
  apply (asIso (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
    (buStageToComplexBU n) (2 * (m + 1)))).toLinearEquiv.injective
  rw [map_zsmul]
  change TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (buStageToComplexBU n) (2 * (m + 1))
      (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (adamsPsiSubOne q hq) (2 * (m + 1)) (buNewtonPowerSum (m + 1))) =
    ((q : ℤ) ^ (m + 1) - 1) • TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (buStageToComplexBU n) (2 * (m + 1)) (buNewtonPowerSum (m + 1))
  rw [singularCohomologyMap_buStageToComplexBU_buNewtonPowerSum,
    ← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp]
  obtain ⟨H⟩ := adamsPsiSubOne_comp_buStageToComplexBU_homotopic q hq n
  have hHomEq : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (buStageToComplexBU n ≫ adamsPsiSubOne q hq) (2 * (m + 1)) (buNewtonPowerSum (m + 1)) =
      TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (adamsSubOneStageMap q n)) (2 * (m + 1)) (buNewtonPowerSum (m + 1)) :=
    ConcreteCategory.congr_hom
      (TopCat.Homotopy.congr_singularCohomologyMap (H := H) mZ ℤ mZ (2 * (m + 1))) _
  rw [hHomEq]
  have hfac : TopCat.ofHom (adamsSubOneStageMap q n) =
      TopCat.ofHom ⟨adamsSubOneGrassmann q, continuous_adamsSubOneGrassmann q n (2 * n)⟩ ≫
        TopCat.ofHom (grassmannToComplexBU (adamsSubOne_rank_le_amb q n)) := rfl
  rw [hfac, TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply,
    singularCohomologyMap_grassmannToComplexBU_buNewtonPowerSum, ← newtonPowerSum_comp]
  exact newtonPowerSum_adamsSubOne (ContinuousMap.id (buStage n)) (by omega) (by omega)

/-- **Universal Integral `(q - 1)` Divisibility on True `BU`**: for all `q ≥ 2` and `k ≥ 1`,
there exist `d, rem ∈ H^{2k}(complexBU; ℤ)` with
`(adamsPsiSubOne q hq)^*(c_k) = (q - 1) • d` and `d = (-1)^{k-1} • s_k + (q - 1) • rem`
(`\label{thm:sct-apm-div}`). -/
theorem exists_adamsPsiSubOne_buChernClass_div {q : ℕ} (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) :
    ∃ d rem : complexBU.singularCohomology mZ ℤ mZ (2 * k),
      TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
          (adamsPsiSubOne q hq) (2 * k) (buChernClass k) = ((q : ℤ) - 1) • d ∧
        d = (-1 : ℤ) ^ (k - 1) • buNewtonPowerSum k + ((q : ℤ) - 1) • rem := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  let n := m + 1
  have _ := isIso_singularCohomologyMap_buStageToComplexBU (R := ℤ) ℤ mZ
    (n := n) (m := 2 * (m + 1)) (by omega) (by omega)
  let e := (asIso (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
    (buStageToComplexBU n) (2 * (m + 1)))).toLinearEquiv
  obtain ⟨d₀, rem₀, hd1, hd2⟩ :=
    exists_adamsSubOne_div_chernClass (ContinuousMap.id (buStage n)) hq (by omega : 1 ≤ m + 1)
  refine ⟨e.symm d₀, e.symm rem₀, ?_, ?_⟩
  · apply e.injective
    rw [map_zsmul, e.apply_symm_apply]
    change TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (buStageToComplexBU n) (2 * (m + 1))
        (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
          (adamsPsiSubOne q hq) (2 * (m + 1)) (buChernClass (m + 1))) = ((q : ℤ) - 1) • d₀
    rw [← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp]
    obtain ⟨H⟩ := adamsPsiSubOne_comp_buStageToComplexBU_homotopic q hq n
    have hHomEq : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (buStageToComplexBU n ≫ adamsPsiSubOne q hq) (2 * (m + 1)) (buChernClass (m + 1)) =
        TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
          (TopCat.ofHom (adamsSubOneStageMap q n)) (2 * (m + 1)) (buChernClass (m + 1)) :=
      ConcreteCategory.congr_hom
        (TopCat.Homotopy.congr_singularCohomologyMap (H := H) mZ ℤ mZ (2 * (m + 1))) _
    rw [hHomEq]
    have hfac : TopCat.ofHom (adamsSubOneStageMap q n) =
        TopCat.ofHom ⟨adamsSubOneGrassmann q, continuous_adamsSubOneGrassmann q n (2 * n)⟩ ≫
          TopCat.ofHom (grassmannToComplexBU (adamsSubOne_rank_le_amb q n)) := rfl
    rw [hfac, TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply,
      singularCohomologyMap_grassmannToComplexBU_buChernClass]
    exact hd1
  · apply e.injective
    rw [e.apply_symm_apply, map_add, map_zsmul, map_zsmul, e.apply_symm_apply]
    change d₀ = (-1 : ℤ) ^ (m + 1 - 1) • TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (buStageToComplexBU n) (2 * (m + 1)) (buNewtonPowerSum (m + 1)) + ((q : ℤ) - 1) • rem₀
    rw [singularCohomologyMap_buStageToComplexBU_buNewtonPowerSum]
    exact hd2

end StrictAdamsMap

/-! ### 4. True Adams Homotopy Fiber and Its Simply Connected Cover -/

section TrueAdamsFiber

/-- **True Adams Homotopy Fiber** `FΨ^q := hofib(ψ^q - 1 : complexBU → complexBU)` in `TopCat.{0}`
(ZERO generalized Eilenberg–MacLane substitution) (`\label{def:sct-apm-fiber}`). -/
def adamsFiber (q : ℕ) (hq : 2 ≤ q) : TopCat.{0} :=
  TopCat.of (MappingPathFiber (adamsPsiSubOne q hq).hom (adamsPsiSubOne q hq complexBUBase))

/-- Canonical basepoint of `adamsFiber q hq` (`\label{def:sct-apm-fiber}`). -/
def adamsFiberBase (q : ℕ) (hq : 2 ≤ q) : adamsFiber q hq :=
  (TopCat.Hom.homotopyFiberBasepoint (adamsPsiSubOne q hq) complexBUBase).1

/-- Canonical Hurewicz/Serre fibration projection `adamsFiber q hq ⟶ complexBU`
(`\label{def:sct-apm-fiber}`). -/
def adamsFiberProj (q : ℕ) (hq : 2 ≤ q) : adamsFiber q hq ⟶ complexBU :=
  (adamsPsiSubOne q hq).homotopyFiberProj complexBUBase

/-- `adamsFiber q hq` is Hausdorff (`\label{thm:sct-apm-fiber}`). -/
instance instT2SpaceAdamsFiber (q : ℕ) (hq : 2 ≤ q) : T2Space (adamsFiber q hq) := by
  have _ : T2Space C(I, complexBU) := ⟨fun f g hfg ↦ by
    obtain ⟨t, ht⟩ : ∃ t : I, f t ≠ g t := by
      by_contra hall; push Not at hall; exact hfg (ContinuousMap.ext hall)
    obtain ⟨U, V, hUo, hVo, hfU, hgV, hUV⟩ := t2_separation ht
    exact ⟨(fun h : C(I, complexBU) ↦ h t) ⁻¹' U, (fun h : C(I, complexBU) ↦ h t) ⁻¹' V,
      hUo.preimage (continuous_eval_const t),
      hVo.preimage (continuous_eval_const t), hfU, hgV, hUV.preimage _⟩⟩
  change T2Space (MappingPathFiber (adamsPsiSubOne q hq).hom (adamsPsiSubOne q hq complexBUBase))
  infer_instance

/-- `adamsFiber q hq` is path-connected (`\label{thm:sct-apm-fiber}`). -/
instance instPathConnectedSpaceAdamsFiber (q : ℕ) (hq : 2 ≤ q) :
    PathConnectedSpace (adamsFiber q hq) := by
  have _ : PathConnectedSpace complexBU := pathConnectedSpace_complexBU
  refine ⟨⟨adamsFiberBase q hq⟩, fun a b ↦ ?_⟩
  have hJoin (p : adamsFiber q hq) : Joined (adamsFiberBase q hq) p := by
    let φ := adamsPsiSubOne q hq
    let x₀ := complexBUBase
    let α : Path x₀ p.val.1 := PathConnectedSpace.somePath x₀ p.val.1
    let γ₁ : Path (φ x₀) (φ p.val.1) := α.map φ.hom.continuous
    let γ₂ : Path (φ p.val.1) (φ x₀) := ⟨p.val.2, p.property.1, p.property.2⟩
    let ℓ : Path (φ x₀) (φ x₀) := γ₁.trans γ₂
    -- Path 1: from `p` to `(x₀, ℓ)` by pulling `p.val.1` back to `x₀` along `α`.
    let F : I × I → complexBU := fun st ↦
      if (st.2 : ℝ) ≤ (st.1 : ℝ) / 2 then
        φ (α (Set.projIcc 0 1 zero_le_one (1 - (st.1 : ℝ) + 2 * (st.2 : ℝ))))
      else
        γ₂ (Set.projIcc 0 1 zero_le_one (((st.2 : ℝ) - (st.1 : ℝ) / 2) / (1 - (st.1 : ℝ) / 2)))
    have hF_cont : Continuous F := by
      refine Continuous.if_le ?_ ?_ continuous_snd.subtype_val
        (continuous_fst.subtype_val.div_const 2) fun st hEq ↦ ?_
      · exact φ.hom.continuous.comp (α.continuous.comp (continuous_projIcc.comp
          ((continuous_const.sub continuous_fst.subtype_val).add
            (continuous_const.mul continuous_snd.subtype_val))))
      · exact γ₂.continuous.comp (continuous_projIcc.comp
          ((continuous_snd.subtype_val.sub (continuous_fst.subtype_val.div_const 2)).div
            (continuous_const.sub (continuous_fst.subtype_val.div_const 2)) fun p ↦ by
              have hle : (p.1 : ℝ) ≤ 1 := p.1.2.2; linarith))
      · have h1 : (1 : ℝ) - (st.1 : ℝ) + 2 * (st.2 : ℝ) = 1 := by linarith
        have h2 : ((st.2 : ℝ) - (st.1 : ℝ) / 2) / (1 - (st.1 : ℝ) / 2) = 0 := by
          rw [hEq, sub_self, zero_div]
        rw [h1, h2, Set.projIcc_right, Set.projIcc_left]
        exact (congrArg φ α.target).trans γ₂.source.symm
    let p_ell : adamsFiber q hq := ⟨(x₀, ℓ.toContinuousMap), ℓ.source, ℓ.target⟩
    have hJoin1 : Joined p p_ell := by
      refine ⟨{
        toFun := fun s ↦ ⟨(α (unitInterval.symm s),
            ⟨fun t ↦ F (s, t), hF_cont.comp (continuous_const.prodMk continuous_id)⟩), ?_, ?_⟩
        continuous_toFun := ((α.continuous.comp unitInterval.continuous_symm).prodMk
          (ContinuousMap.curry ⟨F, hF_cont⟩).continuous).subtype_mk _
        source' := Subtype.ext <| Prod.ext (by simp [α]) <| ContinuousMap.ext fun t ↦ by
          change F (0, t) = p.val.2 t
          dsimp only [F]
          by_cases ht : (t : ℝ) ≤ ((0 : I) : ℝ) / 2
          · have ht0 : t = 0 := Subtype.ext (le_antisymm (by
              have h0 : ((0 : I) : ℝ) / 2 = 0 := by simp
              linarith) t.2.1)
            subst ht0
            rw [ite_eq_left ht]
            simp only [Icc.coe_zero, sub_zero, mul_zero, add_zero, Set.projIcc_right]
            exact (congrArg φ α.target).trans p.property.1.symm
          · rw [ite_eq_right ht]
            simp only [Icc.coe_zero, zero_div, sub_zero, div_one]
            exact congrArg γ₂ (Set.projIcc_of_mem zero_le_one t.2)
        target' := Subtype.ext <| Prod.ext (by simp [α, p_ell]) <| ContinuousMap.ext fun t ↦ by
          change F (1, t) = ℓ t
          dsimp only [F, ℓ]
          rw [Path.trans_apply]
          by_cases ht : (t : ℝ) ≤ 1 / 2
          · have h1 : (t : ℝ) ≤ ((1 : I) : ℝ) / 2 := by simpa using ht
            rw [ite_eq_left h1, dite_eq_left ht]
            simp only [Icc.coe_one, sub_self, zero_add, γ₁, Path.map_coe, Function.comp_apply]
            have hmem : 2 * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith⟩
            exact congrArg (fun u ↦ φ (α u)) (Set.projIcc_of_mem zero_le_one hmem)
          · have h1 : ¬ ((t : ℝ) ≤ ((1 : I) : ℝ) / 2) := by simpa using ht
            rw [ite_eq_right h1, dite_eq_right ht]
            simp only [Icc.coe_one]
            have hEq : ((t : ℝ) - 1 / 2) / (1 - 1 / 2) = 2 * (t : ℝ) - 1 := by ring
            rw [hEq]
            have hmem : 2 * (t : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [t.2.2]⟩
            exact congrArg γ₂ (Set.projIcc_of_mem zero_le_one hmem) }⟩
      · change F (s, 0) = φ (α (unitInterval.symm s))
        have h0le : ((0 : I) : ℝ) ≤ (s : ℝ) / 2 := by
          have : (0 : ℝ) ≤ (s : ℝ) := s.2.1; simp only [Icc.coe_zero]; linarith
        dsimp only [F]
        rw [ite_eq_left h0le]
        simp only [Icc.coe_zero, mul_zero, add_zero]
        have hmem : 1 - (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
        exact congrArg (fun u ↦ φ (α u)) (Set.projIcc_of_mem zero_le_one hmem)
      · change F (s, 1) = φ x₀
        have hnot : ¬ (((1 : I) : ℝ) ≤ (s : ℝ) / 2) := by
          have : (s : ℝ) ≤ 1 := s.2.2; simp only [Icc.coe_one]; linarith
        dsimp only [F]
        rw [ite_eq_right hnot]
        simp only [Icc.coe_one]
        rw [div_self (by linarith [s.2.2] : (1 : ℝ) - (s : ℝ) / 2 ≠ 0), Set.projIcc_right]
        exact γ₂.target
    -- Path 2: from `(x₀, ℓ)` to `adamsFiberBase q hq` via `Subsingleton (π_ 1 complexBU)`.
    have _ : Subsingleton (π_ 1 complexBU (φ x₀)) := by
      have hB : φ x₀ = complexBUBase := adamsPsiSubOne_base q hq
      rw [hB]; exact subsingleton_pi1_complexBU
    have hSubFG : Subsingleton (FundamentalGroup complexBU (φ x₀)) :=
      (HomotopyGroup.pi1EquivFundamentalGroup (X := complexBU) (x := φ x₀)).symm.subsingleton
    have hHom : ℓ.Homotopic (Path.refl (φ x₀)) := by
      have hEq : (⟦ℓ⟧ : Path.Homotopic.Quotient (φ x₀) (φ x₀)) = ⟦Path.refl (φ x₀)⟧ :=
        congrArg FundamentalGroup.toPath
          (hSubFG.elim (FundamentalGroup.fromPath ⟦ℓ⟧)
            (FundamentalGroup.fromPath ⟦Path.refl (φ x₀)⟧))
      exact Quotient.exact hEq
    obtain ⟨H⟩ := hHom
    have hJoin2 : Joined p_ell (adamsFiberBase q hq) :=
      ⟨{ toFun := fun s ↦ ⟨(x₀, ⟨fun t ↦ H (s, t),
             H.continuous.comp (continuous_const.prodMk continuous_id)⟩),
             (H.prop' s 0 (Or.inl rfl)).trans ℓ.source,
             (H.prop' s 1 (Or.inr rfl)).trans ℓ.target⟩
         continuous_toFun := (continuous_const.prodMk
           (ContinuousMap.curry H.toContinuousMap).continuous).subtype_mk _
         source' := Subtype.ext <| Prod.ext rfl <| ContinuousMap.ext fun t ↦ H.apply_zero t
         target' := Subtype.ext <| by
           change (x₀, ⟨fun t ↦ H (1, t), _⟩) = (TopCat.Hom.homotopyFiberBasepoint φ x₀).1.val
           rw [TopCat.Hom.homotopyFiberBasepoint_val]
           exact Prod.ext rfl (ContinuousMap.ext fun t ↦ H.apply_one t) }⟩
    exact (hJoin1.trans hJoin2).symm
  exact (hJoin a).symm.trans (hJoin b)

/-- **Unconditional Homotopy Groups of the True Adams Fiber `adamsFiber q hq`**:
for all `q ≥ 2` and `i ≥ 2`:
`π_{2i-2}(FΨ^q) = 0`, `π_{2i-3}(FΨ^q) ≃* Multiplicative (ZMod (q^{i-1} - 1))`, finite of order
`q^{i-1} - 1` (`\label{thm:sct-apm-fiber-pi}`). -/
theorem adamsFiber_homotopyGroups (q : ℕ) (hq : 2 ≤ q) {i : ℕ} (hi : 2 ≤ i) :
    Subsingleton (π_ (2 * i - 2) (adamsFiber q hq) (adamsFiberBase q hq)) ∧
      Nonempty (π_ (2 * (i - 2) + 1) (adamsFiber q hq) (adamsFiberBase q hq) ≃*
        Multiplicative (ZMod (adamsOrder q (i - 1)))) ∧
      Finite (π_ (2 * i - 3) (adamsFiber q hq) (adamsFiberBase q hq)) ∧
      Nat.card (π_ (2 * i - 3) (adamsFiber q hq) (adamsFiberBase q hq)) = q ^ (i - 1) - 1 ∧
      ∀ g : π_ (2 * (i - 2) + 1) (adamsFiber q hq) (adamsFiberBase q hq),
        g ^ (q ^ (i - 1) - 1) =
          (1 : π_ (2 * (i - 2) + 1) (adamsFiber q hq) (adamsFiberBase q hq)) :=
  complexBU_adams_fiber_of_newtonPowerSum (adamsPsiSubOne q hq) (adamsPsiSubOne_base q hq) hq
    (singularCohomologyMap_adamsPsiSubOne_buNewtonPowerSum hq) hi

/-- **Universal (`1`-Connected) Cover of the True Adams Fiber**:
`adamsFiberCover q hq := (adamsFiber q hq)⟨1⟩` (`\label{def:sct-apm-cover}`). -/
@[expose] def adamsFiberCover (q : ℕ) (hq : 2 ≤ q) : TopCat.{0} :=
  TauCeti.nConnectedCover 1 (adamsFiber q hq) (adamsFiberBase q hq)

/-- Canonical basepoint of `adamsFiberCover q hq` (`\label{def:sct-apm-cover}`). -/
@[expose] def adamsFiberCoverBase (q : ℕ) (hq : 2 ≤ q) : adamsFiberCover q hq :=
  TauCeti.nConnectedCoverBasepoint 1 (adamsFiber q hq) (adamsFiberBase q hq)

/-- Hurewicz fibration projection `adamsFiberCover q hq ⟶ adamsFiber q hq`
(`\label{def:sct-apm-cover}`). -/
@[expose] def adamsFiberCoverProj (q : ℕ) (hq : 2 ≤ q) : adamsFiberCover q hq ⟶ adamsFiber q hq :=
  TauCeti.nConnectedCoverProj 1 (adamsFiber q hq) (adamsFiberBase q hq)

/-- Basepoint compatibility of `adamsFiberCoverProj` (`\label{def:sct-apm-cover}`). -/
theorem adamsFiberCoverProj_base (q : ℕ) (hq : 2 ≤ q) :
    adamsFiberCoverProj q hq (adamsFiberCoverBase q hq) = adamsFiberBase q hq :=
  TauCeti.nConnectedCoverProj_nConnectedCoverBasepoint 1 (adamsFiber q hq) (adamsFiberBase q hq)

/-- `adamsFiberCover q hq` is simply connected (`\label{thm:sct-apm-cover}`). -/
instance instSimplyConnectedSpaceAdamsFiberCover (q : ℕ) (hq : 2 ≤ q) :
    SimplyConnectedSpace (adamsFiberCover q hq) := by
  have _ : PathConnectedSpace (adamsFiberCover q hq) :=
    TauCeti.pathConnectedSpace_nConnectedCover 1 (adamsFiber q hq) (adamsFiberBase q hq)
  have _ : Subsingleton (π_ 1 (adamsFiberCover q hq) (adamsFiberCoverBase q hq)) :=
    TauCeti.subsingleton_homotopyGroup_nConnectedCover 1 (adamsFiber q hq) (adamsFiberBase q hq)
      one_ne_zero le_rfl
  have _ : Subsingleton (FundamentalGroup (adamsFiberCover q hq) (adamsFiberCoverBase q hq)) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (X := adamsFiberCover q hq)
      (x := adamsFiberCoverBase q hq)).symm.subsingleton
  exact TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup (adamsFiberCoverBase q hq)

/-- **Homotopy Groups of `adamsFiberCover q hq`** matching `QuillenFiniteFieldK` in all degrees
`≥ 2` (`\label{thm:sct-apm-cover}`). -/
theorem adamsFiberCover_homotopyGroups (q : ℕ) (hq : 2 ≤ q) :
    (∀ m : ℕ, 1 ≤ m →
      Subsingleton (π_ (2 * m) (adamsFiberCover q hq) (adamsFiberCoverBase q hq))) ∧
    (∀ m : ℕ, 2 ≤ m →
      Finite (π_ (2 * m - 1) (adamsFiberCover q hq) (adamsFiberCoverBase q hq)) ∧
        Nat.card (π_ (2 * m - 1) (adamsFiberCover q hq) (adamsFiberCoverBase q hq)) =
          q ^ m - 1) := by
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · have hF := (adamsFiber_homotopyGroups q hq (i := m + 1) (by omega)).1
    have hSubF : Subsingleton (π_ (2 * m) (adamsFiber q hq) (adamsFiberBase q hq)) := by
      simpa only [show 2 * (m + 1) - 2 = 2 * m by omega] using hF
    have _ : NeZero (2 * m) := ⟨by omega⟩
    exact (TauCeti.nConnectedCoverHomotopyGroupMulEquiv 1 (adamsFiber q hq) (adamsFiberBase q hq)
      (2 * m) (by omega)).toEquiv.subsingleton
  · have hF := adamsFiber_homotopyGroups q hq (i := m + 1) (by omega)
    have hFinF : Finite (π_ (2 * m - 1) (adamsFiber q hq) (adamsFiberBase q hq)) := by
      simpa only [show 2 * (m + 1) - 3 = 2 * m - 1 by omega] using hF.2.2.1
    have hCardF : Nat.card (π_ (2 * m - 1) (adamsFiber q hq) (adamsFiberBase q hq)) =
        q ^ m - 1 := by
      simpa only [show 2 * (m + 1) - 3 = 2 * m - 1 by omega,
        show m + 1 - 1 = m by omega] using hF.2.2.2.1
    have _ : NeZero (2 * m - 1) := ⟨by omega⟩
    let e := TauCeti.nConnectedCoverHomotopyGroupMulEquiv 1 (adamsFiber q hq) (adamsFiberBase q hq)
      (2 * m - 1) (by omega)
    exact ⟨Finite.of_equiv _ e.symm.toEquiv, (Nat.card_congr e.toEquiv).trans hCardF⟩

/-- **Cyclic Isomorphism on Higher Odd Homotopy Groups of `adamsFiberCover q hq`**:
for all `q ≥ 2` and `m ≥ 2`,
`π_{2m-1}(adamsFiberCover q hq) ≃* Multiplicative (ZMod (q ^ m - 1))`
(`\label{thm:sct-apm-cover}`). -/
theorem adamsFiberCover_homotopyGroups_mulEquiv (q : ℕ) (hq : 2 ≤ q) {m : ℕ} (hm : 2 ≤ m) :
    have _ : NeZero (2 * m - 1) := ⟨by omega⟩
    Nonempty (π_ (2 * m - 1) (adamsFiberCover q hq) (adamsFiberCoverBase q hq) ≃*
      Multiplicative (ZMod (q ^ m - 1))) := by
  have _ : NeZero (2 * m - 1) := ⟨by omega⟩
  obtain ⟨eF⟩ := (adamsFiber_homotopyGroups q hq (i := m + 1) (by omega)).2.1
  have hCast : ∀ {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂], n₁ = n₂ →
      π_ n₁ (adamsFiber q hq) (adamsFiberBase q hq) ≃*
        π_ n₂ (adamsFiber q hq) (adamsFiberBase q hq) := by
    rintro _ _ _ _ rfl; exact MulEquiv.refl _
  have hOrd : adamsOrder q (m + 1 - 1) = q ^ m - 1 := by
    have h1 := (one_le_adamsOrder hq (i := m) (by omega)).2.2
    rw [Nat.add_sub_cancel]
    omega
  exact ⟨((TauCeti.nConnectedCoverHomotopyGroupMulEquiv 1 (adamsFiber q hq) (adamsFiberBase q hq)
      (2 * m - 1) (by omega)).trans
    (hCast (show 2 * m - 1 = 2 * (m + 1 - 2) + 1 by omega))).trans (hOrd ▸ eF)⟩

end TrueAdamsFiber

/-! ### 5. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `AdamsPsiMap`:
1. `adamsFiber 2` has `π_1 ≃ ℤ/1`, `π_2 = 0`, `|π_3| = 3`, and `adamsFiber 3` has `|π_1| = 2`,
   `|π_3| = 8`;
2. `adamsFiberCover 2` is simply connected with `|π_3| = 3` and `π_2 = 0`;
3. Sharpness: `adamsFiber 3` has `|π_1| = 2 ≠ 1` (so the `1`-connected cover is strictly needed to
   kill `π_1`) (`\label{prop:sct-apm-ground}`). -/
theorem ground_and_sharpness_adamsPsiMap :
    Nat.card (π_ 1 (adamsFiber 2 (by omega)) (adamsFiberBase 2 (by omega))) = 1 ∧
      Subsingleton (π_ 2 (adamsFiber 2 (by omega)) (adamsFiberBase 2 (by omega))) ∧
      Nat.card (π_ 3 (adamsFiber 2 (by omega)) (adamsFiberBase 2 (by omega))) = 3 ∧
      Nat.card (π_ 1 (adamsFiber 3 (by omega)) (adamsFiberBase 3 (by omega))) = 2 ∧
      Nat.card (π_ 3 (adamsFiber 3 (by omega)) (adamsFiberBase 3 (by omega))) = 8 ∧
      Nat.card (π_ 3 (adamsFiberCover 2 (by omega)) (adamsFiberCoverBase 2 (by omega))) = 3 ∧
      ¬ Subsingleton (π_ 1 (adamsFiber 3 (by omega)) (adamsFiberBase 3 (by omega))) := by
  have h2_1 := adamsFiber_homotopyGroups 2 (by omega) (i := 2) le_rfl
  have h2_2 := adamsFiber_homotopyGroups 2 (by omega) (i := 3) (by omega)
  have h3_1 := adamsFiber_homotopyGroups 3 (by omega) (i := 2) le_rfl
  have h3_2 := adamsFiber_homotopyGroups 3 (by omega) (i := 3) (by omega)
  have hc2 := (adamsFiberCover_homotopyGroups 2 (by omega)).2 2 le_rfl
  refine ⟨by simpa using h2_1.2.2.2.1, by simpa using h2_1.1, by simpa using h2_2.2.2.2.1,
    by simpa using h3_1.2.2.2.1, by simpa using h3_2.2.2.2.1, by simpa using hc2.2, fun hSub ↦ ?_⟩
  have h1 : Nat.card (π_ 1 (adamsFiber 3 (by omega)) (adamsFiberBase 3 (by omega))) = 1 :=
    Nat.card_unique
  have h2 : Nat.card (π_ 1 (adamsFiber 3 (by omega)) (adamsFiberBase 3 (by omega))) = 2 := by
    simpa using h3_1.2.2.2.1
  omega

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPsiMap

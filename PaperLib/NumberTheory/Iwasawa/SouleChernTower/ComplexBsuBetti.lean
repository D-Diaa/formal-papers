/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPsiMap
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.LoopBuBetti
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.UnitarySphereBetti

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPsiMap
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.LoopBuBetti
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Circle.HigherHomotopy
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import TauCeti.Topology.Homotopy.HomotopyGroup.Product
import TauCeti.Topology.Homotopy.MappingPath.Exact
import TauCeti.Topology.Homotopy.MappingPath.Functoriality

/-!
# Exact Homology Ranks of True `BSU` and Betti Upper Bounds on the True Adams Fiber

Establishes exact field-coefficient homology ranks for `complexBSU` and sharp Serre spectral
sequence Betti upper bounds for `adamsFiber q hq` and its universal cover `adamsFiberCover q hq`:

1. **Exact Homology Ranks of True `BSU`** (`finite_and_finrank_singularHomology_complexBSU`):
   `dim_K H_k(complexBSU; K) = pEvenGe4 k` via the `(2 * N)`-connected finite-Grassmannian product
   map `ℂP^N × (buStage N)⟨2⟩ → complexBU` and the Künneth theorem.
2. **Betti Upper Bounds on `adamsFiber q hq` and `adamsFiberCover q hq`**:
   * `finite_and_finrank_singularHomology_adamsFiber`: `dim_K H_n(adamsFiber q hq; K) ≤ P(n)`.
   * `finite_and_finrank_singularHomology_adamsFiberCover`:
     `dim_K H_n(adamsFiberCover q hq; K) ≤ P_SL(n)` via the lifted endomorphism
     `φ_SU : complexBSU ⟶ complexBSU` and `hofib(φ_SU) ≃_w adamsFiberCover q hq`.

## References

* D. Quillen, *On the cohomology and K-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 3.B, 4.2–4.3.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Matrix Module MonoidalCategory Set Topology TauCeti
open TauCeti.finiteGrassmannian
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPsiMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.BottNewtonEval
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.LoopBuBetti
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.UnitaryBott
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.UnitarySphereBetti
open scoped BigOperators Topology Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBsuBetti

/-! ### Section 1: Exact Homology Ranks of `complexBSU` -/

section ComplexBSUHomology

private lemma bijective_of_homotopy {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : f.Homotopic g) {x : X} (r : ℕ)
    (hg : Function.Bijective (HomotopyGroup.map (N := Fin r) g (rfl : g x = g x))) :
    Function.Bijective (HomotopyGroup.map (N := Fin r) f (rfl : f x = f x)) := by
  obtain ⟨H⟩ := h
  have hEq := HomotopyGroup.map_eq_homotopyGroupEquivOfPath_comp_of_homotopy (N := Fin r) H x
  exact (Function.Bijective.of_comp_iff'
    (TauCeti.homotopyGroupEquivOfPath (H.evalAt x)).bijective _).1 (hEq ▸ hg)

private lemma surjective_of_homotopy {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : f.Homotopic g) {x : X} (r : ℕ)
    (hg : Function.Surjective (HomotopyGroup.map (N := Fin r) g (rfl : g x = g x))) :
    Function.Surjective (HomotopyGroup.map (N := Fin r) f (rfl : f x = f x)) := by
  obtain ⟨H⟩ := h
  have hEq := HomotopyGroup.map_eq_homotopyGroupEquivOfPath_comp_of_homotopy (N := Fin r) H x
  exact (Function.Surjective.of_comp_iff'
    (TauCeti.homotopyGroupEquivOfPath (H.evalAt x)).bijective _).1 (hEq ▸ hg)

private lemma bijective_int_addMonoidHom_of_surjective (φ : ℤ →+ ℤ)
    (hsurj : Function.Surjective φ) : Function.Bijective φ := by
  refine ⟨fun a b hab ↦ ?_, hsurj⟩
  obtain ⟨k, hk⟩ := hsurj 1
  have h1 : φ 1 * k = 1 := by
    have hmul : φ (k • (1 : ℤ)) = k • φ 1 := map_zsmul φ k 1
    simp only [smul_eq_mul, mul_one] at hmul
    exact ((mul_comm (φ 1) k).trans hmul.symm).trans hk
  have hne : φ 1 ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hsub : φ 1 * (a - b) = 0 := by
    have h0 : φ (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hmul : φ ((a - b) • (1 : ℤ)) = (a - b) • φ 1 := map_zsmul φ (a - b) 1
    simp only [smul_eq_mul, mul_one] at hmul
    exact ((mul_comm (φ 1) (a - b)).trans hmul.symm).trans h0
  exact sub_eq_zero.1 ((mul_eq_zero.1 hsub).resolve_left hne)

private lemma grassmannToBuStage_eq_seqTrans_buStep (N : ℕ) (V : buStage N) :
    grassmannToBuStage (by omega : N ≤ 2 * N) V =
      seqTrans buStep (by omega : N ≤ 2 * N) V := by
  have hTrans : ∀ d : ℕ, ∀ v : Fin (2 * (N + d)) → ℂ,
      v ∈ (seqTrans buStep (Nat.le_add_right N d) V).1 ↔
        (fun i : Fin (2 * N) ↦ v ⟨i.1 + d, by omega⟩) ∈ V.1 ∧
          ∀ j : Fin (2 * (N + d)), 2 * N + d ≤ j.1 → v j = 0 := by
    intro d
    induction d with
    | zero =>
      intro v
      have h0 : seqTrans buStep (Nat.le_add_right N 0) V = V := seqTrans_refl buStep N V
      rw [h0]
      refine ⟨fun hv ↦ ⟨hv, fun j hj ↦ absurd j.isLt (by omega)⟩, fun h ↦ h.1⟩
    | succ d ih =>
      intro v
      have hstep : seqTrans buStep (Nat.le_add_right N (d + 1)) V =
          buStep (N + d) (seqTrans buStep (Nat.le_add_right N d) V) :=
        seqTrans_succ buStep (Nat.le_add_right N d) V
      have hbu : buStep (N + d) (seqTrans buStep (Nat.le_add_right N d) V) =
          ambientStabilization (rankStabilization (seqTrans buStep (Nat.le_add_right N d) V)) := rfl
      rw [hstep, hbu, mem_ambientStabilization, mem_rankStabilization, ih]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨?_, fun j hj ↦ ?_⟩
        · convert h1 using 1
          ext i
          exact congrArg v (Fin.ext (by simp; omega))
        · by_cases hjl : j.1 = 2 * (N + d) + 1
          · convert h3 using 1; exact congrArg v (Fin.ext (by simp only [Fin.val_last]; omega))
          · have hlt : j.1 - 1 < 2 * (N + d) := by have := j.isLt; omega
            have h := h2 ⟨j.1 - 1, hlt⟩ (by dsimp; omega)
            convert h using 1
            exact congrArg v (Fin.ext (by simp; omega))
      · rintro ⟨h1, h2⟩
        refine ⟨⟨?_, fun j hj ↦ ?_⟩, ?_⟩
        · convert h1 using 1
          ext i
          exact congrArg v (Fin.ext (by simp; omega))
        · convert h2 ⟨j.1 + 1, by have := j.isLt; omega⟩ (by dsimp; omega) using 1
          exact congrArg v (Fin.ext (by simp))
        · exact h2 (Fin.last (2 * (N + d) + 1)) (by simp only [Fin.val_last]; omega)
  have h2N : N + N = 2 * N := (two_mul N).symm
  have hmem : ∀ (M : ℕ) (hM : N + N = M) (v : Fin (2 * M) → ℂ),
      v ∈ (seqTrans buStep (by omega : N ≤ M) V).1 ↔
        (fun i : Fin (2 * N) ↦ v ⟨i.1 + N, by omega⟩) ∈ V.1 ∧
          ∀ j : Fin (2 * M), 2 * N + N ≤ j.1 → v j = 0 := by
    rintro _ rfl v; exact hTrans N v
  refine Subtype.ext <| Submodule.ext fun v ↦ ?_
  rw [hmem (2 * N) h2N v, mem_grassmannToBuStage]
  have hsub : 2 * N - N = N := by omega
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun j hj ↦ h2 j (by omega)⟩
    convert h1 using 1
    ext i; exact congrArg v (Fin.ext (by simp [hsub]))
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun j hj ↦ h2 j (by omega)⟩
    convert h1 using 1
    ext i; exact congrArg v (Fin.ext (by simp [hsub]))

private lemma grassmannToComplexBU_buStage_eq (N : ℕ) :
    grassmannToComplexBU (r := N) (N := 2 * N) (by omega) = (buStageToComplexBU N).hom :=
  ContinuousMap.ext fun V ↦ by
    change seqIncl buStep (2 * N) (grassmannToBuStage (by omega : N ≤ 2 * N) V) =
      seqIncl buStep N V
    rw [grassmannToBuStage_eq_seqTrans_buStep N V, seqIncl_seqTrans]

private lemma grassmannToComplexBU_one_two_eq :
    grassmannToComplexBU (r := 1) (N := 2) (by omega) = (buStageToComplexBU 1).hom :=
  grassmannToComplexBU_buStage_eq 1

private def unitaryOneToCircle (A : unitaryGroup (Fin 1) ℂ) : Circle :=
  ⟨A.1 0 0, by
    change A.1 0 0 ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.1 A.2) 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h
    have hsq : ‖A.1 0 0‖ ^ 2 = 1 := by
      have hr : (star (A.1 0 0) * A.1 0 0).re = 1 := by
        simpa using congrArg Complex.re h
      have hnorm : (star (A.1 0 0) * A.1 0 0).re = ‖A.1 0 0‖ ^ 2 := by
        rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]
      exact hnorm.symm.trans hr
    nlinarith [norm_nonneg (A.1 0 0)]⟩

private def circleToUnitaryOne (z : Circle) : unitaryGroup (Fin 1) ℂ :=
  ⟨Matrix.of fun _ _ ↦ (z : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_apply, Matrix.of_apply,
      Matrix.one_apply_eq, RCLike.star_def]
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe z]
    simp⟩

private def unitaryOneHomeomorphCircle : unitaryGroup (Fin 1) ℂ ≃ₜ Circle where
  toFun := unitaryOneToCircle
  invFun := circleToUnitaryOne
  left_inv A := Subtype.ext <| Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; rfl
  right_inv z := Subtype.ext rfl
  continuous_toFun :=
    ((continuous_apply (0 : Fin 1)).comp
      ((continuous_apply (0 : Fin 1)).comp
        (continuous_subtype_val : Continuous fun A : unitaryGroup (Fin 1) ℂ ↦
          (A.1 : Fin 1 → Fin 1 → ℂ)))).subtype_mk fun A ↦ (unitaryOneToCircle A).2
  continuous_invFun :=
    (continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_subtype_val).subtype_mk
      fun z ↦ (circleToUnitaryOne z).2

private def grassmannSwapHomeo (a b : ℕ) (h : a = b) :
    finiteGrassmannian ℂ 1 a ≃ₜ finiteGrassmannian ℂ 1 b where
  toFun := finiteGrassmannian.map
    (LinearEquiv.funCongrLeft ℂ ℂ (finCongr h.symm)).toLinearMap
    (LinearEquiv.funCongrLeft ℂ ℂ (finCongr h.symm)).injective
  invFun := finiteGrassmannian.map
    (LinearEquiv.funCongrLeft ℂ ℂ (finCongr h.symm)).symm.toLinearMap
    (LinearEquiv.funCongrLeft ℂ ℂ (finCongr h.symm)).symm.injective
  left_inv V := Subtype.ext <| by
    rw [finiteGrassmannian.coe_map, finiteGrassmannian.coe_map, ← Submodule.map_comp]
    convert Submodule.map_id V.1
    ext v i; simp [LinearEquiv.funCongrLeft]
  right_inv V := Subtype.ext <| by
    rw [finiteGrassmannian.coe_map, finiteGrassmannian.coe_map, ← Submodule.map_comp]
    convert Submodule.map_id V.1
    ext v i; simp [LinearEquiv.funCongrLeft]
  continuous_toFun := finiteGrassmannian.continuous_map _ _
    (LinearMap.continuous_of_finiteDimensional _)
  continuous_invFun := finiteGrassmannian.continuous_map _ _
    (LinearMap.continuous_of_finiteDimensional _)

private lemma homotopic_grassmannToComplexBU_blockSum_const_left {X : Type*} [TopologicalSpace X]
    {r N c M : ℕ} (hr : r ≤ N) (hc : c ≤ M) (C : finiteGrassmannian ℂ c M)
    (f : C(X, finiteGrassmannian ℂ r N)) :
    let g : C(X, finiteGrassmannian ℂ (c + r) (M + N)) :=
      ⟨fun x ↦ blockSum C (f x), (continuous_blockSum (𝕜 := ℂ)).comp
        (continuous_const.prodMk f.continuous)⟩
    ((grassmannToComplexBU (by omega : c + r ≤ M + N)).comp g).Homotopic
      ((grassmannToComplexBU hr).comp f) := by
  intro g
  let gR : C(X, finiteGrassmannian ℂ (r + c) (N + M)) :=
    ⟨fun x ↦ blockSum (f x) C, (continuous_blockSum (𝕜 := ℂ)).comp
      (f.continuous.prodMk continuous_const)⟩
  have hSwap : GrassmannEmbed g gR := by
    let eSw : Fin (M + N) ≃ Fin (N + M) :=
      { toFun := fun k ↦ Fin.addCases (fun a ↦ Fin.natAdd N a) (fun b ↦ Fin.castAdd M b) k
        invFun := fun k ↦ Fin.addCases (fun b ↦ Fin.natAdd M b) (fun a ↦ Fin.castAdd N a) k
        left_inv := fun k ↦ Fin.addCases
          (fun _ ↦ by simp only [Fin.addCases_left, Fin.addCases_right])
          (fun _ ↦ by simp only [Fin.addCases_right, Fin.addCases_left]) k
        right_inv := fun k ↦ Fin.addCases
          (fun _ ↦ by simp only [Fin.addCases_left, Fin.addCases_right])
          (fun _ ↦ by simp only [Fin.addCases_right, Fin.addCases_left]) k }
    refine ⟨eSw.toEmbedding, fun x ↦ ?_⟩
    apply Submodule.ext; intro v
    rw [Submodule.mem_map]
    change v ∈ (blockSum (f x) C).1 ↔ _
    rw [mem_blockSum]
    constructor
    · rintro ⟨hv1, hv2⟩
      refine ⟨v ∘ eSw, ?_, funext fun k ↦ ?_⟩
      · change (v ∘ eSw) ∈ (blockSum C (f x)).1
        rw [mem_blockSum]
        exact ⟨by convert hv2 using 1; ext a; simp [eSw],
          by convert hv1 using 1; ext b; simp [eSw]⟩
      · have hEq : k = eSw.toEmbedding (eSw.symm k) := (eSw.apply_symm_apply k).symm
        conv_lhs => rw [hEq]
        rw [Function.ExtendByZero.linearMap_apply_of_injective ℂ eSw.toEmbedding.injective]
        exact congrArg v hEq.symm
    · rintro ⟨w, hw, rfl⟩
      change w ∈ (blockSum C (f x)).1 at hw
      rw [mem_blockSum] at hw
      have hApp (k : Fin (M + N)) :
          Function.ExtendByZero.linearMap ℂ ℂ eSw.toEmbedding w (eSw.toEmbedding k) = w k :=
        Function.ExtendByZero.linearMap_apply_of_injective ℂ eSw.toEmbedding.injective w k
      refine ⟨?_, ?_⟩
      · convert hw.2 using 1; ext b
        simpa [eSw] using hApp (Fin.natAdd M b)
      · convert hw.1 using 1; ext a
        simpa [eSw] using hApp (Fin.castAdd N a)
  exact (homotopic_grassmannToComplexBU_of_embed _ _ g gR hSwap).trans
    (homotopic_grassmannToComplexBU_blockSum_const hr hc f C)

/-- **Exact Field-Coefficient Homology Ranks of True `BSU`**: for every field `K` and degree `k`,
`H_k(complexBSU; K)` is finite-dimensional of exact dimension `pEvenGe4 k`
(`\label{thm:sct-cbb-bsu-betti}`). -/
theorem finite_and_finrank_singularHomology_complexBSU (K : Type) [Field K] (k : ℕ) :
    Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) k).obj
        (ModuleCat.of K K)).obj complexBSU) ∧
      Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) k).obj
          (ModuleCat.of K K)).obj complexBSU) = pEvenGe4 k := by
  let N : ℕ := k + 2
  have hN1 : 1 ≤ N := by omega
  let P : TopCat.{0} := TopCat.of (finiteGrassmannian ℂ 1 (N + 1))
  let eP : finiteGrassmannian ℂ 1 (1 + N) ≃ₜ finiteGrassmannian ℂ 1 (N + 1) :=
    grassmannSwapHomeo (1 + N) (N + 1) (Nat.add_comm 1 N)
  let L₀ : P := eP (grassmannBase 1 N)
  let B : TopCat.{0} := TopCat.of (buStage N)
  let b₀ : B := buStageBase N
  have : PathConnectedSpace (buStage N) := pathConnectedSpace_buStage hN1
  have : PathConnectedSpace complexBU := pathConnectedSpace_complexBU
  let Y : TopCat.{0} := nConnectedCover 2 B b₀
  let y₀ : Y := nConnectedCoverBasepoint 2 B b₀
  let πY : Y ⟶ B := nConnectedCoverProj 2 B b₀
  have : PathConnectedSpace Y := pathConnectedSpace_nConnectedCover 2 B b₀
  have : PathConnectedSpace (finiteGrassmannian ℂ 1 (1 + N)) :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (grassmannBase 1 N)).2
      (subsingleton_pi0_and_pi1_grassmann (n := 1) (q := N) hN1).1
  have : PathConnectedSpace P := eP.surjective.pathConnectedSpace eP.continuous
  have hSubP1 : Subsingleton (π_ 1 P L₀) := by
    have := (subsingleton_pi0_and_pi1_grassmann (n := 1) (q := N) hN1).2
    exact (HomotopyGroup.homeomorphEquivOfEq (N := Fin 1) eP rfl).symm.subsingleton
  obtain ⟨u, -, -, hu_conn, -⟩ :=
    exists_nConnectedCoverMap 2 b₀ complexBUBase (buStageToComplexBU N)
      (ComplexBottSpace.buStageToComplexBU_base N)
  have huN : u.hom.IsNConnected (2 * N + 1) :=
    hu_conn (2 * N + 1) (isNConnected_buStageToComplexBU hN1)
  let g : C(P × Y, complexBU) :=
    (grassmannToComplexBU (by omega : 1 + N ≤ (N + 1) + 2 * N)).comp
      ⟨fun p : P × Y ↦ blockSum p.1 (πY p.2),
        (continuous_blockSum (𝕜 := ℂ)).comp
          (continuous_fst.prodMk (πY.hom.continuous.comp continuous_snd))⟩
  have hgBij : ∀ r ≤ 2 * N,
      Function.Bijective (HomotopyGroup.map (N := Fin r) g (rfl : g (L₀, y₀) = g (L₀, y₀))) := by
    intro r hr
    rcases r with _ | _ | _ | r'
    · have : Subsingleton (π_ 0 (P × Y) (L₀, y₀)) :=
        (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero _).1 inferInstance
      have : Subsingleton (π_ 0 complexBU (g (L₀, y₀))) :=
        (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero _).1 inferInstance
      exact ⟨Function.injective_of_subsingleton _, fun z ↦ ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩⟩
    · have : Subsingleton (π_ 1 Y y₀) :=
        subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace 2 B b₀ y₀ (by omega)
      have : Subsingleton (π_ 1 (P × Y) (L₀, y₀)) :=
        (HomotopyGroup.prodEquiv (N := Fin 1) L₀ y₀).subsingleton
      have : Subsingleton (π_ 1 complexBU (g (L₀, y₀))) :=
        subsingleton_homotopyGroup_of_pathConnectedSpace subsingleton_pi1_complexBU
      exact ⟨Function.injective_of_subsingleton _, fun z ↦ ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩⟩
    · have hSubY2 : Subsingleton (π_ 2 Y y₀) :=
        subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace 2 B b₀ y₀ le_rfl
      let iL : C(P, P × Y) := ⟨fun L ↦ (L, y₀), continuous_id.prodMk continuous_const⟩
      have hiL_bij : Function.Bijective
          (HomotopyGroup.map (N := Fin 2) (x := L₀) iL rfl) := by
        let eProd := HomotopyGroup.prodMulEquiv (N := Fin 2) L₀ y₀
        have hcomp : eProd ∘ HomotopyGroup.map (N := Fin 2) (x := L₀) iL rfl =
            fun a ↦ (a, 1) := funext fun a ↦ by
          simp only [Function.comp_apply, eProd, HomotopyGroup.prodMulEquiv_apply,
            HomotopyGroup.prodEquiv_apply]
          refine Prod.ext ?_ (hSubY2.elim _ _)
          rw [HomotopyGroup.map_comp_apply]
          exact (HomotopyGroup.map_congr (ContinuousMap.ext fun _ ↦ rfl) _ _ a).trans
            (HomotopyGroup.map_id_apply a)
        have hbi : Function.Bijective (fun a : π_ 2 P L₀ ↦ (a, (1 : π_ 2 Y y₀))) :=
          ⟨fun _ _ h ↦ congrArg Prod.fst h, fun p ↦ ⟨p.1, Prod.ext rfl (hSubY2.elim _ _)⟩⟩
        exact (Function.Bijective.of_comp_iff' eProd.bijective _).1 (hcomp.symm ▸ hbi)
      let gP : C(P, complexBU) := grassmannToComplexBU (r := 1) (N := N + 1) (by omega)
      have hgiL_hom : (g.comp iL).Homotopic gP := by
        have hEq : g.comp iL =
            (grassmannToComplexBU (by omega : 1 + N ≤ (N + 1) + 2 * N)).comp
              ⟨fun L ↦ blockSum L (πY y₀),
                (continuous_blockSum (𝕜 := ℂ)).comp (continuous_id.prodMk continuous_const)⟩ :=
          ContinuousMap.ext fun _ ↦ rfl
        rw [hEq]
        exact homotopic_grassmannToComplexBU_blockSum_const (by omega) (by omega)
          (ContinuousMap.id P) (πY y₀)
      let inc1 : C(buStage 1, P) :=
        ⟨ambientInclusion (by omega : 2 ≤ N + 1), continuous_ambientInclusion _⟩
      have hSurjInc : Function.Surjective
          (HomotopyGroup.map (N := Fin 2) (x := buStageBase 1) (gP.comp inc1) rfl) := by
        have hHom1 : (gP.comp inc1).Homotopic (buStageToComplexBU 1).hom := by
          rw [← grassmannToComplexBU_one_two_eq]
          exact homotopic_grassmannToComplexBU_ambientInclusion (by omega : 1 ≤ 2) (by omega)
        exact surjective_of_homotopy hHom1 2
          ((isNConnected_buStageToComplexBU (n := 1) le_rfl).surjective 2 (by omega)
            (buStageBase 1))
      have hSurjP0 : Function.Surjective
          (HomotopyGroup.map (N := Fin 2) (x := inc1 (buStageBase 1)) gP rfl) := by
        have hcomp : HomotopyGroup.map (N := Fin 2) (x := inc1 (buStageBase 1)) gP rfl ∘
            HomotopyGroup.map (N := Fin 2) (x := buStageBase 1) inc1 rfl =
          HomotopyGroup.map (N := Fin 2) (x := buStageBase 1) (gP.comp inc1) rfl := by
          rw [HomotopyGroup.map_comp_map]
        exact Function.Surjective.of_comp (hcomp.symm ▸ hSurjInc)
      have hSurjP : Function.Surjective (HomotopyGroup.map (N := Fin 2) (x := L₀) gP rfl) :=
        (ContinuousMap.surjective_map_iff_of_path gP
          (PathConnectedSpace.somePath (inc1 (buStageBase 1)) L₀)).1 hSurjP0
      have hBijP : Function.Bijective (HomotopyGroup.map (N := Fin 2) (x := L₀) gP rfl) := by
        let eDom : Additive (π_ 2 P L₀) ≃+ ℤ :=
          ((HomotopyGroup.homeomorphMulEquivOfEq (N := Fin 2) eP rfl).symm.trans
            (grassmannPiMulEquivUnitary (n := 1) (q := N) (k := 0) (by omega))).toAdditive.trans
            (homotopyGroupOddUnitaryEquivInt (m := 0) (n := 1) (by omega))
        let γ := PathConnectedSpace.somePath (gP L₀) complexBUBase
        let eCod : Additive (π_ 2 complexBU (gP L₀)) ≃+ ℤ :=
          (TauCeti.homotopyGroupMulEquivOfPath (N := Fin 2) γ).toAdditive.trans
            (homotopyGroupEvenComplexBUEquivInt 0)
        let φ : ℤ →+ ℤ :=
          (eCod.toAddMonoidHom.comp
            (HomotopyGroup.mapHom (N := Fin 2) (x := L₀) gP rfl).toAdditive)
            |>.comp eDom.symm.toAddMonoidHom
        have hSurjφ : Function.Surjective φ :=
          eCod.surjective.comp (hSurjP.comp eDom.symm.surjective)
        have hBijφ := bijective_int_addMonoidHom_of_surjective φ hSurjφ
        have hEq : HomotopyGroup.map (N := Fin 2) (x := L₀) gP rfl =
            Additive.toMul ∘ eCod.symm ∘ φ ∘ eDom ∘ Additive.ofMul := funext fun a ↦ by
          simp [φ]
        rw [hEq]
        exact Additive.toMul.bijective.comp
          (eCod.symm.bijective.comp (hBijφ.comp (eDom.bijective.comp Additive.ofMul.bijective)))
      have hBijComp : Function.Bijective
          (HomotopyGroup.map (N := Fin 2) (x := L₀) (g.comp iL) rfl) :=
        bijective_of_homotopy hgiL_hom 2 hBijP
      have hEqComp : HomotopyGroup.map (N := Fin 2) g (rfl : g (L₀, y₀) = _) ∘
          HomotopyGroup.map (N := Fin 2) (x := L₀) iL rfl =
          HomotopyGroup.map (N := Fin 2) (x := L₀) (g.comp iL) rfl := by
        rw [HomotopyGroup.map_comp_map]
      exact (Function.Bijective.of_comp_iff _ hiL_bij).1 (hEqComp.symm ▸ hBijComp)
    · have : Nontrivial (Fin (r' + 2)) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
      have hSubU1 : Subsingleton (π_ (r' + 2) (unitaryGroup (Fin 1) ℂ) 1) :=
        (HomotopyGroup.homeomorphEquivOfEq (N := Fin (r' + 2)) unitaryOneHomeomorphCircle
          rfl).subsingleton
      have hSubP : Subsingleton (π_ (r' + 3) P L₀) :=
        ((HomotopyGroup.homeomorphMulEquivOfEq (N := Fin (r' + 3)) eP rfl).symm.trans
          (grassmannPiMulEquivUnitary (n := 1) (q := N) (k := r' + 1)
            (by omega))).toEquiv.subsingleton
      let iY : C(Y, P × Y) := ⟨fun y ↦ (L₀, y), continuous_const.prodMk continuous_id⟩
      have hiY_bij : Function.Bijective
          (HomotopyGroup.map (N := Fin (r' + 3)) (x := y₀) iY rfl) := by
        let eProd := HomotopyGroup.prodMulEquiv (N := Fin (r' + 3)) L₀ y₀
        have hcomp : eProd ∘ HomotopyGroup.map (N := Fin (r' + 3)) (x := y₀) iY rfl =
            fun b ↦ (1, b) := funext fun b ↦ by
          simp only [Function.comp_apply, eProd, HomotopyGroup.prodMulEquiv_apply,
            HomotopyGroup.prodEquiv_apply]
          refine Prod.ext (hSubP.elim _ _) ?_
          dsimp only
          rw [HomotopyGroup.map_comp_apply]
          exact (HomotopyGroup.map_congr (ContinuousMap.ext fun _ ↦ rfl) _ _ b).trans
            (HomotopyGroup.map_id_apply b)
        have hbi : Function.Bijective (fun b : π_ (r' + 3) Y y₀ ↦ ((1 : π_ (r' + 3) P L₀), b)) :=
          ⟨fun _ _ h ↦ congrArg Prod.snd h, fun p ↦ ⟨p.2, Prod.ext (hSubP.elim _ _) rfl⟩⟩
        exact (Function.Bijective.of_comp_iff' eProd.bijective _).1 (hcomp.symm ▸ hbi)
      have hgiY_hom : (g.comp iY).Homotopic ((buStageToComplexBU N).hom.comp πY.hom) := by
        rw [← grassmannToComplexBU_buStage_eq N]
        exact homotopic_grassmannToComplexBU_blockSum_const_left (by omega) (by omega) L₀ πY.hom
      have hBijBU : Function.Bijective
          (HomotopyGroup.map (N := Fin (r' + 3)) (x := y₀)
            ((buStageToComplexBU N).hom.comp πY.hom) rfl) := by
        have hEq : HomotopyGroup.map (N := Fin (r' + 3)) (x := y₀)
              ((buStageToComplexBU N).hom.comp πY.hom) rfl =
            HomotopyGroup.map (N := Fin (r' + 3)) (x := πY y₀) (buStageToComplexBU N).hom rfl ∘
            HomotopyGroup.map (N := Fin (r' + 3)) (x := y₀) πY.hom rfl := by
          rw [HomotopyGroup.map_comp_map]
        rw [hEq]
        have h1 : Function.Bijective (HomotopyGroup.map (N := Fin (r' + 3)) (x := πY y₀)
            (buStageToComplexBU N).hom rfl) :=
          ⟨(isNConnected_buStageToComplexBU hN1).injective (r' + 3) (by omega) (πY y₀),
           (isNConnected_buStageToComplexBU hN1).surjective (r' + 3) (by omega) (πY y₀)⟩
        exact h1.comp (bijective_homotopyGroupMap_nConnectedCoverProj 2 B b₀ y₀ rfl (by omega))
      have hBijComp : Function.Bijective
          (HomotopyGroup.map (N := Fin (r' + 3)) (x := y₀) (g.comp iY) rfl) :=
        bijective_of_homotopy hgiY_hom (r' + 3) hBijBU
      have hEqComp : HomotopyGroup.map (N := Fin (r' + 3)) g (rfl : g (L₀, y₀) = _) ∘
          HomotopyGroup.map (N := Fin (r' + 3)) (x := y₀) iY rfl =
          HomotopyGroup.map (N := Fin (r' + 3)) (x := y₀) (g.comp iY) rfl := by
        rw [HomotopyGroup.map_comp_map]
      exact (Function.Bijective.of_comp_iff _ hiY_bij).1 (hEqComp.symm ▸ hBijComp)
  have hgConn : g.IsNConnected (2 * N) :=
    ⟨fun z ↦ ⟨(L₀, y₀), PathConnectedSpace.joined _ z⟩,
     fun r hr p ↦ (ContinuousMap.injective_map_iff_of_path g
       (PathConnectedSpace.somePath (L₀, y₀) p)).1 (hgBij r (le_of_lt hr)).1,
     fun r hr p ↦ (ContinuousMap.surjective_map_iff_of_path g
       (PathConnectedSpace.somePath (L₀, y₀) p)).1 (hgBij r hr).2⟩
  have hP_fin (a : ℕ) : Module.Finite K
      (((singularHomologyFunctor (ModuleCat.{0} K) a).obj (ModuleCat.of K K)).obj P) :=
    (TopCat.finite_singularCohomology_iff P a).1
      (TauCeti.finiteGrassmannian.finite_singularCohomology (k := 1) (n := N + 1) K
        (ModuleCat.of K K) a)
  have hP_rank (a : ℕ) : Module.finrank K
      (((singularHomologyFunctor (ModuleCat.{0} K) a).obj (ModuleCat.of K K)).obj P) =
      if Even a ∧ a ≤ 2 * N then 1 else 0 := by
    let eCP := ((singularHomologyFunctor (ModuleCat.{0} K) a).obj (ModuleCat.of K K)).mapIso
      (TopCat.isoOfHomeo (X := TopCat.of (ComplexProjectiveSpace N)) (Y := P)
        (ComplexProjectiveSpace.grassmannianHomeomorph N))
    rw [← eCP.toLinearEquiv.finrank_eq, ← TopCat.finrank_singularCohomology (k := K)
      (TopCat.of (ComplexProjectiveSpace N)) a]
    exact ComplexProjectiveSpace.finrank_singularCohomology K a
  have hBU_fin (m : ℕ) : Module.Finite K
      (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).obj complexBU) :=
    (TopCat.finite_singularCohomology_iff complexBU m).1
      (finite_singularCohomology_complexBU K (ModuleCat.of K K) m)
  have hBU_rank (m : ℕ) : Module.finrank K
      (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).obj complexBU) =
      pEven m := by
    rcases Nat.even_or_odd m with ⟨j, rfl⟩ | hm
    · rw [← two_mul, pEven_two_mul]
      exact finrank_singularHomology_complexBU K j
    · rw [pEven_of_odd hm]
      have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} K) m).obj
          (ModuleCat.of K K)).obj complexBU) :=
        ModuleCat.isZero_iff_subsingleton.1 (isZero_singularHomology_complexBU_of_odd K hm)
      exact Module.finrank_zero_of_subsingleton
  have hKunneth (m : ℕ) (hm : m < 2 * N) :
      Nonempty (ModuleCat.of K (DirectSum ((fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {m}) fun i ↦
          TensorProduct K
            (((singularHomologyFunctor (ModuleCat.{0} K) i.1.1).obj (ModuleCat.of K K)).obj P)
            (((singularHomologyFunctor (ModuleCat.{0} K) i.1.2).obj (ModuleCat.of K K)).obj Y)) ≅
        ((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).obj complexBU) := by
    have hIsoG : IsIso (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).map
        (TopCat.ofHom g : P ⊗ Y ⟶ complexBU)) := hgConn.isIso_singularHomologyMap K hm
    exact ⟨(ModuleCat.coprodIsoDirectSum fun i : ((fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {m}) ↦
        ((singularHomologyFunctor (ModuleCat.{0} K) i.1.1).obj (ModuleCat.of K K)).obj P ⊗
        ((singularHomologyFunctor (ModuleCat.{0} K) i.1.2).obj (ModuleCat.of K K)).obj Y).symm ≪≫
      TopCat.singularHomologyKunnethUnitIso P Y m ≪≫
      @asIso _ _ _ _ _ hIsoG⟩
  have hY_fin (m : ℕ) (hm : m < 2 * N) : Module.Finite K
      (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).obj Y) := by
    obtain ⟨eK⟩ := hKunneth m hm
    have : Module.Finite K
        (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).obj complexBU) :=
      hBU_fin m
    have hFinDS : Module.Finite K (DirectSum ((fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {m}) fun i ↦
        TensorProduct K
          (((singularHomologyFunctor (ModuleCat.{0} K) i.1.1).obj (ModuleCat.of K K)).obj P)
          (((singularHomologyFunctor (ModuleCat.{0} K) i.1.2).obj (ModuleCat.of K K)).obj Y)) :=
      Module.Finite.equiv eK.symm.toLinearEquiv
    let Mfun : ((fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {m}) → Type := fun i ↦
      TensorProduct K
        (((singularHomologyFunctor (ModuleCat.{0} K) i.1.1).obj (ModuleCat.of K K)).obj P)
        (((singularHomologyFunctor (ModuleCat.{0} K) i.1.2).obj (ModuleCat.of K K)).obj Y)
    let idx0 : (fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {m} := ⟨(0, m), zero_add m⟩
    have hSurj : Function.Surjective (DirectSum.component K _ Mfun idx0) := fun v ↦
      ⟨DirectSum.lof K _ Mfun idx0 v, by rw [DirectSum.component.of, dite_eq_left rfl]⟩
    have hFinTen : Module.Finite K (TensorProduct K
        (((singularHomologyFunctor (ModuleCat.{0} K) 0).obj (ModuleCat.of K K)).obj P)
        (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).obj Y)) :=
      Module.Finite.of_surjective (DirectSum.component K _ Mfun idx0) hSurj
    have hP0_rank : Module.finrank K
        (((singularHomologyFunctor (ModuleCat.{0} K) 0).obj (ModuleCat.of K K)).obj P) = 1 := by
      rw [hP_rank 0, ite_eq_left ⟨Even.zero, Nat.zero_le _⟩]
    have : Module.Finite K
        (((singularHomologyFunctor (ModuleCat.{0} K) 0).obj (ModuleCat.of K K)).obj P) := hP_fin 0
    let eP0 : (((singularHomologyFunctor (ModuleCat.{0} K) 0).obj (ModuleCat.of K K)).obj P) ≃ₗ[K]
        K := LinearEquiv.ofFinrankEq _ _ (hP0_rank.trans (Module.finrank_self K).symm)
    let eTen : TensorProduct K
        (((singularHomologyFunctor (ModuleCat.{0} K) 0).obj (ModuleCat.of K K)).obj P)
        (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).obj Y) ≃ₗ[K]
        (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).obj Y) :=
      (LinearEquiv.rTensor _ eP0).trans (TensorProduct.lid K _)
    exact Module.Finite.equiv eTen
  have hConv (m : ℕ) (hm : m < 2 * N) :
      pEven m = ∑ a ∈ Finset.range (m + 1),
        (if Even a then
          Module.finrank K
            (((singularHomologyFunctor (ModuleCat.{0} K) (m - a)).obj (ModuleCat.of K K)).obj Y)
         else 0) := by
    obtain ⟨eK⟩ := hKunneth m hm
    let eIdx : ((fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {m}) ≃ Finset.range (m + 1) :=
      { toFun := fun i ↦ ⟨i.1.1, Finset.mem_range.2 (by have hi : i.1.1 + i.1.2 = m := i.2; omega)⟩
        invFun := fun a ↦ ⟨(a.1, m - a.1), by
          change a.1 + (m - a.1) = m
          have ha := Finset.mem_range.1 a.2
          omega⟩
        left_inv := fun i ↦ Subtype.ext (Prod.ext rfl (by
          change m - i.1.1 = i.1.2
          have hi : i.1.1 + i.1.2 = m := i.2
          omega))
        right_inv := fun a ↦ Subtype.ext rfl }
    have : Fintype ((fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {m}) := Fintype.ofEquiv _ eIdx.symm
    have hFinAll : ∀ i : ((fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {m}), Module.Finite K (TensorProduct K
        (((singularHomologyFunctor (ModuleCat.{0} K) i.1.1).obj (ModuleCat.of K K)).obj P)
        (((singularHomologyFunctor (ModuleCat.{0} K) i.1.2).obj (ModuleCat.of K K)).obj Y)) :=
      fun i ↦ by
        have := hP_fin i.1.1
        have := hY_fin i.1.2 (by have hi : i.1.1 + i.1.2 = m := i.2; omega)
        infer_instance
    rw [← hBU_rank m, ← eK.toLinearEquiv.finrank_eq, Module.finrank_directSum,
      ← Finset.sum_coe_sort (Finset.range (m + 1))]
    refine Fintype.sum_equiv eIdx _ _ fun i ↦ ?_
    have hi : i.1.1 + i.1.2 = m := i.2
    have hsub : m - i.1.1 = i.1.2 := by omega
    rw [Module.finrank_tensorProduct, hP_rank i.1.1]
    have hle : i.1.1 ≤ 2 * N := by omega
    simp only [eIdx, Equiv.coe_fn_mk, hle, and_true]
    split_ifs
    · rw [one_mul]
      exact congrArg (fun d ↦ Module.finrank K
        (((singularHomologyFunctor (ModuleCat.{0} K) d).obj (ModuleCat.of K K)).obj Y)) hsub.symm
    · simp
  have hY_rank : Module.finrank K
      (((singularHomologyFunctor (ModuleCat.{0} K) k).obj (ModuleCat.of K K)).obj Y) =
      pEvenGe4 k := by
    rcases k with _ | _ | k'
    · have h0 := hConv 0 (by omega)
      simpa [pEven_zero, pEvenGe4_zero] using h0.symm
    · have h1 := hConv 1 (by omega)
      have hOdd1 : ¬ Even 1 := by decide
      have h0 : Module.finrank K
          (((singularHomologyFunctor (ModuleCat.{0} K) 1).obj (ModuleCat.of K K)).obj Y) = 0 := by
        simpa [pEven_one, Finset.sum_range_succ, hOdd1] using h1.symm
      rw [h0, pEvenGe4_one]
    · have hA := hConv (k' + 2) (by omega)
      have hB := hConv k' (by omega)
      have hSplit :
          ∑ a ∈ Finset.range (k' + 2 + 1),
            (if Even a then
              Module.finrank K
                (((singularHomologyFunctor (ModuleCat.{0} K) (k' + 2 - a)).obj
                  (ModuleCat.of K K)).obj Y)
             else 0) =
          Module.finrank K
            (((singularHomologyFunctor (ModuleCat.{0} K) (k' + 2)).obj (ModuleCat.of K K)).obj Y) +
          ∑ a ∈ Finset.range (k' + 1),
            (if Even a then
              Module.finrank K
                (((singularHomologyFunctor (ModuleCat.{0} K) (k' - a)).obj
                  (ModuleCat.of K K)).obj Y)
             else 0) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hOdd1 : ¬ Even 1 := by decide
        simp only [Even.zero, ↓reduceIte, hOdd1, Nat.sub_zero, add_zero]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hEv : Even (a + 1 + 1) ↔ Even a :=
          ⟨fun ⟨t, ht⟩ ↦ ⟨t - 1, by omega⟩, fun ⟨t, ht⟩ ↦ ⟨t + 1, by omega⟩⟩
        have hSub : k' + 2 - (a + 1 + 1) = k' - a := by omega
        rw [hSub]
        simp only [hEv]
      rw [hSplit, ← hB, pEven_eq_pEvenGe4_add k'] at hA
      change Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) (k' + 2)).obj
        (ModuleCat.of K K)).obj Y) = pEvenGe4 (k' + 2)
      omega
  have hIsoU : IsIso
      (((singularHomologyFunctor (ModuleCat.{0} K) k).obj (ModuleCat.of K K)).map u) :=
    huN.isIso_singularHomologyMap K (by omega)
  let eU := @asIso _ _ _ _ _ hIsoU
  have := hY_fin k (by omega)
  exact ⟨Module.Finite.equiv eU.toLinearEquiv, eU.toLinearEquiv.finrank_eq.symm.trans hY_rank⟩

end ComplexBSUHomology

/-! ### Section 2: Betti Upper Bounds on `adamsFiber q hq` and `adamsFiberCover q hq` -/

section AdamsFiberBettiBounds

private lemma simplyConnectedSpace_complexBU : SimplyConnectedSpace complexBU := by
  have : PathConnectedSpace complexBU := pathConnectedSpace_complexBU
  have : Subsingleton (π_ 1 complexBU complexBUBase) := subsingleton_pi1_complexBU
  have : Subsingleton (FundamentalGroup complexBU complexBUBase) :=
    HomotopyGroup.pi1EquivFundamentalGroup.symm.subsingleton
  exact TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup complexBUBase

/-- **Homology Rank Bound for `adamsFiber q hq`**: for every `q ≥ 2`, field `K`, and degree `n`,
`H_n(adamsFiber q hq; K)` is finite-dimensional with
`dim_K H_n(adamsFiber q hq; K) ≤ adamsFiberBetti n` (`\label{thm:sct-cbb-fiber-betti}`). -/
theorem finite_and_finrank_singularHomology_adamsFiber (q : ℕ) (hq : 2 ≤ q)
    (K : Type) [Field K] (n : ℕ) :
    Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) n).obj
        (ModuleCat.of K K)).obj (adamsFiber q hq)) ∧
      Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) n).obj
          (ModuleCat.of K K)).obj (adamsFiber q hq)) ≤ adamsFiberBetti n := by
  have : SimplyConnectedSpace complexBU := simplyConnectedSpace_complexBU
  have hp : TauCeti.TopCat.serreFibrations (adamsFiberProj q hq) :=
    TopCat.Hom.serreFibrations_homotopyFiberProj (adamsPsiSubOne q hq) complexBUBase
  let eFib : (adamsFiberProj q hq).fiber complexBUBase ≃ₜ Ω complexBU complexBUBase :=
    (TopCat.Hom.homotopyFiberFiberHomeomorph (adamsPsiSubOne q hq) complexBUBase).trans
      { toFun := fun γ ↦ γ.cast (adamsPsiSubOne_base q hq).symm (adamsPsiSubOne_base q hq).symm
        invFun := fun γ ↦ γ.cast (adamsPsiSubOne_base q hq) (adamsPsiSubOne_base q hq)
        left_inv := fun _ ↦ Path.ext rfl
        right_inv := fun _ ↦ Path.ext rfl
        continuous_toFun := continuous_induced_rng.2 continuous_induced_dom
        continuous_invFun := continuous_induced_rng.2 continuous_induced_dom }
  have hB_fin (a : ℕ) : Module.Finite K
      (((singularHomologyFunctor (ModuleCat.{0} K) a).obj (ModuleCat.of K K)).obj complexBU) :=
    (TopCat.finite_singularCohomology_iff complexBU a).1
      (finite_singularCohomology_complexBU K (ModuleCat.of K K) a)
  have hB_rank (a : ℕ) : Module.finrank K
      (((singularHomologyFunctor (ModuleCat.{0} K) a).obj (ModuleCat.of K K)).obj complexBU) =
      pEven a := by
    rcases Nat.even_or_odd a with ⟨j, rfl⟩ | ha
    · rw [← two_mul, pEven_two_mul]
      exact finrank_singularHomology_complexBU K j
    · rw [pEven_of_odd ha]
      have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} K) a).obj
          (ModuleCat.of K K)).obj complexBU) :=
        ModuleCat.isZero_iff_subsingleton.1 (isZero_singularHomology_complexBU_of_odd K ha)
      exact Module.finrank_zero_of_subsingleton
  have hF_bound (b : ℕ) : Module.Finite K
      (((singularHomologyFunctor (ModuleCat.{0} K) b).obj (ModuleCat.of K K)).obj
        ((adamsFiberProj q hq).fiber complexBUBase)) ∧
      Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) b).obj (ModuleCat.of K K)).obj
        ((adamsFiberProj q hq).fiber complexBUBase)) ≤ qOdd b := by
    obtain ⟨hfin, hle⟩ := finite_and_finrank_singularHomology_loopComplexBU K b
    let eH := ((singularHomologyFunctor (ModuleCat.{0} K) b).obj (ModuleCat.of K K)).mapIso
      (TopCat.isoOfHomeo (X := (adamsFiberProj q hq).fiber complexBUBase)
        (Y := TopCat.of (Ω complexBU complexBUBase)) eFib)
    exact ⟨Module.Finite.equiv eH.symm.toLinearEquiv,
      (eH.toLinearEquiv.finrank_eq).symm ▸ hle⟩
  obtain ⟨hfin, hle⟩ := finite_and_finrank_singularHomology_total_le_sum hp complexBUBase K n
    (fun a _ ↦ hB_fin a) (fun b _ ↦ (hF_bound b).1)
  refine ⟨hfin, hle.trans ?_⟩
  exact Finset.sum_le_sum fun a _ ↦ by
    rw [hB_rank a]
    exact Nat.mul_le_mul_left _ (hF_bound (n - a)).2

private lemma pathConnectedSpace_total_of_serreFibrations {E B : TopCat.{0}} {p : E ⟶ B}
    (hp : TauCeti.TopCat.serreFibrations p) [PathConnectedSpace B] (b₀ : B)
    [PathConnectedSpace (p.fiber b₀)] : PathConnectedSpace E := by
  obtain ⟨f₀⟩ : Nonempty (p.fiber b₀) := inferInstance
  refine ⟨⟨f₀.1⟩, fun a b ↦ ?_⟩
  have hJoin (x : E) : Joined f₀.1 x := by
    obtain ⟨γ⟩ := PathConnectedSpace.joined (p x) b₀
    obtain ⟨L, hL0, hL⟩ := TauCeti.TopCat.exists_path_lift_of_mem_serreFibrations hp (e := x) γ
    have hL1 : L 1 ∈ p ⁻¹' ({b₀} : Set B) := by
      change p (L 1) = b₀
      rw [← Function.comp_apply (f := p), hL]
      exact γ.target
    have hJ1 : Joined x (L 1) := ⟨⟨L, hL0, rfl⟩⟩
    have hJ2 : Joined f₀.1 (L 1) :=
      (PathConnectedSpace.joined f₀ ⟨L 1, hL1⟩).map continuous_subtype_val
    exact hJ2.trans hJ1.symm
  exact (hJoin a).symm.trans (hJoin b)

private lemma pathConnectedSpace_loopSpace_of_simplyConnected {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) : PathConnectedSpace (Ω X x) := by
  have hSub : Subsingleton (π_ 1 X x) :=
    HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton
  refine ⟨⟨Path.refl x⟩, fun γ₁ γ₂ ↦ ?_⟩
  have hJoin (γ : Ω X x) : Joined (Path.refl x) γ := by
    let e := GenLoop.homeomorphOfUnique (Fin 1) (X := X) (x := x)
    have hEq : (⟦e.symm (Path.refl x)⟧ : π_ 1 X x) = ⟦e.symm γ⟧ := hSub.elim _ _
    have hJ := (GenLoop.homotopic_iff_joined.1 (Quotient.exact hEq)).map e.continuous
    simpa using hJ
  exact (hJoin γ₁).symm.trans (hJoin γ₂)

/-- **Homology Rank Bound for `adamsFiberCover q hq`**: for every `q ≥ 2`, field `K`, and
degree `n`, `H_n(adamsFiberCover q hq; K)` is finite-dimensional with
`dim_K H_n(adamsFiberCover q hq; K) ≤ adamsFiberCoverBetti n`
(`\label{thm:sct-cbb-cover-betti}`). -/
theorem finite_and_finrank_singularHomology_adamsFiberCover (q : ℕ) (hq : 2 ≤ q)
    (K : Type) [Field K] (n : ℕ) :
    Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) n).obj
        (ModuleCat.of K K)).obj (adamsFiberCover q hq)) ∧
      Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) n).obj
          (ModuleCat.of K K)).obj (adamsFiberCover q hq)) ≤ adamsFiberCoverBetti n := by
  have : PathConnectedSpace complexBU := pathConnectedSpace_complexBU
  obtain ⟨φSU', hcommSU, hbaseSU', -, -⟩ :=
    exists_nConnectedCoverMap 2 complexBUBase complexBUBase (adamsPsiSubOne q hq)
      (adamsPsiSubOne_base q hq)
  let φSU : complexBSU ⟶ complexBSU := φSU'
  have hbaseSU : φSU complexBSUBase = complexBSUBase := hbaseSU'
  let F_SU : TopCat.{0} := TopCat.of (MappingPathFiber φSU.hom (φSU complexBSUBase))
  let fSU₀ : F_SU := (TopCat.Hom.homotopyFiberBasepoint φSU complexBSUBase).1
  let pSU : F_SU ⟶ complexBSU := φSU.homotopyFiberProj complexBSUBase
  have hpSU : TauCeti.TopCat.serreFibrations pSU :=
    TopCat.Hom.serreFibrations_homotopyFiberProj φSU complexBSUBase
  let eFibSU : pSU.fiber complexBSUBase ≃ₜ Ω complexBSU complexBSUBase :=
    (TopCat.Hom.homotopyFiberFiberHomeomorph φSU complexBSUBase).trans
      { toFun := fun γ ↦ γ.cast hbaseSU.symm hbaseSU.symm
        invFun := fun γ ↦ γ.cast hbaseSU hbaseSU
        left_inv := fun _ ↦ Path.ext rfl
        right_inv := fun _ ↦ Path.ext rfl
        continuous_toFun := continuous_induced_rng.2 continuous_induced_dom
        continuous_invFun := continuous_induced_rng.2 continuous_induced_dom }
  have hFSU_bound : Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) n).obj
        (ModuleCat.of K K)).obj F_SU) ∧
      Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) n).obj
          (ModuleCat.of K K)).obj F_SU) ≤ adamsFiberCoverBetti n := by
    have hFib (b : ℕ) : Module.Finite K
        (((singularHomologyFunctor (ModuleCat.{0} K) b).obj (ModuleCat.of K K)).obj
          (pSU.fiber complexBSUBase)) ∧
        Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) b).obj
          (ModuleCat.of K K)).obj (pSU.fiber complexBSUBase)) ≤ qOddGe3 b := by
      obtain ⟨hfin, hle⟩ := finite_and_finrank_singularHomology_loopComplexBSU K b
      let eH := ((singularHomologyFunctor (ModuleCat.{0} K) b).obj (ModuleCat.of K K)).mapIso
        (TopCat.isoOfHomeo (X := pSU.fiber complexBSUBase)
          (Y := TopCat.of (Ω complexBSU complexBSUBase)) eFibSU)
      exact ⟨Module.Finite.equiv eH.symm.toLinearEquiv,
        (eH.toLinearEquiv.finrank_eq).symm ▸ hle⟩
    obtain ⟨hfin, hle⟩ := finite_and_finrank_singularHomology_total_le_sum hpSU complexBSUBase K n
      (fun a _ ↦ (finite_and_finrank_singularHomology_complexBSU K a).1)
      (fun b _ ↦ (hFib b).1)
    refine ⟨hfin, hle.trans ?_⟩
    exact Finset.sum_le_sum fun a _ ↦ by
      rw [(finite_and_finrank_singularHomology_complexBSU K a).2]
      exact Nat.mul_le_mul_left _ (hFib (n - a)).2
  have : T2Space F_SU := by
    have : T2Space C(I, complexBSU) := ⟨fun f g hfg ↦ by
      obtain ⟨t, ht⟩ : ∃ t : I, f t ≠ g t := by
        by_contra hall; push Not at hall; exact hfg (ContinuousMap.ext hall)
      obtain ⟨U, V, hUo, hVo, hfU, hgV, hUV⟩ := t2_separation ht
      exact ⟨(fun h : C(I, complexBSU) ↦ h t) ⁻¹' U, (fun h : C(I, complexBSU) ↦ h t) ⁻¹' V,
        hUo.preimage (continuous_eval_const t),
        hVo.preimage (continuous_eval_const t), hfU, hgV, hUV.preimage _⟩⟩
    change T2Space (MappingPathFiber φSU.hom (φSU complexBSUBase))
    infer_instance
  have : PathConnectedSpace (Ω complexBSU complexBSUBase) :=
    pathConnectedSpace_loopSpace_of_simplyConnected complexBSUBase
  have : PathConnectedSpace (pSU.fiber complexBSUBase) :=
    eFibSU.symm.surjective.pathConnectedSpace eFibSU.symm.continuous
  have : PathConnectedSpace F_SU := pathConnectedSpace_total_of_serreFibrations hpSU complexBSUBase
  have hSubBSU2 : Subsingleton (π_ 2 complexBSU complexBSUBase) :=
    subsingleton_homotopyGroup_nConnectedCover 2 complexBU complexBUBase (by omega) le_rfl
  have hSubFSU1 : Subsingleton (π_ 1 F_SU fSU₀) := by
    have hSubOpt : Subsingleton (HomotopyGroup (Option (Fin 1)) complexBSU complexBSUBase) :=
      (HomotopyGroup.congrEquiv (finSuccEquiv 1)).symm.subsingleton
    have hSubOpt2 : Subsingleton
        (HomotopyGroup (Option (Fin 1)) complexBSU (φSU complexBSUBase)) := by
      rw [hbaseSU]; exact hSubOpt
    have hSurj2 : Function.Surjective (HomotopyGroup.map (N := Option (Fin 1)) φSU.hom
        (rfl : φSU complexBSUBase = _)) := fun z ↦ ⟨⟦GenLoop.const⟧, hSubOpt2.elim _ _⟩
    have hSubBSU1 : Subsingleton (π_ 1 complexBSU complexBSUBase) :=
      HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton
    refine ⟨fun a b ↦ ?_⟩
    have ha : a = ⟦GenLoop.const⟧ :=
      TopCat.Hom.eq_const_of_homotopyGroupMap_homotopyFiberProj_eq_const
        φSU complexBSUBase hSurj2 (hSubBSU1.elim _ _)
    have hb : b = ⟦GenLoop.const⟧ :=
      TopCat.Hom.eq_const_of_homotopyGroupMap_homotopyFiberProj_eq_const
        φSU complexBSUBase hSurj2 (hSubBSU1.elim _ _)
    exact ha.trans hb.symm
  have hProjBase : complexBSUProj complexBSUBase = complexBUBase :=
    nConnectedCoverProj_nConnectedCoverBasepoint 2 complexBU complexBUBase
  have hSqMap : complexBSUProj.hom.comp φSU.hom =
      (adamsPsiSubOne q hq).hom.comp complexBSUProj.hom :=
    congrArg TopCat.Hom.hom hcommSU
  have hEndPt : complexBSUProj (φSU complexBSUBase) = adamsPsiSubOne q hq complexBUBase := by
    rw [hbaseSU, hProjBase, adamsPsiSubOne_base q hq]
  let ψ : F_SU ⟶ adamsFiber q hq :=
    TopCat.ofHom (MappingPathFiber.map complexBSUProj.hom complexBSUProj.hom hSqMap hEndPt)
  have hψBase : ψ fSU₀ = adamsFiberBase q hq := Subtype.ext <| by
    have h1 := TopCat.Hom.homotopyFiberBasepoint_val φSU complexBSUBase
    have h2 := TopCat.Hom.homotopyFiberBasepoint_val (adamsPsiSubOne q hq) complexBUBase
    change (MappingPathFiber.map complexBSUProj.hom complexBSUProj.hom hSqMap hEndPt fSU₀).val =
      (TopCat.Hom.homotopyFiberBasepoint (adamsPsiSubOne q hq) complexBUBase).1.val
    rw [MappingPathFiber.map_val]
    change (complexBSUProj fSU₀.val.1, complexBSUProj.hom.comp fSU₀.val.2) =
      (TopCat.Hom.homotopyFiberBasepoint (adamsPsiSubOne q hq) complexBUBase).1.val
    rw [h1, h2]
    exact Prod.ext hProjBase (ContinuousMap.ext fun _ ↦ hEndPt)
  have hCommSq : CommSq ψ pSU (adamsFiberProj q hq) complexBSUProj :=
    ⟨TopCat.hom_ext <| ContinuousMap.ext fun p ↦ by
      change TopCat.Hom.homotopyFiberProj (adamsPsiSubOne q hq) complexBUBase
          (MappingPathFiber.map complexBSUProj.hom complexBSUProj.hom hSqMap hEndPt p) =
        complexBSUProj (TopCat.Hom.homotopyFiberProj φSU complexBSUBase p)
      rw [TopCat.Hom.homotopyFiberProj_apply, TopCat.Hom.homotopyFiberProj_apply]
      exact congrArg Prod.fst (MappingPathFiber.map_val _ _ _ _ p)⟩
  have hψBij : ∀ r : ℕ, 1 < r →
      Function.Bijective (HomotopyGroup.map (N := Fin r) ψ.hom hψBase) := by
    intro r hr
    rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hSubT : Subsingleton (π_ (m + m) (adamsFiber q hq) (adamsFiberBase q hq)) := by
        have hF := (adamsFiber_homotopyGroups q hq (i := m + 1) (by omega)).1
        simpa only [show 2 * (m + 1) - 2 = m + m by omega] using hF
      have hSubOddBU : Subsingleton (π_ (m + m + 1) complexBU complexBUBase) := by
        simpa only [show 2 * m + 1 = m + m + 1 by omega] using
          subsingleton_homotopyGroup_odd_complexBU m
      have hSubOddBSU : Subsingleton (π_ (m + m + 1) complexBSU complexBSUBase) := by
        have hbij := bijective_homotopyGroupMap_nConnectedCoverProj 2 complexBU complexBUBase
          complexBSUBase hProjBase (k := m + m + 1) (by omega)
        exact hbij.1.subsingleton
      have hSubOpt : Subsingleton (HomotopyGroup (Option (Fin (m + m))) complexBSU
          (φSU complexBSUBase)) := by
        rw [hbaseSU]
        exact (HomotopyGroup.congrEquiv (finSuccEquiv (m + m))).symm.subsingleton
      have hSurjOdd : Function.Surjective (HomotopyGroup.map (N := Option (Fin (m + m)))
          φSU.hom (rfl : φSU complexBSUBase = _)) :=
        fun z ↦ ⟨⟦GenLoop.const⟧, hSubOpt.elim _ _⟩
      have hProjZero : ∀ c : π_ (m + m) F_SU fSU₀,
          HomotopyGroup.map (N := Fin (m + m)) pSU.hom
            (Set.mem_singleton_iff.1 (TopCat.Hom.homotopyFiberBasepoint φSU complexBSUBase).2) c =
          ⟦GenLoop.const⟧ := fun c ↦ by
        rcases eq_or_lt_of_le (show 1 ≤ m by omega) with rfl | hm2
        · exact hSubBSU2.elim _ _
        · have hmem : HomotopyGroup.map (N := Option (Fin (m + m - 1))) pSU.hom
              (Set.mem_singleton_iff.1 (TopCat.Hom.homotopyFiberBasepoint φSU complexBSUBase).2)
              (HomotopyGroup.congrEquiv (finSuccEquiv (m + m - 1))
                (HomotopyGroup.congrEquiv (finCongr (show m + m = m + m - 1 + 1 by omega)) c)) ∈
              Set.range _ := ⟨_, rfl⟩
          have hkill := (TopCat.Hom.mem_range_homotopyGroupMap_homotopyFiberProj_iff
            (N := Fin (m + m - 1)) φSU complexBSUBase).1 hmem
          let a := HomotopyGroup.map (N := Fin (m + m)) pSU.hom
            (Set.mem_singleton_iff.1 (TopCat.Hom.homotopyFiberBasepoint φSU complexBSUBase).2) c
          have hkillFin : HomotopyGroup.map (N := Fin (m + m)) φSU.hom hbaseSU a =
              ⟦GenLoop.const⟧ := by
            let e1 := finCongr (show m + m = m + m - 1 + 1 by omega)
            let e2 := finSuccEquiv (m + m - 1)
            have h1 : HomotopyGroup.map (N := Option (Fin (m + m - 1))) φSU.hom rfl
                (HomotopyGroup.congrEquiv e2 (HomotopyGroup.congrEquiv e1 a)) =
                ⟦GenLoop.const⟧ := by
              have hcomm1 : HomotopyGroup.map (N := Option (Fin (m + m - 1))) pSU.hom
                    (Set.mem_singleton_iff.1
                      (TopCat.Hom.homotopyFiberBasepoint φSU complexBSUBase).2)
                    (HomotopyGroup.congrEquiv e2 (HomotopyGroup.congrEquiv e1 c)) =
                  HomotopyGroup.congrEquiv e2 (HomotopyGroup.congrEquiv e1 a) := by
                simp only [a, HomotopyGroup.map_congrEquiv]
              rwa [← hcomm1]
            have h2 : HomotopyGroup.congrEquiv e2
                (HomotopyGroup.congrEquiv e1
                  (HomotopyGroup.map (N := Fin (m + m)) φSU.hom rfl a)) =
                HomotopyGroup.congrEquiv e2 (HomotopyGroup.congrEquiv e1 ⟦GenLoop.const⟧) := by
              rw [← HomotopyGroup.map_congrEquiv, ← HomotopyGroup.map_congrEquiv, h1,
                HomotopyGroup.congrEquiv_const, HomotopyGroup.congrEquiv_const]
            have h3 := (HomotopyGroup.congrEquiv e1).injective
              ((HomotopyGroup.congrEquiv e2).injective h2)
            have hCast : ∀ (y : complexBSU) (hy : φSU complexBSUBase = y),
                HomotopyGroup.map (N := Fin (m + m)) φSU.hom rfl a = ⟦GenLoop.const⟧ →
                HomotopyGroup.map (N := Fin (m + m)) φSU.hom hy a = ⟦GenLoop.const⟧ := by
              rintro _ rfl h; exact h
            exact hCast complexBSUBase hbaseSU h3
          have hBU_kill : HomotopyGroup.map (N := Fin (m + m)) (adamsPsiSubOne q hq).hom
              (adamsPsiSubOne_base q hq)
              (HomotopyGroup.map (N := Fin (m + m)) complexBSUProj.hom hProjBase a) =
              ⟦GenLoop.const⟧ := by
            have hCompBase : (complexBSUProj.hom.comp φSU.hom) complexBSUBase = complexBUBase := by
              change complexBSUProj (φSU complexBSUBase) = complexBUBase
              rw [hbaseSU, hProjBase]
            rw [HomotopyGroup.map_comp_apply,
              HomotopyGroup.map_congr hSqMap.symm _ hCompBase a,
              ← HomotopyGroup.map_comp_apply (g := complexBSUProj.hom) (hg := hProjBase)
                (f := φSU.hom) (hf := hbaseSU), hkillFin, HomotopyGroup.map_mk, GenLoop.map_const]
          have hInjBU : Function.Injective (HomotopyGroup.map (N := Fin (m + m))
              (adamsPsiSubOne q hq).hom (adamsPsiSubOne_base q hq)) := by
            have hAct := complexBUPiEquiv_map_of_newtonPowerSum
              (adamsPsiSubOne q hq) (adamsPsiSubOne_base q hq)
              (fun j ↦ (q : ℤ) ^ (j + 1) - 1)
              (fun j ↦ singularCohomologyMap_adamsPsiSubOne_buNewtonPowerSum hq j) (m - 1)
            intro x y hxy
            have hEqM : m + m = 2 * (m - 1) + 2 := by omega
            have : Nonempty (Fin (m + m)) := ⟨⟨0, by omega⟩⟩
            let eC := HomotopyGroup.congrMulEquiv (finCongr hEqM) (X := complexBU)
              (x := complexBUBase)
            apply eC.injective
            apply (complexBUPiEquiv (m - 1)).injective
            apply Multiplicative.toAdd.injective
            have hx := hAct (eC x)
            have hy := hAct (eC y)
            have hxy' : HomotopyGroup.map (N := Fin (2 * (m - 1) + 2)) (adamsPsiSubOne q hq).hom
                (adamsPsiSubOne_base q hq) (eC x) =
              HomotopyGroup.map (N := Fin (2 * (m - 1) + 2)) (adamsPsiSubOne q hq).hom
                (adamsPsiSubOne_base q hq) (eC y) := by
              simp only [eC, HomotopyGroup.congrMulEquiv_apply, HomotopyGroup.map_congrEquiv, hxy]
            rw [hxy'] at hx
            have hEqAdd := congrArg Multiplicative.toAdd (hx.symm.trans hy)
            simp only [toAdd_ofAdd] at hEqAdd
            have hne : ((q : ℤ) ^ (m - 1 + 1) - 1) ≠ 0 := by
              have : (2 : ℤ) ^ (m - 1 + 1) ≤ (q : ℤ) ^ (m - 1 + 1) :=
                pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq) _
              have : (2 : ℤ) ≤ (2 : ℤ) ^ (m - 1 + 1) :=
                le_self_pow₀ (by norm_num) (by omega)
              omega
            exact mul_left_cancel₀ hne hEqAdd
          have hProjInj : Function.Injective (HomotopyGroup.map (N := Fin (m + m))
              complexBSUProj.hom hProjBase) :=
            (bijective_homotopyGroupMap_nConnectedCoverProj 2 complexBU
              complexBUBase complexBSUBase hProjBase (k := m + m) (by omega)).1
          apply hProjInj
          rw [HomotopyGroup.map_mk, GenLoop.map_const]
          exact hInjBU (hBU_kill.trans (by rw [HomotopyGroup.map_mk, GenLoop.map_const]))
      have hSubS : Subsingleton (π_ (m + m) F_SU fSU₀) := ⟨fun c₁ c₂ ↦
        (TopCat.Hom.eq_const_of_homotopyGroupMap_homotopyFiberProj_eq_const φSU complexBSUBase
          hSurjOdd (hProjZero c₁)).trans
        (TopCat.Hom.eq_const_of_homotopyGroupMap_homotopyFiberProj_eq_const φSU complexBSUBase
          hSurjOdd (hProjZero c₂)).symm⟩
      exact ⟨Function.injective_of_subsingleton _, fun z ↦ ⟨⟦GenLoop.const⟧, hSubT.elim _ _⟩⟩
    · have hm1 : 1 ≤ m := by omega
      have hOddBU : Subsingleton (π_ (2 * m + 1) complexBU complexBUBase) :=
        subsingleton_homotopyGroup_odd_complexBU m
      have hOddBSU : Subsingleton (π_ (2 * m + 1) complexBSU complexBSUBase) :=
        (bijective_homotopyGroupMap_nConnectedCoverProj 2 complexBU complexBUBase complexBSUBase
          hProjBase (k := 2 * m + 1) (by omega)).1.subsingleton
      have hpAD : TauCeti.TopCat.serreFibrations (adamsFiberProj q hq) :=
        TopCat.Hom.serreFibrations_homotopyFiberProj (adamsPsiSubOne q hq) complexBUBase
      let e₀SU : pSU.fiber complexBSUBase := TopCat.Hom.homotopyFiberBasepoint φSU complexBSUBase
      let e₀AD : (adamsFiberProj q hq).fiber complexBUBase :=
        TopCat.Hom.homotopyFiberBasepoint (adamsPsiSubOne q hq) complexBUBase
      let fibMap : pSU.fiber complexBSUBase ⟶ (adamsFiberProj q hq).fiber complexBUBase :=
        TopCat.ofHom ⟨fun x ↦ ⟨ψ x.1, Set.mem_singleton_iff.2 <| by
          rw [← ConcreteCategory.comp_apply, hCommSq.w, ConcreteCategory.comp_apply]
          exact (congrArg complexBSUProj (Set.mem_singleton_iff.1 x.2)).trans hProjBase⟩,
          (ψ.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
      have hfibBase : fibMap e₀SU = e₀AD := Subtype.ext hψBase
      have hfibBij : Function.Bijective
          (HomotopyGroup.map (N := Fin (2 * m + 1)) fibMap.hom hfibBase) := by
        let eFibAD : (adamsFiberProj q hq).fiber complexBUBase ≃ₜ Ω complexBU complexBUBase :=
          (TopCat.Hom.homotopyFiberFiberHomeomorph (adamsPsiSubOne q hq) complexBUBase).trans
            { toFun := fun γ ↦
                γ.cast (adamsPsiSubOne_base q hq).symm (adamsPsiSubOne_base q hq).symm
              invFun := fun γ ↦ γ.cast (adamsPsiSubOne_base q hq) (adamsPsiSubOne_base q hq)
              left_inv := fun _ ↦ Path.ext rfl
              right_inv := fun _ ↦ Path.ext rfl
              continuous_toFun := continuous_induced_rng.2 continuous_induced_dom
              continuous_invFun := continuous_induced_rng.2 continuous_induced_dom }
        have hEqLoop : (⟨eFibAD, eFibAD.continuous⟩ : C(_, _)).comp fibMap.hom =
            (complexBSUProj.hom.loopMap hProjBase).comp ⟨eFibSU, eFibSU.continuous⟩ :=
          ContinuousMap.ext fun p ↦ Path.ext <| funext fun t ↦ by
            have h1 := TopCat.Hom.homotopyFiberFiberHomeomorph_apply (adamsPsiSubOne q hq)
              complexBUBase (fibMap p) t
            have h2 := TopCat.Hom.homotopyFiberFiberHomeomorph_apply φSU complexBSUBase p t
            have h3 := ContinuousMap.loopMap_apply complexBSUProj.hom hProjBase (eFibSU p) t
            have h4 := congrFun (congrArg (fun z ↦ (z.2 : I → complexBU))
              (MappingPathFiber.map_val complexBSUProj.hom complexBSUProj.hom hSqMap hEndPt p.1)) t
            exact h1.trans (h4.trans ((congrArg complexBSUProj h2.symm).trans h3.symm))
        have heSU0 : eFibSU e₀SU = Path.refl complexBSUBase := Path.ext <| funext fun t ↦ by
          have h1 := TopCat.Hom.homotopyFiberFiberHomeomorph_apply φSU complexBSUBase e₀SU t
          have h2 := congrFun (congrArg (fun z ↦ (z.2 : I → complexBSU))
            (TopCat.Hom.homotopyFiberBasepoint_val φSU complexBSUBase)) t
          exact h1.trans (h2.trans hbaseSU)
        have heAD0 : eFibAD e₀AD = Path.refl complexBUBase := Path.ext <| funext fun t ↦ by
          have h1 := TopCat.Hom.homotopyFiberFiberHomeomorph_apply (adamsPsiSubOne q hq)
            complexBUBase e₀AD t
          have h2 := congrFun (congrArg (fun z ↦ (z.2 : I → complexBU))
            (TopCat.Hom.homotopyFiberBasepoint_val (adamsPsiSubOne q hq) complexBUBase)) t
          exact h1.trans (h2.trans (adamsPsiSubOne_base q hq))
        have hLoopBij : Function.Bijective (HomotopyGroup.map (N := Fin (2 * m + 1))
            (complexBSUProj.hom.loopMap hProjBase)
            (complexBSUProj.hom.loopMap_refl hProjBase)) := by
          let eS := HomotopyGroup.pathLoopSpaceMulEquiv (X := complexBSU) (x := complexBSUBase)
            (2 * m)
          let eT := HomotopyGroup.pathLoopSpaceMulEquiv (X := complexBU) (x := complexBUBase)
            (2 * m)
          have hbij := bijective_homotopyGroupMap_nConnectedCoverProj 2 complexBU complexBUBase
            complexBSUBase hProjBase (k := 2 * m + 2) (by omega)
          have hcomm : eT ∘ HomotopyGroup.map (N := Fin (2 * m + 1))
                (complexBSUProj.hom.loopMap hProjBase)
                (complexBSUProj.hom.loopMap_refl hProjBase) =
              HomotopyGroup.map (N := Fin (2 * m + 2)) complexBSUProj.hom hProjBase ∘ eS :=
            funext fun a ↦ complexBSUProj.hom.pathLoopSpaceMulEquiv_map hProjBase
              (complexBSUProj.hom.loopMap hProjBase) (complexBSUProj.hom.loopMap_apply hProjBase)
              (2 * m) a
          exact (Function.Bijective.of_comp_iff' eT.bijective _).1
            (hcomm.symm ▸ hbij.comp eS.bijective)
        have hE1 :=
          (HomotopyGroup.homeomorphEquivOfEq (N := Fin (2 * m + 1)) eFibAD heAD0).bijective
        have hE2 :=
          (HomotopyGroup.homeomorphEquivOfEq (N := Fin (2 * m + 1)) eFibSU heSU0).bijective
        have hEqMap : HomotopyGroup.map (N := Fin (2 * m + 1)) ⟨eFibAD, eFibAD.continuous⟩ heAD0 ∘
              HomotopyGroup.map (N := Fin (2 * m + 1)) fibMap.hom hfibBase =
            HomotopyGroup.map (N := Fin (2 * m + 1)) (complexBSUProj.hom.loopMap hProjBase)
                (complexBSUProj.hom.loopMap_refl hProjBase) ∘
              HomotopyGroup.map (N := Fin (2 * m + 1)) ⟨eFibSU, eFibSU.continuous⟩ heSU0 := by
          rw [HomotopyGroup.map_comp_map, HomotopyGroup.map_comp_map]
          exact funext fun a ↦ HomotopyGroup.map_congr hEqLoop _ _ a
        exact (Function.Bijective.of_comp_iff' hE1 _).1 (hEqMap.symm ▸ hLoopBij.comp hE2)
      have hIotaSU0 : (pSU.fiberι complexBSUBase) e₀SU = fSU₀ :=
        TopCat.Hom.fiberι_apply pSU complexBSUBase e₀SU
      have hIotaAD0 : ((adamsFiberProj q hq).fiberι complexBUBase) e₀AD = adamsFiberBase q hq :=
        TopCat.Hom.fiberι_apply (adamsFiberProj q hq) complexBUBase e₀AD
      have hSurjIotaSU : Function.Surjective (HomotopyGroup.map (N := Fin (2 * m + 1))
          (pSU.fiberι complexBSUBase).hom hIotaSU0) :=
        fun c ↦ (TauCeti.TopCat.mem_range_homotopyGroupMap_fiberι_iff hpSU (e := e₀SU)).2
          (hOddBSU.elim _ _)
      have hSurjIotaAD : Function.Surjective (HomotopyGroup.map (N := Fin (2 * m + 1))
          ((adamsFiberProj q hq).fiberι complexBUBase).hom hIotaAD0) :=
        fun c ↦ (TauCeti.TopCat.mem_range_homotopyGroupMap_fiberι_iff hpAD (e := e₀AD)).2
          (hOddBU.elim _ _)
      have hCommIota : ψ.hom.comp (pSU.fiberι complexBSUBase).hom =
          ((adamsFiberProj q hq).fiberι complexBUBase).hom.comp fibMap.hom :=
        ContinuousMap.ext fun p ↦ by
          change ψ ((pSU.fiberι complexBSUBase) p) =
            ((adamsFiberProj q hq).fiberι complexBUBase) (fibMap p)
          rw [TopCat.Hom.fiberι_apply, TopCat.Hom.fiberι_apply]
          rfl
      have hIotaApp (d : π_ (2 * m + 1) (pSU.fiber complexBSUBase) e₀SU) :
          HomotopyGroup.map (N := Fin (2 * m + 1)) ψ.hom hψBase
            (HomotopyGroup.map (N := Fin (2 * m + 1)) (pSU.fiberι complexBSUBase).hom hIotaSU0 d) =
          HomotopyGroup.map (N := Fin (2 * m + 1))
            ((adamsFiberProj q hq).fiberι complexBUBase).hom hIotaAD0
            (HomotopyGroup.map (N := Fin (2 * m + 1)) fibMap.hom hfibBase d) := by
        rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
        exact HomotopyGroup.map_congr hCommIota _ _ d
      have hSurjψ :
          Function.Surjective (HomotopyGroup.map (N := Fin (2 * m + 1)) ψ.hom hψBase) := by
        intro z
        obtain ⟨y, rfl⟩ := hSurjIotaAD z
        obtain ⟨d, rfl⟩ := hfibBij.2 y
        exact ⟨HomotopyGroup.map (N := Fin (2 * m + 1)) (pSU.fiberι complexBSUBase).hom hIotaSU0 d,
          hIotaApp d⟩
      have hInjψ :
          Function.Injective (HomotopyGroup.map (N := Fin (2 * m + 1)) ψ.hom hψBase) := by
        have : NeZero (2 * m + 1) := ⟨by omega⟩
        change Function.Injective (HomotopyGroup.mapHom (N := Fin (2 * m + 1)) ψ.hom hψBase)
        rw [injective_iff_map_eq_one]
        intro c hc
        rw [HomotopyGroup.mapHom_apply] at hc
        rw [← HomotopyGroup.mk_const_eq_one] at hc ⊢
        obtain ⟨d, rfl⟩ := hSurjIotaSU c
        rw [hIotaApp d] at hc
        obtain ⟨a, ha⟩ := (TauCeti.TopCat.mem_range_fibrationBoundary_iff hpAD (e := e₀AD)).2 hc
        have hProjOptSurj : Function.Surjective
            (HomotopyGroup.map (N := Option (Fin (2 * m + 1))) complexBSUProj.hom hProjBase) := by
          have hbij := bijective_homotopyGroupMap_nConnectedCoverProj 2 complexBU complexBUBase
            complexBSUBase hProjBase (k := 2 * m + 2) (by omega)
          rw [HomotopyGroup.map_eq_congrEquiv_symm_comp complexBSUProj.hom hProjBase
            (finSuccEquiv (2 * m + 1)).symm]
          exact (Equiv.bijective _).2.comp (hbij.2.comp (Equiv.bijective _).2)
        obtain ⟨a', rfl⟩ := hProjOptSurj a
        have hNat := TauCeti.TopCat.fibrationBoundary_map hCommSq hpSU hpAD
          (N := Fin (2 * m + 1)) (e := e₀SU) a'
        have hFibEq : HomotopyGroup.map (N := Fin (2 * m + 1)) fibMap.hom hfibBase
            (TauCeti.TopCat.fibrationBoundary hpSU e₀SU a') =
          TauCeti.TopCat.fibrationBoundary hpAD e₀AD
            (HomotopyGroup.map (N := Option (Fin (2 * m + 1))) complexBSUProj.hom
              hProjBase a') := by
          have hGen : ∀ (y : complexBU) (hy : complexBSUProj complexBSUBase = y)
              (eAD : (adamsFiberProj q hq).fiber y)
              (fm : pSU.fiber complexBSUBase ⟶ (adamsFiberProj q hq).fiber y)
              (hfm : ∀ x : pSU.fiber complexBSUBase, (fm x).1 = ψ x.1)
              (hfmb : fm e₀SU = eAD),
              HomotopyGroup.map (N := Fin (2 * m + 1)) fm.hom hfmb
                (TauCeti.TopCat.fibrationBoundary hpSU e₀SU a') =
              TauCeti.TopCat.fibrationBoundary hpAD eAD
                (HomotopyGroup.map (N := Option (Fin (2 * m + 1))) complexBSUProj.hom hy a') := by
            rintro _ rfl eAD fm hfm hfmb
            have hfmEq : fm = hCommSq.fiberMap complexBSUBase :=
              TopCat.hom_ext <| ContinuousMap.ext fun x ↦ Subtype.ext
                ((hfm x).trans (CommSq.fiberMap_apply_coe hCommSq complexBSUBase x).symm)
            subst hfmEq; subst hfmb
            exact hNat.symm
          exact hGen complexBUBase hProjBase e₀AD fibMap (fun _ ↦ rfl) hfibBase
        have hd : d = TauCeti.TopCat.fibrationBoundary hpSU e₀SU a' :=
          hfibBij.1 (ha.symm.trans hFibEq.symm)
        rw [hd]
        exact (TauCeti.TopCat.mem_range_fibrationBoundary_iff hpSU (e := e₀SU)).1 ⟨a', rfl⟩
      exact ⟨hInjψ, hSurjψ⟩
  obtain ⟨gCover, -, -, -, hgCover_whe⟩ :=
    exists_nConnectedCoverMap 1 fSU₀ (adamsFiberBase q hq) ψ hψBase
  have hgCover : gCover.hom.IsWeakHomotopyEquivalence := hgCover_whe hψBij
  have hFSU_whe : (nConnectedCoverProj 1 F_SU fSU₀).hom.IsWeakHomotopyEquivalence :=
    isWeakHomotopyEquivalence_nConnectedCoverProj_of_subsingleton 1 fSU₀ fun k hk ↦ by
      rcases k with _ | _ | k
      · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero fSU₀).1 inferInstance
      · exact hSubFSU1
      · omega
  have hIso1 := hFSU_whe.isIso_singularHomologyMap (ModuleCat.of K K) n
  have hIso2 := hgCover.isIso_singularHomologyMap (ModuleCat.of K K) n
  let e1 := @asIso _ _ _ _ _ hIso1
  let e2 := @asIso _ _ _ _ _ hIso2
  let eAll := e1.symm ≪≫ e2
  have := hFSU_bound.1
  exact ⟨Module.Finite.equiv eAll.toLinearEquiv,
    (eAll.toLinearEquiv.finrank_eq).symm ▸ hFSU_bound.2⟩

end AdamsFiberBettiBounds

/-! ### Section 3: Ground Witnesses and Sharpness -/

section GroundAndSharpness

private lemma card_partition_one : Fintype.card (Nat.Partition 1) = 1 := by
  have : Unique (Nat.Partition 1) :=
    ⟨⟨⟨{1}, fun {x} hx ↦ by simp only [Multiset.mem_singleton] at hx; omega, by simp⟩⟩,
      fun p ↦ Nat.Partition.ext <| by
        have hsum := p.parts_sum
        have hne : p.parts ≠ 0 := fun h ↦ by rw [h, Multiset.sum_zero] at hsum; omega
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
        obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
        rw [ht, Multiset.sum_cons] at hsum
        have ha1 : 1 ≤ a := p.parts_pos ha
        have haEq : a = 1 := by omega
        have ht0 : t.sum = 0 := by omega
        have htEmpty : t = 0 := by
          by_contra htn
          obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero htn
          have hb1 : 1 ≤ b := p.parts_pos (ht ▸ Multiset.mem_cons_of_mem hb)
          have hle : b ≤ t.sum := Multiset.le_sum_of_mem hb
          omega
        change p.parts = {1}
        rw [ht, haEq, htEmpty]
        rfl⟩
  exact Fintype.card_unique

/-- Ground witnesses and sharpness for `ComplexBsuBetti`:
1. `dim_{ZMod 2} H_2(complexBSU; ZMod 2) = 0` and `dim_{ZMod 2} H_0(complexBSU; ZMod 2) = 1`;
2. `dim_{ZMod 3} H_3(adamsFiber 2; ZMod 3) ≤ 2` and
   `dim_{ZMod 3} H_3(adamsFiberCover 2; ZMod 3) ≤ 1`;
3. Sharpness: `dim_{ZMod 2} H_2(complexBU; ZMod 2) = 1 ≠ 0 = dim_{ZMod 2} H_2(complexBSU; ZMod 2)`
   (`\label{prop:sct-cbb-ground}`). -/
theorem ground_and_sharpness_complexBsuBetti :
    Module.finrank (ZMod 2) (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 0).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj complexBSU) = 1 ∧
      Module.finrank (ZMod 2) (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 2).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj complexBSU) = 0 ∧
      Module.finrank (ZMod 3) (((singularHomologyFunctor (ModuleCat.{0} (ZMod 3)) 3).obj
        (ModuleCat.of (ZMod 3) (ZMod 3))).obj (adamsFiber 2 (by omega))) ≤ 2 ∧
      Module.finrank (ZMod 3) (((singularHomologyFunctor (ModuleCat.{0} (ZMod 3)) 3).obj
        (ModuleCat.of (ZMod 3) (ZMod 3))).obj (adamsFiberCover 2 (by omega))) ≤ 1 ∧
      Module.finrank (ZMod 2) (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 2).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj complexBU) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [(finite_and_finrank_singularHomology_complexBSU (ZMod 2) 0).2, pEvenGe4_zero]
  · rw [(finite_and_finrank_singularHomology_complexBSU (ZMod 2) 2).2, pEvenGe4_two]
  · exact (finite_and_finrank_singularHomology_adamsFiber 2 (by omega) (ZMod 3) 3).2.trans
      (by
        have hp2 : pEven 2 = 1 := by
          rw [show (2 : ℕ) = 2 * 1 by rfl, pEven_two_mul, card_partition_one]
        have hq1 : qOdd 1 = 1 := by decide
        have hq3 : qOdd 3 = 1 := by decide
        have h3 : adamsFiberBetti 3 = 2 := by
          simp only [adamsFiberBetti_eq_sum, Finset.sum_range_succ, Finset.range_zero,
            Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self, show (3 : ℕ) - 1 = 2 by rfl,
            show (3 : ℕ) - 2 = 1 by rfl, pEven_zero, pEven_one,
            pEven_of_odd (by decide : Odd 3), hp2, hq1, hq3]
          omega
        omega)
  · exact (finite_and_finrank_singularHomology_adamsFiberCover 2 (by omega) (ZMod 3) 3).2.trans
      (by
        have hq3 : qOddGe3 3 = 1 := by decide
        have h3 : adamsFiberCoverBetti 3 = 1 := by
          simp only [adamsFiberCoverBetti_eq_sum, Finset.sum_range_succ, Finset.range_zero,
            Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self,
            show (3 : ℕ) - 1 = 2 by rfl, show (3 : ℕ) - 2 = 1 by rfl,
            pEvenGe4_zero, pEvenGe4_one, pEvenGe4_two, pEvenGe4_of_odd (by decide : Odd 3), hq3]
          omega
        omega)
  · exact (finrank_singularHomology_complexBU (ZMod 2) 1).trans card_partition_one

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBsuBetti

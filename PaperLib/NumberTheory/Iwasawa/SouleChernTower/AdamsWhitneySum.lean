/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.BuStageSum

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsEqCohom
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.BuStageSum
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.PrismCupHomotopy
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Whitney Sum Formula for Mod-`ℓ` Adams Transgression Classes

Combines the finite-stage block-sum infrastructure from `BuStageSum` with the exact product
prism–cup identity from `PrismCupHomotopy` and the mod-`ℓ` transgression classes from
`AdamsEqCohom` to prove:

1. **Cochain-Level Leibniz & Universal Whitney Coboundary**:
   `d_intCupCochain`, `map_intCupCochain`, and `exists_whitneySum_buStage_coboundary`.
2. **Explicit Three-Piece Whitney-Sum Homotopy (`whitneySumHomotopy`)**:
   glues universal additivity `H_add`, product homotopy `H̃_A × H̃_B`, and stabilization `H_stab`,
   equivariantly with respect to any endomorphism `σ : X ⟶ X`.
3. **Exact Mod-`ℓ` Whitney Sum Theorem (`adamsOddClassOfHomotopy_whitneySumHomotopy`,
   `exists_whitneySum_homotopy_with_end`)**:
   for any compact `X`, endomorphism `σ : X ⟶ X`, `f_A : X ⟶ buStage d_A`, `f_B : X ⟶ buStage d_B`,
   and homotopies `H_A : (f_A ≫ ι_{d_A} ≫ ψ^{q^r}) ≃ (σ ≫ f_A ≫ ι_{d_A})`,
   `H_B : (f_B ≫ ι_{d_B} ≫ ψ^{q^r}) ≃ (σ ≫ f_B ≫ ι_{d_B})`, constructs
   `H_AB : (⟨f_A, f_B⟩ ≫ buStageSum ≫ ψ^{q^r}) ≃ (σ ≫ ⟨f_A, f_B⟩ ≫ buStageSum)` such that
   along ANY `ι : X₀ ⟶ X` with `ι ≫ σ = ι`, for all `ℓ ∣ q^r - 1` and `m : ℕ`:
   `e_{m+1}(ι ◁ H_AB) = e_{m+1}(ι ◁ H_A) + e_{m+1}(ι ◁ H_B) +`
   `∑ i : Fin m, (e_{i+1}(ι ◁ H_A) ⌣ c_{m-i}(g_B)_ℓ + c_{i+1}(g_A)_ℓ ⌣ e_{m-i}(ι ◁ H_B))`.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Module MonoidalCategory Set Topology TauCeti
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsEqCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPureMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.BuStageSum
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ChernCoeffReduce
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.PrismCupHomotopy
open scoped BigOperators Simplicial Topology Topology.Homotopy

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsWhitneySum

local notation "mZ" => intUnitMod

attribute [local instance high] ModuleCat.instLinear

/-! ### 1. Cochain Leibniz Rule and Universal Whitney Coboundary -/

section CochainHelpers

private def cochainEvalZ (X : TopCat.{0}) (n : ℕ) :
    (X.singularCochainComplex mZ ℤ mZ).X n ≃ₗ[ℤ] ((TopCat.toSSet.obj X) _⦋n⦌ → ℤ) :=
  TauCeti.cochainValuesEquiv ℤ mZ (TopCat.toSSet.obj X) n

private lemma cochainEvalZ_map {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (φ : (Y.singularCochainComplex mZ ℤ mZ).X n) (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainEvalZ X n
        ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f).f n φ) s =
      cochainEvalZ Y n φ ((TopCat.toSSet.map f).app _ s) :=
  TauCeti.cochainValuesEquiv_chainComplexMap ℤ mZ (TopCat.toSSet.obj X) (TopCat.toSSet.map f) n φ s

private lemma d_intCupCochain (X : TopCat.{0}) (p q n : ℕ) (h : p + q = n)
    (u : (X.singularCochainComplex mZ ℤ mZ).X p) (v : (X.singularCochainComplex mZ ℤ mZ).X q) :
    (X.singularCochainComplex mZ ℤ mZ).d n (n + 1) (intCupCochain X p q n h u v) =
      intCupCochain X (p + 1) q (n + 1) (by omega)
          ((X.singularCochainComplex mZ ℤ mZ).d p (p + 1) u) v +
        ((-1 : ℤ) ^ p) • intCupCochain X p (q + 1) (n + 1) (by omega) u
          ((X.singularCochainComplex mZ ℤ mZ).d q (q + 1) v) := by
  change ((TopCat.toSSet.obj X).chainComplex mZ).d (n + 1) n ≫
      intCupCochain X p q n h u v = _
  exact TauCeti.ChainComplex.d_comp_cupCochain (k := ℤ)
    (X.alexanderWhitneyDiagonal (λ_ mZ).inv) (λ_ mZ).hom p q n h u v

private lemma map_intCupCochain {X Y : TopCat.{0}} (f : X ⟶ Y) (p q n : ℕ) (h : p + q = n)
    (u : (Y.singularCochainComplex mZ ℤ mZ).X p) (v : (Y.singularCochainComplex mZ ℤ mZ).X q) :
    (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f).f n
        (intCupCochain Y p q n h u v) =
      intCupCochain X p q n h
        ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f).f p u)
        ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f).f q v) := by
  apply (cochainEvalZ X n).injective
  funext s
  rw [cochainEvalZ_map]
  change TauCeti.cochainValuesEquiv ℤ mZ (TopCat.toSSet.obj Y) n (intCupCochain Y p q n h u v) _ =
    TauCeti.cochainValuesEquiv ℤ mZ (TopCat.toSSet.obj X) n (intCupCochain X p q n h _ _) s
  rw [cochainValuesEquiv_intCupCochain, cochainValuesEquiv_intCupCochain]
  change cochainEvalZ Y p u _ * cochainEvalZ Y q v _ =
    cochainEvalZ X p _ _ * cochainEvalZ X q _ _
  rw [cochainEvalZ_map, cochainEvalZ_map,
    NatTrans.naturality_apply (TopCat.toSSet.map f),
    NatTrans.naturality_apply (TopCat.toSSet.map f)]

private lemma exists_whitneySum_buStage_coboundary (d_A d_B m : ℕ) :
    let Y := TopCat.of (buStage d_A) ⊗ TopCat.of (buStage d_B)
    let pA : Y ⟶ complexBU := CartesianMonoidalCategory.fst _ _ ≫ buStageToComplexBU d_A
    let pB : Y ⟶ complexBU := CartesianMonoidalCategory.snd _ _ ≫ buStageToComplexBU d_B
    let CY := Y.singularCochainComplex mZ ℤ mZ
    ∃ β : CY.X (2 * m + 1),
      CY.d (2 * m + 1) (2 * (m + 1)) β =
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) (buStageSum d_A d_B)).f
            (2 * (m + 1)) (buChernCocycle (m + 1)) -
          ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) pA).f
              (2 * (m + 1)) (buChernCocycle (m + 1)) +
            (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) pB).f
              (2 * (m + 1)) (buChernCocycle (m + 1)) +
            ∑ i : Fin m,
              intCupCochain Y (2 * (i.1 + 1)) (2 * (m - i.1)) (2 * (m + 1))
                (by have := i.isLt; omega)
                ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) pA).f
                  (2 * (i.1 + 1)) (buChernCocycle (i.1 + 1)))
                ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) pB).f
                  (2 * (m - i.1)) (buChernCocycle (m - i.1)))) := by
  intro Y pA pB CY
  let CBU := complexBU.singularCochainComplex mZ ℤ mZ
  let pull (g : Y ⟶ complexBU) (k : ℕ) : CY.X (2 * k) :=
    (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) g).f (2 * k) (buChernCocycle k)
  have hdpull (g : Y ⟶ complexBU) (k : ℕ) : CY.d (2 * k) (2 * k + 1) (pull g k) = 0 := by
    have hcomm := HomologicalComplex.Hom.comm_apply
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) g)
      (2 * k) (2 * k + 1) (buChernCocycle k)
    rw [d_buChernCocycle k, map_zero] at hcomm
    exact hcomm
  let pullCyc (g : Y ⟶ complexBU) (k : ℕ) : CY.cycles (2 * k) :=
    CY.moduleCatCyclesMk (pull g k) (2 * k + 1) (by simp) (hdpull g k)
  have hπpull (g : Y ⟶ complexBU) (k : ℕ) :
      CY.homologyπ (2 * k) (pullCyc g k) =
        TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) g (2 * k) (buChernClass k) := by
    let c₀ : CBU.cycles (2 * k) :=
      CBU.moduleCatCyclesMk (buChernCocycle k) (2 * k + 1) (by simp) (d_buChernCocycle k)
    have hEq : pullCyc g k =
        HomologicalComplex.cyclesMap
          (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) g) (2 * k) c₀ := by
      apply CY.moduleCat_iCycles_injective (2 * k)
      dsimp only [pullCyc, c₀, CY, CBU]
      simp only [HomologicalComplex.iCycles_moduleCatCyclesMk,
        HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, pull]
    rw [hEq, ← HomologicalComplex.moduleCat_homologyMap_homologyπ]
    exact congrArg (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) g (2 * k))
      (homologyπ_buChernCocycle k)
  let cupCyc (i : Fin m) : CY.cycles (2 * (m + 1)) :=
    TauCeti.ChainComplex.cupCycles ℤ (Y.alexanderWhitneyDiagonal (λ_ mZ).inv) (λ_ mZ).hom
      (2 * (i.1 + 1)) (2 * (m - i.1)) (2 * (m + 1)) (by have := i.isLt; omega)
      (pullCyc pA (i.1 + 1)) (pullCyc pB (m - i.1))
  let diffCyc : CY.cycles (2 * (m + 1)) :=
    pullCyc (buStageSum d_A d_B) (m + 1) -
      (pullCyc pA (m + 1) + pullCyc pB (m + 1) + ∑ i : Fin m, cupCyc i)
  have hπdiff : CY.homologyπ (2 * (m + 1)) diffCyc = 0 := by
    simp only [diffCyc, map_sub, map_add, map_sum, hπpull]
    have hSum : ∑ i : Fin m, CY.homologyπ (2 * (m + 1)) (cupCyc i) =
        ∑ i : Fin m,
          Y.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * (i.1 + 1)) (2 * (m - i.1)) (2 * (m + 1))
            (by have := i.isLt; omega)
            (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) pA (2 * (i.1 + 1))
              (buChernClass (i.1 + 1)))
            (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) pB (2 * (m - i.1))
              (buChernClass (m - i.1))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hπpull pA (i.1 + 1), ← hπpull pB (m - i.1)]
      exact (TopCat.singularCup_homologyπ Y ℤ (λ_ mZ).inv (λ_ mZ).hom
        (2 * (i.1 + 1)) (2 * (m - i.1)) (2 * (m + 1)) (by have := i.isLt; omega)
        (pullCyc pA (i.1 + 1)) (pullCyc pB (m - i.1))).symm
    rw [hSum, singularCohomologyMap_buStageSum_buChernClass d_A d_B m, sub_self]
  have hprev : (ComplexShape.up ℕ).prev (2 * (m + 1)) = 2 * m + 1 := by
    change (ComplexShape.up ℕ).prev (2 * m + 2) = 2 * m + 1; simp
  obtain ⟨β, hβ⟩ := (CY.moduleCat_homologyπ_eq_zero_iff (m := 2 * m + 1) hprev diffCyc).mp hπdiff
  refine ⟨β, ?_⟩
  have h1 := congrArg (CY.iCycles (2 * (m + 1))) hβ
  rw [CY.moduleCat_iCycles_toCycles_apply] at h1
  refine h1.trans ?_
  simp only [diffCyc, map_sub, map_add, map_sum, pullCyc,
    HomologicalComplex.iCycles_moduleCatCyclesMk, pull]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [cupCyc]
  rw [TauCeti.ChainComplex.iCycles_cupCycles]
  change TauCeti.ChainComplex.cupCochain ℤ (Y.alexanderWhitneyDiagonal (λ_ mZ).inv) (λ_ mZ).hom
      (2 * (i.1 + 1)) (2 * (m - i.1)) (2 * (m + 1)) _
      (CY.iCycles (2 * (i.1 + 1)) (pullCyc pA (i.1 + 1)))
      (CY.iCycles (2 * (m - i.1)) (pullCyc pB (m - i.1))) = _
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]
  rfl

private lemma dvd_pow_sub_one {a ℓ k : ℕ} (h : ℓ ∣ a - 1) : ℓ ∣ a ^ k - 1 := by
  have h1 := Nat.sub_dvd_pow_sub_pow a 1 k
  rw [one_pow] at h1
  exact dvd_trans h h1

private lemma d_adamsOddCochain_cup_cocycle {X : TopCat.{0}} {q : ℕ} (hq : 2 ≤ q) {r : ℕ}
    {f : X ⟶ complexBU} (H : TopCat.Homotopy (f ≫ adamsPsiIter q (by omega) r) f)
    {ℓ : ℕ} (hℓ : ℓ ∣ q ^ r - 1) {p q' n : ℕ} (h : (2 * p + 1) + q' = n)
    (ζ : (X.singularCochainComplex mZ ℤ mZ).X q')
    (hζ : (X.singularCochainComplex mZ ℤ mZ).d q' (q' + 1) ζ = 0) :
    ∃ γ, (X.singularCochainComplex mZ ℤ mZ).d n (n + 1)
        (intCupCochain X (2 * p + 1) q' n h (adamsOddCochain hq p H) ζ) = ℓ • γ := by
  obtain ⟨t, ht⟩ := dvd_pow_sub_one (k := p + 1) hℓ
  rw [d_intCupCochain, hζ, map_zero, zsmul_zero, add_zero]
  change ∃ γ, intCupCochain X (2 * (p + 1)) q' (n + 1) (by omega)
      ((X.singularCochainComplex mZ ℤ mZ).d (2 * p + 1) (2 * (p + 1)) (adamsOddCochain hq p H))
      ζ = ℓ • γ
  rw [d_adamsOddCochain hq p H, ht, mul_nsmul', map_nsmul, LinearMap.smul_apply]
  exact ⟨_, rfl⟩

private lemma d_cocycle_cup_adamsOddCochain {X : TopCat.{0}} {q : ℕ} (hq : 2 ≤ q) {r : ℕ}
    {f : X ⟶ complexBU} (H : TopCat.Homotopy (f ≫ adamsPsiIter q (by omega) r) f)
    {ℓ : ℕ} (hℓ : ℓ ∣ q ^ r - 1) {p q' n : ℕ} (h : p + (2 * q' + 1) = n)
    (ζ : (X.singularCochainComplex mZ ℤ mZ).X p)
    (hζ : (X.singularCochainComplex mZ ℤ mZ).d p (p + 1) ζ = 0) :
    ∃ γ, (X.singularCochainComplex mZ ℤ mZ).d n (n + 1)
        (intCupCochain X p (2 * q' + 1) n h ζ (adamsOddCochain hq q' H)) = ℓ • γ := by
  obtain ⟨t, ht⟩ := dvd_pow_sub_one (k := q' + 1) hℓ
  rw [d_intCupCochain, hζ, map_zero, LinearMap.zero_apply, zero_add]
  change ∃ γ, ((-1 : ℤ) ^ p) • intCupCochain X p (2 * (q' + 1)) (n + 1) (by omega) ζ
      ((X.singularCochainComplex mZ ℤ mZ).d (2 * q' + 1) (2 * (q' + 1)) (adamsOddCochain hq q' H)) =
    ℓ • γ
  rw [d_adamsOddCochain hq q' H, ht, mul_nsmul', map_nsmul, smul_comm ((-1 : ℤ) ^ p) ℓ]
  exact ⟨_, rfl⟩

end CochainHelpers

/-! ### 2. Explicit Whitney-Sum Homotopy and Mod-`ℓ` Formula -/

section WhitneySumOddClass

/-- Explicit three-piece Whitney-sum homotopy associated to universal additivity/stabilization
homotopies `H_add, H_stab` and lifted stage homotopies `H̃_A, H̃_B`, equivariant with respect to
any endomorphism `σ : X ⟶ X` (`\label{def:sct-aws-whitney-hom}`). -/
def whitneySumHomotopy {X : TopCat.{0}} (σ : X ⟶ X) {q : ℕ} (hq : 1 ≤ q) {r d_A d_B E_A E_B : ℕ}
    {hA : d_A ≤ E_A} {hB : d_B ≤ E_B}
    {ψ_A : TopCat.of (buStage d_A) ⟶ TopCat.of (buStage E_A)}
    {ψ_B : TopCat.of (buStage d_B) ⟶ TopCat.of (buStage E_B)}
    {f_A : X ⟶ TopCat.of (buStage d_A)} {f_B : X ⟶ TopCat.of (buStage d_B)}
    (H_add : TopCat.Homotopy (buStageSum d_A d_B ≫ adamsPsiIter q hq r)
      ((ψ_A ⊗ₘ ψ_B) ≫ buStageSum E_A E_B))
    (H_stab : TopCat.Homotopy ((buStageTrans hA ⊗ₘ buStageTrans hB) ≫ buStageSum E_A E_B)
      (buStageSum d_A d_B))
    (H_A' : TopCat.Homotopy (f_A ≫ ψ_A) (σ ≫ f_A ≫ buStageTrans hA))
    (H_B' : TopCat.Homotopy (f_B ≫ ψ_B) (σ ≫ f_B ≫ buStageTrans hB)) :
    TopCat.Homotopy
      (CartesianMonoidalCategory.lift f_A f_B ≫ buStageSum d_A d_B ≫ adamsPsiIter q hq r)
      (σ ≫ CartesianMonoidalCategory.lift f_A f_B ≫ buStageSum d_A d_B) := by
  let fAB := CartesianMonoidalCategory.lift f_A f_B
  let H1 : TopCat.Homotopy (fAB ≫ buStageSum d_A d_B ≫ adamsPsiIter q hq r)
      (CartesianMonoidalCategory.lift (f_A ≫ ψ_A) (f_B ≫ ψ_B) ≫ buStageSum E_A E_B) :=
    homotopyCast (homotopyWhiskerLeft fAB H_add) rfl rfl
  let H2 : TopCat.Homotopy
      (CartesianMonoidalCategory.lift (f_A ≫ ψ_A) (f_B ≫ ψ_B) ≫ buStageSum E_A E_B)
      (CartesianMonoidalCategory.lift (σ ≫ f_A ≫ buStageTrans hA) (σ ≫ f_B ≫ buStageTrans hB) ≫
        buStageSum E_A E_B) :=
    homotopyWhiskerRight (homotopyProdMk H_A' H_B') (buStageSum E_A E_B)
  let H3 : TopCat.Homotopy
      (CartesianMonoidalCategory.lift (σ ≫ f_A ≫ buStageTrans hA) (σ ≫ f_B ≫ buStageTrans hB) ≫
        buStageSum E_A E_B)
      (σ ≫ fAB ≫ buStageSum d_A d_B) :=
    homotopyCast (homotopyWhiskerLeft (σ ≫ fAB) H_stab) rfl (Category.assoc _ _ _)
  exact H1.trans (H2.trans H3)

private lemma exists_universal_whitney_eta0 {q : ℕ} (hq : 2 ≤ q) {r d_A d_B E_A E_B : ℕ} (m : ℕ)
    {hA : d_A ≤ E_A} {hB : d_B ≤ E_B}
    {ψ_A : TopCat.of (buStage d_A) ⟶ TopCat.of (buStage E_A)}
    {ψ_B : TopCat.of (buStage d_B) ⟶ TopCat.of (buStage E_B)}
    (hψA : ψ_A ≫ buStageToComplexBU E_A = buStageToComplexBU d_A ≫ adamsPsiIter q (by omega) r)
    (hψB : ψ_B ≫ buStageToComplexBU E_B = buStageToComplexBU d_B ≫ adamsPsiIter q (by omega) r)
    (H_add : TopCat.Homotopy (buStageSum d_A d_B ≫ adamsPsiIter q (by omega) r)
      ((ψ_A ⊗ₘ ψ_B) ≫ buStageSum E_A E_B))
    (H_stab : TopCat.Homotopy ((buStageTrans hA ⊗ₘ buStageTrans hB) ≫ buStageSum E_A E_B)
      (buStageSum d_A d_B))
    (β₀ : ((TopCat.of (buStage d_A) ⊗ TopCat.of (buStage d_B)).singularCochainComplex mZ ℤ mZ).X
      (2 * m + 1))
    (β₁ : ((TopCat.of (buStage E_A) ⊗ TopCat.of (buStage E_B)).singularCochainComplex mZ ℤ mZ).X
      (2 * m + 1))
    (hβ₀ : ((TopCat.of (buStage d_A) ⊗ TopCat.of (buStage d_B)).singularCochainComplex mZ ℤ mZ).d
      (2 * m + 1) (2 * (m + 1)) β₀ =
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) (buStageSum d_A d_B)).f
          (2 * (m + 1)) (buChernCocycle (m + 1)) -
        ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
            (CartesianMonoidalCategory.fst _ _ ≫ buStageToComplexBU d_A)).f (2 * (m + 1))
            (buChernCocycle (m + 1)) +
          (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
            (CartesianMonoidalCategory.snd _ _ ≫ buStageToComplexBU d_B)).f (2 * (m + 1))
            (buChernCocycle (m + 1)) +
          ∑ i : Fin m,
            intCupCochain (TopCat.of (buStage d_A) ⊗ TopCat.of (buStage d_B))
              (2 * (i.1 + 1)) (2 * (m - i.1)) (2 * (m + 1)) (by have := i.isLt; omega)
              ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
                (CartesianMonoidalCategory.fst _ _ ≫ buStageToComplexBU d_A)).f (2 * (i.1 + 1))
                (buChernCocycle (i.1 + 1)))
              ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
                (CartesianMonoidalCategory.snd _ _ ≫ buStageToComplexBU d_B)).f (2 * (m - i.1))
                (buChernCocycle (m - i.1)))))
    (hβ₁ : ((TopCat.of (buStage E_A) ⊗ TopCat.of (buStage E_B)).singularCochainComplex mZ ℤ mZ).d
      (2 * m + 1) (2 * (m + 1)) β₁ =
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) (buStageSum E_A E_B)).f
          (2 * (m + 1)) (buChernCocycle (m + 1)) -
        ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
            (CartesianMonoidalCategory.fst _ _ ≫ buStageToComplexBU E_A)).f (2 * (m + 1))
            (buChernCocycle (m + 1)) +
          (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
            (CartesianMonoidalCategory.snd _ _ ≫ buStageToComplexBU E_B)).f (2 * (m + 1))
            (buChernCocycle (m + 1)) +
          ∑ i : Fin m,
            intCupCochain (TopCat.of (buStage E_A) ⊗ TopCat.of (buStage E_B))
              (2 * (i.1 + 1)) (2 * (m - i.1)) (2 * (m + 1)) (by have := i.isLt; omega)
              ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
                (CartesianMonoidalCategory.fst _ _ ≫ buStageToComplexBU E_A)).f (2 * (i.1 + 1))
                (buChernCocycle (i.1 + 1)))
              ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
                (CartesianMonoidalCategory.snd _ _ ≫ buStageToComplexBU E_B)).f (2 * (m - i.1))
                (buChernCocycle (m - i.1))))) :
    let ψ := adamsPsiIter q (by omega) r
    let Q := q ^ r
    let Y₀ := TopCat.of (buStage d_A) ⊗ TopCat.of (buStage d_B)
    let Y₁ := TopCat.of (buStage E_A) ⊗ TopCat.of (buStage E_B)
    let ψAB : Y₀ ⟶ Y₁ := ψ_A ⊗ₘ ψ_B
    let jAB : Y₀ ⟶ Y₁ := buStageTrans hA ⊗ₘ buStageTrans hB
    let pA₀ : Y₀ ⟶ complexBU := CartesianMonoidalCategory.fst _ _ ≫ buStageToComplexBU d_A
    let pB₀ : Y₀ ⟶ complexBU := CartesianMonoidalCategory.snd _ _ ≫ buStageToComplexBU d_B
    let CY₀ := Y₀.singularCochainComplex mZ ℤ mZ
    let mapX {Z : TopCat.{0}} (u : Z ⟶ complexBU) (k : ℕ) :=
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) u).f k
    let ζ (k : ℕ) := buChernCocycle k
    let α (k : ℕ) := buAdamsCoboundary q hq r k
    let ω : CY₀.X (2 * m + 1) :=
      prismCochain H_add (2 * m + 1) (ζ (m + 1)) +
        prismCochain H_stab (2 * m + 1) (ζ (m + 1)) +
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) ψAB).f (2 * m + 1) β₁ -
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) jAB).f (2 * m + 1) β₁ -
        mapX (buStageSum d_A d_B) (2 * m + 1) (α m) +
        mapX pA₀ (2 * m + 1) (α m) +
        mapX pB₀ (2 * m + 1) (α m) +
        ∑ i : Fin m,
          (Q ^ (m - i.1) •
              intCupCochain Y₀ (2 * i.1 + 1) (2 * (m - i.1)) (2 * m + 1) (by have := i.isLt; omega)
                (mapX pA₀ (2 * i.1 + 1) (α i.1))
                (mapX pB₀ (2 * (m - i.1)) (ζ (m - i.1))) +
            intCupCochain Y₀ (2 * (i.1 + 1)) (2 * (m - 1 - i.1) + 1) (2 * m + 1)
              (by have := i.isLt; omega)
              (mapX (pA₀ ≫ ψ) (2 * (i.1 + 1)) (ζ (i.1 + 1)))
              (mapX pB₀ (2 * (m - 1 - i.1) + 1) (α (m - 1 - i.1))))
    ∃ η₀ : CY₀.X (2 * m), CY₀.d (2 * m) (2 * m + 1) η₀ = ω - (Q ^ (m + 1) - 1) • β₀ := by
  intro ψ Q Y₀ Y₁ ψAB jAB pA₀ pB₀ CY₀ mapX ζ α ω
  let pA₁ : Y₁ ⟶ complexBU := CartesianMonoidalCategory.fst _ _ ≫ buStageToComplexBU E_A
  let pB₁ : Y₁ ⟶ complexBU := CartesianMonoidalCategory.snd _ _ ≫ buStageToComplexBU E_B
  have hψA_comp : ψAB ≫ pA₁ = pA₀ ≫ ψ := by
    dsimp only [ψAB, pA₁, pA₀]
    rw [← Category.assoc, CartesianMonoidalCategory.tensorHom_fst, Category.assoc, hψA,
      Category.assoc]
  have hψB_comp : ψAB ≫ pB₁ = pB₀ ≫ ψ := by
    dsimp only [ψAB, pB₁, pB₀]
    rw [← Category.assoc, CartesianMonoidalCategory.tensorHom_snd, Category.assoc, hψB,
      Category.assoc]
  have hjA_comp : jAB ≫ pA₁ = pA₀ := by
    dsimp only [jAB, pA₁, pA₀]
    rw [← Category.assoc, CartesianMonoidalCategory.tensorHom_fst, Category.assoc,
      buStageTrans_comp_buStageToComplexBU]
  have hjB_comp : jAB ≫ pB₁ = pB₀ := by
    dsimp only [jAB, pB₁, pB₀]
    rw [← Category.assoc, CartesianMonoidalCategory.tensorHom_snd, Category.assoc,
      buStageTrans_comp_buStageToComplexBU]
  have hd_pull_ζ {Z : TopCat.{0}} (u : Z ⟶ complexBU) (k : ℕ) :
      (Z.singularCochainComplex mZ ℤ mZ).d (2 * k) (2 * k + 1) (mapX u (2 * k) (ζ k)) = 0 := by
    have hc := HomologicalComplex.Hom.comm_apply
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) u) (2 * k) (2 * k + 1) (ζ k)
    rw [d_buChernCocycle k, map_zero] at hc; exact hc
  have hd_pull_α {Z : TopCat.{0}} (u : Z ⟶ complexBU) (k : ℕ) :
      (Z.singularCochainComplex mZ ℤ mZ).d (2 * k + 1) (2 * (k + 1)) (mapX u (2 * k + 1) (α k)) =
        mapX (u ≫ ψ) (2 * (k + 1)) (ζ (k + 1)) -
          (Q ^ (k + 1)) • mapX u (2 * (k + 1)) (ζ (k + 1)) := by
    have hc := HomologicalComplex.Hom.comm_apply
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) u)
      (2 * k + 1) (2 * (k + 1)) (α k)
    rw [hc, d_buAdamsCoboundary q hq r k, map_sub, map_nsmul]
    simp only [mapX, TopCat.singularCochainComplexMap_comp, HomologicalComplex.comp_f,
      ModuleCat.comp_apply, ψ, Q, ζ]
  have hd_ω : CY₀.d (2 * m + 1) (2 * (m + 1)) ω =
      (Q ^ (m + 1) - 1) • CY₀.d (2 * m + 1) (2 * (m + 1)) β₀ := by
    have hdH1 : CY₀.d (2 * m + 1) (2 * (m + 1)) (prismCochain H_add (2 * m + 1) (ζ (m + 1))) =
        mapX (buStageSum d_A d_B ≫ ψ) (2 * (m + 1)) (ζ (m + 1)) -
          mapX (ψAB ≫ buStageSum E_A E_B) (2 * (m + 1)) (ζ (m + 1)) :=
      d_prismCochain_of_cocycle H_add (2 * m + 1) (ζ (m + 1)) (d_buChernCocycle (m + 1))
    have hdH2 : CY₀.d (2 * m + 1) (2 * (m + 1)) (prismCochain H_stab (2 * m + 1) (ζ (m + 1))) =
        mapX (jAB ≫ buStageSum E_A E_B) (2 * (m + 1)) (ζ (m + 1)) -
          mapX (buStageSum d_A d_B) (2 * (m + 1)) (ζ (m + 1)) :=
      d_prismCochain_of_cocycle H_stab (2 * m + 1) (ζ (m + 1)) (d_buChernCocycle (m + 1))
    have hdβ1_pull (u : Y₀ ⟶ Y₁) :
        CY₀.d (2 * m + 1) (2 * (m + 1))
          ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) u).f (2 * m + 1) β₁) =
        mapX (u ≫ buStageSum E_A E_B) (2 * (m + 1)) (ζ (m + 1)) -
          (mapX (u ≫ pA₁) (2 * (m + 1)) (ζ (m + 1)) +
            mapX (u ≫ pB₁) (2 * (m + 1)) (ζ (m + 1)) +
            ∑ i : Fin m,
              intCupCochain Y₀ (2 * (i.1 + 1)) (2 * (m - i.1)) (2 * (m + 1))
                (by have := i.isLt; omega)
                (mapX (u ≫ pA₁) (2 * (i.1 + 1)) (ζ (i.1 + 1)))
                (mapX (u ≫ pB₁) (2 * (m - i.1)) (ζ (m - i.1)))) := by
      have hc := HomologicalComplex.Hom.comm_apply
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) u)
        (2 * m + 1) (2 * (m + 1)) β₁
      have hpu (v : Y₁ ⟶ complexBU) (k : ℕ)
          (x : (complexBU.singularCochainComplex mZ ℤ mZ).X k) :
          (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) u).f k
              ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) v).f k x) =
            mapX (u ≫ v) k x := by
        simp only [mapX, TopCat.singularCochainComplexMap_comp, HomologicalComplex.comp_f,
          ModuleCat.comp_apply]
      rw [hc, hβ₁, map_sub, map_add, map_add, map_sum, hpu, hpu, hpu]
      congr 2
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_intCupCochain u, hpu, hpu]
    have hdTerm (i : Fin m) :
        CY₀.d (2 * m + 1) (2 * (m + 1))
          (Q ^ (m - i.1) •
              intCupCochain Y₀ (2 * i.1 + 1) (2 * (m - i.1)) (2 * m + 1) (by have := i.isLt; omega)
                (mapX pA₀ (2 * i.1 + 1) (α i.1))
                (mapX pB₀ (2 * (m - i.1)) (ζ (m - i.1))) +
            intCupCochain Y₀ (2 * (i.1 + 1)) (2 * (m - 1 - i.1) + 1) (2 * m + 1)
              (by have := i.isLt; omega)
              (mapX (pA₀ ≫ ψ) (2 * (i.1 + 1)) (ζ (i.1 + 1)))
              (mapX pB₀ (2 * (m - 1 - i.1) + 1) (α (m - 1 - i.1)))) =
        intCupCochain Y₀ (2 * (i.1 + 1)) (2 * (m - i.1)) (2 * (m + 1)) (by have := i.isLt; omega)
            (mapX (pA₀ ≫ ψ) (2 * (i.1 + 1)) (ζ (i.1 + 1)))
            (mapX (pB₀ ≫ ψ) (2 * (m - i.1)) (ζ (m - i.1))) -
          (Q ^ (m + 1)) • intCupCochain Y₀ (2 * (i.1 + 1)) (2 * (m - i.1)) (2 * (m + 1))
            (by have := i.isLt; omega)
            (mapX pA₀ (2 * (i.1 + 1)) (ζ (i.1 + 1)))
            (mapX pB₀ (2 * (m - i.1)) (ζ (m - i.1))) := by
      have hiLt := i.isLt
      have hmiEq : (m - 1 - i.1) + 1 = m - i.1 := by omega
      have hEven : ((-1 : ℤ) ^ (2 * (i.1 + 1))) = 1 := by rw [pow_mul]; norm_num
      have hd1 : CY₀.d (2 * m + 1) (2 * (m + 1))
            (intCupCochain Y₀ (2 * i.1 + 1) (2 * (m - i.1)) (2 * m + 1) (by omega)
              (mapX pA₀ (2 * i.1 + 1) (α i.1))
              (mapX pB₀ (2 * (m - i.1)) (ζ (m - i.1)))) =
          intCupCochain Y₀ (2 * (i.1 + 1)) (2 * (m - i.1)) (2 * (m + 1)) (by omega)
              (mapX (pA₀ ≫ ψ) (2 * (i.1 + 1)) (ζ (i.1 + 1)))
              (mapX pB₀ (2 * (m - i.1)) (ζ (m - i.1))) -
            (Q ^ (i.1 + 1)) • intCupCochain Y₀ (2 * (i.1 + 1)) (2 * (m - i.1)) (2 * (m + 1))
              (by omega)
              (mapX pA₀ (2 * (i.1 + 1)) (ζ (i.1 + 1)))
              (mapX pB₀ (2 * (m - i.1)) (ζ (m - i.1))) := by
        have hL := d_intCupCochain Y₀ (2 * i.1 + 1) (2 * (m - i.1)) (2 * m + 1) (by omega)
          (mapX pA₀ (2 * i.1 + 1) (α i.1)) (mapX pB₀ (2 * (m - i.1)) (ζ (m - i.1)))
        rw [hd_pull_ζ pB₀ (m - i.1), map_zero, zsmul_zero, add_zero] at hL
        refine hL.trans ?_
        change intCupCochain Y₀ (2 * (i.1 + 1)) (2 * (m - i.1)) (2 * (m + 1)) _
          (CY₀.d (2 * i.1 + 1) (2 * (i.1 + 1)) (mapX pA₀ (2 * i.1 + 1) (α i.1))) _ = _
        rw [hd_pull_α pA₀ i.1, map_sub, map_nsmul, LinearMap.sub_apply, LinearMap.smul_apply]
      have hd2 : CY₀.d (2 * m + 1) (2 * (m + 1))
            (intCupCochain Y₀ (2 * (i.1 + 1)) (2 * (m - 1 - i.1) + 1) (2 * m + 1) (by omega)
              (mapX (pA₀ ≫ ψ) (2 * (i.1 + 1)) (ζ (i.1 + 1)))
              (mapX pB₀ (2 * (m - 1 - i.1) + 1) (α (m - 1 - i.1)))) =
          intCupCochain Y₀ (2 * (i.1 + 1)) (2 * (m - i.1)) (2 * (m + 1)) (by omega)
              (mapX (pA₀ ≫ ψ) (2 * (i.1 + 1)) (ζ (i.1 + 1)))
              (mapX (pB₀ ≫ ψ) (2 * (m - i.1)) (ζ (m - i.1))) -
            (Q ^ (m - i.1)) • intCupCochain Y₀ (2 * (i.1 + 1)) (2 * (m - i.1)) (2 * (m + 1))
              (by omega)
              (mapX (pA₀ ≫ ψ) (2 * (i.1 + 1)) (ζ (i.1 + 1)))
              (mapX pB₀ (2 * (m - i.1)) (ζ (m - i.1))) := by
        have hL := d_intCupCochain Y₀ (2 * (i.1 + 1)) (2 * (m - 1 - i.1) + 1) (2 * m + 1) (by omega)
          (mapX (pA₀ ≫ ψ) (2 * (i.1 + 1)) (ζ (i.1 + 1)))
          (mapX pB₀ (2 * (m - 1 - i.1) + 1) (α (m - 1 - i.1)))
        rw [hd_pull_ζ (pA₀ ≫ ψ) (i.1 + 1), map_zero, LinearMap.zero_apply, zero_add, hEven,
          one_zsmul] at hL
        refine hL.trans ?_
        have hdα := hd_pull_α pB₀ (m - 1 - i.1)
        have hC : ∀ (k : ℕ) (hk : k = m - i.1),
            intCupCochain Y₀ (2 * (i.1 + 1)) (2 * k) (2 * (m + 1)) (by omega)
              (mapX (pA₀ ≫ ψ) (2 * (i.1 + 1)) (ζ (i.1 + 1)))
              (mapX (pB₀ ≫ ψ) (2 * k) (ζ k) - (Q ^ k) • mapX pB₀ (2 * k) (ζ k)) =
            intCupCochain Y₀ (2 * (i.1 + 1)) (2 * (m - i.1)) (2 * (m + 1)) (by omega)
              (mapX (pA₀ ≫ ψ) (2 * (i.1 + 1)) (ζ (i.1 + 1)))
              (mapX (pB₀ ≫ ψ) (2 * (m - i.1)) (ζ (m - i.1))) -
            (Q ^ (m - i.1)) • intCupCochain Y₀ (2 * (i.1 + 1)) (2 * (m - i.1)) (2 * (m + 1))
              (by omega) (mapX (pA₀ ≫ ψ) (2 * (i.1 + 1)) (ζ (i.1 + 1)))
              (mapX pB₀ (2 * (m - i.1)) (ζ (m - i.1))) := by
          rintro _ rfl; simp only [map_sub, map_nsmul]
        change intCupCochain Y₀ (2 * (i.1 + 1)) (2 * ((m - 1 - i.1) + 1)) (2 * (m + 1)) _ _
          (CY₀.d (2 * (m - 1 - i.1) + 1) (2 * ((m - 1 - i.1) + 1))
            (mapX pB₀ (2 * (m - 1 - i.1) + 1) (α (m - 1 - i.1)))) = _
        rw [hdα]
        exact hC ((m - 1 - i.1) + 1) hmiEq
      rw [map_add, map_nsmul, hd1, hd2, smul_sub, ← mul_nsmul', ← pow_add,
        show m - i.1 + (i.1 + 1) = m + 1 by omega]
      abel
    dsimp only [ω]
    rw [map_add, map_add, map_add, map_sub, map_sub, map_add, map_add, map_sum,
      Finset.sum_congr rfl (fun i _ ↦ hdTerm i), hdH1, hdH2, hdβ1_pull ψAB, hdβ1_pull jAB,
      hψA_comp, hψB_comp, hjA_comp, hjB_comp, hd_pull_α (buStageSum d_A d_B) m, hd_pull_α pA₀ m,
      hd_pull_α pB₀ m, Finset.sum_sub_distrib, ← Finset.smul_sum, hβ₀]
    have hQle : 1 ≤ Q ^ (m + 1) := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
    have hSubSmul (v : CY₀.X (2 * (m + 1))) :
        (Q ^ (m + 1) - 1) • v = (Q ^ (m + 1)) • v - v := by
      rw [← natCast_zsmul, ← natCast_zsmul, Nat.cast_sub hQle, Nat.cast_one, sub_zsmul,
        one_zsmul, sub_eq_add_neg]
    rw [hSubSmul, smul_sub, smul_add, smul_add]
    abel
  have hω_cocycle : CY₀.d (2 * m + 1) (2 * (m + 1)) (ω - (Q ^ (m + 1) - 1) • β₀) = 0 := by
    rw [map_sub, map_nsmul, hd_ω, sub_self]
  exact exists_d_eq_of_isZero_cohomology
    (isZero_singularCohomology_buStage_prod_of_odd d_A d_B m)
    (ω - (Q ^ (m + 1) - 1) • β₀) hω_cocycle

private abbrev stagePsiHomotopy {X : TopCat.{0}} {q : ℕ} (hq : 2 ≤ q) {r d E : ℕ} {hdE : d ≤ E}
    {ψs : TopCat.of (buStage d) ⟶ TopCat.of (buStage E)}
    (hψ : ψs ≫ buStageToComplexBU E = buStageToComplexBU d ≫ adamsPsiIter q (by omega) r)
    {f : X ⟶ TopCat.of (buStage d)}
    (H' : TopCat.Homotopy (f ≫ ψs) (𝟙 X ≫ f ≫ buStageTrans hdE)) :
    TopCat.Homotopy ((f ≫ buStageToComplexBU d) ≫ adamsPsiIter q (by omega) r)
      (f ≫ buStageToComplexBU d) :=
  homotopyCast (homotopyWhiskerRight H' (buStageToComplexBU E))
    (by rw [Category.assoc, hψ, ← Category.assoc])
    (by rw [Category.id_comp, Category.assoc, buStageTrans_comp_buStageToComplexBU])

private lemma prismCochain_whitneySum_H2 {X : TopCat.{0}} {q : ℕ} (hq : 2 ≤ q)
    {r d_A d_B E_A E_B : ℕ} (m : ℕ) {hA : d_A ≤ E_A} {hB : d_B ≤ E_B}
    {ψ_A : TopCat.of (buStage d_A) ⟶ TopCat.of (buStage E_A)}
    {ψ_B : TopCat.of (buStage d_B) ⟶ TopCat.of (buStage E_B)}
    (hψA : ψ_A ≫ buStageToComplexBU E_A = buStageToComplexBU d_A ≫ adamsPsiIter q (by omega) r)
    (hψB : ψ_B ≫ buStageToComplexBU E_B = buStageToComplexBU d_B ≫ adamsPsiIter q (by omega) r)
    {f_A : X ⟶ TopCat.of (buStage d_A)} {f_B : X ⟶ TopCat.of (buStage d_B)}
    (H_A' : TopCat.Homotopy (f_A ≫ ψ_A) (𝟙 X ≫ f_A ≫ buStageTrans hA))
    (H_B' : TopCat.Homotopy (f_B ≫ ψ_B) (𝟙 X ≫ f_B ≫ buStageTrans hB))
    (β₁ : ((TopCat.of (buStage E_A) ⊗ TopCat.of (buStage E_B)).singularCochainComplex mZ ℤ mZ).X
      (2 * m + 1))
    (hβ₁ : ((TopCat.of (buStage E_A) ⊗ TopCat.of (buStage E_B)).singularCochainComplex mZ ℤ mZ).d
      (2 * m + 1) (2 * (m + 1)) β₁ =
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) (buStageSum E_A E_B)).f
          (2 * (m + 1)) (buChernCocycle (m + 1)) -
        ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
            (CartesianMonoidalCategory.fst _ _ ≫ buStageToComplexBU E_A)).f (2 * (m + 1))
            (buChernCocycle (m + 1)) +
          (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
            (CartesianMonoidalCategory.snd _ _ ≫ buStageToComplexBU E_B)).f (2 * (m + 1))
            (buChernCocycle (m + 1)) +
          ∑ i : Fin m,
            intCupCochain (TopCat.of (buStage E_A) ⊗ TopCat.of (buStage E_B))
              (2 * (i.1 + 1)) (2 * (m - i.1)) (2 * (m + 1)) (by have := i.isLt; omega)
              ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
                (CartesianMonoidalCategory.fst _ _ ≫ buStageToComplexBU E_A)).f (2 * (i.1 + 1))
                (buChernCocycle (i.1 + 1)))
              ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
                (CartesianMonoidalCategory.snd _ _ ≫ buStageToComplexBU E_B)).f (2 * (m - i.1))
                (buChernCocycle (m - i.1))))) :
    let g_A : X ⟶ complexBU := f_A ≫ buStageToComplexBU d_A
    let g_B : X ⟶ complexBU := f_B ≫ buStageToComplexBU d_B
    let H_A : TopCat.Homotopy (g_A ≫ adamsPsiIter q (by omega) r) g_A :=
      stagePsiHomotopy hq hψA H_A'
    let H_B : TopCat.Homotopy (g_B ≫ adamsPsiIter q (by omega) r) g_B :=
      stagePsiHomotopy hq hψB H_B'
    let fAB : X ⟶ TopCat.of (buStage d_A) ⊗ TopCat.of (buStage d_B) :=
      CartesianMonoidalCategory.lift f_A f_B
    let ψAB : TopCat.of (buStage d_A) ⊗ TopCat.of (buStage d_B) ⟶
        TopCat.of (buStage E_A) ⊗ TopCat.of (buStage E_B) := ψ_A ⊗ₘ ψ_B
    let jAB : TopCat.of (buStage d_A) ⊗ TopCat.of (buStage d_B) ⟶
        TopCat.of (buStage E_A) ⊗ TopCat.of (buStage E_B) := buStageTrans hA ⊗ₘ buStageTrans hB
    let CX := X.singularCochainComplex mZ ℤ mZ
    let ψ := adamsPsiIter q (by omega) r
    prismCochain (homotopyWhiskerRight (homotopyProdMk H_A' H_B') (buStageSum E_A E_B))
        (2 * m + 1) (buChernCocycle (m + 1)) =
      prismCochain H_A (2 * m + 1) (buChernCocycle (m + 1)) +
        prismCochain H_B (2 * m + 1) (buChernCocycle (m + 1)) +
        ∑ i : Fin m,
          (intCupCochain X (2 * i.1 + 1) (2 * (m - i.1)) (2 * m + 1) (by have := i.isLt; omega)
              (prismCochain H_A (2 * i.1 + 1) (buChernCocycle (i.1 + 1)))
              ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) g_B).f
                (2 * (m - i.1)) (buChernCocycle (m - i.1))) +
            intCupCochain X (2 * (i.1 + 1)) (2 * (m - 1 - i.1) + 1) (2 * m + 1)
              (by have := i.isLt; omega)
              ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) (g_A ≫ ψ)).f
                (2 * (i.1 + 1)) (buChernCocycle (i.1 + 1)))
              (prismCochain H_B (2 * (m - 1 - i.1) + 1) (buChernCocycle ((m - 1 - i.1) + 1)))) +
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m + 1)
          ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) ψAB).f (2 * m + 1) β₁ -
            (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) jAB).f
              (2 * m + 1) β₁) -
        CX.d (2 * m) (2 * m + 1) (prismCochain (homotopyProdMk H_A' H_B') (2 * m) β₁) := by
  intro g_A g_B H_A H_B fAB ψAB jAB CX ψ
  let Y₁ := TopCat.of (buStage E_A) ⊗ TopCat.of (buStage E_B)
  let pA₁ : Y₁ ⟶ complexBU := CartesianMonoidalCategory.fst _ _ ≫ buStageToComplexBU E_A
  let pB₁ : Y₁ ⟶ complexBU := CartesianMonoidalCategory.snd _ _ ≫ buStageToComplexBU E_B
  let CY₁ := Y₁.singularCochainComplex mZ ℤ mZ
  let mapX {Z : TopCat.{0}} (u : Z ⟶ complexBU) (k : ℕ) :=
    (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) u).f k
  let ζ (k : ℕ) := buChernCocycle k
  have hP_H2_dβ1 :
      CX.d (2 * m) (2 * m + 1) (prismCochain (homotopyProdMk H_A' H_B') (2 * m) β₁) +
        prismCochain (homotopyProdMk H_A' H_B') (2 * m + 1) (CY₁.d (2 * m + 1) (2 * (m + 1)) β₁) =
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m + 1)
        ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) ψAB).f (2 * m + 1) β₁ -
          (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) jAB).f
            (2 * m + 1) β₁) := by
    have h := d_prismCochain_add_prismCochain_d (homotopyProdMk H_A' H_B') (2 * m) β₁
    rw [map_sub, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
      ← TopCat.singularCochainComplexMap_comp, ← ModuleCat.comp_apply,
      ← HomologicalComplex.comp_f, ← TopCat.singularCochainComplexMap_comp]
    have hL : CartesianMonoidalCategory.lift (f_A ≫ ψ_A) (f_B ≫ ψ_B) = fAB ≫ ψAB := rfl
    have hR : CartesianMonoidalCategory.lift (𝟙 X ≫ f_A ≫ buStageTrans hA)
        (𝟙 X ≫ f_B ≫ buStageTrans hB) = fAB ≫ jAB := rfl
    rw [← hL, ← hR]
    exact h
  have hPA (k : ℕ) : prismCochain (homotopyProdMk H_A' H_B') (2 * k + 1)
        (mapX pA₁ (2 * (k + 1)) (ζ (k + 1))) =
      prismCochain H_A (2 * k + 1) (ζ (k + 1)) := by
    have h1 : prismCochain (homotopyProdMk H_A' H_B') (2 * k + 1)
          (mapX pA₁ (2 * (k + 1)) (ζ (k + 1))) =
        prismCochain (homotopyWhiskerRight (homotopyProdMk H_A' H_B') pA₁) (2 * k + 1)
          (ζ (k + 1)) := (prismCochain_whiskerRight _ _ _ _).symm
    have h2 : homotopyWhiskerRight (homotopyProdMk H_A' H_B') pA₁ =
        homotopyCast H_A (by rw [← Category.assoc]; simp [g_A, hψA])
          (by simp [pA₁, g_A, buStageTrans_comp_buStageToComplexBU]) := by
      ext ⟨t, x⟩; rw [homotopyCast_apply]; rfl
    rw [h1, h2, prismCochain_homotopyCast]
  have hPB (k : ℕ) : prismCochain (homotopyProdMk H_A' H_B') (2 * k + 1)
        (mapX pB₁ (2 * (k + 1)) (ζ (k + 1))) =
      prismCochain H_B (2 * k + 1) (ζ (k + 1)) := by
    have h1 : prismCochain (homotopyProdMk H_A' H_B') (2 * k + 1)
          (mapX pB₁ (2 * (k + 1)) (ζ (k + 1))) =
        prismCochain (homotopyWhiskerRight (homotopyProdMk H_A' H_B') pB₁) (2 * k + 1)
          (ζ (k + 1)) := (prismCochain_whiskerRight _ _ _ _).symm
    have h2 : homotopyWhiskerRight (homotopyProdMk H_A' H_B') pB₁ =
        homotopyCast H_B (by rw [← Category.assoc]; simp [g_B, hψB])
          (by simp [pB₁, g_B, buStageTrans_comp_buStageToComplexBU]) := by
      ext ⟨t, x⟩; rw [homotopyCast_apply]; rfl
    rw [h1, h2, prismCochain_homotopyCast]
  have hP_cup (i : Fin m) :
      prismCochain (homotopyProdMk H_A' H_B') (2 * m + 1)
        (intCupCochain Y₁ (2 * (i.1 + 1)) (2 * (m - i.1)) (2 * (m + 1)) (by have := i.isLt; omega)
          (mapX pA₁ (2 * (i.1 + 1)) (ζ (i.1 + 1))) (mapX pB₁ (2 * (m - i.1)) (ζ (m - i.1)))) =
      intCupCochain X (2 * i.1 + 1) (2 * (m - i.1)) (2 * m + 1) (by have := i.isLt; omega)
          (prismCochain H_A (2 * i.1 + 1) (ζ (i.1 + 1)))
          (mapX g_B (2 * (m - i.1)) (ζ (m - i.1))) +
        intCupCochain X (2 * (i.1 + 1)) (2 * (m - 1 - i.1) + 1) (2 * m + 1)
          (by have := i.isLt; omega)
          (mapX (g_A ≫ ψ) (2 * (i.1 + 1)) (ζ (i.1 + 1)))
          (prismCochain H_B (2 * (m - 1 - i.1) + 1) (ζ ((m - 1 - i.1) + 1))) := by
    have hiLt := i.isLt
    let u := mapX (buStageToComplexBU E_A) (2 * (i.1 + 1)) (ζ (i.1 + 1))
    let v := mapX (buStageToComplexBU E_B) (2 * (m - i.1)) (ζ (m - i.1))
    have hEven : ((-1 : ℤ) ^ (2 * i.1 + 1 + 1)) = 1 := by
      rw [show 2 * i.1 + 1 + 1 = 2 * (i.1 + 1) by omega, pow_mul]; norm_num
    have hB_eq : (2 * (m - 1 - i.1) + 1) + 1 = 2 * (m - i.1) := by omega
    have hCast : ∀ (b : ℕ) (hb : b = (2 * (m - 1 - i.1) + 1) + 1)
        (v₀ : ((TopCat.of (buStage E_B)).singularCochainComplex mZ ℤ mZ).X b),
        prismCochain (homotopyProdMk H_A' H_B') (2 * m + 1)
          (intCupCochain Y₁ (2 * (i.1 + 1)) b (2 * (m + 1)) (by omega)
            ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
              (CartesianMonoidalCategory.fst _ _)).f (2 * (i.1 + 1)) u)
            ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
              (CartesianMonoidalCategory.snd _ _)).f b v₀)) =
        intCupCochain X (2 * i.1 + 1) b (2 * m + 1) (by omega)
          (prismCochain H_A' (2 * i.1 + 1) u)
          ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
            (𝟙 X ≫ f_B ≫ buStageTrans hB)).f b v₀) +
        intCupCochain X (2 * (i.1 + 1)) (2 * (m - 1 - i.1) + 1) (2 * m + 1) (by omega)
          ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
            (f_A ≫ ψ_A)).f (2 * (i.1 + 1)) u)
          (prismCochain H_B' (2 * (m - 1 - i.1) + 1) (hb ▸ v₀)) := by
      rintro _ rfl v₀
      have hpc' := prismCochain_homotopyProdMk_cupCochain H_A' H_B'
        (p' := 2 * i.1 + 1) (q' := 2 * (m - 1 - i.1) + 1) (n := 2 * m + 1) (by omega) u v₀
      rwa [hEven, one_zsmul] at hpc'
    have hMain := hCast (2 * (m - i.1)) hB_eq.symm v
    have hLHS1 : (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
        (CartesianMonoidalCategory.fst _ _)).f (2 * (i.1 + 1)) u =
        mapX pA₁ (2 * (i.1 + 1)) (ζ (i.1 + 1)) := by
      simp only [u, mapX, pA₁, TopCat.singularCochainComplexMap_comp, HomologicalComplex.comp_f,
        ModuleCat.comp_apply]
    have hLHS2 : (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
        (CartesianMonoidalCategory.snd _ _)).f (2 * (m - i.1)) v =
        mapX pB₁ (2 * (m - i.1)) (ζ (m - i.1)) := by
      simp only [v, mapX, pB₁, TopCat.singularCochainComplexMap_comp, HomologicalComplex.comp_f,
        ModuleCat.comp_apply]
    rw [hLHS1, hLHS2] at hMain
    refine hMain.trans (congrArg₂ (· + ·) ?_ ?_)
    · congr 1
      · dsimp only [H_A, u, mapX]
        rw [prismCochain_homotopyCast, prismCochain_whiskerRight]
        rfl
      · simp only [v, mapX, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
          ← TopCat.singularCochainComplexMap_comp]
        rw [Category.id_comp, Category.assoc, buStageTrans_comp_buStageToComplexBU]
    · congr 1
      · simp only [u, mapX, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
          ← TopCat.singularCochainComplexMap_comp]
        rw [Category.assoc, hψA, ← Category.assoc]
      · have hmi' : (m - 1 - i.1) + 1 = m - i.1 := by omega
        have hPB' : ∀ (k : ℕ) (hk : k = (m - 1 - i.1) + 1),
            prismCochain H_B' (2 * (m - 1 - i.1) + 1)
              ((show 2 * k = (2 * (m - 1 - i.1) + 1) + 1 by omega) ▸
                mapX (buStageToComplexBU E_B) (2 * k) (ζ k)) =
            prismCochain H_B (2 * (m - 1 - i.1) + 1) (ζ ((m - 1 - i.1) + 1)) := by
          rintro _ rfl
          dsimp only [H_B, mapX]
          rw [prismCochain_homotopyCast, prismCochain_whiskerRight]
          rfl
        exact hPB' (m - i.1) hmi'.symm
  have hEq1 : mapX (buStageSum E_A E_B) (2 * (m + 1)) (ζ (m + 1)) =
      CY₁.d (2 * m + 1) (2 * (m + 1)) β₁ +
        (mapX pA₁ (2 * (m + 1)) (ζ (m + 1)) + mapX pB₁ (2 * (m + 1)) (ζ (m + 1)) +
          ∑ i : Fin m,
            intCupCochain Y₁ (2 * (i.1 + 1)) (2 * (m - i.1)) (2 * (m + 1))
              (by have := i.isLt; omega)
              (mapX pA₁ (2 * (i.1 + 1)) (ζ (i.1 + 1)))
              (mapX pB₁ (2 * (m - i.1)) (ζ (m - i.1)))) := by
    rw [hβ₁]; abel
  rw [prismCochain_whiskerRight]
  change prismCochain (homotopyProdMk H_A' H_B') (2 * m + 1)
      (mapX (buStageSum E_A E_B) (2 * (m + 1)) (ζ (m + 1))) = _
  rw [hEq1, map_add, map_add, map_add, map_sum,
    hPA m, hPB m, Finset.sum_congr rfl (fun i _ ↦ hP_cup i)]
  have hsub : prismCochain (homotopyProdMk H_A' H_B') (2 * m + 1)
        (CY₁.d (2 * m + 1) (2 * (m + 1)) β₁) =
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m + 1)
        ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) ψAB).f (2 * m + 1) β₁ -
          (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) jAB).f (2 * m + 1) β₁) -
      CX.d (2 * m) (2 * m + 1) (prismCochain (homotopyProdMk H_A' H_B') (2 * m) β₁) :=
    eq_sub_of_add_eq' hP_H2_dβ1
  rw [hsub]; abel

private lemma exists_adamsOddCochain_whitneySum_diff {X : TopCat.{0}} {q : ℕ} (hq : 2 ≤ q)
    {r d_A d_B E_A E_B : ℕ} (m : ℕ) {hA : d_A ≤ E_A} {hB : d_B ≤ E_B}
    {ψ_A : TopCat.of (buStage d_A) ⟶ TopCat.of (buStage E_A)}
    {ψ_B : TopCat.of (buStage d_B) ⟶ TopCat.of (buStage E_B)}
    (hψA : ψ_A ≫ buStageToComplexBU E_A = buStageToComplexBU d_A ≫ adamsPsiIter q (by omega) r)
    (hψB : ψ_B ≫ buStageToComplexBU E_B = buStageToComplexBU d_B ≫ adamsPsiIter q (by omega) r)
    {f_A : X ⟶ TopCat.of (buStage d_A)} {f_B : X ⟶ TopCat.of (buStage d_B)}
    (H_add : TopCat.Homotopy (buStageSum d_A d_B ≫ adamsPsiIter q (by omega) r)
      ((ψ_A ⊗ₘ ψ_B) ≫ buStageSum E_A E_B))
    (H_stab : TopCat.Homotopy ((buStageTrans hA ⊗ₘ buStageTrans hB) ≫ buStageSum E_A E_B)
      (buStageSum d_A d_B))
    (H_A' : TopCat.Homotopy (f_A ≫ ψ_A) (𝟙 X ≫ f_A ≫ buStageTrans hA))
    (H_B' : TopCat.Homotopy (f_B ≫ ψ_B) (𝟙 X ≫ f_B ≫ buStageTrans hB)) :
    let g_A : X ⟶ complexBU := f_A ≫ buStageToComplexBU d_A
    let g_B : X ⟶ complexBU := f_B ≫ buStageToComplexBU d_B
    let g_AB : X ⟶ complexBU := CartesianMonoidalCategory.lift f_A f_B ≫ buStageSum d_A d_B
    let H_A : TopCat.Homotopy (g_A ≫ adamsPsiIter q (by omega) r) g_A :=
      stagePsiHomotopy hq hψA H_A'
    let H_B : TopCat.Homotopy (g_B ≫ adamsPsiIter q (by omega) r) g_B :=
      stagePsiHomotopy hq hψB H_B'
    let H_AB : TopCat.Homotopy (g_AB ≫ adamsPsiIter q (by omega) r) g_AB :=
      homotopyCast (whitneySumHomotopy (𝟙 X) (by omega) H_add H_stab H_A' H_B')
        (Category.assoc _ _ _).symm (Category.id_comp _)
    let CX := X.singularCochainComplex mZ ℤ mZ
    let ψ := adamsPsiIter q (by omega) r
    let Q := q ^ r
    ∃ (γ : CX.X (2 * m))
      (β₀ : ((TopCat.of (buStage d_A) ⊗ TopCat.of (buStage d_B)).singularCochainComplex
        mZ ℤ mZ).X (2 * m + 1)),
      adamsOddCochain hq m H_AB =
        (adamsOddCochain hq m H_A + adamsOddCochain hq m H_B +
          ∑ i : Fin m,
            (intCupCochain X (2 * i.1 + 1) (2 * (m - i.1)) (2 * m + 1) (by have := i.isLt; omega)
                (adamsOddCochain hq i.1 H_A)
                ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) g_B).f
                  (2 * (m - i.1)) (buChernCocycle (m - i.1))) +
              intCupCochain X (2 * (i.1 + 1)) (2 * (m - 1 - i.1) + 1) (2 * m + 1)
                (by have := i.isLt; omega)
                ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) (g_A ≫ ψ)).f
                  (2 * (i.1 + 1)) (buChernCocycle (i.1 + 1)))
                (adamsOddCochain hq (m - 1 - i.1) H_B))) +
        (CX.d (2 * m) (2 * m + 1) γ +
          ((Q ^ (m + 1) - 1) •
              (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
                (CartesianMonoidalCategory.lift f_A f_B)).f (2 * m + 1) β₀ -
            ∑ i : Fin m,
              (Q ^ (m - i.1) - 1) •
                intCupCochain X (2 * i.1 + 1) (2 * (m - i.1)) (2 * m + 1)
                  (by have := i.isLt; omega)
                  ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) g_A).f
                    (2 * i.1 + 1) (buAdamsCoboundary q hq r i.1))
                  ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) g_B).f
                    (2 * (m - i.1)) (buChernCocycle (m - i.1))))) := by
  intro g_A g_B g_AB H_A H_B H_AB CX ψ Q
  let Y₀ := TopCat.of (buStage d_A) ⊗ TopCat.of (buStage d_B)
  let Y₁ := TopCat.of (buStage E_A) ⊗ TopCat.of (buStage E_B)
  let fAB : X ⟶ Y₀ := CartesianMonoidalCategory.lift f_A f_B
  let ψAB : Y₀ ⟶ Y₁ := ψ_A ⊗ₘ ψ_B
  let jAB : Y₀ ⟶ Y₁ := buStageTrans hA ⊗ₘ buStageTrans hB
  let pA₀ : Y₀ ⟶ complexBU := CartesianMonoidalCategory.fst _ _ ≫ buStageToComplexBU d_A
  let pB₀ : Y₀ ⟶ complexBU := CartesianMonoidalCategory.snd _ _ ≫ buStageToComplexBU d_B
  let pA₁ : Y₁ ⟶ complexBU := CartesianMonoidalCategory.fst _ _ ≫ buStageToComplexBU E_A
  let pB₁ : Y₁ ⟶ complexBU := CartesianMonoidalCategory.snd _ _ ≫ buStageToComplexBU E_B
  let CY₀ := Y₀.singularCochainComplex mZ ℤ mZ
  let CY₁ := Y₁.singularCochainComplex mZ ℤ mZ
  let mapX {Z : TopCat.{0}} (u : Z ⟶ complexBU) (k : ℕ) :=
    (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) u).f k
  obtain ⟨β₀, hβ₀⟩ := exists_whitneySum_buStage_coboundary d_A d_B m
  obtain ⟨β₁, hβ₁⟩ := exists_whitneySum_buStage_coboundary E_A E_B m
  let ζ (k : ℕ) := buChernCocycle k
  let α (k : ℕ) := buAdamsCoboundary q hq r k
  let ω : CY₀.X (2 * m + 1) :=
    prismCochain H_add (2 * m + 1) (ζ (m + 1)) +
      prismCochain H_stab (2 * m + 1) (ζ (m + 1)) +
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) ψAB).f (2 * m + 1) β₁ -
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) jAB).f (2 * m + 1) β₁ -
      mapX (buStageSum d_A d_B) (2 * m + 1) (α m) +
      mapX pA₀ (2 * m + 1) (α m) +
      mapX pB₀ (2 * m + 1) (α m) +
      ∑ i : Fin m,
        (Q ^ (m - i.1) •
            intCupCochain Y₀ (2 * i.1 + 1) (2 * (m - i.1)) (2 * m + 1) (by have := i.isLt; omega)
              (mapX pA₀ (2 * i.1 + 1) (α i.1))
              (mapX pB₀ (2 * (m - i.1)) (ζ (m - i.1))) +
          intCupCochain Y₀ (2 * (i.1 + 1)) (2 * (m - 1 - i.1) + 1) (2 * m + 1)
            (by have := i.isLt; omega)
            (mapX (pA₀ ≫ ψ) (2 * (i.1 + 1)) (ζ (i.1 + 1)))
            (mapX pB₀ (2 * (m - 1 - i.1) + 1) (α (m - 1 - i.1))))
  obtain ⟨η₀, hη₀⟩ := exists_universal_whitney_eta0 hq m hψA hψB H_add H_stab β₀ β₁ hβ₀ hβ₁
  let H1 : TopCat.Homotopy (fAB ≫ buStageSum d_A d_B ≫ ψ)
      (CartesianMonoidalCategory.lift (f_A ≫ ψ_A) (f_B ≫ ψ_B) ≫ buStageSum E_A E_B) :=
    homotopyCast (homotopyWhiskerLeft fAB H_add) rfl rfl
  let H2 : TopCat.Homotopy
      (CartesianMonoidalCategory.lift (f_A ≫ ψ_A) (f_B ≫ ψ_B) ≫ buStageSum E_A E_B)
      (CartesianMonoidalCategory.lift (𝟙 X ≫ f_A ≫ buStageTrans hA)
        (𝟙 X ≫ f_B ≫ buStageTrans hB) ≫ buStageSum E_A E_B) :=
    homotopyWhiskerRight (homotopyProdMk H_A' H_B') (buStageSum E_A E_B)
  let H3 : TopCat.Homotopy
      (CartesianMonoidalCategory.lift (𝟙 X ≫ f_A ≫ buStageTrans hA)
        (𝟙 X ≫ f_B ≫ buStageTrans hB) ≫ buStageSum E_A E_B)
      (𝟙 X ≫ fAB ≫ buStageSum d_A d_B) :=
    homotopyCast (homotopyWhiskerLeft (𝟙 X ≫ fAB) H_stab) rfl (Category.assoc _ _ _)
  obtain ⟨γ_tr1, hγ_tr1⟩ := exists_d_eq_prismCochain_trans_sub_bu H1 (H2.trans H3) m
    (ζ (m + 1)) (d_buChernCocycle (m + 1))
  obtain ⟨γ_tr2, hγ_tr2⟩ := exists_d_eq_prismCochain_trans_sub_bu H2 H3 m
    (ζ (m + 1)) (d_buChernCocycle (m + 1))
  have hP_H1 : prismCochain H1 (2 * m + 1) (ζ (m + 1)) =
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m + 1)
        (prismCochain H_add (2 * m + 1) (ζ (m + 1))) :=
    (prismCochain_homotopyCast _ rfl rfl (2 * m + 1) (ζ (m + 1))).trans
      (prismCochain_whiskerLeft fAB H_add (2 * m + 1) (ζ (m + 1)))
  have hP_H3 : prismCochain H3 (2 * m + 1) (ζ (m + 1)) =
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m + 1)
        (prismCochain H_stab (2 * m + 1) (ζ (m + 1))) :=
    (prismCochain_homotopyCast _ rfl (Category.assoc _ _ _) (2 * m + 1) (ζ (m + 1))).trans <|
      (prismCochain_whiskerLeft (𝟙 X ≫ fAB) H_stab (2 * m + 1) (ζ (m + 1))).trans
        (by rw [Category.id_comp])
  have hP_AB : prismCochain H_AB (2 * m + 1) (ζ (m + 1)) =
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m + 1)
          (prismCochain H_add (2 * m + 1) (ζ (m + 1))) +
        prismCochain H2 (2 * m + 1) (ζ (m + 1)) +
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m + 1)
          (prismCochain H_stab (2 * m + 1) (ζ (m + 1))) +
        CX.d (2 * m) (2 * m + 1) (γ_tr1 + γ_tr2) := by
    have hAB_eq : prismCochain H_AB (2 * m + 1) (ζ (m + 1)) =
        prismCochain (H1.trans (H2.trans H3)) (2 * m + 1) (ζ (m + 1)) :=
      prismCochain_homotopyCast _ _ _ _ _
    rw [hAB_eq, map_add, hγ_tr1, hγ_tr2, hP_H1, hP_H3]
    abel
  have hP_H2 := prismCochain_whitneySum_H2 hq m hψA hψB H_A' H_B' β₁ hβ₁
  have hDiff : adamsOddCochain hq m H_AB =
      (adamsOddCochain hq m H_A + adamsOddCochain hq m H_B +
        ∑ i : Fin m,
          (intCupCochain X (2 * i.1 + 1) (2 * (m - i.1)) (2 * m + 1) (by have := i.isLt; omega)
              (adamsOddCochain hq i.1 H_A) (mapX g_B (2 * (m - i.1)) (ζ (m - i.1))) +
            intCupCochain X (2 * (i.1 + 1)) (2 * (m - 1 - i.1) + 1) (2 * m + 1)
              (by have := i.isLt; omega)
              (mapX (g_A ≫ ψ) (2 * (i.1 + 1)) (ζ (i.1 + 1)))
              (adamsOddCochain hq (m - 1 - i.1) H_B))) +
      (CX.d (2 * m) (2 * m + 1) (γ_tr1 + γ_tr2 -
          prismCochain (homotopyProdMk H_A' H_B') (2 * m) β₁ +
          (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m) η₀) +
        ((Q ^ (m + 1) - 1) •
            (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m + 1) β₀ -
          ∑ i : Fin m,
            (Q ^ (m - i.1) - 1) •
              intCupCochain X (2 * i.1 + 1) (2 * (m - i.1)) (2 * m + 1) (by have := i.isLt; omega)
                (mapX g_A (2 * i.1 + 1) (α i.1))
                (mapX g_B (2 * (m - i.1)) (ζ (m - i.1))))) := by
    have hη₀_pull :
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m + 1) ω =
          CX.d (2 * m) (2 * m + 1)
            ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m) η₀) +
          (Q ^ (m + 1) - 1) •
            (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f
              (2 * m + 1) β₀ := by
      have hc := HomologicalComplex.Hom.comm_apply
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB) (2 * m) (2 * m + 1) η₀
      rw [hc, hη₀, map_sub, map_nsmul]; abel
    have hfAB_pA : fAB ≫ pA₀ = g_A := by
      dsimp only [fAB, pA₀, g_A]; rw [← Category.assoc, CartesianMonoidalCategory.lift_fst]
    have hfAB_pB : fAB ≫ pB₀ = g_B := by
      dsimp only [fAB, pB₀, g_B]; rw [← Category.assoc, CartesianMonoidalCategory.lift_snd]
    have hω_expand :
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m + 1) ω =
          (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m + 1)
              (prismCochain H_add (2 * m + 1) (ζ (m + 1))) +
            (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m + 1)
              (prismCochain H_stab (2 * m + 1) (ζ (m + 1))) +
            (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m + 1)
              ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) ψAB).f (2 * m + 1)
                β₁ -
              (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) jAB).f (2 * m + 1)
                β₁) -
            mapX g_AB (2 * m + 1) (α m) + mapX g_A (2 * m + 1) (α m) + mapX g_B (2 * m + 1) (α m) +
            ∑ i : Fin m,
              (Q ^ (m - i.1) •
                  intCupCochain X (2 * i.1 + 1) (2 * (m - i.1)) (2 * m + 1)
                    (by have := i.isLt; omega)
                    (mapX g_A (2 * i.1 + 1) (α i.1))
                    (mapX g_B (2 * (m - i.1)) (ζ (m - i.1))) +
                intCupCochain X (2 * (i.1 + 1)) (2 * (m - 1 - i.1) + 1) (2 * m + 1)
                  (by have := i.isLt; omega)
                  (mapX (g_A ≫ ψ) (2 * (i.1 + 1)) (ζ (i.1 + 1)))
                  (mapX g_B (2 * (m - 1 - i.1) + 1) (α (m - 1 - i.1)))) := by
      have hpu (v : Y₀ ⟶ complexBU) (k : ℕ)
          (x : (complexBU.singularCochainComplex mZ ℤ mZ).X k) :
          (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f k (mapX v k x) =
            mapX (fAB ≫ v) k x := by
        simp only [mapX, TopCat.singularCochainComplexMap_comp, HomologicalComplex.comp_f,
          ModuleCat.comp_apply]
      have hfAB_pAψ : fAB ≫ (pA₀ ≫ ψ) = g_A ≫ ψ := by rw [← Category.assoc, hfAB_pA]
      have hfAB_sum : fAB ≫ buStageSum d_A d_B = g_AB := rfl
      dsimp only [ω]
      rw [map_add, map_add, map_add, map_sub, map_sub, map_add, map_add, map_sum]
      simp_rw [map_add, map_nsmul, map_intCupCochain, hpu, hfAB_pA, hfAB_pB, hfAB_pAψ, hfAB_sum]
      rw [map_sub]
      abel
    have hSumTerm (i : Fin m) :
        intCupCochain X (2 * i.1 + 1) (2 * (m - i.1)) (2 * m + 1) (by have := i.isLt; omega)
            (prismCochain H_A (2 * i.1 + 1) (ζ (i.1 + 1)))
            (mapX g_B (2 * (m - i.1)) (ζ (m - i.1))) +
          intCupCochain X (2 * (i.1 + 1)) (2 * (m - 1 - i.1) + 1) (2 * m + 1)
            (by have := i.isLt; omega)
            (mapX (g_A ≫ ψ) (2 * (i.1 + 1)) (ζ (i.1 + 1)))
            (prismCochain H_B (2 * (m - 1 - i.1) + 1) (ζ ((m - 1 - i.1) + 1))) =
        (intCupCochain X (2 * i.1 + 1) (2 * (m - i.1)) (2 * m + 1) (by have := i.isLt; omega)
            (adamsOddCochain hq i.1 H_A) (mapX g_B (2 * (m - i.1)) (ζ (m - i.1))) +
          intCupCochain X (2 * (i.1 + 1)) (2 * (m - 1 - i.1) + 1) (2 * m + 1)
            (by have := i.isLt; omega)
            (mapX (g_A ≫ ψ) (2 * (i.1 + 1)) (ζ (i.1 + 1)))
            (adamsOddCochain hq (m - 1 - i.1) H_B)) +
          (Q ^ (m - i.1) •
              intCupCochain X (2 * i.1 + 1) (2 * (m - i.1)) (2 * m + 1) (by have := i.isLt; omega)
                (mapX g_A (2 * i.1 + 1) (α i.1))
                (mapX g_B (2 * (m - i.1)) (ζ (m - i.1))) +
            intCupCochain X (2 * (i.1 + 1)) (2 * (m - 1 - i.1) + 1) (2 * m + 1)
              (by have := i.isLt; omega)
              (mapX (g_A ≫ ψ) (2 * (i.1 + 1)) (ζ (i.1 + 1)))
              (mapX g_B (2 * (m - 1 - i.1) + 1) (α (m - 1 - i.1)))) -
          (Q ^ (m - i.1) - 1) •
            intCupCochain X (2 * i.1 + 1) (2 * (m - i.1)) (2 * m + 1) (by have := i.isLt; omega)
              (mapX g_A (2 * i.1 + 1) (α i.1))
              (mapX g_B (2 * (m - i.1)) (ζ (m - i.1))) := by
      have h1 : prismCochain H_A (2 * i.1 + 1) (ζ (i.1 + 1)) =
          adamsOddCochain hq i.1 H_A + mapX g_A (2 * i.1 + 1) (α i.1) :=
        prismCochain_buChernCocycle_eq_adamsOddCochain_add hq i.1 H_A
      have h2 : prismCochain H_B (2 * (m - 1 - i.1) + 1) (ζ ((m - 1 - i.1) + 1)) =
          adamsOddCochain hq (m - 1 - i.1) H_B +
            mapX g_B (2 * (m - 1 - i.1) + 1) (α (m - 1 - i.1)) :=
        prismCochain_buChernCocycle_eq_adamsOddCochain_add hq (m - 1 - i.1) H_B
      have hQle : 1 ≤ Q ^ (m - i.1) := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
      have hSub (v : CX.X (2 * m + 1)) : (Q ^ (m - i.1) - 1) • v = Q ^ (m - i.1) • v - v := by
        rw [← natCast_zsmul, ← natCast_zsmul, Nat.cast_sub hQle, Nat.cast_one, sub_zsmul,
          one_zsmul, sub_eq_add_neg]
      rw [h1, h2, map_add, LinearMap.add_apply, map_add, hSub]
      abel
    have hP_AB' : adamsOddCochain hq m H_AB =
        prismCochain H_AB (2 * m + 1) (ζ (m + 1)) - mapX g_AB (2 * m + 1) (α m) := rfl
    have hA' : prismCochain H_A (2 * m + 1) (ζ (m + 1)) =
        adamsOddCochain hq m H_A + mapX g_A (2 * m + 1) (α m) :=
      prismCochain_buChernCocycle_eq_adamsOddCochain_add hq m H_A
    have hB' : prismCochain H_B (2 * m + 1) (ζ (m + 1)) =
        adamsOddCochain hq m H_B + mapX g_B (2 * m + 1) (α m) :=
      prismCochain_buChernCocycle_eq_adamsOddCochain_add hq m H_B
    rw [hP_AB', hP_AB, hP_H2, hA', hB', Finset.sum_congr rfl (fun i _ ↦ hSumTerm i),
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hη_eq : CX.d (2 * m) (2 * m + 1)
          (γ_tr1 + γ_tr2 - prismCochain (homotopyProdMk H_A' H_B') (2 * m) β₁ +
            (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m) η₀) =
        CX.d (2 * m) (2 * m + 1) (γ_tr1 + γ_tr2) -
          CX.d (2 * m) (2 * m + 1) (prismCochain (homotopyProdMk H_A' H_B') (2 * m) β₁) +
          CX.d (2 * m) (2 * m + 1)
            ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m) η₀) := by
      simp only [map_add, map_sub]
    rw [hη_eq]
    have hΩ : CX.d (2 * m) (2 * m + 1)
            ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m) η₀) +
          (Q ^ (m + 1) - 1) •
            (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m + 1) β₀ =
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m + 1) ω :=
      hη₀_pull.symm
    have hΩ' : CX.d (2 * m) (2 * m + 1)
          ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m) η₀) =
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m + 1) ω -
          (Q ^ (m + 1) - 1) •
            (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m + 1) β₀ :=
      eq_sub_of_add_eq hΩ
    rw [hΩ', hω_expand]
    abel
  exact ⟨γ_tr1 + γ_tr2 - prismCochain (homotopyProdMk H_A' H_B') (2 * m) β₁ +
    (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m) η₀, β₀, hDiff⟩

/-- **Exact Whitney Sum Formula for `adamsOddClassOfHomotopy`** (`σ = 𝟙 X` case of
`whitneySumHomotopy`) (`\label{thm:sct-aws-whitney-formula}`). -/
theorem adamsOddClassOfHomotopy_whitneySumHomotopy {X : TopCat.{0}} {q : ℕ} (hq : 2 ≤ q)
    {r d_A d_B E_A E_B ℓ : ℕ} (hℓ : ℓ ∣ q ^ r - 1) (m : ℕ)
    {hA : d_A ≤ E_A} {hB : d_B ≤ E_B}
    {ψ_A : TopCat.of (buStage d_A) ⟶ TopCat.of (buStage E_A)}
    {ψ_B : TopCat.of (buStage d_B) ⟶ TopCat.of (buStage E_B)}
    (hψA : ψ_A ≫ buStageToComplexBU E_A = buStageToComplexBU d_A ≫ adamsPsiIter q (by omega) r)
    (hψB : ψ_B ≫ buStageToComplexBU E_B = buStageToComplexBU d_B ≫ adamsPsiIter q (by omega) r)
    {f_A : X ⟶ TopCat.of (buStage d_A)} {f_B : X ⟶ TopCat.of (buStage d_B)}
    (H_add : TopCat.Homotopy (buStageSum d_A d_B ≫ adamsPsiIter q (by omega) r)
      ((ψ_A ⊗ₘ ψ_B) ≫ buStageSum E_A E_B))
    (H_stab : TopCat.Homotopy ((buStageTrans hA ⊗ₘ buStageTrans hB) ≫ buStageSum E_A E_B)
      (buStageSum d_A d_B))
    (H_A' : TopCat.Homotopy (f_A ≫ ψ_A) (𝟙 X ≫ f_A ≫ buStageTrans hA))
    (H_B' : TopCat.Homotopy (f_B ≫ ψ_B) (𝟙 X ≫ f_B ≫ buStageTrans hB)) :
    let g_A : X ⟶ complexBU := f_A ≫ buStageToComplexBU d_A
    let g_B : X ⟶ complexBU := f_B ≫ buStageToComplexBU d_B
    let g_AB : X ⟶ complexBU := CartesianMonoidalCategory.lift f_A f_B ≫ buStageSum d_A d_B
    let H_A : TopCat.Homotopy (g_A ≫ adamsPsiIter q (by omega) r) g_A :=
      homotopyCast (homotopyWhiskerRight H_A' (buStageToComplexBU E_A))
        (by rw [Category.assoc, hψA, ← Category.assoc])
        (by rw [Category.id_comp, Category.assoc, buStageTrans_comp_buStageToComplexBU])
    let H_B : TopCat.Homotopy (g_B ≫ adamsPsiIter q (by omega) r) g_B :=
      homotopyCast (homotopyWhiskerRight H_B' (buStageToComplexBU E_B))
        (by rw [Category.assoc, hψB, ← Category.assoc])
        (by rw [Category.id_comp, Category.assoc, buStageTrans_comp_buStageToComplexBU])
    let H_AB : TopCat.Homotopy (g_AB ≫ adamsPsiIter q (by omega) r) g_AB :=
      homotopyCast (whitneySumHomotopy (𝟙 X) (by omega) H_add H_stab H_A' H_B')
        (Category.assoc _ _ _).symm (Category.id_comp _)
    adamsOddClassOfHomotopy q hq r ℓ hℓ m H_AB =
      adamsOddClassOfHomotopy q hq r ℓ hℓ m H_A +
        adamsOddClassOfHomotopy q hq r ℓ hℓ m H_B +
        ∑ i : Fin m,
          (X.singularCup (ZMod ℓ) (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).inv
              (ρ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).hom (2 * i.1 + 1) (2 * (m - i.1))
              (2 * m + 1) (by have := i.isLt; omega)
              (adamsOddClassOfHomotopy q hq r ℓ hℓ i.1 H_A)
              (singularCohomologyIntToRing X (ZMod ℓ) (2 * (m - i.1))
                (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) g_B
                  (2 * (m - i.1)) (buChernClass (m - i.1)))) +
            X.singularCup (ZMod ℓ) (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).inv
              (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).hom (2 * (i.1 + 1)) (2 * (m - 1 - i.1) + 1)
              (2 * m + 1) (by have := i.isLt; omega)
              (singularCohomologyIntToRing X (ZMod ℓ) (2 * (i.1 + 1))
                (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) g_A (2 * (i.1 + 1))
                  (buChernClass (i.1 + 1))))
              (adamsOddClassOfHomotopy q hq r ℓ hℓ (m - 1 - i.1) H_B)) := by
  intro g_A g_B g_AB H_A H_B H_AB
  let ψ := adamsPsiIter q (by omega) r
  let Q := q ^ r
  let fAB : X ⟶ TopCat.of (buStage d_A) ⊗ TopCat.of (buStage d_B) :=
    CartesianMonoidalCategory.lift f_A f_B
  let CX := X.singularCochainComplex mZ ℤ mZ
  let mapX {Z : TopCat.{0}} (u : Z ⟶ complexBU) (k : ℕ) :=
    (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) u).f k
  let ζ (k : ℕ) := buChernCocycle k
  let α (k : ℕ) := buAdamsCoboundary q hq r k
  have hd_pull_ζ {Z : TopCat.{0}} (u : Z ⟶ complexBU) (k : ℕ) :
      (Z.singularCochainComplex mZ ℤ mZ).d (2 * k) (2 * k + 1) (mapX u (2 * k) (ζ k)) = 0 := by
    have hc := HomologicalComplex.Hom.comm_apply
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) u) (2 * k) (2 * k + 1) (ζ k)
    rw [d_buChernCocycle k, map_zero] at hc; exact hc
  obtain ⟨γ_diff, β₀, hDiff⟩ := exists_adamsOddCochain_whitneySum_diff hq m hψA hψB
    H_add H_stab H_A' H_B'
  have hDiv_sum : ∀ (S : Finset (Fin m)) (F : Fin m → CX.X (2 * m + 1)),
      (∀ i ∈ S, ∃ γ, CX.d (2 * m + 1) (2 * (m + 1)) (F i) = ℓ • γ) →
      ∃ γ, CX.d (2 * m + 1) (2 * (m + 1)) (∑ i ∈ S, F i) = ℓ • γ := by
    intro S F hF
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨γ₁, hγ₁⟩ := hF a (Finset.mem_insert_self a s)
      obtain ⟨γ₂, hγ₂⟩ := ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
      exact ⟨γ₁ + γ₂, by rw [Finset.sum_insert ha, map_add, hγ₁, hγ₂, smul_add]⟩
  have hMod_sum : ∀ (S : Finset (Fin m)) (F : Fin m → CX.X (2 * m + 1))
      (hF : ∀ i, ∃ γ, CX.d (2 * m + 1) (2 * (m + 1)) (F i) = ℓ • γ),
      modPrimeClassOfCochain X ℓ (2 * m + 1) (∑ i ∈ S, F i)
          (hDiv_sum S F fun i _ ↦ hF i) =
        ∑ i ∈ S, modPrimeClassOfCochain X ℓ (2 * m + 1) (F i) (hF i) := by
    intro S F hF
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 := modPrimeClassOfCochain_nsmul_eq_zero X ℓ (2 * m + 1) 0 ⟨0, by simp⟩
      simpa using h0
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [modPrimeClassOfCochain_add X ℓ (2 * m + 1) (F a) (∑ i ∈ s, F i) (hF a)
        (hDiv_sum s F fun i _ ↦ hF i), ih]
  let cupSum : CX.X (2 * m + 1) := ∑ i : Fin m,
    (intCupCochain X (2 * i.1 + 1) (2 * (m - i.1)) (2 * m + 1) (by have := i.isLt; omega)
        (adamsOddCochain hq i.1 H_A) (mapX g_B (2 * (m - i.1)) (ζ (m - i.1))) +
      intCupCochain X (2 * (i.1 + 1)) (2 * (m - 1 - i.1) + 1) (2 * m + 1)
        (by have := i.isLt; omega)
        (mapX (g_A ≫ ψ) (2 * (i.1 + 1)) (ζ (i.1 + 1))) (adamsOddCochain hq (m - 1 - i.1) H_B))
  let errTerm : CX.X (2 * m + 1) :=
    (Q ^ (m + 1) - 1) •
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f (2 * m + 1) β₀ -
      ∑ i : Fin m,
        (Q ^ (m - i.1) - 1) •
          intCupCochain X (2 * i.1 + 1) (2 * (m - i.1)) (2 * m + 1) (by have := i.isLt; omega)
            (mapX g_A (2 * i.1 + 1) (α i.1))
            (mapX g_B (2 * (m - i.1)) (ζ (m - i.1)))
  have hErrMult : ∃ w : CX.X (2 * m + 1), errTerm = ℓ • w := by
    obtain ⟨t₀, ht₀⟩ := dvd_pow_sub_one (k := m + 1) hℓ
    let coeff (i : Fin m) : ℕ := (dvd_pow_sub_one (k := m - i.1) hℓ).choose
    have hcoeff (i : Fin m) : Q ^ (m - i.1) - 1 = ℓ * coeff i :=
      (dvd_pow_sub_one (k := m - i.1) hℓ).choose_spec
    refine ⟨t₀ • (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) fAB).f
        (2 * m + 1) β₀ -
      ∑ i : Fin m,
        coeff i • intCupCochain X (2 * i.1 + 1) (2 * (m - i.1)) (2 * m + 1)
          (by have := i.isLt; omega)
          (mapX g_A (2 * i.1 + 1) (α i.1))
          (mapX g_B (2 * (m - i.1)) (ζ (m - i.1))), ?_⟩
    dsimp only [errTerm]
    rw [ht₀, mul_nsmul', smul_sub, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcoeff i, mul_nsmul']
  obtain ⟨wErr, hwErr⟩ := hErrMult
  have hDivA : ∃ γ, CX.d (2 * m + 1) (2 * (m + 1)) (adamsOddCochain hq m H_A) = ℓ • γ := by
    obtain ⟨t, ht⟩ := dvd_pow_sub_one (k := m + 1) hℓ
    exact ⟨_, by rw [d_adamsOddCochain hq m H_A, ht, mul_nsmul']⟩
  have hDivB : ∃ γ, CX.d (2 * m + 1) (2 * (m + 1)) (adamsOddCochain hq m H_B) = ℓ • γ := by
    obtain ⟨t, ht⟩ := dvd_pow_sub_one (k := m + 1) hℓ
    exact ⟨_, by rw [d_adamsOddCochain hq m H_B, ht, mul_nsmul']⟩
  have hDivTerm (i : Fin m) :
      ∃ γ, CX.d (2 * m + 1) (2 * (m + 1))
        (intCupCochain X (2 * i.1 + 1) (2 * (m - i.1)) (2 * m + 1) (by have := i.isLt; omega)
            (adamsOddCochain hq i.1 H_A) (mapX g_B (2 * (m - i.1)) (ζ (m - i.1))) +
          intCupCochain X (2 * (i.1 + 1)) (2 * (m - 1 - i.1) + 1) (2 * m + 1)
            (by have := i.isLt; omega)
            (mapX (g_A ≫ ψ) (2 * (i.1 + 1)) (ζ (i.1 + 1)))
            (adamsOddCochain hq (m - 1 - i.1) H_B)) = ℓ • γ := by
    obtain ⟨γ₁, hγ₁⟩ := d_adamsOddCochain_cup_cocycle hq H_A hℓ (p := i.1) (n := 2 * m + 1)
      (by have := i.isLt; omega) _ (hd_pull_ζ g_B (m - i.1))
    obtain ⟨γ₂, hγ₂⟩ := d_cocycle_cup_adamsOddCochain hq H_B hℓ (q' := m - 1 - i.1)
      (n := 2 * m + 1) (by have := i.isLt; omega) _ (hd_pull_ζ (g_A ≫ ψ) (i.1 + 1))
    exact ⟨γ₁ + γ₂, by
      change CX.d (2 * m + 1) (2 * m + 1 + 1) _ = _
      rw [map_add, hγ₁, hγ₂, smul_add]⟩
  have hDivCup := hDiv_sum Finset.univ _ fun i _ ↦ hDivTerm i
  have hDivD : ∃ γ, CX.d (2 * m + 1) (2 * (m + 1)) (CX.d (2 * m) (2 * m + 1) γ_diff) =
      ℓ • γ :=
    ⟨0, by
      have hdd := ConcreteCategory.congr_hom (CX.d_comp_d (2 * m) (2 * m + 1) (2 * (m + 1))) γ_diff
      change CX.d (2 * m + 1) (2 * (m + 1)) (CX.d (2 * m) (2 * m + 1) γ_diff) = ℓ • 0
      simpa only [ConcreteCategory.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
        smul_zero] using hdd⟩
  have hDivErr : ∃ γ, CX.d (2 * m + 1) (2 * (m + 1)) errTerm = ℓ • γ :=
    ⟨CX.d (2 * m + 1) (2 * (m + 1)) wErr, by rw [hwErr, map_nsmul]⟩
  have hDivMain : ∃ γ, CX.d (2 * m + 1) (2 * (m + 1))
      (adamsOddCochain hq m H_A + adamsOddCochain hq m H_B + cupSum) = ℓ • γ := by
    obtain ⟨γ₁, hγ₁⟩ := hDivA; obtain ⟨γ₂, hγ₂⟩ := hDivB; obtain ⟨γ₃, hγ₃⟩ := hDivCup
    exact ⟨γ₁ + γ₂ + γ₃, by rw [map_add, map_add, hγ₁, hγ₂, hγ₃, smul_add, smul_add]⟩
  have hDivTail : ∃ γ, CX.d (2 * m + 1) (2 * (m + 1))
      (CX.d (2 * m) (2 * m + 1) γ_diff + errTerm) = ℓ • γ := by
    obtain ⟨γ₁, hγ₁⟩ := hDivD; obtain ⟨γ₂, hγ₂⟩ := hDivErr
    exact ⟨γ₁ + γ₂, by rw [map_add, hγ₁, hγ₂, smul_add]⟩
  have hDivAB : ∃ β, CX.d (2 * m + 1) (2 * m + 1 + 1) (adamsOddCochain hq m H_AB) = ℓ • β := by
    obtain ⟨t, ht⟩ := dvd_pow_sub_one (k := m + 1) hℓ
    refine ⟨t • (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) g_AB).f
      (2 * (m + 1)) (ζ (m + 1)), ?_⟩
    change CX.d (2 * m + 1) (2 * (m + 1)) (adamsOddCochain hq m H_AB) = _
    rw [d_adamsOddCochain hq m H_AB, ht, mul_nsmul']
  rw [adamsOddClassOfHomotopy_eq_modPrimeClass q hq r ℓ hℓ m H_AB hDivAB]
  have hEqMain : modPrimeClassOfCochain X ℓ (2 * m + 1) (adamsOddCochain hq m H_AB) hDivAB =
      modPrimeClassOfCochain X ℓ (2 * m + 1)
        (adamsOddCochain hq m H_A + adamsOddCochain hq m H_B + cupSum) hDivMain := by
    have h1 : modPrimeClassOfCochain X ℓ (2 * m + 1) (adamsOddCochain hq m H_AB) hDivAB =
        modPrimeClassOfCochain X ℓ (2 * m + 1)
          ((adamsOddCochain hq m H_A + adamsOddCochain hq m H_B + cupSum) +
            (CX.d (2 * m) (2 * m + 1) γ_diff + errTerm))
          (by obtain ⟨a, ha⟩ := hDivMain; obtain ⟨b, hb⟩ := hDivTail
              refine ⟨a + b, ?_⟩
              change CX.d (2 * m + 1) (2 * (m + 1)) _ = _
              rw [map_add, ha, hb, smul_add]) := by
      congr 1
    rw [h1, modPrimeClassOfCochain_add X ℓ (2 * m + 1) _ _ hDivMain hDivTail,
      modPrimeClassOfCochain_add X ℓ (2 * m + 1) _ _ hDivD hDivErr,
      modPrimeClassOfCochain_d_eq_zero]
    have hE0 : modPrimeClassOfCochain X ℓ (2 * m + 1) errTerm hDivErr = 0 := by
      have h' : modPrimeClassOfCochain X ℓ (2 * m + 1) (ℓ • wErr)
          ⟨CX.d (2 * m + 1) (2 * (m + 1)) wErr, map_nsmul _ _ _⟩ = 0 :=
        modPrimeClassOfCochain_nsmul_eq_zero X ℓ (2 * m + 1) wErr _
      simpa only [hwErr] using h'
    rw [hE0, add_zero, add_zero]
  rw [hEqMain,
    modPrimeClassOfCochain_add X ℓ (2 * m + 1) _ _
      (by obtain ⟨a, ha⟩ := hDivA; obtain ⟨b, hb⟩ := hDivB
          refine ⟨a + b, ?_⟩
          change CX.d (2 * m + 1) (2 * (m + 1)) _ = _
          rw [map_add, ha, hb, smul_add]) hDivCup,
    modPrimeClassOfCochain_add X ℓ (2 * m + 1) _ _ hDivA hDivB]
  congr 1
  dsimp only [cupSum]
  rw [hMod_sum Finset.univ _ hDivTerm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiLt := i.isLt
  have h1 := d_adamsOddCochain_cup_cocycle hq H_A hℓ (p := i.1) (n := 2 * m + 1) (by omega) _
    (hd_pull_ζ g_B (m - i.1))
  have h2 := d_cocycle_cup_adamsOddCochain hq H_B hℓ (q' := m - 1 - i.1) (n := 2 * m + 1)
    (by omega) _ (hd_pull_ζ (g_A ≫ ψ) (i.1 + 1))
  rw [modPrimeClassOfCochain_add X ℓ (2 * m + 1) _ _ h1 h2]
  have hPullCyc (u : X ⟶ complexBU) (k : ℕ) :
      CX.homologyπ (2 * k) (CX.moduleCatCyclesMk (mapX u (2 * k) (ζ k)) (2 * k + 1) (by simp)
          (hd_pull_ζ u k)) =
        TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) u (2 * k) (buChernClass k) := by
    let CBU := complexBU.singularCochainComplex mZ ℤ mZ
    let c₀ := CBU.moduleCatCyclesMk (ζ k) (2 * k + 1) (by simp) (d_buChernCocycle k)
    have hEq : CX.moduleCatCyclesMk (mapX u (2 * k) (ζ k)) (2 * k + 1) (by simp) (hd_pull_ζ u k) =
        HomologicalComplex.cyclesMap
          (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) u) (2 * k) c₀ := by
      apply CX.moduleCat_iCycles_injective (2 * k)
      dsimp only [CX, CBU, c₀]
      simp only [HomologicalComplex.iCycles_moduleCatCyclesMk,
        HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, mapX]
    rw [hEq, ← HomologicalComplex.moduleCat_homologyMap_homologyπ]
    exact congrArg (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) u (2 * k))
      (homologyπ_buChernCocycle k)
  congr 1
  · have hA_div : ∃ β, CX.d (2 * i.1 + 1) (2 * i.1 + 1 + 1)
        (adamsOddCochain hq i.1 H_A) = ℓ • β := by
      obtain ⟨t, ht⟩ := dvd_pow_sub_one (k := i.1 + 1) hℓ
      refine ⟨t • (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) g_A).f
        (2 * (i.1 + 1)) (ζ (i.1 + 1)), ?_⟩
      change CX.d (2 * i.1 + 1) (2 * (i.1 + 1)) (adamsOddCochain hq i.1 H_A) = _
      rw [d_adamsOddCochain hq i.1 H_A, ht, mul_nsmul']
    rw [← modPrimeClassOfCochain_cup_cocycle X ℓ (2 * i.1 + 1) (2 * (m - i.1))
      (2 * m + 1) (by omega) _ hA_div _ (hd_pull_ζ g_B (m - i.1)) h1,
      hPullCyc g_B (m - i.1)]
    exact (congrArg (fun f ↦ f (adamsOddClassOfHomotopy q hq r ℓ hℓ i.1 H_A)
      (singularCohomologyIntToRing X (ZMod ℓ) (2 * (m - i.1))
        (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) g_B
          (2 * (m - i.1)) (buChernClass (m - i.1)))))
      (TopCat.singularCup_rightUnitor_eq_leftUnitor X (ZMod ℓ) (2 * i.1 + 1) (2 * (m - i.1))
        (2 * m + 1) (by omega))).symm
  · have hB_div : ∃ β, CX.d (2 * (m - 1 - i.1) + 1) (2 * (m - 1 - i.1) + 1 + 1)
        (adamsOddCochain hq (m - 1 - i.1) H_B) = ℓ • β := by
      obtain ⟨t, ht⟩ := dvd_pow_sub_one (k := (m - 1 - i.1) + 1) hℓ
      refine ⟨t • (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) g_B).f
        (2 * ((m - 1 - i.1) + 1)) (ζ ((m - 1 - i.1) + 1)), ?_⟩
      change CX.d (2 * (m - 1 - i.1) + 1) (2 * ((m - 1 - i.1) + 1))
        (adamsOddCochain hq (m - 1 - i.1) H_B) = _
      rw [d_adamsOddCochain hq (m - 1 - i.1) H_B, ht, mul_nsmul']
    rw [← cocycle_cup_modPrimeClassOfCochain X ℓ (2 * (i.1 + 1)) (2 * (m - 1 - i.1) + 1)
      (2 * m + 1) (by omega) _ (hd_pull_ζ (g_A ≫ ψ) (i.1 + 1)) _ hB_div h2,
      hPullCyc (g_A ≫ ψ) (i.1 + 1)]
    have hψ_mod : singularCohomologyIntToRing X (ZMod ℓ) (2 * (i.1 + 1))
          (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) (g_A ≫ ψ) (2 * (i.1 + 1))
            (buChernClass (i.1 + 1))) =
        singularCohomologyIntToRing X (ZMod ℓ) (2 * (i.1 + 1))
          (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) g_A (2 * (i.1 + 1))
            (buChernClass (i.1 + 1))) := by
      rw [TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply,
        singularCohomologyMap_adamsPsiIter_buChernClass (by omega) r (i.1 + 1),
        map_zsmul, map_zsmul]
      have hQ1 : ((((q ^ r : ℕ) : ℤ) ^ (i.1 + 1) : ℤ) : ZMod ℓ) = 1 := by
        have hq1 : ((q ^ r : ℕ) : ZMod ℓ) = 1 := by
          have hsub : ((q ^ r - 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hℓ
          have hle : 1 ≤ q ^ r := Nat.one_le_pow _ _ (by omega)
          rw [Nat.cast_sub hle, Nat.cast_one] at hsub
          exact sub_eq_zero.mp hsub
        have hcast : ((((q ^ r : ℕ) : ℤ) ^ (i.1 + 1) : ℤ) : ZMod ℓ) =
            ((q ^ r : ℕ) : ZMod ℓ) ^ (i.1 + 1) := by
          push_cast; rfl
        rw [hcast, hq1, one_pow]
      have hSmul : ∀ (a : ℤ) (x : X.singularCohomology (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ)
          (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (2 * (i.1 + 1))), a • x = (a : ZMod ℓ) • x :=
        fun a x ↦ by rw [Int.cast_smul_eq_zsmul]
      rw [hSmul, hQ1, one_smul]
    rw [hψ_mod]
    rfl

/-- **Compact Equivariant Whitney Sum Package**: given a compact space `X`, an endomorphism
`σ : X ⟶ X`, stage maps `f_A : X ⟶ buStage d_A`, `f_B : X ⟶ buStage d_B`, and homotopies
`H_A : (f_A ≫ ι_{d_A} ≫ ψ^{q^r}) ≃ (σ ≫ f_A ≫ ι_{d_A})` and
`H_B : (f_B ≫ ι_{d_B} ≫ ψ^{q^r}) ≃ (σ ≫ f_B ≫ ι_{d_B})`, produces a homotopy
`H_AB : (⟨f_A, f_B⟩ ≫ buStageSum ≫ ψ^{q^r}) ≃ (σ ≫ ⟨f_A, f_B⟩ ≫ buStageSum)` whose pullback
along ANY `ι : X₀ ⟶ X` with `ι ≫ σ = ι` satisfies the exact mod-`ℓ` Whitney sum formula for all
`ℓ ∣ q^r - 1` and `m : ℕ` (`\label{thm:sct-aws-main}`). -/
theorem exists_whitneySum_homotopy_with_end {X : TopCat.{0}} [CompactSpace X] (σ : X ⟶ X)
    {q : ℕ} (hq : 2 ≤ q) {r d_A d_B : ℕ}
    {f_A : X ⟶ TopCat.of (buStage d_A)} {f_B : X ⟶ TopCat.of (buStage d_B)}
    (H_A : TopCat.Homotopy
      ((f_A ≫ buStageToComplexBU d_A) ≫ adamsPsiIter q (by omega) r)
      (σ ≫ f_A ≫ buStageToComplexBU d_A))
    (H_B : TopCat.Homotopy
      ((f_B ≫ buStageToComplexBU d_B) ≫ adamsPsiIter q (by omega) r)
      (σ ≫ f_B ≫ buStageToComplexBU d_B)) :
    ∃ H_AB : TopCat.Homotopy
        ((CartesianMonoidalCategory.lift f_A f_B ≫ buStageSum d_A d_B) ≫
          adamsPsiIter q (by omega) r)
        (σ ≫ CartesianMonoidalCategory.lift f_A f_B ≫ buStageSum d_A d_B),
      ∀ {X₀ : TopCat.{0}} (ι : X₀ ⟶ X) (hισ : ι ≫ σ = ι)
        (ℓ : ℕ) (hℓ : ℓ ∣ q ^ r - 1) (m : ℕ),
        let g_A₀ : X₀ ⟶ complexBU := ι ≫ f_A ≫ buStageToComplexBU d_A
        let g_B₀ : X₀ ⟶ complexBU := ι ≫ f_B ≫ buStageToComplexBU d_B
        let H_A₀ : TopCat.Homotopy (g_A₀ ≫ adamsPsiIter q (by omega) r) g_A₀ :=
          homotopyCast (homotopyWhiskerLeft ι H_A) (Category.assoc _ _ _).symm
            (by rw [← Category.assoc, hισ])
        let H_B₀ : TopCat.Homotopy (g_B₀ ≫ adamsPsiIter q (by omega) r) g_B₀ :=
          homotopyCast (homotopyWhiskerLeft ι H_B) (Category.assoc _ _ _).symm
            (by rw [← Category.assoc, hισ])
        let H_AB₀ : TopCat.Homotopy
            ((ι ≫ CartesianMonoidalCategory.lift f_A f_B ≫ buStageSum d_A d_B) ≫
              adamsPsiIter q (by omega) r)
            (ι ≫ CartesianMonoidalCategory.lift f_A f_B ≫ buStageSum d_A d_B) :=
          homotopyCast (homotopyWhiskerLeft ι H_AB) (Category.assoc _ _ _).symm
            (by rw [← Category.assoc, hισ])
        adamsOddClassOfHomotopy q hq r ℓ hℓ m H_AB₀ =
          adamsOddClassOfHomotopy q hq r ℓ hℓ m H_A₀ +
            adamsOddClassOfHomotopy q hq r ℓ hℓ m H_B₀ +
            ∑ i : Fin m,
              (X₀.singularCup (ZMod ℓ) (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).inv
                  (ρ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).hom (2 * i.1 + 1) (2 * (m - i.1))
                  (2 * m + 1) (by have := i.isLt; omega)
                  (adamsOddClassOfHomotopy q hq r ℓ hℓ i.1 H_A₀)
                  (singularCohomologyIntToRing X₀ (ZMod ℓ) (2 * (m - i.1))
                    (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) g_B₀
                      (2 * (m - i.1)) (buChernClass (m - i.1)))) +
                X₀.singularCup (ZMod ℓ) (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).inv
                  (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).hom (2 * (i.1 + 1)) (2 * (m - 1 - i.1) + 1)
                  (2 * m + 1) (by have := i.isLt; omega)
                  (singularCohomologyIntToRing X₀ (ZMod ℓ) (2 * (i.1 + 1))
                    (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) g_A₀ (2 * (i.1 + 1))
                      (buChernClass (i.1 + 1))))
                  (adamsOddClassOfHomotopy q hq r ℓ hℓ (m - 1 - i.1) H_B₀)) := by
  obtain ⟨D_A, ψ_A0, hψA0⟩ :=
    exists_buStage_lift_of_compact (buStageToComplexBU d_A ≫ adamsPsiIter q (by omega) r)
  obtain ⟨D_B, ψ_B0, hψB0⟩ :=
    exists_buStage_lift_of_compact (buStageToComplexBU d_B ≫ adamsPsiIter q (by omega) r)
  have hHA_eq : (f_A ≫ buStageToComplexBU d_A) ≫ adamsPsiIter q (by omega) r =
      (f_A ≫ ψ_A0) ≫ buStageToComplexBU D_A := by rw [Category.assoc, ← hψA0, Category.assoc]
  have hHB_eq : (f_B ≫ buStageToComplexBU d_B) ≫ adamsPsiIter q (by omega) r =
      (f_B ≫ ψ_B0) ≫ buStageToComplexBU D_B := by rw [Category.assoc, ← hψB0, Category.assoc]
  obtain ⟨E_A, hDA, hEA, H_A', hH_A'⟩ := exists_buStage_homotopy_lift_of_compact
    (homotopyCast H_A hHA_eq (Category.assoc σ f_A _).symm)
  obtain ⟨E_B, hDB, hEB, H_B', hH_B'⟩ := exists_buStage_homotopy_lift_of_compact
    (homotopyCast H_B hHB_eq (Category.assoc σ f_B _).symm)
  let ψ_A := ψ_A0 ≫ buStageTrans hDA
  let ψ_B := ψ_B0 ≫ buStageTrans hDB
  have hψA : ψ_A ≫ buStageToComplexBU E_A = buStageToComplexBU d_A ≫ adamsPsiIter q (by omega) r :=
    by rw [Category.assoc, buStageTrans_comp_buStageToComplexBU, hψA0]
  have hψB : ψ_B ≫ buStageToComplexBU E_B = buStageToComplexBU d_B ≫ adamsPsiIter q (by omega) r :=
    by rw [Category.assoc, buStageTrans_comp_buStageToComplexBU, hψB0]
  obtain ⟨H_add⟩ := homotopic_buStageSum_adamsPsiIter q (by omega) r d_A d_B E_A E_B ψ_A ψ_B hψA hψB
  obtain ⟨H_stab⟩ := homotopic_buStageSum_trans hEA hEB
  let H_A'' : TopCat.Homotopy (f_A ≫ ψ_A) (σ ≫ f_A ≫ buStageTrans hEA) :=
    homotopyCast H_A' (Category.assoc f_A ψ_A0 _) (Category.assoc σ f_A _)
  let H_B'' : TopCat.Homotopy (f_B ≫ ψ_B) (σ ≫ f_B ≫ buStageTrans hEB) :=
    homotopyCast H_B' (Category.assoc f_B ψ_B0 _) (Category.assoc σ f_B _)
  let H_AB := homotopyCast (whitneySumHomotopy σ (by omega) H_add H_stab H_A'' H_B'')
    (Category.assoc _ _ _).symm rfl
  refine ⟨H_AB, fun {X₀} ι hισ ℓ hℓ m ↦ ?_⟩
  intro g_A₀ g_B₀ H_A₀ H_B₀ H_AB₀
  let H_A₀' : TopCat.Homotopy ((ι ≫ f_A) ≫ ψ_A) (𝟙 X₀ ≫ (ι ≫ f_A) ≫ buStageTrans hEA) :=
    homotopyCast (homotopyWhiskerLeft ι H_A'') (Category.assoc _ _ _).symm
      (by rw [Category.id_comp, ← Category.assoc, hισ, Category.assoc])
  let H_B₀' : TopCat.Homotopy ((ι ≫ f_B) ≫ ψ_B) (𝟙 X₀ ≫ (ι ≫ f_B) ≫ buStageTrans hEB) :=
    homotopyCast (homotopyWhiskerLeft ι H_B'') (Category.assoc _ _ _).symm
      (by rw [Category.id_comp, ← Category.assoc, hισ, Category.assoc])
  have hThm := adamsOddClassOfHomotopy_whitneySumHomotopy hq hℓ m hψA hψB H_add H_stab H_A₀' H_B₀'
  have hEqA : (homotopyCast (homotopyWhiskerRight H_A₀' (buStageToComplexBU E_A))
        (by rw [Category.assoc, hψA, ← Category.assoc])
        (by rw [Category.id_comp, Category.assoc, buStageTrans_comp_buStageToComplexBU])) =
      homotopyCast H_A₀ (by simp only [g_A₀, Category.assoc]) (Category.assoc _ _ _).symm := by
    ext ⟨t, x⟩
    have h1 := congrFun (congrArg DFunLike.coe hH_A') (t, ι x)
    simp only [homotopyCast_apply] at h1 ⊢
    exact h1
  have hEqB : (homotopyCast (homotopyWhiskerRight H_B₀' (buStageToComplexBU E_B))
        (by rw [Category.assoc, hψB, ← Category.assoc])
        (by rw [Category.id_comp, Category.assoc, buStageTrans_comp_buStageToComplexBU])) =
      homotopyCast H_B₀ (by simp only [g_B₀, Category.assoc]) (Category.assoc _ _ _).symm := by
    ext ⟨t, x⟩
    have h1 := congrFun (congrArg DFunLike.coe hH_B') (t, ι x)
    simp only [homotopyCast_apply] at h1 ⊢
    exact h1
  have hEqAB (t : unitInterval) (x : X₀) :
      (homotopyCast (whitneySumHomotopy (𝟙 X₀) (by omega) H_add H_stab H_A₀' H_B₀')
        (Category.assoc _ _ _).symm (Category.id_comp _)) (t, x) = H_AB₀ (t, x) := by
    rw [homotopyCast_apply]
    change whitneySumHomotopy (𝟙 X₀) (by omega) H_add H_stab H_A₀' H_B₀' (t, x) =
      whitneySumHomotopy σ (by omega) H_add H_stab H_A'' H_B'' (t, ι x)
    simp only [whitneySumHomotopy, ContinuousMap.Homotopy.trans_apply]
    split_ifs with h1 h2
    · rfl
    · rfl
    · have hσx : σ (ι x) = ι x := congrArg (fun g : X₀ ⟶ X ↦ g x) hισ
      change H_stab (_, (f_A (ι x), f_B (ι x))) = H_stab (_, (f_A (σ (ι x)), f_B (σ (ι x))))
      rw [hσx]
  have hCastOdd : ∀ {f₁ f₂ : X₀ ⟶ complexBU} (hf : f₁ = f₂) (k : ℕ)
      (H₁ : TopCat.Homotopy (f₁ ≫ adamsPsiIter q (by omega) r) f₁)
      (H₂ : TopCat.Homotopy (f₂ ≫ adamsPsiIter q (by omega) r) f₂),
      (∀ t x, H₁ (t, x) = H₂ (t, x)) →
      adamsOddClassOfHomotopy q hq r ℓ hℓ k H₁ = adamsOddClassOfHomotopy q hq r ℓ hℓ k H₂ := by
    rintro f₁ _ rfl k H₁ H₂ hpt
    have hEq : H₁ = H₂ := by ext ⟨t, x⟩; exact hpt t x
    rw [hEq]
  have hfA : (ι ≫ f_A) ≫ buStageToComplexBU d_A = g_A₀ := Category.assoc _ _ _
  have hfB : (ι ≫ f_B) ≫ buStageToComplexBU d_B = g_B₀ := Category.assoc _ _ _
  have hfAB : CartesianMonoidalCategory.lift (ι ≫ f_A) (ι ≫ f_B) ≫ buStageSum d_A d_B =
      ι ≫ CartesianMonoidalCategory.lift f_A f_B ≫ buStageSum d_A d_B := rfl
  have hL : adamsOddClassOfHomotopy q hq r ℓ hℓ m
        (homotopyCast (whitneySumHomotopy (𝟙 X₀) (by omega) H_add H_stab H_A₀' H_B₀')
          (Category.assoc _ _ _).symm (Category.id_comp _)) =
      adamsOddClassOfHomotopy q hq r ℓ hℓ m H_AB₀ :=
    hCastOdd hfAB m _ _ hEqAB
  have hRA (k : ℕ) : adamsOddClassOfHomotopy q hq r ℓ hℓ k
        (homotopyCast (homotopyWhiskerRight H_A₀' (buStageToComplexBU E_A))
          (by rw [Category.assoc, hψA, ← Category.assoc])
          (by rw [Category.id_comp, Category.assoc, buStageTrans_comp_buStageToComplexBU])) =
      adamsOddClassOfHomotopy q hq r ℓ hℓ k H_A₀ :=
    hCastOdd hfA k _ _ (fun t x ↦ by
      have h := congrFun (congrArg DFunLike.coe hEqA) (t, x)
      simpa only [homotopyCast_apply] using h)
  have hRB (k : ℕ) : adamsOddClassOfHomotopy q hq r ℓ hℓ k
        (homotopyCast (homotopyWhiskerRight H_B₀' (buStageToComplexBU E_B))
          (by rw [Category.assoc, hψB, ← Category.assoc])
          (by rw [Category.id_comp, Category.assoc, buStageTrans_comp_buStageToComplexBU])) =
      adamsOddClassOfHomotopy q hq r ℓ hℓ k H_B₀ :=
    hCastOdd hfB k _ _ (fun t x ↦ by
      have h := congrFun (congrArg DFunLike.coe hEqB) (t, x)
      simpa only [homotopyCast_apply] using h)
  rw [← hL, hThm, hRA m, hRB m]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hRA i.1, hRB (m - 1 - i.1), hfA, hfB]

end WhitneySumOddClass

/-! ### 3. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `AdamsWhitneySum`:
1. `2 ∣ 3 ^ 1 - 1` whereas `3 ∤ 3 ^ 1 - 1`;
2. `H^1(buStage 1 × buStage 1; ℤ) = 0` (`\label{prop:sct-aws-ground}`). -/
theorem ground_and_sharpness_adamsWhitneySum :
    IsZero ((TopCat.of (buStage 1) ⊗ TopCat.of (buStage 1)).singularCohomology mZ ℤ mZ 1) ∧
      (2 ∣ 3 ^ 1 - 1) ∧ ¬ (3 ∣ 3 ^ 1 - 1) :=
  ⟨isZero_singularCohomology_buStage_prod_of_odd 1 1 0, by decide, by decide⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsWhitneySum

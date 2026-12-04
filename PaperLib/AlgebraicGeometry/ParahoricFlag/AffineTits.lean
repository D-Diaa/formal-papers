/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.AffineIwahori
public import TauCeti.GroupTheory.TitsSystem.Basic
import TauCeti.Algebra.AlgebraicGroup.Chevalley.RankOne
import TauCeti.GroupTheory.TitsSystem.Parabolic.Classification

/-!
# Rank-One Exchange and the Affine Tits System

For a valid Dynkin type `t`, Chevalley datum `D : t.ChevalleyDatum ht`, and field `k`, this
module proves the rank-one double-coset exchange for all affine simple reflections and constructs
the affine Tits system `chevalleyAffineTitsSystem k D` on `chevalleyAffineConnected k D`:

1. Rank-one double-coset exchange `B r B w B ⊆ B (r w) B ∪ B w B` for every affine simple
   reflection (finite simple and affine highest-root wall).
2. `chevalleyIwahori k D ⊔ chevalleyAffineWeylSubgroup k D = chevalleyAffineConnected k D` and
   `chevalleyAffineTitsSystem k D : TauCeti.TitsSystem (chevalleyAffineConnected k D)` with
   `T.WeylGroup ≃* P.affineWeylGroup`, `T.simple ≃ Option (Fin t.rank)`, `Infinite T.WeylGroup`,
   and `T.ambientParabolic ∅ = chevalleyIwahori k D`.

## Main declarations

* `affineSimpleRep_rankOne_exchange`: rank-one double-coset exchange for every affine simple
  reflection representative.
* `chevalleyIwahori_sup_affineWeylSubgroup`: generation `I₀ ⊔ N₀ = G₀`.
* `affineWeylProjOnN0`, `affineSimpleRepN0`, `chevalleyAffineTitsSystem`: affine Bruhat–Tits Tits
  system on `chevalleyAffineConnected k D`.
* `chevalleyAffineTitsWeylEquiv`, `infinite_chevalleyAffineTitsWeylGroup`,
  `chevalleyAffineTitsSimpleEquiv`, `chevalleyAffineTitsWeylEquiv_simple`: Weyl group isomorphism
  with `W_aff`, infinitude, and affine simple-reflection bijection.
* `chevalleyAffineTits_ambientParabolic_empty`, `ambientParabolic_eq_iwahori_sup_closure_simpleRep`,
  `affineSimpleRep_mem_ambientParabolic_iff`, `eq_ambientParabolic_of_iwahori_le`: standard
  parabolic subgroup characterization.
-/

public section

open Multiplicative TauCeti TauCeti.DynkinType
open scoped Matrix Pointwise

namespace AlgebraicGeometry.Parahoric

universe u v

variable {t : DynkinType} {ht : t.Valid}

/-! ### 1. Rank-One Double-Coset Exchange for All Affine Simple Reflections -/

section RankOneExchange

variable (k : Type u) [Field k]

private theorem rootSubgroupPoints_mem_chevalleyIwahori_of_pos (D : t.ChevalleyDatum ht)
    {γ : Fin t.numRoots} {a : LaurentSeries k}
    (h : let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
      ∃ x₀ ∈ RootPairing.fundamentalAlcove (t.rationalRootSystem ht) (t.rationalBase ht),
        a = 0 ∨ 0 < (t.rationalRootSystem ht).root' γ x₀ + (a.order : ℚ)) :
    D.rootSubgroupPoints γ (LaurentSeries k) (ofAdd a) ∈ chevalleyIwahori k D := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  obtain ⟨x₀, hx₀, ha⟩ := h
  rw [rootSubgroupPoints_mem_chevalleyIwahori_iff]
  rcases ha with rfl | hpos
  · exact Or.inl rfl
  · exact Or.inr ((isPosAffineRootVal_iff_root'_add_pos hx₀ γ a.order).mpr hpos)

private theorem simpleCorootPoints_mem_integralTorus_of_order_zero (D : t.ChevalleyDatum ht)
    (i : Fin t.rank) (u : (LaurentSeries k)ˣ) (hu : (u : LaurentSeries k).order = 0) :
    D.simpleCorootPoints i (LaurentSeries k) u ∈ integralTorus k D := by
  rw [D.simpleCorootPoints_eq_torusPoints, torusPoints_mem_integralTorus_iff]
  intro r
  rw [D.simpleCorootParameter_apply, Units.val_zpow_eq_zpow_val]
  have hnat : ∀ m : ℕ, ((u : LaurentSeries k) ^ m).order = 0 := fun m => by
    induction m with
    | zero => simp [HahnSeries.order_one]
    | succ m ih =>
      rw [pow_succ, HahnSeries.order_mul (pow_ne_zero m (Units.ne_zero u)) (Units.ne_zero u),
        ih, hu, zero_add]
  cases (D.weightLatticeBasis r : Fin t.rank → ℤ) i with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnat m
  | negSucc m =>
    rw [zpow_negSucc]
    have h0 :
        ((u : LaurentSeries k) ^ (m + 1) * ((u : LaurentSeries k) ^ (m + 1))⁻¹).order = 0 := by
      rw [mul_inv_cancel₀ (pow_ne_zero _ (Units.ne_zero u)), HahnSeries.order_one]
    rw [HahnSeries.order_mul (pow_ne_zero _ (Units.ne_zero u))
      (inv_ne_zero (pow_ne_zero _ (Units.ne_zero u))), hnat, zero_add] at h0
    exact h0

private theorem lowestRoot_commute_negRoot (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A]
    {γ : Fin t.numRoots} (hγ : γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht))
    (a b : A) :
    let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
    let mθ := (t.simplyConnectedRootDatum ht).reflectionPerm (t.rationalBase ht).highestRoot
      (t.rationalBase ht).highestRoot
    Commute (D.rootSubgroupPoints mθ A (ofAdd a)) (D.rootSubgroupPoints γ A (ofAdd b)) := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  let θ := (t.rationalBase ht).highestRoot
  let mθ := (t.simplyConnectedRootDatum ht).reflectionPerm θ θ
  have hmθ_ht : (t.rationalBase ht).height mθ = -(t.rationalBase ht).height θ := by
    dsimp only [mθ]
    rw [← DynkinType.reflectionPerm_rationalRootSystem]
    exact (t.rationalBase ht).height_reflectionPerm_self θ
  have hγ_ht : (t.rationalBase ht).height γ < 0 :=
    TauCeti.height_neg_of_mem_negRoots (t.rationalRootSystem ht) (t.rationalBase ht) hγ
  have hθ_pos : 0 < (t.rationalBase ht).height θ := (t.rationalBase ht).isPos_highestRoot
  have hsum_ne : (t.simplyConnectedRootDatum ht).root mθ +
      (t.simplyConnectedRootDatum ht).root γ ≠ 0 := by
    intro h0
    have hdeg := congrArg (chevalleyIntDeg t ht) h0
    rw [map_add, map_zero] at hdeg
    have hmθ_neg : mθ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
      rw [mem_negRoots, RootPairing.Base.isPos_iff]; omega
    have h1 := chevalleyIntDeg_neg_of_negRoot t ht hmθ_neg
    have h2 := chevalleyIntDeg_neg_of_negRoot t ht hγ
    omega
  have hcomm := commutatorElement_rootSubgroupPoints_mem_closure_posComb D A hsum_ne a b
  have hempty : {g : D.points A | ∃ (δ : Fin t.numRoots) (m n : ℕ) (w : A), 0 < m ∧ 0 < n ∧
      (t.simplyConnectedRootDatum ht).root δ =
        m • (t.simplyConnectedRootDatum ht).root mθ +
        n • (t.simplyConnectedRootDatum ht).root γ ∧
      g = D.rootSubgroupPoints δ A (ofAdd w)} = ∅ := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro δ m n w hm hn hδ _
    have hδQ : (t.rationalRootSystem ht).root δ =
        (m : ℚ) • (t.rationalRootSystem ht).root mθ +
        (n : ℚ) • (t.rationalRootSystem ht).root γ := by
      ext j
      have hj := congrFun hδ j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, DynkinType.root_rationalRootSystem,
        nsmul_eq_mul] at hj ⊢
      exact_mod_cast hj
    have hhtQ := congrArg
      (TauCeti.heightLinearMap (t.rationalRootSystem ht) (t.rationalBase ht)) hδQ
    simp only [map_add, map_smul, TauCeti.heightLinearMap_root, smul_eq_mul] at hhtQ
    have hht : (t.rationalBase ht).height δ =
        (m : ℤ) * (t.rationalBase ht).height mθ + (n : ℤ) * (t.rationalBase ht).height γ := by
      exact_mod_cast hhtQ
    have hlo := (t.rationalBase ht).neg_height_highestRoot_le_height δ
    have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
    have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith
  rw [hempty, Subgroup.closure_empty, Subgroup.mem_bot,
    commutatorElement_eq_one_iff_commute] at hcomm
  exact hcomm

private theorem simple_rankOne_exchange (D : t.ChevalleyDatum ht) (i : Fin t.rank)
    (w : D.weylSubgroup (LaurentSeries k)) {b : D.points (LaurentSeries k)}
    (hb : b ∈ chevalleyIwahori k D) :
    ∃ b₁ ∈ chevalleyIwahori k D, ∃ b₂ ∈ chevalleyIwahori k D,
      let r : D.points (LaurentSeries k) := affineSimpleRep k D (some i)
      r * b * (w : D.points (LaurentSeries k)) = b₁ * (r * w) * b₂ ∨
      r * b * (w : D.points (LaurentSeries k)) = b₁ * w * b₂ := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  let α := t.simpleIndex ht i
  let r : D.points (LaurentSeries k) := D.weylElement α (LaurentSeries k) 1
  have hr_rep : (affineSimpleRep k D (some i) : D.points (LaurentSeries k)) = r :=
    affineSimpleRep_some k D i
  obtain ⟨x₀, hx₀⟩ := RootPairing.fundamentalAlcove_nonempty (t.rationalBase ht)
  obtain ⟨uNeg, huNeg, t₀, ht₀, uPos, huPos, rfl⟩ :=
    (mem_chevalleyIwahori_iff_exists_neg_torus_pos k D b).mp hb
  obtain ⟨uP, huP, rfl⟩ := (mem_integralPosPoints_iff k D uPos).mp huPos
  obtain ⟨c, u', hu', huP_eq⟩ :=
    (mem_positivePoints_iff_exists_simple_mul_diff D i (PowerSeries k) uP).mp huP
  let u'' := D.rootSubgroupPoints α (PowerSeries k) (ofAdd c) * u' *
    (D.rootSubgroupPoints α (PowerSeries k) (ofAdd c))⁻¹
  have hu''_mem : u'' ∈ posPointsDiffSimple D i (PowerSeries k) :=
    (Subgroup.mem_normalizer_iff.mp
      (simpleRoot_mem_normalizer_posPointsDiffSimple D i (PowerSeries k) c).1 u').mp hu'
  have huP_swap : uP = u'' * D.rootSubgroupPoints α (PowerSeries k) (ofAdd c) := by
    dsimp only [u'', α]; rw [← huP_eq]; group
  have hr_u'' : r * powerSeriesPointsMap k D u'' * r⁻¹ ∈ chevalleyIwahori k D := by
    have hconj : D.weylElement α (PowerSeries k) 1 * u'' *
        (D.weylElement α (PowerSeries k) 1)⁻¹ ∈ posPointsDiffSimple D i (PowerSeries k) :=
      (Subgroup.mem_normalizer_iff.mp
        (weylElement_mem_normalizer_posPointsDiffSimple D i (PowerSeries k)) u'').mp hu''_mem
    have hpos : D.weylElement α (PowerSeries k) 1 * u'' *
        (D.weylElement α (PowerSeries k) 1)⁻¹ ∈ D.positivePoints (PowerSeries k) := by
      have hle : posPointsDiffSimple D i (PowerSeries k) ≤ D.positivePoints (PowerSeries k) := by
        rw [posPointsDiffSimple_def]
        refine iSup₂_le fun γ hγ => ?_
        rintro _ ⟨v, rfl⟩
        exact D.rootSubgroupPoints_mem_positivePoints _ hγ.1 v
      exact hle hconj
    have hr_map : powerSeriesPointsMap k D (D.weylElement α (PowerSeries k) 1) = r := by
      simpa [weylWordElem_cons, weylWordElem_nil] using
        powerSeriesPointsMap_weylWordElem k D [i]
    have hmap : r * powerSeriesPointsMap k D u'' * r⁻¹ =
        powerSeriesPointsMap k D (D.weylElement α (PowerSeries k) 1 * u'' *
          (D.weylElement α (PowerSeries k) 1)⁻¹) := by
      rw [← hr_map, ← map_inv, ← map_mul, ← map_mul]
    rw [hmap]
    exact (mem_chevalleyIwahori_iff_exists_neg_torus_pos k D _).mpr
      ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, _,
        (mem_integralPosPoints_iff k D _).mpr ⟨_, hpos, rfl⟩, by simp⟩
  have hr_t₀ : r * t₀ * r⁻¹ ∈ chevalleyIwahori k D := by
    have htW : t₀ ∈ D.weylSubgroup (LaurentSeries k) :=
      (chevalleyIwahori_inf_weylSubgroup k D ▸ ht₀).2
    have hker := (affineWeylProj k D).normal_ker.conj_mem _
      ((mem_ker_affineWeylProj_iff k D ⟨t₀, htW⟩).mpr ht₀) (affineSimpleRep k D (some i))
    have hmem : (affineSimpleRep k D (some i) : D.points (LaurentSeries k)) * t₀ *
        (affineSimpleRep k D (some i) : D.points (LaurentSeries k))⁻¹ ∈ integralTorus k D :=
      (mem_ker_affineWeylProj_iff k D _).mp hker
    rw [hr_rep] at hmem
    exact (chevalleyIwahori_inf_weylSubgroup k D ▸ hmem).1
  have hr_uNeg_all : ∀ u ∈ strictNegIwahori k D, r * u * r⁻¹ ∈ chevalleyIwahori k D := by
    intro u hu
    rw [strictNegIwahori_def] at hu
    induction hu using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨γ, a, _, ha0, rfl⟩ := hx
      rw [D.weylElement_conj_rootSubgroupPoints, rootSubgroupPoints_mem_chevalleyIwahori_iff]
      rcases (exists_ofPowerSeries_const_zero_iff k).mp ⟨a, ha0, rfl⟩ with h0 | h1
      · exact Or.inl (by simp [h0])
      · by_cases ha_zero : HahnSeries.ofPowerSeries ℤ k a = 0
        · exact Or.inl (by simp [ha_zero])
        · right
          rw [isPosAffineRootVal_iff]
          have hord : (((t.chevalleyWeylSign ht α γ : ℤ) : LaurentSeries k) *
              HahnSeries.ofPowerSeries ℤ k a).order =
              (HahnSeries.ofPowerSeries ℤ k a).order := by
            have hε0 : ((t.chevalleyWeylSign ht α γ : ℤ) : LaurentSeries k) ≠ 0 := by
              rcases Int.units_eq_one_or (t.chevalleyWeylSign ht α γ) with h | h <;> simp [h]
            rw [HahnSeries.order_mul hε0 ha_zero, laurent_order_intCast_unit k, zero_add]
          rw [hord]
          by_cases hδ : (t.rationalBase ht).IsPos
              ((t.simplyConnectedRootDatum ht).reflectionPerm α γ)
          · exact Or.inl ⟨(mem_posRoots _ _ _).mpr hδ, by omega⟩
          · exact Or.inr ⟨(mem_negRoots _ _ _).mpr hδ, h1⟩
    | one => simp
    | mul x y _ _ ihx ihy =>
      have : r * (x * y) * r⁻¹ = (r * x * r⁻¹) * (r * y * r⁻¹) := by group
      rw [this]; exact Subgroup.mul_mem _ ihx ihy
    | inv x _ ihx =>
      have : r * x⁻¹ * r⁻¹ = (r * x * r⁻¹)⁻¹ := by group
      rw [this]; exact Subgroup.inv_mem _ ihx
  have hr_uNeg : r * uNeg * r⁻¹ ∈ chevalleyIwahori k D := hr_uNeg_all uNeg huNeg
  let bLeft := (r * uNeg * r⁻¹) * (r * t₀ * r⁻¹) * (r * powerSeriesPointsMap k D u'' * r⁻¹)
  have hbLeft : bLeft ∈ chevalleyIwahori k D :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ hr_uNeg hr_t₀) hr_u''
  let cK : LaurentSeries k := HahnSeries.ofPowerSeries ℤ k c
  have hsplit : r * (uNeg * t₀ * powerSeriesPointsMap k D uP) * w.1 =
      bLeft * (r * D.rootSubgroupPoints α (LaurentSeries k) (ofAdd cK) * w.1) := by
    rw [huP_swap, map_mul, powerSeriesPointsMap_rootSubgroupPoints]
    dsimp only [bLeft, cK]; group
  by_cases hc0 : PowerSeries.constantCoeff c = 0
  · have hr_x : r * D.rootSubgroupPoints α (LaurentSeries k) (ofAdd cK) * r⁻¹ ∈
        chevalleyIwahori k D := by
      rw [D.weylElement_conj_rootSubgroupPoints, rootSubgroupPoints_mem_chevalleyIwahori_iff]
      rcases (exists_ofPowerSeries_const_zero_iff k).mp ⟨c, hc0, rfl⟩ with h0 | h1
      · exact Or.inl (by dsimp only [cK]; rw [h0, mul_zero])
      · by_cases hcz : cK = 0
        · exact Or.inl (by rw [hcz, mul_zero])
        · right
          rw [isPosAffineRootVal_iff]
          have hε0 : ((t.chevalleyWeylSign ht α α : ℤ) : LaurentSeries k) ≠ 0 := by
            rcases Int.units_eq_one_or (t.chevalleyWeylSign ht α α) with h | h <;> simp [h]
          rw [HahnSeries.order_mul hε0 hcz, laurent_order_intCast_unit k, zero_add]
          exact Or.inr ⟨by
            rw [← DynkinType.reflectionPerm_rationalRootSystem, mem_negRoots]
            exact (TauCeti.isPos_reflectionPerm_self_iff_mem_negRoots _ _ _).not.mpr
              (by rw [mem_negRoots]; exact not_not.mpr (RootPairing.Base.isPos_of_mem_support
                (DynkinType.simpleIndex_mem_support i))), h1⟩
    refine ⟨bLeft * (r * D.rootSubgroupPoints α (LaurentSeries k) (ofAdd cK) * r⁻¹),
      Subgroup.mul_mem _ hbLeft hr_x, 1, Subgroup.one_mem _, Or.inl ?_⟩
    rw [hr_rep, hsplit]; group
  · have hc_unit : IsUnit c := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hc0)
    let uO : (PowerSeries k)ˣ := hc_unit.unit
    let uK : (LaurentSeries k)ˣ :=
      Units.map (HahnSeries.ofPowerSeries ℤ k).toMonoidHom uO
    have huK_val : (uK : LaurentSeries k) = cK := by
      simp [uK, uO, cK]
    have huK_ord : (uK : LaurentSeries k).order = 0 := order_ofPowerSeries_unit k uO
    obtain ⟨γ', v, hconj_w, hord_w⟩ := weylSubgroup_conj_rootSubgroupPoints_order k D w⁻¹ α
    have hval_ne : (t.rationalRootSystem ht).root' α (affineWeylProj k D w x₀) ≠ 0 := by
      simpa using (t.rationalRootSystem ht).root'_apply_ne_intCast_of_mem_extendedAffineWeylGroup
        (range_affineWeylProj_le_extendedAffineWeylGroup k D ⟨w, rfl⟩)
        (RootPairing.root'_ne_intCast_of_mem_fundamentalAlcove hx₀) α 0
    have hord_x₀ : (t.rationalRootSystem ht).root' γ' x₀ + ((v : LaurentSeries k).order : ℚ) =
        (t.rationalRootSystem ht).root' α (affineWeylProj k D w x₀) := by
      have h1 := hord_w (affineWeylProj k D w x₀)
      rw [map_inv, AffineEquiv.inv_def, AffineEquiv.symm_apply_apply] at h1
      exact h1
    rcases lt_or_gt_of_ne hval_ne with hneg | hpos
    · have huinv_ord : ((-(uK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k)).order = 0 := by
        rw [HahnSeries.order_neg]
        have h0 : ((uK : LaurentSeries k) * ((uK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k)).order =
            0 := by
          rw [Units.mul_inv, HahnSeries.order_one]
        rw [HahnSeries.order_mul (Units.ne_zero uK) (Units.ne_zero uK⁻¹), huK_ord, zero_add] at h0
        exact h0
      have hx_left : D.rootSubgroupPoints α (LaurentSeries k)
          (ofAdd (-((uK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) ∈ chevalleyIwahori k D :=
        rootSubgroupPoints_mem_chevalleyIwahori_of_pos k D
          ⟨x₀, hx₀, Or.inr (by
            rw [huinv_ord, Int.cast_zero, add_zero]
            exact ((RootPairing.mem_fundamentalAlcove_iff_forall_isPos).mp hx₀ α
              (RootPairing.Base.isPos_of_mem_support (DynkinType.simpleIndex_mem_support i))).1)⟩
      have hh_left : D.simpleCorootPoints i (LaurentSeries k) (-uK⁻¹) ∈ chevalleyIwahori k D :=
        (chevalleyIwahori_inf_weylSubgroup k D ▸
          simpleCorootPoints_mem_integralTorus_of_order_zero k D i (-uK⁻¹) huinv_ord).1
      have hr_right : w.1⁻¹ * (r * D.rootSubgroupPoints α (LaurentSeries k)
          (ofAdd (-((uK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) * r⁻¹) *
          w.1 ∈ chevalleyIwahori k D := by
        obtain ⟨δ', v', hconj_rw, hord_rw⟩ :=
          weylSubgroup_conj_rootSubgroupPoints_order k D (w⁻¹ * affineSimpleRep k D (some i)) α
        have hrew_r : w.1⁻¹ * (r * D.rootSubgroupPoints α (LaurentSeries k)
              (ofAdd (-((uK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) * r⁻¹) * w.1 =
            ((w⁻¹ * affineSimpleRep k D (some i) : D.weylSubgroup (LaurentSeries k)) :
                D.points (LaurentSeries k)) *
              D.rootSubgroupPoints α (LaurentSeries k)
                (ofAdd (-((uK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
              ((w⁻¹ * affineSimpleRep k D (some i) : D.weylSubgroup (LaurentSeries k)) :
                D.points (LaurentSeries k))⁻¹ := by
          simp only [Subgroup.coe_mul, InvMemClass.coe_inv, hr_rep, mul_inv_rev, inv_inv, mul_assoc]
        rw [hrew_r, hconj_rw]
        refine rootSubgroupPoints_mem_chevalleyIwahori_of_pos k D ⟨x₀, hx₀, Or.inr ?_⟩
        have hord_eval := hord_rw
          ((affineWeylProj k D (affineSimpleRep k D (some i)))⁻¹ (affineWeylProj k D w x₀))
        rw [map_mul, map_inv, AffineEquiv.coe_mul, Function.comp_apply,
          AffineEquiv.inv_def, AffineEquiv.inv_def, AffineEquiv.apply_symm_apply,
          AffineEquiv.symm_apply_apply] at hord_eval
        rw [HahnSeries.order_mul (Units.ne_zero v') (neg_ne_zero.mpr (Units.ne_zero uK⁻¹)),
          huinv_ord, add_zero, hord_eval, affineWeylProj_affineSimpleRep, ← AffineEquiv.inv_def,
          affineNodeEquiv_some, RootPairing.Base.inv_affineWallReflection,
          RootPairing.Base.affineWallReflection_some, LinearEquiv.coe_toAffineEquiv,
          RootPairing.root'_coreflection, RootPairing.root'_reflectionPerm_self,
          LinearMap.neg_apply]
        linarith
      have hid := D.weylElement_mul_rootSubgroup_mul_weylElement i (LaurentSeries k) uK
      dsimp only at hid
      refine ⟨bLeft * (D.rootSubgroupPoints α (LaurentSeries k)
            (ofAdd (-((uK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
          D.simpleCorootPoints i (LaurentSeries k) (-uK⁻¹)),
        Subgroup.mul_mem _ hbLeft (Subgroup.mul_mem _ hx_left hh_left),
        w.1⁻¹ * (r * D.rootSubgroupPoints α (LaurentSeries k)
            (ofAdd (-((uK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) * r⁻¹) * w.1,
        hr_right, Or.inr ?_⟩
      rw [hr_rep, hsplit, ← huK_val]
      have hmid : r * D.rootSubgroupPoints α (LaurentSeries k) (ofAdd (uK : LaurentSeries k)) =
          (D.rootSubgroupPoints α (LaurentSeries k)
              (ofAdd (-((uK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
            D.simpleCorootPoints i (LaurentSeries k) (-uK⁻¹)) *
          (r * D.rootSubgroupPoints α (LaurentSeries k)
              (ofAdd (-((uK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) * r⁻¹) := by
        calc r * D.rootSubgroupPoints α (LaurentSeries k) (ofAdd (uK : LaurentSeries k))
            = (r * D.rootSubgroupPoints α (LaurentSeries k) (ofAdd (uK : LaurentSeries k)) * r) *
                r⁻¹ := by group
          _ = (D.rootSubgroupPoints α (LaurentSeries k)
                  (ofAdd (-((uK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
                D.simpleCorootPoints i (LaurentSeries k) (-uK⁻¹) * r *
                D.rootSubgroupPoints α (LaurentSeries k)
                  (ofAdd (-((uK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k)))) * r⁻¹ := by rw [hid]
          _ = _ := by group
      rw [hmid]; group
    · have hw_x : w.1⁻¹ * D.rootSubgroupPoints α (LaurentSeries k) (ofAdd cK) * w.1 ∈
          chevalleyIwahori k D := by
        have hrew : w.1⁻¹ * D.rootSubgroupPoints α (LaurentSeries k) (ofAdd cK) * w.1 =
            ((w⁻¹ : D.weylSubgroup (LaurentSeries k)) : D.points (LaurentSeries k)) *
              D.rootSubgroupPoints α (LaurentSeries k) (ofAdd cK) *
              ((w⁻¹ : D.weylSubgroup (LaurentSeries k)) : D.points (LaurentSeries k))⁻¹ := by simp
        rw [hrew, hconj_w]
        refine rootSubgroupPoints_mem_chevalleyIwahori_of_pos k D ⟨x₀, hx₀, Or.inr ?_⟩
        rw [← huK_val, HahnSeries.order_mul (Units.ne_zero v) (Units.ne_zero uK), huK_ord,
          add_zero, hord_x₀]
        exact hpos
      refine ⟨bLeft, hbLeft, w.1⁻¹ * D.rootSubgroupPoints α (LaurentSeries k) (ofAdd cK) * w.1,
        hw_x, Or.inl ?_⟩
      rw [hr_rep, hsplit]; group

private theorem strictNegIwahori_split_lowestRoot (D : t.ChevalleyDatum ht)
    {uNeg : D.points (LaurentSeries k)} (huNeg : uNeg ∈ strictNegIwahori k D) :
    let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
    let mθ := (t.simplyConnectedRootDatum ht).reflectionPerm (t.rationalBase ht).highestRoot
      (t.rationalBase ht).highestRoot
    ∃ u' ∈ Subgroup.closure
        {g : D.points (LaurentSeries k) |
          ∃ (γ : Fin t.numRoots) (a : PowerSeries k),
            γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) ∧
            γ ≠ mθ ∧ PowerSeries.constantCoeff a = 0 ∧
            g = D.rootSubgroupPoints γ (LaurentSeries k) (ofAdd (HahnSeries.ofPowerSeries ℤ k a))},
      ∃ c : PowerSeries k, PowerSeries.constantCoeff c = 0 ∧
        uNeg = u' * D.rootSubgroupPoints mθ (LaurentSeries k)
          (ofAdd (HahnSeries.ofPowerSeries ℤ k c)) := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  let mθ := (t.simplyConnectedRootDatum ht).reflectionPerm (t.rationalBase ht).highestRoot
    (t.rationalBase ht).highestRoot
  have hcomm_all : ∀ (c : PowerSeries k) (u : D.points (LaurentSeries k)),
      u ∈ Subgroup.closure
        {g : D.points (LaurentSeries k) |
          ∃ (γ : Fin t.numRoots) (a : PowerSeries k),
            γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) ∧
            γ ≠ mθ ∧ PowerSeries.constantCoeff a = 0 ∧
            g = D.rootSubgroupPoints γ (LaurentSeries k)
              (ofAdd (HahnSeries.ofPowerSeries ℤ k a))} →
      Commute (D.rootSubgroupPoints mθ (LaurentSeries k)
        (ofAdd (HahnSeries.ofPowerSeries ℤ k c))) u := by
    intro c u hu
    induction hu using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨γ, a, hγ, _, _, rfl⟩ := hz
      exact lowestRoot_commute_negRoot D (LaurentSeries k) hγ _ _
    | one => exact Commute.one_right _
    | mul a b _ _ iha ihb => exact iha.mul_right ihb
    | inv a _ iha => exact iha.inv_right
  rw [strictNegIwahori_def] at huNeg
  induction huNeg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨γ, a, hγ, ha0, rfl⟩ := hx
    by_cases hγm : γ = mθ
    · subst hγm
      exact ⟨1, Subgroup.one_mem _, a, ha0, by dsimp only [mθ]; simp⟩
    · exact ⟨_, Subgroup.subset_closure ⟨γ, a, hγ, hγm, ha0, rfl⟩, 0, map_zero _, by simp⟩
  | one => exact ⟨1, Subgroup.one_mem _, 0, map_zero _, by simp⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨ux, hux, cx, hcx, rfl⟩ := ihx
    obtain ⟨uy, huy, cy, hcy, rfl⟩ := ihy
    have hcomm := hcomm_all cx uy huy
    refine ⟨ux * uy, Subgroup.mul_mem _ hux huy, cx + cy, by simp [hcx, hcy], ?_⟩
    rw [map_add, ofAdd_add, map_mul]
    calc ux * D.rootSubgroupPoints mθ (LaurentSeries k)
            (ofAdd (HahnSeries.ofPowerSeries ℤ k cx)) *
          (uy * D.rootSubgroupPoints mθ (LaurentSeries k)
            (ofAdd (HahnSeries.ofPowerSeries ℤ k cy)))
        = ux * (D.rootSubgroupPoints mθ (LaurentSeries k)
              (ofAdd (HahnSeries.ofPowerSeries ℤ k cx)) * uy) *
            D.rootSubgroupPoints mθ (LaurentSeries k)
              (ofAdd (HahnSeries.ofPowerSeries ℤ k cy)) := by group
      _ = ux * (uy * D.rootSubgroupPoints mθ (LaurentSeries k)
              (ofAdd (HahnSeries.ofPowerSeries ℤ k cx))) *
            D.rootSubgroupPoints mθ (LaurentSeries k)
              (ofAdd (HahnSeries.ofPowerSeries ℤ k cy)) := by
          rw [hcomm.eq]
      _ = _ := by dsimp only [mθ]; group
  | inv x _ ihx =>
    obtain ⟨ux, hux, cx, hcx, rfl⟩ := ihx
    have hcomm := hcomm_all cx ux hux
    refine ⟨ux⁻¹, Subgroup.inv_mem _ hux, -cx, by simp [hcx], ?_⟩
    rw [map_neg, ofAdd_neg, map_inv, mul_inv_rev]
    exact hcomm.inv_left.inv_right.eq

private theorem affineSimpleRep_none_conj_root_mem (D : t.ChevalleyDatum ht)
    (γ : Fin t.numRoots) (a : LaurentSeries k)
    (hγa :
      let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
      let mθ := (t.simplyConnectedRootDatum ht).reflectionPerm (t.rationalBase ht).highestRoot
        (t.rationalBase ht).highestRoot
      (γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) ∧ (a = 0 ∨ 0 ≤ a.order)) ∨
      (γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) ∧ γ ≠ mθ ∧
        (a = 0 ∨ 1 ≤ a.order))) :
    (affineSimpleRep k D none : D.points (LaurentSeries k)) *
      D.rootSubgroupPoints γ (LaurentSeries k) (ofAdd a) *
      (affineSimpleRep k D none : D.points (LaurentSeries k))⁻¹ ∈ chevalleyIwahori k D := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  let θ := (t.rationalBase ht).highestRoot
  let mθ := (t.simplyConnectedRootDatum ht).reflectionPerm θ θ
  obtain ⟨x₀, hx₀⟩ := RootPairing.fundamentalAlcove_nonempty (t.rationalBase ht)
  obtain ⟨γ', u, hconj, hord⟩ :=
    weylSubgroup_conj_rootSubgroupPoints_order k D (affineSimpleRep k D none) γ
  rw [hconj]
  by_cases ha0 : a = 0
  · rw [ha0, mul_zero, ofAdd_zero, map_one]; exact Subgroup.one_mem _
  · refine rootSubgroupPoints_mem_chevalleyIwahori_of_pos k D ⟨x₀, hx₀, Or.inr ?_⟩
    have hstep := hord ((t.rationalRootSystem ht).affineCoreflection θ 1 x₀)
    rw [affineWeylProj_affineSimpleRep, affineNodeEquiv_none,
      RootPairing.Base.affineWallReflection_none,
      RootPairing.affineCoreflection_affineCoreflection,
      show (1 : ℚ) = ((1 : ℤ) : ℚ) by norm_num,
      RootPairing.root'_affineCoreflection_intCast, mul_one] at hstep
    rw [HahnSeries.order_mul (Units.ne_zero u) ha0, Int.cast_add, ← add_assoc, hstep]
    have hlo := RootPairing.neg_one_lt_root'_of_mem_fundamentalAlcove hx₀
      ((t.rationalRootSystem ht).reflectionPerm θ γ)
    rcases hγa with ⟨hγpos, hord_a⟩ | ⟨hγneg, hγne, hord_a⟩
    · have ha_nn : (0 : ℚ) ≤ (a.order : ℚ) := by exact_mod_cast hord_a.resolve_left ha0
      by_cases hγθ : γ = θ
      · subst hγθ
        rw [RootPairing.pairingIn_same, Int.cast_ofNat]
        linarith
      · rcases (t.rationalBase ht).pairingIn_highestRoot_right_eq_zero_or_eq_one
            ((mem_posRoots _ _ _).mp hγpos) hγθ with hp0 | hp1
        · rw [hp0, Int.cast_zero, add_zero]
          have hfix : (t.rationalRootSystem ht).reflectionPerm θ γ = γ := by
            apply (t.rationalRootSystem ht).root.injective
            rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root,
              ← (t.rationalRootSystem ht).algebraMap_pairingIn ℤ, hp0, map_zero, zero_smul,
              sub_zero]
          rw [hfix]
          have h0 := ((RootPairing.mem_fundamentalAlcove_iff_forall_isPos).mp hx₀ γ
            ((mem_posRoots _ _ _).mp hγpos)).1
          linarith
        · rw [hp1, Int.cast_one]
          linarith
    · have ha_one : (1 : ℚ) ≤ (a.order : ℚ) := by exact_mod_cast hord_a.resolve_left ha0
      have hne1 : (t.rationalRootSystem ht).root γ ≠ (t.rationalRootSystem ht).root θ := fun h =>
        (mem_negRoots _ _ _).mp hγneg
          (((t.rationalRootSystem ht).root.injective h) ▸ (t.rationalBase ht).isPos_highestRoot)
      have hne2 : (t.rationalRootSystem ht).root γ ≠ -(t.rationalRootSystem ht).root θ := by
        intro h
        apply hγne
        apply (t.rationalRootSystem ht).root.injective
        rw [← DynkinType.reflectionPerm_rationalRootSystem, RootPairing.root_reflectionPerm,
          RootPairing.reflection_apply_self]
        exact h
      have hpm := (t.rationalBase ht).pairingIn_highestRoot_right_mem hne1 hne2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpm
      rcases hpm with hpm1 | hpm0 | hpp1
      · rw [hpm1, Int.cast_neg, Int.cast_one]
        have hpos_refl : (t.rationalBase ht).IsPos
            ((t.rationalRootSystem ht).reflectionPerm θ γ) := by
          rw [RootPairing.Base.isPos_iff, (t.rationalBase ht).height_reflectionPerm, hpm1]
          have hgt := (t.rationalBase ht).neg_height_highestRoot_lt_height (j := γ) (by
            rw [DynkinType.reflectionPerm_rationalRootSystem]; exact hγne)
          dsimp only [θ] at *
          omega
        have h0 := ((RootPairing.mem_fundamentalAlcove_iff_forall_isPos).mp hx₀ _ hpos_refl).1
        linarith
      · rw [hpm0, Int.cast_zero, add_zero]
        linarith
      · rw [hpp1, Int.cast_one]
        linarith

private theorem affineSimpleRep_none_rankOne_identity (D : t.ChevalleyDatum ht)
    {cK : LaurentSeries k} (hc_ne : cK ≠ 0) (hc_eq1 : cK.order = 1) :
    let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
    let mθ := (t.simplyConnectedRootDatum ht).reflectionPerm (t.rationalBase ht).highestRoot
      (t.rationalBase ht).highestRoot
    let r : D.points (LaurentSeries k) := affineSimpleRep k D none
    ∃ (a₁ : LaurentSeries k) (hT : D.points (LaurentSeries k)),
      a₁ ≠ 0 ∧ a₁.order = 1 ∧ hT ∈ chevalleyIwahori k D ∧
      r * D.rootSubgroupPoints mθ (LaurentSeries k) (ofAdd cK) =
        D.rootSubgroupPoints mθ (LaurentSeries k) (ofAdd a₁) * hT *
          (r * D.rootSubgroupPoints mθ (LaurentSeries k) (ofAdd a₁) * r⁻¹) := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  let θ := (t.rationalBase ht).highestRoot
  let mθ := (t.simplyConnectedRootDatum ht).reflectionPerm θ θ
  let r : D.points (LaurentSeries k) := affineSimpleRep k D none
  set l₀ := highestRootWeylWord t ht
  set i₀ := highestRootSimpleIndex t ht
  have hθ_spec := highestRootWeylWord_spec t ht
  let α₀ := t.simpleIndex ht i₀
  let mα₀ := (t.simplyConnectedRootDatum ht).reflectionPerm α₀ α₀
  let m₀ := weylWordElem D (LaurentSeries k) l₀
  let n₀ := D.weylElement α₀ (LaurentSeries k) 1
  let h₀ := D.simpleCorootPoints i₀ (LaurentSeries k)
  let x₀_grp := D.rootSubgroupPoints α₀ (LaurentSeries k)
  let y₀_grp : Multiplicative (LaurentSeries k) →* D.points (LaurentSeries k) :=
    (MulAut.conj n₀).toMonoidHom.comp x₀_grp
  have hy₀_eq : ∀ a : LaurentSeries k, y₀_grp (ofAdd a) =
      D.rootSubgroupPoints mα₀ (LaurentSeries k)
        (ofAdd (((t.chevalleyWeylSign ht α₀ α₀ : ℤ) : LaurentSeries k) * a)) := fun a =>
    D.weylElement_conj_rootSubgroupPoints i₀ α₀ (LaurentSeries k) a
  have hm₀_mα₀ : (t.simplyConnectedRootDatum ht).weylGroupToPerm
      (t.geckWeylWordProd ht l₀) mα₀ = mθ := by
    apply (t.rationalRootSystem ht).root.injective
    have hlin : ∀ (l' : List (Fin t.rank)) (β : Fin t.numRoots),
        (t.rationalRootSystem ht).root
          ((t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht l')
            ((t.simplyConnectedRootDatum ht).reflectionPerm β β)) =
        -(t.rationalRootSystem ht).root
          ((t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht l') β) := by
      intro l'
      induction l' with
      | nil =>
        intro β
        rw [geckWeylWordProd_nil, map_one, Equiv.Perm.one_apply, Equiv.Perm.one_apply,
          ← DynkinType.reflectionPerm_rationalRootSystem, RootPairing.root_reflectionPerm,
          RootPairing.reflection_apply_self]
      | cons j tl ih =>
        intro β
        rw [geckWeylWordProd_cons, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          RootPairing.weylGroupToPerm_ofIdx_apply, RootPairing.weylGroupToPerm_ofIdx_apply,
          ← congrFun (DynkinType.reflectionPerm_rationalRootSystem t ht) (t.simpleIndex ht j),
          RootPairing.root_reflectionPerm, RootPairing.root_reflectionPerm, ih, map_neg]
    rw [hlin l₀ α₀, hθ_spec]
    dsimp only [mθ]
    rw [← DynkinType.reflectionPerm_rationalRootSystem, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_self]
  have hm₀_conj : ∃ ε : ℤˣ, ∀ a : LaurentSeries k,
      m₀ * y₀_grp (ofAdd a) * m₀⁻¹ =
        D.rootSubgroupPoints mθ (LaurentSeries k) (ofAdd (((ε : ℤ) : LaurentSeries k) * a)) := by
    obtain ⟨ε₁, hε₁⟩ := weylWordElem_conj_rootSubgroupPoints D (LaurentSeries k) l₀ mα₀
    refine ⟨ε₁ * t.chevalleyWeylSign ht α₀ α₀, fun a => ?_⟩
    rw [hy₀_eq a, hε₁, hm₀_mα₀]
    simp [← mul_assoc, ← Int.cast_mul]
  obtain ⟨ε, hε⟩ := hm₀_conj
  let uε : (LaurentSeries k)ˣ := Units.map (Int.castRingHom (LaurentSeries k)).toMonoidHom ε
  let uK : (LaurentSeries k)ˣ := uε⁻¹ * Units.mk0 cK hc_ne
  let tU : (LaurentSeries k)ˣ := laurentUniformizer k
  let vK : (LaurentSeries k)ˣ := tU⁻¹ ^ 2 * uK
  let nInner : D.points (LaurentSeries k) := n₀ * h₀ tU
  have hr_eq : r = m₀ * nInner * m₀⁻¹ := affineSimpleRep_none k D
  have hconj_h₀ : ∀ (s : (LaurentSeries k)ˣ) (a : LaurentSeries k),
      h₀ s * y₀_grp (ofAdd a) * (h₀ s)⁻¹ =
        y₀_grp (ofAdd (((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k) ^ 2 * a)) := by
    intro s a
    have hn_h : n₀⁻¹ * h₀ s * n₀ = h₀ s⁻¹ := by
      have h1 := D.weylElement_mul_simpleCorootPoints i₀ (LaurentSeries k) s⁻¹
      have h2 : h₀ s * n₀ = n₀ * h₀ s⁻¹ := by simpa [n₀, h₀, inv_inv] using h1.symm
      calc n₀⁻¹ * h₀ s * n₀ = n₀⁻¹ * (h₀ s * n₀) := by group
        _ = n₀⁻¹ * (n₀ * h₀ s⁻¹) := by rw [h2]
        _ = h₀ s⁻¹ := by group
    have hstep : h₀ s * (n₀ * x₀_grp (ofAdd a) * n₀⁻¹) * (h₀ s)⁻¹ =
        n₀ * ((n₀⁻¹ * h₀ s * n₀) * x₀_grp (ofAdd a) * (n₀⁻¹ * h₀ s * n₀)⁻¹) * n₀⁻¹ := by group
    change h₀ s * (n₀ * x₀_grp (ofAdd a) * n₀⁻¹) * (h₀ s)⁻¹ = _
    rw [hstep, hn_h, D.simpleCorootPoints_conj_rootSubgroup]
    rfl
  have hy_exch : n₀ * y₀_grp (ofAdd (vK : LaurentSeries k)) * n₀ =
      y₀_grp (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) * h₀ (-vK) * n₀ *
        y₀_grp (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) := by
    have hid := D.weylElement_mul_rootSubgroup_mul_weylElement i₀ (LaurentSeries k) vK
    have hconj_id := congrArg (fun z => n₀ * z * n₀⁻¹) hid
    have hL : n₀ * (n₀ * x₀_grp (ofAdd (vK : LaurentSeries k)) * n₀) * n₀⁻¹ =
        n₀ * y₀_grp (ofAdd (vK : LaurentSeries k)) * n₀ := by
      change _ = n₀ * (n₀ * x₀_grp (ofAdd (vK : LaurentSeries k)) * n₀⁻¹) * n₀; group
    have hnh : n₀ * h₀ (-vK⁻¹) * n₀⁻¹ = h₀ (-vK) := by
      have h1 := D.weylElement_mul_simpleCorootPoints i₀ (LaurentSeries k) (-vK⁻¹)
      have hinv : (-vK⁻¹ : (LaurentSeries k)ˣ)⁻¹ = -vK := by
        apply Units.ext; simp
      rw [show n₀ * h₀ (-vK⁻¹) * n₀⁻¹ = (h₀ (-vK⁻¹)⁻¹ * n₀) * n₀⁻¹ by rw [h1], hinv]
      group
    have hR : n₀ * (x₀_grp (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
          h₀ (-vK⁻¹) * n₀ *
          x₀_grp (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k)))) * n₀⁻¹ =
        y₀_grp (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) * h₀ (-vK) * n₀ *
          y₀_grp (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) := by
      change _ = (n₀ * x₀_grp (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
          n₀⁻¹) * h₀ (-vK) * n₀ *
        (n₀ * x₀_grp (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) * n₀⁻¹)
      rw [← hnh]; group
    rw [hL, hR] at hconj_id
    exact hconj_id
  have hinner_id : nInner * y₀_grp (ofAdd (uK : LaurentSeries k)) =
      y₀_grp (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) * h₀ (-vK * tU) *
        (nInner * y₀_grp (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
          nInner⁻¹) := by
    have hmove1 : h₀ tU * y₀_grp (ofAdd (uK : LaurentSeries k)) =
        y₀_grp (ofAdd (vK : LaurentSeries k)) * h₀ tU := by
      have h1 := hconj_h₀ tU (uK : LaurentSeries k)
      have hv : ((tU⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k) ^ 2 * (uK : LaurentSeries k) =
          (vK : LaurentSeries k) := by
        dsimp only [vK]; simp
      rw [hv] at h1
      exact mul_inv_eq_iff_eq_mul.mp h1
    have hmove2 : n₀ * y₀_grp (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
          n₀⁻¹ * h₀ tU =
        h₀ tU * (nInner * y₀_grp (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
          nInner⁻¹) := by
      have hn_tU : h₀ tU⁻¹ * n₀ = n₀ * h₀ tU :=
        (D.weylElement_mul_simpleCorootPoints i₀ (LaurentSeries k) tU).symm
      have hconj_t : (h₀ tU)⁻¹ *
            (n₀ * y₀_grp (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) * n₀⁻¹) *
            h₀ tU =
          nInner * y₀_grp (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
            nInner⁻¹ := by
        dsimp only [nInner]
        rw [← map_inv, show h₀ tU⁻¹ * (n₀ * y₀_grp
              (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) * n₀⁻¹) * h₀ tU =
            (h₀ tU⁻¹ * n₀) * y₀_grp (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
              (n₀⁻¹ * h₀ tU) by group, hn_tU]
        have hinv_t : n₀⁻¹ * h₀ tU = (h₀ tU)⁻¹ * n₀⁻¹ := by
          rw [← map_inv]
          calc n₀⁻¹ * h₀ tU = n₀⁻¹ * (h₀ tU * n₀) * n₀⁻¹ := by group
            _ = n₀⁻¹ * (n₀ * h₀ tU⁻¹) * n₀⁻¹ := by
                rw [show h₀ tU * n₀ = n₀ * h₀ tU⁻¹ by
                  simpa [n₀, h₀, inv_inv] using
                    (D.weylElement_mul_simpleCorootPoints i₀ (LaurentSeries k) tU⁻¹).symm]
            _ = h₀ tU⁻¹ * n₀⁻¹ := by group
        rw [hinv_t]; group
      calc n₀ * y₀_grp (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) * n₀⁻¹ * h₀ tU
          = h₀ tU * ((h₀ tU)⁻¹ * (n₀ * y₀_grp
                (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) * n₀⁻¹) *
              h₀ tU) := by group
        _ = h₀ tU * (nInner * y₀_grp
                (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) * nInner⁻¹) := by
            rw [hconj_t]
    calc nInner * y₀_grp (ofAdd (uK : LaurentSeries k))
        = n₀ * (h₀ tU * y₀_grp (ofAdd (uK : LaurentSeries k))) := by dsimp only [nInner]; group
      _ = n₀ * y₀_grp (ofAdd (vK : LaurentSeries k)) * h₀ tU := by rw [hmove1]; group
      _ = (n₀ * y₀_grp (ofAdd (vK : LaurentSeries k)) * n₀) * n₀⁻¹ * h₀ tU := by group
      _ = y₀_grp (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) * h₀ (-vK) *
            (n₀ * y₀_grp (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) * n₀⁻¹ *
              h₀ tU) := by
          rw [hy_exch]; group
      _ = y₀_grp (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
            (h₀ (-vK) * h₀ tU) *
            (nInner * y₀_grp (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
              nInner⁻¹) := by
          rw [hmove2]; group
      _ = _ := by rw [← map_mul]
  let a₁ : LaurentSeries k :=
    ((ε : ℤ) : LaurentSeries k) * (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))
  have hord_uK : (uK : LaurentSeries k).order = 1 := by
    dsimp only [uK, uε]
    rw [Units.val_mul, HahnSeries.order_mul (Units.ne_zero _) (Units.ne_zero _),
      Units.val_mk0, hc_eq1]
    have hεinv : ((Units.map (Int.castRingHom (LaurentSeries k)).toMonoidHom ε⁻¹ :
        (LaurentSeries k)ˣ) : LaurentSeries k).order = 0 := by
      simpa using laurent_order_intCast_unit k ε⁻¹
    rw [← map_inv, hεinv, zero_add]
  have hord_tU : (tU : LaurentSeries k).order = 1 := by
    simpa [tU, zpow_one] using order_laurentUniformizer_zpow k 1
  have hord_tUinv : ((tU⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k).order = -1 := by
    have h0 : ((tU : LaurentSeries k) * ((tU⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k)).order =
        0 := by
      rw [Units.mul_inv, HahnSeries.order_one]
    rw [HahnSeries.order_mul (Units.ne_zero tU) (Units.ne_zero tU⁻¹), hord_tU] at h0
    omega
  have hord_vK : (vK : LaurentSeries k).order = -1 := by
    dsimp only [vK]
    rw [Units.val_mul, HahnSeries.order_mul (Units.ne_zero _) (Units.ne_zero _),
      Units.val_pow_eq_pow_val, sq, HahnSeries.order_mul (Units.ne_zero _) (Units.ne_zero _),
      hord_tUinv, hord_uK]
    omega
  have hord_vKinv : ((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k).order = 1 := by
    have h0 : ((vK : LaurentSeries k) * ((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k)).order =
        0 := by
      rw [Units.mul_inv, HahnSeries.order_one]
    rw [HahnSeries.order_mul (Units.ne_zero vK) (Units.ne_zero vK⁻¹), hord_vK] at h0
    omega
  have ha₁_ne : a₁ ≠ 0 := by
    dsimp only [a₁]
    have hε0 : ((ε : ℤ) : LaurentSeries k) ≠ 0 := by
      rcases Int.units_eq_one_or ε with h | h <;> simp [h]
    exact mul_ne_zero hε0 (neg_ne_zero.mpr (Units.ne_zero vK⁻¹))
  have ha₁_ord : a₁.order = 1 := by
    dsimp only [a₁]
    have hε0 : ((ε : ℤ) : LaurentSeries k) ≠ 0 := by
      rcases Int.units_eq_one_or ε with h | h <;> simp [h]
    rw [HahnSeries.order_mul hε0 (neg_ne_zero.mpr (Units.ne_zero vK⁻¹)),
      laurent_order_intCast_unit k ε, HahnSeries.order_neg, hord_vKinv, zero_add]
  have hord_vt : (((-vK * tU : (LaurentSeries k)ˣ) : LaurentSeries k)).order = 0 := by
    rw [Units.val_mul, HahnSeries.order_mul (Units.ne_zero _) (Units.ne_zero _),
      Units.val_neg, HahnSeries.order_neg, hord_vK, hord_tU]
    omega
  have hh_I : m₀ * h₀ (-vK * tU) * m₀⁻¹ ∈ chevalleyIwahori k D := by
    have h0_int : h₀ (-vK * tU) ∈ integralTorus k D :=
      simpleCorootPoints_mem_integralTorus_of_order_zero k D i₀ (-vK * tU) hord_vt
    have h0_W : h₀ (-vK * tU) ∈ D.weylSubgroup (LaurentSeries k) :=
      (chevalleyIwahori_inf_weylSubgroup k D ▸ h0_int).2
    have hker := (affineWeylProj k D).normal_ker.conj_mem _
      ((mem_ker_affineWeylProj_iff k D ⟨h₀ (-vK * tU), h0_W⟩).mpr h0_int)
      ⟨m₀, weylWordElem_mem_weylSubgroup D (LaurentSeries k) l₀⟩
    exact (chevalleyIwahori_inf_weylSubgroup k D ▸
      (mem_ker_affineWeylProj_iff k D _).mp hker).1
  refine ⟨a₁, m₀ * h₀ (-vK * tU) * m₀⁻¹, ha₁_ne, ha₁_ord, hh_I, ?_⟩
  have h1 := congrArg (fun z => m₀ * z * m₀⁻¹) hinner_id
  have huK_c : ((ε : ℤ) : LaurentSeries k) * (uK : LaurentSeries k) = cK := by
    dsimp only [uK, uε]
    rw [Units.val_mul, Units.val_mk0, ← mul_assoc]
    have hε1 : ((ε : ℤ) : LaurentSeries k) *
        ((Units.map (Int.castRingHom (LaurentSeries k)).toMonoidHom ε)⁻¹ :
          (LaurentSeries k)ˣ) = 1 := by
      rw [← map_inv]; simp [← Int.cast_mul]
    rw [hε1, one_mul]
  have hL : m₀ * (nInner * y₀_grp (ofAdd (uK : LaurentSeries k))) * m₀⁻¹ =
      r * D.rootSubgroupPoints mθ (LaurentSeries k) (ofAdd cK) := by
    rw [← huK_c, ← hε (uK : LaurentSeries k), hr_eq]; group
  have hR : m₀ * (y₀_grp (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
        h₀ (-vK * tU) *
        (nInner * y₀_grp (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
          nInner⁻¹)) * m₀⁻¹ =
      D.rootSubgroupPoints mθ (LaurentSeries k) (ofAdd a₁) * (m₀ * h₀ (-vK * tU) * m₀⁻¹) *
        (r * D.rootSubgroupPoints mθ (LaurentSeries k) (ofAdd a₁) * r⁻¹) := by
    have ha₁_eq : m₀ * y₀_grp (ofAdd (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
          m₀⁻¹ =
        D.rootSubgroupPoints mθ (LaurentSeries k) (ofAdd a₁) :=
      hε (-((vK⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))
    rw [← ha₁_eq, hr_eq]; group
  rw [hL, hR] at h1
  exact h1

private theorem affine_none_rankOne_exchange (D : t.ChevalleyDatum ht)
    (w : D.weylSubgroup (LaurentSeries k)) {b : D.points (LaurentSeries k)}
    (hb : b ∈ chevalleyIwahori k D) :
    ∃ b₁ ∈ chevalleyIwahori k D, ∃ b₂ ∈ chevalleyIwahori k D,
      let r : D.points (LaurentSeries k) := affineSimpleRep k D none
      r * b * (w : D.points (LaurentSeries k)) = b₁ * (r * w) * b₂ ∨
      r * b * (w : D.points (LaurentSeries k)) = b₁ * w * b₂ := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  let θ := (t.rationalBase ht).highestRoot
  let mθ := (t.simplyConnectedRootDatum ht).reflectionPerm θ θ
  let r : D.points (LaurentSeries k) := affineSimpleRep k D none
  obtain ⟨x₀, hx₀⟩ := RootPairing.fundamentalAlcove_nonempty (t.rationalBase ht)
  obtain ⟨uPos, huPos, t₀, ht₀, uNeg, huNeg, rfl⟩ :=
    exists_pos_torus_neg_of_mem_chevalleyIwahori k D hb
  obtain ⟨u', hu', c, hc0, rfl⟩ := strictNegIwahori_split_lowestRoot k D huNeg
  have hr_uPos : r * uPos * r⁻¹ ∈ chevalleyIwahori k D := by
    obtain ⟨u, hu, rfl⟩ := (mem_integralPosPoints_iff k D uPos).mp huPos
    have hall : ∀ y ∈ D.positivePoints (PowerSeries k),
        r * powerSeriesPointsMap k D y * r⁻¹ ∈ chevalleyIwahori k D := by
      intro y hy
      rw [D.positivePoints_eq_closure] at hy
      induction hy using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨γ, hγ, a, rfl⟩ := hx
        rw [← ofAdd_toAdd a, powerSeriesPointsMap_rootSubgroupPoints]
        exact affineSimpleRep_none_conj_root_mem k D γ _
          (Or.inl ⟨hγ, (mem_ofPowerSeries_range_iff k).mp ⟨a.toAdd, rfl⟩⟩)
      | one => simp
      | mul x y _ _ ihx ihy =>
        rw [map_mul]
        have : r * (powerSeriesPointsMap k D x * powerSeriesPointsMap k D y) * r⁻¹ =
            (r * powerSeriesPointsMap k D x * r⁻¹) * (r * powerSeriesPointsMap k D y * r⁻¹) := by
          group
        rw [this]; exact Subgroup.mul_mem _ ihx ihy
      | inv x _ ihx =>
        rw [map_inv]
        have : r * (powerSeriesPointsMap k D x)⁻¹ * r⁻¹ =
            (r * powerSeriesPointsMap k D x * r⁻¹)⁻¹ := by group
        rw [this]; exact Subgroup.inv_mem _ ihx
    exact hall u hu
  have hr_t₀ : r * t₀ * r⁻¹ ∈ chevalleyIwahori k D := by
    have htW : t₀ ∈ D.weylSubgroup (LaurentSeries k) :=
      (chevalleyIwahori_inf_weylSubgroup k D ▸ ht₀).2
    have hker := (affineWeylProj k D).normal_ker.conj_mem _
      ((mem_ker_affineWeylProj_iff k D ⟨t₀, htW⟩).mpr ht₀) (affineSimpleRep k D none)
    exact (chevalleyIwahori_inf_weylSubgroup k D ▸
      (mem_ker_affineWeylProj_iff k D _).mp hker).1
  have hr_u' : r * u' * r⁻¹ ∈ chevalleyIwahori k D := by
    have hall : ∀ y ∈ Subgroup.closure
        {g : D.points (LaurentSeries k) |
          ∃ (γ : Fin t.numRoots) (a : PowerSeries k),
            γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) ∧
            γ ≠ mθ ∧ PowerSeries.constantCoeff a = 0 ∧
            g = D.rootSubgroupPoints γ (LaurentSeries k)
              (ofAdd (HahnSeries.ofPowerSeries ℤ k a))},
        r * y * r⁻¹ ∈ chevalleyIwahori k D := by
      intro y hy
      induction hy using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨γ, a, hγ, hγne, ha0, rfl⟩ := hx
        exact affineSimpleRep_none_conj_root_mem k D γ _
          (Or.inr ⟨hγ, hγne, (exists_ofPowerSeries_const_zero_iff k).mp ⟨a, ha0, rfl⟩⟩)
      | one => simp
      | mul x y _ _ ihx ihy =>
        have : r * (x * y) * r⁻¹ = (r * x * r⁻¹) * (r * y * r⁻¹) := by group
        rw [this]; exact Subgroup.mul_mem _ ihx ihy
      | inv x _ ihx =>
        have : r * x⁻¹ * r⁻¹ = (r * x * r⁻¹)⁻¹ := by group
        rw [this]; exact Subgroup.inv_mem _ ihx
    exact hall u' hu'
  let bLeft := (r * uPos * r⁻¹) * (r * t₀ * r⁻¹) * (r * u' * r⁻¹)
  have hbLeft : bLeft ∈ chevalleyIwahori k D :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ hr_uPos hr_t₀) hr_u'
  let cK : LaurentSeries k := HahnSeries.ofPowerSeries ℤ k c
  have hsplit : r * (uPos * t₀ * (u' * D.rootSubgroupPoints mθ (LaurentSeries k) (ofAdd cK))) *
        w.1 =
      bLeft * (r * D.rootSubgroupPoints mθ (LaurentSeries k) (ofAdd cK) * w.1) := by
    dsimp only [bLeft]; group
  have hc_ord_cases : cK = 0 ∨ 2 ≤ cK.order ∨ (cK ≠ 0 ∧ cK.order = 1) := by
    rcases (exists_ofPowerSeries_const_zero_iff k).mp ⟨c, hc0, rfl⟩ with h0 | h1
    · exact Or.inl h0
    · change 1 ≤ cK.order at h1
      by_cases hcz : cK = 0
      · exact Or.inl hcz
      · by_cases h2 : 2 ≤ cK.order
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨hcz, by omega⟩)
  rcases hc_ord_cases with hc_zero | hc_ge2 | ⟨hc_ne, hc_eq1⟩
  · refine ⟨bLeft, hbLeft, 1, Subgroup.one_mem _, Or.inl ?_⟩
    rw [hsplit, hc_zero, ofAdd_zero, map_one, mul_one, mul_one]
  · have hr_x : r * D.rootSubgroupPoints mθ (LaurentSeries k) (ofAdd cK) * r⁻¹ ∈
        chevalleyIwahori k D := by
      obtain ⟨γ', u, hconj, hord⟩ :=
        weylSubgroup_conj_rootSubgroupPoints_order k D (affineSimpleRep k D none) mθ
      rw [hconj]
      by_cases hcz : cK = 0
      · rw [hcz, mul_zero, ofAdd_zero, map_one]; exact Subgroup.one_mem _
      · refine rootSubgroupPoints_mem_chevalleyIwahori_of_pos k D ⟨x₀, hx₀, Or.inr ?_⟩
        have hstep := hord ((t.rationalRootSystem ht).affineCoreflection θ 1 x₀)
        rw [affineWeylProj_affineSimpleRep, affineNodeEquiv_none,
          RootPairing.Base.affineWallReflection_none,
          RootPairing.affineCoreflection_affineCoreflection] at hstep
        have hmθ_val : (t.rationalRootSystem ht).root' mθ
            ((t.rationalRootSystem ht).affineCoreflection θ 1 x₀) =
            (t.rationalRootSystem ht).root' θ x₀ - 2 := by
          dsimp only [mθ]
          rw [← DynkinType.reflectionPerm_rationalRootSystem, RootPairing.root'_reflectionPerm_self,
            LinearMap.neg_apply, RootPairing.root'_affineCoreflection_self]
          ring
        rw [HahnSeries.order_mul (Units.ne_zero u) hcz, Int.cast_add, ← add_assoc, hstep, hmθ_val]
        have h0 := ((RootPairing.mem_fundamentalAlcove_iff_forall_isPos).mp hx₀ θ
          (t.rationalBase ht).isPos_highestRoot).1
        have h2q : (2 : ℚ) ≤ (cK.order : ℚ) := by exact_mod_cast hc_ge2
        linarith
    refine ⟨bLeft * (r * D.rootSubgroupPoints mθ (LaurentSeries k) (ofAdd cK) * r⁻¹),
      Subgroup.mul_mem _ hbLeft hr_x, 1, Subgroup.one_mem _, Or.inl ?_⟩
    rw [hsplit]; dsimp only [r]; group
  · obtain ⟨γ', v, hconj_w, hord_w⟩ := weylSubgroup_conj_rootSubgroupPoints_order k D w⁻¹ mθ
    have hord_x₀ : (t.rationalRootSystem ht).root' γ' x₀ + ((v : LaurentSeries k).order : ℚ) =
        (t.rationalRootSystem ht).root' mθ (affineWeylProj k D w x₀) := by
      have h1 := hord_w (affineWeylProj k D w x₀)
      rw [map_inv, AffineEquiv.inv_def, AffineEquiv.symm_apply_apply] at h1
      exact h1
    have hval_ne : (t.rationalRootSystem ht).root' mθ (affineWeylProj k D w x₀) + 1 ≠ 0 := by
      have hne := (t.rationalRootSystem ht).root'_apply_ne_intCast_of_mem_extendedAffineWeylGroup
        (range_affineWeylProj_le_extendedAffineWeylGroup k D ⟨w, rfl⟩)
        (RootPairing.root'_ne_intCast_of_mem_fundamentalAlcove hx₀) mθ (-1)
      intro h0
      apply hne
      push_cast
      linarith
    rcases lt_or_gt_of_ne hval_ne with hneg | hpos
    · obtain ⟨a₁, hT, ha₁_ne, ha₁_ord, hh_I, hconj_m₀_id⟩ :=
        affineSimpleRep_none_rankOne_identity k D hc_ne hc_eq1
      have hx₁_I : D.rootSubgroupPoints mθ (LaurentSeries k) (ofAdd a₁) ∈ chevalleyIwahori k D := by
        rw [rootSubgroupPoints_mem_chevalleyIwahori_iff, ha₁_ord]
        right
        rw [isPosAffineRootVal_iff]
        exact Or.inr ⟨by
          dsimp only [mθ]
          rw [← DynkinType.reflectionPerm_rationalRootSystem, mem_negRoots]
          exact (TauCeti.isPos_reflectionPerm_self_iff_mem_negRoots _ _ _).not.mpr
            (by rw [mem_negRoots]; exact not_not.mpr (t.rationalBase ht).isPos_highestRoot),
          le_rfl⟩
      have hr_right : w.1⁻¹ * (r * D.rootSubgroupPoints mθ (LaurentSeries k) (ofAdd a₁) * r⁻¹) *
          w.1 ∈ chevalleyIwahori k D := by
        obtain ⟨δ', v', hconj_rw, hord_rw⟩ :=
          weylSubgroup_conj_rootSubgroupPoints_order k D (w⁻¹ * affineSimpleRep k D none) mθ
        have hrew_r : w.1⁻¹ * (r * D.rootSubgroupPoints mθ (LaurentSeries k) (ofAdd a₁) * r⁻¹) *
              w.1 =
            ((w⁻¹ * affineSimpleRep k D none : D.weylSubgroup (LaurentSeries k)) :
                D.points (LaurentSeries k)) *
              D.rootSubgroupPoints mθ (LaurentSeries k) (ofAdd a₁) *
              ((w⁻¹ * affineSimpleRep k D none : D.weylSubgroup (LaurentSeries k)) :
                D.points (LaurentSeries k))⁻¹ := by
          dsimp only [r]; simp [mul_assoc]
        rw [hrew_r, hconj_rw]
        refine rootSubgroupPoints_mem_chevalleyIwahori_of_pos k D ⟨x₀, hx₀, Or.inr ?_⟩
        have hord_eval := hord_rw
          ((affineWeylProj k D (affineSimpleRep k D none))⁻¹ (affineWeylProj k D w x₀))
        have hcomp : affineWeylProj k D (w⁻¹ * affineSimpleRep k D none)
            ((affineWeylProj k D (affineSimpleRep k D none))⁻¹ (affineWeylProj k D w x₀)) = x₀ := by
          rw [map_mul, map_inv, AffineEquiv.coe_mul, Function.comp_apply,
            AffineEquiv.inv_def, AffineEquiv.inv_def, AffineEquiv.apply_symm_apply,
            AffineEquiv.symm_apply_apply]
        rw [hcomp] at hord_eval
        rw [HahnSeries.order_mul (Units.ne_zero v') ha₁_ne, ha₁_ord, Int.cast_add, Int.cast_one,
          ← add_assoc, hord_eval, affineWeylProj_affineSimpleRep, affineNodeEquiv_none,
          RootPairing.Base.inv_affineWallReflection, RootPairing.Base.affineWallReflection_none]
        have hmθ_refl : (t.rationalRootSystem ht).root' mθ
            ((t.rationalRootSystem ht).affineCoreflection θ 1 (affineWeylProj k D w x₀)) =
            -(t.rationalRootSystem ht).root' mθ (affineWeylProj k D w x₀) - 2 := by
          dsimp only [mθ]
          rw [← DynkinType.reflectionPerm_rationalRootSystem, RootPairing.root'_reflectionPerm_self]
          simp only [LinearMap.neg_apply, RootPairing.root'_affineCoreflection_self]
          ring
        rw [hmθ_refl]
        linarith
      refine ⟨bLeft * (D.rootSubgroupPoints mθ (LaurentSeries k) (ofAdd a₁) * hT),
        Subgroup.mul_mem _ hbLeft (Subgroup.mul_mem _ hx₁_I hh_I),
        w.1⁻¹ * (r * D.rootSubgroupPoints mθ (LaurentSeries k) (ofAdd a₁) * r⁻¹) * w.1,
        hr_right, Or.inr ?_⟩
      rw [hsplit]; dsimp only [r, mθ, θ]; rw [hconj_m₀_id]; group
    · have hw_x : w.1⁻¹ * D.rootSubgroupPoints mθ (LaurentSeries k) (ofAdd cK) * w.1 ∈
          chevalleyIwahori k D := by
        have hrew : w.1⁻¹ * D.rootSubgroupPoints mθ (LaurentSeries k) (ofAdd cK) * w.1 =
            ((w⁻¹ : D.weylSubgroup (LaurentSeries k)) : D.points (LaurentSeries k)) *
              D.rootSubgroupPoints mθ (LaurentSeries k) (ofAdd cK) *
              ((w⁻¹ : D.weylSubgroup (LaurentSeries k)) : D.points (LaurentSeries k))⁻¹ := by simp
        rw [hrew, hconj_w]
        refine rootSubgroupPoints_mem_chevalleyIwahori_of_pos k D ⟨x₀, hx₀, Or.inr ?_⟩
        rw [HahnSeries.order_mul (Units.ne_zero v) hc_ne, hc_eq1, Int.cast_add, Int.cast_one,
          ← add_assoc, hord_x₀]
        exact hpos
      refine ⟨bLeft, hbLeft, w.1⁻¹ * D.rootSubgroupPoints mθ (LaurentSeries k) (ofAdd cK) * w.1,
        hw_x, Or.inl ?_⟩
      rw [hsplit]; dsimp only [r]; group

/-- Unified rank-one exchange for every affine simple reflection `a : Option (Fin t.rank)`. -/
theorem affineSimpleRep_rankOne_exchange (D : t.ChevalleyDatum ht) (a : Option (Fin t.rank))
    (w : D.weylSubgroup (LaurentSeries k)) {b : D.points (LaurentSeries k)}
    (hb : b ∈ chevalleyIwahori k D) :
    ∃ b₁ ∈ chevalleyIwahori k D, ∃ b₂ ∈ chevalleyIwahori k D,
      let r : D.points (LaurentSeries k) := affineSimpleRep k D a
      r * b * (w : D.points (LaurentSeries k)) = b₁ * (r * w) * b₂ ∨
      r * b * (w : D.points (LaurentSeries k)) = b₁ * w * b₂ := by
  cases a with
  | some i => exact simple_rankOne_exchange k D i w hb
  | none => exact affine_none_rankOne_exchange k D w hb

end RankOneExchange

/-! ### 2. The Affine Tits System on `chevalleyAffineConnected k D` -/

section AffineTitsSystem

variable (k : Type u) [Field k]

/-- `I₀ ⊔ N₀ = G₀` inside `D.points (LaurentSeries k)`. -/
theorem chevalleyIwahori_sup_affineWeylSubgroup (D : t.ChevalleyDatum ht) :
    chevalleyIwahori k D ⊔ chevalleyAffineWeylSubgroup k D = chevalleyAffineConnected k D := by
  apply le_antisymm
  · exact sup_le (chevalleyIwahori_le_affineConnected k D)
      (chevalleyAffineWeylSubgroup_le_affineConnected k D)
  · rw [chevalleyAffineConnected_def]
    refine sup_le ?_ (le_trans (fun x hx => (chevalleyIwahori_inf_weylSubgroup k D ▸ hx).1)
      le_sup_left)
    rw [chevalleyElemPoints_def, Subgroup.closure_le]
    rintro _ ⟨_, ⟨γ, rfl⟩, a, rfl⟩
    obtain ⟨l, i, hli⟩ := exists_weylWord_simple_eq t ht γ
    let m : D.points (LaurentSeries k) := weylWordElem D (LaurentSeries k) l
    have hm_N₀ : m ∈ chevalleyAffineWeylSubgroup k D := by
      rw [mem_chevalleyAffineWeylSubgroup_iff]
      refine ⟨⟨m, weylWordElem_mem_weylSubgroup D (LaurentSeries k) l⟩, ?_, rfl⟩
      rw [affineWeylProj_weylWordElem]
      exact (t.rationalRootSystem ht).toAffineEquiv_mem_affineWeylGroup
        (weylToCorefl_mem_closure_coreflection t ht _)
    obtain ⟨ε, hε'⟩ := weylWordElem_conj_rootSubgroupPoints D (LaurentSeries k) l
      (t.simpleIndex ht i)
    have hε : ∀ b : LaurentSeries k,
        m * D.rootSubgroupPoints (t.simpleIndex ht i) (LaurentSeries k) (ofAdd b) * m⁻¹ =
          D.rootSubgroupPoints γ (LaurentSeries k) (ofAdd (((ε : ℤ) : LaurentSeries k) * b)) :=
      fun b => by simpa only [hli] using hε' b
    let b : LaurentSeries k := ((ε : ℤ) : LaurentSeries k) * a.toAdd
    have hEq_a : D.rootSubgroupPoints γ (LaurentSeries k) a =
        m * D.rootSubgroupPoints (t.simpleIndex ht i) (LaurentSeries k) (ofAdd b) * m⁻¹ := by
      rw [hε b]
      have hε2 : ((ε : ℤ) : LaurentSeries k) * ((ε : ℤ) : LaurentSeries k) = 1 := by
        rw [← Int.cast_mul, ← Units.val_mul]; simp
      dsimp only [b]
      rw [← mul_assoc, hε2, one_mul, ofAdd_toAdd]
    rw [hEq_a]
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mem_sup_right hm_N₀) ?_)
      (Subgroup.inv_mem _ (Subgroup.mem_sup_right hm_N₀))
    by_cases hb0 : b = 0
    · rw [hb0, ofAdd_zero, map_one]; exact Subgroup.one_mem _
    · let d : ℤ := max 0 (-b.order)
      let h : D.points (LaurentSeries k) :=
        D.simpleCorootPoints i (LaurentSeries k) (laurentUniformizer k ^ d)
      have hh_N₀ : h ∈ chevalleyAffineWeylSubgroup k D := by
        have hW : h ∈ D.weylSubgroup (LaurentSeries k) := by
          dsimp only [h]
          rw [D.simpleCorootPoints_eq_torusPoints]
          exact D.torusPoints_mem_weylSubgroup (LaurentSeries k) _
        rw [mem_chevalleyAffineWeylSubgroup_iff]
        refine ⟨⟨h, hW⟩, ?_, rfl⟩
        have hEq : (⟨h, hW⟩ : D.weylSubgroup (LaurentSeries k)) =
            ⟨D.torusPoints (LaurentSeries k)
                (D.simpleCorootParameter i (LaurentSeries k) (laurentUniformizer k ^ d)),
              D.torusPoints_mem_weylSubgroup (LaurentSeries k) _⟩ :=
          Subtype.ext (D.simpleCorootPoints_eq_torusPoints i (LaurentSeries k) _)
        rw [hEq, affineWeylProj_torusPoints, RootPairing.constVAdd_mem_affineWeylGroup_iff,
          Submodule.neg_mem_iff, cocharRat_mem_corootSpan_iff, LinearMap.mem_range]
        refine ⟨Pi.single i d, ?_⟩
        ext r
        rw [torusValVec_apply, D.simpleCorootParameter_apply, ← zpow_mul,
          order_laurentUniformizer_zpow]
        simp [weightBasisMatrix_apply, Matrix.mulVec, dotProduct_single, mul_comm]
      have hshift_I : h * D.rootSubgroupPoints (t.simpleIndex ht i) (LaurentSeries k) (ofAdd b) *
          h⁻¹ ∈ chevalleyIwahori k D := by
        dsimp only [h]
        rw [D.simpleCorootPoints_conj_rootSubgroup, rootSubgroupPoints_mem_chevalleyIwahori_iff]
        right
        rw [isPosAffineRootVal_iff]
        left
        refine ⟨(mem_posRoots _ _ _).mpr
          (RootPairing.Base.isPos_of_mem_support (DynkinType.simpleIndex_mem_support i)), ?_⟩
        rw [HahnSeries.order_mul (pow_ne_zero 2 (Units.ne_zero _)) hb0, sq,
          HahnSeries.order_mul (Units.ne_zero _) (Units.ne_zero _),
          order_laurentUniformizer_zpow]
        omega
      have hrew : D.rootSubgroupPoints (t.simpleIndex ht i) (LaurentSeries k) (ofAdd b) =
          h⁻¹ * (h * D.rootSubgroupPoints (t.simpleIndex ht i) (LaurentSeries k) (ofAdd b) * h⁻¹) *
            h := by group
      rw [hrew]
      exact Subgroup.mul_mem _
        (Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mem_sup_right hh_N₀))
          (Subgroup.mem_sup_left hshift_I))
        (Subgroup.mem_sup_right hh_N₀)

private theorem mem_weylSubgroup_of_mem_n0 (D : t.ChevalleyDatum ht)
    (n : (chevalleyAffineWeylSubgroup k D).subgroupOf (chevalleyAffineConnected k D)) :
    n.1.1 ∈ D.weylSubgroup (LaurentSeries k) := by
  obtain ⟨m, _, hm⟩ := (mem_chevalleyAffineWeylSubgroup_iff k D n.1.1).mp n.2
  exact hm ▸ m.2

private def n0ToWeyl (D : t.ChevalleyDatum ht) :
    ((chevalleyAffineWeylSubgroup k D).subgroupOf (chevalleyAffineConnected k D)) →*
      D.weylSubgroup (LaurentSeries k) where
  toFun n := ⟨n.1.1, mem_weylSubgroup_of_mem_n0 k D n⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- Surjective affine-Weyl projection on `N₀` (viewed as a subgroup of `G₀`). -/
noncomputable def affineWeylProjOnN0 (D : t.ChevalleyDatum ht) :
    ((chevalleyAffineWeylSubgroup k D).subgroupOf (chevalleyAffineConnected k D)) →*
      (t.rationalRootSystem ht).affineWeylGroup where
  toFun n :=
    ⟨affineWeylProj k D (n0ToWeyl k D n), by
      obtain ⟨m, hm, hmEq⟩ := (mem_chevalleyAffineWeylSubgroup_iff k D n.1.1).mp n.2
      have hsub : n0ToWeyl k D n = m := Subtype.ext hmEq.symm
      rw [hsub]
      exact hm⟩
  map_one' := by
    apply Subtype.ext
    change affineWeylProj k D (n0ToWeyl k D 1) = 1
    rw [map_one, map_one]
  map_mul' n₁ n₂ := by
    apply Subtype.ext
    change affineWeylProj k D (n0ToWeyl k D (n₁ * n₂)) =
      affineWeylProj k D (n0ToWeyl k D n₁) * affineWeylProj k D (n0ToWeyl k D n₂)
    rw [map_mul, map_mul]

/-- The affine Weyl projection `affineWeylProjOnN0 k D : N₀ →* W_aff` is surjective. -/
theorem affineWeylProjOnN0_surjective (D : t.ChevalleyDatum ht) :
    Function.Surjective (affineWeylProjOnN0 k D) := by
  rintro ⟨f, hf⟩
  obtain ⟨m, hm⟩ := affineWeylGroup_le_range_affineWeylProj k D hf
  have hmN₀ : (m : D.points (LaurentSeries k)) ∈ chevalleyAffineWeylSubgroup k D :=
    (mem_chevalleyAffineWeylSubgroup_iff k D _).mpr ⟨m, hm.symm ▸ hf, rfl⟩
  have hmG₀ : (m : D.points (LaurentSeries k)) ∈ chevalleyAffineConnected k D :=
    chevalleyAffineWeylSubgroup_le_affineConnected k D hmN₀
  refine ⟨⟨⟨m.1, hmG₀⟩, hmN₀⟩, Subtype.ext ?_⟩
  exact hm

/-- The kernel of `affineWeylProjOnN0 k D` is `I₀ ∩ N₀` inside `G₀`. -/
theorem ker_affineWeylProjOnN0 (D : t.ChevalleyDatum ht) :
    (affineWeylProjOnN0 k D).ker =
      ((chevalleyIwahori k D).subgroupOf (chevalleyAffineConnected k D)).subgroupOf
        ((chevalleyAffineWeylSubgroup k D).subgroupOf (chevalleyAffineConnected k D)) := by
  ext n
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
  change (⟨affineWeylProj k D (n0ToWeyl k D n), _⟩ :
      (t.rationalRootSystem ht).affineWeylGroup) = 1 ↔ n.1.1 ∈ chevalleyIwahori k D
  rw [Subtype.ext_iff]
  change affineWeylProj k D (n0ToWeyl k D n) = 1 ↔ n.1.1 ∈ chevalleyIwahori k D
  rw [← MonoidHom.mem_ker, mem_ker_affineWeylProj_iff, ← chevalleyIwahori_inf_weylSubgroup]
  exact ⟨fun h => h.1, fun h => ⟨h, (n0ToWeyl k D n).2⟩⟩

private theorem chevalleyIwahori_subgroupOf_normal (D : t.ChevalleyDatum ht) :
    (((chevalleyIwahori k D).subgroupOf (chevalleyAffineConnected k D)).subgroupOf
      ((chevalleyAffineWeylSubgroup k D).subgroupOf (chevalleyAffineConnected k D))).Normal := by
  rw [← ker_affineWeylProjOnN0 k D]
  exact (affineWeylProjOnN0 k D).normal_ker

private noncomputable def affineWeylQuotEquiv (D : t.ChevalleyDatum ht) :
    let _ := chevalleyIwahori_subgroupOf_normal k D
    (((chevalleyAffineWeylSubgroup k D).subgroupOf (chevalleyAffineConnected k D)) ⧸
      ((chevalleyIwahori k D).subgroupOf (chevalleyAffineConnected k D)).subgroupOf
        ((chevalleyAffineWeylSubgroup k D).subgroupOf (chevalleyAffineConnected k D))) ≃*
      (t.rationalRootSystem ht).affineWeylGroup :=
  let _ := chevalleyIwahori_subgroupOf_normal k D
  (QuotientGroup.quotientMulEquivOfEq (ker_affineWeylProjOnN0 k D).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (affineWeylProjOnN0 k D)
      (affineWeylProjOnN0_surjective k D))

/-- Lift of `affineSimpleRep k D a` into `N₀ ≤ G₀`. -/
noncomputable def affineSimpleRepN0 (D : t.ChevalleyDatum ht) (a : Option (Fin t.rank)) :
    ((chevalleyAffineWeylSubgroup k D).subgroupOf (chevalleyAffineConnected k D)) :=
  ⟨⟨(affineSimpleRep k D a : D.points (LaurentSeries k)),
      chevalleyAffineWeylSubgroup_le_affineConnected k D
        (affineSimpleRep_mem_affineWeylSubgroup k D a)⟩,
    affineSimpleRep_mem_affineWeylSubgroup k D a⟩

/-- **The affine Tits system on `chevalleyAffineConnected k D`** with `B = I₀`, `N = N₀`, and
affine simple reflections indexed by `Option (Fin t.rank)`. -/
noncomputable def chevalleyAffineTitsSystem (D : t.ChevalleyDatum ht) :
    TauCeti.TitsSystem (chevalleyAffineConnected k D) where
  subgroupB := (chevalleyIwahori k D).subgroupOf (chevalleyAffineConnected k D)
  subgroupN := (chevalleyAffineWeylSubgroup k D).subgroupOf (chevalleyAffineConnected k D)
  closure_subgroupB_union_subgroupN := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq, eq_top_iff]
    intro g _
    have hg : (g : D.points (LaurentSeries k)) ∈
        chevalleyIwahori k D ⊔ chevalleyAffineWeylSubgroup k D := by
      rw [chevalleyIwahori_sup_affineWeylSubgroup]; exact g.2
    have hmap : (((chevalleyIwahori k D).subgroupOf (chevalleyAffineConnected k D)) ⊔
        ((chevalleyAffineWeylSubgroup k D).subgroupOf (chevalleyAffineConnected k D))).map
        (chevalleyAffineConnected k D).subtype =
        chevalleyIwahori k D ⊔ chevalleyAffineWeylSubgroup k D := by
      rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le
          (chevalleyIwahori_le_affineConnected k D),
        Subgroup.map_subgroupOf_eq_of_le (chevalleyAffineWeylSubgroup_le_affineConnected k D)]
    rw [← hmap, Subgroup.mem_map] at hg
    obtain ⟨g', hg', hEq⟩ := hg
    exact Subtype.ext hEq ▸ hg'
  intersection_normal := chevalleyIwahori_subgroupOf_normal k D
  simple :=
    let _ := chevalleyIwahori_subgroupOf_normal k D
    Set.range fun a : Option (Fin t.rank) =>
      QuotientGroup.mk (affineSimpleRepN0 k D a)
  closure_simple := by
    let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
    let _ := chevalleyIwahori_subgroupOf_normal k D
    let qEquiv := affineWeylQuotEquiv k D
    apply Subgroup.map_injective (f := qEquiv.toMonoidHom) qEquiv.injective
    rw [Subgroup.map_top_of_surjective _ qEquiv.surjective, MonoidHom.map_closure]
    have himg : qEquiv.toMonoidHom ''
        (Set.range fun a : Option (Fin t.rank) => QuotientGroup.mk (affineSimpleRepN0 k D a)) =
        Set.range (fun a : Option (Fin t.rank) =>
          (⟨(t.rationalBase ht).affineWallReflection (affineNodeEquiv t ht a),
            (t.rationalBase ht).affineWallReflection_mem_affineWeylGroup _⟩ :
            (t.rationalRootSystem ht).affineWeylGroup)) := by
      ext w
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, MulEquiv.coe_toMonoidHom]
      refine exists_congr fun a => ?_
      have hq : qEquiv (QuotientGroup.mk (affineSimpleRepN0 k D a)) =
          affineWeylProjOnN0 k D (affineSimpleRepN0 k D a) := rfl
      rw [hq, Subtype.ext_iff, Subtype.ext_iff]
      exact eq_iff_eq_cancel_right.mpr (by
        have h := affineWeylProj_affineSimpleRep k D a
        simpa [affineWeylProjOnN0, affineSimpleRepN0, n0ToWeyl] using h)
    rw [himg, eq_top_iff]
    intro x _
    have hx : (x : (Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ)) ∈
        Subgroup.closure (Set.range (t.rationalBase ht).affineWallReflection) := by
      rw [closure_range_affineWallReflection]; exact x.2
    have hsub : Subgroup.map (t.rationalRootSystem ht).affineWeylGroup.subtype
        (Subgroup.closure (Set.range fun a : Option (Fin t.rank) =>
          (⟨(t.rationalBase ht).affineWallReflection (affineNodeEquiv t ht a),
            (t.rationalBase ht).affineWallReflection_mem_affineWeylGroup _⟩ :
            (t.rationalRootSystem ht).affineWeylGroup))) =
        Subgroup.closure (Set.range (t.rationalBase ht).affineWallReflection) := by
      rw [MonoidHom.map_closure]
      congr 1
      ext f
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Subgroup.coe_subtype]
      exact ⟨fun ⟨a, ha⟩ => ⟨affineNodeEquiv t ht a, ha⟩,
        fun ⟨y, hy⟩ => ⟨(affineNodeEquiv t ht).symm y, by simpa using hy⟩⟩
    rw [← hsub, Subgroup.mem_map] at hx
    obtain ⟨y, hy, hEq⟩ := hx
    exact Subtype.ext hEq ▸ hy
  exists_simpleRep_mul_self_mem := by
    let _ := chevalleyIwahori_subgroupOf_normal k D
    rintro _ ⟨a, rfl⟩
    refine ⟨affineSimpleRepN0 k D a, rfl, ?_⟩
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    exact (chevalleyIwahori_inf_weylSubgroup k D ▸
      affineSimpleRep_mul_self_mem_integralTorus k D a).1
  mul_doubleCoset_subset := by
    let _ := chevalleyIwahori_subgroupOf_normal k D
    rintro _ ⟨a, rfl⟩
    refine ⟨affineSimpleRepN0 k D a, rfl, fun w x hx => ?_⟩
    rw [Set.mem_mul] at hx
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hx
    rw [DoubleCoset.mem_doubleCoset] at hy₁ hy₂
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := hy₁
    obtain ⟨b₃, hb₃, b₄, hb₄, rfl⟩ := hy₂
    have hb23 : (b₂.1 * b₃.1 : D.points (LaurentSeries k)) ∈ chevalleyIwahori k D :=
      Subgroup.mul_mem _ hb₂ hb₃
    obtain ⟨c₁, hc₁, c₂, hc₂, hex⟩ :=
      affineSimpleRep_rankOne_exchange k D a (n0ToWeyl k D w) hb23
    have hc₁G : c₁ ∈ chevalleyAffineConnected k D := chevalleyIwahori_le_affineConnected k D hc₁
    have hc₂G : c₂ ∈ chevalleyAffineConnected k D := chevalleyIwahori_le_affineConnected k D hc₂
    rcases hex with hexL | hexR
    · left
      rw [DoubleCoset.mem_doubleCoset]
      refine ⟨b₁ * ⟨c₁, hc₁G⟩, Subgroup.mul_mem _ hb₁ hc₁,
        ⟨c₂, hc₂G⟩ * b₄, Subgroup.mul_mem _ hc₂ hb₄, ?_⟩
      apply Subtype.ext
      simp only [Subgroup.coe_mul, affineSimpleRepN0]
      have h1 : (affineSimpleRep k D a : D.points (LaurentSeries k)) * (b₂.1 * b₃.1) * w.1.1 =
          c₁ * ((affineSimpleRep k D a : D.points (LaurentSeries k)) * w.1.1) * c₂ := hexL
      calc b₁.1 * (affineSimpleRep k D a : D.points (LaurentSeries k)) * b₂.1 *
            (b₃.1 * w.1.1 * b₄.1)
          = b₁.1 * ((affineSimpleRep k D a : D.points (LaurentSeries k)) * (b₂.1 * b₃.1) *
              w.1.1) * b₄.1 := by group
        _ = b₁.1 * (c₁ * ((affineSimpleRep k D a : D.points (LaurentSeries k)) * w.1.1) * c₂) *
              b₄.1 := by rw [h1]
        _ = b₁.1 * c₁ * ((affineSimpleRep k D a : D.points (LaurentSeries k)) * w.1.1) *
              (c₂ * b₄.1) := by group
    · right
      rw [DoubleCoset.mem_doubleCoset]
      refine ⟨b₁ * ⟨c₁, hc₁G⟩, Subgroup.mul_mem _ hb₁ hc₁,
        ⟨c₂, hc₂G⟩ * b₄, Subgroup.mul_mem _ hc₂ hb₄, ?_⟩
      apply Subtype.ext
      simp only [Subgroup.coe_mul, affineSimpleRepN0]
      have h1 : (affineSimpleRep k D a : D.points (LaurentSeries k)) * (b₂.1 * b₃.1) * w.1.1 =
          c₁ * w.1.1 * c₂ := hexR
      calc b₁.1 * (affineSimpleRep k D a : D.points (LaurentSeries k)) * b₂.1 *
            (b₃.1 * w.1.1 * b₄.1)
          = b₁.1 * ((affineSimpleRep k D a : D.points (LaurentSeries k)) * (b₂.1 * b₃.1) *
              w.1.1) * b₄.1 := by group
        _ = b₁.1 * (c₁ * w.1.1 * c₂) * b₄.1 := by rw [h1]
        _ = b₁.1 * c₁ * w.1.1 * (c₂ * b₄.1) := by group
  exists_conj_not_mem := by
    let _ := chevalleyIwahori_subgroupOf_normal k D
    rintro _ ⟨a, rfl⟩
    obtain ⟨b, hb, hnot⟩ := exists_conj_not_mem_chevalleyIwahori k D a
    refine ⟨affineSimpleRepN0 k D a, rfl,
      ⟨⟨b, chevalleyIwahori_le_affineConnected k D hb⟩, hb⟩, ?_⟩
    exact hnot

/-- Canonical isomorphism `T.WeylGroup ≃* (t.rationalRootSystem ht).affineWeylGroup` for
`T = chevalleyAffineTitsSystem k D`. -/
noncomputable def chevalleyAffineTitsWeylEquiv (D : t.ChevalleyDatum ht) :
    (chevalleyAffineTitsSystem k D).WeylGroup ≃* (t.rationalRootSystem ht).affineWeylGroup :=
  affineWeylQuotEquiv k D

/-- The Weyl group of `chevalleyAffineTitsSystem k D` is infinite. -/
theorem infinite_chevalleyAffineTitsWeylGroup (D : t.ChevalleyDatum ht) :
    Infinite (chevalleyAffineTitsSystem k D).WeylGroup :=
  let _ := infinite_affineWeylGroup t ht
  Infinite.of_injective (chevalleyAffineTitsWeylEquiv k D).symm
    (chevalleyAffineTitsWeylEquiv k D).symm.injective

/-- The affine simple-reflection equivalence `T.simple ≃ Option (Fin t.rank)` matching
`affineSimpleRep k D`. -/
noncomputable def chevalleyAffineTitsSimpleEquiv (D : t.ChevalleyDatum ht) :
    (chevalleyAffineTitsSystem k D).simple ≃ Option (Fin t.rank) := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  let _ := chevalleyIwahori_subgroupOf_normal k D
  let f : Option (Fin t.rank) → (chevalleyAffineTitsSystem k D).WeylGroup :=
    fun a => QuotientGroup.mk (affineSimpleRepN0 k D a)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hq := congrArg (fun x => (chevalleyAffineTitsWeylEquiv k D x :
      (Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ))) hab
    have hval : ∀ c : Option (Fin t.rank),
        (chevalleyAffineTitsWeylEquiv k D (f c) : (Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ)) =
          (t.rationalBase ht).affineWallReflection (affineNodeEquiv t ht c) := fun c => by
      change (affineWeylProjOnN0 k D (affineSimpleRepN0 k D c) :
        (Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ)) = _
      simpa [affineWeylProjOnN0, affineSimpleRepN0, n0ToWeyl] using
        affineWeylProj_affineSimpleRep k D c
    rw [hval a, hval b] at hq
    exact affineWallReflection_injective t ht hq
  exact (Equiv.ofInjective f hf_inj).symm

/-- `chevalleyAffineTitsWeylEquiv k D` sends each simple reflection to its wall reflection. -/
@[simp] theorem chevalleyAffineTitsWeylEquiv_simple (D : t.ChevalleyDatum ht)
    (a : Option (Fin t.rank)) :
    let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
    (chevalleyAffineTitsWeylEquiv k D ((chevalleyAffineTitsSimpleEquiv k D).symm a) :
        (Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ)) =
      (t.rationalBase ht).affineWallReflection (affineNodeEquiv t ht a) := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  change (affineWeylProjOnN0 k D (affineSimpleRepN0 k D a) :
    (Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ)) = _
  simpa [affineWeylProjOnN0, affineSimpleRepN0, n0ToWeyl] using
    affineWeylProj_affineSimpleRep k D a

/-- At `J = ∅`, the ambient parabolic subgroup of `chevalleyAffineTitsSystem k D` is precisely
`chevalleyIwahori k D`. -/
theorem chevalleyAffineTits_ambientParabolic_empty (D : t.ChevalleyDatum ht) :
    (chevalleyAffineTitsSystem k D).ambientParabolic ∅ = chevalleyIwahori k D := by
  rw [TauCeti.TitsSystem.ambientParabolic_empty]
  exact Subgroup.map_subgroupOf_eq_of_le (chevalleyIwahori_le_affineConnected k D)

/-- Every ambient standard parabolic `P_J` of `chevalleyAffineTitsSystem k D` equals the subgroup
generated by `chevalleyIwahori k D` and `{affineSimpleRep k D a | a ∈ J}`. -/
theorem ambientParabolic_eq_iwahori_sup_closure_simpleRep (D : t.ChevalleyDatum ht)
    (J : Set (Option (Fin t.rank))) :
    (chevalleyAffineTitsSystem k D).ambientParabolic
        ((chevalleyAffineTitsSimpleEquiv k D) ⁻¹' J) =
      chevalleyIwahori k D ⊔
        Subgroup.closure
          ((fun a => (affineSimpleRep k D a : D.points (LaurentSeries k))) '' J) := by
  let T := chevalleyAffineTitsSystem k D
  let e := chevalleyAffineTitsSimpleEquiv k D
  let _ := chevalleyIwahori_subgroupOf_normal k D
  have hB : T.ambientParabolic (e ⁻¹' J) ≥ chevalleyIwahori k D := by
    rw [← chevalleyAffineTits_ambientParabolic_empty k D]
    exact T.ambientParabolic_monotone (Set.empty_subset _)
  apply le_antisymm
  · rw [TauCeti.TitsSystem.ambientParabolic_def, Subgroup.map_le_iff_le_comap,
      T.standardParabolic_le_iff]
    refine ⟨?_, ?_⟩
    · intro x hx
      exact Subgroup.mem_sup_left hx
    · intro s hs g hg
      have hsJ : e s ∈ J := hs
      let n : T.subgroupN := affineSimpleRepN0 k D (e s)
      have hs_eq : (s : T.WeylGroup) = QuotientGroup.mk n := by
        conv_lhs => rw [← e.symm_apply_apply s]
        rfl
      rw [hs_eq, T.bruhatCell_mk] at hg
      obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
      simp only [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.coe_subtype, Subgroup.coe_mul]
      exact Subgroup.mul_mem _
        (Subgroup.mul_mem _ (Subgroup.mem_sup_left hb₁)
          (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨e s, hsJ, rfl⟩)))
        (Subgroup.mem_sup_left hb₂)
  · refine sup_le hB ?_
    rw [Subgroup.closure_le]
    rintro _ ⟨a, ha, rfl⟩
    change (affineSimpleRep k D a : D.points (LaurentSeries k)) ∈ T.ambientParabolic (e ⁻¹' J)
    rw [TauCeti.TitsSystem.mem_ambientParabolic_iff]
    refine ⟨chevalleyAffineWeylSubgroup_le_affineConnected k D
      (affineSimpleRep_mem_affineWeylSubgroup k D a), ?_⟩
    let n : T.subgroupN := affineSimpleRepN0 k D a
    have hmem : (n : chevalleyAffineConnected k D) ∈
        T.bruhatCell ((e.symm a : T.simple) : T.WeylGroup) := by
      change (n : chevalleyAffineConnected k D) ∈ T.bruhatCell (QuotientGroup.mk n)
      rw [T.bruhatCell_mk]
      exact DoubleCoset.mem_doubleCoset_self _ _ _
    exact T.bruhatCell_subset_standardParabolic (show e.symm a ∈ e ⁻¹' J by simpa using ha) hmem

/-- `affineSimpleRep k D a` lies in `P_J` iff `a ∈ J`. -/
theorem affineSimpleRep_mem_ambientParabolic_iff (D : t.ChevalleyDatum ht)
    (J : Set (Option (Fin t.rank))) (a : Option (Fin t.rank)) :
    (affineSimpleRep k D a : D.points (LaurentSeries k)) ∈
      (chevalleyAffineTitsSystem k D).ambientParabolic
        ((chevalleyAffineTitsSimpleEquiv k D) ⁻¹' J) ↔ a ∈ J := by
  let T := chevalleyAffineTitsSystem k D
  let e := chevalleyAffineTitsSimpleEquiv k D
  let _ := chevalleyIwahori_subgroupOf_normal k D
  constructor
  · intro h
    rw [TauCeti.TitsSystem.mem_ambientParabolic_iff] at h
    obtain ⟨_, hP⟩ := h
    let n : T.subgroupN := affineSimpleRepN0 k D a
    have hcell : T.bruhatCell ((e.symm a : T.simple) : T.WeylGroup) ⊆
        T.standardParabolic (e ⁻¹' J) := by
      apply T.bruhatCell_subset_of_mem (T.subgroupB_le_standardParabolic _) _ hP
      change (n : chevalleyAffineConnected k D) ∈ T.bruhatCell (QuotientGroup.mk n)
      rw [T.bruhatCell_mk]
      exact DoubleCoset.mem_doubleCoset_self _ _ _
    have hmem := (T.bruhatCell_subset_standardParabolic_iff (e ⁻¹' J) (e.symm a)).mp hcell
    simpa using hmem
  · intro ha
    rw [ambientParabolic_eq_iwahori_sup_closure_simpleRep]
    exact Subgroup.mem_sup_right (Subgroup.subset_closure ⟨a, ha, rfl⟩)

/-- Classification criterion for ambient parahoric subgroups: any subgroup `H` satisfying
`I₀ ≤ H ≤ G₀` equals `P_J` iff `∀ a, affineSimpleRep k D a ∈ H ↔ a ∈ J`. -/
theorem eq_ambientParabolic_of_iwahori_le (D : t.ChevalleyDatum ht)
    {H : Subgroup (D.points (LaurentSeries k))} {J : Set (Option (Fin t.rank))}
    (hB : chevalleyIwahori k D ≤ H) (hG : H ≤ chevalleyAffineConnected k D)
    (hJ : ∀ a : Option (Fin t.rank),
      (affineSimpleRep k D a : D.points (LaurentSeries k)) ∈ H ↔ a ∈ J) :
    H = (chevalleyAffineTitsSystem k D).ambientParabolic
      ((chevalleyAffineTitsSimpleEquiv k D) ⁻¹' J) := by
  let T := chevalleyAffineTitsSystem k D
  let e := chevalleyAffineTitsSimpleEquiv k D
  let _ := chevalleyIwahori_subgroupOf_normal k D
  let H₀ : Subgroup (chevalleyAffineConnected k D) := H.subgroupOf (chevalleyAffineConnected k D)
  have hB₀ : T.subgroupB ≤ H₀ := fun x hx => hB hx
  have hset : {s : T.simple | T.bruhatCell (s : T.WeylGroup) ⊆ H₀} = e ⁻¹' J := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    let n : T.subgroupN := affineSimpleRepN0 k D (e s)
    have hs_eq : (s : T.WeylGroup) = QuotientGroup.mk n := by
      conv_lhs => rw [← e.symm_apply_apply s]
      rfl
    have hcell_mem : (n : chevalleyAffineConnected k D) ∈ T.bruhatCell (s : T.WeylGroup) := by
      rw [hs_eq, T.bruhatCell_mk]
      exact DoubleCoset.mem_doubleCoset_self _ _ _
    constructor
    · intro hsub
      exact (hJ (e s)).mp (hsub hcell_mem)
    · intro hsJ
      have hmem : (n : chevalleyAffineConnected k D) ∈ H₀ := (hJ (e s)).mpr hsJ
      exact T.bruhatCell_subset_of_mem hB₀ hcell_mem hmem
  have hstd := T.standardParabolic_eq_of_subgroupB_le hB₀
  rw [hset] at hstd
  calc H = H₀.map (chevalleyAffineConnected k D).subtype :=
        (Subgroup.map_subgroupOf_eq_of_le hG).symm
    _ = (T.standardParabolic (e ⁻¹' J)).map (chevalleyAffineConnected k D).subtype := by rw [hstd]
    _ = T.ambientParabolic (e ⁻¹' J) := (TauCeti.TitsSystem.ambientParabolic_def T (e ⁻¹' J)).symm

end AffineTitsSystem

end AlgebraicGeometry.Parahoric

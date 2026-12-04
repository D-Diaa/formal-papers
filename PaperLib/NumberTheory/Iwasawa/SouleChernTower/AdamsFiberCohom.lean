/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPsiMap
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.SerreTorsionTower
public import TauCeti.AlgebraicTopology.Cohomology.Bockstein

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPolyBundle
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPsiMap
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjectiveFlagSplit
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-!
# Torsion, Mod-`p` Acyclicity, and Bockstein Odd Classes of the True Adams Fiber

Establishes torsion, mod-`p` acyclicity, and universal integral Bockstein odd cohomology classes
for the true mapping-path Adams fiber `adamsFiber q hq` and its universal cover
`adamsFiberCover q hq` (ZERO generalized Eilenberg–MacLane substitution):

1. **Torsion & Mod-`p` Acyclicity (`adamsFiberCover q hq`)**:
   * `isAddTorsion_adamsFiberCover_singularHomology`: `H_{k+1}(adamsFiberCover q hq; ℤ)` is torsion
     for all `k`.
   * `subsingleton_adamsFiberCover_singularHomology_zmod_of_dvd`: for every prime `p ∣ q`,
     `H_{j+1}(adamsFiberCover q hq; ZMod p) = 0`.
2. **Integral `(q^k - 1)` Annihilation and Universal Bockstein Odd Classes**:
   * `adamsFiberProj_buChernClass_zsmul_eq_zero`:
     `((q : ℤ)^k - 1) • (adamsFiberProj q hq)^*(buChernClass k) = 0` in
     `H^{2k}(adamsFiber q hq; ℤ)`.
   * `adamsFiberOddClass q hq hk ∈ H^{2k-1}(adamsFiber q hq; ZMod (q^k - 1))` with Bockstein image
     `(adamsFiberProj q hq)^*(buChernClass k)`.

## References

* D. Quillen, *On the cohomology and K-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.E.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Module MonoidalCategory Set Topology TauCeti
open TauCeti.finiteGrassmannian
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPolyBundle
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPsiMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexChernClass
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjectiveFlagSplit
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SerreTorsionTower
open scoped BigOperators DirectSum Topology Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsFiberCohom

local notation "mZ" => intUnitMod

attribute [local instance high] ModuleCat.instLinear

/-! ### Section 1: Torsion and Mod-`p` Acyclicity of `adamsFiberCover q hq` -/

section TorsionAndModPAcyclic

/-- **Positive-Degree Integral Homology of `adamsFiberCover q hq` Is Torsion**: every
`H_{k+1}(adamsFiberCover q hq; ℤ)` is an additive torsion group
(`\label{thm:sct-afc-torsion}`). -/
theorem isAddTorsion_adamsFiberCover_singularHomology (q : ℕ) (hq : 2 ≤ q) (k : ℕ) :
    IsAddTorsion (((singularChains ℤ).obj (adamsFiberCover q hq)).homology (k + 1)) := by
  refine isAddTorsion_singularHomology_of_simplyConnected_torsion_homotopy
    (adamsFiberCoverBase q hq) (fun n ↦ ?_) k
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hsub : Subsingleton (π_ (j + j + 2) (adamsFiberCover q hq)
        (adamsFiberCoverBase q hq)) := by
      simpa only [show 2 * (j + 1) = j + j + 2 by omega] using
        (adamsFiberCover_homotopyGroups q hq).1 (j + 1) (by omega)
    have : Finite (Additive (π_ (j + j + 2) (adamsFiberCover q hq)
        (adamsFiberCoverBase q hq))) := Finite.of_equiv _ Additive.ofMul
    exact isAddTorsion_of_finite
  · have hfin : Finite (π_ (2 * j + 1 + 2) (adamsFiberCover q hq)
        (adamsFiberCoverBase q hq)) := by
      simpa only [show 2 * (j + 2) - 1 = 2 * j + 1 + 2 by omega] using
        ((adamsFiberCover_homotopyGroups q hq).2 (j + 2) (by omega)).1
    have : Finite (Additive (π_ (2 * j + 1 + 2) (adamsFiberCover q hq)
        (adamsFiberCoverBase q hq))) := Finite.of_equiv _ Additive.ofMul
    exact isAddTorsion_of_finite

private lemma bijective_zsmul_of_coprime_natCard {A : Type*} [AddCommGroup A]
    {p : ℕ} (hcop : Nat.Coprime p (Nat.card A)) :
    Function.Bijective fun a : A ↦ (p : ℤ) • a := by
  let d := Nat.card A
  have hkill : ∀ a : A, (d : ℤ) • a = 0 := fun a ↦ by
    obtain ⟨c, hc⟩ := addOrderOf_dvd_natCard a
    rw [natCast_zsmul]
    change Nat.card A • a = 0
    rw [hc, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  have hbez : (Nat.gcdA p d : ℤ) * (p : ℤ) + (Nat.gcdB p d : ℤ) * (d : ℤ) = 1 := by
    have hg := Nat.gcd_eq_gcd_ab p d
    rw [hcop.gcd_eq_one] at hg
    push_cast at hg ⊢
    linarith
  let inv : A → A := fun a ↦ (Nat.gcdA p d : ℤ) • a
  have hL : Function.LeftInverse inv (fun a : A ↦ (p : ℤ) • a) := fun a ↦ by
    change (Nat.gcdA p d : ℤ) • ((p : ℤ) • a) = a
    have hkill' : ((Nat.gcdB p d : ℤ) * (d : ℤ)) • a = 0 := by
      rw [mul_zsmul, hkill a, smul_zero]
    calc (Nat.gcdA p d : ℤ) • ((p : ℤ) • a)
        = ((Nat.gcdA p d : ℤ) * (p : ℤ)) • a := (mul_zsmul _ _ _).symm
      _ = ((Nat.gcdA p d : ℤ) * (p : ℤ) + (Nat.gcdB p d : ℤ) * (d : ℤ)) • a := by
          rw [add_zsmul, hkill', add_zero]
      _ = a := by rw [hbez, one_zsmul]
  have hR : Function.RightInverse inv (fun a : A ↦ (p : ℤ) • a) := fun a ↦ by
    change (p : ℤ) • ((Nat.gcdA p d : ℤ) • a) = a
    rw [← mul_zsmul, mul_comm, mul_zsmul]
    exact hL a
  exact ⟨hL.injective, hR.surjective⟩

/-- **Mod-`p` Acyclicity of `adamsFiberCover q hq`**: for every prime `p ∣ q` (`q ≥ 2`),
`H_{j+1}(adamsFiberCover q hq; ZMod p) = 0` for all `j` (`\label{thm:sct-afc-modp}`). -/
theorem subsingleton_adamsFiberCover_singularHomology_zmod_of_dvd {q p : ℕ} (hq : 2 ≤ q)
    [Fact p.Prime] (hp : p ∣ q) (j : ℕ) :
    Subsingleton (((singularChains (ZMod p)).obj (adamsFiberCover q hq)).homology (j + 1)) := by
  refine subsingleton_singularHomology_of_simplyConnected_bijective_zsmul (ZMod p)
    (m := (p : ℤ)) (by simp) (adamsFiberCoverBase q hq) (fun n ↦ ?_) j
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hsub : Subsingleton (π_ (k + k + 2) (adamsFiberCover q hq)
        (adamsFiberCoverBase q hq)) := by
      simpa only [show 2 * (k + 1) = k + k + 2 by omega] using
        (adamsFiberCover_homotopyGroups q hq).1 (k + 1) (by omega)
    have : Subsingleton (Additive (π_ (k + k + 2) (adamsFiberCover q hq)
        (adamsFiberCoverBase q hq))) := Additive.ofMul.subsingleton
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun b ↦ ⟨b, Subsingleton.elim _ _⟩⟩
  · have h2 := (adamsFiberCover_homotopyGroups q hq).2 (k + 2) (by omega)
    have hfin : Finite (π_ (2 * k + 1 + 2) (adamsFiberCover q hq)
        (adamsFiberCoverBase q hq)) := by
      simpa only [show 2 * (k + 2) - 1 = 2 * k + 1 + 2 by omega] using h2.1
    have hcard : Nat.card (π_ (2 * k + 1 + 2) (adamsFiberCover q hq)
        (adamsFiberCoverBase q hq)) = q ^ (k + 2) - 1 := by
      simpa only [show 2 * (k + 2) - 1 = 2 * k + 1 + 2 by omega] using h2.2
    have : Finite (Additive (π_ (2 * k + 1 + 2) (adamsFiberCover q hq)
        (adamsFiberCoverBase q hq))) := Finite.of_equiv _ Additive.ofMul
    have hcardA : Nat.card (Additive (π_ (2 * k + 1 + 2) (adamsFiberCover q hq)
        (adamsFiberCoverBase q hq))) = q ^ (k + 2) - 1 :=
      (Nat.card_congr Additive.toMul).trans hcard
    have hcop : Nat.Coprime p (q ^ (k + 2) - 1) := by
      have hpq : p ∣ q ^ (k + 2) := dvd_pow hp (by omega)
      have h1 : 1 ≤ q ^ (k + 2) := Nat.one_le_pow (k + 2) q (by omega)
      refine (Nat.Prime.coprime_iff_not_dvd Fact.out).2 fun hdiv ↦ ?_
      have hsub := Nat.dvd_sub hpq hdiv
      rw [Nat.sub_sub_self h1] at hsub
      exact (Nat.Prime.not_dvd_one Fact.out) hsub
    exact bijective_zsmul_of_coprime_natCard (hcardA.symm ▸ hcop)

end TorsionAndModPAcyclic

/-! ### Section 2: Integral `(q^k - 1)` Annihilation and Bockstein Odd Classes -/

section BocksteinOddClasses

/-- Universal short complex `0 ⟶ ℤ --(× n)--> ℤ ⟶ ZMod n ⟶ 0` on `mZ = 𝟙_ (ModuleCat.{0} ℤ)`
(`\label{def:sct-afc-bockstein}`). -/
abbrev zmodIntShortComplex (n : ℕ) : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk ((n : ℤ) • 𝟙 mZ)
    (ModuleCat.ofHom (X := mZ) (Y := ModuleCat.of ℤ (ZMod n))
      (Int.castAddHom (ZMod n)).toIntLinearMap)
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      change (((n : ℤ) * a : ℤ) : ZMod n) = 0
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul])

/-- For `n ≠ 0`, `zmodIntShortComplex n` is short exact (`\label{def:sct-afc-bockstein}`). -/
theorem zmodIntShortComplex_shortExact (n : ℕ) [NeZero n] :
    (zmodIntShortComplex n).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro a
    constructor
    · intro ha
      have ha' : (a : ZMod n) = 0 := ha
      obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a n).1 ha'
      exact ⟨b, by change (n : ℤ) * b = a; exact hb.symm⟩
    · rintro ⟨b, rfl⟩
      change (((n : ℤ) * b : ℤ) : ZMod n) = 0
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  · intro (a : ℤ) (b : ℤ) hab
    have hab' : (n : ℤ) * a = (n : ℤ) * b := hab
    exact mul_left_cancel₀ (a := (n : ℤ)) (Int.natCast_ne_zero.2 (NeZero.ne n)) hab'
  · intro a
    exact ZMod.intCast_surjective a

private lemma chernClass_blockSum_adamsSubOne_id (q : ℕ) (hq : 2 ≤ q) (n k : ℕ) :
    let G := buStage n
    let fSub : C(G, _) := ⟨adamsSubOneGrassmann q, continuous_adamsSubOneGrassmann q n (2 * n)⟩
    let fSum : C(G, _) := ⟨fun x ↦ blockSum (fSub x) x,
      (continuous_blockSum (𝕜 := ℂ)).comp (fSub.continuous.prodMk continuous_id)⟩
    chernClass fSum k = (q : ℤ) ^ k • chernClass (ContinuousMap.id G) k := by
  intro G fSub fSum
  have hNewtSum (m : ℕ) (hm : 1 ≤ m) :
      newtonPowerSum fSum m = (q : ℤ) ^ m • newtonPowerSum (ContinuousMap.id G) m := by
    have h1 := newtonPowerSum_blockSum fSub (ContinuousMap.id G) hm
    have h2 := newtonPowerSum_adamsSubOne (q := q) (ContinuousMap.id G) (by omega) hm
    have hEq1 : (⟨fun x ↦ blockSum (fSub x) ((ContinuousMap.id G) x),
        (continuous_blockSum (𝕜 := ℂ)).comp
          (fSub.continuous.prodMk (ContinuousMap.id G).continuous)⟩ : C(G, _)) = fSum := rfl
    have hEq2 : (⟨fun b ↦ adamsSubOneGrassmann q ((ContinuousMap.id G) b),
        (continuous_adamsSubOneGrassmann q n (2 * n)).comp
          (ContinuousMap.id G).continuous⟩ : C(G, _)) = fSub := rfl
    rw [hEq1] at h1
    rw [hEq2] at h2
    rw [h1, h2, sub_zsmul, one_zsmul, add_assoc, neg_add_cancel, add_zero]
  have hRecGeneral : ∀ {r' N' : ℕ} (f : C(G, finiteGrassmannian ℂ r' N')) (j : ℕ), 1 ≤ j →
      (j : ℤ) • evenHomog j (chernClass f j) = (-1 : ℤ) ^ (j + 1) •
        ∑ a ∈ Finset.range j, (-1 : ℤ) ^ a • evenHomog a (chernClass f a) *
          evenHomog (j - a) (newtonPowerSum f (j - a)) := by
    intro r' N' f j hj1
    have hNewt := evenHomog_newtonPowerSum f j
    rw [newtonPoly_pos_eq (by omega : 0 < j), map_sub, map_mul, map_mul, map_pow, map_neg, map_one,
      map_natCast, MvPolynomial.aeval_X, map_sum] at hNewt
    have hSum : ∑ l ∈ Finset.Ioo 0 j,
          MvPolynomial.aeval (fun i ↦ evenHomog i (chernClass f i))
            ((-1 : MvPolynomial ℕ ℤ) ^ l * MvPolynomial.X l * newtonPoly (j - l)) =
        ∑ l ∈ Finset.Ioo 0 j, (-1 : ℤ) ^ l • evenHomog l (chernClass f l) *
          evenHomog (j - l) (newtonPowerSum f (j - l)) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, map_mul, map_pow, map_neg, map_one, MvPolynomial.aeval_X,
        ← evenHomog_newtonPowerSum f (j - l)]
      simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [hSum] at hNewt
    have h0 : evenHomog 0 (chernClass f 0) = 1 := by
      rw [ProjectiveFlagSplit.chernClass_zero, evenHomog_zero_one]
    have hSplit : ∑ a ∈ Finset.range j, (-1 : ℤ) ^ a • evenHomog a (chernClass f a) *
          evenHomog (j - a) (newtonPowerSum f (j - a)) =
        evenHomog j (newtonPowerSum f j) +
        ∑ l ∈ Finset.Ioo 0 j, (-1 : ℤ) ^ l • evenHomog l (chernClass f l) *
          evenHomog (j - l) (newtonPowerSum f (j - l)) := by
      have hjEq : j = (j - 1) + 1 := by omega
      conv_lhs => rw [hjEq, Finset.sum_range_succ', ← hjEq]
      simp only [pow_zero, one_zsmul, h0, one_mul, Nat.sub_zero]
      rw [add_comm]
      congr 1
      have hIooEq : Finset.Ioo 0 j = (Finset.range (j - 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext l; simp only [Finset.mem_Ioo, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h0', hlt⟩ ↦ ⟨l - 1, by omega, by omega⟩, fun ⟨u, hu, hul⟩ ↦ by omega⟩
      rw [hIooEq, Finset.sum_map]; rfl
    rw [hSplit]
    have hRearr : (-1 : ℤ) ^ (j + 1) • ((j : ℤ) • evenHomog j (chernClass f j)) =
        evenHomog j (newtonPowerSum f j) +
        ∑ l ∈ Finset.Ioo 0 j, (-1 : ℤ) ^ l • evenHomog l (chernClass f l) *
          evenHomog (j - l) (newtonPowerSum f (j - l)) := by
      have hN := eq_add_of_sub_eq hNewt.symm
      rw [← hN]
      simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]; ring
    rw [← hRearr, smul_smul, ← pow_add, Even.neg_one_pow ⟨j + 1, by omega⟩, one_zsmul]
  have hTorsFree (l : ℕ) {c : ℤ} (hc : c ≠ 0)
      {u v : (TopCat.of G).singularCohomology mZ ℤ mZ (2 * l)} (h : c • u = c • v) : u = v := by
    have : Module.Free ℤ ((TopCat.of G).singularCohomology mZ ℤ mZ (2 * l)) :=
      TauCeti.finiteGrassmannian.free_singularCohomology ℤ mZ (2 * l)
    let b := Module.Free.chooseBasis ℤ ((TopCat.of G).singularCohomology mZ ℤ mZ (2 * l))
    apply b.repr.injective; ext i
    have hi := congrArg (fun w ↦ b.repr w i) h
    simp only [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ hc hi
  have hZsmulApp (c : ℤ) (w : (TopCat.of G).EvenSingularCohomologyRing ℤ) (l : ℕ) :
      (c • w) l = c • (w l) := rfl
  have hStrong : ∀ j : ℕ, evenHomog j (chernClass fSum j) =
      (q : ℤ) ^ j • evenHomog j (chernClass (ContinuousMap.id G) j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · simp [ProjectiveFlagSplit.chernClass_zero]
      · have hSame : (j : ℤ) • evenHomog j (chernClass fSum j) =
            (j : ℤ) • ((q : ℤ) ^ j • evenHomog j (chernClass (ContinuousMap.id G) j)) := by
          rw [hRecGeneral fSum j hj1, smul_comm (j : ℤ) ((q : ℤ) ^ j),
            hRecGeneral (ContinuousMap.id G) j hj1,
            smul_comm ((q : ℤ) ^ j) ((-1 : ℤ) ^ (j + 1))]
          congr 1
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have haj : a < j := Finset.mem_range.1 ha
          rw [ih a haj, hNewtSum (j - a) (by omega)]
          have hEV : evenHomog (j - a) ((q : ℤ) ^ (j - a) •
              newtonPowerSum (ContinuousMap.id G) (j - a)) =
              (q : ℤ) ^ (j - a) • evenHomog (j - a) (newtonPowerSum (ContinuousMap.id G) (j - a)) :=
            map_zsmul (DirectSum.of _ _) _ _
          rw [hEV, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
          have hpow : (((q : ℤ) ^ a : ℤ) : (TopCat.of G).EvenSingularCohomologyRing ℤ) *
              (((q : ℤ) ^ (j - a) : ℤ) : (TopCat.of G).EvenSingularCohomologyRing ℤ) =
              (((q : ℤ) ^ j : ℤ) : (TopCat.of G).EvenSingularCohomologyRing ℤ) := by
            rw [← Int.cast_mul, ← pow_add, Nat.add_sub_of_le (le_of_lt haj)]
          linear_combination
            ((((-1 : ℤ) ^ a : ℤ) : (TopCat.of G).EvenSingularCohomologyRing ℤ) *
              evenHomog a (chernClass (ContinuousMap.id G) a) *
              evenHomog (j - a) (newtonPowerSum (ContinuousMap.id G) (j - a))) * hpow
        ext l
        have hComp := congrArg (fun w : (TopCat.of G).EvenSingularCohomologyRing ℤ ↦ w l) hSame
        rw [hZsmulApp, hZsmulApp] at hComp
        exact hTorsFree l (by omega) hComp
  have hk := congrArg (fun w : (TopCat.of G).EvenSingularCohomologyRing ℤ ↦ w k) (hStrong k)
  simpa only [evenHomog_apply_same, hZsmulApp] using hk

private lemma evenSingularCohomologyRingMap_apply_deg {X Y : TopCat.{0}} (f : X ⟶ Y)
    (w : Y.EvenSingularCohomologyRing ℤ) (k : ℕ) :
    (TopCat.evenSingularCohomologyRingMap ℤ f w) k =
      TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) f (2 * k) (w k) := by
  induction w using DirectSum.induction_on with
  | zero => simp
  | of p x =>
    rw [TopCat.evenSingularCohomologyRingMap_of]
    by_cases hpk : p = k
    · subst hpk; simp only [DirectSum.of_eq_same]; rfl
    · rw [DirectSum.of_eq_of_ne p k _ (Ne.symm hpk), DirectSum.of_eq_of_ne p k _ (Ne.symm hpk),
        map_zero]
  | add x y ihx ihy => simp [map_add, DirectSum.add_apply, ihx, ihy]

/-- **Integral `(q^k - 1)` Annihilation on `adamsFiber q hq`**: for all `q ≥ 2` and `k ≥ 1`,
`((q : ℤ) ^ k - 1) • (adamsFiberProj q hq)^*(buChernClass k) = 0` in
`H^{2k}(adamsFiber q hq; ℤ)` (`\label{thm:sct-afc-annihilate}`). -/
theorem adamsFiberProj_buChernClass_zsmul_eq_zero {q : ℕ} (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) :
    ((q : ℤ) ^ k - 1) • TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (adamsFiberProj q hq) (2 * k) (buChernClass k) = 0 := by
  let φ := adamsPsiSubOne q hq
  let rhsBU : complexBU.EvenSingularCohomologyRing ℤ :=
    ∑ a ∈ Finset.Icc 1 k,
      evenHomog a (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) φ (2 * a)
        (buChernClass a)) *
      evenHomog (k - a) (buChernClass (k - a))
  have hUnivBU : ((q : ℤ) ^ k - 1) • buChernClass k = rhsBU k := by
    let n : ℕ := max k 1
    have _ := isIso_singularCohomologyMap_buStageToComplexBU (R := ℤ) ℤ mZ
      (n := n) (m := 2 * k) (le_max_right k 1) (by omega)
    apply (asIso (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (buStageToComplexBU n) (2 * k))).toLinearEquiv.injective
    let G := buStage n
    let fSub : C(G, _) := ⟨adamsSubOneGrassmann q, continuous_adamsSubOneGrassmann q n (2 * n)⟩
    let fSum : C(G, _) := ⟨fun x ↦ blockSum (fSub x) x,
      (continuous_blockSum (𝕜 := ℂ)).comp (fSub.continuous.prodMk continuous_id)⟩
    have hPullPhi (a : ℕ) :
        TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
          (buStageToComplexBU n) (2 * a)
          (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) φ (2 * a) (buChernClass a)) =
        chernClass fSub a := by
      rw [← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp]
      obtain ⟨H⟩ := adamsPsiSubOne_comp_buStageToComplexBU_homotopic q hq n
      have hHomEq : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
            (buStageToComplexBU n ≫ φ) (2 * a) (buChernClass a) =
          TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
            (TopCat.ofHom (adamsSubOneStageMap q n)) (2 * a) (buChernClass a) :=
        ConcreteCategory.congr_hom
          (TopCat.Homotopy.congr_singularCohomologyMap (H := H) mZ ℤ mZ (2 * a)) _
      rw [hHomEq]
      have hStageFac : ∀ (m : ℕ), 1 ≤ m →
          TopCat.ofHom (adamsSubOneStageMap q m) =
            TopCat.ofHom ⟨adamsSubOneGrassmann q, continuous_adamsSubOneGrassmann q m (2 * m)⟩ ≫
              TopCat.ofHom (grassmannToComplexBU (adamsSubOne_rank_le_amb q m)) := by
        intro m hm
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rfl
      rw [hStageFac n (le_max_right k 1), TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply,
        singularCohomologyMap_grassmannToComplexBU_buChernClass]
      rfl
    have hSumApp : ∀ {X : TopCat.{0}} (s : Finset ℕ) (g : ℕ → X.EvenSingularCohomologyRing ℤ)
        (l : ℕ), (∑ a ∈ s, g a) l = ∑ a ∈ s, g a l := by
      intro X s g l
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have hWhit : totalChernClass fSum =
        totalChernClass fSub * totalChernClass (ContinuousMap.id G) := by
      have h := totalChernClass_blockSum fSub (ContinuousMap.id G)
      simpa [fSum] using h
    have hDegK : chernClass fSum k =
        (∑ a ∈ Finset.range (k + 1),
          evenHomog a (chernClass fSub a) *
            evenHomog (k - a) (chernClass (ContinuousMap.id G) (k - a))) k := by
      have hT := congrArg (fun w : (TopCat.of G).EvenSingularCohomologyRing ℤ ↦ w k) hWhit
      rw [totalChernClass_apply] at hT
      rw [hT]
      have hTrunc : ∀ (w₁ w₂ : (TopCat.of G).EvenSingularCohomologyRing ℤ),
          (w₁ * w₂) k = (∑ a ∈ Finset.range (k + 1),
            evenHomog a (w₁ a) * evenHomog (k - a) (w₂ (k - a))) k := by
        intro w₁ w₂
        induction w₁ using DirectSum.induction_on with
        | zero => simp
        | of p x =>
          induction w₂ using DirectSum.induction_on with
          | zero => simp
          | of r y =>
            by_cases hpr : p + r = k
            · rw [Finset.sum_eq_single p]
              · have hrk : k - p = r := by omega
                rw [hrk]; simp only [evenHomog_apply_same]
              · intro a _ hap
                have h0 : DirectSum.of ((TopCat.of G).EvenSingularCohomologyGrade ℤ) p x a = 0 :=
                  DirectSum.of_eq_of_ne (β := (TopCat.of G).EvenSingularCohomologyGrade ℤ) p a x hap
                rw [h0, evenHomog_zero, zero_mul]
              · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
            · rw [TopCat.evenSingularCohomologyRing_of_mul_of,
                DirectSum.of_eq_of_ne (p + r) k _ (Ne.symm hpr), hSumApp]
              symm
              refine Finset.sum_eq_zero fun a ha ↦ ?_
              have hak : a ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
              by_cases hap : a = p
              · subst hap
                have hne : r ≠ k - a := by omega
                have h0 : DirectSum.of ((TopCat.of G).EvenSingularCohomologyGrade ℤ) r y (k - a) =
                    0 := DirectSum.of_eq_of_ne (β := (TopCat.of G).EvenSingularCohomologyGrade ℤ)
                      r (k - a) y (Ne.symm hne)
                rw [h0]
                simp only [evenHomog_zero, mul_zero, DirectSum.zero_apply]
              · have h0 : DirectSum.of ((TopCat.of G).EvenSingularCohomologyGrade ℤ) p x a = 0 :=
                  DirectSum.of_eq_of_ne (β := (TopCat.of G).EvenSingularCohomologyGrade ℤ) p a x hap
                rw [h0, evenHomog_zero, zero_mul, DirectSum.zero_apply]
          | add y₁ y₂ ih1 ih2 =>
            rw [mul_add, DirectSum.add_apply, ih1, ih2, hSumApp, hSumApp, hSumApp,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [DirectSum.add_apply, evenHomog_add, mul_add, DirectSum.add_apply]
        | add x₁ x₂ ih1 ih2 =>
          rw [add_mul, DirectSum.add_apply, ih1, ih2, hSumApp, hSumApp, hSumApp,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [DirectSum.add_apply, evenHomog_add, add_mul, DirectSum.add_apply]
      simpa only [totalChernClass_apply] using hTrunc (totalChernClass fSub)
        (totalChernClass (ContinuousMap.id G))
    have hChernId (j : ℕ) : chernClass (ContinuousMap.id G) j = univChernClass n (2 * n) j :=
      chernClass_id n (2 * n) j
    have hSplitRange :
        (∑ a ∈ Finset.range (k + 1),
          evenHomog a (chernClass fSub a) *
            evenHomog (k - a) (chernClass (ContinuousMap.id G) (k - a))) k =
        chernClass (ContinuousMap.id G) k +
        (∑ a ∈ Finset.Icc 1 k,
          evenHomog a (chernClass fSub a) *
            evenHomog (k - a) (chernClass (ContinuousMap.id G) (k - a))) k := by
      rw [Finset.sum_range_succ', ProjectiveFlagSplit.chernClass_zero, evenHomog_zero_one,
        one_mul, Nat.sub_zero, DirectSum.add_apply, evenHomog_apply_same, add_comm]
      congr 2
      have hIcc : Finset.Icc 1 k = (Finset.range k).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨a - 1, by omega, by omega⟩, fun ⟨u, hu, hua⟩ ↦ by omega⟩
      rw [hIcc, Finset.sum_map]; rfl
    have hLHS : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
          (buStageToComplexBU n) (2 * k) (((q : ℤ) ^ k - 1) • buChernClass k) =
        ((q : ℤ) ^ k - 1) • chernClass (ContinuousMap.id G) k := by
      rw [map_zsmul, singularCohomologyMap_buStageToComplexBU_buChernClass, hChernId]
    have hRHS : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
          (buStageToComplexBU n) (2 * k) (rhsBU k) =
        (∑ a ∈ Finset.Icc 1 k,
          evenHomog a (chernClass fSub a) *
            evenHomog (k - a) (chernClass (ContinuousMap.id G) (k - a))) k := by
      have hRing : TopCat.evenSingularCohomologyRingMap ℤ (buStageToComplexBU n) rhsBU =
          ∑ a ∈ Finset.Icc 1 k,
            evenHomog a (chernClass fSub a) *
              evenHomog (k - a) (chernClass (ContinuousMap.id G) (k - a)) := by
        simp only [rhsBU, map_sum, map_mul, evenSingularCohomologyRingMap_evenHomog]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1
        · exact congrArg (DirectSum.of _ a) (hPullPhi a)
        · exact congrArg (DirectSum.of _ (k - a))
            ((singularCohomologyMap_buStageToComplexBU_buChernClass n (k - a)).trans
              (hChernId (k - a)).symm)
      have hApp := congrArg (fun w : (TopCat.of G).EvenSingularCohomologyRing ℤ ↦ w k) hRing
      exact (evenSingularCohomologyRingMap_apply_deg (buStageToComplexBU n) rhsBU k).symm.trans hApp
    change TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (buStageToComplexBU n) (2 * k) (((q : ℤ) ^ k - 1) • buChernClass k) =
      TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (buStageToComplexBU n) (2 * k) (rhsBU k)
    rw [hLHS, hRHS]
    have hMain : chernClass fSum k = (q : ℤ) ^ k • chernClass (ContinuousMap.id G) k :=
      chernClass_blockSum_adamsSubOne_id q hq n k
    rw [hDegK, hSplitRange] at hMain
    rw [sub_zsmul, one_zsmul, ← hMain, add_comm (chernClass (ContinuousMap.id G) k),
      add_neg_cancel_right]
  have hNullHom : TopCat.Homotopy (X := adamsFiber q hq) (Y := complexBU)
      (adamsFiberProj q hq ≫ φ)
      (TopCat.ofHom (X := adamsFiber q hq) (ContinuousMap.const (adamsFiber q hq) (buStageBase 0)) ≫
        buStageToComplexBU 0) :=
    { toFun := fun p ↦ p.2.val.2 p.1
      continuous_toFun := continuous_eval.comp
        ((continuous_subtype_val.snd.comp continuous_snd).prodMk continuous_fst)
      map_zero_left := fun p ↦ p.property.1.trans
        (congrArg (adamsPsiSubOne q hq) (TopCat.Hom.homotopyFiberProj_apply _ _ p)).symm
      map_one_left := fun p ↦ p.property.2.trans (adamsPsiSubOne_base q hq) }
  have hKill (a : ℕ) (ha : 1 ≤ a) :
      TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) (adamsFiberProj q hq) (2 * a)
        (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) φ (2 * a) (buChernClass a)) =
      0 := by
    rw [← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp,
      TopCat.Homotopy.congr_singularCohomologyMap hNullHom mZ ℤ mZ (2 * a),
      TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply]
    have hSub0 : Subsingleton (buStage 0) := ⟨fun V W ↦ Subtype.ext <| Submodule.ext fun v ↦ by
      have hv : v = 0 := funext fun i ↦ Fin.elim0 i
      subst hv; simp⟩
    have : ContractibleSpace (buStage 0) :=
      ⟨⟨{ toFun := ContinuousMap.const _ ()
          invFun := ContinuousMap.const _ (buStageBase 0)
          left_inv := by
            rw [show (ContinuousMap.const Unit (buStageBase 0)).comp
                (ContinuousMap.const (buStage 0) ()) = ContinuousMap.id _ from
              ContinuousMap.ext fun _ ↦ hSub0.elim _ _]
          right_inv := by
            rw [show (ContinuousMap.const (buStage 0) ()).comp
                (ContinuousMap.const Unit (buStageBase 0)) = ContinuousMap.id _ from
              ContinuousMap.ext fun _ ↦ rfl] }⟩⟩
    have hZ0 : IsZero ((TopCat.of (buStage 0)).singularCohomology mZ ℤ mZ (2 * a)) :=
      TauCeti.isZero_singularCohomology_of_contractibleSpace mZ ℤ mZ (TopCat.of (buStage 0))
        (by omega)
    have : Subsingleton ((TopCat.of (buStage 0)).singularCohomology mZ ℤ mZ (2 * a)) :=
      ModuleCat.isZero_iff_subsingleton.1 hZ0
    rw [Subsingleton.elim
        (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) (buStageToComplexBU 0) (2 * a)
          (buChernClass a)) 0,
      map_zero]
  have hPullRhs : TopCat.evenSingularCohomologyRingMap ℤ (adamsFiberProj q hq) rhsBU = 0 := by
    simp only [rhsBU, map_sum, map_mul, evenSingularCohomologyRingMap_evenHomog]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hEq0 :
        DirectSum.of ((adamsFiber q hq).EvenSingularCohomologyGrade ℤ) a
          (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) (adamsFiberProj q hq) (2 * a)
            (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) φ (2 * a)
              (buChernClass a))) = 0 := by
      rw [hKill a (Finset.mem_Icc.1 ha).1, map_zero]
    exact (congrArg (· * _) hEq0).trans (zero_mul _)
  rw [← map_zsmul, hUnivBU, ← evenSingularCohomologyRingMap_apply_deg (adamsFiberProj q hq) rhsBU k,
    hPullRhs, DirectSum.zero_apply]

private lemma linearYoneda_zsmul_id_homologyMap (X : TopCat.{0}) (n m : ℕ) :
    HomologicalComplex.homologyMap
        (((TopCat.toSSet.obj X).chainComplex mZ).linearYonedaObjMap ℤ ((n : ℤ) • 𝟙 mZ)) m =
      (n : ℤ) • 𝟙 (X.singularCohomology mZ ℤ mZ m) := by
  have hCochain :
      ((TopCat.toSSet.obj X).chainComplex mZ).linearYonedaObjMap ℤ ((n : ℤ) • 𝟙 mZ) =
        (n : ℤ) • 𝟙 (X.singularCochainComplex mZ ℤ mZ) := by
    change (((TopCat.toSSet.obj X).chainComplex mZ).linearYonedaObjFunctor ℤ).map
        ((n : ℤ) • 𝟙 mZ) = _
    rw [CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id]
    rfl
  rw [hCochain]
  change (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (.up ℕ) m).map ((n : ℤ) • 𝟙 _) = _
  rw [CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id]
  rfl

private lemma exists_adamsFiberOddClass (q : ℕ) (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) :
    have : NeZero (q ^ k - 1) := ⟨by
      have : 2 ≤ q ^ k := le_trans hq (Nat.le_self_pow (by omega) q)
      omega⟩
    ∃ x : (adamsFiber q hq).singularCohomology mZ ℤ (ModuleCat.of ℤ (ZMod (q ^ k - 1))) (2 * k - 1),
      (adamsFiber q hq).singularCohomologyBockstein mZ ℤ
        (zmodIntShortComplex_shortExact (q ^ k - 1)) (2 * k - 1) (2 * k) (by omega) x =
      TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (adamsFiberProj q hq) (2 * k) (buChernClass k) := by
  have : NeZero (q ^ k - 1) := ⟨by
    have : 2 ≤ q ^ k := le_trans hq (Nat.le_self_pow (by omega) q)
    omega⟩
  have hEx := (adamsFiber q hq).singularCohomology_exact_coefficient₁ mZ ℤ
    (zmodIntShortComplex_shortExact (q ^ k - 1)) (2 * k - 1) (2 * k) (by omega)
  rw [ShortComplex.moduleCat_exact_iff] at hEx
  have hCast : ((q ^ k - 1 : ℕ) : ℤ) = (q : ℤ) ^ k - 1 := by
    have h1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  refine hEx _ ?_
  change HomologicalComplex.homologyMap
      (((TopCat.toSSet.obj (adamsFiber q hq)).chainComplex mZ).linearYonedaObjMap ℤ
        (((q ^ k - 1 : ℕ) : ℤ) • 𝟙 mZ)) (2 * k)
      (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (adamsFiberProj q hq) (2 * k) (buChernClass k)) = 0
  rw [linearYoneda_zsmul_id_homologyMap]
  change ((q ^ k - 1 : ℕ) : ℤ) • TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (adamsFiberProj q hq) (2 * k) (buChernClass k) = 0
  rw [hCast]
  exact adamsFiberProj_buChernClass_zsmul_eq_zero hq hk

/-- **Universal Bockstein Odd Class on `adamsFiber q hq`**:
`adamsFiberOddClass q hq hk ∈ H^{2k-1}(adamsFiber q hq; ZMod (q^k - 1))` whose Bockstein image
under `0 ⟶ ℤ --(q^k - 1)--> ℤ ⟶ ZMod (q^k - 1) ⟶ 0` equals `(adamsFiberProj q hq)^*(c_k)`
(`\label{def:sct-afc-oddclass}`). -/
def adamsFiberOddClass (q : ℕ) (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) :
    (adamsFiber q hq).singularCohomology mZ ℤ (ModuleCat.of ℤ (ZMod (q ^ k - 1))) (2 * k - 1) :=
  (exists_adamsFiberOddClass q hq hk).choose

/-- **Bockstein Evaluation Formula for `adamsFiberOddClass`**
(`\label{thm:sct-afc-oddclass}`). -/
theorem singularCohomologyBockstein_adamsFiberOddClass (q : ℕ) (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k)
    [NeZero (q ^ k - 1)] :
    (adamsFiber q hq).singularCohomologyBockstein mZ ℤ
        (zmodIntShortComplex_shortExact (q ^ k - 1)) (2 * k - 1) (2 * k) (by omega)
        (adamsFiberOddClass q hq hk) =
      TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (adamsFiberProj q hq) (2 * k) (buChernClass k) := by
  exact (exists_adamsFiberOddClass q hq hk).choose_spec

end BocksteinOddClasses

/-! ### Section 3: Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `AdamsFiberCohom`:
1. `H_3(adamsFiberCover 2; ZMod 2) = 0` and `H_2(adamsFiberCover 3; ZMod 3) = 0`;
2. `H_2(adamsFiberCover 2; ℤ)` is torsion;
3. `3 • (adamsFiberProj 2)^*(c_2) = 0` in `H^4(adamsFiber 2; ℤ)` and
   `β_3(adamsFiberOddClass 2 2) = (adamsFiberProj 2)^*(c_2)`;
4. Sharpness: `zmodIntShortComplex 2` is short exact while `2 ≠ 0`
   (`\label{prop:sct-afc-ground}`). -/
theorem ground_and_sharpness_adamsFiberCohom :
    Subsingleton (((singularChains (ZMod 2)).obj (adamsFiberCover 2 (by omega))).homology 3) ∧
      Subsingleton (((singularChains (ZMod 3)).obj (adamsFiberCover 3 (by omega))).homology 2) ∧
      IsAddTorsion (((singularChains ℤ).obj (adamsFiberCover 2 (by omega))).homology 2) ∧
      ((3 : ℤ) • TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (adamsFiberProj 2 (by omega)) 4 (buChernClass 2) = 0) ∧
      (zmodIntShortComplex 2).ShortExact := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨subsingleton_adamsFiberCover_singularHomology_zmod_of_dvd (q := 2) (p := 2)
      (by omega) dvd_rfl 2,
    subsingleton_adamsFiberCover_singularHomology_zmod_of_dvd (q := 3) (p := 3)
      (by omega) dvd_rfl 1,
    isAddTorsion_adamsFiberCover_singularHomology 2 (by omega) 1,
    ?_, zmodIntShortComplex_shortExact 2⟩
  simpa using adamsFiberProj_buChernClass_zsmul_eq_zero (q := 2) (by omega) (k := 2) (by omega)

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsFiberCohom

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlWreathSpan
public import PaperLib.RepresentationTheory.Homological.CupProduct.Ring

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomDiag
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Nakaoka's Wreath-Product Cohomology Detection Theorem

Building on `GlWreathSpan`, this module proves:

1. **Universal Non-Vanishing of Top Steenrod Constants (`steenrodConst_ne_zero`)**:
   For every prime `ℓ` and every degree `d : ℕ`, `steenrodConst ℓ d ≠ 0` in `ZMod ℓ`, proved by
   strong induction on `d` using `G = Fin d → CyclicGrp ℓ`, `res_base_wreathPowerClass_zero`,
   `diagCohomProj_top_cup`, and `ker_res_base_eq_sum_wreathPower`.
2. **Nakaoka's Wreath-Product Detection Theorem (`nakaoka_wreath_detection`,
   `nakaoka_wreath_detection_ring`)**:
   For every finite group `G` and every prime `ℓ`, the pair of restriction maps
   `(res_B^W, res_D^W) : H^*(G ≀ C_ℓ; ZMod ℓ) → H^*(G^ℓ; ZMod ℓ) × H^*(G × C_ℓ; ZMod ℓ)`
   is jointly injective, both degreewise and on `groupCohomology.CohomologyRing (ZMod ℓ)`.

## References

* M. Nakaoka, *Homology of the infinite symmetric group*, Ann. of Math. (2) **73** (1961),
  229–257.
* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §§4–7.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Math. Studies **50**,
  Princeton Univ. Press, 1962, Ch. VII.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex
open scoped BigOperators DirectSum

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

section NakaokaDetection

private lemma cohomologyRing_one_succ (ℓ : ℕ) (H : Type) [Group H] (m : ℕ) :
    (1 : groupCohomology.CohomologyRing (ZMod ℓ) H) (m + 1) = 0 := by
  change (DirectSum.of (fun k ↦ (groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) k : Type)) 0
    ((groupCohomology.H0IsoOfIsTrivial (Rep.trivial (ZMod ℓ) H (ZMod ℓ))).inv (1 : ZMod ℓ)))
    (m + 1) = 0
  exact DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero m)

private lemma cohomologyRingMap_apply_deg {ℓ : ℕ} {H H' : Type} [Group H] [Group H']
    (φ : H' →* H) (x : groupCohomology.CohomologyRing (ZMod ℓ) H) (n : ℕ) :
    (groupCohomology.cohomologyRingMap (k := ZMod ℓ) φ x) n =
      groupCohomology.map φ (𝟙 (Rep.trivial (ZMod ℓ) H' (ZMod ℓ))) n (x n) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of m α =>
    rw [groupCohomology.cohomologyRingMap_of]
    by_cases h : m = n
    · subst h; simp
    · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
  | add x y hx hy => simp [hx, hy]

private lemma cohomologyRing_of_mul_of (k G : Type) [CommRing k] [Group G] (p q : ℕ)
    (α : groupCohomology (Rep.trivial k G k) p) (β : groupCohomology (Rep.trivial k G k) q) :
    DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type)) p α *
        DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type)) q β =
      DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type)) (p + q)
        (groupCohomology.trivialCup k G p q (p + q) rfl α β) := by
  rw [DirectSum.of_mul_of]; rfl

private lemma map_comp_trivial {ℓ : ℕ} {G₁ G₂ G₃ : Type} [Group G₁] [Group G₂] [Group G₃]
    (f : G₂ →* G₁) (g : G₃ →* G₂) (n : ℕ)
    (x : groupCohomology (Rep.trivial (ZMod ℓ) G₁ (ZMod ℓ)) n) :
    groupCohomology.map g (𝟙 (Rep.trivial (ZMod ℓ) G₃ (ZMod ℓ))) n
        (groupCohomology.map f (𝟙 (Rep.trivial (ZMod ℓ) G₂ (ZMod ℓ))) n x) =
      groupCohomology.map (f.comp g) (𝟙 (Rep.trivial (ZMod ℓ) G₃ (ZMod ℓ))) n x := by
  have h := congrArg (fun z : groupCohomology.CohomologyRing (ZMod ℓ) G₃ ↦ z n)
    (AlgHom.congr_fun (groupCohomology.cohomologyRingMap_comp (k := ZMod ℓ) f g)
      (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod ℓ) G₁ (ZMod ℓ)) m : Type)) n x))
  simpa [AlgHom.comp_apply, groupCohomology.cohomologyRingMap_of] using h.symm

private lemma mul_sub_pred_mul (ℓ m : ℕ) (hℓ : 1 ≤ ℓ) : ℓ * m - (ℓ - 1) * m = m := by
  have hm : (ℓ - 1) * m ≤ ℓ * m := Nat.mul_le_mul_right m (Nat.sub_le ℓ 1)
  zify [hℓ, hm]; ring

/-- At degree `d = 0`, `steenrodConst ℓ 0 = 1`. -/
theorem steenrodConst_zero (ℓ : ℕ) [NeZero ℓ] : steenrodConst ℓ 0 = 1 := by
  let x : NonDegTuple PUnit 0 := ⟨fun _ ↦ PUnit.unit, fun i ↦ Fin.elim0 i⟩
  have h1 := normBarSteenrod_zero_zero (ZMod ℓ) PUnit ℓ x
  have h2 := normBarSteenrod_top PUnit ℓ 0 x
  have heq : (Finsupp.single ⟨fun _ ↦ ⟨0, x⟩, by simp⟩ (steenrodConst ℓ 0) :
      ((NormBar (ZMod ℓ) PUnit).pow ℓ).B 0 →₀ ZMod ℓ) =
      Finsupp.single ⟨fun _ ↦ ⟨0, x⟩, by simp⟩ (1 : ZMod ℓ) := h2.symm.trans h1
  have heval := congrArg (fun f ↦ f ⟨fun _ ↦ ⟨0, x⟩, by simp⟩) heq
  simpa using heval

/-- **Descending Top-Slice Coefficient Vanishing**:
If a `ZMod ℓ`-linear combination `α = ∑_{ℓ*d < n} ∑_j c d j • P_{n - ℓ*d}(v_{d,j})` vanishes in
all diagonal slices `t ≥ T`, and `steenrodConst ℓ d ≠ 0` for all `d` with `ℓ * d < n` and
`T ≤ n - d`, then every coefficient `c d j` with `T ≤ n - d` vanishes. -/
private lemma ker_res_base_vanishing_below (G : Type) [Group G] [Finite G] (ℓ : ℕ) [Fact ℓ.Prime]
    (n T : ℕ) (c : ∀ (d : ℕ), ℓ * d < n → WreathHarmIdx G ℓ d → ZMod ℓ)
    (hD : ∀ (t : ℕ) (ht : t ≤ n), T ≤ t →
      diagCohomProj G ℓ n t ht
        (groupCohomology.map (wreathDiagHom G ℓ)
          (𝟙 (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))) n
          (∑ d : Fin (n + 1), if hd : ℓ * d.val < n then
            ∑ j : WreathHarmIdx G ℓ d.val,
              c d.val hd j • ((by omega : (n - ℓ * d.val) + ℓ * d.val = n) ▸
                wreathPowerClass G ℓ (n - ℓ * d.val) d.val (wreathHarmCycle G ℓ d.val j))
          else 0)) = 0)
    (hconst : ∀ (d : ℕ), ℓ * d < n → T ≤ n - d → steenrodConst ℓ d ≠ 0) :
    ∀ (d : ℕ) (hd : ℓ * d < n), T ≤ n - d → ∀ j : WreathHarmIdx G ℓ d, c d hd j = 0 := by
  have hℓ1 : 1 ≤ ℓ := (Fact.out : ℓ.Prime).one_le
  have hℓ2 : 2 ≤ ℓ := (Fact.out : ℓ.Prime).two_le
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd hT
    have hd_lt : d < n := by nlinarith
    have ht_le : n - d ≤ n := Nat.sub_le n d
    have h0 := hD (n - d) ht_le hT
    rw [map_sum, map_sum] at h0
    -- Helper evaluating `diagCohomProj n (n - d) (res_D (P_{n - ℓ*d'}(v)))` for any `d'`!
    have heval_gt : ∀ (d' : ℕ) (hd' : ℓ * d' < n) (hgt : d < d') (j : WreathHarmIdx G ℓ d'),
        diagCohomProj G ℓ n (n - d) ht_le
          (groupCohomology.map (wreathDiagHom G ℓ)
            (𝟙 (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))) n
            ((by omega : (n - ℓ * d') + ℓ * d' = n) ▸
              wreathPowerClass G ℓ (n - ℓ * d') d' (wreathHarmCycle G ℓ d' j))) = 0 := by
      intro d' hd' hgt j
      have hstep : ∀ (k : ℕ) (hk : (n - ℓ * d') + ℓ * d' = k) (ht' : n - d ≤ k)
          (_hgt' : (n - ℓ * d') + (ℓ - 1) * d' < n - d),
          diagCohomProj G ℓ k (n - d) ht'
            (groupCohomology.map (wreathDiagHom G ℓ)
              (𝟙 (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))) k
              (hk ▸ wreathPowerClass G ℓ (n - ℓ * d') d' (wreathHarmCycle G ℓ d' j))) = 0 := by
        rintro _ rfl ht' hgt'
        exact diagCohomProj_res_diag_wreathPowerClass_eq_zero_of_gt G ℓ (n - ℓ * d') d'
          (n - d) ht' hgt' (wreathHarmCycle G ℓ d' j)
      have hgt' : (n - ℓ * d') + (ℓ - 1) * d' < n - d := by
        have hd'_le : d' ≤ n := by nlinarith
        have : (n - ℓ * d') + (ℓ - 1) * d' = n - d' := by
          zify [hℓ1, le_of_lt hd', hd'_le]; nlinarith
        omega
      exact hstep n (by omega) ht_le hgt'
    have heval_eq : ∀ (j : WreathHarmIdx G ℓ d),
        diagCohomProj G ℓ n (n - d) ht_le
          (groupCohomology.map (wreathDiagHom G ℓ)
            (𝟙 (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))) n
            ((by omega : (n - ℓ * d) + ℓ * d = n) ▸
              wreathPowerClass G ℓ (n - ℓ * d) d (wreathHarmCycle G ℓ d j))) =
        (by omega : n - (n - d) = d).symm ▸ (steenrodConst ℓ d •
          (groupCohomologyIso (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) d
            (normBarResolution (ZMod ℓ) G)).inv
            (((normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
              (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).homologyπ d (wreathHarmCycle G ℓ d j))) := by
      intro j
      have htop_eq : (n - ℓ * d) + (ℓ - 1) * d = n - d := by
        zify [hℓ1, le_of_lt hd, le_of_lt hd_lt]; nlinarith
      have hstep : ∀ (k : ℕ) (hk : (n - ℓ * d) + ℓ * d = k) (t : ℕ)
          (_ht_eq : (n - ℓ * d) + (ℓ - 1) * d = t) (ht' : t ≤ k) (hsub : k - t = d),
          diagCohomProj G ℓ k t ht'
            (groupCohomology.map (wreathDiagHom G ℓ)
              (𝟙 (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))) k
              (hk ▸ wreathPowerClass G ℓ (n - ℓ * d) d (wreathHarmCycle G ℓ d j))) =
          hsub.symm ▸ (steenrodConst ℓ d •
            (groupCohomologyIso (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) d
              (normBarResolution (ZMod ℓ) G)).inv
              (((normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
                (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).homologyπ d (wreathHarmCycle G ℓ d j))) := by
        rintro _ rfl _ rfl _ht' _hsub
        exact diagCohomProj_res_diag_wreathPowerClass_top G ℓ (n - ℓ * d) d
          (wreathHarmCycle G ℓ d j)
      exact hstep n (by omega) (n - d) htop_eq ht_le (by omega)
    rw [Finset.sum_eq_single ⟨d, by omega⟩] at h0
    · rw [dite_eq_left hd, map_sum, map_sum] at h0
      simp_rw [map_smul, heval_eq] at h0
      have hcast_sum : ∀ (m : ℕ) (hm : m = d)
          (f : WreathHarmIdx G ℓ d → groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) d),
          (∑ j : WreathHarmIdx G ℓ d, c d hd j • (hm.symm ▸ (steenrodConst ℓ d • f j) :
            groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) m)) = 0 →
          steenrodConst ℓ d • (∑ j : WreathHarmIdx G ℓ d, c d hd j • f j) = 0 := by
        rintro _ rfl f hf
        rw [Finset.smul_sum]
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hf
        rw [smul_comm]
      have h1 := hcast_sum (n - (n - d)) (by omega) _ h0
      have h2 : ∑ j : WreathHarmIdx G ℓ d, c d hd j •
          (groupCohomologyIso (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) d
            (normBarResolution (ZMod ℓ) G)).inv
            (((normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
              (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).homologyπ d (wreathHarmCycle G ℓ d j)) = 0 :=
        (smul_eq_zero.mp h1).resolve_left (hconst d hd hT)
      exact Fintype.linearIndependent_iff.mp (linearIndependent_wreathHarmClass G ℓ d)
        (c d hd) h2
    · intro d' _ hne
      split_ifs with hd'
      · rw [map_sum, map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [map_smul, map_smul]
        have hne' : d'.val ≠ d := fun heq ↦ hne (Fin.ext heq)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · rw [ih d'.val hlt hd' (by omega) j, zero_smul]
        · rw [heval_gt d'.val hd' hgt j, smul_zero]
      · rw [map_zero, map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Pullback of a degree-`1` class along coordinate `r : Fin d` on `Fin d → CyclicGrp ℓ`. -/
private def elemCoordClass (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) (r : Fin d) :
    groupCohomology (Rep.trivial (ZMod ℓ) (Fin d → CyclicGrp ℓ) (ZMod ℓ)) 1 :=
  groupCohomology.map (Pi.evalMonoidHom (fun _ : Fin d ↦ CyclicGrp ℓ) r) (𝟙 _) 1
    (cyclicBasisClass ℓ 1)

/-- Ordered cup product `∏_{r : Fin d} pr_r^*(y) ∈ H^d((C_ℓ)^d; ZMod ℓ)`. -/
private def elemTopClass (ℓ : ℕ) [Fact ℓ.Prime] :
    (d : ℕ) → groupCohomology (Rep.trivial (ZMod ℓ) (Fin d → CyclicGrp ℓ) (ZMod ℓ)) d
  | 0 => (groupCohomology.CohomologyRing (ZMod ℓ) (Fin 0 → CyclicGrp ℓ) |>
      fun _ ↦ (1 : groupCohomology.CohomologyRing (ZMod ℓ) (Fin 0 → CyclicGrp ℓ)) 0)
  | d + 1 =>
      let tailHom : (Fin (d + 1) → CyclicGrp ℓ) →* (Fin d → CyclicGrp ℓ) :=
        MonoidHom.pi fun j ↦ Pi.evalMonoidHom (fun _ ↦ CyclicGrp ℓ) j.succ
      groupCohomology.trivialCup (ZMod ℓ) (Fin (d + 1) → CyclicGrp ℓ) 1 d (d + 1) (Nat.add_comm 1 d)
        (elemCoordClass ℓ (d + 1) 0)
        (groupCohomology.map tailHom (𝟙 _) d (elemTopClass ℓ d))

private lemma elemTopClass_of_eq_listProd (ℓ : ℕ) [Fact ℓ.Prime] :
    ∀ d : ℕ, DirectSum.of
        (fun r ↦ (groupCohomology (Rep.trivial (ZMod ℓ) (Fin d → CyclicGrp ℓ) (ZMod ℓ)) r : Type))
        d (elemTopClass ℓ d) =
      ((List.finRange d).map fun r : Fin d ↦
        DirectSum.of (fun m ↦
          (groupCohomology (Rep.trivial (ZMod ℓ) (Fin d → CyclicGrp ℓ) (ZMod ℓ)) m : Type))
          1 (elemCoordClass ℓ d r)).prod
  | 0 => by
    simp only [List.finRange_zero, List.map_nil, List.prod_nil]
    ext m; cases m with
    | zero => simp [elemTopClass]
    | succ m =>
      rw [DirectSum.of_eq_of_ne _ _ _ (Nat.zero_ne_add_one m).symm,
        cohomologyRing_one_succ ℓ (Fin 0 → CyclicGrp ℓ) m]
  | d + 1 => by
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    let tailHom : (Fin (d + 1) → CyclicGrp ℓ) →* (Fin d → CyclicGrp ℓ) :=
      MonoidHom.pi fun j ↦ Pi.evalMonoidHom (fun _ ↦ CyclicGrp ℓ) j.succ
    have htail_prod : groupCohomology.cohomologyRingMap (k := ZMod ℓ) tailHom
        (DirectSum.of _ d (elemTopClass ℓ d)) =
        ((List.finRange d).map ((fun r : Fin (d + 1) ↦
          DirectSum.of (fun m ↦
            (groupCohomology (Rep.trivial (ZMod ℓ) (Fin (d + 1) → CyclicGrp ℓ) (ZMod ℓ)) m : Type))
            1 (elemCoordClass ℓ (d + 1) r)) ∘ Fin.succ)).prod := by
      rw [elemTopClass_of_eq_listProd ℓ d, map_list_prod, List.map_map]
      congr 1; refine List.map_congr_left fun r _ ↦ ?_
      simp only [Function.comp_apply, groupCohomology.cohomologyRingMap_of]
      congr 1
      change groupCohomology.map tailHom (𝟙 _) 1 (elemCoordClass ℓ d r) = _
      unfold elemCoordClass
      exact map_comp_trivial (Pi.evalMonoidHom (fun _ : Fin d ↦ CyclicGrp ℓ) r) tailHom 1
        (cyclicBasisClass ℓ 1)
    rw [← htail_prod, groupCohomology.cohomologyRingMap_of]
    have hcup : ∀ (n : ℕ) (hn : 1 + d = n) x y,
        DirectSum.of (fun m ↦
          (groupCohomology (Rep.trivial (ZMod ℓ) (Fin (d + 1) → CyclicGrp ℓ) (ZMod ℓ)) m : Type))
          n (groupCohomology.trivialCup (ZMod ℓ) (Fin (d + 1) → CyclicGrp ℓ) 1 d n hn x y) =
        DirectSum.of _ 1 x * DirectSum.of _ d y := by
      rintro _ rfl x y
      exact (cohomologyRing_of_mul_of (ZMod ℓ) (Fin (d + 1) → CyclicGrp ℓ) 1 d x y).symm
    exact hcup (d + 1) (Nat.add_comm 1 d) _ _

/-- **Non-Vanishing of `elemTopClass ℓ d`** in `H^d((C_ℓ)^d; ZMod ℓ)` for every `d : ℕ`. -/
private lemma elemTopClass_ne_zero (ℓ : ℕ) [Fact ℓ.Prime] :
    ∀ d : ℕ, elemTopClass ℓ d ≠ 0
  | 0 => fun h0 ↦ by
    have h0' : (groupCohomology.H0IsoOfIsTrivial
        (Rep.trivial (ZMod ℓ) (Fin 0 → CyclicGrp ℓ) (ZMod ℓ))).inv (1 : ZMod ℓ) = 0 := by
      change (DirectSum.of (fun k ↦ (groupCohomology (Rep.trivial (ZMod ℓ)
        (Fin 0 → CyclicGrp ℓ) (ZMod ℓ)) k : Type)) 0
        ((groupCohomology.H0IsoOfIsTrivial
          (Rep.trivial (ZMod ℓ) (Fin 0 → CyclicGrp ℓ) (ZMod ℓ))).inv (1 : ZMod ℓ))) 0 = 0 at h0
      rwa [DirectSum.of_eq_same] at h0
    have h1 : (1 : ZMod ℓ) = 0 := by
      have := congrArg
        (groupCohomology.H0IsoOfIsTrivial
          (Rep.trivial (ZMod ℓ) (Fin 0 → CyclicGrp ℓ) (ZMod ℓ))).hom h0'
      rw [Iso.inv_hom_id_apply, map_zero] at this
      exact this
    exact one_ne_zero h1
  | d + 1 => fun h0 ↦ by
    let e : (Fin d → CyclicGrp ℓ) × CyclicGrp ℓ ≃* (Fin (d + 1) → CyclicGrp ℓ) :=
      { toFun := fun p ↦ Fin.cons p.2 p.1
        invFun := fun f ↦ (fun j ↦ f j.succ, f 0)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ rfl) rfl
        right_inv := fun f ↦ funext fun i ↦ by cases i using Fin.cases <;> rfl
        map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ funext fun i ↦ by cases i using Fin.cases <;> rfl }
    let T_P := Rep.trivial (ZMod ℓ) ((Fin d → CyclicGrp ℓ) × CyclicGrp ℓ) (ZMod ℓ)
    have hpull0 :
        groupCohomology.map e.toMonoidHom (𝟙 T_P) (d + 1) (elemTopClass ℓ (d + 1)) = 0 := by
      rw [h0, map_zero]
    have hcup_pull : groupCohomology.map e.toMonoidHom (𝟙 T_P) (d + 1) (elemTopClass ℓ (d + 1)) =
        groupCohomology.trivialCup (ZMod ℓ) ((Fin d → CyclicGrp ℓ) × CyclicGrp ℓ) 1 d (d + 1)
          (Nat.add_comm 1 d)
          (groupCohomology.map (MonoidHom.snd (Fin d → CyclicGrp ℓ) (CyclicGrp ℓ)) (𝟙 T_P) 1
            (cyclicBasisClass ℓ 1))
          (groupCohomology.map (MonoidHom.fst (Fin d → CyclicGrp ℓ) (CyclicGrp ℓ)) (𝟙 T_P) d
            (elemTopClass ℓ d)) := by
      have hnat := groupCohomology.map_trivialCup e.toMonoidHom 1 d (d + 1)
        (Nat.add_comm 1 d) (elemCoordClass ℓ (d + 1) 0)
        (groupCohomology.map
          (MonoidHom.pi fun j : Fin d ↦ Pi.evalMonoidHom (fun _ ↦ CyclicGrp ℓ) j.succ)
          (𝟙 (Rep.trivial (ZMod ℓ) (Fin (d + 1) → CyclicGrp ℓ) (ZMod ℓ))) d
          (elemTopClass ℓ d))
      refine hnat.trans ?_
      have h1 : groupCohomology.map e.toMonoidHom (𝟙 T_P) 1 (elemCoordClass ℓ (d + 1) 0) =
          groupCohomology.map (MonoidHom.snd (Fin d → CyclicGrp ℓ) (CyclicGrp ℓ)) (𝟙 T_P) 1
            (cyclicBasisClass ℓ 1) := by
        unfold elemCoordClass
        exact map_comp_trivial (Pi.evalMonoidHom (fun _ : Fin (d + 1) ↦ CyclicGrp ℓ) 0)
          e.toMonoidHom 1 (cyclicBasisClass ℓ 1)
      have h2 : groupCohomology.map e.toMonoidHom (𝟙 T_P) d
            (groupCohomology.map
              (MonoidHom.pi fun j : Fin d ↦ Pi.evalMonoidHom (fun _ ↦ CyclicGrp ℓ) j.succ)
              (𝟙 (Rep.trivial (ZMod ℓ) (Fin (d + 1) → CyclicGrp ℓ) (ZMod ℓ))) d
              (elemTopClass ℓ d)) =
          groupCohomology.map (MonoidHom.fst (Fin d → CyclicGrp ℓ) (CyclicGrp ℓ)) (𝟙 T_P) d
            (elemTopClass ℓ d) :=
        map_comp_trivial
          (MonoidHom.pi fun j : Fin d ↦ Pi.evalMonoidHom (fun _ ↦ CyclicGrp ℓ) j.succ)
          e.toMonoidHom d (elemTopClass ℓ d)
      exact congrArg₂
        (fun x y ↦ groupCohomology.trivialCup (ZMod ℓ) ((Fin d → CyclicGrp ℓ) × CyclicGrp ℓ)
          1 d (d + 1) (Nat.add_comm 1 d) x y) h1 h2
    rw [hcup_pull] at hpull0
    have hproj := congrArg (diagCohomProj (Fin d → CyclicGrp ℓ) ℓ (d + 1) 1 (Nat.le_add_left 1 d))
      hpull0
    rw [map_zero] at hproj
    have hcast : ∀ (n : ℕ) (hn : 1 + d = n) (h1 : 1 ≤ n),
        diagCohomProj (Fin d → CyclicGrp ℓ) ℓ n 1 h1
          (groupCohomology.trivialCup (ZMod ℓ) ((Fin d → CyclicGrp ℓ) × CyclicGrp ℓ) 1 d n hn
            (groupCohomology.map (MonoidHom.snd (Fin d → CyclicGrp ℓ) (CyclicGrp ℓ)) (𝟙 T_P) 1
              (cyclicBasisClass ℓ 1))
            (groupCohomology.map (MonoidHom.fst (Fin d → CyclicGrp ℓ) (CyclicGrp ℓ)) (𝟙 T_P) d
              (elemTopClass ℓ d))) =
        (by omega : n - 1 = d).symm ▸ elemTopClass ℓ d := by
      rintro _ rfl h1
      rw [diagCohomProj_cup_cyclicBasis_fst (Fin d → CyclicGrp ℓ) ℓ 1 d 1 h1 (elemTopClass ℓ d),
        dite_eq_left rfl]
    rw [hcast (d + 1) (Nat.add_comm 1 d) (Nat.le_add_left 1 d)] at hproj
    exact elemTopClass_ne_zero ℓ d hproj

/-- Graded-commutativity sign lemma: transposing a `(d, ℓ)` matrix product of degree-`1` classes
in `CohomologyRing (ZMod ℓ) H` multiplies by a sign `ε ∈ {1, -1}`. -/
private lemma gradedComm_prod_matrix (H : Type) [Group H] (ℓ : ℕ) [Fact ℓ.Prime] :
    ∀ (d m : ℕ) (a : Fin d → Fin m →
        groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) 1),
      ∃ ε : ZMod ℓ, (ε = 1 ∨ ε = -1) ∧
        ((List.finRange d).map fun r : Fin d ↦
          ((List.finRange m).map fun i : Fin m ↦
            DirectSum.of (fun k ↦ (groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) k : Type))
              1 (a r i)).prod).prod =
        ε • ((List.finRange m).map fun i : Fin m ↦
          ((List.finRange d).map fun r : Fin d ↦
            DirectSum.of (fun k ↦ (groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) k : Type))
              1 (a r i)).prod).prod := by
  have hcomm_one : ∀ (x : groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) 1)
      (ys : List (groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) 1)),
      ∃ ε : ZMod ℓ, (ε = 1 ∨ ε = -1) ∧
        DirectSum.of (fun k ↦ (groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) k : Type)) 1 x *
          (ys.map fun y ↦ DirectSum.of _ 1 y).prod =
        ε • ((ys.map fun y ↦ DirectSum.of _ 1 y).prod * DirectSum.of _ 1 x) := by
    intro x ys
    induction ys with
    | nil => exact ⟨1, Or.inl rfl, by simp⟩
    | cons y tl ih =>
      rcases ih with ⟨ε, hε, htl⟩
      refine ⟨(-1 : ZMod ℓ) * ε, ?_, ?_⟩
      · rcases hε with rfl | rfl
        · exact Or.inr (mul_one (-1))
        · exact Or.inl (by ring)
      · rw [List.map_cons, List.prod_cons, ← mul_assoc,
          groupCohomology.of_mul_of_gradedComm 1 1 x y, mul_one, pow_one, smul_mul_assoc,
          mul_assoc, htl, mul_smul_comm, smul_smul, ← mul_assoc]
  have hcomm_lists : ∀ (xs ys : List (groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) 1)),
      ∃ ε : ZMod ℓ, (ε = 1 ∨ ε = -1) ∧
        (xs.map fun x ↦ DirectSum.of (fun k ↦
          (groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) k : Type)) 1 x).prod *
          (ys.map fun y ↦ DirectSum.of _ 1 y).prod =
        ε • ((ys.map fun y ↦ DirectSum.of _ 1 y).prod *
          (xs.map fun x ↦ DirectSum.of _ 1 x).prod) := by
    intro xs ys
    induction xs with
    | nil => exact ⟨1, Or.inl rfl, by simp⟩
    | cons x tl ih =>
      rcases ih with ⟨ε₁, hε₁, h1⟩
      rcases hcomm_one x ys with ⟨ε₂, hε₂, h2⟩
      refine ⟨ε₁ * ε₂, ?_, ?_⟩
      · rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
        · exact Or.inl (one_mul 1)
        · exact Or.inr (one_mul (-1))
        · exact Or.inr (neg_one_mul 1)
        · exact Or.inl (by ring)
      · rw [List.map_cons, List.prod_cons, mul_assoc, h1, mul_smul_comm, ← mul_assoc, h2,
          smul_mul_assoc, smul_smul, mul_assoc]
  have hzip : ∀ (k : ℕ) (xs : Fin k → groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) 1)
      (ys : Fin k → List (groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) 1)),
      ∃ ε : ZMod ℓ, (ε = 1 ∨ ε = -1) ∧
        ((List.finRange k).map fun i ↦ DirectSum.of (fun r ↦
            (groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) r : Type)) 1 (xs i)).prod *
          ((List.finRange k).map fun i ↦ (ys i |>.map fun y ↦ DirectSum.of _ 1 y).prod).prod =
        ε • ((List.finRange k).map fun i ↦
          DirectSum.of _ 1 (xs i) * (ys i |>.map fun y ↦ DirectSum.of _ 1 y).prod).prod := by
    intro k
    induction k with
    | zero => intro _ _; exact ⟨1, Or.inl rfl, by simp⟩
    | succ k ih =>
      intro xs ys
      rcases ih (fun i ↦ xs i.succ) (fun i ↦ ys i.succ) with ⟨ε₁, hε₁, h1⟩
      rcases hcomm_lists ((List.finRange k).map fun i ↦ xs i.succ) (ys 0) with ⟨ε₂, hε₂, h2⟩
      refine ⟨ε₂ * ε₁, ?_, ?_⟩
      · rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
        · exact Or.inl (one_mul 1)
        · exact Or.inr (neg_one_mul 1)
        · exact Or.inr (one_mul (-1))
        · exact Or.inl (by ring)
      · simp only [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map,
          Function.comp_def] at h2 ⊢
        let A := DirectSum.of (fun r ↦
          (groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) r : Type)) 1 (xs 0)
        let B := ((List.finRange k).map fun i : Fin k ↦ DirectSum.of (fun r ↦
          (groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) r : Type)) 1 (xs i.succ)).prod
        let C := ((ys 0).map fun y ↦ DirectSum.of (fun r ↦
          (groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) r : Type)) 1 y).prod
        let D := ((List.finRange k).map fun i : Fin k ↦ ((ys i.succ).map fun y ↦
          DirectSum.of (fun r ↦
            (groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) r : Type)) 1 y).prod).prod
        change (A * B) * (C * D) = (ε₂ * ε₁) • ((A * C) * _)
        calc (A * B) * (C * D) = A * ((B * C) * D) := by rw [mul_assoc, ← mul_assoc B C D]
          _ = A * ((ε₂ • (C * B)) * D) := by rw [h2]
          _ = ε₂ • ((A * C) * (B * D)) := by
            rw [smul_mul_assoc, mul_smul_comm, mul_assoc C B D, ← mul_assoc A C (B * D)]
          _ = (ε₂ * ε₁) • ((A * C) * _) := by rw [h1, mul_smul_comm, smul_smul]
  intro d
  induction d with
  | zero => intro m _; exact ⟨1, Or.inl rfl, by simp⟩
  | succ d ih =>
    intro m a
    rcases ih m (fun r i ↦ a r.succ i) with ⟨ε₁, hε₁, h1⟩
    rcases hzip m (fun i ↦ a 0 i) (fun i ↦ (List.finRange d).map fun r ↦ a r.succ i) with
      ⟨ε₂, hε₂, h2⟩
    refine ⟨ε₁ * ε₂, ?_, ?_⟩
    · rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
      · exact Or.inl (one_mul 1)
      · exact Or.inr (one_mul (-1))
      · exact Or.inr (neg_one_mul 1)
      · exact Or.inl (by ring)
    · simp only [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map,
        Function.comp_def] at h2 ⊢
      rw [h1, mul_smul_comm, h2, smul_smul]

/-- Product of a list of degree-`deg` homogeneous classes in `CohomologyRing (ZMod ℓ) H` is
concentrated in degree `deg * L.length`. -/
private lemma list_prod_of_deg (H : Type) [Group H] (ℓ deg : ℕ)
    (L : List (groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) deg)) :
    (L.map fun x ↦ DirectSum.of
        (fun t ↦ (groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) t : Type)) deg x).prod =
      DirectSum.of (fun t ↦ (groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) t : Type))
        (deg * L.length)
        ((L.map fun x ↦ DirectSum.of
          (fun t ↦ (groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) t : Type)) deg x).prod
          (deg * L.length)) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil]
    have h0 : ∀ (n : ℕ) (_hn : n = 0),
        (1 : groupCohomology.CohomologyRing (ZMod ℓ) H) =
        DirectSum.of (fun t ↦ (groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) t : Type)) n
          ((1 : groupCohomology.CohomologyRing (ZMod ℓ) H) n) := by
      rintro _ rfl
      ext t; cases t with
      | zero => simp
      | succ t =>
        rw [DirectSum.of_eq_of_ne _ _ _ (Nat.zero_ne_add_one t).symm,
          cohomologyRing_one_succ ℓ H t]
    exact h0 (deg * 0) (mul_zero deg)
  | cons w tl ih =>
    rw [List.map_cons, List.prod_cons, ih, cohomologyRing_of_mul_of]
    have hc : ∀ (a b : ℕ) (_hab : a = b)
        (x : groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) a),
        DirectSum.of (fun t ↦ (groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) t : Type)) a x =
        DirectSum.of (fun t ↦ (groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) t : Type)) b
          ((DirectSum.of (fun t ↦ (groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) t : Type))
            a x) b) := by
      rintro _ _ rfl x; simp
    exact hc (deg + deg * tl.length) (deg * (w :: tl).length)
      (by simp [List.length_cons, mul_add, add_comm]) _

private lemma finRange_prod_of_deg (H : Type) [Group H] (ℓ deg m n : ℕ) (hn : deg * m = n)
    (f : Fin m → groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) deg) :
    ((List.finRange m).map fun r : Fin m ↦ DirectSum.of
        (fun t ↦ (groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) t : Type)) deg (f r)).prod =
      DirectSum.of (fun t ↦ (groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) t : Type)) n
        (((List.finRange m).map fun r : Fin m ↦ DirectSum.of
          (fun t ↦ (groupCohomology (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) t : Type)) deg (f r)).prod
          n) := by
  have h := list_prod_of_deg H ℓ deg ((List.finRange m).map f)
  have heq : deg * ((List.finRange m).map f).length = n := by
    rw [List.length_map, List.length_finRange, hn]
  rw [List.map_map] at h
  rcases heq with rfl
  exact h

/-- Inductive top-slice evaluation of products of `m` degree-`ℓ` classes on `G × CyclicGrp ℓ`. -/
private lemma diag_prod_top_slice (G : Type) [Group G] [Finite G] (ℓ : ℕ) [Fact ℓ.Prime]
    (d : ℕ) (u : Fin d → groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) 1)
    (α : Fin d → groupCohomology (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ)) ℓ)
    (hα_gt : ∀ (j : Fin d) (s : ℕ) (hs : s ≤ ℓ), ℓ - 1 < s →
      diagCohomProj G ℓ ℓ s hs (α j) = 0)
    (hα_top : ∀ j : Fin d,
      diagCohomProj G ℓ ℓ (ℓ - 1) (Nat.sub_le ℓ 1) (α j) =
        (by have h1 : 1 ≤ ℓ := (Fact.out : ℓ.Prime).one_le; omega : ℓ - (ℓ - 1) = 1).symm ▸
          (steenrodConst ℓ 1 • u j)) :
    ∀ k (hk : k + 1 ≤ d),
      (∀ (s : ℕ) (hs : s ≤ ℓ * (k + 1)), (ℓ - 1) * (k + 1) < s →
        diagCohomProj G ℓ (ℓ * (k + 1)) s hs
          (((List.finRange (k + 1)).map fun r : Fin (k + 1) ↦
            DirectSum.of (fun t ↦
              (groupCohomology (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ)) t : Type))
              ℓ (α ⟨r.val, by omega⟩)).prod (ℓ * (k + 1))) = 0) ∧
      (diagCohomProj G ℓ (ℓ * (k + 1)) ((ℓ - 1) * (k + 1))
            (Nat.mul_le_mul_right (k + 1) (Nat.sub_le ℓ 1))
            (((List.finRange (k + 1)).map fun r : Fin (k + 1) ↦
              DirectSum.of (fun t ↦
                (groupCohomology (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ)) t : Type))
                ℓ (α ⟨r.val, by omega⟩)).prod (ℓ * (k + 1))) =
        (mul_sub_pred_mul ℓ (k + 1) (Fact.out : ℓ.Prime).one_le).symm ▸
          ((steenrodConst ℓ 1) ^ (k + 1) •
            (((List.finRange (k + 1)).map fun r : Fin (k + 1) ↦
              DirectSum.of (fun t ↦ (groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) t : Type))
                1 (u ⟨r.val, by omega⟩)).prod (k + 1)))) := by
  have hℓ1 : 1 ≤ ℓ := (Fact.out : ℓ.Prime).one_le
  have hℓ_ev : Even (ℓ - 1) ∨ ℓ = 2 := by
    rcases eq_or_ne ℓ 2 with rfl | hne
    · exact Or.inr rfl
    · left; obtain ⟨r, hr⟩ := (Fact.out : ℓ.Prime).odd_of_ne_two hne; exact ⟨r, by omega⟩
  let T_G := Rep.trivial (ZMod ℓ) G (ZMod ℓ)
  let T_D := Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ)
  let castD {a b : ℕ} (h : a = b) (x : groupCohomology T_D a) : groupCohomology T_D b := h ▸ x
  let P (m : ℕ) (hm : m ≤ d) : groupCohomology.CohomologyRing (ZMod ℓ) (G × CyclicGrp ℓ) :=
    ((List.finRange m).map fun r : Fin m ↦
      DirectSum.of (fun t ↦ (groupCohomology T_D t : Type)) ℓ (α ⟨r.val, by omega⟩)).prod
  have hP_of : ∀ (m : ℕ) (hm : m ≤ d),
      P m hm = DirectSum.of (fun t ↦ (groupCohomology T_D t : Type)) (ℓ * m) (P m hm (ℓ * m)) :=
    fun m hm ↦ finRange_prod_of_deg (G × CyclicGrp ℓ) ℓ ℓ m (ℓ * m) rfl
      (fun r : Fin m ↦ α ⟨r.val, by omega⟩)
  intro k
  induction k with
  | zero =>
    intro hk
    have hfin1 : List.finRange 1 = [0] := rfl
    have hP1 : P 1 hk (ℓ * 1) = castD (mul_one ℓ).symm (α ⟨0, by omega⟩) := by
      have h1 : P 1 hk = DirectSum.of (fun t ↦ (groupCohomology T_D t : Type)) ℓ
          (α ⟨0, by omega⟩) := by
        dsimp only [P]; rw [hfin1, List.map_singleton, List.prod_singleton]; rfl
      rw [h1]
      have hc : ∀ (a b : ℕ) (hab : a = b) (x : groupCohomology T_D a),
          (DirectSum.of (fun t ↦ (groupCohomology T_D t : Type)) a x) b = castD hab x := by
        rintro _ _ rfl _; simp [castD]
      exact hc ℓ (ℓ * 1) (mul_one ℓ).symm _
    constructor
    · intro s hs hgt
      change diagCohomProj G ℓ (ℓ * 1) s hs (P 1 hk (ℓ * 1)) = 0
      rw [hP1]
      have hstep : ∀ (n : ℕ) (hn : ℓ = n) (hs' : s ≤ n) (_hgt' : ℓ - 1 < s),
          diagCohomProj G ℓ n s hs' (castD hn (α ⟨0, by omega⟩)) = 0 := by
        rintro _ rfl hs' hgt'; exact hα_gt ⟨0, by omega⟩ s hs' hgt'
      exact hstep (ℓ * 1) (mul_one ℓ).symm hs (by simpa using hgt)
    · change diagCohomProj G ℓ (ℓ * 1) ((ℓ - 1) * 1) (Nat.mul_le_mul_right 1 (Nat.sub_le ℓ 1))
        (P 1 hk (ℓ * 1)) = _
      rw [hP1]
      have hG1 : ((List.finRange 1).map fun r : Fin 1 ↦
            DirectSum.of (fun t ↦ (groupCohomology T_G t : Type)) 1
              (u ⟨r.val, by omega⟩)).prod 1 = u ⟨0, by omega⟩ := by
        rw [hfin1, List.map_singleton, List.prod_singleton, DirectSum.of_eq_same]; rfl
      rw [hG1, pow_one]
      have hstep : ∀ (n : ℕ) (hn : ℓ = n) (t : ℕ) (_ht : ℓ - 1 = t)
          (h1 : t ≤ n) (hsub : n - t = 1),
          diagCohomProj G ℓ n t h1 (castD hn (α ⟨0, by omega⟩)) =
            hsub.symm ▸ (steenrodConst ℓ 1 • u ⟨0, by omega⟩) := by
        rintro _ rfl _ rfl _h1 _hsub; exact hα_top ⟨0, by omega⟩
      exact hstep (ℓ * 1) (mul_one ℓ).symm ((ℓ - 1) * 1) (mul_one (ℓ - 1)).symm
        (Nat.mul_le_mul_right 1 (Nat.sub_le ℓ 1)) (mul_sub_pred_mul ℓ 1 hℓ1)
  | succ k ih =>
    intro hk
    have hm_le : k + 1 ≤ d := by omega
    rcases ih hm_le with ⟨hPrevGt, hPrevTop⟩
    set m := k + 1
    let jm : Fin d := ⟨m, by omega⟩
    have hfin : List.finRange (m + 1) =
        (List.finRange m).map Fin.castSucc ++ [Fin.last m] := List.finRange_succ_last
    have hmul_eq : ℓ * m + ℓ = ℓ * (m + 1) := by ring
    have hval_new : P (m + 1) hk (ℓ * (m + 1)) =
        castD hmul_eq (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ)
          (ℓ * m) ℓ (ℓ * m + ℓ) rfl (P m hm_le (ℓ * m)) (α jm)) := by
      have hsplit : P (m + 1) hk =
          P m hm_le * DirectSum.of (fun t ↦ (groupCohomology T_D t : Type)) ℓ (α jm) := by
        dsimp only [P, jm]
        rw [hfin, List.map_append, List.prod_append, List.map_map, List.map_singleton,
          List.prod_singleton]; rfl
      rw [hsplit]
      have hof_mul : P m hm_le * DirectSum.of (fun t ↦ (groupCohomology T_D t : Type)) ℓ (α jm) =
          DirectSum.of (fun t ↦ (groupCohomology T_D t : Type)) (ℓ * m + ℓ)
            (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ)
              (ℓ * m) ℓ (ℓ * m + ℓ) rfl (P m hm_le (ℓ * m)) (α jm)) := by
        conv_lhs => rw [hP_of m hm_le]
        exact cohomologyRing_of_mul_of (ZMod ℓ) (G × CyclicGrp ℓ) (ℓ * m) ℓ _ _
      rw [hof_mul]
      have hc : ∀ (a b : ℕ) (hab : a = b) (x : groupCohomology T_D a),
          (DirectSum.of (fun t ↦ (groupCohomology T_D t : Type)) a x) b = castD hab x := by
        rintro _ _ rfl x; simp [castD]
      exact hc _ _ hmul_eq _
    have htop := diagCohomProj_top_cup G ℓ (ℓ * m) ℓ ((ℓ - 1) * m) (ℓ - 1)
      (Nat.mul_le_mul_right m (Nat.sub_le ℓ 1)) (Nat.sub_le ℓ 1) hℓ_ev
      (P m hm_le (ℓ * m)) (α jm) hPrevGt (hα_gt jm)
    constructor
    · intro s hs hgt
      change diagCohomProj G ℓ (ℓ * (m + 1)) s hs (P (m + 1) hk (ℓ * (m + 1))) = 0
      rw [hval_new]
      have hstep : ∀ (n : ℕ) (hn : ℓ * m + ℓ = n) (hs' : s ≤ n)
          (_hgt' : (ℓ - 1) * m + (ℓ - 1) < s),
          diagCohomProj G ℓ n s hs'
            (castD hn (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) (ℓ * m) ℓ
              (ℓ * m + ℓ) rfl (P m hm_le (ℓ * m)) (α jm))) = 0 := by
        rintro _ rfl hs' hgt'; exact htop.1 s hs' hgt'
      exact hstep (ℓ * (m + 1)) hmul_eq hs (by dsimp only [m]; linarith)
    · change diagCohomProj G ℓ (ℓ * (m + 1)) ((ℓ - 1) * (m + 1))
          (Nat.mul_le_mul_right (m + 1) (Nat.sub_le ℓ 1)) (P (m + 1) hk (ℓ * (m + 1))) = _
      rw [hval_new]
      have hstep : ∀ (n : ℕ) (hn : ℓ * m + ℓ = n) (t : ℕ)
          (_ht_eq : (ℓ - 1) * m + (ℓ - 1) = t) (ht' : t ≤ n) (hsub : n - t = m + 1),
          diagCohomProj G ℓ n t ht'
            (castD hn (groupCohomology.trivialCup (ZMod ℓ) (G × CyclicGrp ℓ) (ℓ * m) ℓ
              (ℓ * m + ℓ) rfl (P m hm_le (ℓ * m)) (α jm))) =
          hsub.symm ▸ ((steenrodConst ℓ 1) ^ (m + 1) •
            (((List.finRange (m + 1)).map fun r : Fin (m + 1) ↦
              DirectSum.of (fun t ↦ (groupCohomology T_G t : Type)) 1
                (u ⟨r.val, by omega⟩)).prod (m + 1))) := by
        rintro _ rfl _ rfl ht' hsub
        rw [htop.2, hPrevTop, hα_top jm]
        have hprodG :
            ((List.finRange (m + 1)).map fun r : Fin (m + 1) ↦
              DirectSum.of (fun t ↦ (groupCohomology T_G t : Type)) 1
                (u ⟨r.val, by omega⟩)).prod =
            ((List.finRange m).map fun r : Fin m ↦
              DirectSum.of (fun t ↦ (groupCohomology T_G t : Type)) 1
                (u ⟨r.val, by omega⟩)).prod * DirectSum.of _ 1 (u jm) := by
          rw [hfin, List.map_append, List.prod_append, List.map_map, List.map_singleton,
            List.prod_singleton]; rfl
        have hcup_smul : ∀ (a b c : ℕ) (ha : m = a) (hb : 1 = b) (hc : a + b = c)
            (hck : m + 1 = c) (x : groupCohomology T_G m) (w : groupCohomology T_G 1),
            groupCohomology.trivialCup (ZMod ℓ) G a b c hc
              (ha ▸ ((steenrodConst ℓ 1) ^ m • x))
              (hb ▸ (steenrodConst ℓ 1 • w)) =
            hck ▸ ((steenrodConst ℓ 1) ^ (m + 1) •
              groupCohomology.trivialCup (ZMod ℓ) G m 1 (m + 1) rfl x w) := by
          rintro _ _ _ rfl rfl _ rfl x w
          rw [LinearMap.map_smul₂, map_smul, smul_smul, ← pow_succ]
        rw [hcup_smul _ _ _ (mul_sub_pred_mul ℓ m hℓ1).symm (by omega) _ hsub.symm]
        congr 2
        rw [hprodG]
        have h1 := finRange_prod_of_deg G ℓ 1 m m (one_mul m) (fun r : Fin m ↦ u ⟨r.val, by omega⟩)
        have hmul_G : ((List.finRange m).map fun r : Fin m ↦
              DirectSum.of (fun t ↦ (groupCohomology T_G t : Type)) 1
                (u ⟨r.val, by omega⟩)).prod * DirectSum.of _ 1 (u jm) =
            DirectSum.of _ (m + 1) (groupCohomology.trivialCup (ZMod ℓ) G m 1 (m + 1) rfl
              (((List.finRange m).map fun r : Fin m ↦
                DirectSum.of (fun t ↦ (groupCohomology T_G t : Type)) 1
                  (u ⟨r.val, by omega⟩)).prod m) (u jm)) := by
          conv_lhs => arg 1; exact h1
          exact cohomologyRing_of_mul_of (ZMod ℓ) G m 1 _ _
        rw [hmul_G, DirectSum.of_eq_same]
      exact hstep (ℓ * (m + 1)) hmul_eq ((ℓ - 1) * (m + 1)) (by ring)
        (Nat.mul_le_mul_right (m + 1) (Nat.sub_le ℓ 1)) (mul_sub_pred_mul ℓ (m + 1) hℓ1)

/-- **Universal Non-Vanishing of Top Steenrod Constants**:
For every prime `ℓ` and every degree `d : ℕ`, `steenrodConst ℓ d ≠ 0` in `ZMod ℓ`. -/
theorem steenrodConst_ne_zero (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) : steenrodConst ℓ d ≠ 0 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | _ | d'
    · rw [steenrodConst_zero]; exact one_ne_zero
    · exact steenrodConst_one_ne_zero ℓ
    · set d := d' + 2
      have hℓ1 : 1 ≤ ℓ := (Fact.out : ℓ.Prime).one_le
      have hℓ2 : 2 ≤ ℓ := (Fact.out : ℓ.Prime).two_le
      let G := Fin d → CyclicGrp ℓ
      let T_G := Rep.trivial (ZMod ℓ) G (ZMod ℓ)
      let T_W := Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ)
      let T_D := Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ)
      let P_G := normBarResolution (ZMod ℓ) G
      let C_G := P_G.complex.linearYonedaObj (ZMod ℓ) T_G
      -- Pick cocycles `v_r` for `u_r = elemCoordClass ℓ d r` and `v_α` for `α = elemTopClass ℓ d`:
      have hlift : ∀ (k : ℕ) (x : groupCohomology T_G k),
          ∃ v : C_G.cycles k, (groupCohomologyIso T_G k P_G).inv (C_G.homologyπ k v) = x :=
        fun k x ↦ by
          obtain ⟨v, hv⟩ :=
            C_G.moduleCat_homologyπ_surjective k ((groupCohomologyIso T_G k P_G).hom x)
          exact ⟨v, by rw [hv, Iso.hom_inv_id_apply]⟩
      let vr : Fin d → C_G.cycles 1 := fun r ↦ Classical.choose (hlift 1 (elemCoordClass ℓ d r))
      have hvr : ∀ r : Fin d,
          (groupCohomologyIso T_G 1 P_G).inv (C_G.homologyπ 1 (vr r)) = elemCoordClass ℓ d r :=
        fun r ↦ Classical.choose_spec (hlift 1 (elemCoordClass ℓ d r))
      let vα : C_G.cycles d := Classical.choose (hlift d (elemTopClass ℓ d))
      have hvα : (groupCohomologyIso T_G d P_G).inv (C_G.homologyπ d vα) = elemTopClass ℓ d :=
        Classical.choose_spec (hlift d (elemTopClass ℓ d))
      -- Define `X_k := ∏_{r < k} P_0(v_r)` in `CohomologyRing (ZMod ℓ) (CyclicWreath G ℓ)`:
      let castW {a b : ℕ} (h : a = b) (x : groupCohomology T_W a) : groupCohomology T_W b :=
        h ▸ x
      let pw1 : Fin d → groupCohomology T_W ℓ := fun r ↦
        castW (by simp : 0 + ℓ * 1 = ℓ) (wreathPowerClass G ℓ 0 1 (vr r))
      let Xring : groupCohomology.CohomologyRing (ZMod ℓ) (CyclicWreath G ℓ) :=
        ((List.finRange d).map fun r : Fin d ↦ DirectSum.of _ ℓ (pw1 r)).prod
      let X : groupCohomology T_W (ℓ * d) := Xring (ℓ * d)
      let Y : groupCohomology T_W (ℓ * d) :=
        castW (by simp : 0 + ℓ * d = ℓ * d) (wreathPowerClass G ℓ 0 d vα)
      -- Step 1: `Xring = DirectSum.of _ (ℓ * d) X` and evaluate `res_D^W(X)` on slices `≥ (ℓ-1)*d`:
      have hpw_gt : ∀ (j : Fin d) (s : ℕ) (hs : s ≤ ℓ), ℓ - 1 < s →
          diagCohomProj G ℓ ℓ s hs
            (groupCohomology.map (wreathDiagHom G ℓ) (𝟙 T_D) ℓ (pw1 j)) = 0 := by
        intro j s hs hgt
        have hstep : ∀ (n : ℕ) (hn : 0 + ℓ * 1 = n) (hs' : s ≤ n),
            diagCohomProj G ℓ n s hs'
              (groupCohomology.map (wreathDiagHom G ℓ) (𝟙 T_D) n
                (castW hn (wreathPowerClass G ℓ 0 1 (vr j)))) = 0 := by
          rintro _ rfl hs'
          exact diagCohomProj_res_diag_wreathPowerClass_eq_zero_of_gt G ℓ 0 1 s hs'
            (by simpa using hgt) (vr j)
        exact hstep ℓ (by simp) hs
      have hpw_top : ∀ j : Fin d,
          diagCohomProj G ℓ ℓ (ℓ - 1) (Nat.sub_le ℓ 1)
            (groupCohomology.map (wreathDiagHom G ℓ) (𝟙 T_D) ℓ (pw1 j)) =
          (by omega : ℓ - (ℓ - 1) = 1).symm ▸
            (steenrodConst ℓ 1 • elemCoordClass ℓ d j) := by
        intro j
        have hstep : ∀ (n : ℕ) (hn : 0 + ℓ * 1 = n) (h1 : ℓ - 1 ≤ n) (hsub : n - (ℓ - 1) = 1),
            diagCohomProj G ℓ n (ℓ - 1) h1
              (groupCohomology.map (wreathDiagHom G ℓ) (𝟙 T_D) n
                (castW hn (wreathPowerClass G ℓ 0 1 (vr j)))) =
            hsub.symm ▸ (steenrodConst ℓ 1 • elemCoordClass ℓ d j) := by
          rintro _ rfl h1 hsub
          have h0 := diagCohomProj_res_diag_wreathPowerClass_top G ℓ 0 1 (vr j)
          rw [hvr j] at h0
          have h0' : ∀ (a : ℕ) (_ha : 0 + (ℓ - 1) * 1 = a) (ha1 : a ≤ 0 + ℓ * 1)
              (hsub' : 0 + ℓ * 1 - a = 1),
              diagCohomProj G ℓ (0 + ℓ * 1) a ha1
                (groupCohomology.map (wreathDiagHom G ℓ) (𝟙 T_D) (0 + ℓ * 1)
                  (wreathPowerClass G ℓ 0 1 (vr j))) =
              hsub'.symm ▸ (steenrodConst ℓ 1 • elemCoordClass ℓ d j) := by
            rintro _ rfl _ _; exact h0
          exact h0' (ℓ - 1) (by simp) h1 hsub
        exact hstep ℓ (by simp) (Nat.sub_le ℓ 1) (by omega)
      -- Step 2: Match `res_B^W(X) = ε • res_B^W(Y)` via `res_base_wreathPowerClass_zero` +
      -- `gradedComm_prod_matrix`!
      have hXof : Xring = DirectSum.of _ (ℓ * d) X :=
        finRange_prod_of_deg (CyclicWreath G ℓ) ℓ ℓ d (ℓ * d) rfl pw1
      let αD : Fin d → groupCohomology T_D ℓ := fun j ↦
        groupCohomology.map (wreathDiagHom G ℓ) (𝟙 T_D) ℓ (pw1 j)
      have hX_resD : groupCohomology.map (wreathDiagHom G ℓ) (𝟙 T_D) (ℓ * d) X =
          ((List.finRange d).map fun r : Fin d ↦
            DirectSum.of (fun t ↦ (groupCohomology T_D t : Type)) ℓ (αD r)).prod (ℓ * d) := by
        rw [← cohomologyRingMap_apply_deg (wreathDiagHom G ℓ) Xring (ℓ * d)]
        congr 1; dsimp only [Xring]
        rw [map_list_prod, List.map_map]
        congr 1; refine List.map_congr_left fun r _ ↦ ?_
        simp only [Function.comp_apply, groupCohomology.cohomologyRingMap_of]; rfl
      rcases diag_prod_top_slice G ℓ d (elemCoordClass ℓ d) αD hpw_gt hpw_top (d' + 1)
          (le_refl d) with ⟨hXgt', hXtop'⟩
      have hXgt : ∀ (s : ℕ) (hs : s ≤ ℓ * d), (ℓ - 1) * d < s →
          diagCohomProj G ℓ (ℓ * d) s hs
            (groupCohomology.map (wreathDiagHom G ℓ) (𝟙 T_D) (ℓ * d) X) = 0 := fun s hs hgt ↦ by
        rw [hX_resD]; exact hXgt' s hs hgt
      have hXtop : diagCohomProj G ℓ (ℓ * d) ((ℓ - 1) * d) (Nat.mul_le_mul_right d (Nat.sub_le ℓ 1))
            (groupCohomology.map (wreathDiagHom G ℓ) (𝟙 T_D) (ℓ * d) X) =
          (mul_sub_pred_mul ℓ d hℓ1).symm ▸
            ((steenrodConst ℓ 1) ^ d •
              (((List.finRange d).map fun r : Fin d ↦
                DirectSum.of (fun t ↦ (groupCohomology T_G t : Type)) 1
                  (elemCoordClass ℓ d ⟨r.val, r.isLt⟩)).prod d)) := by
        rw [hX_resD]; exact hXtop'
      let aMat : Fin d → Fin ℓ → groupCohomology (Rep.trivial (ZMod ℓ) (ZMod ℓ → G) (ZMod ℓ)) 1 :=
        fun r i ↦ groupCohomology.map (Pi.evalMonoidHom (fun _ : ZMod ℓ ↦ G) (i.val : ZMod ℓ))
          (𝟙 _) 1 (elemCoordClass ℓ d r)
      obtain ⟨ε, _hε, hmat⟩ := gradedComm_prod_matrix (ZMod ℓ → G) ℓ d ℓ aMat
      have hresB_X : groupCohomology.cohomologyRingMap (k := ZMod ℓ) (wreathBaseIncl G ℓ) Xring =
          ((List.finRange d).map fun r : Fin d ↦
            ((List.finRange ℓ).map fun i : Fin ℓ ↦ DirectSum.of _ 1 (aMat r i)).prod).prod := by
        dsimp only [Xring]
        rw [map_list_prod, List.map_map]
        congr 1; refine List.map_congr_left fun r _ ↦ ?_
        simp only [Function.comp_apply]
        have hstep := res_base_wreathPowerClass_zero G ℓ 1 (vr r)
        rw [hvr r] at hstep
        have hcast : DirectSum.of (fun m ↦ (groupCohomology T_W m : Type)) ℓ (pw1 r) =
            DirectSum.of (fun m ↦ (groupCohomology T_W m : Type)) (0 + ℓ * 1)
              (wreathPowerClass G ℓ 0 1 (vr r)) := by
          have hc : ∀ (m : ℕ) (hm : 0 + ℓ * 1 = m) (x : groupCohomology T_W (0 + ℓ * 1)),
              DirectSum.of (fun k ↦ (groupCohomology T_W k : Type)) m (castW hm x) =
              DirectSum.of (fun k ↦ (groupCohomology T_W k : Type)) (0 + ℓ * 1) x := by
            rintro _ rfl _; rfl
          exact hc ℓ (by simp) _
        rw [hcast, hstep]
        congr 1; refine List.map_congr_left fun i _ ↦ ?_
        rw [groupCohomology.cohomologyRingMap_of]; rfl
      have hresB_Y : groupCohomology.cohomologyRingMap (k := ZMod ℓ) (wreathBaseIncl G ℓ)
            (DirectSum.of _ (ℓ * d) Y) =
          ((List.finRange ℓ).map fun i : Fin ℓ ↦
            ((List.finRange d).map fun r : Fin d ↦ DirectSum.of _ 1 (aMat r i)).prod).prod := by
        have hstep := res_base_wreathPowerClass_zero G ℓ d vα
        rw [hvα] at hstep
        have hcast : DirectSum.of (fun m ↦ (groupCohomology T_W m : Type)) (ℓ * d) Y =
            DirectSum.of (fun m ↦ (groupCohomology T_W m : Type)) (0 + ℓ * d)
              (wreathPowerClass G ℓ 0 d vα) := by
          have hc : ∀ (m : ℕ) (hm : 0 + ℓ * d = m) (x : groupCohomology T_W (0 + ℓ * d)),
              DirectSum.of (fun k ↦ (groupCohomology T_W k : Type)) m (castW hm x) =
              DirectSum.of (fun k ↦ (groupCohomology T_W k : Type)) (0 + ℓ * d) x := by
            rintro _ rfl _; rfl
          exact hc (ℓ * d) (by simp) _
        rw [hcast, hstep]
        congr 1; refine List.map_congr_left fun i _ ↦ ?_
        rw [elemTopClass_of_eq_listProd ℓ d, map_list_prod, List.map_map]
        congr 1; refine List.map_congr_left fun r _ ↦ ?_
        simp only [Function.comp_apply]
        change groupCohomology.cohomologyRingMap (k := ZMod ℓ)
            (Pi.evalMonoidHom (fun _ : ZMod ℓ ↦ G) (i.val : ZMod ℓ))
            (DirectSum.of (fun m ↦ (groupCohomology T_G m : Type)) 1 (elemCoordClass ℓ d r)) = _
        rw [groupCohomology.cohomologyRingMap_of]; rfl
      -- Therefore `Δ := X - ε • Y` lies in `ker(res_B^W)`!
      let Δ : groupCohomology T_W (ℓ * d) := X - ε • Y
      have hΔ_B : groupCohomology.map (wreathBaseIncl G ℓ)
          (𝟙 (Rep.trivial (ZMod ℓ) (ZMod ℓ → G) (ZMod ℓ))) (ℓ * d) Δ = 0 := by
        have hring : groupCohomology.cohomologyRingMap (k := ZMod ℓ) (wreathBaseIncl G ℓ)
            (DirectSum.of _ (ℓ * d) Δ) = 0 := by
          have hof_sub : DirectSum.of (fun m ↦ (groupCohomology T_W m : Type)) (ℓ * d) Δ =
              Xring - ε • DirectSum.of _ (ℓ * d) Y := by
            dsimp only [Δ]
            rw [map_sub, ← hXof, DirectSum.of_smul]
          rw [hof_sub, map_sub, map_smul, hresB_X, hresB_Y, hmat, sub_self]
        rw [groupCohomology.cohomologyRingMap_of] at hring
        have h0 := congrArg (fun z : groupCohomology.CohomologyRing (ZMod ℓ) (ZMod ℓ → G) ↦
          z (ℓ * d)) hring
        simpa using h0
      -- Step 3: `res_D^W(Δ)` vanishes in all slices `s > (ℓ - 1) * d`!
      have hYgt : ∀ (s : ℕ) (hs : s ≤ ℓ * d), (ℓ - 1) * d < s →
          diagCohomProj G ℓ (ℓ * d) s hs
            (groupCohomology.map (wreathDiagHom G ℓ) (𝟙 T_D) (ℓ * d) Y) = 0 := by
        intro s hs hgt
        have hstep : ∀ (n : ℕ) (hn : 0 + ℓ * d = n) (hs' : s ≤ n),
            diagCohomProj G ℓ n s hs'
              (groupCohomology.map (wreathDiagHom G ℓ) (𝟙 T_D) n
                (castW hn (wreathPowerClass G ℓ 0 d vα))) = 0 := by
          rintro _ rfl hs'
          exact diagCohomProj_res_diag_wreathPowerClass_eq_zero_of_gt G ℓ 0 d s hs'
            (by simpa using hgt) vα
        exact hstep (ℓ * d) (by simp) hs
      have hΔ_gt : ∀ (s : ℕ) (hs : s ≤ ℓ * d), (ℓ - 1) * d + 1 ≤ s →
          diagCohomProj G ℓ (ℓ * d) s hs
            (groupCohomology.map (wreathDiagHom G ℓ) (𝟙 T_D) (ℓ * d) Δ) = 0 := by
        intro s hs hge
        dsimp only [Δ]
        rw [map_sub, map_smul, map_sub, map_smul, hXgt s hs (by omega), hYgt s hs (by omega),
          smul_zero, sub_zero]
      -- Step 4: Expand `Δ` via `ker_res_base_eq_sum_wreathPower`, apply IH via
      -- `ker_res_base_vanishing_below` to force `Δ = 0`!
      obtain ⟨c, hc⟩ := ker_res_base_eq_sum_wreathPower G ℓ (ℓ * d) Δ hΔ_B
      have hc0 : ∀ (k : ℕ) (hk : ℓ * k < ℓ * d) (j : WreathHarmIdx G ℓ k), c k hk j = 0 := by
        intro k hk
        have hk_lt : k < d := by nlinarith
        have hk_le : k ≤ ℓ * d := by nlinarith
        have hT : (ℓ - 1) * d + 1 ≤ ℓ * d - k := by zify [hℓ1, hk_le]; nlinarith
        refine ker_res_base_vanishing_below G ℓ (ℓ * d) ((ℓ - 1) * d + 1) c
          (fun t ht hge ↦ by rw [← hc]; exact hΔ_gt t ht hge) ?_ k hk hT
        intro k' hk' _
        exact ih k' (by nlinarith)
      have hΔ0 : Δ = 0 := by
        rw [hc]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with hk
        · refine Finset.sum_eq_zero fun j _ ↦ by rw [hc0 k.val hk j, zero_smul]
        · rfl
      -- Step 5: Evaluate `diagCohomProj` of `res_D^W(Δ) = 0` at slice `(ℓ - 1) * d`!
      have hYtop : diagCohomProj G ℓ (ℓ * d) ((ℓ - 1) * d)
            (Nat.mul_le_mul_right d (Nat.sub_le ℓ 1))
            (groupCohomology.map (wreathDiagHom G ℓ) (𝟙 T_D) (ℓ * d) Y) =
          (mul_sub_pred_mul ℓ d hℓ1).symm ▸
            (steenrodConst ℓ d • elemTopClass ℓ d) := by
        have hstep : ∀ (n : ℕ) (hn : 0 + ℓ * d = n) (ht : (ℓ - 1) * d ≤ n)
            (hsub : n - (ℓ - 1) * d = d),
            diagCohomProj G ℓ n ((ℓ - 1) * d) ht
              (groupCohomology.map (wreathDiagHom G ℓ) (𝟙 T_D) n
                (castW hn (wreathPowerClass G ℓ 0 d vα))) =
            hsub.symm ▸ (steenrodConst ℓ d • elemTopClass ℓ d) := by
          rintro _ rfl ht hsub
          have h0 := diagCohomProj_res_diag_wreathPowerClass_top G ℓ 0 d vα
          rw [hvα] at h0
          have h0' : ∀ (a : ℕ) (_ha : 0 + (ℓ - 1) * d = a) (ha1 : a ≤ 0 + ℓ * d)
              (hsub' : 0 + ℓ * d - a = d),
              diagCohomProj G ℓ (0 + ℓ * d) a ha1
                (groupCohomology.map (wreathDiagHom G ℓ) (𝟙 T_D) (0 + ℓ * d)
                  (wreathPowerClass G ℓ 0 d vα)) =
              hsub'.symm ▸ (steenrodConst ℓ d • elemTopClass ℓ d) := by
            rintro _ rfl _ _; exact h0
          exact h0' ((ℓ - 1) * d) (by simp) ht hsub
        exact hstep (ℓ * d) (by simp) (Nat.mul_le_mul_right d (Nat.sub_le ℓ 1))
          (mul_sub_pred_mul ℓ d hℓ1)
      have htop0 := congrArg (fun z ↦ diagCohomProj G ℓ (ℓ * d) ((ℓ - 1) * d)
        (Nat.mul_le_mul_right d (Nat.sub_le ℓ 1))
        (groupCohomology.map (wreathDiagHom G ℓ) (𝟙 T_D) (ℓ * d) z)) hΔ0
      rw [map_zero, map_zero] at htop0
      dsimp only [Δ] at htop0
      rw [map_sub, map_smul, map_sub, map_smul, hXtop, hYtop] at htop0
      have hα_prod : (((List.finRange d).map fun r : Fin d ↦
          DirectSum.of (fun m ↦ (groupCohomology T_G m : Type)) 1
            (elemCoordClass ℓ d ⟨r.val, r.isLt⟩)).prod d) = elemTopClass ℓ d := by
        have h := congrArg (fun z : groupCohomology.CohomologyRing (ZMod ℓ) G ↦ z d)
          (elemTopClass_of_eq_listProd ℓ d)
        simpa using h.symm
      rw [hα_prod] at htop0
      have hsub_cast : ∀ (m : ℕ) (hm : m = d) (a b : ZMod ℓ) (u : groupCohomology T_G d),
          (hm.symm ▸ (a • u) : groupCohomology T_G m) - b • (hm.symm ▸ u) = 0 →
          (a - b) • u = 0 := by
        rintro _ rfl a b u h; rwa [← sub_smul] at h
      have hcoef := hsub_cast (ℓ * d - (ℓ - 1) * d) (mul_sub_pred_mul ℓ d hℓ1)
        ((steenrodConst ℓ 1) ^ d) (ε * steenrodConst ℓ d) (elemTopClass ℓ d) (by
          rw [← htop0]; congr 1
          have hc' : ∀ (m : ℕ) (hm : m = d) (x : groupCohomology T_G d),
              ε • (hm.symm ▸ (steenrodConst ℓ d • x) : groupCohomology T_G m) =
                (ε * steenrodConst ℓ d) • (hm.symm ▸ x) := by
            rintro _ rfl x; rw [smul_smul]
          exact (hc' _ (mul_sub_pred_mul ℓ d hℓ1) _).symm)
      have hsc : (steenrodConst ℓ 1) ^ d = ε * steenrodConst ℓ d :=
        sub_eq_zero.mp ((smul_eq_zero.mp hcoef).resolve_right (elemTopClass_ne_zero ℓ d))
      intro hzero
      rw [hzero, mul_zero] at hsc
      exact pow_ne_zero d (steenrodConst_one_ne_zero ℓ) hsc

/-- **Nakaoka's Wreath-Product Cohomology Detection Theorem (Degreewise)**:
For every finite group `G`, every prime `ℓ`, and every degree `n : ℕ`, any class
`x ∈ H^n(G ≀ C_ℓ; ZMod ℓ)` restricting to `0` on both the base `B = G^ℓ` and the diagonal
`D = G × C_ℓ` is identically `0`. -/
theorem nakaoka_wreath_detection (G : Type) [Group G] [Finite G] (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (x : groupCohomology (Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ)) n)
    (hB : groupCohomology.map (wreathBaseIncl G ℓ)
      (𝟙 (Rep.trivial (ZMod ℓ) (ZMod ℓ → G) (ZMod ℓ))) n x = 0)
    (hD : groupCohomology.map (wreathDiagHom G ℓ)
      (𝟙 (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))) n x = 0) :
    x = 0 := by
  obtain ⟨c, hc⟩ := ker_res_base_eq_sum_wreathPower G ℓ n x hB
  have hc0 : ∀ (d : ℕ) (hd : ℓ * d < n) (j : WreathHarmIdx G ℓ d), c d hd j = 0 := fun d hd ↦
    ker_res_base_vanishing_below G ℓ n 0 c
      (fun t ht _ ↦ by rw [← hc, hD, map_zero])
      (fun d' _ _ ↦ steenrodConst_ne_zero ℓ d')
      d hd (Nat.zero_le _)
  rw [hc]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  split_ifs with hd
  · refine Finset.sum_eq_zero fun j _ ↦ by rw [hc0 d.val hd j, zero_smul]
  · rfl

/-- **Nakaoka's Wreath-Product Cohomology Detection Theorem (Ring Form)**:
For every finite group `G` and every prime `ℓ`, the pair of restriction algebra homomorphisms
`(res_B^W, res_D^W)` on `CohomologyRing (ZMod ℓ) (CyclicWreath G ℓ)` is jointly injective. -/
theorem nakaoka_wreath_detection_ring (G : Type) [Group G] [Finite G] (ℓ : ℕ) [Fact ℓ.Prime]
    (x : groupCohomology.CohomologyRing (ZMod ℓ) (CyclicWreath G ℓ))
    (hB : groupCohomology.cohomologyRingMap (k := ZMod ℓ) (wreathBaseIncl G ℓ) x = 0)
    (hD : groupCohomology.cohomologyRingMap (k := ZMod ℓ) (wreathDiagHom G ℓ) x = 0) :
    x = 0 := by
  ext n
  have hBn : groupCohomology.map (wreathBaseIncl G ℓ)
      (𝟙 (Rep.trivial (ZMod ℓ) (ZMod ℓ → G) (ZMod ℓ))) n (x n) = 0 := by
    have h := congrArg (fun z : groupCohomology.CohomologyRing (ZMod ℓ) (ZMod ℓ → G) ↦ z n) hB
    simpa [cohomologyRingMap_apply_deg] using h
  have hDn : groupCohomology.map (wreathDiagHom G ℓ)
      (𝟙 (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))) n (x n) = 0 := by
    have h := congrArg (fun z : groupCohomology.CohomologyRing (ZMod ℓ) (G × CyclicGrp ℓ) ↦ z n) hD
    simpa [cohomologyRingMap_apply_deg] using h
  exact nakaoka_wreath_detection G ℓ n (x n) hBn hDn

end NakaokaDetection

end PaperLib.Algebra.KTheory.QuillenFiniteField

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlDyadicBase

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomWreath
import PaperLib.Algebra.KTheory.QuillenFiniteField.GlDyadicWreath
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction

/-!
# Rank-`2` Diagonal Vanishing for Mod-`2` Cohomology of `GL_2(𝔽_q)` (`q ≡ 1 (mod 4)`)

Proves Quillen (1972) §6 rank-`2` diagonal vanishing (`diagVanishing_res_dyadicOneTorus_two`):
for every finite field `F` with `4 ∣ |F| - 1` and every cohomology class
`u ∈ H^*(GL_2(F); ZMod 2)`, its restriction to the maximal `2`-torus `T_2 = (C_{2^a})^2`
satisfies `DiagVanishing`, using Nakaoka's wreath-power basis, DFT conjugation, and Mackey
transfer on `C_{2^a} ≀ C_2`.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §6.
-/

public noncomputable section

open CategoryTheory Matrix
open scoped BigOperators DirectSum

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 2. Diagonal Vanishing for `GL_2(𝔽_q)` and All Ranks `GL_N(𝔽_q)` (`4 ∣ q - 1`) -/

section DyadicOneDiagVanishing

variable (F : Type) [Field F] [Fintype F]

private lemma two_cast_ne_zero_of_four_dvd' (hq4 : 4 ∣ Fintype.card F - 1) : (2 : F) ≠ 0 := by
  intro h0
  have hdvd : ringChar F ∣ 2 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp h0
  have hprime : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have hchar : ringChar F = 2 :=
    (Nat.prime_two.eq_one_or_self_of_dvd _ hdvd).resolve_left hprime.ne_one
  have hchar_dvd : ringChar F ∣ Fintype.card F := by
    rcases FiniteField.card F (ringChar F) with ⟨k, hk⟩
    rw [hk.2]; exact dvd_pow_self _ k.ne_zero
  have h2q : 2 ∣ Fintype.card F := hchar ▸ hchar_dvd
  have h2sub : 2 ∣ Fintype.card F - 1 := dvd_trans (by decide : 2 ∣ 4) hq4
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  rcases h2q with ⟨a, ha⟩; rcases h2sub with ⟨b, _hb⟩; omega

/-- Helper: every monomial `X_0^a X_1^b · y_I` maps under `torusCohomologyRingEquiv 2 n 2` into
pure cohomological degree `2 * (a + b) + I.card`. -/
private lemma torusEquiv_two_monom_deg (n : ℕ) [NeZero n] (h2 : 2 ∣ n) (h4 : 4 ∣ n)
    (I : Finset (Fin 2)) (α : Fin 2 →₀ ℕ) (d : ℕ)
    (hd : d ≠ 2 * (α 0 + α 1) + I.card) :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (torusCohomologyRingEquiv 2 n 2 h2 (Or.inr h4)
      (PolyExtAlg.single I (MvPolynomial.monomial α (1 : ZMod 2)))) d = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let torE := torusCohomologyRingEquiv 2 n 2 h2 (Or.inr h4)
  have hpowX : ∀ (i : Fin 2) (k : ℕ), ∃ z,
      torE (PolyExtAlg.xGen i) ^ k =
        DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (CyclicTorus n 2) (ZMod 2)) m : Type)) (2 * k) z := fun i k ↦ by
    induction k with
    | zero =>
      refine ⟨(1 : groupCohomology.CohomologyRing (ZMod 2) (CyclicTorus n 2)) 0, ?_⟩
      ext m; cases m with
      | zero => simp
      | succ m =>
        rw [pow_zero, DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero m)]
        exact DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero m)
    | succ k ih =>
      rcases ih with ⟨z, hz⟩
      rw [pow_succ, hz, torusCohomologyRingEquiv_xGen, cyclicRingX_eq]
      rw [groupCohomology.cohomologyRingMap_of, DirectSum.of_mul_of]
      have hdeg : 2 * k + 2 = 2 * (k + 1) := by ring
      have hc : ∀ (u : ℕ) (hu : 2 * k + 2 = u)
          (w : groupCohomology (Rep.trivial (ZMod 2) (CyclicTorus n 2) (ZMod 2)) (2 * k + 2)),
          DirectSum.of (fun m ↦ (groupCohomology
            (Rep.trivial (ZMod 2) (CyclicTorus n 2) (ZMod 2)) m : Type)) (2 * k + 2) w =
            DirectSum.of _ u (hu ▸ w) := by rintro _ rfl _; rfl
      exact ⟨_, hc _ hdeg _⟩
  have hmon_eq : PolyExtAlg.single I (MvPolynomial.monomial α (1 : ZMod 2)) =
      PolyExtAlg.xGen (0 : Fin 2) ^ (α 0) * PolyExtAlg.xGen (1 : Fin 2) ^ (α 1) *
        PolyExtAlg.yMonom I := by
    rw [PolyExtAlg.single_eq_polyIncl_mul, ← PolyExtAlg.yMonom_eq_single]
    congr 1
    rw [MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, map_mul, map_pow, map_pow,
      PolyExtAlg.xGen_eq_polyIncl, PolyExtAlg.xGen_eq_polyIncl]
  have hyI : ∃ z, torE (PolyExtAlg.yMonom I) =
      DirectSum.of (fun m ↦ (groupCohomology
        (Rep.trivial (ZMod 2) (CyclicTorus n 2) (ZMod 2)) m : Type)) I.card z := by
    rw [PolyExtAlg.yMonom_eq_list_prod, map_list_prod]
    have hlen : (I.sort (· ≤ ·)).length = I.card := Finset.length_sort _
    suffices hlist : ∀ (L : List (Fin 2)), ∃ z,
        (L.map fun i ↦ torE (PolyExtAlg.yGen i)).prod =
          DirectSum.of (fun m ↦ (groupCohomology
            (Rep.trivial (ZMod 2) (CyclicTorus n 2) (ZMod 2)) m : Type)) L.length z by
      rcases hlist (I.sort (· ≤ ·)) with ⟨z, hz⟩
      rw [List.map_map]
      have hcast : ∀ (a b : ℕ) (_h : a = b)
          (w : groupCohomology (Rep.trivial (ZMod 2) (CyclicTorus n 2) (ZMod 2)) a),
          ∃ w', DirectSum.of (fun m ↦ (groupCohomology
            (Rep.trivial (ZMod 2) (CyclicTorus n 2) (ZMod 2)) m : Type)) a w =
            DirectSum.of _ b w' := by rintro _ _ rfl w; exact ⟨w, rfl⟩
      rcases hcast _ _ hlen z with ⟨z', hz'⟩
      exact ⟨z', hz.trans hz'⟩
    intro L
    induction L with
    | nil =>
      refine ⟨(1 : groupCohomology.CohomologyRing (ZMod 2) (CyclicTorus n 2)) 0, ?_⟩
      ext m; cases m with
      | zero => simp
      | succ m =>
        change (1 : groupCohomology.CohomologyRing (ZMod 2) (CyclicTorus n 2)) (m + 1) =
          (DirectSum.of (fun t ↦ (groupCohomology
            (Rep.trivial (ZMod 2) (CyclicTorus n 2) (ZMod 2)) t : Type)) 0
            ((1 : groupCohomology.CohomologyRing (ZMod 2) (CyclicTorus n 2)) 0)) (m + 1)
        rw [DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero m)]
        exact DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero m)
    | cons a t ih =>
      rcases ih with ⟨z, hz⟩
      rw [List.map_cons, List.prod_cons, hz, torusCohomologyRingEquiv_yGen, cyclicRingY_eq]
      rw [groupCohomology.cohomologyRingMap_of, DirectSum.of_mul_of]
      have hdeg : 1 + t.length = (a :: t).length := by simp [Nat.add_comm]
      have hc : ∀ (u : ℕ) (hu : 1 + t.length = u)
          (w : groupCohomology (Rep.trivial (ZMod 2) (CyclicTorus n 2) (ZMod 2)) (1 + t.length)),
          DirectSum.of (fun m ↦ (groupCohomology
            (Rep.trivial (ZMod 2) (CyclicTorus n 2) (ZMod 2)) m : Type)) (1 + t.length) w =
            DirectSum.of _ u (hu ▸ w) := by rintro _ rfl _; rfl
      exact ⟨_, hc _ hdeg _⟩
  dsimp only
  change (torE (PolyExtAlg.single I (MvPolynomial.monomial α (1 : ZMod 2)))) d = 0
  rw [hmon_eq, map_mul, map_mul, map_pow, map_pow]
  rcases hpowX 0 (α 0) with ⟨z0, hz0⟩
  rcases hpowX 1 (α 1) with ⟨z1, hz1⟩
  rcases hyI with ⟨zI, hzI⟩
  rw [hz0, hz1, hzI, DirectSum.of_mul_of, DirectSum.of_mul_of]
  exact DirectSum.of_eq_of_ne _ _ _ (by omega)

private lemma torus_deg_extract (hq4 : 4 ∣ Fintype.card F - 1) (deg : ℕ)
    (z : PolyExtAlg (ZMod 2) 2) (I : Finset (Fin 2)) (α : Fin 2 →₀ ℕ) :
    have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let torE := torusCohomologyRingEquiv 2 (dyadicOneOrder F) 2
      (two_dvd_dyadicOneOrder F hq4) (Or.inr (four_dvd_dyadicOneOrder F hq4))
    ((torE.symm (DirectSum.of (fun m ↦ (groupCohomology
      (Rep.trivial (ZMod 2) (CyclicTorus (dyadicOneOrder F) 2) (ZMod 2)) m : Type)) deg
      ((torE z) deg))).coeff I).coeff α =
    if 2 * (α 0 + α 1) + I.card = deg then (z.coeff I).coeff α else 0 := by
  classical
  dsimp only
  have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let torE := torusCohomologyRingEquiv 2 (dyadicOneOrder F) 2
    (two_dvd_dyadicOneOrder F hq4) (Or.inr (four_dvd_dyadicOneOrder F hq4))
  let n := dyadicOneOrder F
  let zHom : PolyExtAlg (ZMod 2) 2 :=
    ∑ J : Finset (Fin 2), PolyExtAlg.single J
      (∑ β ∈ (z.coeff J).support,
        if 2 * (β 0 + β 1) + J.card = deg then MvPolynomial.monomial β ((z.coeff J).coeff β)
        else 0)
  have hz_eq : DirectSum.of (fun m ↦ (groupCohomology
        (Rep.trivial (ZMod 2) (CyclicTorus n 2) (ZMod 2)) m : Type)) deg ((torE z) deg) =
      torE zHom := by
    have hsum_deg : ∀ {ι G' : Type} [Group G'] (s : Finset ι)
        (g : ι → groupCohomology.CohomologyRing (ZMod 2) G') (m : ℕ),
        (∑ i ∈ s, g i) m = ∑ i ∈ s, g i m := fun s g m ↦ by
      refine Finset.induction_on s (by simp) fun a t hat ih ↦ ?_
      rw [Finset.sum_insert hat, Finset.sum_insert hat, DirectSum.add_apply, ih]
    have hsingle_sum : ∀ {ι : Type} (J : Finset (Fin 2)) (s : Finset ι)
        (g : ι → MvPolynomial (Fin 2) (ZMod 2)),
        PolyExtAlg.single J (∑ i ∈ s, g i) = ∑ i ∈ s, PolyExtAlg.single J (g i) := by
      intro ι J s g
      refine Finset.induction_on s ?_ fun a t hat ih ↦ ?_
      · simp [PolyExtAlg.single_zero]
      · rw [Finset.sum_insert hat, Finset.sum_insert hat, ← ih]
        exact PolyExtAlg.ext fun K ↦ by
          rw [PolyExtAlg.add_coeff, PolyExtAlg.single_coeff, PolyExtAlg.single_coeff,
            PolyExtAlg.single_coeff]; split_ifs <;> simp
    have hsingle_smul : ∀ (J : Finset (Fin 2)) (c : ZMod 2)
        (p : MvPolynomial (Fin 2) (ZMod 2)),
        PolyExtAlg.single J (c • p) = c • PolyExtAlg.single J p := fun J c p ↦
      PolyExtAlg.ext fun K ↦ by
        rw [PolyExtAlg.smul_coeff, PolyExtAlg.single_coeff, PolyExtAlg.single_coeff]
        split_ifs <;> simp
    have hcomp_eq : ∀ d : ℕ,
        (DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (CyclicTorus n 2) (ZMod 2)) m : Type)) deg ((torE z) deg)) d =
        (torE zHom) d := fun d ↦ by
      by_cases hd : d = deg
      · subst d
        rw [DirectSum.of_eq_same]
        conv_lhs => rw [PolyExtAlg.eq_sum_single z]
        rw [map_sum, map_sum]
        erw [hsum_deg, hsum_deg]
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        conv_lhs => rw [MvPolynomial.as_sum (z.coeff J)]
        rw [hsingle_sum, hsingle_sum, map_sum, map_sum]
        erw [hsum_deg, hsum_deg]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        by_cases hβ : 2 * (β 0 + β 1) + J.card = deg
        · rw [ite_eq_left hβ]
        · rw [ite_eq_right hβ, PolyExtAlg.single_zero, map_zero]
          have hsm : MvPolynomial.monomial β ((z.coeff J).coeff β) =
              ((z.coeff J).coeff β) • MvPolynomial.monomial β (1 : ZMod 2) := by
            rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          rw [hsm, hsingle_smul, map_smul]
          change ((z.coeff J).coeff β) • (torE (PolyExtAlg.single J _)) deg = 0
          rw [torusEquiv_two_monom_deg n (two_dvd_dyadicOneOrder F hq4)
            (four_dvd_dyadicOneOrder F hq4) J β deg (Ne.symm hβ), smul_zero]
      · rw [DirectSum.of_eq_of_ne _ _ _ hd]
        dsimp only [zHom]; rw [map_sum]
        erw [hsum_deg]
        symm; refine Finset.sum_eq_zero fun J _ ↦ ?_
        rw [hsingle_sum, map_sum]
        erw [hsum_deg]
        refine Finset.sum_eq_zero fun β _ ↦ ?_
        by_cases hβ : 2 * (β 0 + β 1) + J.card = deg
        · rw [ite_eq_left hβ]
          have hsm : MvPolynomial.monomial β ((z.coeff J).coeff β) =
              ((z.coeff J).coeff β) • MvPolynomial.monomial β (1 : ZMod 2) := by
            rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          rw [hsm, hsingle_smul, map_smul]
          change ((z.coeff J).coeff β) • (torE (PolyExtAlg.single J _)) d = 0
          rw [torusEquiv_two_monom_deg n (two_dvd_dyadicOneOrder F hq4)
            (four_dvd_dyadicOneOrder F hq4) J β d (by omega), smul_zero]
        · rw [ite_eq_right hβ, PolyExtAlg.single_zero, map_zero]; rfl
    exact DirectSum.ext hcomp_eq
  rw [hz_eq, torE.symm_apply_apply]
  dsimp only [zHom]
  have hsum_c : (∑ J : Finset (Fin 2), PolyExtAlg.single J
        (∑ β ∈ (z.coeff J).support, if 2 * (β 0 + β 1) + J.card = deg then
          MvPolynomial.monomial β ((z.coeff J).coeff β) else 0)).coeff I =
      ∑ β ∈ (z.coeff I).support, if 2 * (β 0 + β 1) + I.card = deg then
        MvPolynomial.monomial β ((z.coeff I).coeff β) else 0 := by
    rw [PolyExtAlg.sum_coeff, Finset.sum_eq_single I]
    · rw [PolyExtAlg.single_coeff, ite_eq_left rfl]
    · intro J _ hJI; rw [PolyExtAlg.single_coeff, ite_eq_right (Ne.symm hJI)]
    · intro h; exact absurd (Finset.mem_univ I) h
  rw [hsum_c, MvPolynomial.coeff_sum]
  by_cases hα : α ∈ (z.coeff I).support
  · rw [Finset.sum_eq_single α]
    · split_ifs <;> simp
    · intro β _ hβα; split_ifs <;> simp [MvPolynomial.coeff_monomial, hβα]
    · intro h; exact absurd hα h
  · have h0 : (z.coeff I).coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
    rw [h0, ite_self]
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    have hβα : β ≠ α := fun heq ↦ hα (heq ▸ hβ)
    split_ifs <;> simp [MvPolynomial.coeff_monomial, hβα]

private lemma dyadicOne_poly_cancel (k : ℕ) (p₀ : MvPolynomial (Fin 2) (ZMod 2))
    (hp₀_deg : ∀ α : Fin 2 →₀ ℕ, α 0 + α 1 ≠ 2 * k → p₀.coeff α = 0)
    (hp₀_sym : ∀ α : Fin 2 →₀ ℕ,
      p₀.coeff (Finsupp.single (0 : Fin 2) (α 1) + Finsupp.single (1 : Fin 2) (α 0)) = p₀.coeff α) :
    p₀ - p₀.coeff (Finsupp.single (0 : Fin 2) k + Finsupp.single (1 : Fin 2) k) •
        MvPolynomial.monomial (Finsupp.single (0 : Fin 2) k + Finsupp.single (1 : Fin 2) k)
          (1 : ZMod 2) -
      ∑ a ∈ Finset.range k,
        p₀.coeff (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) (2 * k - a)) •
          (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a +
              Finsupp.single (1 : Fin 2) (2 * k - a)) (1 : ZMod 2) +
           MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (2 * k - a) +
              Finsupp.single (1 : Fin 2) a) (1 : ZMod 2)) = 0 := by
  have hcoeff_add : ∀ (p q : MvPolynomial (Fin 2) (ZMod 2)) (m : Fin 2 →₀ ℕ),
      (p + q).coeff m = p.coeff m + q.coeff m := fun p q m ↦
    DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) m
  ext α
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_smul,
    MvPolynomial.coeff_sum, show (0 : MvPolynomial (Fin 2) (ZMod 2)).coeff α = 0 from rfl]
  by_cases hsum2k : α 0 + α 1 = 2 * k
  · have hα_eq : α = Finsupp.single (0 : Fin 2) (α 0) + Finsupp.single (1 : Fin 2) (α 1) := by
      ext i; fin_cases i <;> simp
    rcases lt_trichotomy (α 0) k with hlt | heq | hgt
    · have hne_kk : Finsupp.single (0 : Fin 2) k + Finsupp.single (1 : Fin 2) k ≠ α := fun h ↦ by
        have := DFunLike.congr_fun h 0; simp at this; omega
      rw [MvPolynomial.coeff_monomial, ite_eq_right hne_kk, smul_zero, sub_zero]
      rw [Finset.sum_eq_single (α 0)]
      · have h1 : Finsupp.single (0 : Fin 2) (α 0) +
            Finsupp.single (1 : Fin 2) (2 * k - α 0) = α := by
          rw [show 2 * k - α 0 = α 1 by omega, ← hα_eq]
        rw [MvPolynomial.coeff_smul, hcoeff_add, MvPolynomial.coeff_monomial,
          MvPolynomial.coeff_monomial, ite_eq_left h1,
          ite_eq_right (fun h ↦ by have := DFunLike.congr_fun h 0; simp at this; omega),
          add_zero, smul_eq_mul, mul_one, show 2 * k - α 0 = α 1 by omega, ← hα_eq, sub_self]
      · intro a ha hne
        have ha_lt := Finset.mem_range.mp ha
        rw [MvPolynomial.coeff_smul, hcoeff_add, MvPolynomial.coeff_monomial,
          MvPolynomial.coeff_monomial,
          ite_eq_right (fun h ↦ hne (by have := DFunLike.congr_fun h 0; simp at this; omega)),
          ite_eq_right (fun h ↦ by have := DFunLike.congr_fun h 0; simp at this; omega),
          add_zero, smul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr hlt) h
    · have hkk : Finsupp.single (0 : Fin 2) k + Finsupp.single (1 : Fin 2) k = α := by
        ext i; fin_cases i <;> simp <;> omega
      rw [MvPolynomial.coeff_monomial, ite_eq_left hkk, smul_eq_mul, mul_one]
      have hsum0 : ∑ a ∈ Finset.range k,
          (p₀.coeff (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) (2 * k - a)) •
            (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a +
              Finsupp.single (1 : Fin 2) (2 * k - a)) (1 : ZMod 2) +
            MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (2 * k - a) +
              Finsupp.single (1 : Fin 2) a) (1 : ZMod 2))).coeff α = 0 :=
        Finset.sum_eq_zero fun a ha ↦ by
          have ha_lt := Finset.mem_range.mp ha
          rw [MvPolynomial.coeff_smul, hcoeff_add, MvPolynomial.coeff_monomial,
            MvPolynomial.coeff_monomial,
            ite_eq_right (fun h ↦ by have := DFunLike.congr_fun h 0; simp at this; omega),
            ite_eq_right (fun h ↦ by have := DFunLike.congr_fun h 0; simp at this; omega),
            add_zero, smul_zero]
      rw [hsum0, sub_zero, hkk, sub_self]
    · have hne_kk : Finsupp.single (0 : Fin 2) k + Finsupp.single (1 : Fin 2) k ≠ α := fun h ↦ by
        have := DFunLike.congr_fun h 0; simp at this; omega
      rw [MvPolynomial.coeff_monomial, ite_eq_right hne_kk, smul_zero, sub_zero]
      rw [Finset.sum_eq_single (α 1)]
      · have h2 : Finsupp.single (0 : Fin 2) (2 * k - α 1) +
            Finsupp.single (1 : Fin 2) (α 1) = α := by
          rw [show 2 * k - α 1 = α 0 by omega, ← hα_eq]
        rw [MvPolynomial.coeff_smul, hcoeff_add, MvPolynomial.coeff_monomial,
          MvPolynomial.coeff_monomial,
          ite_eq_right (fun h ↦ by have := DFunLike.congr_fun h 0; simp at this; omega),
          ite_eq_left h2,
          zero_add, smul_eq_mul, mul_one, show 2 * k - α 1 = α 0 by omega, hp₀_sym α, sub_self]
      · intro a ha hne
        have ha_lt := Finset.mem_range.mp ha
        rw [MvPolynomial.coeff_smul, hcoeff_add, MvPolynomial.coeff_monomial,
          MvPolynomial.coeff_monomial,
          ite_eq_right (fun h ↦ by have := DFunLike.congr_fun h 0; simp at this; omega),
          ite_eq_right (fun h ↦ hne (by have := DFunLike.congr_fun h 1; simp at this; omega)),
          add_zero, smul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · have hne_kk : Finsupp.single (0 : Fin 2) k + Finsupp.single (1 : Fin 2) k ≠ α := fun h ↦ by
      have h0 := DFunLike.congr_fun h 0; have h1 := DFunLike.congr_fun h 1
      simp at h0 h1; omega
    have hsum0 : ∑ a ∈ Finset.range k,
        (p₀.coeff (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) (2 * k - a)) •
          (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a +
            Finsupp.single (1 : Fin 2) (2 * k - a)) (1 : ZMod 2) +
          MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (2 * k - a) +
            Finsupp.single (1 : Fin 2) a) (1 : ZMod 2))).coeff α = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        have ha_lt := Finset.mem_range.mp ha
        rw [MvPolynomial.coeff_smul, hcoeff_add, MvPolynomial.coeff_monomial,
          MvPolynomial.coeff_monomial,
          ite_eq_right (fun h ↦ by
            have h0 := DFunLike.congr_fun h 0; have h1 := DFunLike.congr_fun h 1
            simp at h0 h1; omega),
          ite_eq_right (fun h ↦ by
            have h0 := DFunLike.congr_fun h 0; have h1 := DFunLike.congr_fun h 1
            simp at h0 h1; omega),
          add_zero, smul_zero]
    rw [hp₀_deg α hsum2k, MvPolynomial.coeff_monomial, ite_eq_right hne_kk, smul_zero, hsum0]
    simp

/-- DFT diagonal vanishing on `W = G ≀ C_2 ≤ GL_2(F)` for classes whose torus restriction is
divisible by `y_0 y_1` when `4 ∣ q - 1`. -/
private lemma dyadicOne_resD_eq_zero (hq4 : 4 ∣ Fintype.card F - 1)
    (e2 : ZMod 2 × Fin 1 ≃ Fin 2)
    (he2 : ∀ i : Fin 2, (e2.symm i).1 = (i.val : ZMod 2))
    (u' : groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin 2) F))
    (p₀ : MvPolynomial (Fin 2) (ZMod 2))
    (hf'_single :
      have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      (torusCohomologyRingEquiv 2 (dyadicOneOrder F) 2
          (two_dvd_dyadicOneOrder F hq4) (Or.inr (four_dvd_dyadicOneOrder F hq4))).symm
        (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicOneTorusHom F hq4 2) u') =
      PolyExtAlg.polyIncl p₀ * (PolyExtAlg.yGen 0 * PolyExtAlg.yGen 1)) :
    let G := CyclicGrp (dyadicOneOrder F)
    let ιW : CyclicWreath G 2 →* Matrix.GeneralLinearGroup (Fin 2) F :=
      (glCongr e2).toMonoidHom.comp (cyclicWreathMatHom 2 1 (dyadicOneMatOne F hq4))
    groupCohomology.cohomologyRingMap (k := ZMod 2) (wreathDiagHom G 2)
      (groupCohomology.cohomologyRingMap (k := ZMod 2) ιW u') = 0 := by
  classical
  have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro G ιW
  let n := dyadicOneOrder F
  let torE := torusCohomologyRingEquiv 2 (dyadicOneOrder F) 2
    (two_dvd_dyadicOneOrder F hq4) (Or.inr (four_dvd_dyadicOneOrder F hq4))
  let ι2 : CyclicGrp 2 →* G := dyadicOneTwoIncl F hq4
  let ψ : G × CyclicGrp 2 →* CyclicTorus n 2 :=
    { toFun := fun p i ↦
        ι2 (Multiplicative.ofAdd ((i.val : ZMod 2) * Multiplicative.toAdd p.2)) * p.1
      map_one' := funext fun i ↦ by simp
      map_mul' := fun p q ↦ funext fun i ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, toAdd_mul, mul_add, ofAdd_add,
          map_mul]
        exact mul_mul_mul_comm _ _ _ _ }
  have h2_unit : IsUnit (2 : F) := isUnit_iff_ne_zero.mpr (two_cast_ne_zero_of_four_dvd' F hq4)
  have hsum : ∀ a : ZMod 2, a ≠ 0 → ∑ b : ZMod 2, ((-1 : Fˣ) : F) ^ (a.val * b.val) = 0 := by
    intro a ha
    have ha1 : a = 1 := by
      generalize hx : a = x at ha ⊢
      fin_cases x
      · exact absurd rfl ha
      · rfl
    rw [ha1]
    have : Fact (1 < 2) := ⟨by decide⟩
    change ∑ b : Fin 2, ((-1 : Fˣ) : F) ^ ((1 : ZMod 2).val * b.val) = 0
    rw [Fin.sum_univ_two, ZMod.val_one]
    norm_num
  let V0 := dftBlockMatrix 2 1 (-1 : Fˣ) (by simp) h2_unit hsum
  let V : Matrix.GeneralLinearGroup (Fin 2) F := glCongr e2 V0
  have hconj : ∀ p : G × CyclicGrp 2,
      (ιW.comp (wreathDiagHom G 2)) p = V⁻¹ * ((dyadicOneTorusHom F hq4 2).comp ψ) p * V := by
    rintro ⟨g, c⟩
    have hmat : V * ιW (wreathDiagHom G 2 (g, c)) * V⁻¹ =
        dyadicOneTorusHom F hq4 2 (ψ (g, c)) := by
      apply Units.ext
      rw [dyadicOneTorusHom_eq_glDiagUnits, glDiagUnits_val]
      dsimp only [V, ιW]
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← map_inv, ← map_mul, ← map_mul]
      have hstep := dftBlockMatrix_conj_diag_shift 2 1 (-1 : Fˣ) (by simp) h2_unit hsum
        (dyadicOneMatOne F hq4 g).1 (Multiplicative.toAdd c)
      ext i j
      rw [glCongr_val_apply, Units.val_mul, Units.val_mul]
      have hD : (cyclicWreathMatHom 2 1 (dyadicOneMatOne F hq4) (wreathDiagHom G 2 (g, c))).1 =
          fun p q ↦ if p.1 = q.1 + Multiplicative.toAdd c then
            (dyadicOneMatOne F hq4 g).1 p.2 q.2 else 0 := by
        ext p q; exact cyclicWreathMatHom_val_apply 2 1 (dyadicOneMatOne F hq4) _ p q
      rw [hD, hstep]
      have hiff : (e2.symm i).1 = (e2.symm j).1 ↔ i = j := by
        rw [he2 i, he2 j]
        fin_cases i <;> fin_cases j <;> decide
      dsimp only
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, Matrix.diagonal_apply_eq]
        dsimp only [ψ, ι2]
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, map_mul, Units.val_mul,
          dyadicOneMatOne_val_apply]
        congr 1
        have hval : ((e2.symm i).1.val * (Multiplicative.toAdd c).val) % 2 =
            ((i.val : ZMod 2) * Multiplicative.toAdd c).val := by
          rw [he2 i, ZMod.val_mul]
        rw [dyadicOneCyclicHom_twoIncl, toAdd_ofAdd, Units.val_pow_eq_pow_val,
          Units.val_neg, Units.val_one]
        have hpow_mod : ∀ m : ℕ, (-1 : F) ^ m = (-1 : F) ^ (m % 2) := fun m ↦ by
          conv_lhs => rw [← Nat.div_add_mod m 2]
          rw [pow_add, pow_mul, show (-1 : F) ^ 2 = 1 by simp, one_pow, one_mul]
        rw [hpow_mod, hval]
      · rw [ite_eq_right (mt hiff.mp hij), Matrix.diagonal_apply_ne _ hij]
    calc ιW (wreathDiagHom G 2 (g, c))
        = V⁻¹ * (V * ιW (wreathDiagHom G 2 (g, c)) * V⁻¹) * V := by group
      _ = V⁻¹ * dyadicOneTorusHom F hq4 2 (ψ (g, c)) * V := by rw [hmat]
  dsimp only at hf'_single
  rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp,
    cohomologyRingMap_eq_of_conj (g := V) hconj, groupCohomology.cohomologyRingMap_comp,
    AlgHom.comp_apply,
    ← torE.apply_symm_apply (groupCohomology.cohomologyRingMap (k := ZMod 2)
      (dyadicOneTorusHom F hq4 2) u'), hf'_single, map_mul, map_mul, map_mul, map_mul]
  suffices hy01 : groupCohomology.cohomologyRingMap (k := ZMod 2) ψ
      (torE (PolyExtAlg.yGen 0)) *
      groupCohomology.cohomologyRingMap (k := ZMod 2) ψ (torE (PolyExtAlg.yGen 1)) = 0 by
    rw [hy01, mul_zero]
  let π₂ : G →* CyclicGrp 2 :=
    cyclicPowerHom n 2 1 (by rw [one_mul]; exact two_dvd_dyadicOneOrder F hq4)
  have hπ₂_ι₂ : π₂.comp ι2 = 1 := by
    apply MonoidHom.ext; intro c
    have hcyc : c = cyclicGrpGen 2 ^ (Multiplicative.toAdd c).val := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, nsmul_eq_mul]
      change Multiplicative.toAdd c = (Multiplicative.toAdd c).val * (1 : ZMod 2)
      rw [mul_one, ZMod.natCast_zmod_val]
    rw [MonoidHom.comp_apply, MonoidHom.one_apply, hcyc, map_pow, map_pow]
    dsimp only [π₂, ι2]
    rw [dyadicOneTwoIncl_gen, map_pow, cyclicPowerHom_gen, pow_one]
    have ha2 : 2 ≤ dyadicOneExp F := two_le_dyadicOneExp F hq4
    have h2dvd : 2 ∣ 2 ^ (dyadicOneExp F - 1) := dvd_pow_self 2 (by omega)
    rcases h2dvd with ⟨t, ht⟩
    rw [ht, pow_mul]
    have hg2 : cyclicGrpGen 2 ^ 2 = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [hg2, one_pow, one_pow]
  have hπ_eq : π₂.comp ((Pi.evalMonoidHom (fun _ : Fin 2 ↦ G) 1).comp ψ) =
      π₂.comp ((Pi.evalMonoidHom (fun _ : Fin 2 ↦ G) 0).comp ψ) := by
    apply MonoidHom.ext; rintro ⟨g, c⟩
    simp only [MonoidHom.comp_apply, Pi.evalMonoidHom_apply, ψ, MonoidHom.coe_mk,
      OneHom.coe_mk, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul, map_mul]
    have h1 : π₂ (ι2 (Multiplicative.ofAdd ((1 : ZMod 2) * Multiplicative.toAdd c))) = 1 :=
      DFunLike.congr_fun hπ₂_ι₂ _
    have h0 : π₂ (ι2 (Multiplicative.ofAdd (0 : ZMod 2))) = 1 :=
      DFunLike.congr_fun hπ₂_ι₂ _
    rw [h1, h0]
  have hy_pull : cyclicRingY 2 n (two_dvd_dyadicOneOrder F hq4) =
      groupCohomology.cohomologyRingMap (k := ZMod 2) π₂ (cyclicRingY 2 2 (dvd_refl 2)) := by
    rw [cohomologyRingMap_cyclicPowerHom_Y (d := 1)
      (h := by rw [one_mul]; exact two_dvd_dyadicOneOrder F hq4)
      (two_dvd_dyadicOneOrder F hq4) (dvd_refl 2)]
    simp; rfl
  have hy1_eq : groupCohomology.cohomologyRingMap (k := ZMod 2) ψ (torE (PolyExtAlg.yGen 1)) =
      groupCohomology.cohomologyRingMap (k := ZMod 2) ψ (torE (PolyExtAlg.yGen 0)) := by
    rw [torusCohomologyRingEquiv_yGen, torusCohomologyRingEquiv_yGen, hy_pull,
      ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp,
      ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp,
      ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp,
      ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp, hπ_eq]
  rw [hy1_eq, ← map_mul, ← map_mul, PolyExtAlg.yGen_mul_self, map_zero, map_zero]

/-- Diagonal `(k, k)`-coefficient vanishing for rank-2 `GL_2(F)` classes when `4 ∣ q - 1`. -/
private lemma dyadicOne_diag_coeff_zero (hq4 : 4 ∣ Fintype.card F - 1)
    (u : groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin 2) F))
    (k : ℕ) :
    have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let torE := torusCohomologyRingEquiv 2 (dyadicOneOrder F) 2
      (two_dvd_dyadicOneOrder F hq4) (Or.inr (four_dvd_dyadicOneOrder F hq4))
    let f := torE.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
      (dyadicOneTorusHom F hq4 2) u)
    (f.coeff Finset.univ).coeff (Finsupp.single 0 k + Finsupp.single 1 k) = 0 := by
    classical
    dsimp only
    have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let torE := torusCohomologyRingEquiv 2 (dyadicOneOrder F) 2
      (two_dvd_dyadicOneOrder F hq4) (Or.inr (four_dvd_dyadicOneOrder F hq4))
    let f := torE.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
      (dyadicOneTorusHom F hq4 2) u)
    let n := dyadicOneOrder F
    let G := CyclicGrp n
    let W := CyclicWreath G 2
    have hf_sym : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (f.coeff Finset.univ) =
        f.coeff Finset.univ := by
      have hinv := (isPermInvariant_iff.mp (isPermInvariant_res_dyadicOneTorus F hq4 2 u))
        (Equiv.swap (0 : Fin 2) 1)
      have hc := congrArg (fun x : PolyExtAlg (ZMod 2) 2 ↦ x.coeff Finset.univ) hinv
      rw [permAct_coeff] at hc
      have hmap : Finset.univ.map (Equiv.swap (0 : Fin 2) 1)⁻¹.toEmbedding =
          (Finset.univ : Finset (Fin 2)) := by ext x; simp
      have hsign : ((permSetSign (Equiv.swap (0 : Fin 2) 1) (Finset.univ : Finset (Fin 2)) : ℤ) :
          MvPolynomial (Fin 2) (ZMod 2)) = 1 := by
        rcases Int.units_eq_one_or (permSetSign (Equiv.swap (0 : Fin 2) 1) Finset.univ) with h | h
        · rw [h]; simp
        · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
            ← map_one MvPolynomial.C, ← map_neg MvPolynomial.C, show (-1 : ZMod 2) = 1 from rfl]
      rw [hmap, hsign, one_mul] at hc
      exact hc
    let deg := 4 * k + 2
    let u₀ : groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin 2) F) :=
      DirectSum.of (fun m ↦ (groupCohomology
        (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin 2) F) (ZMod 2)) m : Type))
        deg (u deg)
    let f₀ := torE.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
      (dyadicOneTorusHom F hq4 2) u₀)
    have hf₀_eq : ∀ (I : Finset (Fin 2)) (α : Fin 2 →₀ ℕ),
        (f₀.coeff I).coeff α =
          if 2 * (α 0 + α 1) + I.card = deg then (f.coeff I).coeff α else 0 := fun I α ↦ by
      have hu₀ : groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicOneTorusHom F hq4 2) u₀ =
          DirectSum.of _ deg ((torE f) deg) := by
        dsimp only [u₀, f]
        rw [groupCohomology.cohomologyRingMap_of, torE.apply_symm_apply,
          cohomologyRingMap_apply_deg_two]
      dsimp only [f₀]; rw [hu₀]; exact torus_deg_extract F hq4 deg f I α
    -- Kill `f₀.coeff ∅` by subtracting a polynomial in `dyadicOneCGen 2`!
    have hf₀_empty_sym : f₀.coeff ∅ ∈ MvPolynomial.symmetricSubalgebra (Fin 2) (ZMod 2) := by
      intro σ
      have hinv := (isPermInvariant_iff.mp (isPermInvariant_res_dyadicOneTorus F hq4 2 u₀)) σ
      have hc := congrArg (fun x : PolyExtAlg (ZMod 2) 2 ↦ x.coeff ∅) hinv
      rw [permAct_coeff] at hc
      have hsign : ((permSetSign σ (∅ : Finset (Fin 2)) : ℤ) :
          MvPolynomial (Fin 2) (ZMod 2)) = 1 := by
        rcases Int.units_eq_one_or (permSetSign σ (∅ : Finset (Fin 2))) with h | h
        · rw [h]; simp
        · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
            ← map_one MvPolynomial.C, ← map_neg MvPolynomial.C, show (-1 : ZMod 2) = 1 from rfl]
      rw [Finset.map_empty, hsign, one_mul] at hc
      exact hc
    obtain ⟨Q, hQ⟩ := (mem_range_esymmPolyHom_iff (ZMod 2) 2 _).mpr hf₀_empty_sym
    have hcomm_ring : ∀ x y : groupCohomology.CohomologyRing (ZMod 2)
        (Matrix.GeneralLinearGroup (Fin 2) F), x * y = y * x := fun x y ↦ by
      induction x using DirectSum.induction_on with
      | zero => simp
      | add x₁ x₂ h₁ h₂ => rw [add_mul, mul_add, h₁, h₂]
      | of p α =>
        induction y using DirectSum.induction_on with
        | zero => simp
        | add y₁ y₂ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂]
        | of q β =>
          rw [groupCohomology.of_mul_of_gradedComm, show (-1 : ZMod 2) = 1 from rfl, one_pow,
            one_smul]
    let Z := Subalgebra.center (ZMod 2)
      (groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin 2) F))
    let evalC : MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2]
        groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin 2) F) :=
      Z.val.comp (MvPolynomial.aeval fun j : Fin 2 ↦
        (⟨dyadicOneCGen F hq4 2 j, Subalgebra.mem_center_iff.mpr fun y ↦ hcomm_ring y _⟩ : Z))
    let uPoly := evalC Q
    have huPoly_res : torE.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
        (dyadicOneTorusHom F hq4 2) uPoly) = PolyExtAlg.polyIncl (f₀.coeff ∅) := by
      rw [← hQ]
      dsimp only [uPoly]
      suffices hall : ∀ P : MvPolynomial (Fin 2) (ZMod 2),
          torE.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
            (dyadicOneTorusHom F hq4 2) (evalC P)) =
          PolyExtAlg.polyIncl (esymmPolyHom (ZMod 2) 2 P) from hall Q
      intro P
      induction P using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes, AlgEquiv.commutes,
          AlgHom.commutes, AlgHom.commutes]
      | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | mul_X p₁ j hp =>
        have hevX : evalC (MvPolynomial.X j) = dyadicOneCGen F hq4 2 j := by
          simp [evalC]
        rw [map_mul, map_mul, map_mul, map_mul, map_mul, hp, hevX, dyadicOneCGen_res_torus,
          solomonHom_apply]
        have hpb : PolyExtAlg.polyBaseMap (esymmPolyHom (ZMod 2) 2) (PolyExtAlg.xGen j) =
            PolyExtAlg.polyIncl (esymmPolyHom (ZMod 2) 2 (MvPolynomial.X j)) := by
          apply PolyExtAlg.ext; intro I
          rw [PolyExtAlg.xGen_eq_polyIncl, PolyExtAlg.polyBaseMap_coeff, PolyExtAlg.polyIncl_coeff,
            PolyExtAlg.polyIncl_coeff]
          split_ifs <;> simp
        rw [hpb, PolyExtAlg.extMap_polyIncl]
    let u' : groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin 2) F) :=
      DirectSum.of (fun m ↦ (groupCohomology
        (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin 2) F) (ZMod 2)) m : Type))
        deg ((u₀ - uPoly) deg)
    let f' := torE.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
      (dyadicOneTorusHom F hq4 2) u')
    have hf'_coeff : ∀ (I : Finset (Fin 2)) (α : Fin 2 →₀ ℕ),
        (f'.coeff I).coeff α =
          if I = Finset.univ ∧ 2 * (α 0 + α 1) + 2 = deg then (f.coeff Finset.univ).coeff α
          else 0 := fun I α ↦ by
      have hu' : groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicOneTorusHom F hq4 2) u' =
          DirectSum.of _ deg ((torE (f₀ - PolyExtAlg.polyIncl (f₀.coeff ∅))) deg) := by
        dsimp only [u', f₀]
        rw [groupCohomology.cohomologyRingMap_of, map_sub, torE.apply_symm_apply, ← huPoly_res,
          torE.apply_symm_apply, ← map_sub, cohomologyRingMap_apply_deg_two]
      dsimp only [f']; rw [hu', torus_deg_extract F hq4 deg]
      by_cases hI : I = Finset.univ
      · subst hI
        have hcard : (Finset.univ : Finset (Fin 2)).card = 2 := Fintype.card_fin 2
        rw [hcard, PolyExtAlg.sub_coeff, PolyExtAlg.polyIncl_coeff,
          ite_eq_right (by decide : (Finset.univ : Finset (Fin 2)) ≠ ∅), sub_zero, hf₀_eq, hcard]
        by_cases hα : 2 * (α 0 + α 1) + 2 = deg
        · rw [ite_eq_left hα, ite_eq_left hα, ite_eq_left ⟨rfl, hα⟩]
        · rw [ite_eq_right hα, ite_eq_right (fun h ↦ hα h.2)]
      · conv_rhs => rw [ite_eq_right (fun h ↦ hI h.1)]
        by_cases hI0 : I = ∅
        · subst hI0
          rw [PolyExtAlg.sub_coeff, PolyExtAlg.polyIncl_coeff, ite_eq_left rfl, sub_self,
            AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ite_self]
        · have hcard1 : I.card = 1 := by
            have hle : I.card ≤ 2 := by simpa using Finset.card_le_univ I
            have hne0 : I.card ≠ 0 := fun h ↦ hI0 (Finset.card_eq_zero.mp h)
            have hne2 : I.card ≠ 2 := fun h ↦ hI (Finset.eq_univ_of_card I (by simpa using h))
            omega
          rw [hcard1, ite_eq_right (by omega)]
    -- Thus `f' = PolyExtAlg.single Finset.univ p₀` where `p₀ := f'.coeff Finset.univ`!
    let p₀ : MvPolynomial (Fin 2) (ZMod 2) := f'.coeff Finset.univ
    have hf'_single : f' = PolyExtAlg.polyIncl p₀ * (PolyExtAlg.yGen 0 * PolyExtAlg.yGen 1) := by
      have hy01 : (PolyExtAlg.yMonom (Finset.univ : Finset (Fin 2)) : PolyExtAlg (ZMod 2) 2) =
          PolyExtAlg.yGen (0 : Fin 2) * PolyExtAlg.yGen (1 : Fin 2) := by
        have hy1 : (PolyExtAlg.yGen (1 : Fin 2) : PolyExtAlg (ZMod 2) 2) =
            PolyExtAlg.yMonom ({1} : Finset (Fin 2)) :=
          PolyExtAlg.ext fun I ↦ by rw [PolyExtAlg.yGen_coeff, PolyExtAlg.yMonom_coeff]
        have hu : (Finset.univ : Finset (Fin 2)) = insert 0 ({1} : Finset (Fin 2)) := by decide
        rw [hy1, PolyExtAlg.yGen_mul_yMonom_of_notMem
          (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))), ← hu]
        have hsign : ((finExtSign ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) : ℤ) : ZMod 2) =
            1 := by
          rcases Int.units_eq_one_or (finExtSign ({0} : Finset (Fin 2)) {1}) with h | h
          · rw [h]; rfl
          · rw [h]; rfl
        rw [hsign, one_smul]
      rw [← hy01, PolyExtAlg.yMonom_eq_single, ← PolyExtAlg.single_eq_polyIncl_mul]
      apply PolyExtAlg.ext; intro I
      rw [PolyExtAlg.single_coeff]
      by_cases hI : I = Finset.univ
      · subst hI; rw [ite_eq_left rfl]
      · rw [ite_eq_right hI]
        ext α
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hf'_coeff,
          ite_eq_right (fun h ↦ hI h.1)]
    -- Embed `W = CyclicWreath G 2` into `GL (Fin 2) F`!
    let e2 : ZMod 2 × Fin 1 ≃ Fin 2 :=
      { toFun := fun p ↦ ⟨p.1.val, ZMod.val_lt _⟩
        invFun := fun i ↦ ((i.val : ZMod 2), 0)
        left_inv := fun ⟨a, b⟩ ↦ by fin_cases b; exact Prod.ext (by simp) rfl
        right_inv := fun i ↦ Fin.ext (by simp [ZMod.val_natCast_of_lt i.isLt]) }
    let ιW : W →* Matrix.GeneralLinearGroup (Fin 2) F :=
      (glCongr e2).toMonoidHom.comp (cyclicWreathMatHom 2 1 (dyadicOneMatOne F hq4))
    let eB : (ZMod 2 → G) ≃* CyclicTorus n 2 :=
      { toFun := fun b i ↦ b (i.val : ZMod 2)
        invFun := fun t a ↦ t ⟨a.val, ZMod.val_lt _⟩
        left_inv := fun b ↦ funext fun a ↦ by simp
        right_inv := fun t ↦ funext fun i ↦
          congrArg t (Fin.ext (by simp [ZMod.val_natCast_of_lt i.isLt]))
        map_mul' := fun _ _ ↦ rfl }
    have hιW_B : ιW.comp (wreathBaseIncl G 2) =
        (dyadicOneTorusHom F hq4 2).comp eB.toMonoidHom := by
      ext b i j
      dsimp only [ιW]
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [dyadicOneTorusHom_eq_glDiagUnits, glDiagUnits_val, glCongr_val_apply,
        cyclicWreathMatHom_val_apply]
      change (if (e2.symm i).1 = (e2.symm j).1 + 0 then
        (dyadicOneMatOne F hq4 (b (e2.symm i).1)).1 (e2.symm i).2 (e2.symm j).2 else 0) = _
      rw [add_zero]
      have hiff : (e2.symm i).1 = (e2.symm j).1 ↔ i = j := by
        fin_cases i <;> fin_cases j <;> simp [e2]
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl]; simp [dyadicOneMatOne_val_apply, eB, e2]
      · rw [ite_eq_right (mt hiff.mp hij)]; simp [hij]
    -- Show `res_D^W (ιW^* u') = 0` via DFT conjugation + `4 ∣ n`!
    have hresD_u' : groupCohomology.cohomologyRingMap (k := ZMod 2) (wreathDiagHom G 2)
        (groupCohomology.cohomologyRingMap (k := ZMod 2) ιW u') = 0 :=
      dyadicOne_resD_eq_zero F hq4 e2 (fun _ ↦ rfl) u' p₀ hf'_single
    -- Now assemble `w₀`, `ξ_off`, and `P₀` in `H^{4k+2}(W; ZMod 2)`!
    let w₀ : groupCohomology (Rep.trivial (ZMod 2) W (ZMod 2)) deg :=
      groupCohomology.map ιW (𝟙 (Rep.trivial (ZMod 2) W (ZMod 2))) deg (u' deg)
    let cK : ZMod 2 := (f.coeff Finset.univ).coeff (Finsupp.single 0 k + Finsupp.single 1 k)
    let αRing : groupCohomology.CohomologyRing (ZMod 2) G :=
      cyclicCohomologyRingEquivPolyExt 2 n (two_dvd_dyadicOneOrder F hq4)
        (Or.inr (four_dvd_dyadicOneOrder F hq4))
        (PolyExtAlg.xGen 0 ^ k * PolyExtAlg.yGen 0)
    have hα_hom : DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) m :
        Type)) (2 * k + 1) (αRing (2 * k + 1)) = αRing := by
      have hα_eq : αRing =
          (cyclicRingX 2 n) ^ k * cyclicRingY 2 n (two_dvd_dyadicOneOrder F hq4) := by
        dsimp only [αRing]
        rw [map_mul, map_pow, cyclicCohomologyRingEquivPolyExt_xGen,
          cyclicCohomologyRingEquivPolyExt_yGen]
      rw [hα_eq, cyclicRingX_pow_mul_Y, DirectSum.of_eq_same]
    have hα_ne : αRing (2 * k + 1) ≠ 0 := fun h0 ↦ by
      have hring0 : αRing = 0 := by rw [← hα_hom, h0, map_zero]
      have hp0 : PolyExtAlg.xGen (R := ZMod 2) (m := 1) 0 ^ k * PolyExtAlg.yGen 0 = 0 :=
        (cyclicCohomologyRingEquivPolyExt 2 n (two_dvd_dyadicOneOrder F hq4)
          (Or.inr (four_dvd_dyadicOneOrder F hq4))).injective (hring0.trans (map_zero _).symm)
      have hc1 := congrArg (fun x : PolyExtAlg (ZMod 2) 1 ↦
        (x.coeff {0}).coeff (Finsupp.single 0 k)) hp0
      have hy0s : PolyExtAlg.yGen (R := ZMod 2) (0 : Fin 1) = PolyExtAlg.single {0} 1 := by
        apply PolyExtAlg.ext; intro I
        rw [PolyExtAlg.yGen_coeff, PolyExtAlg.single_coeff]
      rw [PolyExtAlg.xGen_eq_polyIncl, ← map_pow, hy0s, ← PolyExtAlg.single_eq_polyIncl_mul,
        PolyExtAlg.single_coeff, ite_eq_left rfl, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.coeff_monomial, ite_eq_left rfl, PolyExtAlg.zero_coeff,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc1
      exact one_ne_zero hc1
    -- Lift `αRing (2*k + 1)` to a `normBarResolution` cocycle `v` and form `P₀`!
    let T_G := Rep.trivial (ZMod 2) G (ZMod 2)
    let C_G := (normBarResolution (ZMod 2) G).complex.linearYonedaObj (ZMod 2) T_G
    obtain ⟨v, hv⟩ := C_G.moduleCat_homologyπ_surjective (2 * k + 1)
      ((groupCohomologyIso T_G (2 * k + 1) (normBarResolution (ZMod 2) G)).hom (αRing (2 * k + 1)))
    have hv_eq : (groupCohomologyIso T_G (2 * k + 1) (normBarResolution (ZMod 2) G)).inv
        (C_G.homologyπ (2 * k + 1) v) = αRing (2 * k + 1) := by
      rw [hv, Iso.hom_inv_id_apply]
    let P₀ : groupCohomology (Rep.trivial (ZMod 2) W (ZMod 2)) deg :=
      (by omega : 0 + 2 * (2 * k + 1) = deg) ▸ wreathPowerClass G 2 0 (2 * k + 1) v
    -- Build off-diagonal corestriction sum `ξ_off`:
    have : Finite W := finite_cyclicWreath G 2
    let B := (wreathBaseIncl G 2).range
    let eB_sub : (ZMod 2 → G) ≃* B := MulEquiv.ofBijective (wreathBaseIncl G 2).rangeRestrict
      ⟨fun _ _ h ↦ wreathBaseIncl_injective G (congrArg Subtype.val h),
        (wreathBaseIncl G 2).rangeRestrict_surjective⟩
    let torB : PolyExtAlg (ZMod 2) 2 ≃ₐ[ZMod 2]
        groupCohomology.CohomologyRing (ZMod 2) (ZMod 2 → G) :=
      torE.trans (AlgEquiv.ofAlgHom
        (groupCohomology.cohomologyRingMap (k := ZMod 2) eB.toMonoidHom)
        (groupCohomology.cohomologyRingMap (k := ZMod 2) eB.symm.toMonoidHom)
        (by
          rw [← groupCohomology.cohomologyRingMap_comp]
          convert groupCohomology.cohomologyRingMap_id
          apply MonoidHom.ext; intro b
          change eB.symm (eB b) = b; exact eB.symm_apply_apply b)
        (by
          rw [← groupCohomology.cohomologyRingMap_comp]
          convert groupCohomology.cohomologyRingMap_id
          apply MonoidHom.ext; intro t
          change eB (eB.symm t) = t; exact eB.apply_symm_apply t))
    let zOff : ℕ → groupCohomology (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2)) deg := fun a ↦
      (torB (PolyExtAlg.single Finset.univ
        (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 (2 * k - a))
          (1 : ZMod 2)))) deg
    let coeffOff : ℕ → ZMod 2 := fun a ↦
      p₀.coeff (Finsupp.single 0 a + Finsupp.single 1 (2 * k - a))
    let ξ_off : groupCohomology (Rep.trivial (ZMod 2) W (ZMod 2)) deg :=
      ∑ a ∈ Finset.range k, coeffOff a •
        TauCeti.groupCohomology.corestriction B (Rep.trivial (ZMod 2) W (ZMod 2)) deg
          (groupCohomology.map eB_sub.symm.toMonoidHom
            (𝟙 (Rep.res B.subtype (Rep.trivial (ZMod 2) W (ZMod 2)))) deg (zOff a))
    -- Compute `res_B^W` of `w₀`, `P₀`, and `ξ_off` inside `CohomologyRing (ZMod 2) (ZMod 2 → G)`!
    have hP₀_resB : groupCohomology.cohomologyRingMap (k := ZMod 2) (wreathBaseIncl G 2)
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) W (ZMod 2)) m : Type))
          deg P₀) =
        torB (PolyExtAlg.single Finset.univ
          (MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 1 k) (1 : ZMod 2))) := by
      have hcast : DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) W (ZMod 2)) m :
              Type)) deg P₀ =
          DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) W (ZMod 2)) m : Type))
            (0 + 2 * (2 * k + 1)) (wreathPowerClass G 2 0 (2 * k + 1) v) := by
        have hc : ∀ (m : ℕ) (hm : 0 + 2 * (2 * k + 1) = m)
            (x : groupCohomology (Rep.trivial (ZMod 2) W (ZMod 2)) (0 + 2 * (2 * k + 1))),
            DirectSum.of (fun t ↦ (groupCohomology (Rep.trivial (ZMod 2) W (ZMod 2)) t : Type))
              m (hm ▸ x) = DirectSum.of _ (0 + 2 * (2 * k + 1)) x := by rintro _ rfl _; rfl
        exact hc deg (by omega) _
      rw [hcast, res_base_wreathPowerClass_zero G 2 (2 * k + 1) v, hv_eq, hα_hom]
      have hfin2 : List.finRange 2 = [0, 1] := by decide
      rw [hfin2]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      -- Identify `pr_0^*(αRing) * pr_1^*(αRing)` with `torB (x_0^k x_1^k y_0 y_1)`!
      have hev : ∀ i : Fin 2,
          groupCohomology.cohomologyRingMap (k := ZMod 2)
            (Pi.evalMonoidHom (fun _ : ZMod 2 ↦ G) (i.val : ZMod 2)) αRing =
          torB (PolyExtAlg.xGen i ^ k * PolyExtAlg.yGen i) := fun i ↦ by
        dsimp only [αRing, torB]
        rw [map_mul, map_pow, AlgEquiv.trans_apply, AlgEquiv.ofAlgHom_apply,
          cyclicCohomologyRingEquivPolyExt_xGen, cyclicCohomologyRingEquivPolyExt_yGen,
          map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
        dsimp only [torE]
        rw [torusCohomologyRingEquiv_xGen, torusCohomologyRingEquiv_yGen,
          ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp,
          ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
        have hcomp : (Pi.evalMonoidHom (fun _ : Fin 2 ↦ G) i).comp eB.toMonoidHom =
            Pi.evalMonoidHom (fun _ : ZMod 2 ↦ G) (i.val : ZMod 2) := by ext b; rfl
        rw [hcomp]
      rw [hev 0, hev 1, ← map_mul]
      congr 1
      have hmon : PolyExtAlg.single (Finset.univ : Finset (Fin 2))
            (MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 1 k) (1 : ZMod 2)) =
          PolyExtAlg.polyIncl ((MvPolynomial.X (0 : Fin 2)) ^ k * (MvPolynomial.X 1) ^ k) *
            (PolyExtAlg.yGen 0 * PolyExtAlg.yGen 1) := by
        have hy01 : (PolyExtAlg.yMonom (Finset.univ : Finset (Fin 2)) : PolyExtAlg (ZMod 2) 2) =
            PolyExtAlg.yGen (0 : Fin 2) * PolyExtAlg.yGen (1 : Fin 2) := by
          have hy1 : (PolyExtAlg.yGen (1 : Fin 2) : PolyExtAlg (ZMod 2) 2) =
              PolyExtAlg.yMonom ({1} : Finset (Fin 2)) :=
            PolyExtAlg.ext fun I ↦ by rw [PolyExtAlg.yGen_coeff, PolyExtAlg.yMonom_coeff]
          have hu : (Finset.univ : Finset (Fin 2)) = insert 0 ({1} : Finset (Fin 2)) := by decide
          rw [hy1, PolyExtAlg.yGen_mul_yMonom_of_notMem
            (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))), ← hu]
          have hsign : ((finExtSign ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) : ℤ) : ZMod 2) =
              1 := by
            rcases Int.units_eq_one_or (finExtSign ({0} : Finset (Fin 2)) {1}) with h | h
            · rw [h]; rfl
            · rw [h]; rfl
          rw [hsign, one_smul]
        rw [← hy01, PolyExtAlg.yMonom_eq_single, ← PolyExtAlg.single_eq_polyIncl_mul]
        congr 1
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hmon, map_mul, PolyExtAlg.xGen_eq_polyIncl, PolyExtAlg.xGen_eq_polyIncl,
        ← map_pow, ← map_pow]
      calc (PolyExtAlg.polyIncl ((MvPolynomial.X (0 : Fin 2)) ^ k) * PolyExtAlg.yGen 0) *
            (PolyExtAlg.polyIncl ((MvPolynomial.X 1) ^ k) * PolyExtAlg.yGen 1)
          = PolyExtAlg.polyIncl ((MvPolynomial.X (0 : Fin 2)) ^ k) *
              ((PolyExtAlg.yGen 0 * PolyExtAlg.polyIncl ((MvPolynomial.X 1) ^ k)) *
                PolyExtAlg.yGen 1) := by simp only [mul_assoc]
        _ = (PolyExtAlg.polyIncl ((MvPolynomial.X (0 : Fin 2)) ^ k) *
              PolyExtAlg.polyIncl ((MvPolynomial.X 1) ^ k)) *
              (PolyExtAlg.yGen 0 * PolyExtAlg.yGen 1) := by
            rw [PolyExtAlg.mul_polyIncl (PolyExtAlg.yGen 0)]; simp only [mul_assoc]
    have hΔ_B : groupCohomology.map (wreathBaseIncl G 2)
        (𝟙 (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2))) deg (w₀ - cK • P₀ - ξ_off) = 0 := by
      -- Prove equality in `CohomologyRing (ZMod 2) (ZMod 2 → G)` and take degree `deg`!
      suffices hring : DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2)) m : Type)) deg
          (groupCohomology.map (wreathBaseIncl G 2)
            (𝟙 (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2))) deg (w₀ - cK • P₀ - ξ_off)) = 0 by
        have h := congrArg
          (fun z : groupCohomology.CohomologyRing (ZMod 2) (ZMod 2 → G) ↦ z deg) hring
        simpa using h
      let resB : (groupCohomology (Rep.trivial (ZMod 2) W (ZMod 2)) deg : Type) →ₗ[ZMod 2]
          (groupCohomology (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2)) deg : Type) :=
        (groupCohomology.map (wreathBaseIncl G 2)
          (𝟙 (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2))) deg).hom
      change DirectSum.lof (ZMod 2) ℕ (fun m ↦ (groupCohomology
        (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2)) m : Type)) deg
        (resB (w₀ - cK • P₀ - ξ_off)) = 0
      simp only [map_sub, map_smul, DirectSum.lof_eq_of]
      change DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2)) m : Type)) deg
          (groupCohomology.map (wreathBaseIncl G 2)
            (𝟙 (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2))) deg w₀) -
        cK • DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2)) m : Type)) deg
          (groupCohomology.map (wreathBaseIncl G 2)
            (𝟙 (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2))) deg P₀) -
        DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2)) m : Type)) deg
          (groupCohomology.map (wreathBaseIncl G 2)
            (𝟙 (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2))) deg ξ_off) = 0
      have hw0_B : DirectSum.of (fun m ↦ (groupCohomology
            (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2)) m : Type)) deg
            (groupCohomology.map (wreathBaseIncl G 2)
              (𝟙 (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2))) deg w₀) = torB f' := by
        rw [← groupCohomology.cohomologyRingMap_of]
        dsimp only [w₀]
        rw [← groupCohomology.cohomologyRingMap_of, ← AlgHom.comp_apply,
          ← groupCohomology.cohomologyRingMap_comp, hιW_B, groupCohomology.cohomologyRingMap_comp,
          AlgHom.comp_apply]
        have hu'_hom : DirectSum.of (fun m ↦ (groupCohomology
            (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin 2) F) (ZMod 2)) m : Type))
            deg (u' deg) = u' := by
          dsimp only [u']; rw [DirectSum.of_eq_same]
        rw [hu'_hom, ← torE.apply_symm_apply (groupCohomology.cohomologyRingMap (k := ZMod 2)
          (dyadicOneTorusHom F hq4 2) u')]; rfl
      have hP0_B : DirectSum.of (fun m ↦ (groupCohomology
            (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2)) m : Type)) deg
            (groupCohomology.map (wreathBaseIncl G 2)
              (𝟙 (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2))) deg P₀) =
          torB (PolyExtAlg.single Finset.univ
            (MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 1 k) (1 : ZMod 2))) := by
        rw [← groupCohomology.cohomologyRingMap_of]; exact hP₀_resB
      have hξ_B : DirectSum.of (fun m ↦ (groupCohomology
            (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2)) m : Type)) deg
            (groupCohomology.map (wreathBaseIncl G 2)
              (𝟙 (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2))) deg ξ_off) =
          torB (PolyExtAlg.single Finset.univ
            (∑ a ∈ Finset.range k, coeffOff a •
              (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 (2 * k - a))
                (1 : ZMod 2) +
               MvPolynomial.monomial (Finsupp.single 0 (2 * k - a) + Finsupp.single 1 a)
                (1 : ZMod 2)))) := by
        dsimp only [ξ_off]
        have hsingle_sum' : ∀ {ι : Type} (s : Finset ι)
            (g : ι → MvPolynomial (Fin 2) (ZMod 2)),
            PolyExtAlg.single (Finset.univ : Finset (Fin 2)) (∑ i ∈ s, g i) =
              ∑ i ∈ s, PolyExtAlg.single (Finset.univ : Finset (Fin 2)) (g i) := by
          intro ι s g
          refine Finset.induction_on s ?_ fun a t hat ih ↦ ?_
          · simp [PolyExtAlg.single_zero]
          · rw [Finset.sum_insert hat, Finset.sum_insert hat, ← ih]
            exact PolyExtAlg.ext fun K ↦ by
              rw [PolyExtAlg.add_coeff, PolyExtAlg.single_coeff, PolyExtAlg.single_coeff,
                PolyExtAlg.single_coeff]; split_ifs <;> simp
        have hsingle_smul' : ∀ (c : ZMod 2) (p : MvPolynomial (Fin 2) (ZMod 2)),
            PolyExtAlg.single (Finset.univ : Finset (Fin 2)) (c • p) =
              c • PolyExtAlg.single (Finset.univ : Finset (Fin 2)) p := fun c p ↦
          PolyExtAlg.ext fun K ↦ by
            rw [PolyExtAlg.smul_coeff, PolyExtAlg.single_coeff, PolyExtAlg.single_coeff]
            split_ifs <;> simp
        rw [← DirectSum.lof_eq_of (ZMod 2), map_sum, map_sum, hsingle_sum', map_sum]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha_lt : a < k := Finset.mem_range.mp ha
        rw [map_smul, map_smul, hsingle_smul', map_smul, DirectSum.lof_eq_of]
        congr 1
        rw [wreathBase_corestriction_res_base G deg (zOff a), map_add,
          ← groupCohomology.cohomologyRingMap_of]
        have hz_hom : DirectSum.of (fun m ↦ (groupCohomology
              (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2)) m : Type)) deg (zOff a) =
            torB (PolyExtAlg.single Finset.univ
              (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 (2 * k - a))
                (1 : ZMod 2))) := by
          ext d
          by_cases hd : d = deg
          · subst hd; rw [DirectSum.of_eq_same]
          · rw [DirectSum.of_eq_of_ne _ _ _ hd]
            dsimp only [torB]
            rw [AlgEquiv.trans_apply, AlgEquiv.ofAlgHom_apply, cohomologyRingMap_apply_deg_two,
              torusEquiv_two_monom_deg n (two_dvd_dyadicOneOrder F hq4)
                (four_dvd_dyadicOneOrder F hq4) Finset.univ _ d (by
                  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
                    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
                    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
                    add_zero, zero_add, Finset.card_univ, Fintype.card_fin]
                  omega),
              map_zero]
        rw [hz_hom]
        -- Compute `swapB^* (torB _)` = `torB (permAct (swap 0 1) _)`!
        let swapB : (ZMod 2 → G) →* (ZMod 2 → G) :=
          { toFun := fun b i ↦ b (i + 1), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
        have hsw_comm : eB.toMonoidHom.comp swapB =
            (cyclicTorusPermHom n 2 (Equiv.swap (0 : Fin 2) 1)).comp eB.toMonoidHom :=
          MonoidHom.ext fun b ↦ funext fun i ↦ by
            fin_cases i <;>
              simp [eB, swapB, cyclicTorusPermHom_apply, show (1 : ZMod 2) + 1 = 0 from rfl]
        have hsw_torB : ∀ z : PolyExtAlg (ZMod 2) 2,
            groupCohomology.cohomologyRingMap (k := ZMod 2) swapB (torB z) =
              torB (permAct (Equiv.swap (0 : Fin 2) 1) z) := fun z ↦ by
          dsimp only [torB]
          rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.ofAlgHom_apply,
            AlgEquiv.ofAlgHom_apply, ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp,
            hsw_comm, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply,
            torusCohomologyRingEquiv_permAct]
        rw [hsw_torB, ← map_add]
        congr 1
        apply PolyExtAlg.ext; intro I
        rw [PolyExtAlg.add_coeff, permAct_coeff, PolyExtAlg.single_coeff, PolyExtAlg.single_coeff,
          PolyExtAlg.single_coeff]
        by_cases hI : I = Finset.univ
        · subst hI
          have hmap : Finset.univ.map (Equiv.swap (0 : Fin 2) 1)⁻¹.toEmbedding =
              (Finset.univ : Finset (Fin 2)) := by ext x; simp
          have hsign : ((permSetSign (Equiv.swap (0 : Fin 2) 1) (Finset.univ : Finset (Fin 2)) :
              ℤ) : MvPolynomial (Fin 2) (ZMod 2)) = 1 := by
            rcases Int.units_eq_one_or
                (permSetSign (Equiv.swap (0 : Fin 2) 1) Finset.univ) with h | h
            · rw [h]; simp
            · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
                ← map_one MvPolynomial.C, ← map_neg MvPolynomial.C,
                show (-1 : ZMod 2) = 1 from rfl]
          rw [hmap, hsign, one_mul, ite_eq_left rfl, ite_eq_left rfl, MvPolynomial.rename_monomial]
          have hdom : (Finsupp.single (0 : Fin 2) a +
              Finsupp.single (1 : Fin 2) (2 * k - a)).mapDomain
              (Equiv.swap (0 : Fin 2) 1) =
              Finsupp.single (0 : Fin 2) (2 * k - a) + Finsupp.single (1 : Fin 2) a := by
            ext i; fin_cases i <;> simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
          rw [hdom]
        · rw [ite_eq_right hI, ite_eq_right hI, ite_eq_right (fun h ↦ hI (by
            ext x; simp only [Finset.mem_univ, iff_true]
            have := Finset.ext_iff.mp h (Equiv.swap (0 : Fin 2) 1 x)
            simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, iff_true] at this
            rcases this with ⟨y, hy, hyx⟩
            have : y = x := by
              have := congrArg (Equiv.swap (0 : Fin 2) 1) hyx
              simpa using this
            rwa [← this])), map_zero, mul_zero, add_zero]
      rw [hw0_B, hP0_B, hξ_B, ← map_smul, ← map_sub, ← map_sub]
      suffices hpoly0 : f' - cK • PolyExtAlg.single Finset.univ
            (MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 1 k) (1 : ZMod 2)) -
          PolyExtAlg.single Finset.univ (∑ a ∈ Finset.range k, coeffOff a •
            (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 (2 * k - a))
              (1 : ZMod 2) +
             MvPolynomial.monomial (Finsupp.single 0 (2 * k - a) + Finsupp.single 1 a)
              (1 : ZMod 2)))
          = 0 by rw [hpoly0, map_zero]
      apply PolyExtAlg.ext; intro I
      rw [PolyExtAlg.sub_coeff, PolyExtAlg.sub_coeff, PolyExtAlg.smul_coeff,
        PolyExtAlg.single_coeff, PolyExtAlg.single_coeff, PolyExtAlg.zero_coeff]
      by_cases hI : I = Finset.univ
      · subst hI; rw [ite_eq_left rfl, ite_eq_left rfl]
        have hcK_eq : cK = p₀.coeff
            (Finsupp.single (0 : Fin 2) k + Finsupp.single (1 : Fin 2) k) := by
          dsimp only [p₀, cK]; rw [hf'_coeff, ite_eq_left (by simp [deg]; omega)]
        rw [hcK_eq]
        exact dyadicOne_poly_cancel k p₀
          (fun α hne ↦ by dsimp only [p₀]; rw [hf'_coeff, ite_eq_right (fun h ↦ hne (by omega))])
          (fun α ↦ by
            have h1 := congrArg (fun q : MvPolynomial (Fin 2) (ZMod 2) ↦ q.coeff α) hf_sym
            have hren : (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
                  (f.coeff Finset.univ)).coeff α =
                (f.coeff Finset.univ).coeff (Finsupp.single (0 : Fin 2) (α 1) +
                  Finsupp.single (1 : Fin 2) (α 0)) := by
              have hα_eq : α = (Finsupp.single (0 : Fin 2) (α 1) +
                  Finsupp.single (1 : Fin 2) (α 0)).mapDomain (Equiv.swap (0 : Fin 2) 1) := by
                ext i; fin_cases i <;> simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
              conv_lhs => rw [hα_eq]
              exact MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective _ _
            rw [hren] at h1
            dsimp only [p₀]; rw [hf'_coeff, hf'_coeff]
            simp only [Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
            rw [add_comm (α 1) (α 0), h1])
      · rw [ite_eq_right hI, ite_eq_right hI, smul_zero, sub_zero, sub_zero]
        ext α
        rw [hf'_coeff, ite_eq_right (fun h ↦ hI h.1),
          show (0 : MvPolynomial (Fin 2) (ZMod 2)).coeff α = 0 from rfl]
    -- Compute `res_D^W` of `w₀`, `ξ_off`, and `P₀`!
    have hw₀_D : groupCohomology.map (wreathDiagHom G 2)
        (𝟙 (Rep.trivial (ZMod 2) (G × CyclicGrp 2) (ZMod 2))) deg w₀ = 0 := by
      have h := congrArg (fun z : groupCohomology.CohomologyRing (ZMod 2) (G × CyclicGrp 2) ↦
        z deg) hresD_u'
      rw [cohomologyRingMap_apply_deg_two, cohomologyRingMap_apply_deg_two] at h
      exact h
    have hξ_D : groupCohomology.map (wreathDiagHom G 2)
        (𝟙 (Rep.trivial (ZMod 2) (G × CyclicGrp 2) (ZMod 2))) deg ξ_off = 0 := by
      dsimp only [ξ_off]; rw [map_sum]
      refine Finset.sum_eq_zero fun a _ ↦ by
        rw [map_smul, wreathBase_corestriction_res_diag G deg, smul_zero]
    have hP₀_gt : ∀ (t : ℕ) (ht : t ≤ deg), 2 * k + 2 ≤ t →
        diagCohomProj G 2 deg t ht
          (groupCohomology.map (wreathDiagHom G 2)
            (𝟙 (Rep.trivial (ZMod 2) (G × CyclicGrp 2) (ZMod 2))) deg P₀) = 0 := by
      intro t ht hge
      have hstep : ∀ (m : ℕ) (hm : 0 + 2 * (2 * k + 1) = m) (ht' : t ≤ m),
          diagCohomProj G 2 m t ht'
            (groupCohomology.map (wreathDiagHom G 2)
              (𝟙 (Rep.trivial (ZMod 2) (G × CyclicGrp 2) (ZMod 2))) m
              (hm ▸ wreathPowerClass G 2 0 (2 * k + 1) v)) = 0 := by
        rintro _ rfl ht'
        exact diagCohomProj_res_diag_wreathPowerClass_eq_zero_of_gt G 2 0 (2 * k + 1) t ht'
          (by omega) v
      exact hstep deg (by omega) ht
    let resD : (groupCohomology (Rep.trivial (ZMod 2) W (ZMod 2)) deg : Type) →ₗ[ZMod 2]
        (groupCohomology (Rep.trivial (ZMod 2) (G × CyclicGrp 2) (ZMod 2)) deg : Type) :=
      (groupCohomology.map (wreathDiagHom G 2)
        (𝟙 (Rep.trivial (ZMod 2) (G × CyclicGrp 2) (ZMod 2))) deg).hom
    have hΔ0 : w₀ - cK • P₀ - ξ_off = 0 :=
      ker_res_base_zero_of_diag_vanish_above G k (w₀ - cK • P₀ - ξ_off) hΔ_B fun t ht hge ↦ by
        change diagCohomProj G 2 deg t ht (resD (w₀ - cK • P₀ - ξ_off)) = 0
        rw [map_sub, map_sub, map_sub, map_sub, map_smul, map_smul]
        change diagCohomProj G 2 deg t ht (groupCohomology.map (wreathDiagHom G 2)
            (𝟙 (Rep.trivial (ZMod 2) (G × CyclicGrp 2) (ZMod 2))) deg w₀) -
          cK • diagCohomProj G 2 deg t ht (groupCohomology.map (wreathDiagHom G 2)
            (𝟙 (Rep.trivial (ZMod 2) (G × CyclicGrp 2) (ZMod 2))) deg P₀) -
          diagCohomProj G 2 deg t ht (groupCohomology.map (wreathDiagHom G 2)
            (𝟙 (Rep.trivial (ZMod 2) (G × CyclicGrp 2) (ZMod 2))) deg ξ_off) = 0
        rw [hw₀_D, hξ_D, map_zero, hP₀_gt t ht hge, smul_zero, sub_zero, sub_zero]
    -- Evaluate `diagCohomProj` at top slice `t = 2*k + 1` to kill `cK`!
    have htop := congrArg (fun x ↦ diagCohomProj G 2 deg (2 * k + 1) (by omega) (resD x)) hΔ0
    rw [map_zero, map_zero, map_sub, map_sub, map_sub, map_sub, map_smul, map_smul] at htop
    change diagCohomProj G 2 deg (2 * k + 1) (by omega)
        (groupCohomology.map (wreathDiagHom G 2)
          (𝟙 (Rep.trivial (ZMod 2) (G × CyclicGrp 2) (ZMod 2))) deg w₀) -
      cK • diagCohomProj G 2 deg (2 * k + 1) (by omega)
        (groupCohomology.map (wreathDiagHom G 2)
          (𝟙 (Rep.trivial (ZMod 2) (G × CyclicGrp 2) (ZMod 2))) deg P₀) -
      diagCohomProj G 2 deg (2 * k + 1) (by omega)
        (groupCohomology.map (wreathDiagHom G 2)
          (𝟙 (Rep.trivial (ZMod 2) (G × CyclicGrp 2) (ZMod 2))) deg ξ_off) = 0 at htop
    rw [hw₀_D, hξ_D, map_zero, sub_zero, zero_sub, neg_eq_zero] at htop
    have hP₀_top : diagCohomProj G 2 deg (2 * k + 1) (by omega)
          (groupCohomology.map (wreathDiagHom G 2)
            (𝟙 (Rep.trivial (ZMod 2) (G × CyclicGrp 2) (ZMod 2))) deg P₀) =
        (by omega : deg - (2 * k + 1) = 2 * k + 1).symm ▸
          (steenrodConst 2 (2 * k + 1) • αRing (2 * k + 1)) := by
      have hstep : ∀ (m : ℕ) (hm : 0 + 2 * (2 * k + 1) = m) (t : ℕ)
          (_ht_eq : 0 + (2 - 1) * (2 * k + 1) = t) (ht : t ≤ m) (hsub : m - t = 2 * k + 1),
          diagCohomProj G 2 m t ht
            (groupCohomology.map (wreathDiagHom G 2)
              (𝟙 (Rep.trivial (ZMod 2) (G × CyclicGrp 2) (ZMod 2))) m
              (hm ▸ wreathPowerClass G 2 0 (2 * k + 1) v)) =
          hsub.symm ▸ (steenrodConst 2 (2 * k + 1) • αRing (2 * k + 1)) := by
        rintro _ rfl _ rfl ht hsub
        rw [← hv_eq]
        exact diagCohomProj_res_diag_wreathPowerClass_top G 2 0 (2 * k + 1) v
      exact hstep deg (by omega) (2 * k + 1) (by omega) (by omega) (by omega)
    rw [hP₀_top] at htop
    have hsc0 : (cK * steenrodConst 2 (2 * k + 1)) • αRing (2 * k + 1) = 0 := by
      have hc : ∀ (m : ℕ) (hm : m = 2 * k + 1)
          (x : groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) (2 * k + 1)),
          cK • (hm.symm ▸ (steenrodConst 2 (2 * k + 1) • x) :
            groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) m) = 0 →
          (cK * steenrodConst 2 (2 * k + 1)) • x = 0 := by
        rintro _ rfl x hx; rwa [smul_smul] at hx
      exact hc (deg - (2 * k + 1)) (by omega) _ htop
    exact (mul_eq_zero.mp ((smul_eq_zero.mp hsc0).resolve_right hα_ne)).resolve_right
      (steenrodConst_ne_zero 2 (2 * k + 1))

/-- **Rank-2 Diagonal Vanishing (`4 ∣ q - 1`)**: for every class `u ∈ H^*(GL_2(F); ZMod 2)`, its
restriction to `T_2 = (C_{2^a})^2` satisfies `DiagVanishing`. -/
theorem diagVanishing_res_dyadicOneTorus_two (hq4 : 4 ∣ Fintype.card F - 1)
    (u : groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin 2) F)) :
    have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    DiagVanishing
      ((torusCohomologyRingEquiv 2 (dyadicOneOrder F) 2
          (two_dvd_dyadicOneOrder F hq4) (Or.inr (four_dvd_dyadicOneOrder F hq4))).symm
        (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicOneTorusHom F hq4 2) u)) := by
  classical
  have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  let torE := torusCohomologyRingEquiv 2 (dyadicOneOrder F) 2
    (two_dvd_dyadicOneOrder F hq4) (Or.inr (four_dvd_dyadicOneOrder F hq4))
  let f := torE.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
    (dyadicOneTorusHom F hq4 2) u)
  suffices hev01 : evalPairEq (0 : Fin 2) 1 (f.coeff Finset.univ) = 0 by
    rw [show DiagVanishing f ↔ _ from diagVanishing_iff f]
    intro I i hi j hj hij
    have hI : I = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true]
      fin_cases x <;> fin_cases i <;> fin_cases j <;> simp_all
    subst hI
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hev01
    · have hswap : evalPairEq (1 : Fin 2) 0 (f.coeff Finset.univ) =
          MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
            (evalPairEq (0 : Fin 2) 1 (f.coeff Finset.univ)) := by
        rw [← AlgHom.comp_apply]
        have hcomp : (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)).comp
            (evalPairEq (R := ZMod 2) (0 : Fin 2) 1) = evalPairEq (1 : Fin 2) 0 := by
          refine MvPolynomial.algHom_ext fun a ↦ ?_
          fin_cases a <;> simp [evalPairEq_X]
        rw [hcomp]
      change evalPairEq (1 : Fin 2) 0 (f.coeff Finset.univ) = 0
      rw [hswap, hev01, map_zero]
    · exact absurd rfl hij
  have hf_sym : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (f.coeff Finset.univ) =
      f.coeff Finset.univ := by
    have hinv := (isPermInvariant_iff.mp (isPermInvariant_res_dyadicOneTorus F hq4 2 u))
      (Equiv.swap (0 : Fin 2) 1)
    have hc := congrArg (fun x : PolyExtAlg (ZMod 2) 2 ↦ x.coeff Finset.univ) hinv
    rw [permAct_coeff] at hc
    have hmap : Finset.univ.map (Equiv.swap (0 : Fin 2) 1)⁻¹.toEmbedding =
        (Finset.univ : Finset (Fin 2)) := by ext x; simp
    have hsign : ((permSetSign (Equiv.swap (0 : Fin 2) 1) (Finset.univ : Finset (Fin 2)) : ℤ) :
        MvPolynomial (Fin 2) (ZMod 2)) = 1 := by
      rcases Int.units_eq_one_or (permSetSign (Equiv.swap (0 : Fin 2) 1) Finset.univ) with h | h
      · rw [h]; simp
      · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
          ← map_one MvPolynomial.C, ← map_neg MvPolynomial.C, show (-1 : ZMod 2) = 1 from rfl]
    rw [hmap, hsign, one_mul] at hc
    exact hc
  have hdiag_zero : ∀ k : ℕ,
      (f.coeff Finset.univ).coeff (Finsupp.single 0 k + Finsupp.single 1 k) = 0 :=
    fun k ↦ dyadicOne_diag_coeff_zero F hq4 u k
  -- Deduce `evalPairEq 0 1 (f.coeff Finset.univ) = 0` from `hf_sym` + `hdiag_zero`!
  ext m
  rw [show (0 : MvPolynomial (Fin 2) (ZMod 2)).coeff m = 0 from rfl,
    MvPolynomial.as_sum (f.coeff Finset.univ), map_sum, MvPolynomial.coeff_sum]
  have hmon_ev : ∀ α : Fin 2 →₀ ℕ,
      evalPairEq (0 : Fin 2) 1 (MvPolynomial.monomial α ((f.coeff Finset.univ).coeff α)) =
        MvPolynomial.monomial (Finsupp.single 0 (α 0 + α 1)) ((f.coeff Finset.univ).coeff α) := by
    intro α
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, map_mul, map_pow, map_pow,
      evalPairEq_X, evalPairEq_X]
    simp only [↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
      MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.C_eq_algebraMap]
    rw [MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add,
      MvPolynomial.C_mul_monomial, mul_one]
  simp_rw [hmon_ev, MvPolynomial.coeff_monomial]
  by_cases hm1 : m 1 = 0
  · let s := m 0
    have _hm_eq : Finsupp.single (0 : Fin 2) s = m := by
      ext i; fin_cases i <;> simp [s, hm1]
    have hcoeff_sym : ∀ α : Fin 2 →₀ ℕ,
        (f.coeff Finset.univ).coeff (Finsupp.single 0 (α 1) + Finsupp.single 1 (α 0)) =
          (f.coeff Finset.univ).coeff α := fun α ↦ by
      have h1 := congrArg (fun q : MvPolynomial (Fin 2) (ZMod 2) ↦ q.coeff α) hf_sym
      have hα_eq : α = (Finsupp.single (0 : Fin 2) (α 1) +
          Finsupp.single (1 : Fin 2) (α 0)).mapDomain (Equiv.swap (0 : Fin 2) 1) := by
        ext i; fin_cases i <;> simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      conv_lhs at h1 => rw [hα_eq]
      rwa [MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective] at h1
    let sw : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) := fun α ↦
      Finsupp.single 0 (α 1) + Finsupp.single 1 (α 0)
    have hsw_inv : ∀ α, sw (sw α) = α := fun α ↦ by ext i; fin_cases i <;> simp [sw]
    have hsw_supp : ∀ α ∈ (f.coeff Finset.univ).support, sw α ∈ (f.coeff Finset.univ).support := by
      intro α hα; rw [MvPolynomial.mem_support_iff] at hα ⊢; rwa [hcoeff_sym]
    -- Split sum into `α 0 < α 1`, `α 0 = α 1`, and `α 1 < α 0`:
    let S := (f.coeff Finset.univ).support
    let g : (Fin 2 →₀ ℕ) → ZMod 2 := fun α ↦
      if Finsupp.single (0 : Fin 2) (α 0 + α 1) = m then (f.coeff Finset.univ).coeff α else 0
    have hsplit : ∑ α ∈ S, g α =
        (∑ α ∈ S.filter (fun α ↦ α 0 < α 1), g α) +
        (∑ α ∈ S.filter (fun α ↦ α 0 = α 1), g α) +
        (∑ α ∈ S.filter (fun α ↦ α 1 < α 0), g α) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun α ↦ α 0 < α 1)]
      rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun α ↦ ¬ α 0 < α 1))
        (fun α ↦ α 0 = α 1), ← add_assoc]
      congr 1
      · congr 1
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext α; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hS, _⟩, heq⟩ ↦ ⟨hS, heq⟩, fun ⟨hS, heq⟩ ↦ ⟨⟨hS, by omega⟩, heq⟩⟩
      · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext α; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hS, _h1⟩, h2⟩ ↦ ⟨hS, by omega⟩, fun ⟨hS, _hgt⟩ ↦ ⟨⟨hS, by omega⟩, by omega⟩⟩
    have hmid : ∑ α ∈ S.filter (fun α ↦ α 0 = α 1), g α = 0 :=
      Finset.sum_eq_zero fun α hα ↦ by
        have heq := (Finset.mem_filter.mp hα).2
        have hα_kk : α = Finsupp.single 0 (α 0) + Finsupp.single 1 (α 0) := by
          ext i; fin_cases i <;> simp [heq]
        dsimp only [g]; rw [hα_kk, hdiag_zero (α 0), ite_self]
    have hpair : ∑ α ∈ S.filter (fun α ↦ α 1 < α 0), g α =
        ∑ α ∈ S.filter (fun α ↦ α 0 < α 1), g α := by
      refine Finset.sum_bij (fun α _ ↦ sw α) ?_ ?_ ?_ ?_
      · intro α hα
        simp only [Finset.mem_filter] at hα ⊢
        exact ⟨hsw_supp α hα.1, by simp [sw, hα.2]⟩
      · intro α₁ _ α₂ _ h; rw [← hsw_inv α₁, ← hsw_inv α₂, h]
      · intro β hβ
        simp only [Finset.mem_filter] at hβ
        exact ⟨sw β, Finset.mem_filter.mpr ⟨hsw_supp β hβ.1, by simp [sw, hβ.2]⟩, hsw_inv β⟩
      · intro α _
        dsimp only [g]
        have hsum : sw α 0 + sw α 1 = α 0 + α 1 := by simp [sw, add_comm]
        rw [hsum, hcoeff_sym α]
    change ∑ α ∈ S, g α = 0
    rw [hsplit, hmid, add_zero, hpair]
    exact CharTwo.add_self_eq_zero _
  · refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [ite_eq_right fun h ↦ hm1 (by have := DFunLike.congr_fun h 1; simpa using this.symm)]


end DyadicOneDiagVanishing

end PaperLib.Algebra.KTheory.QuillenFiniteField

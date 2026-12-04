/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Threefold.FanoBasket
public import PaperLib.AlgebraicGeometry.Threefold.WeightedHypersurface
public import TauCeti.Data.ZMod.MulCastHom

import PaperLib.AlgebraicGeometry.Threefold.ProkhorovBound.Basic

/-!
# Extremal $\mathbb{Q}$-Fano Basket Realizations and Plurigenus Bridges

Plurigenus bridges comparing Reid's orbifold Euler characteristic with weighted hypersurface and
complete-intersection Hilbert functions on $X_{10} \subset \mathbb{P}_K(1^4, 5)$ and
$X_{6, 8} \subset \mathbb{P}_K(1, 1, 2, 2, 3, 4)$, together with six explicit extremal weighted
and torsion Kawamata--Viehweg $\mathbb{Q}$-Fano basket models using cyclic class-group
restriction homomorphisms from `ZMod.mulCastHom`:

1. Weighted hypersurface Fano baskets
   `PaperLib.AlgebraicGeometry.Fano.fanoBasketWeightedX6` ($q_{\mathbb{Q}} = 3$, $g = 7$),
   `PaperLib.AlgebraicGeometry.Fano.fanoBasketWeightedX10` ($q_{\mathbb{Q}} = 5$, $g = 5$), and
   `PaperLib.AlgebraicGeometry.Fano.fanoBasketWeightedX14` ($q_{\mathbb{Q}} = 7$, $g = 2$),
   matching `h0Twist` for $0 \le D \le 7$.
2. Extremal torsion Fano baskets
   `PaperLib.AlgebraicGeometry.Fano.fanoBasketTorsionIndex3` ($(q_{\mathbb{Q}}, q_{\mathrm{W}}) =
   (3, 1)$, `ZMod 3`), `PaperLib.AlgebraicGeometry.Fano.fanoBasketTorsionIndex4`
   ($(q_{\mathbb{Q}}, q_{\mathrm{W}}) = (4, 1)$, `ZMod 2`, witnessing sharpness of Prokhorov's
   bound $q_{\mathbb{Q}} \le 4$), and `PaperLib.AlgebraicGeometry.Fano.fanoBasketTorsionIndex7`
   ($(q_{\mathbb{Q}}, q_{\mathrm{W}}) = (7, 7)$, `ZMod 2`).

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicGeometry.Fano.fanoBasketWeightedX6`,
  `PaperLib.AlgebraicGeometry.Fano.fanoBasketWeightedX10`,
  `PaperLib.AlgebraicGeometry.Fano.fanoBasketWeightedX14`: weighted hypersurface $\mathbb{Q}$-Fano
  baskets for $X_6$, $X_{10}$, and $X_{14}$ over `ZMod 1`.
- `PaperLib.AlgebraicGeometry.Fano.fanoBasketTorsionIndex3`,
  `PaperLib.AlgebraicGeometry.Fano.fanoBasketTorsionIndex4`,
  `PaperLib.AlgebraicGeometry.Fano.fanoBasketTorsionIndex7`: extremal torsion $\mathbb{Q}$-Fano
  baskets of indices $3$, $4$, and $7$.

## Main results

Inside `namespace PaperLib.AlgebraicGeometry.Fano`:

- `reidOrbifoldEulerChar_eq_weightedHypersurfaceX10_h0Pluricanonical` and
  `reidOrbifoldEulerChar_weightedHypersurfaceX10_values`:
  plurigenus bridge on $X_{10} \subset \mathbb{P}_K(1^4, 5)$ for $2 \le m \le 4$.
- `reidOrbifoldEulerChar_eq_weightedCompleteIntersectionX68_koszulHilbertTwist` and
  `reidOrbifoldEulerChar_weightedCompleteIntersectionX68_values`: Koszul Hilbert-twist bridge
  on $X_{6, 8} \subset \mathbb{P}_K(1, 1, 2, 2, 3, 4)$ for $2 \le m \le 3$.
- Kawamata--Viehweg, Bogomolov--Miyaoka, second Chern pairing, genus, Hilbert-twist agreement,
  Weil-index, and non-Cartier support theorems for the six extremal $\mathbb{Q}$-Fano baskets.

## References

* M. Reid, *Young person's guide to canonical singularities* (1987), Proc. Sympos. Pure Math. 46,
  345--414.
* Y. Kawamata, *Boundedness of $\mathbb{Q}$-Fano threefolds* (1992), Contemp. Math. 131, Part 3,
  439--445.
* A. R. Iano-Fletcher, *Working with weighted complete intersections* (2000), London Math. Soc.
  Lecture Note Ser. 281, Cambridge University Press, 101--173.
* Yu. G. Prokhorov, *$\mathbb{Q}$-Fano threefolds of large Fano index, I* (2010), Doc. Math. 15,
  843--872.
* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics 52, Ch. II,
  Sections 6--7; Ch. III, Section 5, ISBN 0-387-90244-9, MR463157.

## Tags

Fano threefold, orbifold basket, Reid Riemann-Roch, Kawamata-Viehweg, Bogomolov-Miyaoka,
Prokhorov index bound, weighted hypersurface
-/

public section

open AlgebraicGeometry
open AlgebraicGeometry.OrbifoldFanoBasket

namespace PaperLib.AlgebraicGeometry.Fano

section PlurigenusBridges

/-- Plurigenus bridge on $X_{10} \subset \mathbb{P}_K(1^4, 5)$: for $2 \le m \le 4$,
$\chi_{\mathrm{orb}}(-3, 2, \emptyset, m) = h^0(X_{10}, m K_{X_{10}})$. -/
theorem reidOrbifoldEulerChar_eq_weightedHypersurfaceX10_h0Pluricanonical {m : ℕ}
    (hm2 : 2 ≤ m) (hm4 : m ≤ 4) :
    reidOrbifoldEulerChar (-3) 2 [] m = (weightedHypersurfaceX10.h0Pluricanonical m : ℚ) := by
  rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl <;>
    rw [reidOrbifoldEulerChar_def, ReidBasketPoint.basketCorrection_nil]
  · rw [weightedHypersurfaceX10_h0Pluricanonical_two]
    norm_num
  · rw [weightedHypersurfaceX10_h0Pluricanonical_three]
    norm_num
  · rw [weightedHypersurfaceX10_h0Pluricanonical_four]
    norm_num

/-- Explicit plurigenus values $(10, 20, 35)$ at $m = 2, 3, 4$ for $(-3, 2, \emptyset)$. -/
theorem reidOrbifoldEulerChar_weightedHypersurfaceX10_values :
    reidOrbifoldEulerChar (-3) 2 [] 2 = 10 ∧ reidOrbifoldEulerChar (-3) 2 [] 3 = 20 ∧
      reidOrbifoldEulerChar (-3) 2 [] 4 = 35 := by
  rw [reidOrbifoldEulerChar_eq_weightedHypersurfaceX10_h0Pluricanonical (by decide) (by decide),
    reidOrbifoldEulerChar_eq_weightedHypersurfaceX10_h0Pluricanonical (by decide) (by decide),
    reidOrbifoldEulerChar_eq_weightedHypersurfaceX10_h0Pluricanonical (by decide) (by decide),
    weightedHypersurfaceX10_h0Pluricanonical_two, weightedHypersurfaceX10_h0Pluricanonical_three,
    weightedHypersurfaceX10_h0Pluricanonical_four]
  norm_num

/-- Plurigenus bridge on $X_{6, 8} \subset \mathbb{P}_K(1, 1, 2, 2, 3, 4)$: for $2 \le m \le 3$,
$\chi_{\mathrm{orb}}(-1, 1, \{(2, 1)^6\}, m) = h^0_{\mathrm{Koszul}}(X_{6, 8}, m)$. -/
theorem reidOrbifoldEulerChar_eq_weightedCompleteIntersectionX68_koszulHilbertTwist {m : ℕ}
    (hm2 : 2 ≤ m) (hm3 : m ≤ 3) :
    reidOrbifoldEulerChar (-1) 1 (List.replicate 6 ⟨2, 1⟩) m =
      (weightedCompleteIntersectionX68.koszulHilbertTwist m : ℚ) := by
  have hstep2 : (ReidBasketPoint.mk 2 1).stepContribution 2 = 0 := by
    rw [ReidBasketPoint.stepContribution_def]
    simp
  rcases (by omega : m = 2 ∨ m = 3) with rfl | rfl
  · rw [reidOrbifoldEulerChar_def, ReidBasketPoint.basketCorrection_def, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, ReidBasketPoint.plurigenusCorrection_two,
      weightedCompleteIntersectionX68_koszulHilbertTwist_two]
    norm_num
  · rw [reidOrbifoldEulerChar_def, ReidBasketPoint.basketCorrection_def, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, ReidBasketPoint.plurigenusCorrection_succ,
      ReidBasketPoint.plurigenusCorrection_two, hstep2,
      weightedCompleteIntersectionX68_koszulHilbertTwist_three]
    norm_num

/-- Explicit plurigenus values $(5, 9)$ at $m = 2, 3$ for $(-1, 1, \{(2, 1)^6\})$. -/
theorem reidOrbifoldEulerChar_weightedCompleteIntersectionX68_values :
    reidOrbifoldEulerChar (-1) 1 (List.replicate 6 ⟨2, 1⟩) 2 = 5 ∧
      reidOrbifoldEulerChar (-1) 1 (List.replicate 6 ⟨2, 1⟩) 3 = 9 := by
  rw [reidOrbifoldEulerChar_eq_weightedCompleteIntersectionX68_koszulHilbertTwist (by decide)
      (by decide),
    reidOrbifoldEulerChar_eq_weightedCompleteIntersectionX68_koszulHilbertTwist (by decide)
      (by decide),
    weightedCompleteIntersectionX68_koszulHilbertTwist_two,
    weightedCompleteIntersectionX68_koszulHilbertTwist_three]
  norm_num

end PlurigenusBridges

section ConcreteModelHelpers

private lemma localLift_zmodMulCastHom {m n : ℕ} [NeZero m] (k : ℕ)
    (h : m * k = n) (t : ZMod m) :
    (ZMod.mulCastHom k h t).val = (k * t.val) % n := by
  conv_lhs => rw [← ZMod.natCast_zmod_val t, ← Int.cast_natCast t.val]
  rw [ZMod.mulCastHom_intCast]
  have heq : ((t.val : ℤ) : ZMod n) * (k : ZMod n) = ((k * t.val : ℕ) : ZMod n) := by
    push_cast
    ring
  rw [heq, ZMod.val_natCast]

private def scaledEulerCharInt {T : Type*} [AddCommGroup T] (B : OrbifoldFanoBasket T)
    (lift : Fin B.s → T → ℕ) (L : ℕ) (a3L c2Lq m : ℤ) (t : T) : ℤ :=
  12 * (L : ℤ) + m * (m + B.qQ) * (2 * m + B.qQ) * a3L + m * c2Lq + ((List.finRange B.s).map
    fun k ↦ ((L / (B.basket k).r : ℕ) : ℤ) *
      (B.basket k).scaledWeilCorrection (m * B.a k + (lift k t : ℤ))).sum

private lemma twelve_mul_L_eulerChar {T : Type*} [AddCommGroup T] (B : OrbifoldFanoBasket T)
    (lift : Fin B.s → T → ℕ) (hlift : ∀ k t, B.localLift k t = lift k t)
    {L : ℕ} (a3L c2Lq : ℤ) (hqQ : 0 < B.qQ) (hr_pos : ∀ k, 1 ≤ (B.basket k).r)
    (hdvd : ∀ k, (B.basket k).r ∣ L) (ha3 : (L : ℚ) * B.a3 = (a3L : ℚ))
    (hc2 : (L : ℚ) / B.qQ * B.c2Pairing = (c2Lq : ℚ)) (m : ℤ) (t : T) :
    12 * (L : ℚ) * B.eulerChar m t = (scaledEulerCharInt B lift L a3L c2Lq m t : ℚ) := by
  have hres : ∀ k, B.localResidue k m t = m * B.a k + (lift k t : ℤ) := fun k ↦ by
    rw [B.localResidue_def, hlift]
  have hsum_z : ((List.finRange B.s).map fun k ↦ ((L / (B.basket k).r : ℕ) : ℤ) *
      (B.basket k).scaledWeilCorrection (m * B.a k + (lift k t : ℤ))).sum =
      ∑ k : Fin B.s, ((L / (B.basket k).r : ℕ) : ℤ) *
        (B.basket k).scaledWeilCorrection (B.localResidue k m t) := by
    rw [← List.sum_toFinset _ (List.nodup_finRange B.s)]
    refine Finset.sum_congr (by ext k; simp) fun k _ ↦ ?_
    rw [hres]
  rw [B.eulerChar_def, scaledEulerCharInt, hsum_z]
  have h1 : 12 * (L : ℚ) * ((m : ℚ) * (m + B.qQ) * (2 * m + B.qQ) / 12 * B.a3) =
      (m : ℚ) * (m + B.qQ) * (2 * m + B.qQ) * (a3L : ℚ) := by
    rw [← ha3]
    ring
  have h2 : 12 * (L : ℚ) * ((m : ℚ) / (12 * B.qQ) * B.c2Pairing) = (m : ℚ) * (c2Lq : ℚ) := by
    have hq_ne : (B.qQ : ℚ) ≠ 0 := by exact_mod_cast hqQ.ne'
    rw [← hc2]
    field_simp [hq_ne]
  have h3 : 12 * (L : ℚ) * ∑ k : Fin B.s, (B.basket k).weilCorrection (B.localResidue k m t) =
      ((∑ k : Fin B.s, ((L / (B.basket k).r : ℕ) : ℤ) *
        (B.basket k).scaledWeilCorrection (B.localResidue k m t) : ℤ) : ℚ) := by
    rw [Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hL : (L : ℚ) = ((L / (B.basket k).r : ℕ) : ℚ) * ((B.basket k).r : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel (hdvd k)).symm
    rw [Int.cast_mul, Int.cast_natCast, (B.basket k).cast_scaledWeilCorrection (hr_pos k), hL]
    ring
  rw [Int.cast_add]
  have hA : ((12 * (L : ℤ) + m * (m + B.qQ) * (2 * m + B.qQ) * a3L + m * c2Lq : ℤ) : ℚ) =
      12 * (L : ℚ) + (m : ℚ) * (m + B.qQ) * (2 * m + B.qQ) * (a3L : ℚ) +
        (m : ℚ) * (c2Lq : ℚ) := by
    push_cast
    rfl
  rw [hA]
  linear_combination h1 + h2 + h3

private def checkConcreteKV {T : Type*} [AddCommGroup T] [DecidableEq T]
    (B : OrbifoldFanoBasket T) (lift : Fin B.s → T → ℕ) (ts : List T) (L : ℕ)
    (a3L c2Lq g : ℤ) : Bool :=
  decide (1 ≤ B.qQ) &&
  ((List.finRange B.s).all fun k ↦ let Q := B.basket k
    decide (2 ≤ Q.r ∧ 1 ≤ Q.b ∧ Q.b < Q.r) && (Nat.gcd Q.r Q.b == 1) && (L % Q.r == 0) &&
    ((1 + (B.qQ : ℤ) * B.a k) % (Q.r : ℤ) == (lift k B.M0 : ℤ) % (Q.r : ℤ))) &&
  (ts.all fun t ↦ t == 0 || scaledEulerCharInt B lift L a3L c2Lq 0 t == 0) &&
  (((List.range B.qQ).filter (fun n ↦ decide (1 ≤ n))).all fun n ↦
    ts.all fun t ↦ scaledEulerCharInt B lift L a3L c2Lq (-(n : ℤ)) t == 0) &&
  ((List.range L).all fun n ↦ ts.all fun t ↦
    let v := scaledEulerCharInt B lift L a3L c2Lq (n : ℤ) t
    decide (0 ≤ v) && (v % (12 * (L : ℤ)) == 0)) &&
  (scaledEulerCharInt B lift L a3L c2Lq (B.qQ : ℤ) (-B.M0) == 12 * (L : ℤ) * (g + 2))

private lemma concreteModelBundle {T : Type*} [AddCommGroup T] [DecidableEq T]
    (B : OrbifoldFanoBasket T) (lift : Fin B.s → T → ℕ)
    (hlift : ∀ k t, B.localLift k t = lift k t)
    (pts : List ReidBasketPoint) (hpts : List.ofFn B.basket = pts)
    (ts : List T) (hts : ∀ t : T, t ∈ ts) (L c0 : ℕ) (a3L c2Lq g : ℤ) (c2Val gVal : ℚ)
    (hrat : c2Val = 24 - ReidBasketPoint.basketBmWeight pts ∧ gVal = (g : ℚ) ∧
      0 < B.a3 ∧ c2Val > 0 ∧ (L : ℚ) * B.a3 = (a3L : ℚ) ∧
      (L : ℚ) / B.qQ * c2Val = (c2Lq : ℚ) ∧ (B.qQ : ℚ) ^ 3 * B.a3 ≤ 3 * c2Val ∧
      ((L : ℚ) * (2 * (L : ℚ) ^ 2 + 3 * (L : ℚ) * (B.qQ : ℚ) + (B.qQ : ℚ) ^ 2)) / 12 * B.a3 +
        (L : ℚ) / (12 * (B.qQ : ℚ)) * c2Val = (c0 : ℚ))
    (hdec : (decide (0 < L ∧ 0 ≤ a3L ∧ (¬ Even a3L.toNat → Odd (L + B.qQ))) &&
      checkConcreteKV B lift ts L a3L c2Lq g) = true) :
    B.c2Pairing = c2Val ∧ B.IsKawamataViehweg ∧ B.SatisfiesBogomolovMiyaoka ∧ B.genus = gVal := by
  rcases hrat with ⟨hc2_def, hg_def, ha3_pos, hc2_pos, ha3_eq, hc2_eq, hbm_ineq, hstep0⟩
  have hc2_val : B.c2Pairing = c2Val := by rw [B.c2Pairing_eq_sub_basketBmWeight, hpts, hc2_def]
  rw [← hc2_val] at hc2_pos hc2_eq hbm_ineq hstep0
  simp only [checkConcreteKV, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq] at hdec
  rcases hdec with ⟨⟨hL_pos, ha3L_nn, hLqQ_odd⟩,
    ⟨⟨⟨⟨⟨hq1, hpts_ok⟩, hvan0⟩, hvan_neg⟩, hbase⟩, hgen_eq⟩⟩
  have hwf : ∀ k, (B.basket k).IsWellFormed := fun k ↦ by
    obtain ⟨⟨⟨⟨h2, hb1, hblt⟩, hgcd⟩, _⟩, _⟩ := hpts_ok k (List.mem_finRange k)
    exact (B.basket k).isWellFormed_iff.mpr ⟨h2, hb1, hblt, hgcd⟩
  have hdvd : ∀ k, (B.basket k).r ∣ L := fun k ↦
    Nat.dvd_of_mod_eq_zero (hpts_ok k (List.mem_finRange k)).1.2
  have hkaw : ∀ k, (1 + (B.qQ : ℤ) * B.a k) ≡ B.localLift k B.M0 [ZMOD (B.basket k).r] :=
    fun k ↦ by
      rw [hlift]
      exact (hpts_ok k (List.mem_finRange k)).2
  have h12L_ne : (12 * (L : ℚ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hL_pos.ne')
  have hscale := twelve_mul_L_eulerChar B lift hlift a3L c2Lq hq1
    (fun k ↦ (hwf k).one_le_r) hdvd ha3_eq hc2_eq
  have hkv : B.IsKawamataViehweg := by
    rw [B.isKawamataViehweg_iff]
    refine ⟨⟨hq1, ha3_pos, hwf, ?_⟩, hkaw, ⟨?_, ?_⟩, ?_⟩
    · rw [B.c2Pairing_def] at hc2_pos
      linarith
    · intro t ht
      have hs := hscale 0 t
      rw [(hvan0 t (hts t)).resolve_left ht, Int.cast_zero] at hs
      exact mul_left_cancel₀ h12L_ne (hs.trans (mul_zero _).symm)
    · intro n hn1 hnq t
      have hn_mem := List.mem_filter.mpr ⟨List.mem_range.mpr hnq, decide_eq_true hn1⟩
      have hs := hscale (-(n : ℤ)) t
      rw [hvan_neg n hn_mem t (hts t), Int.cast_zero] at hs
      exact mul_left_cancel₀ h12L_ne (hs.trans (mul_zero _).symm)
    · refine B.forall_exists_nat_eulerChar_of_period hL_pos (fun n hn t ↦ ?_) (fun n t ↦ ?_)
      · obtain ⟨hnn, hmod⟩ := hbase n (List.mem_range.mpr hn) t (hts t)
        obtain ⟨c_z, hc_z⟩ := Int.dvd_of_emod_eq_zero hmod
        have hcz_nn : 0 ≤ c_z := nonneg_of_mul_nonneg_right (hc_z ▸ hnn) (by positivity)
        refine ⟨c_z.toNat, ?_⟩
        have hs := hscale (n : ℤ) t
        rw [hc_z, ← Int.toNat_of_nonneg hcz_nn] at hs
        push_cast at hs
        exact mul_left_cancel₀ h12L_ne hs
      · have hd := B.eulerChar_add_sub_of_dvd (n : ℤ) L t hdvd
        have ha3_nat : (L : ℚ) * B.a3 = (a3L.toNat : ℚ) := by
          rw [ha3_eq]
          exact_mod_cast (Int.toNat_of_nonneg ha3L_nn).symm
        have hd' : B.eulerChar ((n + L : ℕ) : ℤ) t - B.eulerChar (n : ℤ) t =
            (a3L.toNat : ℚ) * ((n : ℚ) * ((n : ℚ) + (L : ℚ) + (B.qQ : ℚ))) / 2 + (c0 : ℚ) := by
          push_cast
          rw [hd]
          push_cast
          linear_combination
            (1 / 2 * (n : ℚ) * ((n : ℚ) + (L : ℚ) + (B.qQ : ℚ))) * ha3_nat + hstep0
        by_cases hev : Even a3L.toNat
        · obtain ⟨k2, hk2⟩ := hev
          refine ⟨k2 * n * (n + L + B.qQ) + c0, ?_⟩
          rw [hd', show a3L.toNat = k2 + k2 from hk2]
          push_cast
          ring
        · obtain ⟨m2, hm2⟩ := hLqQ_odd hev
          rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
          · refine ⟨a3L.toNat * q * (2 * q + L + B.qQ) + c0, ?_⟩
            rw [hd']
            push_cast
            ring
          · refine ⟨a3L.toNat * (2 * q + 1) * (q + m2 + 1) + c0, ?_⟩
            have hm2_q : ((L : ℚ) + (B.qQ : ℚ)) = 2 * (m2 : ℚ) + 1 := by exact_mod_cast hm2
            rw [hd']
            push_cast
            linear_combination (a3L.toNat : ℚ) * (2 * (q : ℚ) + 1) / 2 * hm2_q
  have hgen : B.genus = gVal := by
    have hs := hscale (B.qQ : ℤ) (-B.M0)
    rw [hgen_eq] at hs
    push_cast at hs
    rw [B.genus_def, mul_left_cancel₀ h12L_ne hs, hg_def]
    ring
  exact ⟨hc2_val, hkv, by rwa [satisfiesBogomolovMiyaoka_iff, anticanonicalVolume_def], hgen⟩

private lemma h0RR_eq_h0Twist_of_scaled {B : OrbifoldFanoBasket (ZMod 1)}
    (hB : B.IsKawamataViehweg) {X : WeightedHypersurfaceThreefold} {L : ℕ} {a3L c2Lq : ℤ}
    {vals : List ℕ}
    (hdec : (decide (0 < L) && (List.finRange B.s).all (fun k ↦ L % (B.basket k).r == 0) &&
      (List.map (fun D : ℕ ↦ scaledEulerCharInt B (fun _ _ ↦ 0) L a3L c2Lq (Nat.cast D) 0)
        [0, 1, 2, 3, 4, 5, 6, 7] == List.map (fun c : ℕ ↦ 12 * (L : ℤ) * (Nat.cast c)) vals))
      = true)
    (hrat : (L : ℚ) * B.a3 = (a3L : ℚ) ∧ (L : ℚ) / B.qQ * B.c2Pairing = (c2Lq : ℚ))
    (htw : [0, 1, 2, 3, 4, 5, 6, 7].map X.h0Twist = List.map Nat.cast vals) :
    ∀ D : ℕ, D ≤ 7 → (B.h0RR (D : ℤ) 0 : ℤ) = X.h0Twist D := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hdec
  rcases hdec with ⟨⟨hL_pos, hdvd⟩, heq⟩
  have hdvd' : ∀ k, (B.basket k).r ∣ L := fun k ↦
    Nat.dvd_of_mod_eq_zero (hdvd k (List.mem_finRange k))
  have h12L : (12 * (L : ℚ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hL_pos.ne')
  have hlist : List.map (fun D : ℕ ↦ (B.h0RR (Nat.cast D) 0 : ℤ)) [0, 1, 2, 3, 4, 5, 6, 7] =
      [0, 1, 2, 3, 4, 5, 6, 7].map X.h0Twist := by
    rw [htw]
    have hgen : ∀ (ds cs : List ℕ),
        List.map (fun D : ℕ ↦ scaledEulerCharInt B (fun _ _ ↦ 0) L a3L c2Lq (Nat.cast D) 0) ds =
          List.map (fun c : ℕ ↦ 12 * (L : ℤ) * (Nat.cast c)) cs →
        List.map (fun D : ℕ ↦ (B.h0RR (Nat.cast D) 0 : ℤ)) ds = List.map Nat.cast cs := by
      intro ds
      induction ds with
      | nil =>
        intro cs h
        cases cs <;> first | rfl | simp at h
      | cons D tail ih =>
        intro cs h
        rcases cs with _ | ⟨c, ctail⟩
        · simp at h
        rw [List.map_cons, List.map_cons, List.cons.injEq] at h
        rw [List.map_cons, List.map_cons, List.cons.injEq]
        refine ⟨?_, ih ctail h.2⟩
        have hs := twelve_mul_L_eulerChar B (fun _ _ ↦ 0)
          (fun k t ↦ by rw [Subsingleton.elim t 0, B.localLift_zero k]) a3L c2Lq hB.qQ_pos
          (fun k ↦ (hB.isWellFormed_basket k).one_le_r) hdvd' hrat.1 hrat.2 (Nat.cast D) 0
        rw [h.1] at hs
        push_cast at hs
        rw [B.h0RR_of_eulerChar_eq_natCast (mul_left_cancel₀ h12L hs)]
    exact hgen [0, 1, 2, 3, 4, 5, 6, 7] vals heq
  intro D hD
  have hi := congrArg (fun l ↦ l[D]?) hlist
  rcases (by omega : D = 0 ∨ D = 1 ∨ D = 2 ∨ D = 3 ∨ D = 4 ∨ D = 5 ∨ D = 6 ∨ D = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simpa using hi

end ConcreteModelHelpers

section WeightedHypersurfaceBaskets

/-- Weighted hypersurface Fano basket for $X_6 \subset \mathbb{P}_K(1, 1, 2, 2, 3)$. -/
@[expose]
def fanoBasketWeightedX6 : OrbifoldFanoBasket (ZMod 1) :=
  ⟨3, 1 / 2, 3, fun _ ↦ ⟨2, 1⟩, 0, ![1, 1, 1], fun _ ↦ 0⟩

/-- The orbifold index of `fanoBasketWeightedX6` is `3`. -/
@[simp, grind =] lemma fanoBasketWeightedX6_qQ : fanoBasketWeightedX6.qQ = 3 := rfl

/-- The self-intersection `a3` of `fanoBasketWeightedX6` is `1 / 2`. -/
@[simp, grind =] lemma fanoBasketWeightedX6_a3 : fanoBasketWeightedX6.a3 = 1 / 2 := rfl

/-- `fanoBasketWeightedX6` has `3` singular basket points. -/
@[simp, grind =] lemma fanoBasketWeightedX6_s : fanoBasketWeightedX6.s = 3 := rfl

private lemma bundle_X6 : fanoBasketWeightedX6.c2Pairing = 39 / 2 ∧
    fanoBasketWeightedX6.IsKawamataViehweg ∧ fanoBasketWeightedX6.SatisfiesBogomolovMiyaoka ∧
    fanoBasketWeightedX6.genus = 7 :=
  concreteModelBundle fanoBasketWeightedX6 (fun _ _ ↦ 0)
    (fun _ t ↦ by rw [Subsingleton.elim t 0, localLift_zero])
    [⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩] rfl [0] (by decide) 2 4 1 13 7
    (39 / 2) 7 (by
      simp only [ReidBasketPoint.basketBmWeight_cons, ReidBasketPoint.basketBmWeight_nil,
        ReidBasketPoint.bmWeight_mk, fanoBasketWeightedX6_qQ, fanoBasketWeightedX6_a3]
      norm_num) (by decide)

/-- The second Chern pairing `c2Pairing` of `fanoBasketWeightedX6` is `39 / 2`. -/
@[simp, grind =] lemma c2Pairing_fanoBasketWeightedX6 : fanoBasketWeightedX6.c2Pairing = 39 / 2 :=
  bundle_X6.1

/-- `fanoBasketWeightedX6` satisfies all Kawamata--Viehweg conditions. -/
theorem isKawamataViehweg_fanoBasketWeightedX6 : fanoBasketWeightedX6.IsKawamataViehweg :=
  bundle_X6.2.1

/-- `fanoBasketWeightedX6` satisfies Kawamata's Bogomolov--Miyaoka inequality ($27/2 \le 117/2$). -/
theorem satisfiesBogomolovMiyaoka_fanoBasketWeightedX6 :
    fanoBasketWeightedX6.SatisfiesBogomolovMiyaoka := bundle_X6.2.2.1

/-- `fanoBasketWeightedX6` has genus $g = 7$. -/
@[simp, grind =] theorem genus_fanoBasketWeightedX6 : fanoBasketWeightedX6.genus = 7 :=
  bundle_X6.2.2.2

/-- On $0 \le D \le 7$, `fanoBasketWeightedX6.h0RR` matches `weightedFanoHypersurfaceX6.h0Twist`. -/
theorem h0RR_fanoBasketWeightedX6_eq_h0Twist (D : ℕ) (hD : D ≤ 7) :
    (fanoBasketWeightedX6.h0RR (D : ℤ) 0 : ℤ) = weightedFanoHypersurfaceX6.h0Twist D :=
  h0RR_eq_h0Twist_of_scaled isKawamataViehweg_fanoBasketWeightedX6 (L := 2) (a3L := 1) (c2Lq := 13)
    (vals := [1, 2, 5, 9, 16, 25, 38, 54]) (by decide)
    (by
      rw [c2Pairing_fanoBasketWeightedX6, fanoBasketWeightedX6_qQ, fanoBasketWeightedX6_a3]
      norm_num) weightedFanoHypersurfaceX6_h0Twist_map D hD

/-- Weighted hypersurface Fano basket for $X_{10} \subset \mathbb{P}_K(1, 2, 3, 4, 5)$. -/
@[expose]
def fanoBasketWeightedX10 : OrbifoldFanoBasket (ZMod 1) :=
  ⟨5, 1 / 12, 4, ![⟨2, 1⟩, ⟨2, 1⟩, ⟨3, 1⟩, ⟨4, 1⟩], 0, ![1, 1, 1, 3], fun _ ↦ 0⟩

/-- The orbifold index of `fanoBasketWeightedX10` is `5`. -/
@[simp, grind =] lemma fanoBasketWeightedX10_qQ : fanoBasketWeightedX10.qQ = 5 := rfl

/-- The self-intersection `a3` of `fanoBasketWeightedX10` is `1 / 12`. -/
@[simp, grind =] lemma fanoBasketWeightedX10_a3 : fanoBasketWeightedX10.a3 = 1 / 12 := rfl

/-- `fanoBasketWeightedX10` has `4` singular basket points. -/
@[simp, grind =] lemma fanoBasketWeightedX10_s : fanoBasketWeightedX10.s = 4 := rfl

private lemma bundle_X10 : fanoBasketWeightedX10.c2Pairing = 175 / 12 ∧
    fanoBasketWeightedX10.IsKawamataViehweg ∧ fanoBasketWeightedX10.SatisfiesBogomolovMiyaoka ∧
    fanoBasketWeightedX10.genus = 5 :=
  concreteModelBundle fanoBasketWeightedX10 (fun _ _ ↦ 0)
    (fun _ t ↦ by rw [Subsingleton.elim t 0, localLift_zero])
    [⟨2, 1⟩, ⟨2, 1⟩, ⟨3, 1⟩, ⟨4, 1⟩] rfl [0] (by decide) 12
    44 1 35 5 (175 / 12) 5 (by
      simp only [ReidBasketPoint.basketBmWeight_cons, ReidBasketPoint.basketBmWeight_nil,
        ReidBasketPoint.bmWeight_mk, fanoBasketWeightedX10_qQ, fanoBasketWeightedX10_a3]
      norm_num) (by decide)

/-- The second Chern pairing `c2Pairing` of `fanoBasketWeightedX10` is `175 / 12`. -/
@[simp, grind =] lemma c2Pairing_fanoBasketWeightedX10 :
    fanoBasketWeightedX10.c2Pairing = 175 / 12 := bundle_X10.1

/-- `fanoBasketWeightedX10` satisfies all Kawamata--Viehweg conditions. -/
theorem isKawamataViehweg_fanoBasketWeightedX10 : fanoBasketWeightedX10.IsKawamataViehweg :=
  bundle_X10.2.1

/-- `fanoBasketWeightedX10` satisfies Bogomolov--Miyaoka ($125/12 \le 175/4$). -/
theorem satisfiesBogomolovMiyaoka_fanoBasketWeightedX10 :
    fanoBasketWeightedX10.SatisfiesBogomolovMiyaoka := bundle_X10.2.2.1

/-- `fanoBasketWeightedX10` has genus $g = 5$. -/
@[simp, grind =] theorem genus_fanoBasketWeightedX10 : fanoBasketWeightedX10.genus = 5 :=
  bundle_X10.2.2.2

/-- On $0 \le D \le 7$, `fanoBasketWeightedX10.h0RR` matches
`weightedFanoHypersurfaceX10.h0Twist`. -/
theorem h0RR_fanoBasketWeightedX10_eq_h0Twist (D : ℕ) (hD : D ≤ 7) :
    (fanoBasketWeightedX10.h0RR (D : ℤ) 0 : ℤ) = weightedFanoHypersurfaceX10.h0Twist D :=
  h0RR_eq_h0Twist_of_scaled isKawamataViehweg_fanoBasketWeightedX10 (L := 12) (a3L := 1)
    (c2Lq := 35) (vals := [1, 1, 2, 3, 5, 7, 10, 13]) (by decide)
    (by
      rw [c2Pairing_fanoBasketWeightedX10, fanoBasketWeightedX10_qQ, fanoBasketWeightedX10_a3]
      norm_num) weightedFanoHypersurfaceX10_h0Twist_map D hD

/-- Weighted hypersurface Fano basket for $X_{14} \subset \mathbb{P}_K(2, 3, 4, 5, 7)$. -/
@[expose]
def fanoBasketWeightedX14 : OrbifoldFanoBasket (ZMod 1) :=
  ⟨7, 1 / 60, 6, ![⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨3, 1⟩, ⟨4, 1⟩, ⟨5, 1⟩], 0, ![1, 1, 1, 2, 1, 2],
    fun _ ↦ 0⟩

/-- The orbifold index of `fanoBasketWeightedX14` is `7`. -/
@[simp, grind =] lemma fanoBasketWeightedX14_qQ : fanoBasketWeightedX14.qQ = 7 := rfl

/-- The self-intersection `a3` of `fanoBasketWeightedX14` is `1 / 60`. -/
@[simp, grind =] lemma fanoBasketWeightedX14_a3 : fanoBasketWeightedX14.a3 = 1 / 60 := rfl

/-- `fanoBasketWeightedX14` has `6` singular basket points. -/
@[simp, grind =] lemma fanoBasketWeightedX14_s : fanoBasketWeightedX14.s = 6 := rfl

private lemma bundle_X14 : fanoBasketWeightedX14.c2Pairing = 497 / 60 ∧
    fanoBasketWeightedX14.IsKawamataViehweg ∧ fanoBasketWeightedX14.SatisfiesBogomolovMiyaoka ∧
    fanoBasketWeightedX14.genus = 2 :=
  concreteModelBundle fanoBasketWeightedX14 (fun _ _ ↦ 0)
    (fun _ t ↦ by rw [Subsingleton.elim t 0, localLift_zero])
    [⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨3, 1⟩, ⟨4, 1⟩, ⟨5, 1⟩] rfl
    [0] (by decide) 60 715 1 71 2 (497 / 60) 2 (by
      simp only [ReidBasketPoint.basketBmWeight_cons, ReidBasketPoint.basketBmWeight_nil,
        ReidBasketPoint.bmWeight_mk, fanoBasketWeightedX14_qQ, fanoBasketWeightedX14_a3]
      norm_num) (by decide)

/-- The second Chern pairing `c2Pairing` of `fanoBasketWeightedX14` is `497 / 60`. -/
@[simp, grind =] lemma c2Pairing_fanoBasketWeightedX14 :
    fanoBasketWeightedX14.c2Pairing = 497 / 60 := bundle_X14.1

/-- `fanoBasketWeightedX14` satisfies all Kawamata--Viehweg conditions. -/
theorem isKawamataViehweg_fanoBasketWeightedX14 : fanoBasketWeightedX14.IsKawamataViehweg :=
  bundle_X14.2.1

/-- `fanoBasketWeightedX14` satisfies Bogomolov--Miyaoka ($343/60 \le 497/20$). -/
theorem satisfiesBogomolovMiyaoka_fanoBasketWeightedX14 :
    fanoBasketWeightedX14.SatisfiesBogomolovMiyaoka := bundle_X14.2.2.1

/-- `fanoBasketWeightedX14` has genus $g = 2$. -/
@[simp, grind =] theorem genus_fanoBasketWeightedX14 : fanoBasketWeightedX14.genus = 2 :=
  bundle_X14.2.2.2

/-- On $0 \le D \le 7$, `fanoBasketWeightedX14.h0RR` matches
`weightedFanoHypersurfaceX14.h0Twist`. -/
theorem h0RR_fanoBasketWeightedX14_eq_h0Twist (D : ℕ) (hD : D ≤ 7) :
    (fanoBasketWeightedX14.h0RR (D : ℤ) 0 : ℤ) = weightedFanoHypersurfaceX14.h0Twist D :=
  h0RR_eq_h0Twist_of_scaled isKawamataViehweg_fanoBasketWeightedX14 (L := 60) (a3L := 1)
    (c2Lq := 71) (vals := [1, 0, 1, 1, 2, 2, 3, 4]) (by decide)
    (by
      rw [c2Pairing_fanoBasketWeightedX14, fanoBasketWeightedX14_qQ, fanoBasketWeightedX14_a3]
      norm_num) weightedFanoHypersurfaceX14_h0Twist_map D hD

end WeightedHypersurfaceBaskets

section TorsionFanoBaskets

/-- Extremal $3$-torsion basket over `ZMod 3` ($q_{\mathbb{Q}} = 3$, $q_{\mathrm{W}} = 1$,
$A^3 = 1 / 4$, $\mathcal{B} = ((2, 1), (3, 1)^2, (12, 5))$, $M_0 = 1$, $a = (1, 0, 0, 9)$). -/
@[expose]
def fanoBasketTorsionIndex3 : OrbifoldFanoBasket (ZMod 3) :=
  ⟨3, 1 / 4, 4, ![⟨2, 1⟩, ⟨3, 1⟩, ⟨3, 1⟩, ⟨12, 5⟩], 1, ![1, 0, 0, 9], fun k ↦ match k with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ | ⟨2, _⟩ => AddMonoidHom.id (ZMod 3)
    | ⟨3, _⟩ => ZMod.mulCastHom 4 rfl⟩

/-- The orbifold index of `fanoBasketTorsionIndex3` is `3`. -/
@[simp, grind =] lemma fanoBasketTorsionIndex3_qQ : fanoBasketTorsionIndex3.qQ = 3 := rfl

/-- The self-intersection `a3` of `fanoBasketTorsionIndex3` is `1 / 4`. -/
@[simp, grind =] lemma fanoBasketTorsionIndex3_a3 : fanoBasketTorsionIndex3.a3 = 1 / 4 := rfl

/-- `fanoBasketTorsionIndex3` has `4` singular basket points. -/
@[simp, grind =] lemma fanoBasketTorsionIndex3_s : fanoBasketTorsionIndex3.s = 4 := rfl

private lemma bundle_T3 : fanoBasketTorsionIndex3.c2Pairing = 21 / 4 ∧
    fanoBasketTorsionIndex3.IsKawamataViehweg ∧ fanoBasketTorsionIndex3.SatisfiesBogomolovMiyaoka ∧
    fanoBasketTorsionIndex3.genus = 2 :=
  concreteModelBundle fanoBasketTorsionIndex3
    (fun k t ↦ if k.1 = 0 then 0 else if k.1 = 3 then (4 * t.val) % 12 else t.val)
    (fun ⟨i, hi⟩ t ↦ by
      change i < 4 at hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · change ((0 : ZMod 3 →+ ZMod 2) t).val = 0
        simp
      · rfl
      · rfl
      · change (ZMod.mulCastHom 4 (rfl : 3 * 4 = 12) t).val = (4 * t.val) % 12
        exact localLift_zmodMulCastHom 4 rfl t)
    [⟨2, 1⟩, ⟨3, 1⟩, ⟨3, 1⟩, ⟨12, 5⟩] rfl [0, 1, 2]
    (by decide) 12 103 3 21 2 (21 / 4) 2 (by
      simp only [ReidBasketPoint.basketBmWeight_cons, ReidBasketPoint.basketBmWeight_nil,
        ReidBasketPoint.bmWeight_mk, fanoBasketTorsionIndex3_qQ, fanoBasketTorsionIndex3_a3]
      norm_num) (by decide)

/-- The second Chern pairing `c2Pairing` of `fanoBasketTorsionIndex3` is `21 / 4`. -/
@[simp, grind =] lemma c2Pairing_fanoBasketTorsionIndex3 :
    fanoBasketTorsionIndex3.c2Pairing = 21 / 4 := bundle_T3.1

/-- `fanoBasketTorsionIndex3` satisfies all Kawamata--Viehweg conditions. -/
theorem isKawamataViehweg_fanoBasketTorsionIndex3 : fanoBasketTorsionIndex3.IsKawamataViehweg :=
  bundle_T3.2.1

/-- `fanoBasketTorsionIndex3` satisfies Bogomolov--Miyaoka ($27/4 \le 63/4$). -/
theorem satisfiesBogomolovMiyaoka_fanoBasketTorsionIndex3 :
    fanoBasketTorsionIndex3.SatisfiesBogomolovMiyaoka := bundle_T3.2.2.1

/-- On `fanoBasketTorsionIndex3`, $q_{\mathrm{W}}(B) = 1 < 3 = q_{\mathbb{Q}}(B)$. -/
@[simp, grind =] theorem fanoWeilIndex_fanoBasketTorsionIndex3 :
    fanoBasketTorsionIndex3.fanoWeilIndex = 1 := by
  refine isKawamataViehweg_fanoBasketTorsionIndex3.fanoWeilIndex_eq_one_of_forall_nsmul_ne_M0
    fun k hk2 hkd ↦ ?_
  have hle3 : k ≤ 3 := Nat.le_of_dvd (by decide) hkd
  rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;>
    first | exact absurd hkd (by decide) | decide

/-- `fanoBasketTorsionIndex3` has genus $g = 2$. -/
@[simp, grind =] theorem genus_fanoBasketTorsionIndex3 : fanoBasketTorsionIndex3.genus = 2 :=
  bundle_T3.2.2.2

/-- Extremal index-$4$ $2$-torsion basket over `ZMod 2` ($q_{\mathbb{Q}} = 4$,
$q_{\mathrm{W}} = 1$, $A^3 = 1 / 3$, $\mathcal{B} = ((2, 1)^5, (6, 1))$, $M_0 = 1$), witnessing
sharpness of $q_{\mathbb{Q}}(B) \le 4$ when $q_{\mathrm{W}}(B) \neq q_{\mathbb{Q}}(B)$. -/
@[expose]
def fanoBasketTorsionIndex4 : OrbifoldFanoBasket (ZMod 2) :=
  ⟨4, 1 / 3, 6, ![⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨6, 1⟩], 1, ![0, 0, 0, 0, 1, 5],
    fun k ↦ match k with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => AddMonoidHom.id (ZMod 2)
      | ⟨5, _⟩ => ZMod.mulCastHom 3 rfl⟩

/-- The orbifold index of `fanoBasketTorsionIndex4` is `4`. -/
@[simp, grind =] lemma fanoBasketTorsionIndex4_qQ : fanoBasketTorsionIndex4.qQ = 4 := rfl

/-- The self-intersection `a3` of `fanoBasketTorsionIndex4` is `1 / 3`. -/
@[simp, grind =] lemma fanoBasketTorsionIndex4_a3 : fanoBasketTorsionIndex4.a3 = 1 / 3 := rfl

/-- `fanoBasketTorsionIndex4` has `6` singular basket points. -/
@[simp, grind =] lemma fanoBasketTorsionIndex4_s : fanoBasketTorsionIndex4.s = 6 := rfl

private lemma bundle_T4 : fanoBasketTorsionIndex4.c2Pairing = 32 / 3 ∧
    fanoBasketTorsionIndex4.IsKawamataViehweg ∧ fanoBasketTorsionIndex4.SatisfiesBogomolovMiyaoka ∧
    fanoBasketTorsionIndex4.genus = 10 :=
  concreteModelBundle fanoBasketTorsionIndex4
    (fun k t ↦ if k.1 = 5 then (3 * t.val) % 6 else t.val)
    (fun ⟨i, hi⟩ t ↦ by
      change i < 6 at hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · change (ZMod.mulCastHom 3 (rfl : 2 * 3 = 6) t).val = (3 * t.val) % 6
        exact localLift_zmodMulCastHom 3 rfl t)
    [⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨6, 1⟩] rfl
    [0, 1] (by decide) 6 28 2 16 10 (32 / 3) 10 (by
      simp only [ReidBasketPoint.basketBmWeight_cons, ReidBasketPoint.basketBmWeight_nil,
        ReidBasketPoint.bmWeight_mk, fanoBasketTorsionIndex4_qQ, fanoBasketTorsionIndex4_a3]
      norm_num) (by decide)

/-- The second Chern pairing `c2Pairing` of `fanoBasketTorsionIndex4` is `32 / 3`. -/
@[simp, grind =] lemma c2Pairing_fanoBasketTorsionIndex4 :
    fanoBasketTorsionIndex4.c2Pairing = 32 / 3 := bundle_T4.1

/-- `fanoBasketTorsionIndex4` satisfies all Kawamata--Viehweg conditions. -/
theorem isKawamataViehweg_fanoBasketTorsionIndex4 : fanoBasketTorsionIndex4.IsKawamataViehweg :=
  bundle_T4.2.1

/-- `fanoBasketTorsionIndex4` satisfies Bogomolov--Miyaoka ($64/3 \le 32$). -/
theorem satisfiesBogomolovMiyaoka_fanoBasketTorsionIndex4 :
    fanoBasketTorsionIndex4.SatisfiesBogomolovMiyaoka := bundle_T4.2.2.1

/-- On `fanoBasketTorsionIndex4`, $q_{\mathrm{W}}(B) = 1 < 4 = q_{\mathbb{Q}}(B)$. -/
@[simp, grind =] theorem fanoWeilIndex_fanoBasketTorsionIndex4 :
    fanoBasketTorsionIndex4.fanoWeilIndex = 1 := by
  refine isKawamataViehweg_fanoBasketTorsionIndex4.fanoWeilIndex_eq_one_of_forall_nsmul_ne_M0
    fun k hk2 hkd ↦ ?_
  have hle4 : k ≤ 4 := Nat.le_of_dvd (by decide) hkd
  rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl <;>
    first | exact absurd hkd (by decide) | decide

/-- `fanoBasketTorsionIndex4` has genus $g = 10$. -/
@[simp, grind =] theorem genus_fanoBasketTorsionIndex4 : fanoBasketTorsionIndex4.genus = 10 :=
  bundle_T4.2.2.2

/-- Index-$7$ $2$-torsion basket over `ZMod 2` ($q_{\mathbb{Q}} = q_{\mathrm{W}} = 7$,
$A^3 = 1 / 30$, $\mathcal{B} = ((2, 1), (6, 1), (10, 3))$, $M_0 = 0$, $a = (1, 5, 7)$). -/
@[expose]
def fanoBasketTorsionIndex7 : OrbifoldFanoBasket (ZMod 2) :=
  ⟨7, 1 / 30, 3, ![⟨2, 1⟩, ⟨6, 1⟩, ⟨10, 3⟩], 0, ![1, 5, 7], fun k ↦ match k with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => ZMod.mulCastHom 3 rfl
    | ⟨2, _⟩ => ZMod.mulCastHom 5 rfl⟩

/-- The orbifold index of `fanoBasketTorsionIndex7` is `7`. -/
@[simp, grind =] lemma fanoBasketTorsionIndex7_qQ : fanoBasketTorsionIndex7.qQ = 7 := rfl

/-- The self-intersection `a3` of `fanoBasketTorsionIndex7` is `1 / 30`. -/
@[simp, grind =] lemma fanoBasketTorsionIndex7_a3 : fanoBasketTorsionIndex7.a3 = 1 / 30 := rfl

/-- `fanoBasketTorsionIndex7` has `3` singular basket points. -/
@[simp, grind =] lemma fanoBasketTorsionIndex7_s : fanoBasketTorsionIndex7.s = 3 := rfl

private lemma bundle_T7 : fanoBasketTorsionIndex7.c2Pairing = 203 / 30 ∧
    fanoBasketTorsionIndex7.IsKawamataViehweg ∧ fanoBasketTorsionIndex7.SatisfiesBogomolovMiyaoka ∧
    fanoBasketTorsionIndex7.genus = 5 :=
  concreteModelBundle fanoBasketTorsionIndex7
    (fun k t ↦ if k.1 = 0 then 0 else if k.1 = 1 then (3 * t.val) % 6 else (5 * t.val) % 10)
    (fun ⟨i, hi⟩ t ↦ by
      change i < 3 at hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · change ((0 : ZMod 2 →+ ZMod 2) t).val = 0
        simp
      · change (ZMod.mulCastHom 3 (rfl : 2 * 3 = 6) t).val = (3 * t.val) % 6
        exact localLift_zmodMulCastHom 3 rfl t
      · change (ZMod.mulCastHom 5 (rfl : 2 * 5 = 10) t).val = (5 * t.val) % 10
        exact localLift_zmodMulCastHom 5 rfl t)
    [⟨2, 1⟩, ⟨6, 1⟩, ⟨10, 3⟩] rfl [0, 1] (by decide) 30 209 1 29 5 (203 / 30) 5 (by
      simp only [ReidBasketPoint.basketBmWeight_cons, ReidBasketPoint.basketBmWeight_nil,
        ReidBasketPoint.bmWeight_mk, fanoBasketTorsionIndex7_qQ, fanoBasketTorsionIndex7_a3]
      norm_num) (by decide)

/-- The second Chern pairing `c2Pairing` of `fanoBasketTorsionIndex7` is `203 / 30`. -/
@[simp, grind =] lemma c2Pairing_fanoBasketTorsionIndex7 :
    fanoBasketTorsionIndex7.c2Pairing = 203 / 30 := bundle_T7.1

/-- `fanoBasketTorsionIndex7` satisfies all Kawamata--Viehweg conditions. -/
theorem isKawamataViehweg_fanoBasketTorsionIndex7 : fanoBasketTorsionIndex7.IsKawamataViehweg :=
  bundle_T7.2.1

/-- `fanoBasketTorsionIndex7` satisfies Bogomolov--Miyaoka ($343/30 \le 203/10$). -/
theorem satisfiesBogomolovMiyaoka_fanoBasketTorsionIndex7 :
    fanoBasketTorsionIndex7.SatisfiesBogomolovMiyaoka := bundle_T7.2.2.1

/-- On `fanoBasketTorsionIndex7`, Prokhorov's bound gives $q_{\mathrm{W}}(B) = 7$. -/
@[simp, grind =] theorem fanoWeilIndex_fanoBasketTorsionIndex7 :
    fanoBasketTorsionIndex7.fanoWeilIndex = 7 :=
  isKawamataViehweg_fanoBasketTorsionIndex7.fanoWeilIndex_eq_qQ_of_five_le (by decide)

/-- `fanoBasketTorsionIndex7` has genus $g = 5$. -/
@[simp, grind =] theorem genus_fanoBasketTorsionIndex7 : fanoBasketTorsionIndex7.genus = 5 :=
  bundle_T7.2.2.2

private lemma addOrderOf_one_zmod_two : addOrderOf (1 : ZMod 2) = 2 :=
  addOrderOf_eq_prime (by decide) (by decide)

/-- Non-Cartier index sum $\sum_{k \in S_1} r_k = 6 + 10 = 16$ on `fanoBasketTorsionIndex7`. -/
theorem sum_nonCartierSupport_r_fanoBasketTorsionIndex7 :
    ∑ k ∈ fanoBasketTorsionIndex7.nonCartierSupport 1, (fanoBasketTorsionIndex7.basket k).r = 16 :=
  Nat.mul_left_cancel (by decide : 0 < 2 + 1) <| by
    have hs := isKawamataViehweg_fanoBasketTorsionIndex7.prime_torsion_sum (t := (1 : ZMod 2))
      (by rw [addOrderOf_one_zmod_two]; decide)
    rwa [addOrderOf_one_zmod_two] at hs

end TorsionFanoBaskets

end PaperLib.AlgebraicGeometry.Fano

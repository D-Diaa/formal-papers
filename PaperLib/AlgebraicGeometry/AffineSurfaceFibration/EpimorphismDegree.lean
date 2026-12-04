module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.TestSeriesVal

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Abhyankar–Moh–Suzuki Degree Divisibility Theorem

This module completes the proof of the characteristic-zero Abhyankar–Moh–Suzuki degree
divisibility theorem (`Polynomial.natDegree_dvd_or_dvd_of_X_mem_adjoin`): if `x, y ∈ k[T]`
have positive degrees over a characteristic-zero field `k` and `T ∈ k[x, y]`, then
`deg x ∣ deg y` or `deg y ∣ deg x`.

## Proof outline

1. **Last characteristic polynomial comparison (`eval₂_H_properties`)**: For
   `H = charPoly (h - 1)` of degree `q = m / d_{h-1}` and `Y_t = emb Ȳ_{h-1} + u^t Z`
   (`t ≤ M_{h-1}`), establishes `(H(Y₀)).order = (H(Y_{M_{h-1}})).order = v`,
   `(H(Y_t)).leadingCoeff.natDegree = s = d_k / d_{h-1}`, and the comparison
   `(F_L - H^d)(Y_t)` has `(d * W)`-coefficient of `Z`-degree `< (d - 1) * s`.
2. **Approximate-root contradiction (`not_X_mem_adjoin_of_lt_not_dvd`)**: Comparing `H` with
   the `d_{h-1}`-th approximate root `G` of the minimal polynomial `F` via the rational
   min-affine IVT forces `(G_L(Y₀)).order = v > 0`, contradicting `G_L(Y₀) = aeval t_u g`
   having nonpositive order `-deg g`.
3. **Descent (`Polynomial.natDegree_dvd_or_dvd_of_X_mem_adjoin`)**: Passes to
   `AlgebraicClosure k` to obtain a primitive `m`-th root of unity and monic scaling of `x`.
-/

@[expose] public section

namespace AbhyankarMohSuzuki

open Polynomial

/-! ### 1. Evaluation of `H = charPoly (h - 1)` and comparison with `F_L` -/

/-- Evaluation of `H = charPoly (h - 1)` at `Y_t` (`t ≤ M_{h-1}`):
`H(Y_t) ≠ 0`, `(H(Y_t)).leadingCoeff.natDegree = d_k / d_{h-1}`, at `t = M_{h-1}` both
`(H(Y_{M_{h-1}})).order = v` and `(H(Y₀)).order = v`, and `(F_L - H^d)(Y_t)` has order
`≥ d * W` with `(d * W)`-coefficient of `Z`-degree `< (d - 1) * s`. -/
lemma eval₂_H_properties {K : Type*} [Field K] {m h : ℕ} {ω : K}
    (hm : 0 < m) (hω : IsPrimitiveRoot ω m) {Y₀ : HahnSeries ℤ K}
    {d : Fin (h + 1) → ℕ} {M : Fin h → ℤ} {v : ℤ} (hh : 2 ≤ h)
    (hd0 : d 0 = m) (hdlast : d ⟨h, Nat.lt_succ_self h⟩ = 1)
    (hstep : ∀ i : Fin h, d i.succ ∣ d i.castSucc ∧ d i.succ < d i.castSucc)
    (hM : ∀ i : Fin h, M i ∈ Y₀.support ∧ ¬ ((d i.castSucc : ℤ) ∣ M i) ∧
      (∀ j ∈ Y₀.support, j < M i → (d i.castSucc : ℤ) ∣ j) ∧
      d i.succ = Nat.gcd (d i.castSucc) (M i).natAbs)
    (hmono : StrictMono M)
    (hv_eq : (d ⟨h - 1, by omega⟩ : ℤ) * v =
      (∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ i.1 < h - 1),
        ((d i.castSucc - d i.succ : ℕ) : ℤ) * M i) +
      (d ⟨h - 1, by omega⟩ : ℤ) * M ⟨h - 1, by omega⟩) :
    let h1 : Fin h := ⟨h - 1, by omega⟩
    let dLast := d h1.castSucc
    let q := m / dLast
    let Ylast := truncLt Y₀ (M h1)
    let H := charPoly hm hω Y₀ d M h1
    let F_L := ∏ r : Fin m, (X - C (sigmaAut ω (hω.ne_zero hm.ne') r Y₀))
    (H.eval Y₀ ≠ 0 ∧ (H.eval Y₀).order = v) ∧
    ((H.eval₂ (emb K) (emb K Ylast + HahnSeries.single (M h1 : ℚ) X)).order = (v : ℚ)) ∧
    (∀ (t : ℚ) (k : Fin h), t ≤ (M k : ℚ) → (∀ i : Fin h, i < k → (M i : ℚ) < t) →
      let Yt : HahnSeries ℚ (Polynomial K) := emb K Ylast + HahnSeries.single t X
      let s := d k.castSucc / dLast
      let W := (H.eval₂ (emb K) Yt).order
      1 ≤ s ∧ s * (m / d k.castSucc) = q ∧
      H.eval₂ (emb K) Yt ≠ 0 ∧
      ((H.eval₂ (emb K) Yt).leadingCoeff).natDegree = s ∧
      (((dLast : ℚ) * W : ℚ) : WithTop ℚ) ≤
        (F_L.eval₂ (emb K) Yt - (H.eval₂ (emb K) Yt) ^ dLast).orderTop ∧
      ((F_L.eval₂ (emb K) Yt - (H.eval₂ (emb K) Yt) ^ dLast).coeff ((dLast : ℚ) * W)).natDegree <
        (dLast - 1) * s) := by
  classical
  intro h1 dLast q Ylast H F_L
  let hω0 := hω.ne_zero hm.ne'
  have hdLast_dvd : dLast ∣ m := hd0 ▸ dvd_of_le_chain (fun j ↦ (hstep j).1) (Fin.zero_le _)
  have hdLast_pos : 0 < dLast := Nat.pos_of_dvd_of_pos hdLast_dvd hm
  have hsucc_eq : h1.succ = ⟨h, Nat.lt_succ_self h⟩ := Fin.ext (by change h - 1 + 1 = h; omega)
  have hdLast_ge2 : 2 ≤ dLast := by
    have h1lt := (hstep h1).2
    rw [hsucc_eq, hdlast] at h1lt
    exact h1lt
  have hqd : q * dLast = m := Nat.div_mul_cancel hdLast_dvd
  have hq_pos : 0 < q := by
    by_contra h0
    have : q = 0 := Nat.eq_zero_of_not_pos h0
    rw [this, zero_mul] at hqd; omega
  have hYlast_fix : ∀ r : ℤ, (q : ℤ) ∣ r → sigmaAut ω hω0 r Ylast = Ylast :=
    fun r hr ↦ sigmaAut_truncLt_eq_self hm hω hdLast_dvd (hM h1).2.2.1 hr
  have hcard_div : ∀ (j : Fin (h + 1)), j ≤ h1.castSucc →
      ((Finset.univ : Finset (Fin q)).filter fun r ↦ m / d j ∣ r.1).card = d j / dLast := by
    intro j hj
    have hdj_dvd : d j ∣ m := hd0 ▸ dvd_of_le_chain (fun l ↦ (hstep l).1) (Fin.zero_le _)
    have hdLast_dj : dLast ∣ d j := dvd_of_le_chain (fun l ↦ (hstep l).1) hj
    have hqj_mul : (m / d j) * d j = m := Nat.div_mul_cancel hdj_dvd
    have hqj_pos : 0 < m / d j := by
      by_contra h0
      have : m / d j = 0 := Nat.eq_zero_of_not_pos h0
      rw [this, zero_mul] at hqj_mul; omega
    have hs_mul : (d j / dLast) * (m / d j) = q := by
      apply mul_right_cancel₀ hdLast_pos.ne'
      calc (d j / dLast) * (m / d j) * dLast
          = (m / d j) * ((d j / dLast) * dLast) := by ring
        _ = (m / d j) * d j := by rw [Nat.div_mul_cancel hdLast_dj]
        _ = m := hqj_mul
        _ = q * dLast := hqd.symm
    let f : Fin (d j / dLast) → Fin q := fun a ↦
      ⟨a.1 * (m / d j), by
        calc a.1 * (m / d j) < (d j / dLast) * (m / d j) :=
              Nat.mul_lt_mul_of_pos_right a.2 hqj_pos
          _ = q := hs_mul⟩
    have hf_inj : Function.Injective f := fun a₁ a₂ ha ↦
      Fin.ext (mul_right_cancel₀ hqj_pos.ne' (congrArg Fin.val ha))
    have hf_img : Finset.univ.image f =
        (Finset.univ : Finset (Fin q)).filter fun r ↦ m / d j ∣ r.1 := by
      ext r
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨a.1, mul_comm _ _⟩
      · rintro ⟨a, ha⟩
        have ha_lt : a < d j / dLast := by
          have : (m / d j) * a < (m / d j) * (d j / dLast) := by
            rw [← ha, mul_comm, hs_mul]; exact r.2
          exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
        exact ⟨⟨a, ha_lt⟩, Fin.ext (by dsimp only [f]; rw [mul_comm, ← ha])⟩
    rw [← hf_img, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hsum_er : ∑ r ∈ (Finset.univ : Finset (Fin q)).erase ⟨0, hq_pos⟩,
      (Ylast - sigmaAut ω hω0 r Ylast).order = v - M h1 := by
    let B : Fin (h + 1) → Finset (Fin q) := fun j ↦
      (Finset.univ : Finset (Fin q)).filter fun r ↦ m / d j ∣ r.1
    let A : Fin h → Finset (Fin q) := fun i ↦ B i.castSucc \ B i.succ
    let S_lt := (Finset.univ : Finset (Fin h)).filter fun i ↦ i.1 < h - 1
    have hB_sub : ∀ i : Fin h, B i.succ ⊆ B i.castSucc := fun i r hr ↦ by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact dvd_trans (div_dvd_div_of_le hm hd0 (fun l ↦ (hstep l).1) (Fin.castSucc_le_succ i)) hr
    have hA_disj : Set.PairwiseDisjoint (↑S_lt) A := by
      intro i hi j hj hij
      change Disjoint (A i) (A j)
      rw [Finset.disjoint_left]
      intro r hri hrj
      simp only [A, Finset.mem_sdiff] at hri hrj
      have hsub_chain : ∀ {a b : Fin (h + 1)}, a ≤ b → B b ⊆ B a := fun hab r hr ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact dvd_trans (div_dvd_div_of_le hm hd0 (fun l ↦ (hstep l).1) hab) hr
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hri.2 (hsub_chain (Nat.succ_le_of_lt hlt) hrj.1)
      · exact hrj.2 (hsub_chain (Nat.succ_le_of_lt hgt) hri.1)
    have hA_union : S_lt.biUnion A = (Finset.univ : Finset (Fin q)).erase ⟨0, hq_pos⟩ := by
      ext r
      simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨i, hi, hr⟩ h0
        subst h0
        simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact hr.2 (dvd_zero _)
      · intro hr0
        have hr_pos : 0 < r.1 := Nat.pos_of_ne_zero fun h0 ↦ hr0 (Fin.ext h0)
        have hndvd_q : ¬ ((q : ℤ) ∣ (r.1 : ℤ)) := fun h ↦
          not_le_of_gt r.2 (Nat.le_of_dvd hr_pos (Int.ofNat_dvd.mp h))
        obtain ⟨i, hi_lt, hdvd_i, hndvd_i⟩ := exists_charIdx_of_not_dvd hm hd0 hndvd_q
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_lt⟩, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, Int.ofNat_dvd.mp hdvd_i⟩
        · intro hmem
          exact hndvd_i (Int.ofNat_dvd.mpr (Finset.mem_filter.mp hmem).2)
    have hmul_sum : (dLast : ℤ) * ∑ r ∈ (Finset.univ : Finset (Fin q)).erase ⟨0, hq_pos⟩,
        (Ylast - sigmaAut ω hω0 r Ylast).order = (dLast : ℤ) * (v - M h1) := by
      rw [← hA_union, Finset.sum_biUnion hA_disj, Finset.mul_sum]
      have hterm : ∀ i ∈ S_lt,
          (dLast : ℤ) * ∑ r ∈ A i, (Ylast - sigmaAut ω hω0 r Ylast).order =
          ((d i.castSucc - d i.succ : ℕ) : ℤ) * M i := by
        intro i hi
        have hi_lt : i.1 < h - 1 := (Finset.mem_filter.mp hi).2
        have hconst : ∀ r ∈ A i, (Ylast - sigmaAut ω hω0 r Ylast).order = M i := by
          intro r hr
          simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact (order_truncLt_sub_sigmaAut hm hω hd0 hstep hM hmono
            (show i < h1 from hi_lt) (Int.ofNat_dvd.mpr hr.1)
            (fun h ↦ hr.2 (Int.ofNat_dvd.mp h))).2.2.1
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        congr 1
        have hcardA : (A i).card = d i.castSucc / dLast - d i.succ / dLast := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hB_sub i),
            hcard_div i.castSucc (show i.castSucc ≤ h1.castSucc by change i.1 ≤ h - 1; omega),
            hcard_div i.succ (show i.succ ≤ h1.castSucc by change i.1 + 1 ≤ h - 1; omega)]
        have hd1 : dLast ∣ d i.castSucc :=
          dvd_of_le_chain (fun l ↦ (hstep l).1)
            (show i.castSucc ≤ h1.castSucc by change i.1 ≤ h - 1; omega)
        have hd2 : dLast ∣ d i.succ :=
          dvd_of_le_chain (fun l ↦ (hstep l).1)
            (show i.succ ≤ h1.castSucc by change i.1 + 1 ≤ h - 1; omega)
        have hnat : dLast * (A i).card = d i.castSucc - d i.succ := by
          rw [hcardA, Nat.mul_sub, mul_comm dLast _, Nat.div_mul_cancel hd1,
            mul_comm dLast _, Nat.div_mul_cancel hd2]
        exact_mod_cast hnat
      rw [Finset.sum_congr rfl hterm]
      have hv' : (dLast : ℤ) * v =
          (∑ i ∈ S_lt, ((d i.castSucc - d i.succ : ℕ) : ℤ) * M i) + (dLast : ℤ) * M h1 := hv_eq
      linarith
    exact mul_left_cancel₀ (by exact_mod_cast hdLast_pos.ne') hmul_sum
  have hY0_sub_Ylast := order_sub_truncLt (Y₀ := Y₀) (hM h1).1
  have hfac_er : ∀ r ∈ (Finset.univ : Finset (Fin q)).erase ⟨0, hq_pos⟩,
      Ylast - sigmaAut ω hω0 r Ylast ≠ 0 ∧
      (Ylast - sigmaAut ω hω0 r Ylast).order < M h1 := by
    intro r hr
    have hr_pos : 0 < r.1 := Nat.pos_of_ne_zero fun h0 ↦ (Finset.ne_of_mem_erase hr) (Fin.ext h0)
    have hndvd_q : ¬ ((q : ℤ) ∣ (r.1 : ℤ)) := fun h ↦
      not_le_of_gt r.2 (Nat.le_of_dvd hr_pos (Int.ofNat_dvd.mp h))
    obtain ⟨i, hi_lt, hdvd_i, hndvd_i⟩ := exists_charIdx_of_not_dvd hm hd0 hndvd_q
    have hdiff := order_truncLt_sub_sigmaAut hm hω hd0 hstep hM hmono
      (show i < h1 from hi_lt) hdvd_i hndvd_i
    exact ⟨hdiff.1, by rw [hdiff.2.2.1]; exact hmono (show i < h1 from hi_lt)⟩
  have hH_Y0 : H.eval Y₀ ≠ 0 ∧ (H.eval Y₀).order = v := by
    have hev : H.eval Y₀ = ∏ r : Fin q, (Y₀ - sigmaAut ω hω0 r Ylast) := by
      dsimp only [H, Ylast, hω0]
      rw [charPoly_def, eval_prod]
      simp only [eval_sub, eval_X, eval_C]
      rfl
    have hf_ord : ∀ r : Fin q,
        Y₀ - sigmaAut ω hω0 r Ylast ≠ 0 ∧
        (Y₀ - sigmaAut ω hω0 r Ylast).order =
          if r = ⟨0, hq_pos⟩ then M h1 else (Ylast - sigmaAut ω hω0 r Ylast).order := by
      intro r
      by_cases hr : r = ⟨0, hq_pos⟩
      · subst hr
        simp only [ite_true, Nat.cast_zero, sigmaAut_zero]
        exact ⟨hY0_sub_Ylast.1, hY0_sub_Ylast.2.2.1⟩
      · simp only [hr, ite_false]
        have her := hfac_er r (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
        have hlt : (Ylast - sigmaAut ω hω0 r Ylast).orderTop < (Y₀ - Ylast).orderTop := by
          rw [HahnSeries.orderTop_of_ne_zero her.1, ← HahnSeries.order_of_ne her.1,
            hY0_sub_Ylast.2.1, WithTop.coe_lt_coe]
          exact her.2
        have hsplit : Y₀ - sigmaAut ω hω0 r Ylast =
            (Ylast - sigmaAut ω hω0 r Ylast) + (Y₀ - Ylast) := by ring
        have hot : (Y₀ - sigmaAut ω hω0 r Ylast).orderTop =
            ((Ylast - sigmaAut ω hω0 r Ylast).order : WithTop ℤ) := by
          rw [hsplit, HahnSeries.orderTop_add_eq_left hlt, HahnSeries.orderTop_of_ne_zero her.1,
            ← HahnSeries.order_of_ne her.1]
        exact ⟨fun h0 ↦ by
            rw [h0, HahnSeries.orderTop_zero] at hot; exact WithTop.coe_ne_top hot.symm,
          hahn_order_eq_of_orderTop_eq hot⟩
    rw [hev]
    have hne : ∏ r : Fin q, (Y₀ - sigmaAut ω hω0 r Ylast) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ ↦ (hf_ord r).1
    refine ⟨hne, ?_⟩
    have hot : (∏ r : Fin q, (Y₀ - sigmaAut ω hω0 r Ylast)).orderTop = (v : WithTop ℤ) := by
      rw [hahn_orderTop_prod]
      have hterm : ∀ r : Fin q, (Y₀ - sigmaAut ω hω0 r Ylast).orderTop =
          ((if r = ⟨0, hq_pos⟩ then M h1 else (Ylast - sigmaAut ω hω0 r Ylast).order : ℤ) :
            WithTop ℤ) := fun r ↦ by
        rw [HahnSeries.orderTop_of_ne_zero (hf_ord r).1, ← HahnSeries.order_of_ne (hf_ord r).1,
          (hf_ord r).2]
      rw [Finset.sum_congr rfl fun r _ ↦ hterm r, ← WithTop.coe_sum,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hq_pos⟩)]
      simp only [ite_true]
      have hrest : ∑ r ∈ (Finset.univ : Finset (Fin q)).erase ⟨0, hq_pos⟩,
          (if r = ⟨0, hq_pos⟩ then M h1 else (Ylast - sigmaAut ω hω0 r Ylast).order) =
          v - M h1 := by
        refine (Finset.sum_congr rfl fun r hr ↦ ?_).trans hsum_er
        simp only [Finset.ne_of_mem_erase hr, ite_false]
      rw [hrest, add_sub_cancel]
    exact hahn_order_eq_of_orderTop_eq hot
  have hH_YM :
      (H.eval₂ (emb K) (emb K Ylast + HahnSeries.single (M h1 : ℚ) X)).order = (v : ℚ) := by
    let YM : HahnSeries ℚ (Polynomial K) := emb K Ylast + HahnSeries.single (M h1 : ℚ) X
    have hev : H.eval₂ (emb K) YM = ∏ r : Fin q, (YM - emb K (sigmaAut ω hω0 r Ylast)) := by
      dsimp only [H, Ylast, hω0]
      rw [charPoly_def, eval₂_finsetProd]
      simp only [eval₂_sub, eval₂_X, eval₂_C]
      rfl
    have hhot : (H.eval₂ (emb K) YM).orderTop = ((v : ℚ) : WithTop ℚ) := by
      rw [hev, hahn_orderTop_prod, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hq_pos⟩)]
      have h0 : (YM - emb K (sigmaAut ω hω0 (⟨0, hq_pos⟩ : Fin q) Ylast)).orderTop =
          ((M h1 : ℚ) : WithTop ℚ) := by
        simp [YM, sigmaAut_zero, HahnSeries.orderTop_single Polynomial.X_ne_zero]
      have hrest : ∑ r ∈ (Finset.univ : Finset (Fin q)).erase ⟨0, hq_pos⟩,
          (YM - emb K (sigmaAut ω hω0 r Ylast)).orderTop =
          (((v - M h1 : ℤ) : ℚ) : WithTop ℚ) := by
        have hterm : ∀ r ∈ (Finset.univ : Finset (Fin q)).erase ⟨0, hq_pos⟩,
            (YM - emb K (sigmaAut ω hω0 r Ylast)).orderTop =
              (((Ylast - sigmaAut ω hω0 r Ylast).order : ℚ) : WithTop ℚ) := by
          intro r hr
          have her := hfac_er r hr
          have hsplit : YM - emb K (sigmaAut ω hω0 r Ylast) =
              emb K (Ylast - sigmaAut ω hω0 r Ylast) + HahnSeries.single (M h1 : ℚ) X := by
            dsimp only [YM]; rw [map_sub]; ring
          have hlt : (emb K (Ylast - sigmaAut ω hω0 r Ylast)).orderTop <
              (HahnSeries.single (M h1 : ℚ) (X : Polynomial K)).orderTop := by
            rw [emb_orderTop_of_ne_zero her.1, HahnSeries.orderTop_single Polynomial.X_ne_zero,
              WithTop.coe_lt_coe]
            exact_mod_cast her.2
          rw [hsplit, HahnSeries.orderTop_add_eq_left hlt, emb_orderTop_of_ne_zero her.1]
        rw [Finset.sum_congr rfl hterm, ← WithTop.coe_sum]
        congr 1
        have : ∑ r ∈ (Finset.univ : Finset (Fin q)).erase ⟨0, hq_pos⟩,
            ((Ylast - sigmaAut ω hω0 r Ylast).order : ℚ) =
            ((∑ r ∈ (Finset.univ : Finset (Fin q)).erase ⟨0, hq_pos⟩,
              (Ylast - sigmaAut ω hω0 r Ylast).order : ℤ) : ℚ) := by push_cast; rfl
        rw [this, hsum_er]
      rw [h0, hrest, ← WithTop.coe_add]
      congr 1; push_cast; ring
    exact hahn_order_eq_of_orderTop_eq hhot
  refine ⟨hH_Y0, hH_YM, ?_⟩
  intro t k ht_le ht_min Yt s W
  have hk_le_h1 : k.castSucc ≤ h1.castSucc := by change k.1 ≤ h - 1; omega
  have hdLast_dk : dLast ∣ d k.castSucc := dvd_of_le_chain (fun l ↦ (hstep l).1) hk_le_h1
  have hdk_dvd : d k.castSucc ∣ m := hd0 ▸ dvd_of_le_chain (fun l ↦ (hstep l).1) (Fin.zero_le _)
  have hs_mul : s * (m / d k.castSucc) = q := by
    apply mul_right_cancel₀ hdLast_pos.ne'
    calc s * (m / d k.castSucc) * dLast
        = (m / d k.castSucc) * (s * dLast) := by ring
      _ = (m / d k.castSucc) * d k.castSucc := by rw [Nat.div_mul_cancel hdLast_dk]
      _ = m := Nat.div_mul_cancel hdk_dvd
      _ = q * dLast := hqd.symm
  have hs_pos : 1 ≤ s := by
    have : 0 < s := by
      by_contra h0
      have hs0 : s = 0 := Nat.eq_zero_of_not_pos h0
      rw [hs0, zero_mul] at hs_mul; omega
    omega
  have hfac_H : ∀ r : Fin q,
      let f := Yt - emb K (sigmaAut ω hω0 r Ylast)
      f ≠ 0 ∧ f.orderTop ≤ (t : WithTop ℚ) ∧
      (m / d k.castSucc ∣ r.1 → f.orderTop = (t : WithTop ℚ) ∧ f.leadingCoeff.natDegree = 1) ∧
      (¬ (m / d k.castSucc ∣ r.1) →
        f.orderTop < (t : WithTop ℚ) ∧ ∃ c : K, c ≠ 0 ∧ f.leadingCoeff = C c) := by
    intro r f
    have hf_eq : f = emb K (Ylast - sigmaAut ω hω0 r Ylast) + HahnSeries.single t X := by
      dsimp only [f, Yt]; rw [map_sub]; ring
    by_cases hdvd_r : m / d k.castSucc ∣ r.1
    · have he_ge : (t : WithTop ℚ) ≤ (emb K (Ylast - sigmaAut ω hω0 r Ylast)).orderTop := by
        by_cases hr0 : r.1 = 0
        · simp [hr0, sigmaAut_zero]
        · have hndvd_q : ¬ ((q : ℤ) ∣ (r.1 : ℤ)) := fun h ↦
            not_le_of_gt r.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) (Int.ofNat_dvd.mp h))
          obtain ⟨i, hi_lt, hdvd_i, hndvd_i⟩ := exists_charIdx_of_not_dvd hm hd0 hndvd_q
          have hk_le_i : k ≤ i := by
            by_contra hlt
            have hisucc : i.succ ≤ k.castSucc := by
              change i.1 + 1 ≤ k.1; exact Nat.succ_le_of_lt (not_le.mp hlt)
            exact hndvd_i (Int.ofNat_dvd.mpr
              (dvd_trans (div_dvd_div_of_le hm hd0 (fun l ↦ (hstep l).1) hisucc) hdvd_r))
          have hdiff := order_truncLt_sub_sigmaAut hm hω hd0 hstep hM hmono
            (show i < h1 from hi_lt) hdvd_i hndvd_i
          rw [emb_orderTop_of_ne_zero hdiff.1, hdiff.2.2.1, WithTop.coe_le_coe]
          exact le_trans ht_le (by exact_mod_cast hmono.monotone hk_le_i)
      have hc_deg0 : ((emb K (Ylast - sigmaAut ω hω0 r Ylast)).coeff t).natDegree = 0 := by
        by_cases hint : ∃ j : ℤ, (j : ℚ) = t
        · rcases hint with ⟨j, rfl⟩; rw [emb_coeff_int, Polynomial.natDegree_C]
        · push Not at hint; rw [emb_coeff_of_not_int _ hint, Polynomial.natDegree_zero]
      have hf_ge : (t : WithTop ℚ) ≤ f.orderTop := by
        rw [hf_eq]
        exact le_trans (le_min he_ge (by rw [HahnSeries.orderTop_single Polynomial.X_ne_zero]))
          HahnSeries.min_orderTop_le_orderTop_add
      have hf_ct : f.coeff t = (emb K (Ylast - sigmaAut ω hω0 r Ylast)).coeff t + X := by
        rw [hf_eq, HahnSeries.coeff_add, HahnSeries.coeff_single_same]
      have hf_cdeg : (f.coeff t).natDegree = 1 := by
        rw [hf_ct, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt
          (by rw [hc_deg0, Polynomial.natDegree_X]; omega), Polynomial.natDegree_X]
      have hf_cne : f.coeff t ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hf_cdeg; omega
      obtain ⟨h1', h2', _, h4'⟩ := hahn_orderTop_eq_of_ge_and_coeff_ne hf_ge hf_cne
      refine ⟨h1', le_of_eq h2', fun _ ↦ ⟨h2', by rw [h4', hf_cdeg]⟩, fun h ↦ (h hdvd_r).elim⟩
    · have hndvd_z : ¬ (((m / d k.castSucc : ℕ) : ℤ) ∣ (r.1 : ℤ)) := fun h ↦
        hdvd_r (Int.ofNat_dvd.mp h)
      obtain ⟨i, hi_k, hdvd_i, hndvd_i⟩ := exists_charIdx_of_not_dvd hm hd0 hndvd_z
      have hdiff := order_truncLt_sub_sigmaAut hm hω hd0 hstep hM hmono
        (show i < h1 by
          exact lt_of_lt_of_le (show i < k from hi_k) (show k ≤ h1 by change k.1 ≤ h - 1; omega))
        hdvd_i hndvd_i
      have hlt : (emb K (Ylast - sigmaAut ω hω0 r Ylast)).orderTop <
          (HahnSeries.single t (X : Polynomial K)).orderTop := by
        rw [emb_orderTop_of_ne_zero hdiff.1, hdiff.2.2.1,
          HahnSeries.orderTop_single Polynomial.X_ne_zero, WithTop.coe_lt_coe]
        exact ht_min i hi_k
      have hot : f.orderTop = ((M i : ℚ) : WithTop ℚ) := by
        rw [hf_eq, HahnSeries.orderTop_add_eq_left hlt, emb_orderTop_of_ne_zero hdiff.1,
          hdiff.2.2.1]
      have hlc : f.leadingCoeff = C (Ylast - sigmaAut ω hω0 r Ylast).leadingCoeff := by
        rw [hf_eq, HahnSeries.leadingCoeff_add_eq_left hlt, emb_leadingCoeff hdiff.1]
      have hne : f ≠ 0 := fun h0 ↦ by
        rw [h0, HahnSeries.orderTop_zero] at hot; exact WithTop.coe_ne_top hot.symm
      have hot_lt : f.orderTop < (t : WithTop ℚ) := by
        rw [hot, WithTop.coe_lt_coe]; exact ht_min i hi_k
      refine ⟨hne, le_of_lt hot_lt, fun h ↦ (hdvd_r h).elim,
        fun _ ↦ ⟨hot_lt, (Ylast - sigmaAut ω hω0 r Ylast).leadingCoeff,
          HahnSeries.leadingCoeff_ne_zero.mpr hdiff.1, hlc⟩⟩
  have hH_ev : H.eval₂ (emb K) Yt = ∏ r : Fin q, (Yt - emb K (sigmaAut ω hω0 r Ylast)) := by
    dsimp only [H, Ylast, hω0]
    rw [charPoly_def, eval₂_finsetProd]
    simp only [eval₂_sub, eval₂_X, eval₂_C]
    rfl
  have hH_ne : H.eval₂ (emb K) Yt ≠ 0 := by
    rw [hH_ev]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ (hfac_H r).1
  have hH_deg : ((H.eval₂ (emb K) Yt).leadingCoeff).natDegree = s := by
    rw [hH_ev, hahn_leadingCoeff_prod, Polynomial.natDegree_prod _ _
      fun r _ ↦ HahnSeries.leadingCoeff_ne_zero.mpr (hfac_H r).1]
    have hterm : ∀ r : Fin q,
        ((Yt - emb K (sigmaAut ω hω0 r Ylast)).leadingCoeff).natDegree =
        if m / d k.castSucc ∣ r.1 then 1 else 0 := by
      intro r
      by_cases hr : m / d k.castSucc ∣ r.1
      · simp [hr, ((hfac_H r).2.2.1 hr).2]
      · rcases ((hfac_H r).2.2.2 hr).2 with ⟨c, _, hc⟩
        simp [hr, hc]
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_boole, Nat.cast_id]
    exact hcard_div k.castSucc hk_le_h1
  have hFL_eq : F_L.eval₂ (emb K) Yt =
      ∏ r : Fin q, ∏ j : Fin dLast,
        (Yt - emb K (sigmaAut ω hω0 ((r.1 : ℤ) + (j.1 : ℤ) * (q : ℤ)) Y₀)) := by
    dsimp only [F_L, hω0]
    rw [eval₂_finsetProd]
    simp only [eval₂_sub, eval₂_X, eval₂_C]
    rw [← Finset.prod_product']
    let e : Fin q × Fin dLast → Fin m := fun p ↦
      ⟨p.1.1 + p.2.1 * q, by
        have h1' : p.1.1 < q := p.1.2
        have h2' : p.2.1 + 1 ≤ dLast := p.2.2
        calc p.1.1 + p.2.1 * q < q + p.2.1 * q := Nat.add_lt_add_right h1' _
          _ = (p.2.1 + 1) * q := by ring
          _ ≤ dLast * q := Nat.mul_le_mul_right q h2'
          _ = m := by rw [mul_comm, hqd]⟩
    symm
    refine Finset.prod_nbij e (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ _ p₂ _ hp
      have hv : p₁.1.1 + p₁.2.1 * q = p₂.1.1 + p₂.2.1 * q := congrArg Fin.val hp
      have hmod : p₁.1.1 = p₂.1.1 := by
        have := congrArg (· % q) hv
        rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt p₁.1.2, Nat.mod_eq_of_lt p₂.1.2] at this
      have hdiv : p₁.2.1 = p₂.2.1 := by
        have : p₁.2.1 * q = p₂.2.1 * q := by omega
        exact mul_right_cancel₀ hq_pos.ne' this
      exact Prod.ext (Fin.ext hmod) (Fin.ext hdiv)
    · intro r _
      refine ⟨(⟨r.1 % q, Nat.mod_lt _ hq_pos⟩, ⟨r.1 / q, ?_⟩), Finset.mem_univ _, Fin.ext ?_⟩
      · have hlt : r.1 < q * dLast := by rw [hqd]; exact r.2
        exact (Nat.div_lt_iff_lt_mul hq_pos).mpr (by rw [mul_comm]; exact hlt)
      · dsimp only [e]; rw [mul_comm, add_comm]; exact Nat.div_add_mod r.1 q
    · intro p _
      dsimp only [e]
      push_cast
      rfl
  have hpert : ∀ (r : Fin q) (j : Fin dLast),
      Yt - emb K (sigmaAut ω hω0 ((r.1 : ℤ) + (j.1 : ℤ) * (q : ℤ)) Y₀) =
        (Yt - emb K (sigmaAut ω hω0 r Ylast)) -
          emb K (sigmaAut ω hω0 ((r.1 : ℤ) + (j.1 : ℤ) * (q : ℤ)) (Y₀ - Ylast)) ∧
      (emb K (sigmaAut ω hω0 ((r.1 : ℤ) + (j.1 : ℤ) * (q : ℤ)) (Y₀ - Ylast))).orderTop =
        ((M h1 : ℚ) : WithTop ℚ) := by
    intro r j
    have hfix : sigmaAut ω hω0 ((r.1 : ℤ) + (j.1 : ℤ) * (q : ℤ)) Ylast =
        sigmaAut ω hω0 r Ylast := by
      rw [sigmaAut_add, hYlast_fix _ ⟨j.1, mul_comm _ _⟩]
    have heq : Yt - emb K (sigmaAut ω hω0 ((r.1 : ℤ) + (j.1 : ℤ) * (q : ℤ)) Y₀) =
        (Yt - emb K (sigmaAut ω hω0 r Ylast)) -
          emb K (sigmaAut ω hω0 ((r.1 : ℤ) + (j.1 : ℤ) * (q : ℤ)) (Y₀ - Ylast)) := by
      rw [map_sub, hfix, map_sub]; ring
    have hne : sigmaAut ω hω0 ((r.1 : ℤ) + (j.1 : ℤ) * (q : ℤ)) (Y₀ - Ylast) ≠ 0 :=
      fun h0 ↦ hY0_sub_Ylast.1 ((sigmaAut ω hω0 _).injective (h0.trans (map_zero _).symm))
    have hot :
        (emb K (sigmaAut ω hω0 ((r.1 : ℤ) + (j.1 : ℤ) * (q : ℤ)) (Y₀ - Ylast))).orderTop =
        ((M h1 : ℚ) : WithTop ℚ) := by
      rw [emb_orderTop_of_ne_zero hne, sigmaAut_order, hY0_sub_Ylast.2.2.1]
    exact ⟨heq, hot⟩
  have hHd_ot : ((H.eval₂ (emb K) Yt) ^ dLast).orderTop =
      (((dLast : ℚ) * W : ℚ) : WithTop ℚ) := by
    rw [hahn_orderTop_pow, HahnSeries.orderTop_of_ne_zero hH_ne, ← HahnSeries.order_of_ne hH_ne,
      ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hFL_sub_bound :
      (((dLast : ℚ) * W : ℚ) : WithTop ℚ) ≤
        (F_L.eval₂ (emb K) Yt - (H.eval₂ (emb K) Yt) ^ dLast).orderTop ∧
      ((F_L.eval₂ (emb K) Yt - (H.eval₂ (emb K) Yt) ^ dLast).coeff ((dLast : ℚ) * W)).natDegree <
        (dLast - 1) * s := by
    have ht_le_Mh1 : t ≤ (M h1 : ℚ) :=
      le_trans ht_le (by exact_mod_cast hmono.monotone (show k ≤ h1 by change k.1 ≤ h - 1; omega))
    rcases lt_or_eq_of_le ht_le_Mh1 with ht_lt | ht_eq
    · have hmatch : ∀ (r : Fin q) (j : Fin dLast),
          (Yt - emb K (sigmaAut ω hω0 ((r.1 : ℤ) + (j.1 : ℤ) * (q : ℤ)) Y₀)).orderTop =
            (Yt - emb K (sigmaAut ω hω0 r Ylast)).orderTop ∧
          (Yt - emb K (sigmaAut ω hω0 ((r.1 : ℤ) + (j.1 : ℤ) * (q : ℤ)) Y₀)).leadingCoeff =
            (Yt - emb K (sigmaAut ω hω0 r Ylast)).leadingCoeff := by
        intro r j
        have hp := hpert r j
        have hlt : (Yt - emb K (sigmaAut ω hω0 r Ylast)).orderTop <
            (-emb K (sigmaAut ω hω0 ((r.1 : ℤ) + (j.1 : ℤ) * (q : ℤ)) (Y₀ - Ylast))).orderTop := by
          rw [HahnSeries.orderTop_neg, hp.2]
          exact lt_of_le_of_lt (hfac_H r).2.1 (WithTop.coe_lt_coe.mpr ht_lt)
        rw [hp.1, sub_eq_add_neg]
        exact ⟨HahnSeries.orderTop_add_eq_left hlt, HahnSeries.leadingCoeff_add_eq_left hlt⟩
      have hFL_ot : (F_L.eval₂ (emb K) Yt).orderTop = (((dLast : ℚ) * W : ℚ) : WithTop ℚ) := by
        rw [hFL_eq, hahn_orderTop_prod, ← hHd_ot, hH_ev, hahn_orderTop_pow, hahn_orderTop_prod,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hahn_orderTop_prod, Finset.sum_congr rfl fun j _ ↦ (hmatch r j).1, Finset.sum_const,
          Finset.card_fin]
      have hFL_lc : (F_L.eval₂ (emb K) Yt).leadingCoeff =
          ((H.eval₂ (emb K) Yt) ^ dLast).leadingCoeff := by
        rw [hFL_eq, hahn_leadingCoeff_prod, hH_ev, hahn_leadingCoeff_pow, hahn_leadingCoeff_prod,
          ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [hahn_leadingCoeff_prod, Finset.prod_congr rfl fun j _ ↦ (hmatch r j).2,
          Finset.prod_const, Finset.card_fin]
      have hsub_ge : (((dLast : ℚ) * W : ℚ) : WithTop ℚ) ≤
          (F_L.eval₂ (emb K) Yt - (H.eval₂ (emb K) Yt) ^ dLast).orderTop := by
        refine le_trans ?_ HahnSeries.min_orderTop_le_orderTop_sub
        rw [hFL_ot, hHd_ot, min_self]
      have hsub_c0 :
          (F_L.eval₂ (emb K) Yt - (H.eval₂ (emb K) Yt) ^ dLast).coeff ((dLast : ℚ) * W) = 0 := by
        rw [HahnSeries.coeff_sub]
        have h1' : (F_L.eval₂ (emb K) Yt).coeff ((dLast : ℚ) * W) =
            (F_L.eval₂ (emb K) Yt).leadingCoeff := by
          rw [HahnSeries.leadingCoeff_eq, hahn_order_eq_of_orderTop_eq hFL_ot]
        have h2' : ((H.eval₂ (emb K) Yt) ^ dLast).coeff ((dLast : ℚ) * W) =
            ((H.eval₂ (emb K) Yt) ^ dLast).leadingCoeff := by
          rw [HahnSeries.leadingCoeff_eq, hahn_order_eq_of_orderTop_eq hHd_ot]
        rw [h1', h2', hFL_lc, sub_self]
      refine ⟨hsub_ge, ?_⟩
      rw [hsub_c0, Polynomial.natDegree_zero]
      exact Nat.mul_pos (by omega) (by omega)
    · have hmatch_ne : ∀ r ∈ (Finset.univ : Finset (Fin q)).erase ⟨0, hq_pos⟩, ∀ j : Fin dLast,
          (Yt - emb K (sigmaAut ω hω0 ((r.1 : ℤ) + (j.1 : ℤ) * (q : ℤ)) Y₀)).orderTop =
            (Yt - emb K (sigmaAut ω hω0 r Ylast)).orderTop ∧
          (Yt - emb K (sigmaAut ω hω0 ((r.1 : ℤ) + (j.1 : ℤ) * (q : ℤ)) Y₀)).leadingCoeff =
            (Yt - emb K (sigmaAut ω hω0 r Ylast)).leadingCoeff := by
        intro r hr j
        have her := hfac_er r hr
        have hp := hpert r j
        have hr_ot : (Yt - emb K (sigmaAut ω hω0 r Ylast)).orderTop =
            (((Ylast - sigmaAut ω hω0 r Ylast).order : ℚ) : WithTop ℚ) := by
          have hsplit : Yt - emb K (sigmaAut ω hω0 r Ylast) =
              emb K (Ylast - sigmaAut ω hω0 r Ylast) + HahnSeries.single t X := by
            dsimp only [Yt]; rw [map_sub]; ring
          have hlt' : (emb K (Ylast - sigmaAut ω hω0 r Ylast)).orderTop <
              (HahnSeries.single t (X : Polynomial K)).orderTop := by
            rw [emb_orderTop_of_ne_zero her.1, HahnSeries.orderTop_single Polynomial.X_ne_zero,
              ht_eq, WithTop.coe_lt_coe]
            exact_mod_cast her.2
          rw [hsplit, HahnSeries.orderTop_add_eq_left hlt', emb_orderTop_of_ne_zero her.1]
        have hlt : (Yt - emb K (sigmaAut ω hω0 r Ylast)).orderTop <
            (-emb K (sigmaAut ω hω0 ((r.1 : ℤ) + (j.1 : ℤ) * (q : ℤ)) (Y₀ - Ylast))).orderTop := by
          rw [HahnSeries.orderTop_neg, hp.2, hr_ot, WithTop.coe_lt_coe]
          exact_mod_cast her.2
        rw [hp.1, sub_eq_add_neg]
        exact ⟨HahnSeries.orderTop_add_eq_left hlt, HahnSeries.leadingCoeff_add_eq_left hlt⟩
      let ζ : K := ω ^ ((q : ℤ) * M h1)
      have hζ : IsPrimitiveRoot ζ dLast := by
        rw [IsPrimitiveRoot.iff_def]
        refine ⟨?_, ?_⟩
        · change (ω ^ ((q : ℤ) * M h1)) ^ dLast = 1
          rw [← zpow_natCast, ← zpow_mul]
          refine (hω.zpow_eq_one_iff_dvd _).mpr ⟨M h1, ?_⟩
          have hmul : (q : ℤ) * (dLast : ℤ) = (m : ℤ) := by exact_mod_cast hqd
          calc (q : ℤ) * M h1 * (dLast : ℤ) = (q : ℤ) * (dLast : ℤ) * M h1 := by ring
            _ = (m : ℤ) * M h1 := by rw [hmul]
        · intro l hl
          change (ω ^ ((q : ℤ) * M h1)) ^ l = 1 at hl
          rw [← zpow_natCast, ← zpow_mul] at hl
          have hdvd_m : (m : ℤ) ∣ (q : ℤ) * M h1 * (l : ℤ) := (hω.zpow_eq_one_iff_dvd _).mp hl
          have hmul : (m : ℤ) = (q : ℤ) * (dLast : ℤ) := by exact_mod_cast hqd.symm
          rw [hmul] at hdvd_m
          have hdvd_d : (dLast : ℤ) ∣ M h1 * (l : ℤ) := by
            rcases hdvd_m with ⟨u, hu⟩
            refine ⟨u, ?_⟩
            apply mul_left_cancel₀ (show (q : ℤ) ≠ 0 by exact_mod_cast hq_pos.ne')
            calc (q : ℤ) * (M h1 * (l : ℤ)) = (q : ℤ) * M h1 * (l : ℤ) := by ring
              _ = (q : ℤ) * (dLast : ℤ) * u := hu
              _ = (q : ℤ) * ((dLast : ℤ) * u) := by ring
          have hdvd_nat : dLast ∣ (M h1).natAbs * l := by
            have := Int.natCast_dvd.mp hdvd_d
            simpa [Int.natAbs_mul] using this
          have hcop : Nat.Coprime dLast (M h1).natAbs := by
            change Nat.gcd dLast (M h1).natAbs = 1
            have hgcd := (hM h1).2.2.2
            rw [hsucc_eq, hdlast] at hgcd
            exact hgcd.symm
          exact hcop.dvd_of_dvd_mul_left hdvd_nat
      let c₀ : K := Y₀.coeff (M h1)
      have h0_fac : ∀ j : Fin dLast,
          (Yt - emb K (sigmaAut ω hω0 ((j.1 : ℤ) * (q : ℤ)) Y₀)).orderTop =
            ((M h1 : ℚ) : WithTop ℚ) ∧
          (Yt - emb K (sigmaAut ω hω0 ((j.1 : ℤ) * (q : ℤ)) Y₀)).leadingCoeff =
            X - C (c₀ * ζ ^ j.1) := by
        intro j
        have hp := hpert ⟨0, hq_pos⟩ j
        simp only [Nat.cast_zero, zero_add] at hp
        have hY00 : Yt - emb K (sigmaAut ω hω0 0 Ylast) = HahnSeries.single (M h1 : ℚ) X := by
          simp [Yt, ht_eq, sigmaAut_zero]
        have heq_j : Yt - emb K (sigmaAut ω hω0 ((j.1 : ℤ) * (q : ℤ)) Y₀) =
            HahnSeries.single (M h1 : ℚ) X -
              emb K (sigmaAut ω hω0 ((j.1 : ℤ) * (q : ℤ)) (Y₀ - Ylast)) := by
          rw [hp.1, hY00]
        have hge_j : ((M h1 : ℚ) : WithTop ℚ) ≤
            (Yt - emb K (sigmaAut ω hω0 ((j.1 : ℤ) * (q : ℤ)) Y₀)).orderTop := by
          rw [heq_j]
          refine le_trans ?_ HahnSeries.min_orderTop_le_orderTop_sub
          rw [HahnSeries.orderTop_single Polynomial.X_ne_zero, hp.2, min_self]
        have hc_j :
            (Yt - emb K (sigmaAut ω hω0 ((j.1 : ℤ) * (q : ℤ)) Y₀)).coeff (M h1 : ℚ) =
            X - C (c₀ * ζ ^ j.1) := by
          rw [heq_j, HahnSeries.coeff_sub, HahnSeries.coeff_single_same, emb_coeff_int,
            sigmaAut_coeff, HahnSeries.coeff_sub, truncLt_coeff]
          simp only [lt_irrefl, ite_false, sub_zero]
          congr 2
          change ω ^ ((j.1 : ℤ) * (q : ℤ) * M h1) * c₀ = c₀ * (ω ^ ((q : ℤ) * M h1)) ^ j.1
          rw [← zpow_natCast, ← zpow_mul, mul_comm c₀]
          congr 2; ring
        have hne_j : (X - C (c₀ * ζ ^ j.1) : Polynomial K) ≠ 0 :=
          (Polynomial.monic_X_sub_C _).ne_zero
        obtain ⟨_, hot_j, _, hlc_j⟩ :=
          hahn_orderTop_eq_of_ge_and_coeff_ne hge_j (by rwa [hc_j])
        exact ⟨hot_j, hlc_j.trans hc_j⟩
      let P_rest_FL : HahnSeries ℚ (Polynomial K) :=
        ∏ r ∈ (Finset.univ : Finset (Fin q)).erase ⟨0, hq_pos⟩,
          ∏ j : Fin dLast, (Yt - emb K (sigmaAut ω hω0 ((r.1 : ℤ) + (j.1 : ℤ) * (q : ℤ)) Y₀))
      let P_rest_H : HahnSeries ℚ (Polynomial K) :=
        ∏ r ∈ (Finset.univ : Finset (Fin q)).erase ⟨0, hq_pos⟩,
          (Yt - emb K (sigmaAut ω hω0 r Ylast)) ^ dLast
      have hrest_ot : P_rest_FL.orderTop = P_rest_H.orderTop := by
        dsimp only [P_rest_FL, P_rest_H]
        rw [hahn_orderTop_prod, hahn_orderTop_prod]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [hahn_orderTop_prod, hahn_orderTop_pow,
          Finset.sum_congr rfl fun j _ ↦ (hmatch_ne r hr j).1, Finset.sum_const, Finset.card_fin]
      have hrest_lc : P_rest_FL.leadingCoeff = P_rest_H.leadingCoeff := by
        dsimp only [P_rest_FL, P_rest_H]
        rw [hahn_leadingCoeff_prod, hahn_leadingCoeff_prod]
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        rw [hahn_leadingCoeff_prod, hahn_leadingCoeff_pow,
          Finset.prod_congr rfl fun j _ ↦ (hmatch_ne r hr j).2, Finset.prod_const, Finset.card_fin]
      have hrest_lc_C : ∃ a : K, P_rest_H.leadingCoeff = C a := by
        dsimp only [P_rest_H]
        rw [hahn_leadingCoeff_prod]
        have hC_each : ∀ r ∈ (Finset.univ : Finset (Fin q)).erase ⟨0, hq_pos⟩,
            ∃ a : K, ((Yt - emb K (sigmaAut ω hω0 r Ylast)) ^ dLast).leadingCoeff = C a := by
          intro r hr
          have hr_pos : 0 < r.1 :=
            Nat.pos_of_ne_zero fun h0 ↦ (Finset.ne_of_mem_erase hr) (Fin.ext h0)
          have hk_eq_h1 : k = h1 := by
            by_contra hne
            have hlt : k < h1 := lt_of_le_of_ne (show k ≤ h1 by change k.1 ≤ h - 1; omega) hne
            exact not_lt_of_ge ht_le (by rw [ht_eq]; exact_mod_cast hmono hlt)
          have hndvd_r : ¬ (m / d k.castSucc ∣ r.1) := by
            rw [hk_eq_h1]
            exact fun h ↦ not_le_of_gt r.2 (Nat.le_of_dvd hr_pos h)
          rcases ((hfac_H r).2.2.2 hndvd_r).2 with ⟨c, _, hc⟩
          refine ⟨c ^ dLast, ?_⟩
          rw [hahn_leadingCoeff_pow, hc, map_pow]
        choose a ha using hC_each
        refine ⟨∏ r ∈ (Finset.univ : Finset (Fin q)).erase ⟨0, hq_pos⟩,
          if hr : r ∈ (Finset.univ : Finset (Fin q)).erase ⟨0, hq_pos⟩ then a r hr else 1, ?_⟩
        rw [map_prod]
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        simp [hr, ha r hr]
      have hFL_split : F_L.eval₂ (emb K) Yt =
          (∏ j : Fin dLast,
            (Yt - emb K (sigmaAut ω hω0 ((j.1 : ℤ) * (q : ℤ)) Y₀))) * P_rest_FL := by
        rw [hFL_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨0, hq_pos⟩)]
        simp [P_rest_FL]
      have hHd_split : (H.eval₂ (emb K) Yt) ^ dLast =
          (HahnSeries.single (M h1 : ℚ) (X : Polynomial K)) ^ dLast * P_rest_H := by
        rw [hH_ev, ← Finset.prod_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨0, hq_pos⟩)]
        simp [P_rest_H, Yt, ht_eq, sigmaAut_zero]
      have h0_FL_ot : (∏ j : Fin dLast,
          (Yt - emb K (sigmaAut ω hω0 ((j.1 : ℤ) * (q : ℤ)) Y₀))).orderTop =
          ((HahnSeries.single (M h1 : ℚ) (X : Polynomial K)) ^ dLast).orderTop := by
        rw [hahn_orderTop_prod, hahn_orderTop_pow,
          Finset.sum_congr rfl fun j _ ↦ (h0_fac j).1, Finset.sum_const, Finset.card_fin,
          HahnSeries.orderTop_single Polynomial.X_ne_zero]
      have hFL_ot : (F_L.eval₂ (emb K) Yt).orderTop = (((dLast : ℚ) * W : ℚ) : WithTop ℚ) := by
        rw [← hHd_ot, hFL_split, hHd_split, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul,
          h0_FL_ot, hrest_ot]
      have hsub_ge : (((dLast : ℚ) * W : ℚ) : WithTop ℚ) ≤
          (F_L.eval₂ (emb K) Yt - (H.eval₂ (emb K) Yt) ^ dLast).orderTop := by
        refine le_trans ?_ HahnSeries.min_orderTop_le_orderTop_sub
        rw [hFL_ot, hHd_ot, min_self]
      have hsub_coeff :
          ∃ b : K,
            (F_L.eval₂ (emb K) Yt - (H.eval₂ (emb K) Yt) ^ dLast).coeff ((dLast : ℚ) * W) =
              C b := by
        rcases hrest_lc_C with ⟨a, ha⟩
        refine ⟨-(a * c₀ ^ dLast), ?_⟩
        rw [HahnSeries.coeff_sub]
        have h1' : (F_L.eval₂ (emb K) Yt).coeff ((dLast : ℚ) * W) =
            (F_L.eval₂ (emb K) Yt).leadingCoeff := by
          rw [HahnSeries.leadingCoeff_eq, hahn_order_eq_of_orderTop_eq hFL_ot]
        have h2' : ((H.eval₂ (emb K) Yt) ^ dLast).coeff ((dLast : ℚ) * W) =
            ((H.eval₂ (emb K) Yt) ^ dLast).leadingCoeff := by
          rw [HahnSeries.leadingCoeff_eq, hahn_order_eq_of_orderTop_eq hHd_ot]
        rw [h1', h2', hFL_split, hHd_split, HahnSeries.leadingCoeff_mul,
          HahnSeries.leadingCoeff_mul, hrest_lc, ha, hahn_leadingCoeff_prod,
          Finset.prod_congr rfl fun j _ ↦ (h0_fac j).2,
          prod_X_sub_C_mul_primRoot hdLast_pos hζ c₀,
          hahn_leadingCoeff_pow, HahnSeries.leadingCoeff_eq,
          HahnSeries.order_single Polynomial.X_ne_zero, HahnSeries.coeff_single_same]
        simp only [map_neg, map_mul]
        ring
      refine ⟨hsub_ge, ?_⟩
      rcases hsub_coeff with ⟨b, hb⟩
      rw [hb, Polynomial.natDegree_C]
      exact Nat.mul_pos (by omega) (by omega)
  exact ⟨hs_pos, hs_mul, hH_ne, hH_deg, hFL_sub_bound.1, hFL_sub_bound.2⟩

/-! ### 2. Approximate-root contradiction and main degree divisibility theorem -/

/-- Core contradiction over a characteristic-zero field containing a primitive `m`-th root of
unity: if `x, y ∈ K[T]` with `x` monic, `1 < deg x < deg y`, and `¬ (deg x ∣ deg y)`, then
`T ∉ K[x, y]`. -/
private theorem not_X_mem_adjoin_of_lt_not_dvd {K : Type*} [Field K] [CharZero K]
    {x y : Polynomial K} (hx_mon : x.Monic) (hm : 1 < x.natDegree)
    (hmn : x.natDegree < y.natDegree) (hndvd : ¬ (x.natDegree ∣ y.natDegree))
    {ω : K} (hω : IsPrimitiveRoot ω x.natDegree)
    (hX : X ∈ Algebra.adjoin K ({x, y} : Set (Polynomial K))) : False := by
  have hy_ne : y ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hmn; omega
  set m := x.natDegree
  set n := y.natDegree
  have hm0 : 0 < m := by omega
  let hω0 : ω ≠ 0 := hω.ne_zero hm0.ne'
  obtain ⟨t_u, ht_ord, ht_lc, hx_eq, hord⟩ := exists_laurent_param hx_mon hm0
  obtain ⟨F, hF_mon, hF_deg, hF_eval⟩ := exists_bivariate_minpoly x y hx_mon hm0
  have hfac := factor_and_derivative_bound hm0 hω ht_ord ht_lc hx_eq hord hX hF_mon hF_deg hF_eval
  let ψ_L := (Polynomial.aeval (R := K) (HahnSeries.single (-(m : ℤ)) (1 : K))).toRingHom
  let F_L := F.map ψ_L
  let Y₀ := Polynomial.aeval t_u y
  have hY₀_ot : Y₀.orderTop = (-(n : ℤ) : ℤ) := (hord y hy_ne).1
  have hY₀_ne : Y₀ ≠ 0 := fun h0 ↦ by
    rw [h0, HahnSeries.orderTop_zero] at hY₀_ot; exact WithTop.coe_ne_top hY₀_ot.symm
  have hY₀_ord : Y₀.order = -(n : ℤ) := hahn_order_eq_of_orderTop_eq hY₀_ot
  have hinj : Function.Injective (fun r : Fin m ↦ sigmaAut ω hω0 r Y₀) :=
    sigmaAut_injective_of_X_mem_adjoin hm0 hω ht_ord ht_lc hx_eq hX
  have hderiv_ge : -((m - 1 : ℕ) : ℤ) ≤
      ∑ r ∈ (Finset.univ : Finset (Fin m)).erase ⟨0, hm0⟩,
        (Y₀ - sigmaAut ω hω0 r Y₀).order := by
    have hprod_ne : ∀ r ∈ (Finset.univ : Finset (Fin m)).erase ⟨0, hm0⟩,
        Y₀ - sigmaAut ω hω0 r Y₀ ≠ 0 := fun r hr ↦
      sub_ne_zero.mpr fun heq ↦ (Finset.ne_of_mem_erase hr)
        (hinj (by simpa [sigmaAut_zero] using heq.symm))
    have hder_eq : F_L.derivative.eval Y₀ =
        ∏ r ∈ (Finset.univ : Finset (Fin m)).erase ⟨0, hm0⟩, (Y₀ - sigmaAut ω hω0 r Y₀) :=
      hfac.2.1
    have hder_ot : (F_L.derivative.eval Y₀).orderTop =
        ((∑ r ∈ (Finset.univ : Finset (Fin m)).erase ⟨0, hm0⟩,
          (Y₀ - sigmaAut ω hω0 r Y₀).order : ℤ) : WithTop ℤ) := by
      rw [hder_eq, hahn_orderTop_prod]
      have hterm : ∀ r ∈ (Finset.univ : Finset (Fin m)).erase ⟨0, hm0⟩,
          (Y₀ - sigmaAut ω hω0 r Y₀).orderTop =
          ((Y₀ - sigmaAut ω hω0 r Y₀).order : WithTop ℤ) := fun r hr ↦ by
        rw [HahnSeries.orderTop_of_ne_zero (hprod_ne r hr),
          ← HahnSeries.order_of_ne (hprod_ne r hr)]
      rw [Finset.sum_congr rfl hterm, ← WithTop.coe_sum]
    have hder_ord : (F_L.derivative.eval Y₀).order =
        ∑ r ∈ (Finset.univ : Finset (Fin m)).erase ⟨0, hm0⟩,
          (Y₀ - sigmaAut ω hω0 r Y₀).order := hahn_order_eq_of_orderTop_eq hder_ot
    rw [← hder_ord]
    exact hfac.2.2.1
  obtain ⟨h, d, M, v, hh, hd0, hdlast, hstep, hM, hmono, hv_pos, hlast_props⟩ :=
    exists_charSeq_pos_v hm hmn hndvd hω Y₀ hinj hY₀_ne hY₀_ord hderiv_ge
  obtain ⟨hdLast_ge2, _, hv_eq⟩ := hlast_props hh
  let h1 : Fin h := ⟨h - 1, by omega⟩
  set dLast := d h1.castSucc
  set q := m / dLast
  have hdLast_ge2' : 2 ≤ dLast := hdLast_ge2
  have hdLast_dvd : dLast ∣ m := hd0 ▸ dvd_of_le_chain (fun j ↦ (hstep j).1) (Fin.zero_le _)
  have hdLast_pos : 0 < dLast := by omega
  have hqd : dLast * q = m := by rw [mul_comm]; exact Nat.div_mul_cancel hdLast_dvd
  have hq_pos : 0 < q := by
    by_contra h0
    have : q = 0 := Nat.eq_zero_of_not_pos h0
    rw [this, mul_zero] at hqd; omega
  have hdLast_unit : IsUnit (dLast : Polynomial K) := by
    have hne : (dLast : K) ≠ 0 := Nat.cast_ne_zero.mpr hdLast_pos.ne'
    have hu : IsUnit (dLast : K) := isUnit_iff_ne_zero.mpr hne
    simpa using hu.map (Polynomial.C : K →+* Polynomial K)
  obtain ⟨G, hG_mon, hG_deg, hG_rem⟩ :=
    Polynomial.exists_approximateRoot hdLast_pos hdLast_unit F hF_mon (hF_deg.trans hqd.symm)
  let G_L := G.map ψ_L
  let H := charPoly hm0 hω Y₀ d M h1
  let E := G_L - H
  let R := F_L - G_L ^ dLast
  let Ylast := truncLt Y₀ (M h1)
  obtain ⟨hH_mon, hH_deg, hH_inv⟩ := charPoly_monic_deg_inv hm0 hω hd0 hstep hM h1
  have hH_deg' : H.natDegree = q := hH_deg
  have hG_L_mon : G_L.Monic := hG_mon.map ψ_L
  have hG_L_deg : G_L.natDegree = q := by rw [hG_mon.natDegree_map ψ_L, hG_deg]
  have hG_L_inv : PolyIsSigmaInv ω hω0 G_L :=
    PolyIsSigmaInv.map_aeval_single_neg_m hω0 hω.pow_eq_one G
  have hF_L_inv : PolyIsSigmaInv ω hω0 F_L :=
    PolyIsSigmaInv.map_aeval_single_neg_m hω0 hω.pow_eq_one F
  have hE_inv : PolyIsSigmaInv ω hω0 E := hG_L_inv.sub hH_inv
  have hR_inv : PolyIsSigmaInv ω hω0 R := hF_L_inv.sub (hG_L_inv.pow dLast)
  have hE_deg : E.natDegree < q :=
    natDegree_sub_lt_of_monic_eq hq_pos hG_L_mon hH_mon hG_L_deg hH_deg'
  have hR_deg : R.natDegree < (dLast - 1) * q := by
    have hR_eq : R = (F - G ^ dLast).map ψ_L := by simp [R, F_L, G_L]
    by_cases hR0 : R = 0
    · rw [hR0, natDegree_zero]; exact Nat.mul_pos (by omega) hq_pos
    · have hlt : R.degree < (((dLast - 1) * q : ℕ) : WithBot ℕ) := by
        rw [hR_eq]
        exact lt_of_le_of_lt Polynomial.degree_map_le hG_rem
      rw [degree_eq_natDegree hR0] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  have hH_props := eval₂_H_properties hm0 hω hh hd0 hdlast hstep hM hmono hv_eq
  have hFL_eq_prod : F_L = ∏ r : Fin m, (X - C (sigmaAut ω hω0 r Y₀)) := hfac.1
  have hE_big : E = 0 ∨
      (v : ℚ) < (E.eval₂ (emb K) (emb K Ylast + HahnSeries.single (M h1 : ℚ) X)).order := by
    by_contra hcontra
    push Not at hcontra
    rcases hcontra with ⟨hE_ne, hE_le⟩
    obtain ⟨L_H, hL_H, _, hL_H_from, hH_min⟩ :=
      eval₂_order_eq_min_affine (K := K) Ylast hH_mon.ne_zero
    obtain ⟨L_E, hL_E, hL_E_to, _, hE_min⟩ :=
      eval₂_order_eq_min_affine (K := K) Ylast hE_ne
    set B : ℚ := L_E.inf' hL_E fun p ↦ p.1
    set t₁ : ℚ := min 0 (min B (M h1 : ℚ))
    have ht₁_le_0 : t₁ ≤ 0 := min_le_left _ _
    have ht₁_le_B : t₁ ≤ B := le_trans (min_le_right _ _) (min_le_left _ _)
    have ht₁_le_M : t₁ ≤ (M h1 : ℚ) := le_trans (min_le_right _ _) (min_le_right _ _)
    have h1_le : L_H.inf' hL_H (fun p ↦ p.1 + p.2 * t₁) ≤
        L_E.inf' hL_E (fun p ↦ p.1 + p.2 * t₁) := by
      have hH_top_mem : ((0 : ℚ), (q : ℚ)) ∈ L_H := by
        have hc : (Polynomial.taylor Ylast H).coeff q ≠ 0 := by
          rw [← hH_deg', Polynomial.coeff_taylor_natDegree, hH_mon.leadingCoeff]; exact one_ne_zero
        have hc0 : ((Polynomial.taylor Ylast H).coeff q).order = 0 := by
          rw [← hH_deg', Polynomial.coeff_taylor_natDegree, hH_mon.leadingCoeff,
            HahnSeries.order_one]
        have hmem := hL_H_from q (le_of_eq hH_deg'.symm) hc
        rwa [hc0, Int.cast_zero] at hmem
      have hH_le : L_H.inf' hL_H (fun p ↦ p.1 + p.2 * t₁) ≤ (q : ℚ) * t₁ := by
        have h := Finset.inf'_le (f := fun p : ℚ × ℚ ↦ p.1 + p.2 * t₁) hH_top_mem
        rwa [zero_add] at h
      have hE_ge : (q : ℚ) * t₁ ≤ L_E.inf' hL_E (fun p ↦ p.1 + p.2 * t₁) := by
        refine Finset.le_inf' hL_E _ fun p hp ↦ ?_
        obtain ⟨j, hj_le, _, rfl⟩ := hL_E_to p hp
        have hj_lt : j < q := lt_of_le_of_lt hj_le hE_deg
        have hj_q : (j : ℚ) ≤ (q : ℚ) - 1 := by
          have : (j : ℤ) ≤ (q : ℤ) - 1 := by omega
          exact_mod_cast this
        have hB_le : B ≤ (((Polynomial.taylor Ylast E).coeff j).order : ℚ) :=
          Finset.inf'_le (f := fun p : ℚ × ℚ ↦ p.1) hp
        nlinarith
      exact le_trans hH_le hE_ge
    have h2_le : L_E.inf' hL_E (fun p ↦ p.1 + p.2 * (M h1 : ℚ)) ≤
        L_H.inf' hL_H (fun p ↦ p.1 + p.2 * (M h1 : ℚ)) := by
      rw [← (hE_min (M h1 : ℚ)).2, ← (hH_min (M h1 : ℚ)).2, hH_props.2.1]
      exact hE_le
    obtain ⟨t₀, _, ht₀_le, ht₀_eq⟩ :=
      exists_eq_of_min_affine_le_ge L_H L_E hL_H hL_E ht₁_le_M h1_le h2_le
    let Sk := (Finset.univ : Finset (Fin h)).filter fun i ↦ t₀ ≤ (M i : ℚ)
    have hSk_ne : Sk.Nonempty := ⟨h1, Finset.mem_filter.mpr ⟨Finset.mem_univ h1, ht₀_le⟩⟩
    let k : Fin h := Sk.min' hSk_ne
    have hk_le : t₀ ≤ (M k : ℚ) := (Finset.mem_filter.mp (Finset.min'_mem Sk hSk_ne)).2
    have hk_min : ∀ i : Fin h, i < k → (M i : ℚ) < t₀ := by
      intro i hi
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (Finset.min'_le Sk i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge⟩)) hi
    let Yt₀ : HahnSeries ℚ (Polynomial K) := emb K Ylast + HahnSeries.single t₀ X
    set s := d k.castSucc / dLast
    set W := (H.eval₂ (emb K) Yt₀).order
    obtain ⟨hs_pos, hs_mul, hH_t0_ne, hH_t0_deg, hFL_t0_ge, hFL_t0_deg⟩ :=
      hH_props.2.2 t₀ k hk_le hk_min
    rw [← hFL_eq_prod] at hFL_t0_ge hFL_t0_deg
    have hs_pos' : 1 ≤ s := hs_pos
    have hFL_t0_deg' :
        ((F_L.eval₂ (emb K) Yt₀ - (H.eval₂ (emb K) Yt₀) ^ dLast).coeff
          ((dLast : ℚ) * W)).natDegree < (dLast - 1) * s := hFL_t0_deg
    have hE_t0_ne : E.eval₂ (emb K) Yt₀ ≠ 0 := (hE_min t₀).1
    have hE_t0_ord : (E.eval₂ (emb K) Yt₀).order = W := by
      rw [(hE_min t₀).2, ← ht₀_eq, ← (hH_min t₀).2]
    have hE_t0_deg : ((E.eval₂ (emb K) Yt₀).leadingCoeff).natDegree < s :=
      (eval₂_Z_deg_lt_of_polyIsSigmaInv hm0 hω hh hd0 hstep hM hmono hk_le hk_min s E
        hE_inv hE_ne (by rw [hs_mul]; exact hE_deg)).2
    have hH_ge : (W : WithTop ℚ) ≤ (H.eval₂ (emb K) Yt₀).orderTop := by
      rw [HahnSeries.orderTop_of_ne_zero hH_t0_ne, ← HahnSeries.order_of_ne hH_t0_ne]
    have hE_ge : (W : WithTop ℚ) ≤ (E.eval₂ (emb K) Yt₀).orderTop := by
      rw [HahnSeries.orderTop_of_ne_zero hE_t0_ne, ← HahnSeries.order_of_ne hE_t0_ne, hE_t0_ord]
    have hsum_ge : (W : WithTop ℚ) ≤ (H.eval₂ (emb K) Yt₀ + E.eval₂ (emb K) Yt₀).orderTop :=
      le_trans (le_min hH_ge hE_ge) HahnSeries.min_orderTop_le_orderTop_add
    have hHE_ge : (((dLast : ℚ) * W : ℚ) : WithTop ℚ) ≤
        ((H.eval₂ (emb K) Yt₀ + E.eval₂ (emb K) Yt₀) ^ dLast -
          (H.eval₂ (emb K) Yt₀) ^ dLast).orderTop := by
      refine le_trans ?_ HahnSeries.min_orderTop_le_orderTop_sub
      exact le_min
        (by simpa [nsmul_eq_mul] using (hahn_coeff_pow_of_orderTop_ge hsum_ge dLast).1)
        (by simpa [nsmul_eq_mul] using (hahn_coeff_pow_of_orderTop_ge hH_ge dLast).1)
    have hHE_coeff :
        ((H.eval₂ (emb K) Yt₀ + E.eval₂ (emb K) Yt₀) ^ dLast -
          (H.eval₂ (emb K) Yt₀) ^ dLast).coeff ((dLast : ℚ) * W) =
        ((H.eval₂ (emb K) Yt₀).leadingCoeff + (E.eval₂ (emb K) Yt₀).leadingCoeff) ^ dLast -
          ((H.eval₂ (emb K) Yt₀).leadingCoeff) ^ dLast := by
      rw [HahnSeries.coeff_sub,
        show (dLast : ℚ) * W = dLast • W by rw [nsmul_eq_mul],
        (hahn_coeff_pow_of_orderTop_ge hsum_ge dLast).2,
        (hahn_coeff_pow_of_orderTop_ge hH_ge dLast).2,
        HahnSeries.coeff_add,
        show (H.eval₂ (emb K) Yt₀).coeff W = (H.eval₂ (emb K) Yt₀).leadingCoeff by
          rw [HahnSeries.leadingCoeff_eq],
        show (E.eval₂ (emb K) Yt₀).coeff W = (E.eval₂ (emb K) Yt₀).leadingCoeff by
          rw [HahnSeries.leadingCoeff_eq, hE_t0_ord]]
    have hHE_deg_ge : (dLast - 1) * s ≤
        (((H.eval₂ (emb K) Yt₀ + E.eval₂ (emb K) Yt₀) ^ dLast -
          (H.eval₂ (emb K) Yt₀) ^ dLast).coeff ((dLast : ℚ) * W)).natDegree := by
      rw [hHE_coeff]
      exact natDegree_add_pow_sub_pow_ge hdLast_ge2' hs_pos' hH_t0_deg
        (HahnSeries.leadingCoeff_ne_zero.mpr hE_t0_ne) hE_t0_deg
    have hR_t0_eq : R.eval₂ (emb K) Yt₀ =
        (F_L.eval₂ (emb K) Yt₀ - (H.eval₂ (emb K) Yt₀) ^ dLast) -
          ((H.eval₂ (emb K) Yt₀ + E.eval₂ (emb K) Yt₀) ^ dLast -
            (H.eval₂ (emb K) Yt₀) ^ dLast) := by
      have hGL_eq : G_L = H + E := by dsimp only [E]; ring
      have h1' : R.eval₂ (emb K) Yt₀ =
          F_L.eval₂ (emb K) Yt₀ - (G_L.eval₂ (emb K) Yt₀) ^ dLast := by
        simp [R, eval₂_pow]
      rw [h1', hGL_eq, Polynomial.eval₂_add]
      ring
    have hR_t0_ge : (((dLast : ℚ) * W : ℚ) : WithTop ℚ) ≤ (R.eval₂ (emb K) Yt₀).orderTop := by
      rw [hR_t0_eq]
      exact le_trans (le_min hFL_t0_ge hHE_ge) HahnSeries.min_orderTop_le_orderTop_sub
    have hR_t0_deg :
        ((R.eval₂ (emb K) Yt₀).coeff ((dLast : ℚ) * W)).natDegree < (dLast - 1) * s := by
      by_cases hc0 : (R.eval₂ (emb K) Yt₀).coeff ((dLast : ℚ) * W) = 0
      · rw [hc0, Polynomial.natDegree_zero]; exact Nat.mul_pos (by omega) hs_pos'
      · have hR_ne : R ≠ 0 := fun h0 ↦ hc0 (by simp [h0])
        obtain ⟨_, _, _, hlc⟩ := hahn_orderTop_eq_of_ge_and_coeff_ne hR_t0_ge hc0
        rw [← hlc]
        refine (eval₂_Z_deg_lt_of_polyIsSigmaInv hm0 hω hh hd0 hstep hM hmono hk_le hk_min
          ((dLast - 1) * s) R hR_inv hR_ne ?_).2
        rw [mul_assoc, hs_mul]
        exact hR_deg
    have hcontra_eq :
        ((H.eval₂ (emb K) Yt₀ + E.eval₂ (emb K) Yt₀) ^ dLast -
          (H.eval₂ (emb K) Yt₀) ^ dLast).coeff ((dLast : ℚ) * W) =
        (F_L.eval₂ (emb K) Yt₀ - (H.eval₂ (emb K) Yt₀) ^ dLast).coeff ((dLast : ℚ) * W) -
          (R.eval₂ (emb K) Yt₀).coeff ((dLast : ℚ) * W) := by
      rw [← HahnSeries.coeff_sub]
      congr 1
      rw [hR_t0_eq]; ring
    have hHE_deg_lt :
        (((H.eval₂ (emb K) Yt₀ + E.eval₂ (emb K) Yt₀) ^ dLast -
          (H.eval₂ (emb K) Yt₀) ^ dLast).coeff ((dLast : ℚ) * W)).natDegree < (dLast - 1) * s := by
      rw [hcontra_eq]
      exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hFL_t0_deg' hR_t0_deg)
    omega
  have hGL_Y0 : G_L.eval Y₀ ≠ 0 ∧ (G_L.eval Y₀).order = v := by
    have hGL_eq : G_L.eval Y₀ = H.eval Y₀ + E.eval Y₀ := by
      have : G_L = H + E := by dsimp only [E]; ring
      rw [this, eval_add]
    rcases hE_big with hE0 | hE_gt
    · rw [hGL_eq, hE0, eval_zero, add_zero]; exact hH_props.1
    · have hE_ne : E ≠ 0 := by
        intro h0
        rw [h0, eval₂_zero, HahnSeries.order_zero] at hE_gt
        have : (0 : ℚ) < (v : ℚ) := by exact_mod_cast hv_pos
        linarith
      have hhy_Y0 : ∀ r : Fin q, r.1 ≠ 0 →
          (emb K (Ylast - sigmaAut ω hω0 r Ylast)).orderTop <
          (emb K Y₀ - emb K Ylast).orderTop := by
        intro r hr
        have hndvd_q : ¬ ((q : ℤ) ∣ (r.1 : ℤ)) := fun h ↦
          not_le_of_gt r.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hr) (Int.ofNat_dvd.mp h))
        obtain ⟨i, hi_lt, hdvd_i, hndvd_i⟩ := exists_charIdx_of_not_dvd hm0 hd0 hndvd_q
        have hdiff := order_truncLt_sub_sigmaAut hm0 hω hd0 hstep hM hmono
          (show i < h1 from hi_lt) hdvd_i hndvd_i
        have hY0_sub := order_sub_truncLt (Y₀ := Y₀) (hM h1).1
        rw [← map_sub, emb_orderTop_of_ne_zero hdiff.1, hdiff.2.2.1,
          emb_orderTop_of_ne_zero hY0_sub.1, hY0_sub.2.2.1, WithTop.coe_lt_coe]
        exact_mod_cast hmono (show i < h1 from hi_lt)
      have hhy_YM : ∀ r : Fin q, r.1 ≠ 0 →
          (emb K (Ylast - sigmaAut ω hω0 r Ylast)).orderTop <
          ((emb K Ylast + HahnSeries.single (M h1 : ℚ) X) - emb K Ylast).orderTop := by
        intro r hr
        have hndvd_q : ¬ ((q : ℤ) ∣ (r.1 : ℤ)) := fun h ↦
          not_le_of_gt r.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hr) (Int.ofNat_dvd.mp h))
        obtain ⟨i, hi_lt, hdvd_i, hndvd_i⟩ := exists_charIdx_of_not_dvd hm0 hd0 hndvd_q
        have hdiff := order_truncLt_sub_sigmaAut hm0 hω hd0 hstep hM hmono
          (show i < h1 from hi_lt) hdvd_i hndvd_i
        rw [add_sub_cancel_left, emb_orderTop_of_ne_zero hdiff.1, hdiff.2.2.1,
          HahnSeries.orderTop_single Polynomial.X_ne_zero, WithTop.coe_lt_coe]
        exact_mod_cast hmono (show i < h1 from hi_lt)
      have hE_Y0 := eval₂_polyIsSigmaInv_of_lt_q hm0 hω hd0 hstep hM hmono h1
        hE_inv hE_ne hE_deg hhy_Y0
      have hE_YM := eval₂_polyIsSigmaInv_of_lt_q hm0 hω hd0 hstep hM hmono h1
        hE_inv hE_ne hE_deg hhy_YM
      have hE_Y0_eq : E.eval₂ (emb K) (emb K Y₀) = emb K (E.eval Y₀) :=
        (Polynomial.hom_eval₂ E (RingHom.id _) (emb K) Y₀).symm
      have hEY0_ne : E.eval Y₀ ≠ 0 := fun h0 ↦ hE_Y0.2.1 (by rw [hE_Y0_eq, h0, map_zero])
      have hEY0_ord_eq : ((E.eval Y₀).order : ℚ) =
          (E.eval₂ (emb K) (emb K Ylast + HahnSeries.single (M h1 : ℚ) X)).order := by
        have h1' : (emb K (E.eval Y₀)).orderTop =
            (E.eval₂ (emb K) (emb K Ylast + HahnSeries.single (M h1 : ℚ) X)).orderTop := by
          rw [← hE_Y0_eq, hE_Y0.2.2.1, ← hE_YM.2.2.1]
        rw [emb_orderTop_of_ne_zero hEY0_ne, HahnSeries.orderTop_of_ne_zero hE_YM.2.1,
          ← HahnSeries.order_of_ne hE_YM.2.1] at h1'
        exact WithTop.coe_injective h1'
      have hlt_ord : (H.eval Y₀).orderTop < (E.eval Y₀).orderTop := by
        rw [HahnSeries.orderTop_of_ne_zero hH_props.1.1, ← HahnSeries.order_of_ne hH_props.1.1,
          hH_props.1.2, HahnSeries.orderTop_of_ne_zero hEY0_ne, ← HahnSeries.order_of_ne hEY0_ne,
          WithTop.coe_lt_coe]
        have : (v : ℚ) < ((E.eval Y₀).order : ℚ) := by rwa [hEY0_ord_eq]
        exact_mod_cast this
      have hot : (G_L.eval Y₀).orderTop = (v : WithTop ℤ) := by
        rw [hGL_eq, HahnSeries.orderTop_add_eq_left hlt_ord,
          HahnSeries.orderTop_of_ne_zero hH_props.1.1, ← HahnSeries.order_of_ne hH_props.1.1,
          hH_props.1.2]
      exact ⟨fun h0 ↦ by
          rw [h0, HahnSeries.orderTop_zero] at hot; exact WithTop.coe_ne_top hot.symm,
        hahn_order_eq_of_orderTop_eq hot⟩
  have hcomp : (Polynomial.aeval t_u).toRingHom.comp (Polynomial.aeval x).toRingHom = ψ_L := by
    apply Polynomial.ringHom_ext
    · intro c; simp [ψ_L]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, ψ_L]
      exact hx_eq
  set g : Polynomial K := G.eval₂ (Polynomial.aeval x).toRingHom y
  have hg_eq : G_L.eval Y₀ = Polynomial.aeval t_u g := by
    dsimp only [G_L, Y₀, g]
    rw [Polynomial.eval_map, ← hcomp]
    exact (Polynomial.hom_eval₂ G
      (Polynomial.aeval x).toRingHom (Polynomial.aeval t_u).toRingHom y).symm
  have hg_ne : g ≠ 0 := fun h0 ↦ hGL_Y0.1 (by rw [hg_eq, h0, map_zero])
  have hg_ord : (G_L.eval Y₀).order = -(g.natDegree : ℤ) := by
    rw [hg_eq]
    exact hahn_order_eq_of_orderTop_eq (hord g hg_ne).1
  rw [hGL_Y0.2] at hg_ord
  have : (0 : ℤ) ≤ (g.natDegree : ℤ) := Int.natCast_nonneg _
  omega

/-- **Abhyankar–Moh–Suzuki Degree Divisibility Theorem**: over any characteristic-zero field `k`,
if `x, y ∈ k[T]` have positive degrees and `T ∈ k[x, y]`, then `deg x ∣ deg y` or
`deg y ∣ deg x`. -/
theorem _root_.Polynomial.natDegree_dvd_or_dvd_of_X_mem_adjoin
    {k : Type*} [Field k] [CharZero k] {x y : Polynomial k}
    (hx : 0 < x.natDegree) (hy : 0 < y.natDegree)
    (hX : Polynomial.X ∈ Algebra.adjoin k ({x, y} : Set (Polynomial k))) :
    x.natDegree ∣ y.natDegree ∨ y.natDegree ∣ x.natDegree := by
  by_contra hcontra
  push Not at hcontra
  rcases hcontra with ⟨hndvd1, hndvd2⟩
  have aux : ∀ (a b : Polynomial k), 0 < a.natDegree → a.natDegree < b.natDegree →
      ¬ (a.natDegree ∣ b.natDegree) →
      Polynomial.X ∈ Algebra.adjoin k ({a, b} : Set (Polynomial k)) → False := by
    intro a b ha hab hnd haX
    have ha1 : 1 < a.natDegree := by
      by_contra hle
      have : a.natDegree = 1 := by omega
      exact hnd (by rw [this]; exact one_dvd _)
    let K := AlgebraicClosure k
    let f : k →+* K := algebraMap k K
    let a' : Polynomial K := a.map f
    let b' : Polynomial K := b.map f
    have ha'_deg : a'.natDegree = a.natDegree :=
      Polynomial.natDegree_map_eq_of_injective f.injective a
    have hb'_deg : b'.natDegree = b.natDegree :=
      Polynomial.natDegree_map_eq_of_injective f.injective b
    have ha'_ne : a' ≠ 0 := by intro h0; rw [h0, natDegree_zero] at ha'_deg; omega
    have hlc_ne : a'.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha'_ne
    let a₁ : Polynomial K := C a'.leadingCoeff⁻¹ * a'
    have ha₁_mon : a₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ hlc_ne]
    have ha₁_deg : a₁.natDegree = a.natDegree := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne), ha'_deg]
    have hX_K : Polynomial.X ∈ Algebra.adjoin K ({a₁, b'} : Set (Polynomial K)) := by
      have hmap : ∀ p ∈ Algebra.adjoin k ({a, b} : Set (Polynomial k)),
          p.map f ∈ Algebra.adjoin K ({a₁, b'} : Set (Polynomial K)) := by
        intro p hp
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
        · intro q hq
          rcases hq with rfl | rfl
          · have ha_eq : a' = C a'.leadingCoeff * a₁ := by
              dsimp only [a₁]
              rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc_ne, C_1, one_mul]
            change a' ∈ Algebra.adjoin K ({a₁, b'} : Set (Polynomial K))
            rw [ha_eq]
            exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a'.leadingCoeff)
              (Algebra.subset_adjoin (Set.mem_insert a₁ _))
          · exact Algebra.subset_adjoin (Set.mem_insert_of_mem a₁ (Set.mem_singleton b'))
        · intro c
          rw [Polynomial.algebraMap_eq, Polynomial.map_C]
          exact Subalgebra.algebraMap_mem _ (f c)
        · intro p₁ p₂ _ _ ih₁ ih₂
          rw [Polynomial.map_add]; exact Subalgebra.add_mem _ ih₁ ih₂
        · intro p₁ p₂ _ _ ih₁ ih₂
          rw [Polynomial.map_mul]; exact Subalgebra.mul_mem _ ih₁ ih₂
      simpa using hmap Polynomial.X haX
    have hm_ne_k : (a₁.natDegree : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨ω, hω⟩ :=
      @HasEnoughRootsOfUnity.exists_isPrimitiveRoot K _ a₁.natDegree
        (@AlgebraicClosure.hasEnoughRootsOfUnity k _ a₁.natDegree ⟨hm_ne_k⟩)
    exact not_X_mem_adjoin_of_lt_not_dvd ha₁_mon (by omega) (by omega)
      (by rwa [ha₁_deg, hb'_deg]) hω hX_K
  rcases lt_trichotomy x.natDegree y.natDegree with hlt | heq | hgt
  · exact aux x y hx hlt hndvd1 hX
  · exact hndvd1 (by rw [heq])
  · exact aux y x hy hgt hndvd2 (by rwa [Set.pair_comm])

end AbhyankarMohSuzuki

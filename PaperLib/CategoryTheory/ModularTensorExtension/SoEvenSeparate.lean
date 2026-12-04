/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenExterior
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.Polynomial.Roots

/-!
# Central-Character Separation up to the Affine Wall

Proves `eq_of_fundExt_and_spin_central_eq`: at $t = 1 / m$ ($m = k + 2r - 2$, $r \ge 4$, $k \ge 1$),
any two dominant weights $\mu, \nu$ satisfying $\mu_0 + \mu_1 \le 2k + 2$ and
$\nu_0 + \nu_1 \le 2k + 2$ whose central characters agree on all fundamental exterior weights
$\omega_d$ ($0 \le d < r$), $\omega_r^\pm$, and the two half-spin representations $S_+$ and $S_-$
must be equal ($\mu = \nu$).
-/

@[expose] public section

namespace CategoryTheory

open scoped BigOperators MonoidalCategory
open MonoidalCategory BraidedCategory Limits

/-! ### Section 4: Central-Character Separation up to the Affine Wall $\mu_0 + \mu_1 \le 2k + 2$ -/

/-- Dominant `SoEvenWt` coordinates are monotonically ordered in absolute value and nonnegative
outside the last entry. -/
lemma dominant_coords_ordered {r : ℕ} (hr : 4 ≤ r) {w : SoEvenWt r}
    (hw : soEvenDominant r w) :
    (∀ a b : Fin r, a < b → |w.1 b| ≤ w.1 a) ∧
      ∀ a : Fin r, a.1 < r - 1 → 0 ≤ w.1 a := by
  have hpick : ∀ j : Fin r, (∑ a : Fin r, if a.1 = j.1 then w.1 a * 2 else 0) = w.1 j * 2 := by
    intro j
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; have hne : b.1 ≠ j.1 := fun h ↦ hb (Fin.ext h); simp [hne]
    · simp
  have hstep : ∀ i : Fin r, (hi : i.1 + 1 < r) → w.1 ⟨i.1 + 1, hi⟩ ≤ w.1 i := by
    intro i hi
    have h4 := soEvenInner4_simpleRoot (by omega : 2 ≤ r) w i
    have hnn := hw i
    have hsum : soEvenInner4 w.1 (soEvenSimpleRoot r i).1 =
        2 * (w.1 i - w.1 ⟨i.1 + 1, hi⟩) := by
      change ∑ a : Fin r, w.1 a * (soEvenSimpleRoot r i).1 a = _
      have hvec : ∀ a : Fin r, (soEvenSimpleRoot r i).1 a =
          (if a.1 = i.1 then 2 else 0) - (if a.1 = i.1 + 1 then 2 else 0) := fun a ↦ by
        change (if i.1 + 1 < r then _ else _) = _; simp only [hi, ↓reduceIte]
      simp_rw [hvec, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
      rw [hpick i, hpick ⟨i.1 + 1, hi⟩]; ring
    omega
  have hlast : -w.1 ⟨r - 1, by omega⟩ ≤ w.1 ⟨r - 2, by omega⟩ := by
    have h4 := soEvenInner4_simpleRoot (by omega : 2 ≤ r) w ⟨r - 1, by omega⟩
    have hnn := hw ⟨r - 1, by omega⟩
    have hni : ¬ ((r - 1) + 1 < r) := by omega
    have hsum : soEvenInner4 w.1 (soEvenSimpleRoot r ⟨r - 1, by omega⟩).1 =
        2 * (w.1 ⟨r - 2, by omega⟩ + w.1 ⟨r - 1, by omega⟩) := by
      change ∑ a : Fin r, w.1 a * (soEvenSimpleRoot r ⟨r - 1, by omega⟩).1 a = _
      have hvec : ∀ a : Fin r, (soEvenSimpleRoot r ⟨r - 1, by omega⟩).1 a =
          (if a.1 = r - 2 then 2 else 0) + (if a.1 = r - 1 then 2 else 0) := fun a ↦ by
        change (if (r - 1) + 1 < r then _ else _) = _; simp only [hni, ↓reduceIte]
      simp_rw [hvec, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
      rw [hpick ⟨r - 2, by omega⟩, hpick ⟨r - 1, by omega⟩]; ring
    omega
  have hanti : ∀ a b : Fin r, a ≤ b → w.1 b ≤ w.1 a := by
    intro a b hab
    suffices h : ∀ d : ℕ, ∀ i : Fin r, (hi : i.1 + d < r) → w.1 ⟨i.1 + d, hi⟩ ≤ w.1 i by
      have hd : a.1 + (b.1 - a.1) < r := by have := b.2; have : a.1 ≤ b.1 := hab; omega
      have hbeq : b = ⟨a.1 + (b.1 - a.1), hd⟩ :=
        Fin.ext (by dsimp only; have : a.1 ≤ b.1 := hab; omega)
      rw [hbeq]; exact h (b.1 - a.1) a hd
    intro d
    induction d with
    | zero => intro i hi; exact le_of_eq (congrArg w.1 (Fin.ext (by simp)))
    | succ d ih =>
      intro i hi
      have hi1 : i.1 + d < r := by omega
      have h1 := hstep ⟨i.1 + d, hi1⟩ (by dsimp; omega)
      have h2 := ih i hi1
      exact le_trans h1 h2
  have hnn : ∀ a : Fin r, a.1 < r - 1 → 0 ≤ w.1 a := by
    intro a ha
    have h1 := hanti a ⟨r - 2, by omega⟩ (show a.1 ≤ r - 2 by omega)
    have h2 := hstep ⟨r - 2, by omega⟩ (by dsimp; omega)
    have h3 : w.1 ⟨r - 1, by omega⟩ ≤ w.1 ⟨r - 2, by omega⟩ := by
      have heq : (⟨r - 2 + 1, by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [heq] at h2
    omega
  refine ⟨fun a b hab ↦ ?_, hnn⟩
  by_cases hb : b.1 < r - 1
  · rw [abs_of_nonneg (hnn b hb)]
    exact hanti a b (le_of_lt hab)
  · have hbeq : b = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp only; have := b.2; omega)
    rw [hbeq]
    have ha_le : a ≤ ⟨r - 2, by omega⟩ := by change a.1 ≤ r - 2; have := b.2; omega
    have h1 := hanti a ⟨r - 2, by omega⟩ ha_le
    have h2 := hanti ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩ (by change r - 2 ≤ r - 1; omega)
    rw [abs_le]; omega

private lemma sorted_eq_of_multiset_eq {r : ℕ} (f g : Fin r → ℝ)
    (hf : Antitone f) (hg : Antitone g)
    (hm : (Finset.univ.val.map f) = (Finset.univ.val.map g)) : f = g := by
  have hle : ∀ (u v : Fin r → ℝ), Antitone u → Antitone v →
      (Finset.univ.val.map u) = (Finset.univ.val.map v) → ∀ i : Fin r, u i ≤ v i := by
    intro u v hu hv heq i
    by_contra hlt
    push Not at hlt
    have hcount_u : i.1 + 1 ≤ (Finset.univ.filter fun j : Fin r ↦ v i < u j).card := by
      have hsub : (Finset.univ.filter fun j : Fin r ↦ j ≤ i) ⊆
          Finset.univ.filter fun j : Fin r ↦ v i < u j := fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact lt_of_lt_of_le hlt (hu hj)
      have hcard : (Finset.univ.filter fun j : Fin r ↦ j ≤ i).card = i.1 + 1 := by
        have hbij : (Finset.univ.filter fun j : Fin r ↦ j ≤ i).card =
            (Finset.range (i.1 + 1)).card := by
          refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro n hn
            have hn' : n < i.1 + 1 := Finset.mem_range.mp hn
            exact ⟨⟨n, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, show n ≤ i.1 by omega⟩, rfl⟩
        rw [hbij, Finset.card_range]
      rw [← hcard]
      exact Finset.card_le_card hsub
    have hcount_v : (Finset.univ.filter fun j : Fin r ↦ v i < v j).card ≤ i.1 := by
      have hsub : (Finset.univ.filter fun j : Fin r ↦ v i < v j) ⊆
          Finset.univ.filter fun j : Fin r ↦ j < i := fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hge
        exact not_lt.mpr (hv (not_lt.mp hge)) hj
      have hcard : (Finset.univ.filter fun j : Fin r ↦ j < i).card = i.1 := by
        have hbij : (Finset.univ.filter fun j : Fin r ↦ j < i).card = (Finset.range i.1).card := by
          refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_range.mpr hj
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro n hn
            have hn' : n < i.1 := Finset.mem_range.mp hn
            exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
        rw [hbij, Finset.card_range]
      rw [← hcard]
      exact Finset.card_le_card hsub
    have hcard_eq : (Finset.univ.filter fun j : Fin r ↦ v i < u j).card =
        (Finset.univ.filter fun j : Fin r ↦ v i < v j).card := by
      have h1 : (Finset.univ.filter fun j : Fin r ↦ v i < u j).card =
          (Multiset.filter (fun x : ℝ ↦ v i < x) (Finset.univ.val.map u)).card := by
        rw [Multiset.filter_map, Multiset.card_map]; rfl
      have h2 : (Finset.univ.filter fun j : Fin r ↦ v i < v j).card =
          (Multiset.filter (fun x : ℝ ↦ v i < x) (Finset.univ.val.map v)).card := by
        rw [Multiset.filter_map, Multiset.card_map]; rfl
      rw [h1, h2, heq]
    omega
  funext i
  exact le_antisymm (hle f g hf hg hm i) (hle g f hg hf hm.symm i)

private lemma multiset_eq_of_prod_cos_eq {r : ℕ} (a b : Fin r → ℝ)
    (heq : ∀ φ : ℝ,
      ∏ i : Fin r, (2 * Real.cos φ - 2 * a i) = ∏ i : Fin r, (2 * Real.cos φ - 2 * b i)) :
    Finset.univ.val.map a = Finset.univ.val.map b := by
  let pa : Polynomial ℝ := ∏ i : Fin r, (Polynomial.X - Polynomial.C (a i))
  let pb : Polynomial ℝ := ∏ i : Fin r, (Polynomial.X - Polynomial.C (b i))
  have hpeval : ∀ t ∈ Set.Icc (-1 : ℝ) 1, pa.eval t = pb.eval t := by
    intro t ht
    have hφ := heq (Real.arccos t)
    rw [Real.cos_arccos ht.1 ht.2] at hφ
    have hfac : ∀ c : Fin r → ℝ,
        ∏ i : Fin r, (2 * t - 2 * c i) = (2 : ℝ) ^ r * ∏ i : Fin r, (t - c i) := fun c ↦ by
      have hpow : (2 : ℝ) ^ r = ∏ _ : Fin r, (2 : ℝ) := by simp
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ by ring
    rw [hfac a, hfac b] at hφ
    have hprod := mul_left_cancel₀ (pow_ne_zero r (two_ne_zero : (2 : ℝ) ≠ 0)) hφ
    simpa only [pa, pb, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] using hprod
  have hp_eq : pa = pb := by
    by_contra hne
    have hsub_ne : pa - pb ≠ 0 := sub_ne_zero.mpr hne
    let N : ℕ := (pa - pb).natDegree + 1
    let pts : Finset ℝ := (Finset.range N).image fun j : ℕ ↦ (j : ℝ) / (N : ℝ)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hcard_pts : pts.card = N := by
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by
        have h' : (j₁ : ℝ) = (j₂ : ℝ) := by
          have := congrArg (· * (N : ℝ)) h
          rwa [div_mul_cancel₀ _ hN_pos.ne', div_mul_cancel₀ _ hN_pos.ne'] at this
        exact_mod_cast h'), Finset.card_range]
    have hsub_roots : pts.val ≤ (pa - pb).roots := by
      rw [Multiset.le_iff_subset pts.nodup]
      intro t ht
      have ht' : t ∈ pts := ht
      rcases Finset.mem_image.mp ht' with ⟨j, hj, rfl⟩
      have hjN : j < N := Finset.mem_range.mp hj
      have ht_mem : (j : ℝ) / (N : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
        refine ⟨by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) j) (le_of_lt hN_pos)], ?_⟩
        rw [div_le_one hN_pos]
        exact_mod_cast le_of_lt hjN
      rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot, Polynomial.eval_sub,
        hpeval _ ht_mem, sub_self]
    have hle := Multiset.card_le_card hsub_roots
    have hdeg := Polynomial.card_roots' (pa - pb)
    have hpts_card : pts.val.card = N := hcard_pts
    omega
  have hroots : pa.roots = pb.roots := congrArg Polynomial.roots hp_eq
  have hroots_prod : ∀ c : Fin r → ℝ,
      (∏ i : Fin r, (Polynomial.X - Polynomial.C (c i))).roots = Finset.univ.val.map c := by
    intro c
    have hprod_ne : (∏ i : Fin r, (Polynomial.X - Polynomial.C (c i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (c i)
    rw [Polynomial.roots_prod _ _ hprod_ne]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  simpa only [pa, pb, hroots_prod] using hroots

/-- **Central-Character Separation up to the Affine Wall**: if two dominant weights $\mu, \nu$
with $\mu_0 + \mu_1 \le 2k + 2$ and $\nu_0 + \nu_1 \le 2k + 2$ have identical fundamental exterior
and spin central characters at $t = 1 / (k + 2r - 2)$, then $\mu = \nu$. -/
theorem eq_of_fundExt_and_spin_central_eq {r k : ℕ} (hr : 4 ≤ r)
    {μ ν : SoEvenWt r} (hμ : soEvenDominant r μ) (hν : soEvenDominant r ν)
    (hμ_bd : μ.1 ⟨0, by omega⟩ + μ.1 ⟨1, by omega⟩ ≤ 2 * (k : ℤ) + 2)
    (hν_bd : ν.1 ⟨0, by omega⟩ + ν.1 ⟨1, by omega⟩ ≤ 2 * (k : ℤ) + 2)
    (SD : Fin r → Finset (SoEvenWt r))
    (hSD : ∀ (d : Fin r) (u : SoEvenWt r),
      classicalChar r hr (fundExtWt r d.1) (fundExtWt_dominant (by omega) d.2) u ≠ 0 → u ∈ SD d)
    (SP SN : Finset (SoEvenWt r))
    (hSP : ∀ u, classicalChar r hr (fundExtWtPos r) (fundExtWtPos_dominant (by omega)) u ≠ 0 →
      u ∈ SP)
    (hSN : ∀ u, classicalChar r hr (fundExtWtNeg r) (fundExtWtNeg_dominant (by omega)) u ≠ 0 →
      u ∈ SN)
    (heq_d : ∀ d : Fin r,
      ∑ u ∈ SD d, (classicalChar r hr (fundExtWt r d.1) (fundExtWt_dominant (by omega) d.2) u : ℂ) *
          qZeta (1 / (soEvenModulus r k : ℝ)) ^ soEvenInner4 u.1 (2 • μ + soEvenFourRho r).1 =
        ∑ u ∈ SD d,
          (classicalChar r hr (fundExtWt r d.1) (fundExtWt_dominant (by omega) d.2) u : ℂ) *
            qZeta (1 / (soEvenModulus r k : ℝ)) ^ soEvenInner4 u.1 (2 • ν + soEvenFourRho r).1)
    (heq_pos :
      ∑ u ∈ SP, (classicalChar r hr (fundExtWtPos r) (fundExtWtPos_dominant (by omega)) u : ℂ) *
          qZeta (1 / (soEvenModulus r k : ℝ)) ^ soEvenInner4 u.1 (2 • μ + soEvenFourRho r).1 =
        ∑ u ∈ SP, (classicalChar r hr (fundExtWtPos r) (fundExtWtPos_dominant (by omega)) u : ℂ) *
          qZeta (1 / (soEvenModulus r k : ℝ)) ^ soEvenInner4 u.1 (2 • ν + soEvenFourRho r).1)
    (heq_neg :
      ∑ u ∈ SN, (classicalChar r hr (fundExtWtNeg r) (fundExtWtNeg_dominant (by omega)) u : ℂ) *
          qZeta (1 / (soEvenModulus r k : ℝ)) ^ soEvenInner4 u.1 (2 • μ + soEvenFourRho r).1 =
        ∑ u ∈ SN, (classicalChar r hr (fundExtWtNeg r) (fundExtWtNeg_dominant (by omega)) u : ℂ) *
          qZeta (1 / (soEvenModulus r k : ℝ)) ^ soEvenInner4 u.1 (2 • ν + soEvenFourRho r).1)
    (heq_sp : centralChar r (spinPosRep r (by omega)) μ (1 / (soEvenModulus r k : ℝ)) =
      centralChar r (spinPosRep r (by omega)) ν (1 / (soEvenModulus r k : ℝ)))
    (heq_sn : centralChar r (spinNegRep r (by omega)) μ (1 / (soEvenModulus r k : ℝ)) =
      centralChar r (spinNegRep r (by omega)) ν (1 / (soEvenModulus r k : ℝ))) :
    μ = ν := by
  let m : ℕ := soEvenModulus r k
  have hm_pos : 0 < m := soEvenModulus_pos hr
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_def : (m : ℤ) = (k : ℤ) + 2 * (r : ℤ) - 2 := by
    dsimp only [m]; rw [soEvenModulus_def]; omega
  let x : Fin r → ℤ := (μ + soEvenTwoRho r).1
  let y : Fin r → ℤ := (ν + soEvenTwoRho r).1
  let θx : Fin r → ℝ := fun a ↦ Real.pi * (x a : ℝ) / (m : ℝ)
  let θy : Fin r → ℝ := fun a ↦ Real.pi * (y a : ℝ) / (m : ℝ)
  have hexp_eq : ∀ (w u : SoEvenWt r),
      qZeta (1 / (m : ℝ)) ^ soEvenInner4 u.1 (2 • w + soEvenFourRho r).1 =
        Complex.exp (∑ b : Fin r, (u.1 b : ℂ) *
          (Complex.I * ((Real.pi * ((w + soEvenTwoRho r).1 b : ℝ) / (m : ℝ) : ℝ) : ℂ) / 2)) := by
    intro w u
    rw [qZeta_zpow_inner4_two_add_fourRho]
    congr 1
    have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_natCast, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ ↦ by field_simp [hm_c]
  have hpoly : ∀ φ : ℝ,
      ∏ a : Fin r, (2 * Real.cos φ - 2 * Real.cos (θx a)) =
        ∏ a : Fin r, (2 * Real.cos φ - 2 * Real.cos (θy a)) := by
    intro φ
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_prod]
    rw [fundExt_cos_poly_eq hr SD hSD SP SN hSP hSN θx φ,
      fundExt_cos_poly_eq hr SD hSD SP SN hSP hSN θy φ]
    dsimp only [θx, θy, x, y]
    simp_rw [← hexp_eq μ, ← hexp_eq ν]
    rw [heq_pos, heq_neg]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ by rw [heq_d d]
  have hmset := multiset_eq_of_prod_cos_eq (fun a ↦ Real.cos (θx a)) (fun a ↦ Real.cos (θy a)) hpoly
  have hbounds : ∀ (w : SoEvenWt r), soEvenDominant r w →
      w.1 ⟨0, by omega⟩ + w.1 ⟨1, by omega⟩ ≤ 2 * (k : ℤ) + 2 →
      let z := (w + soEvenTwoRho r).1
      (∀ a b : Fin r, a < b → |z b| < z a) ∧
      (∀ a : Fin r, a.1 < r - 1 → 2 ≤ z a) ∧
      (z ⟨0, by omega⟩ + z ⟨1, by omega⟩ ≤ 2 * (m : ℤ)) ∧
      (0 < z ⟨0, by omega⟩ ∧ z ⟨0, by omega⟩ < 2 * (m : ℤ)) ∧
      (∀ a : Fin r, 1 ≤ a.1 → |z a| < (m : ℤ)) := by
    intro w hw hbd z
    obtain ⟨hord, hnn⟩ := dominant_coords_ordered hr hw
    have hstrict : ∀ a b : Fin r, a < b → |z b| < z a := fun a b hab ↦ by
      have ha_lt : a.1 < r - 1 := by have := b.2; have : a.1 < b.1 := hab; omega
      have h1 := hord a b hab
      have h2 := hnn a ha_lt
      have hza : z a = w.1 a + 2 * ((r : ℤ) - 1 - (a.1 : ℤ)) := by
        simp only [z, AddSubgroup.coe_add, Pi.add_apply, soEvenTwoRho_val]
      have hzb : z b = w.1 b + 2 * ((r : ℤ) - 1 - (b.1 : ℤ)) := by
        simp only [z, AddSubgroup.coe_add, Pi.add_apply, soEvenTwoRho_val]
      have hab_val : a.1 < b.1 := hab
      have hb_lt : b.1 < r := b.2
      rw [hza, hzb]
      rcases abs_le.mp h1 with ⟨hlo, hhi⟩
      rw [abs_lt]; omega
    have hge2 : ∀ a : Fin r, a.1 < r - 1 → 2 ≤ z a := fun a ha ↦ by
      have hnn_a := hnn a ha
      have hza : z a = w.1 a + 2 * ((r : ℤ) - 1 - (a.1 : ℤ)) := by
        simp only [z, AddSubgroup.coe_add, Pi.add_apply, soEvenTwoRho_val]
      omega
    have hsum2m : z ⟨0, by omega⟩ + z ⟨1, by omega⟩ ≤ 2 * (m : ℤ) := by
      have h0 : z ⟨0, by omega⟩ = w.1 ⟨0, by omega⟩ + 2 * ((r : ℤ) - 1) := by
        simp only [z, AddSubgroup.coe_add, Pi.add_apply, soEvenTwoRho_val]; ring
      have h1 : z ⟨1, by omega⟩ = w.1 ⟨1, by omega⟩ + 2 * ((r : ℤ) - 2) := by
        simp only [z, AddSubgroup.coe_add, Pi.add_apply, soEvenTwoRho_val]; ring
      omega
    have hz1_pos : 2 ≤ z ⟨1, by omega⟩ := hge2 ⟨1, by omega⟩ (by dsimp; omega)
    have hz0_pos : 0 < z ⟨0, by omega⟩ := by
      have := hge2 ⟨0, by omega⟩ (by dsimp; omega); omega
    have hz0_lt : z ⟨0, by omega⟩ < 2 * (m : ℤ) := by omega
    have hrest : ∀ a : Fin r, 1 ≤ a.1 → |z a| < (m : ℤ) := fun a ha ↦ by
      have hle1 : |z a| ≤ z ⟨1, by omega⟩ := by
        by_cases ha1 : a.1 = 1
        · have heq : a = ⟨1, by omega⟩ := Fin.ext ha1
          rw [heq, abs_of_nonneg (by omega)]
        · exact le_of_lt (hstrict ⟨1, by omega⟩ a (by change 1 < a.1; omega))
      have hlt0 : |z a| < z ⟨0, by omega⟩ := hstrict ⟨0, by omega⟩ a (by change 0 < a.1; omega)
      omega
    exact ⟨hstrict, hge2, hsum2m, ⟨hz0_pos, hz0_lt⟩, hrest⟩
  obtain ⟨hx_str, hx_ge2, hx_sum, ⟨hx0_pos, hx0_lt⟩, hx_rest⟩ := hbounds μ hμ hμ_bd
  obtain ⟨hy_str, hy_ge2, hy_sum, ⟨hy0_pos, hy0_lt⟩, hy_rest⟩ := hbounds ν hν hν_bd
  let fold : ℤ → ℤ := fun z ↦ min |z| (2 * (m : ℤ) - |z|)
  have hfold_cos : ∀ z : ℤ,
      Real.cos (Real.pi * (z : ℝ) / (m : ℝ)) =
        Real.cos (Real.pi * (fold z : ℝ) / (m : ℝ)) := fun z ↦ by
    dsimp only [fold]
    by_cases hle : |z| ≤ 2 * (m : ℤ) - |z|
    · rw [min_eq_left hle]
      rcases le_or_gt 0 z with hz | hz
      · rw [abs_of_nonneg hz]
      · rw [abs_of_neg hz, Int.cast_neg]
        have : Real.pi * -(z : ℝ) / (m : ℝ) = -(Real.pi * (z : ℝ) / (m : ℝ)) := by ring
        rw [this, Real.cos_neg]
    · rw [min_eq_right (le_of_not_ge hle)]
      have h2pi : Real.pi * ((2 * (m : ℤ) - |z| : ℤ) : ℝ) / (m : ℝ) =
          2 * Real.pi - Real.pi * ((|z| : ℤ) : ℝ) / (m : ℝ) := by
        push_cast; field_simp [hm_rpos.ne']
      rw [h2pi, Real.cos_two_pi_sub]
      rcases le_or_gt 0 z with hz | hz
      · rw [abs_of_nonneg hz]
      · rw [abs_of_neg hz, Int.cast_neg]
        have : Real.pi * -(z : ℝ) / (m : ℝ) = -(Real.pi * (z : ℝ) / (m : ℝ)) := by ring
        rw [this, Real.cos_neg]
  have hfold_mem : ∀ z : ℤ, |z| ≤ 2 * (m : ℤ) →
      Real.pi * (fold z : ℝ) / (m : ℝ) ∈ Set.Icc 0 Real.pi := fun z hz ↦ by
    have hnn : 0 ≤ fold z := le_min (abs_nonneg z) (by omega)
    have hle : fold z ≤ (m : ℤ) := by
      dsimp only [fold]; rcases le_total |z| (m : ℤ) with h | h
      · exact le_trans (min_le_left _ _) h
      · exact le_trans (min_le_right _ _) (by omega)
    have hnn_r : (0 : ℝ) ≤ (fold z : ℝ) := by exact_mod_cast hnn
    have hle_r : (fold z : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hm_rpos]
    nlinarith [Real.pi_pos]
  have hanti_cos : ∀ (z : Fin r → ℤ),
      (∀ a b : Fin r, a < b → |z b| < z a) →
      (z ⟨0, by omega⟩ + z ⟨1, by omega⟩ ≤ 2 * (m : ℤ)) →
      (0 < z ⟨0, by omega⟩ ∧ z ⟨0, by omega⟩ < 2 * (m : ℤ)) →
      (∀ a : Fin r, 1 ≤ a.1 → |z a| < (m : ℤ)) →
      Antitone (fun a : Fin r ↦ -Real.cos (Real.pi * (z a : ℝ) / (m : ℝ))) := by
    intro z hstr hsum ⟨hz0p, hz0l⟩ hrest a b hab
    simp only [neg_le_neg_iff]
    rw [hfold_cos (z a), hfold_cos (z b)]
    have hfa_mem := hfold_mem (z a) (by
      by_cases ha0 : a.1 = 0
      · have : a = ⟨0, by omega⟩ := Fin.ext ha0; rw [this, abs_of_pos hz0p]; omega
      · have := hrest a (by omega); omega)
    have hfb_mem := hfold_mem (z b) (by
      by_cases hb0 : b.1 = 0
      · have : b = ⟨0, by omega⟩ := Fin.ext hb0; rw [this, abs_of_pos hz0p]; omega
      · have := hrest b (by omega); omega)
    refine Real.strictAntiOn_cos.antitoneOn hfb_mem hfa_mem ?_
    have hle_int : fold (z b) ≤ fold (z a) := by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have hb_ge1 : 1 ≤ b.1 := by have : a.1 < b.1 := hlt; omega
        have hfb_eq : fold (z b) = |z b| := min_eq_left (by have := hrest b hb_ge1; omega)
        rw [hfb_eq]
        by_cases ha0 : a.1 = 0
        · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
          rw [ha_eq]
          have h1 : |z b| ≤ |z ⟨0, by omega⟩| := by
            rw [abs_of_pos hz0p]
            exact le_of_lt (hstr ⟨0, by omega⟩ b (by change 0 < b.1; omega))
          have h2 : |z b| ≤ 2 * (m : ℤ) - |z ⟨0, by omega⟩| := by
            rw [abs_of_pos hz0p]
            have hble : |z b| ≤ z ⟨1, by omega⟩ := by
              by_cases hb1 : b.1 = 1
              · have : b = ⟨1, by omega⟩ := Fin.ext hb1
                rw [this, abs_of_nonneg (by
                  have := hstr ⟨1, by omega⟩ ⟨2, by omega⟩ (by change 1 < 2; omega)
                  have := abs_nonneg (z ⟨2, by omega⟩); omega)]
              · exact le_of_lt (hstr ⟨1, by omega⟩ b (by change 1 < b.1; omega))
            omega
          exact le_min h1 h2
        · have hfa_eq : fold (z a) = |z a| := min_eq_left (by have := hrest a (by omega); omega)
          rw [hfa_eq]
          exact le_trans (le_of_lt (hstr a b hlt)) (le_abs_self _)
    have hle_r : (fold (z b) : ℝ) ≤ (fold (z a) : ℝ) := by exact_mod_cast hle_int
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle_r Real.pi_pos.le) hm_rpos.le
  have hneg_mset : Finset.univ.val.map (fun a : Fin r ↦ -Real.cos (θx a)) =
      Finset.univ.val.map (fun a : Fin r ↦ -Real.cos (θy a)) := by
    have h1 := congrArg (Multiset.map Neg.neg) hmset
    simpa only [Multiset.map_map, Function.comp_def] using h1
  have hcos_eq : ∀ a : Fin r, Real.cos (θx a) = Real.cos (θy a) := by
    have hfun := sorted_eq_of_multiset_eq
      (fun a : Fin r ↦ -Real.cos (θx a)) (fun a : Fin r ↦ -Real.cos (θy a))
      (hanti_cos x hx_str hx_sum ⟨hx0_pos, hx0_lt⟩ hx_rest)
      (hanti_cos y hy_str hy_sum ⟨hy0_pos, hy0_lt⟩ hy_rest) hneg_mset
    intro a
    exact neg_inj.mp (congrFun hfun a)
  have hfold_eq : ∀ a : Fin r, fold (x a) = fold (y a) := by
    intro a
    have hc := hcos_eq a
    dsimp only [θx, θy] at hc
    rw [hfold_cos (x a), hfold_cos (y a)] at hc
    have hxa : |x a| ≤ 2 * (m : ℤ) := by
      by_cases ha0 : a.1 = 0
      · have : a = ⟨0, by omega⟩ := Fin.ext ha0
        rw [this, abs_of_pos hx0_pos]; exact le_of_lt hx0_lt
      · have h1 : |x a| < (m : ℤ) := hx_rest a (by omega); omega
    have hya : |y a| ≤ 2 * (m : ℤ) := by
      by_cases ha0 : a.1 = 0
      · have : a = ⟨0, by omega⟩ := Fin.ext ha0
        rw [this, abs_of_pos hy0_pos]; exact le_of_lt hy0_lt
      · have h1 : |y a| < (m : ℤ) := hy_rest a (by omega); omega
    have hinj := Real.strictAntiOn_cos.injOn (hfold_mem (x a) hxa) (hfold_mem (y a) hya) hc
    have hreal : (fold (x a) : ℝ) = (fold (y a) : ℝ) := by
      have h1 := congrArg (· * (m : ℝ)) hinj
      rw [div_mul_cancel₀ _ hm_rpos.ne', div_mul_cancel₀ _ hm_rpos.ne'] at h1
      exact mul_left_cancel₀ Real.pi_pos.ne' h1
    exact_mod_cast hreal
  have habs_ge1 : ∀ a : Fin r, 1 ≤ a.1 → |x a| = |y a| := fun a ha ↦ by
    have hf := hfold_eq a
    have hx1 : fold (x a) = |x a| :=
      min_eq_left (by have h1 : |x a| < (m : ℤ) := hx_rest a ha; omega)
    have hy1 : fold (y a) = |y a| :=
      min_eq_left (by have h1 : |y a| < (m : ℤ) := hy_rest a ha; omega)
    omega
  have hx0_eq : x ⟨0, by omega⟩ = y ⟨0, by omega⟩ := by
    have hf0 := hfold_eq ⟨0, by omega⟩
    dsimp only [fold] at hf0
    rw [abs_of_pos hx0_pos, abs_of_pos hy0_pos] at hf0
    have hcases : x ⟨0, by omega⟩ = y ⟨0, by omega⟩ ∨
        x ⟨0, by omega⟩ + y ⟨0, by omega⟩ = 2 * (m : ℤ) := by
      rcases le_total (x ⟨0, by omega⟩) (2 * (m : ℤ) - x ⟨0, by omega⟩) with h1 | h1 <;>
        rcases le_total (y ⟨0, by omega⟩) (2 * (m : ℤ) - y ⟨0, by omega⟩) with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2] at hf0; left; exact hf0
      · rw [min_eq_left h1, min_eq_right h2] at hf0; right; omega
      · rw [min_eq_right h1, min_eq_left h2] at hf0; right; omega
      · rw [min_eq_right h1, min_eq_right h2] at hf0; left; omega
    rcases hcases with hEq | hSum
    · exact hEq
    · by_contra hne
      have hadd_eq :
          centralChar r (spinPosRep r (by omega)) μ (1 / (m : ℝ)) +
            centralChar r (spinNegRep r (by omega)) μ (1 / (m : ℝ)) =
          centralChar r (spinPosRep r (by omega)) ν (1 / (m : ℝ)) +
            centralChar r (spinNegRep r (by omega)) ν (1 / (m : ℝ)) := by
        rw [heq_sp, heq_sn]
      rw [centralChar_spinPos_add_spinNeg, centralChar_spinPos_add_spinNeg] at hadd_eq
      have hreal_prod :
          ∏ a : Fin r, (2 * Real.cos (Real.pi * (1 / (m : ℝ)) * (x a : ℝ) / 2)) =
            ∏ a : Fin r, (2 * Real.cos (Real.pi * (1 / (m : ℝ)) * (y a : ℝ) / 2)) := by
        apply Complex.ofReal_injective
        simpa only [Complex.ofReal_prod] using hadd_eq
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin r)),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin r))] at hreal_prod
      have hrest_eq :
          (∏ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin r),
              2 * Real.cos (Real.pi * (1 / (m : ℝ)) * (x a : ℝ) / 2)) =
            ∏ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin r),
              2 * Real.cos (Real.pi * (1 / (m : ℝ)) * (y a : ℝ) / 2) := by
        refine Finset.prod_congr rfl fun a ha ↦ ?_
        have ha1 : 1 ≤ a.1 := by
          have hne0 := (Finset.mem_erase.mp ha).1
          have : a.1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
          omega
        have hab := habs_ge1 a ha1
        rcases abs_eq_abs.mp hab with hpos | hneg
        · rw [hpos]
        · rw [hneg, Int.cast_neg]
          have : Real.pi * (1 / (m : ℝ)) * -(y a : ℝ) / 2 =
              -(Real.pi * (1 / (m : ℝ)) * (y a : ℝ) / 2) := by ring
          rw [this, Real.cos_neg]
      have hrest_pos :
          0 < ∏ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin r),
            2 * Real.cos (Real.pi * (1 / (m : ℝ)) * (y a : ℝ) / 2) := by
        refine Finset.prod_pos fun a ha ↦ mul_pos two_pos ?_
        have ha1 : 1 ≤ a.1 := by
          have hne0 := (Finset.mem_erase.mp ha).1
          have : a.1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
          omega
        have hlt := hy_rest a ha1
        have hlt_r : |(y a : ℝ)| < (m : ℝ) := by exact_mod_cast hlt
        have hang : |Real.pi * (1 / (m : ℝ)) * (y a : ℝ) / 2| < Real.pi / 2 := by
          rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
            abs_of_pos (one_div_pos.mpr hm_rpos), abs_of_pos (two_pos : (0 : ℝ) < 2)]
          have : (1 / (m : ℝ)) * |(y a : ℝ)| < 1 := by
            rw [one_div_mul_eq_div, div_lt_one hm_rpos]; exact hlt_r
          nlinarith [Real.pi_pos]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hang).1],
          by linarith [(abs_lt.mp hang).2]⟩
      rw [hrest_eq] at hreal_prod
      have h0_cos := mul_right_cancel₀ hrest_pos.ne' hreal_prod
      have h0_cos' := mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) h0_cos
      have hy0_ang : Real.pi * (1 / (m : ℝ)) * (y ⟨0, by omega⟩ : ℝ) / 2 =
          Real.pi - Real.pi * (1 / (m : ℝ)) * (x ⟨0, by omega⟩ : ℝ) / 2 := by
        have hsum_r : (x ⟨0, by omega⟩ : ℝ) + (y ⟨0, by omega⟩ : ℝ) = 2 * (m : ℝ) := by
          exact_mod_cast hSum
        field_simp [hm_rpos.ne']
        linarith
      rw [hy0_ang, Real.cos_pi_sub] at h0_cos'
      have hcos0 : Real.cos (Real.pi * (1 / (m : ℝ)) * (x ⟨0, by omega⟩ : ℝ) / 2) = 0 := by
        linarith
      have hxm : x ⟨0, by omega⟩ ≠ (m : ℤ) := by omega
      have hx0_lo : 0 < Real.pi * (1 / (m : ℝ)) * (x ⟨0, by omega⟩ : ℝ) / 2 := by
        have hx0_r : (0 : ℝ) < (x ⟨0, by omega⟩ : ℝ) := by exact_mod_cast hx0_pos
        positivity
      have hx0_hi : Real.pi * (1 / (m : ℝ)) * (x ⟨0, by omega⟩ : ℝ) / 2 < Real.pi := by
        have hx0_r : (x ⟨0, by omega⟩ : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hx0_lt
        have : (1 / (m : ℝ)) * (x ⟨0, by omega⟩ : ℝ) < 2 := by
          rw [one_div_mul_eq_div, div_lt_iff₀ hm_rpos]; linarith
        nlinarith [Real.pi_pos]
      have hpi2 : Real.pi * (1 / (m : ℝ)) * (x ⟨0, by omega⟩ : ℝ) / 2 = Real.pi / 2 := by
        have hinj := Real.strictAntiOn_cos.injOn
          ⟨hx0_lo.le, hx0_hi.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
          (hcos0.trans Real.cos_pi_div_two.symm)
        exact hinj
      have hx_eq_m : (x ⟨0, by omega⟩ : ℝ) = (m : ℝ) := by
        field_simp [hm_rpos.ne'] at hpi2
        exact hpi2
      exact hxm (by exact_mod_cast hx_eq_m)
  have hx_lt_last : ∀ a : Fin r, a.1 < r - 1 → x a = y a := fun a ha ↦ by
    by_cases ha0 : a.1 = 0
    · have : a = ⟨0, by omega⟩ := Fin.ext ha0; rw [this, hx0_eq]
    · have hab := habs_ge1 a (by omega)
      have hx_nn : 2 ≤ x a := hx_ge2 a ha
      have hy_nn : 2 ≤ y a := hy_ge2 a ha
      rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)] at hab
      exact hab
  have hx_last : x ⟨r - 1, by omega⟩ = y ⟨r - 1, by omega⟩ := by
    have hab := habs_ge1 ⟨r - 1, by omega⟩ (by dsimp; omega)
    rcases abs_eq_abs.mp hab with hEq | hNeg
    · exact hEq
    · by_cases hy0 : y ⟨r - 1, by omega⟩ = 0
      · rw [hy0] at hNeg ⊢; omega
      · exfalso
        have hsub_eq :
            centralChar r (spinPosRep r (by omega)) μ (1 / (m : ℝ)) -
              centralChar r (spinNegRep r (by omega)) μ (1 / (m : ℝ)) =
            centralChar r (spinPosRep r (by omega)) ν (1 / (m : ℝ)) -
              centralChar r (spinNegRep r (by omega)) ν (1 / (m : ℝ)) := by
          rw [heq_sp, heq_sn]
        rw [centralChar_spinPos_sub_spinNeg, centralChar_spinPos_sub_spinNeg] at hsub_eq
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨r - 1, by omega⟩ : Fin r)),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨r - 1, by omega⟩ : Fin r))] at hsub_eq
        have hrest_eq :
            (∏ a ∈ Finset.univ.erase (⟨r - 1, by omega⟩ : Fin r),
                2 * Complex.I *
                  (Real.sin (Real.pi * (1 / (m : ℝ)) * (x a : ℝ) / 2) : ℂ)) =
              ∏ a ∈ Finset.univ.erase (⟨r - 1, by omega⟩ : Fin r),
                2 * Complex.I *
                  (Real.sin (Real.pi * (1 / (m : ℝ)) * (y a : ℝ) / 2) : ℂ) := by
          refine Finset.prod_congr rfl fun a ha ↦ ?_
          have halt : a.1 < r - 1 := by
            have hne := (Finset.mem_erase.mp ha).1
            have : a.1 ≠ r - 1 := fun h ↦ hne (Fin.ext h)
            have := a.2; omega
          rw [hx_lt_last a halt]
        have hrest_ne :
            (∏ a ∈ Finset.univ.erase (⟨r - 1, by omega⟩ : Fin r),
                2 * Complex.I *
                  (Real.sin (Real.pi * (1 / (m : ℝ)) * (y a : ℝ) / 2) : ℂ)) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro a ha
          refine mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
            (Complex.ofReal_ne_zero.mpr ?_)
          have halt : a.1 < r - 1 := by
            have hne := (Finset.mem_erase.mp ha).1
            have : a.1 ≠ r - 1 := fun h ↦ hne (Fin.ext h)
            have := a.2; omega
          have hy_pos : (0 : ℝ) < (y a : ℝ) := by
            have h1 : 2 ≤ y a := hy_ge2 a halt; exact_mod_cast (by omega : 0 < y a)
          have hy_lt : (y a : ℝ) < 2 * (m : ℝ) := by
            by_cases ha0 : a.1 = 0
            · have : a = ⟨0, by omega⟩ := Fin.ext ha0; rw [this]; exact_mod_cast hy0_lt
            · have h1 : |y a| < (m : ℤ) := hy_rest a (by omega)
              have hle : y a ≤ |y a| := le_abs_self _
              exact_mod_cast (by omega : y a < 2 * (m : ℤ))
          have hlo : 0 < Real.pi * (1 / (m : ℝ)) * (y a : ℝ) / 2 := by positivity
          have hhi : Real.pi * (1 / (m : ℝ)) * (y a : ℝ) / 2 < Real.pi := by
            have : (1 / (m : ℝ)) * (y a : ℝ) < 2 := by
              rw [one_div_mul_eq_div, div_lt_iff₀ hm_rpos]; linarith
            nlinarith [Real.pi_pos]
          exact (Real.sin_pos_of_pos_of_lt_pi hlo hhi).ne'
        rw [hrest_eq] at hsub_eq
        have hlast_c := mul_right_cancel₀ hrest_ne hsub_eq
        have hlast_s : Real.sin (Real.pi * (1 / (m : ℝ)) * (x ⟨r - 1, by omega⟩ : ℝ) / 2) =
            Real.sin (Real.pi * (1 / (m : ℝ)) * (y ⟨r - 1, by omega⟩ : ℝ) / 2) :=
          Complex.ofReal_injective (mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
            hlast_c)
        rw [hNeg, Int.cast_neg] at hlast_s
        have harg : Real.pi * (1 / (m : ℝ)) * -(y ⟨r - 1, by omega⟩ : ℝ) / 2 =
            -(Real.pi * (1 / (m : ℝ)) * (y ⟨r - 1, by omega⟩ : ℝ) / 2) := by ring
        rw [harg, Real.sin_neg] at hlast_s
        have hsin0 : Real.sin (Real.pi * (1 / (m : ℝ)) * (y ⟨r - 1, by omega⟩ : ℝ) / 2) = 0 := by
          linarith
        have hylt := hy_rest ⟨r - 1, by omega⟩ (by dsimp; omega)
        have hylt_r : |(y ⟨r - 1, by omega⟩ : ℝ)| < (m : ℝ) := by exact_mod_cast hylt
        have hang_lt : |Real.pi * (1 / (m : ℝ)) * (y ⟨r - 1, by omega⟩ : ℝ) / 2| < Real.pi / 2 := by
          rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
            abs_of_pos (one_div_pos.mpr hm_rpos), abs_of_pos (two_pos : (0 : ℝ) < 2)]
          have : (1 / (m : ℝ)) * |(y ⟨r - 1, by omega⟩ : ℝ)| < 1 := by
            rw [one_div_mul_eq_div, div_lt_one hm_rpos]; exact hylt_r
          nlinarith [Real.pi_pos]
        have hang0 : Real.pi * (1 / (m : ℝ)) * (y ⟨r - 1, by omega⟩ : ℝ) / 2 = 0 := by
          rcases abs_lt.mp hang_lt with ⟨hlo, hhi⟩
          exact Real.strictMonoOn_sin.injOn ⟨hlo.le, hhi.le⟩
            ⟨by linarith [Real.pi_pos], by positivity⟩ (hsin0.trans Real.sin_zero.symm)
        have hy_r0 : (y ⟨r - 1, by omega⟩ : ℝ) = 0 := by
          field_simp [hm_rpos.ne'] at hang0
          rw [mul_zero] at hang0
          exact (mul_eq_zero.mp hang0).resolve_left Real.pi_pos.ne'
        exact hy0 (by exact_mod_cast hy_r0)
  apply Subtype.ext; funext a
  have hxy : x a = y a := by
    by_cases ha : a.1 < r - 1
    · exact hx_lt_last a ha
    · have : a = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp only; have := a.2; omega)
      rw [this, hx_last]
  simp only [x, y, AddSubgroup.coe_add, Pi.add_apply] at hxy
  omega


end CategoryTheory

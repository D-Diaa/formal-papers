module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddDenominator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Discrete Fourier Orthogonality for Affine $\mathfrak{so}_{2r+1}$

Folds the parity-restricted discrete torus sum from `SoOddDenominator` along the affine
type-$B_r$ Weyl group orbit decomposition of `soOddAlcove r k`, establishing full discrete
Fourier orthogonality of the Kac--Peterson $S$-matrix (`soOddSMatrixKP_orthog`) and of its
normalized form (`soOddSMatrix_orthog`).
-/

@[expose] public section

namespace CategoryTheory

open scoped Matrix

private abbrev SoOddEvenShift (r : ℕ) : Type :=
  { η : Fin r → Bool // Even (Finset.univ.filter fun a ↦ η a = true).card }

private def soOddFoldM (m : ℕ) (z : ℤ) : ℤ :=
  min (z % (2 * (m : ℤ))) (2 * (m : ℤ) - z % (2 * (m : ℤ)))

private def soOddActInt (r k : ℕ)
    (g : Equiv.Perm (Fin r) × (Fin r → Bool) × SoOddEvenShift r)
    (x : soOddAlcove r k) : Fin r → ℤ :=
  fun a ↦ (if g.2.1 a then -1 else 1) * soOddTwiceShifted r k x (g.1 a) +
    (if g.2.2.1 a then 2 * ((k + 2 * r - 1 : ℕ) : ℤ) else 0)

private lemma soOddSinDet_mod4m {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (u : soOddAlcove r k) (y y' : Fin r → ℤ)
    (h : ∀ a, y a % (4 * ((k + 2 * r - 1 : ℕ) : ℤ)) =
      y' a % (4 * ((k + 2 * r - 1 : ℕ) : ℤ))) :
    soOddSinDet r (k + 2 * r - 1) (soOddTwiceShifted r k u) y =
      soOddSinDet r (k + 2 * r - 1) (soOddTwiceShifted r k u) y' := by
  set m : ℕ := k + 2 * r - 1
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  simp only [soOddSinDet_def]
  congr 1; ext a b; simp only [Matrix.of_apply]
  obtain ⟨q, hq⟩ : ∃ q : ℤ, y b = y' b + q * (4 * (m : ℤ)) :=
    ⟨(y b - y' b) / (4 * (m : ℤ)), by
      have hdvd : (4 * (m : ℤ)) ∣ (y b - y' b) :=
        Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (h b))
      linarith [Int.ediv_mul_cancel hdvd]⟩
  rw [hq]
  have harg :
      Real.pi * (soOddTwiceShifted r k u a : ℝ) *
          (((y' b + q * (4 * (m : ℤ))) : ℤ) : ℝ) / (2 * (m : ℝ)) =
      Real.pi * (soOddTwiceShifted r k u a : ℝ) * (y' b : ℝ) / (2 * (m : ℝ)) +
        ((soOddTwiceShifted r k u a * q : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; field_simp [hmR.ne']; ring
  rw [harg, Real.sin_add_int_mul_two_pi]

private lemma soOddMod4m_vals {m : ℕ} (z : ℤ) (hz0 : 0 < z) (hz2m : z < 2 * (m : ℤ)) :
    z % (4 * (m : ℤ)) = z ∧
    (z + 2 * (m : ℤ)) % (4 * (m : ℤ)) = z + 2 * (m : ℤ) ∧
    (-z) % (4 * (m : ℤ)) = 4 * (m : ℤ) - z ∧
    (-z + 2 * (m : ℤ)) % (4 * (m : ℤ)) = 2 * (m : ℤ) - z := by
  refine ⟨Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega), ?_, ?_⟩
  · calc (-z) % (4 * (m : ℤ))
        = ((-1) * (4 * (m : ℤ)) + (4 * (m : ℤ) - z)) % (4 * (m : ℤ)) := by congr 1; ring
      _ = (4 * (m : ℤ) - z) % (4 * (m : ℤ)) := Int.mul_add_emod_self_right ..
      _ = 4 * (m : ℤ) - z := Int.emod_eq_of_lt (by omega) (by omega)
  · rw [show -z + 2 * (m : ℤ) = 2 * (m : ℤ) - z by ring]
    exact Int.emod_eq_of_lt (by omega) (by omega)

private lemma soOddEvenShift_card {r : ℕ} (hr : 2 ≤ r) :
    Fintype.card (SoOddEvenShift r) = 2 ^ (r - 1) := by
  let e : SoOddEvenShift r ≃ (Fin (r - 1) → Bool) :=
    { toFun := fun η i ↦ η.1 ⟨i.1 + 1, by omega⟩
      invFun := fun f ↦
        let s := (Finset.univ.filter fun i : Fin (r - 1) ↦ f i = true).card
        ⟨fun a ↦ if h : a.1 = 0 then decide (Odd s) else f ⟨a.1 - 1, by omega⟩, by
          have hcard_f :
              (Finset.univ.filter fun a : Fin r ↦
                (if h : a.1 = 0 then decide (Odd s)
                  else f ⟨a.1 - 1, by omega⟩) = true).card =
              (if Odd s then 1 else 0) + s := by
            have hdisj : Disjoint
                (Finset.univ.filter fun a : Fin r ↦ a.1 = 0 ∧ decide (Odd s) = true)
                (Finset.univ.filter fun a : Fin r ↦ a.1 ≠ 0 ∧
                  (if h : a.1 = 0 then decide (Odd s)
                    else f ⟨a.1 - 1, by omega⟩) = true) := by
              rw [Finset.disjoint_left]; intro a ha hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
              exact hb.1 ha.1
            have hunion :
                (Finset.univ.filter fun a : Fin r ↦
                  (if h : a.1 = 0 then decide (Odd s)
                    else f ⟨a.1 - 1, by omega⟩) = true) =
                (Finset.univ.filter fun a : Fin r ↦ a.1 = 0 ∧ decide (Odd s) = true) ∪
                (Finset.univ.filter fun a : Fin r ↦ a.1 ≠ 0 ∧
                  (if h : a.1 = 0 then decide (Odd s)
                    else f ⟨a.1 - 1, by omega⟩) = true) := by
              ext a; by_cases h0 : a.1 = 0 <;> simp [h0]
            rw [hunion, Finset.card_union_of_disjoint hdisj]
            congr 1
            · by_cases hs : Odd s
              · simp only [hs, decide_true, and_true, ↓reduceIte]
                have hsing :
                    (Finset.univ.filter fun a : Fin r ↦ a.1 = 0) = {⟨0, by omega⟩} := by
                  ext a; simp [Fin.ext_iff]
                rw [hsing, Finset.card_singleton]
              · simp [hs]
            · refine Finset.card_bij (fun a ha ↦ ⟨a.1 - 1, by omega⟩)
                (fun a ha ↦ ?_) (fun a ha b hb h ↦ ?_) (fun i hi ↦ ?_)
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
                simpa [ha.1] using ha.2
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                refine ⟨⟨i.1 + 1, by omega⟩, ?_, Fin.ext (Nat.add_sub_cancel _ 1)⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨by omega, by simpa using hi⟩
          rw [hcard_f]
          by_cases hs : Odd s
          · rcases hs with ⟨t, ht⟩
            simp only [ht, show Odd (2 * t + 1) from ⟨t, rfl⟩, ↓reduceIte]
            exact ⟨t + 1, by omega⟩
          · simp only [hs, ↓reduceIte, zero_add]; exact Nat.not_odd_iff_even.mp hs⟩
      left_inv := fun ⟨η, hη⟩ ↦ by
        apply Subtype.ext; funext a
        by_cases h0 : a.1 = 0
        · simp only [h0, ↓reduceDIte]
          have htot :
              (Finset.univ.filter fun b : Fin r ↦ η b = true).card =
              (if η ⟨0, by omega⟩ = true then 1 else 0) +
              (Finset.univ.filter fun i : Fin (r - 1) ↦
                η ⟨i.1 + 1, by omega⟩ = true).card := by
            have hunion :
                (Finset.univ.filter fun b : Fin r ↦ η b = true) =
                (Finset.univ.filter fun b : Fin r ↦ b.1 = 0 ∧ η b = true) ∪
                (Finset.univ.filter fun b : Fin r ↦ b.1 ≠ 0 ∧ η b = true) := by
              ext b; by_cases hb : b.1 = 0 <;> simp [hb]
            have hdisj : Disjoint
                (Finset.univ.filter fun b : Fin r ↦ b.1 = 0 ∧ η b = true)
                (Finset.univ.filter fun b : Fin r ↦ b.1 ≠ 0 ∧ η b = true) := by
              rw [Finset.disjoint_left]; intro b ha hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
              exact hb.1 ha.1
            rw [hunion, Finset.card_union_of_disjoint hdisj]
            congr 1
            · by_cases hη0 : η ⟨0, by omega⟩ = true
              · simp only [hη0, ↓reduceIte]
                have hsing : (Finset.univ.filter fun b : Fin r ↦ b.1 = 0 ∧ η b = true) =
                    {⟨0, by omega⟩} := by
                  ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_singleton, Fin.ext_iff]
                  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
                  rw [show b = ⟨0, by omega⟩ from Fin.ext h]; exact hη0
                rw [hsing, Finset.card_singleton]
              · simp only [hη0, Bool.false_eq_true, ↓reduceIte]
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro b _ h
                exact hη0 (by
                  rw [show (⟨0, by omega⟩ : Fin r) = b from Fin.ext h.1.symm]; exact h.2)
            · refine Finset.card_bij (fun b hb ↦ ⟨b.1 - 1, by omega⟩)
                (fun b hb ↦ ?_) (fun b1 hb1 b2 hb2 h ↦ ?_) (fun i hi ↦ ?_)
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
                rw [show (⟨b.1 - 1 + 1, by omega⟩ : Fin r) = b from Fin.ext (by dsimp; omega)]
                exact hb.2
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
                have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                refine ⟨⟨i.1 + 1, by omega⟩, ?_, Fin.ext (Nat.add_sub_cancel _ 1)⟩
                simp [hi]
          have ha0 : a = ⟨0, by omega⟩ := Fin.ext h0
          rw [ha0]
          rcases hη with ⟨t, ht⟩
          cases hη0 : η ⟨0, by omega⟩ <;>
            simp only [hη0, Bool.false_eq_true, ↓reduceIte] at htot
          · rw [decide_eq_false_iff_not]; intro ⟨u, hu⟩; omega
          · rw [decide_eq_true_iff]; exact ⟨t - 1, by omega⟩
        · simp only [h0, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun f ↦ by
        funext i; dsimp }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private lemma soOddActInt_par {r k : ℕ}
    (g : Equiv.Perm (Fin r) × (Fin r → Bool) × SoOddEvenShift r)
    (x : soOddAlcove r k) (a b : Fin r) :
    soOddActInt r k g x a % 2 = soOddActInt r k g x b % 2 := by
  simp only [soOddActInt]
  have h := soOddTwiceShifted_same_parity r k x (g.1 a) (g.1 b)
  cases g.2.1 a <;> cases g.2.1 b <;> cases g.2.2.1 a <;> cases g.2.2.1 b <;> simp <;> omega

private def soOddToTorus {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (gx : (Equiv.Perm (Fin r) × (Fin r → Bool) × SoOddEvenShift r) × soOddAlcove r k) :
    Fin 2 × (Fin r → Fin (2 * (k + 2 * r - 1))) :=
  let m := k + 2 * r - 1
  let y := soOddActInt r k gx.1 gx.2
  let p : Fin 2 := ⟨(y ⟨0, by omega⟩ % 2).toNat, by omega⟩
  (p, fun a ↦ ⟨((y a % (4 * (m : ℤ))) / 2).toNat, by
    have h1 := Int.emod_nonneg (y a) (by omega : (4 * (m : ℤ)) ≠ 0)
    have h2 := Int.emod_lt_of_pos (y a) (by omega : (0 : ℤ) < 4 * (m : ℤ))
    omega⟩)

private lemma soOddToTorus_mod {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (gx : (Equiv.Perm (Fin r) × (Fin r → Bool) × SoOddEvenShift r) × soOddAlcove r k)
    (a : Fin r) :
    (2 * (((soOddToTorus hr hk gx).2 a).1 : ℤ) + ((soOddToTorus hr hk gx).1.1 : ℤ)) %
        (4 * ((k + 2 * r - 1 : ℕ) : ℤ)) =
      soOddActInt r k gx.1 gx.2 a % (4 * ((k + 2 * r - 1 : ℕ) : ℤ)) := by
  set m : ℕ := k + 2 * r - 1
  simp only [soOddToTorus]
  have hpar := soOddActInt_par gx.1 gx.2 a ⟨0, by omega⟩
  have h1 := Int.emod_nonneg (soOddActInt r k gx.1 gx.2 a) (by omega : (4 * (m : ℤ)) ≠ 0)
  have h2 := Int.emod_lt_of_pos (soOddActInt r k gx.1 gx.2 a) (by omega : (0 : ℤ) < 4 * (m : ℤ))
  have h3 : (soOddActInt r k gx.1 gx.2 a % (4 * (m : ℤ))) % 2 =
      soOddActInt r k gx.1 gx.2 a % 2 := by
    have hdvd : (2 : ℤ) ∣ 4 * (m : ℤ) := ⟨2 * (m : ℤ), by ring⟩
    exact Int.emod_emod_of_dvd _ hdvd
  have h4 : 2 * (((soOddActInt r k gx.1 gx.2 a % (4 * (m : ℤ))) / 2).toNat : ℤ) +
      ((soOddActInt r k gx.1 gx.2 ⟨0, by omega⟩ % 2).toNat : ℤ) =
      soOddActInt r k gx.1 gx.2 a % (4 * (m : ℤ)) := by
    have hdiv := Int.mul_ediv_add_emod (soOddActInt r k gx.1 gx.2 a % (4 * (m : ℤ))) 2
    omega
  rw [h4, Int.emod_emod]

private lemma soOddSinDet_actInt {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (u : soOddAlcove r k) (g : Equiv.Perm (Fin r) × (Fin r → Bool) × SoOddEvenShift r)
    (x : soOddAlcove r k) :
    soOddSinDet r (k + 2 * r - 1) (soOddTwiceShifted r k u) (soOddActInt r k g x) =
      ((Equiv.Perm.sign g.1 : ℤ) : ℝ) *
        (∏ a : Fin r, (if g.2.1 a then (-1 : ℝ) else 1)) *
        soOddSinDet r (k + 2 * r - 1) (soOddTwiceShifted r k u) (soOddTwiceShifted r k x) := by
  set m : ℕ := k + 2 * r - 1
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set p_u : ℤ := soOddTwiceShifted r k u ⟨0, by omega⟩ % 2
  have hpu : ∀ a : Fin r, soOddTwiceShifted r k u a % 2 = p_u :=
    fun a ↦ soOddTwiceShifted_same_parity r k u a ⟨0, by omega⟩
  have hcol :
      Matrix.of (fun a b : Fin r ↦
        Real.sin (Real.pi * (soOddTwiceShifted r k u a : ℝ) * (soOddActInt r k g x b : ℝ) /
          (2 * (m : ℝ)))) =
      (Matrix.of (fun a b : Fin r ↦
        Real.sin (Real.pi * (soOddTwiceShifted r k u a : ℝ) *
          (soOddTwiceShifted r k x b : ℝ) / (2 * (m : ℝ))))).submatrix id g.1 *
        Matrix.diagonal (fun b ↦ (if g.2.1 b then (-1 : ℝ) else 1) *
          (if g.2.2.1 b then (-1 : ℝ) ^ p_u.toNat else 1)) := by
    ext a b
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.submatrix_apply, id_eq, soOddActInt]
    have hsign_η : ∀ z : ℝ,
        Real.sin (z + Real.pi * (soOddTwiceShifted r k u a : ℝ) *
          (if g.2.2.1 b then (2 * (m : ℝ)) else 0) / (2 * (m : ℝ))) =
        Real.sin z * (if g.2.2.1 b then (-1 : ℝ) ^ p_u.toNat else 1) := by
      intro z
      cases hb : g.2.2.1 b
      · simp
      · simp only [↓reduceIte]
        have harg : z + Real.pi * (soOddTwiceShifted r k u a : ℝ) * (2 * (m : ℝ)) /
            (2 * (m : ℝ)) = z + (soOddTwiceShifted r k u a : ℝ) * Real.pi := by
          field_simp [hmR.ne']
        rw [harg, Real.sin_add_int_mul_pi]
        have hpar := hpu a
        have hp_cases : p_u = 0 ∨ p_u = 1 := by omega
        rcases hp_cases with hp0 | hp1
        · rw [hp0]; simp only [Int.toNat_zero, pow_zero, mul_one]
          have hev : Even (soOddTwiceShifted r k u a) := Int.even_iff.mpr (by omega)
          rw [hev.neg_one_zpow]; ring
        · rw [hp1]; simp only [Int.toNat_one, pow_one, mul_neg_one]
          have hodd : Odd (soOddTwiceShifted r k u a) := Int.odd_iff.mpr (by omega)
          rw [hodd.neg_one_zpow]; ring
    have hsplit :
        Real.pi * (soOddTwiceShifted r k u a : ℝ) *
            ((((if g.2.1 b then -1 else 1) * soOddTwiceShifted r k x (g.1 b) +
              if g.2.2.1 b then 2 * (m : ℤ) else 0 : ℤ) : ℝ)) / (2 * (m : ℝ)) =
        Real.pi * (soOddTwiceShifted r k u a : ℝ) *
            (((if g.2.1 b then (-1 : ℝ) else 1) * (soOddTwiceShifted r k x (g.1 b) : ℝ))) /
            (2 * (m : ℝ)) +
        Real.pi * (soOddTwiceShifted r k u a : ℝ) *
            (if g.2.2.1 b then (2 * (m : ℝ)) else 0) / (2 * (m : ℝ)) := by
      cases g.2.1 b <;> cases g.2.2.1 b <;> simp <;> ring
    rw [hsplit, hsign_η]
    cases g.2.1 b
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    · simp only [↓reduceIte, neg_one_mul]
      rw [show Real.pi * (soOddTwiceShifted r k u a : ℝ) *
            -(soOddTwiceShifted r k x (g.1 b) : ℝ) / (2 * (m : ℝ)) =
          -(Real.pi * (soOddTwiceShifted r k u a : ℝ) *
            (soOddTwiceShifted r k x (g.1 b) : ℝ) / (2 * (m : ℝ))) by ring, Real.sin_neg]
      ring
  simp only [soOddSinDet_def]
  rw [hcol, Matrix.det_mul, Matrix.det_diagonal]
  have hperm :
      ((Matrix.of fun a b : Fin r ↦
        Real.sin (Real.pi * (soOddTwiceShifted r k u a : ℝ) *
          (soOddTwiceShifted r k x b : ℝ) / (2 * (m : ℝ)))).submatrix id g.1).det =
      ((Equiv.Perm.sign g.1 : ℤ) : ℝ) *
        (Matrix.of fun a b : Fin r ↦
          Real.sin (Real.pi * (soOddTwiceShifted r k u a : ℝ) *
            (soOddTwiceShifted r k x b : ℝ) / (2 * (m : ℝ)))).det := by
    rw [Matrix.det_permute']
  rw [hperm, Finset.prod_mul_distrib]
  have hη_prod : (∏ b : Fin r, if g.2.2.1 b then (-1 : ℝ) ^ p_u.toNat else 1) = 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← pow_mul]
    rcases g.2.2.2 with ⟨t, ht⟩
    have hcard : (Finset.univ.filter fun b : Fin r ↦ g.2.2.1 b = true).card = 2 * t := by omega
    rw [hcard, show p_u.toNat * (2 * t) = 2 * (p_u.toNat * t) by ring, pow_mul]
    norm_num
  rw [hη_prod, mul_one]
  ring

private lemma soOddSinDet_prod_act {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (w v : soOddAlcove r k) (g : Equiv.Perm (Fin r) × (Fin r → Bool) × SoOddEvenShift r)
    (x : soOddAlcove r k) :
    soOddSinDet r (k + 2 * r - 1) (soOddTwiceShifted r k w)
        (fun a ↦ 2 * (((soOddToTorus hr hk (g, x)).2 a).1 : ℤ) +
          ((soOddToTorus hr hk (g, x)).1.1 : ℤ)) *
    soOddSinDet r (k + 2 * r - 1) (soOddTwiceShifted r k v)
        (fun a ↦ 2 * (((soOddToTorus hr hk (g, x)).2 a).1 : ℤ) +
          ((soOddToTorus hr hk (g, x)).1.1 : ℤ)) =
    soOddSinDet r (k + 2 * r - 1) (soOddTwiceShifted r k w) (soOddTwiceShifted r k x) *
    soOddSinDet r (k + 2 * r - 1) (soOddTwiceShifted r k v) (soOddTwiceShifted r k x) := by
  rw [soOddSinDet_mod4m hr hk w _ (soOddActInt r k g x) (soOddToTorus_mod hr hk (g, x)),
    soOddSinDet_mod4m hr hk v _ (soOddActInt r k g x) (soOddToTorus_mod hr hk (g, x)),
    soOddSinDet_actInt hr hk w g x, soOddSinDet_actInt hr hk v g x]
  have hsq1 : ((Equiv.Perm.sign g.1 : ℤ) : ℝ) * ((Equiv.Perm.sign g.1 : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign g.1) with h | h <;> simp [h]
  have hsq2 : (∏ a : Fin r, (if g.2.1 a then (-1 : ℝ) else 1)) *
      (∏ a : Fin r, (if g.2.1 a then (-1 : ℝ) else 1)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun a _ ↦ ?_
    cases g.2.1 a <;> norm_num
  calc
    (((Equiv.Perm.sign g.1 : ℤ) : ℝ) * (∏ a : Fin r, if g.2.1 a then (-1 : ℝ) else 1) *
        soOddSinDet r (k + 2 * r - 1) (soOddTwiceShifted r k w) (soOddTwiceShifted r k x)) *
    (((Equiv.Perm.sign g.1 : ℤ) : ℝ) * (∏ a : Fin r, if g.2.1 a then (-1 : ℝ) else 1) *
        soOddSinDet r (k + 2 * r - 1) (soOddTwiceShifted r k v) (soOddTwiceShifted r k x))
        = (((Equiv.Perm.sign g.1 : ℤ) : ℝ) * ((Equiv.Perm.sign g.1 : ℤ) : ℝ)) *
          ((∏ a : Fin r, if g.2.1 a then (-1 : ℝ) else 1) *
            (∏ a : Fin r, if g.2.1 a then (-1 : ℝ) else 1)) *
          (soOddSinDet r (k + 2 * r - 1) (soOddTwiceShifted r k w) (soOddTwiceShifted r k x) *
            soOddSinDet r (k + 2 * r - 1) (soOddTwiceShifted r k v) (soOddTwiceShifted r k x)) :=
      by ring
    _ = _ := by rw [hsq1, hsq2, one_mul, one_mul]

private lemma soOddToTorus_injective {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    Function.Injective (soOddToTorus (r := r) (k := k) hr hk) := by
  set m : ℕ := k + 2 * r - 1
  rintro ⟨⟨σ₁, ε₁, η₁⟩, x₁⟩ ⟨⟨σ₂, ε₂, η₂⟩, x₂⟩ hEq
  have hmod : ∀ a : Fin r,
      soOddActInt r k (σ₁, ε₁, η₁) x₁ a % (4 * (m : ℤ)) =
        soOddActInt r k (σ₂, ε₂, η₂) x₂ a % (4 * (m : ℤ)) := fun a ↦ by
    rw [← soOddToTorus_mod hr hk ((σ₁, ε₁, η₁), x₁) a,
      ← soOddToTorus_mod hr hk ((σ₂, ε₂, η₂), x₂) a, hEq]
  have hfold_mod (z z' : ℤ) (h : z % (4 * (m : ℤ)) = z' % (4 * (m : ℤ))) :
      soOddFoldM m z = soOddFoldM m z' := by
    have h2 : z % (2 * (m : ℤ)) = z' % (2 * (m : ℤ)) := by
      have hdvd : (2 * (m : ℤ)) ∣ (4 * (m : ℤ)) := ⟨2, by ring⟩
      rw [← Int.emod_emod_of_dvd z hdvd, ← Int.emod_emod_of_dvd z' hdvd, h]
    simp only [soOddFoldM, h2]
  have hfold_act (g : Equiv.Perm (Fin r) × (Fin r → Bool) × SoOddEvenShift r)
      (x : soOddAlcove r k) (a : Fin r) :
      soOddFoldM m (soOddActInt r k g x a) =
        soOddFoldM m (soOddTwiceShifted r k x (g.1 a)) := by
    simp only [soOddActInt, soOddFoldM]
    set z := soOddTwiceShifted r k x (g.1 a)
    have ⟨hz0, _, hz01⟩ := soOddTwiceShifted_bounds hr x
    have hz_pos : 0 < z := hz0 (g.1 a)
    have hz_lt : z < 2 * (m : ℤ) := by
      have hle : z ≤ soOddTwiceShifted r k x ⟨0, by omega⟩ := by
        rcases eq_or_lt_of_le (show (⟨0, by omega⟩ : Fin r) ≤ g.1 a from Nat.zero_le _) with
          h0 | h0
        · simp only [z, ← h0, le_refl]
        · exact ((soOddTwiceShifted_bounds hr x).2.1 _ _ h0).le
      have h1 := hz0 ⟨1, by omega⟩
      omega
    cases g.2.1 a <;> cases g.2.2.1 a <;>
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, add_zero]
    · rw [Int.add_emod_right]
    · have hneg : (-z) % (2 * (m : ℤ)) = 2 * (m : ℤ) - z := by
        have : -z = (-1) * (2 * (m : ℤ)) + (2 * (m : ℤ) - z) := by ring
        rw [this, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hneg, Int.emod_eq_of_lt (by omega) (by omega)]
      have : 2 * (m : ℤ) - (2 * (m : ℤ) - z) = z := by ring
      rw [this, min_comm]
    · have hneg : (-z + 2 * (m : ℤ)) % (2 * (m : ℤ)) = 2 * (m : ℤ) - z := by
        rw [Int.add_emod_right]
        have : -z = (-1) * (2 * (m : ℤ)) + (2 * (m : ℤ) - z) := by ring
        rw [this, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hneg, Int.emod_eq_of_lt (by omega) (by omega)]
      have : 2 * (m : ℤ) - (2 * (m : ℤ) - z) = z := by ring
      rw [this, min_comm]
  have hfold_anti (x : soOddAlcove r k) :
      StrictAnti (fun a : Fin r ↦ soOddFoldM m (soOddTwiceShifted r k x a)) := by
    have ⟨hx0, hxdec, hx01⟩ := soOddTwiceShifted_bounds hr x
    intro a b hab
    have hxb_lt : soOddTwiceShifted r k x b < (m : ℤ) := by
      have hle1 : soOddTwiceShifted r k x b ≤ soOddTwiceShifted r k x ⟨1, by omega⟩ := by
        have h1b : (⟨1, by omega⟩ : Fin r) ≤ b := by
          change 1 ≤ b.1; have : a.1 < b.1 := hab; omega
        rcases eq_or_lt_of_le h1b with h1 | h1
        · rw [← h1]
        · exact (hxdec _ _ h1).le
      have h01 := hxdec ⟨0, by omega⟩ ⟨1, by omega⟩ (by change (0 : ℕ) < 1; omega)
      omega
    have hxa_lt : soOddTwiceShifted r k x a < 2 * (m : ℤ) := by
      have hle0 : soOddTwiceShifted r k x a ≤ soOddTwiceShifted r k x ⟨0, by omega⟩ := by
        rcases eq_or_lt_of_le (show (⟨0, by omega⟩ : Fin r) ≤ a from Nat.zero_le a.1) with h0 | h0
        · rw [← h0]
        · exact (hxdec _ _ h0).le
      have h1 := hx0 ⟨1, by omega⟩
      omega
    have hxb_lt2 : soOddTwiceShifted r k x b < 2 * (m : ℤ) := by omega
    have hsum_ab : soOddTwiceShifted r k x a + soOddTwiceShifted r k x b < 2 * (m : ℤ) := by
      have hle0 : soOddTwiceShifted r k x a ≤ soOddTwiceShifted r k x ⟨0, by omega⟩ := by
        rcases eq_or_lt_of_le (show (⟨0, by omega⟩ : Fin r) ≤ a from Nat.zero_le a.1) with h0 | h0
        · rw [← h0]
        · exact (hxdec _ _ h0).le
      have hle1 : soOddTwiceShifted r k x b ≤ soOddTwiceShifted r k x ⟨1, by omega⟩ := by
        have h1b : (⟨1, by omega⟩ : Fin r) ≤ b := by
          change 1 ≤ b.1; have : a.1 < b.1 := hab; omega
        rcases eq_or_lt_of_le h1b with h1 | h1
        · rw [← h1]
        · exact (hxdec _ _ h1).le
      omega
    simp only [soOddFoldM,
      Int.emod_eq_of_lt (hx0 a).le hxa_lt, Int.emod_eq_of_lt (hx0 b).le hxb_lt2]
    have hminb : min (soOddTwiceShifted r k x b) (2 * (m : ℤ) - soOddTwiceShifted r k x b) =
        soOddTwiceShifted r k x b := min_eq_left (by omega)
    rw [hminb]
    exact lt_min (hxdec a b hab) (by omega)
  have hfold_eq : ∀ a : Fin r,
      soOddFoldM m (soOddTwiceShifted r k x₁ (σ₁ a)) =
        soOddFoldM m (soOddTwiceShifted r k x₂ (σ₂ a)) :=
    fun a ↦ by
      rw [← hfold_act (σ₁, ε₁, η₁) x₁ a, ← hfold_act (σ₂, ε₂, η₂) x₂ a]
      exact hfold_mod _ _ (hmod a)
  have hσ : σ₁ = σ₂ := (strictAnti_perm_eq (hfold_anti x₁) (hfold_anti x₂) hfold_eq).1
  subst hσ
  have hlt_m (x : soOddAlcove r k) {b : Fin r} (hb : b ≠ ⟨0, by omega⟩) :
      soOddTwiceShifted r k x b < (m : ℤ) := by
    have ⟨_, hxdec, hx01⟩ := soOddTwiceShifted_bounds hr x
    have h1b : (⟨1, by omega⟩ : Fin r) ≤ b := by
      change 1 ≤ b.1; have : b.1 ≠ 0 := fun h ↦ hb (Fin.ext h); omega
    have hle1 : soOddTwiceShifted r k x b ≤ soOddTwiceShifted r k x ⟨1, by omega⟩ := by
      rcases eq_or_lt_of_le h1b with h1 | h1
      · rw [← h1]
      · exact (hxdec _ _ h1).le
    have h01 := hxdec ⟨0, by omega⟩ ⟨1, by omega⟩ (by change (0 : ℕ) < 1; omega)
    omega
  have hcoord_ne0 : ∀ a : Fin r, σ₁ a ≠ ⟨0, by omega⟩ →
      soOddTwiceShifted r k x₁ (σ₁ a) = soOddTwiceShifted r k x₂ (σ₁ a) ∧
      ε₁ a = ε₂ a ∧ η₁.1 a = η₂.1 a := by
    intro a ha
    have h1_lt := hlt_m x₁ ha
    have h2_lt := hlt_m x₂ ha
    have h1_pos := (soOddTwiceShifted_bounds hr x₁).1 (σ₁ a)
    have h2_pos := (soOddTwiceShifted_bounds hr x₂).1 (σ₁ a)
    have h1_lt2 : soOddTwiceShifted r k x₁ (σ₁ a) < 2 * (m : ℤ) := by omega
    have h2_lt2 : soOddTwiceShifted r k x₂ (σ₁ a) < 2 * (m : ℤ) := by omega
    have hfeq := hfold_eq a
    simp only [soOddFoldM, Int.emod_eq_of_lt h1_pos.le h1_lt2,
      Int.emod_eq_of_lt h2_pos.le h2_lt2,
      min_eq_left (by omega : soOddTwiceShifted r k x₁ (σ₁ a) ≤
        2 * (m : ℤ) - soOddTwiceShifted r k x₁ (σ₁ a)),
      min_eq_left (by omega : soOddTwiceShifted r k x₂ (σ₁ a) ≤
        2 * (m : ℤ) - soOddTwiceShifted r k x₂ (σ₁ a))] at hfeq
    have hma := hmod a
    simp only [soOddActInt, hfeq, m] at hma
    have ⟨hm1, hm2, hm3, hm4⟩ :=
      soOddMod4m_vals (m := k + 2 * r - 1) (soOddTwiceShifted r k x₂ (σ₁ a)) h2_pos h2_lt2
    refine ⟨hfeq, ?_⟩
    cases hε1 : ε₁ a <;> cases hε2 : ε₂ a <;> cases hη1 : η₁.1 a <;> cases hη2 : η₂.1 a <;>
      simp only [hε1, hε2, hη1, hη2, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
        add_zero, and_self, hm1, hm2, hm3, hm4] at hma ⊢ <;>
      omega
  set a0 : Fin r := σ₁.symm ⟨0, by omega⟩
  have hη_eq : η₁ = η₂ := by
    apply Subtype.ext; funext a
    by_cases ha : a = a0
    · subst ha
      have hdiff_ne : ∀ b : Fin r, b ≠ a0 → η₁.1 b = η₂.1 b := fun b hb ↦
        (hcoord_ne0 b (fun h ↦ hb (σ₁.injective (by simpa [a0] using h)))).2.2
      have hcount (η : SoOddEvenShift r) :
          (Finset.univ.filter fun b : Fin r ↦ η.1 b = true).card =
          (if η.1 a0 = true then 1 else 0) +
          ((Finset.univ.erase a0).filter fun b : Fin r ↦ η.1 b = true).card := by
        have hunion :
            (Finset.univ.filter fun b : Fin r ↦ η.1 b = true) =
            (Finset.univ.filter fun b : Fin r ↦ b = a0 ∧ η.1 b = true) ∪
            ((Finset.univ.erase a0).filter fun b : Fin r ↦ η.1 b = true) := by
          ext b; by_cases hb : b = a0 <;> simp [hb]
        have hdisj : Disjoint
            (Finset.univ.filter fun b : Fin r ↦ b = a0 ∧ η.1 b = true)
            ((Finset.univ.erase a0).filter fun b : Fin r ↦ η.1 b = true) := by
          rw [Finset.disjoint_left]; intro b h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at h1 h2
          exact h2.1.1 h1.1
        rw [hunion, Finset.card_union_of_disjoint hdisj]
        congr 1
        by_cases h0 : η.1 a0 = true
        · simp only [h0, ↓reduceIte]
          have hsing :
              (Finset.univ.filter fun b : Fin r ↦ b = a0 ∧ η.1 b = true) = {a0} := by
            ext b
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ h0⟩⟩
          rw [hsing, Finset.card_singleton]
        · simp only [h0, Bool.false_eq_true, ↓reduceIte]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro b _ hb; exact h0 (hb.1 ▸ hb.2)
      have h1 := hcount η₁; have h2 := hcount η₂
      have hrest :
          ((Finset.univ.erase a0).filter fun b : Fin r ↦ η₁.1 b = true) =
          ((Finset.univ.erase a0).filter fun b : Fin r ↦ η₂.1 b = true) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun ⟨hb, h⟩ ↦ ⟨hb, hdiff_ne b hb ▸ h⟩,
          fun ⟨hb, h⟩ ↦ ⟨hb, (hdiff_ne b hb).symm ▸ h⟩⟩
      rw [hrest] at h1
      rcases η₁.2 with ⟨t1, ht1⟩; rcases η₂.2 with ⟨t2, ht2⟩
      cases h01 : η₁.1 a0 <;> cases h02 : η₂.1 a0 <;>
        simp only [h01, h02, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
        (try rfl) <;> omega
    · exact (hcoord_ne0 a (fun h ↦ ha (σ₁.injective (by simpa [a0] using h)))).2.2
  have hma0 := hmod a0
  have hσa0 : σ₁ a0 = ⟨0, by omega⟩ := Equiv.apply_symm_apply σ₁ ⟨0, by omega⟩
  simp only [soOddActInt, hσa0, hη_eq, m] at hma0
  have h1_pos := (soOddTwiceShifted_bounds hr x₁).1 ⟨0, by omega⟩
  have h2_pos := (soOddTwiceShifted_bounds hr x₂).1 ⟨0, by omega⟩
  have h1_lt : soOddTwiceShifted r k x₁ ⟨0, by omega⟩ < 2 * (m : ℤ) := by
    have := (soOddTwiceShifted_bounds hr x₁).2.2
    have h1' := (soOddTwiceShifted_bounds hr x₁).1 ⟨1, by omega⟩
    omega
  have h2_lt : soOddTwiceShifted r k x₂ ⟨0, by omega⟩ < 2 * (m : ℤ) := by
    have := (soOddTwiceShifted_bounds hr x₂).2.2
    have h2' := (soOddTwiceShifted_bounds hr x₂).1 ⟨1, by omega⟩
    omega
  have ⟨hm1a, hm1b, hm1c, hm1d⟩ := soOddMod4m_vals (m := k + 2 * r - 1) _ h1_pos h1_lt
  have ⟨hm2a, hm2b, hm2c, hm2d⟩ := soOddMod4m_vals (m := k + 2 * r - 1) _ h2_pos h2_lt
  have h0_eq : soOddTwiceShifted r k x₁ ⟨0, by omega⟩ =
      soOddTwiceShifted r k x₂ ⟨0, by omega⟩ ∧ ε₁ a0 = ε₂ a0 := by
    cases hε1 : ε₁ a0 <;> cases hε2 : ε₂ a0 <;> cases hη : η₂.1 a0 <;>
      simp only [hε1, hε2, hη, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
        add_zero, and_true, hm1a, hm1b, hm1c, hm1d, hm2a, hm2b, hm2c, hm2d] at hma0 ⊢ <;> omega
  have hε_eq : ε₁ = ε₂ := by
    funext a
    by_cases ha : a = a0
    · exact ha ▸ h0_eq.2
    · exact (hcoord_ne0 a (fun h ↦ ha (σ₁.injective (by simpa [a0] using h)))).2.1
  have hx_eq : x₁ = x₂ := by
    apply Subtype.ext; funext b
    have hμb : soOddTwiceShifted r k x₁ b = soOddTwiceShifted r k x₂ b := by
      by_cases hb : b = ⟨0, by omega⟩
      · exact hb ▸ h0_eq.1
      · simpa using (hcoord_ne0 (σ₁.symm b) (by simpa using hb)).1
    simp only [soOddTwiceShifted_def] at hμb; omega
  subst hη_eq; subst hε_eq; subst hx_eq; rfl

private lemma soOddToTorus_mem_range_of_regular {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (p : Fin 2) (j : Fin r → Fin (2 * (k + 2 * r - 1)))
    (hzero_col : ∀ a : Fin r, 2 * ((j a).1 : ℤ) + (p.1 : ℤ) ≠ 0 ∧
      2 * ((j a).1 : ℤ) + (p.1 : ℤ) ≠ 2 * ((k + 2 * r - 1 : ℕ) : ℤ))
    (hcoll : ∀ a b : Fin r, a ≠ b →
      soOddFoldM (k + 2 * r - 1) (2 * ((j a).1 : ℤ) + (p.1 : ℤ)) ≠
      soOddFoldM (k + 2 * r - 1) (2 * ((j b).1 : ℤ) + (p.1 : ℤ))) :
    (p, j) ∈ Set.range (soOddToTorus (r := r) (k := k) hr hk) := by
  let m : ℕ := k + 2 * r - 1
  let y : Fin r → ℤ := fun a ↦ 2 * ((j a).1 : ℤ) + (p.1 : ℤ)
  let f : Fin r → ℤ := fun a ↦ soOddFoldM m (y a)
  have hf_inj : Function.Injective f := fun a b h ↦ by
    by_contra hab; exact hcoll a b hab h
  have hf_bounds (a : Fin r) : 0 < f a ∧ f a ≤ (m : ℤ) := by
    have hy_ge : 0 ≤ y a := by simp only [y]; omega
    have hy_lt : y a < 4 * (m : ℤ) := by
      simp only [y]; have := (j a).2; have := p.2; omega
    have hne0 : y a ≠ 0 := (hzero_col a).1
    have hne2m : y a ≠ 2 * (m : ℤ) := (hzero_col a).2
    have hmod_pos : 0 < y a % (2 * (m : ℤ)) := by
      by_cases hlt2m : y a < 2 * (m : ℤ)
      · rw [Int.emod_eq_of_lt hy_ge hlt2m]; omega
      · have hmod : y a % (2 * (m : ℤ)) = y a - 2 * (m : ℤ) := by
          calc y a % (2 * (m : ℤ))
              = (1 * (2 * (m : ℤ)) + (y a - 2 * (m : ℤ))) % (2 * (m : ℤ)) := by congr 1; ring
            _ = (y a - 2 * (m : ℤ)) % (2 * (m : ℤ)) := Int.mul_add_emod_self_right ..
            _ = y a - 2 * (m : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
        rw [hmod]; omega
    have hmod_lt : y a % (2 * (m : ℤ)) < 2 * (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
    simp only [f, soOddFoldM]; constructor <;> omega
  let S : Finset ℤ := Finset.univ.image f
  have hScard : S.card = r := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  let eOrd : Fin r ≃o S := S.orderIsoOfFin hScard
  let z : Fin r → ℤ := fun b ↦ (eOrd (Fin.rev b)).1
  have hz_anti : StrictAnti z := fun a b hab ↦ eOrd.strictMono (Fin.rev_lt_rev.mpr hab)
  have hmem (a : Fin r) : f a ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ a)
  let σfun : Fin r → Fin r := fun a ↦ Fin.rev (eOrd.symm ⟨f a, hmem a⟩)
  have hσ_inj : Function.Injective σfun := fun a b h ↦ by
    have h1 := Fin.rev_injective h
    have h2 := eOrd.symm.injective h1
    exact hf_inj (congrArg Subtype.val h2)
  let σ : Equiv.Perm (Fin r) :=
    Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
  have hσ_eq (a : Fin r) : z (σ a) = f a := by simp [z, σ, σfun]
  have hz_par (b : Fin r) : z b % 2 = (p.1 : ℤ) := by
    have hb := hσ_eq (σ.symm b)
    rw [Equiv.apply_symm_apply] at hb
    rw [hb]; simp only [f, soOddFoldM, y]
    have hdvd : (2 : ℤ) ∣ 2 * (m : ℤ) := ⟨m, by ring⟩
    have h1 :
        (2 * ((j (σ.symm b)).1 : ℤ) + (p.1 : ℤ)) % (2 * (m : ℤ)) % 2 = (p.1 : ℤ) := by
      rw [Int.emod_emod_of_dvd _ hdvd]; have := p.2; omega
    rcases min_cases ((2 * ((j (σ.symm b)).1 : ℤ) + (p.1 : ℤ)) % (2 * (m : ℤ)))
      (2 * (m : ℤ) - (2 * ((j (σ.symm b)).1 : ℤ) + (p.1 : ℤ)) % (2 * (m : ℤ))) with
      ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin] <;> omega
  let ε0 (a : Fin r) : Bool :=
    decide (((m : ℤ) < y a ∧ y a < 2 * (m : ℤ)) ∨ 3 * (m : ℤ) < y a)
  let η0 (a : Fin r) : Bool :=
    decide ((m : ℤ) < y a ∧ y a ≤ 3 * (m : ℤ))
  have hy_rep (a : Fin r) :
      ((if ε0 a then -1 else 1) * z (σ a) + (if η0 a then 2 * (m : ℤ) else 0)) %
        (4 * (m : ℤ)) = y a % (4 * (m : ℤ)) := by
    have hza : z (σ a) = soOddFoldM m (y a) := hσ_eq a
    have hy_ge : 0 ≤ y a := by simp only [y]; omega
    have hy_lt : y a < 4 * (m : ℤ) := by
      simp only [y]; have := (j a).2; have := p.2; omega
    have hne0 := (hzero_col a).1; have hne2m := (hzero_col a).2
    have hzb := hf_bounds a
    rw [← hσ_eq a] at hzb
    have hmod_z := soOddMod4m_vals (m := m) (z (σ a)) hzb.1 (by omega)
    have hmod_ya : y a % (4 * (m : ℤ)) = y a := Int.emod_eq_of_lt hy_ge hy_lt
    rw [hmod_ya]
    simp only [soOddFoldM] at hza
    by_cases h1 : y a ≤ (m : ℤ)
    · have hz_eq : z (σ a) = y a := by
        rw [Int.emod_eq_of_lt hy_ge (by omega)] at hza
        rw [min_eq_left (by omega)] at hza; exact hza
      have hεf : ε0 a = false := by simp only [ε0, decide_eq_false_iff_not]; omega
      have hηf : η0 a = false := by simp only [η0, decide_eq_false_iff_not]; omega
      rw [hεf, hηf]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul, add_zero, hmod_z.1]
      exact hz_eq
    · by_cases h2 : y a < 2 * (m : ℤ)
      · have hz_eq : z (σ a) = 2 * (m : ℤ) - y a := by
          rw [Int.emod_eq_of_lt hy_ge h2] at hza
          rw [min_eq_right (by omega)] at hza; exact hza
        have hεt : ε0 a = true := by simp only [ε0, decide_eq_true_eq]; left; omega
        have hηt : η0 a = true := by simp only [η0, decide_eq_true_eq]; omega
        rw [hεt, hηt]; simp only [↓reduceIte, neg_one_mul, hmod_z.2.2.2]; omega
      · have hmod2 : y a % (2 * (m : ℤ)) = y a - 2 * (m : ℤ) := by
          calc y a % (2 * (m : ℤ))
              = (1 * (2 * (m : ℤ)) + (y a - 2 * (m : ℤ))) % (2 * (m : ℤ)) := by congr 1; ring
            _ = (y a - 2 * (m : ℤ)) % (2 * (m : ℤ)) := Int.mul_add_emod_self_right ..
            _ = y a - 2 * (m : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
        rw [hmod2] at hza
        by_cases h3 : y a ≤ 3 * (m : ℤ)
        · have hz_eq : z (σ a) = y a - 2 * (m : ℤ) := by
            rw [min_eq_left (by omega)] at hza; exact hza
          have hεf : ε0 a = false := by simp only [ε0, decide_eq_false_iff_not]; omega
          have hηt : η0 a = true := by simp only [η0, decide_eq_true_eq]; omega
          rw [hεf, hηt]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul, hmod_z.2.1]; omega
        · have hz_eq : z (σ a) = 4 * (m : ℤ) - y a := by
            rw [min_eq_right (by omega)] at hza; omega
          have hεt : ε0 a = true := by simp only [ε0, decide_eq_true_eq]; right; omega
          have hηf : η0 a = false := by simp only [η0, decide_eq_false_iff_not]; omega
          rw [hεt, hηf]
          simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, add_zero, hmod_z.2.2.1]; omega
  let a0 : Fin r := σ.symm ⟨0, by omega⟩
  let flip0 : Bool := decide (Odd (Finset.univ.filter fun a : Fin r ↦ η0 a = true).card)
  let μ' : Fin r → ℤ := fun b ↦
    if b = ⟨0, by omega⟩ ∧ flip0 = true then 2 * (m : ℤ) - z b else z b
  let ε' : Fin r → Bool := fun a ↦ if a = a0 ∧ flip0 = true then !ε0 a else ε0 a
  let η' : Fin r → Bool := fun a ↦ if a = a0 ∧ flip0 = true then !η0 a else η0 a
  have hη'_even : Even (Finset.univ.filter fun a : Fin r ↦ η' a = true).card := by
    by_cases hfl : flip0 = true
    · have hodd : Odd (Finset.univ.filter fun a : Fin r ↦ η0 a = true).card := by
        simpa [flip0] using hfl
      have hcard :
          (Finset.univ.filter fun a : Fin r ↦ η' a = true).card =
          if η0 a0 = true then (Finset.univ.filter fun a : Fin r ↦ η0 a = true).card - 1
          else (Finset.univ.filter fun a : Fin r ↦ η0 a = true).card + 1 := by
        by_cases h0 : η0 a0 = true
        · simp only [h0, ↓reduceIte]
          have heq : (Finset.univ.filter fun a : Fin r ↦ η' a = true) =
              (Finset.univ.filter fun a : Fin r ↦ η0 a = true).erase a0 := by
            ext a; by_cases ha : a = a0 <;> simp [η', hfl, ha, h0]
          rw [heq, Finset.card_erase_of_mem (by simp [h0])]
        · simp only [h0, Bool.false_eq_true, ↓reduceIte]
          have heq : (Finset.univ.filter fun a : Fin r ↦ η' a = true) =
              insert a0 (Finset.univ.filter fun a : Fin r ↦ η0 a = true) := by
            ext a; by_cases ha : a = a0 <;> simp [η', hfl, ha, h0]
          rw [heq, Finset.card_insert_of_notMem (by simp [h0])]
      rw [hcard]
      rcases hodd with ⟨t, ht⟩
      split_ifs with h0
      · exact ⟨t, by omega⟩
      · exact ⟨t + 1, by omega⟩
    · have heq : η' = η0 := by funext a; simp [η', hfl]
      rw [heq]
      exact Nat.not_odd_iff_even.mp (by simpa [flip0] using hfl)
  let w' : Fin r → ℤ := fun b ↦ μ' b - (2 * (r : ℤ) - 2 * (b.1 : ℤ) - 1)
  have hμ'_par (b : Fin r) : μ' b % 2 = (p.1 : ℤ) := by
    simp only [μ']; split_ifs
    · have := hz_par b; omega
    · exact hz_par b
  have hμ'_anti : StrictAnti μ' := by
    intro a b hab
    have hza := hf_bounds (σ.symm a); rw [← hσ_eq, Equiv.apply_symm_apply] at hza
    have hzb := hf_bounds (σ.symm b); rw [← hσ_eq, Equiv.apply_symm_apply] at hzb
    have hdec := hz_anti hab
    have hb0 : b ≠ ⟨0, by omega⟩ := fun h ↦ by
      have : a.1 < b.1 := hab; rw [h] at this; exact Nat.not_lt_zero _ this
    simp only [μ', hb0, false_and, ↓reduceIte]
    split_ifs <;> omega
  have hμ'_pos (b : Fin r) : 0 < μ' b := by
    have hzb := hf_bounds (σ.symm b); rw [← hσ_eq, Equiv.apply_symm_apply] at hzb
    simp only [μ']; split_ifs <;> omega
  have hw'_mem : IsSoOddAlcove r k w' := by
    have hpar : ∀ a b : Fin r, w' a % 2 = w' b % 2 := fun a b ↦ by
      simp only [w']; have ha := hμ'_par a; have hb := hμ'_par b; omega
    have hanti : ∀ a b : Fin r, a ≤ b → w' b ≤ w' a := fun a b hab ↦ by
      have hstep : ∀ c : ℕ, (hc : c + 1 < r) →
          μ' ⟨c + 1, hc⟩ + 2 ≤ μ' ⟨c, by omega⟩ := fun c hc ↦ by
        have hlt := hμ'_anti (show (⟨c, by omega⟩ : Fin r) < ⟨c + 1, hc⟩ from
          Nat.lt_succ_self c)
        have hp1 := hμ'_par ⟨c, by omega⟩; have hp2 := hμ'_par ⟨c + 1, hc⟩
        omega
      have hgap : ∀ d : ℕ, ∀ (c0 : ℕ) (hc0 : c0 + d < r),
          μ' ⟨c0 + d, hc0⟩ + 2 * (d : ℤ) ≤ μ' ⟨c0, by omega⟩ := by
        intro d; induction d with
        | zero => intro c0 hc0; simp
        | succ d ih =>
          intro c0 hc0
          have h1 := ih c0 (by omega)
          have h2 := hstep (c0 + d) (by omega)
          have heq : (⟨c0 + d + 1, by omega⟩ : Fin r) = ⟨c0 + (d + 1), hc0⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq] at h2
          omega
      have hg := hgap (b.1 - a.1) a.1 (by omega)
      have hb_eq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin r) = b :=
        Fin.ext (by dsimp; omega)
      have ha_eq : (⟨a.1, by omega⟩ : Fin r) = a := Fin.ext rfl
      rw [hb_eq, ha_eq] at hg
      simp only [w']; omega
    have hge0 : ∀ a : Fin r, 0 ≤ w' a := fun a ↦ by
      have hlast : 0 ≤ w' ⟨r - 1, by omega⟩ := by
        simp only [w']; have hpos := hμ'_pos ⟨r - 1, by omega⟩; omega
      exact le_trans hlast (hanti a ⟨r - 1, by omega⟩ (by change a.1 ≤ r - 1; omega))
    have h01 : w' ⟨0, by omega⟩ + w' ⟨1, by omega⟩ ≤ 2 * (k : ℤ) := by
      have hz0 := hf_bounds (σ.symm ⟨0, by omega⟩)
      rw [← hσ_eq, Equiv.apply_symm_apply] at hz0
      have hz1 := hf_bounds (σ.symm ⟨1, by omega⟩)
      rw [← hσ_eq, Equiv.apply_symm_apply] at hz1
      have hdec01 := hz_anti
        (by change (0 : ℕ) < 1; omega : (⟨0, by omega⟩ : Fin r) < ⟨1, by omega⟩)
      have hpar0 := hμ'_par ⟨0, by omega⟩; have hpar1 := hμ'_par ⟨1, by omega⟩
      have hsum_lt : μ' ⟨0, by omega⟩ + μ' ⟨1, by omega⟩ < 2 * (m : ℤ) := by
        simp only [μ']
        have h10 : (⟨1, by omega⟩ : Fin r) ≠ ⟨0, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp only [h10, false_and, ↓reduceIte]
        split_ifs <;> omega
      have hsum_even : (μ' ⟨0, by omega⟩ + μ' ⟨1, by omega⟩) % 2 = 0 := by omega
      simp only [w']; omega
    refine ⟨hpar, fun a ↦ ⟨hge0 a, ?_⟩, hanti, fun _ ↦ h01⟩
    have hle0 := hanti ⟨0, by omega⟩ a (show (⟨0, by omega⟩ : Fin r) ≤ a from Nat.zero_le a.1)
    have hge1 := hge0 ⟨1, by omega⟩
    omega
  let x' : soOddAlcove r k := ⟨w', hw'_mem⟩
  have hμx' : soOddTwiceShifted r k x' = μ' := by
    funext b; simp [soOddTwiceShifted_def, x', w']
  refine ⟨((σ, ε', ⟨η', hη'_even⟩), x'), ?_⟩
  have hact_mod : ∀ a : Fin r,
      soOddActInt r k (σ, ε', ⟨η', hη'_even⟩) x' a % (4 * (m : ℤ)) = y a % (4 * (m : ℤ)) := by
    intro a
    simp only [soOddActInt, hμx']
    by_cases ha : a = a0 ∧ flip0 = true
    · obtain ⟨rfl, hfl⟩ := ha
      have hσa0 : σ a0 = ⟨0, by omega⟩ := by simp [a0]
      simp only [ε', η', μ', hσa0, hfl, and_self, ↓reduceIte]
      have hbase := hy_rep a0
      rw [hσa0] at hbase
      rw [← hbase]
      cases ε0 a0 <;> cases η0 a0 <;> simp only [Bool.false_eq_true, Bool.not_false,
        Bool.not_true, ↓reduceIte, one_mul, neg_one_mul, add_zero]
      · exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨0, by ring⟩)
      · exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨-1, by ring⟩)
      · exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨1, by ring⟩)
      · exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨0, by ring⟩)
    · have hnot0 : ¬ (σ a = ⟨0, by omega⟩ ∧ flip0 = true) := by
        rintro ⟨h1, h2⟩; exact ha ⟨σ.injective (by simpa [a0] using h1), h2⟩
      simp only [ε', η', μ', ha, hnot0, ↓reduceIte]
      exact hy_rep a
  apply Prod.ext
  · apply Fin.ext
    have h0 := hact_mod ⟨0, by omega⟩
    have hdvd : (2 : ℤ) ∣ 4 * (m : ℤ) := ⟨2 * (m : ℤ), by ring⟩
    have h2 :
        soOddActInt r k (σ, ε', ⟨η', hη'_even⟩) x' ⟨0, by omega⟩ % 2 = y ⟨0, by omega⟩ % 2 := by
      rw [← Int.emod_emod_of_dvd _ hdvd, h0, Int.emod_emod_of_dvd _ hdvd]
    simp only [soOddToTorus, h2, y]
    have hp2 := p.2
    omega
  · funext a; apply Fin.ext
    dsimp only [soOddToTorus]
    rw [hact_mod a]
    dsimp only [y]
    have hj := (j a).2; have hp2 := p.2
    have hlt : 2 * ((j a).1 : ℤ) + (p.1 : ℤ) < 4 * (m : ℤ) := by omega
    rw [Int.emod_eq_of_lt (by omega) hlt]
    omega

private lemma soOddSinDet_zero_outside_range {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (w : soOddAlcove r k) (pj : Fin 2 × (Fin r → Fin (2 * (k + 2 * r - 1))))
    (hnot : pj ∉ Set.range (soOddToTorus (r := r) (k := k) hr hk)) :
    soOddSinDet r (k + 2 * r - 1) (soOddTwiceShifted r k w)
      (fun a ↦ 2 * ((pj.2 a).1 : ℤ) + (pj.1.1 : ℤ)) = 0 := by
  rcases pj with ⟨p, j⟩
  let m : ℕ := k + 2 * r - 1
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let y : Fin r → ℤ := fun a ↦ 2 * ((j a).1 : ℤ) + (p.1 : ℤ)
  by_cases hzero_col : ∃ a : Fin r, y a = 0 ∨ y a = 2 * (m : ℤ)
  · obtain ⟨a, ha⟩ := hzero_col
    rw [soOddSinDet_def]
    refine Matrix.det_eq_zero_of_column_eq_zero a fun b ↦ ?_
    simp only [Matrix.of_apply]
    change Real.sin (Real.pi * (soOddTwiceShifted r k w b : ℝ) * (y a : ℝ) / (2 * (m : ℝ))) = 0
    rcases ha with h0 | h2m
    · simp [h0]
    · rw [h2m]
      have harg : Real.pi * (soOddTwiceShifted r k w b : ℝ) *
          (((2 * (m : ℤ)) : ℤ) : ℝ) / (2 * (m : ℝ)) =
          (soOddTwiceShifted r k w b : ℝ) * Real.pi := by
        push_cast; field_simp [hmR.ne']
      rw [harg, Real.sin_int_mul_pi]
  by_cases hcoll : ∃ a b : Fin r, a ≠ b ∧ soOddFoldM m (y a) = soOddFoldM m (y b)
  · obtain ⟨a, b, hab, hfab⟩ := hcoll
    set p_w : ℤ := soOddTwiceShifted r k w ⟨0, by omega⟩ % 2
    have hpw : ∀ c : Fin r, soOddTwiceShifted r k w c % 2 = p_w :=
      fun c ↦ soOddTwiceShifted_same_parity r k w c ⟨0, by omega⟩
    have hrel : ∃ (s1 : ℝ), ∀ c : Fin r,
        Real.sin (Real.pi * (soOddTwiceShifted r k w c : ℝ) * (y b : ℝ) / (2 * (m : ℝ))) =
          s1 * Real.sin (Real.pi * (soOddTwiceShifted r k w c : ℝ) * (y a : ℝ) /
            (2 * (m : ℝ))) := by
      have h2m_rel : ∃ (sgn : Bool) (q : ℤ),
          y b = (if sgn then -1 else 1) * y a + q * (2 * (m : ℤ)) := by
        have ha_lt := Int.emod_lt_of_pos (y a) (by omega : (0 : ℤ) < 2 * (m : ℤ))
        have ha_ge := Int.emod_nonneg (y a) (by omega : (2 * (m : ℤ)) ≠ 0)
        have hb_lt := Int.emod_lt_of_pos (y b) (by omega : (0 : ℤ) < 2 * (m : ℤ))
        have hb_ge := Int.emod_nonneg (y b) (by omega : (2 * (m : ℤ)) ≠ 0)
        have hda := Int.mul_ediv_add_emod (y a) (2 * (m : ℤ))
        have hdb := Int.mul_ediv_add_emod (y b) (2 * (m : ℤ))
        simp only [soOddFoldM] at hfab
        have hcases : y b % (2 * (m : ℤ)) = y a % (2 * (m : ℤ)) ∨
            y b % (2 * (m : ℤ)) = 2 * (m : ℤ) - y a % (2 * (m : ℤ)) := by
          rcases min_cases (y a % (2 * (m : ℤ))) (2 * (m : ℤ) - y a % (2 * (m : ℤ))) with
            ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          rcases min_cases (y b % (2 * (m : ℤ))) (2 * (m : ℤ) - y b % (2 * (m : ℤ))) with
            ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega
        rcases hcases with h1 | h2
        · exact ⟨false, y b / (2 * (m : ℤ)) - y a / (2 * (m : ℤ)), by simp; nlinarith⟩
        · exact ⟨true, y b / (2 * (m : ℤ)) + y a / (2 * (m : ℤ)) + 1, by simp; nlinarith⟩
      obtain ⟨sgn, q, hq⟩ := h2m_rel
      refine ⟨(if sgn then (-1 : ℝ) else 1) * ((-1 : ℝ) ^ (p_w * q).natAbs), fun c ↦ ?_⟩
      have hstep :
          Real.sin (Real.pi * (soOddTwiceShifted r k w c : ℝ) * (y b : ℝ) / (2 * (m : ℝ))) =
          ((if sgn then (-1 : ℝ) else 1) * (-1 : ℝ) ^ (soOddTwiceShifted r k w c * q)) *
            Real.sin (Real.pi * (soOddTwiceShifted r k w c : ℝ) * (y a : ℝ) /
              (2 * (m : ℝ))) := by
        rw [hq]
        have harg :
            Real.pi * (soOddTwiceShifted r k w c : ℝ) *
              (((if sgn then -1 else 1) * y a + q * (2 * (m : ℤ)) : ℤ) : ℝ) / (2 * (m : ℝ)) =
            Real.pi * (soOddTwiceShifted r k w c : ℝ) *
              ((if sgn then (-1 : ℝ) else 1) * (y a : ℝ)) / (2 * (m : ℝ)) +
            ((soOddTwiceShifted r k w c * q : ℤ) : ℝ) * Real.pi := by
          cases sgn <;> simp <;> field_simp [hmR.ne']
        rw [harg, Real.sin_add_int_mul_pi]
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        · simp only [↓reduceIte, neg_one_mul]
          rw [show Real.pi * (soOddTwiceShifted r k w c : ℝ) * -(y a : ℝ) / (2 * (m : ℝ)) =
              -(Real.pi * (soOddTwiceShifted r k w c : ℝ) * (y a : ℝ) / (2 * (m : ℝ))) by ring,
            Real.sin_neg]
          ring
      rw [hstep]
      have hpow_eq : (-1 : ℝ) ^ (soOddTwiceShifted r k w c * q) =
          (-1 : ℝ) ^ (p_w * q).natAbs := by
        have hpar := hpw c
        have hp2 : p_w % 2 = p_w := Int.emod_emod _ 2
        have hmod2 : (soOddTwiceShifted r k w c * q) % 2 = (p_w * q) % 2 := by
          rw [Int.mul_emod, Int.mul_emod p_w, hpar, hp2]
        have habs_mod : ((p_w * q).natAbs : ℤ) % 2 = (p_w * q) % 2 := by
          rcases Int.natAbs_eq (p_w * q) with h | h <;> omega
        rcases Int.even_or_odd (soOddTwiceShifted r k w c * q) with he | ho
        · have he2 : Even (p_w * q).natAbs := by
            rw [Nat.even_iff]; have := Int.even_iff.mp he; omega
          rw [he.neg_one_zpow, he2.neg_one_pow]
        · have ho2 : Odd (p_w * q).natAbs := by
            rw [Nat.odd_iff]; have := Int.odd_iff.mp ho; omega
          rw [ho.neg_one_zpow, ho2.neg_one_pow]
      rw [hpow_eq]
    obtain ⟨s1, hs1⟩ := hrel
    set M : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun c d : Fin r ↦
      Real.sin (Real.pi * (soOddTwiceShifted r k w c : ℝ) * (y d : ℝ) / (2 * (m : ℝ)))
    rw [soOddSinDet_def]
    change M.det = 0
    rw [← Matrix.det_transpose]
    have hrow : Mᵀ b = s1 • Mᵀ a := by
      ext c; simp only [Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul, M, Matrix.of_apply]
      exact hs1 c
    rw [← Matrix.det_updateRow_add_smul_self Mᵀ hab.symm (-s1)]
    refine Matrix.det_eq_zero_of_row_eq_zero b fun c ↦ ?_
    simp [Matrix.updateRow_self, hrow]
  · exfalso
    push Not at hzero_col hcoll
    exact hnot (soOddToTorus_mem_range_of_regular hr hk p j hzero_col hcoll)

/-- Fold a torus point `(p, j)` into the regular Weyl-alcove orbit decomposition. -/
private lemma sum_torus_eq_group_mul_alcove {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (w v : soOddAlcove r k) :
    let m := k + 2 * r - 1
    (∑ p : Fin 2, ∑ j : Fin r → Fin (2 * m),
      soOddSinDet r m (soOddTwiceShifted r k w) (fun a ↦ 2 * ((j a).1 : ℤ) + (p.1 : ℤ)) *
      soOddSinDet r m (soOddTwiceShifted r k v) (fun a ↦ 2 * ((j a).1 : ℤ) + (p.1 : ℤ))) =
    ((Nat.factorial r : ℝ) * (2 : ℝ) ^ (2 * r - 1)) *
      ∑ x : soOddAlcove r k,
        soOddSinDet r m (soOddTwiceShifted r k w) (soOddTwiceShifted r k x) *
        soOddSinDet r m (soOddTwiceShifted r k v) (soOddTwiceShifted r k x) := by
  intro m
  let toTorus := soOddToTorus (r := r) (k := k) hr hk
  let F : Fin 2 × (Fin r → Fin (2 * m)) → ℝ := fun pj ↦
    soOddSinDet r m (soOddTwiceShifted r k w) (fun a ↦ 2 * ((pj.2 a).1 : ℤ) + (pj.1.1 : ℤ)) *
    soOddSinDet r m (soOddTwiceShifted r k v) (fun a ↦ 2 * ((pj.2 a).1 : ℤ) + (pj.1.1 : ℤ))
  calc
    (∑ p : Fin 2, ∑ j : Fin r → Fin (2 * m), F (p, j))
        = ∑ pj : Fin 2 × (Fin r → Fin (2 * m)), F pj := (Fintype.sum_prod_type F).symm
    _ = ∑ pj ∈ Finset.univ.image toTorus, F pj := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun pj _ hpj ↦ ?_).symm
          have hnot : pj ∉ Set.range toTorus := by
            rintro ⟨gx, rfl⟩
            exact hpj (Finset.mem_image_of_mem toTorus (Finset.mem_univ gx))
          dsimp only [F]
          rw [soOddSinDet_zero_outside_range hr hk w pj hnot, zero_mul]
    _ = ∑ gx : (Equiv.Perm (Fin r) × (Fin r → Bool) × SoOddEvenShift r) × soOddAlcove r k,
          F (toTorus gx) := by
          rw [Finset.sum_image (fun a _ b _ h ↦ soOddToTorus_injective hr hk h)]
    _ = ∑ g : Equiv.Perm (Fin r) × (Fin r → Bool) × SoOddEvenShift r, ∑ x : soOddAlcove r k,
          soOddSinDet r m (soOddTwiceShifted r k w) (soOddTwiceShifted r k x) *
          soOddSinDet r m (soOddTwiceShifted r k v) (soOddTwiceShifted r k x) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun x _ ↦
            soOddSinDet_prod_act hr hk w v g x
    _ = ((Nat.factorial r : ℝ) * (2 : ℝ) ^ (2 * r - 1)) *
          ∑ x : soOddAlcove r k,
            soOddSinDet r m (soOddTwiceShifted r k w) (soOddTwiceShifted r k x) *
            soOddSinDet r m (soOddTwiceShifted r k v) (soOddTwiceShifted r k x) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          congr 1
          rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, soOddEvenShift_card hr]
          push_cast
          rw [← pow_add]
          congr 2
          omega

/-- **Discrete Fourier orthogonality** of the unitary Kac--Peterson $S$-matrix
`soOddSMatrixKP` for affine $\mathfrak{so}_{2r+1}$ ($r \ge 2$, $k \ge 1$). -/
theorem soOddSMatrixKP_orthog {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (w v : soOddAlcove r k) :
    ∑ x : soOddAlcove r k, soOddSMatrixKP r k w x * soOddSMatrixKP r k v x =
      if w = v then 1 else 0 := by
  set m : ℕ := k + 2 * r - 1
  have hm_pos : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_cast : (k : ℝ) + 2 * (r : ℝ) - 1 = (m : ℝ) := by
    have : 1 ≤ k + 2 * r := by omega
    simp only [m, Nat.cast_sub this, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  set c : ℝ := (-1 : ℝ) ^ (r * (r - 1) / 2) * (2 : ℝ) ^ (r - 1) / (m : ℝ) ^ ((r : ℝ) / 2)
  have hc_sq : c * c = (2 : ℝ) ^ (2 * r - 2) / (m : ℝ) ^ r := by
    simp only [c]
    have h1 : (-1 : ℝ) ^ (r * (r - 1) / 2) * (-1 : ℝ) ^ (r * (r - 1) / 2) = 1 := by
      rw [← mul_pow]; norm_num
    have h2 : (2 : ℝ) ^ (r - 1) * (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ (2 * r - 2) := by
      rw [← pow_add]; congr 1; omega
    have h3 : (m : ℝ) ^ ((r : ℝ) / 2) * (m : ℝ) ^ ((r : ℝ) / 2) = (m : ℝ) ^ r := by
      rw [← Real.rpow_add hmR, add_halves, Real.rpow_natCast]
    calc
      ((-1 : ℝ) ^ (r * (r - 1) / 2) * (2 : ℝ) ^ (r - 1) / (m : ℝ) ^ ((r : ℝ) / 2)) *
          ((-1 : ℝ) ^ (r * (r - 1) / 2) * (2 : ℝ) ^ (r - 1) / (m : ℝ) ^ ((r : ℝ) / 2))
          = ((-1 : ℝ) ^ (r * (r - 1) / 2) * (-1 : ℝ) ^ (r * (r - 1) / 2)) *
              ((2 : ℝ) ^ (r - 1) * (2 : ℝ) ^ (r - 1)) /
              ((m : ℝ) ^ ((r : ℝ) / 2) * (m : ℝ) ^ ((r : ℝ) / 2)) := by ring
      _ = (2 : ℝ) ^ (2 * r - 2) / (m : ℝ) ^ r := by rw [h1, h2, h3, one_mul]
  have hsum_det :
      ∑ x : soOddAlcove r k,
        soOddSinDet r m (soOddTwiceShifted r k w) (soOddTwiceShifted r k x) *
        soOddSinDet r m (soOddTwiceShifted r k v) (soOddTwiceShifted r k x) =
      if w = v then (m : ℝ) ^ r / (2 : ℝ) ^ (2 * r - 2) else 0 := by
    have h1 := sum_torus_soOddSinDet hr hk w v
    have h2 := sum_torus_eq_group_mul_alcove hr hk w v
    dsimp only at h1 h2
    rw [h2] at h1
    have hG_ne : (Nat.factorial r : ℝ) * (2 : ℝ) ^ (2 * r - 1) ≠ 0 := by
      have : 0 < Nat.factorial r := Nat.factorial_pos r
      positivity
    have hfac : (2 : ℝ) ^ (2 * r - 1) = 2 * (2 : ℝ) ^ (2 * r - 2) := by
      have h1' : 2 * r - 1 = (2 * r - 2) + 1 := by omega
      rw [h1', pow_succ]; ring
    apply mul_left_cancel₀ hG_ne
    rw [h1]
    split_ifs
    · rw [hfac]; field_simp; rfl
    · simp
  have hrew :
      ∑ x : soOddAlcove r k, soOddSMatrixKP r k w x * soOddSMatrixKP r k v x =
      (c * c) * ∑ x : soOddAlcove r k,
        soOddSinDet r m (soOddTwiceShifted r k w) (soOddTwiceShifted r k x) *
        soOddSinDet r m (soOddTwiceShifted r k v) (soOddTwiceShifted r k x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [soOddSMatrixKP_def, hm_cast, soOddSinDet_def, c]
    ring
  rw [hrew, hc_sq, hsum_det]
  split_ifs
  · field_simp [hmR.ne']
  · simp

/-- Normalized $S$-matrix orthogonality on `soOddAlcove r k` for $r \ge 2$, $k \ge 1$. -/
theorem soOddSMatrix_orthog {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (w v : soOddAlcove r k) :
    ∑ x : soOddAlcove r k, soOddSMatrix r k w x * soOddSMatrix r k v x =
      if w = v then ∑ y : soOddAlcove r k, soOddQDim r k y ^ 2 else 0 := by
  have h0 := soOddSMatrixKP_orthog hr hk (soOddUnit r k) (soOddUnit r k)
  simp only [↓reduceIte] at h0
  have hdiv (a b : soOddAlcove r k) :
      ∑ x : soOddAlcove r k, soOddSMatrix r k a x * soOddSMatrix r k b x =
        (∑ x : soOddAlcove r k, soOddSMatrixKP r k a x * soOddSMatrixKP r k b x) *
          (soOddSMatrixKP r k (soOddUnit r k) (soOddUnit r k) ^ 2)⁻¹ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [soOddSMatrix_def, soOddSMatrix_def]; ring
  rw [hdiv w v, soOddSMatrixKP_orthog hr hk w v]
  split_ifs
  · rw [← h0, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [soOddQDim_def, soOddSMatrix_def]; ring
  · simp

end CategoryTheory

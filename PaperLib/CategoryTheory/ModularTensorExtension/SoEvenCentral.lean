/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenFormula

/-!
# Type-$D_r$ Character Evaluations, Wall Vanishing, and Central-Character Separation

Specializes the concrete exponential Weyl character formula `classical_weyl_char_eval` to the
level-$k$ root of unity $t = 1 / m$ ($m = k + 2r - 2$), establishing:

1. **Affine-wall quantum-dimension vanishing** (`classicalChar_qdim_wall_eq_zero`): every dominant
   weight on the affine wall $w_0 + w_1 = 2k + 2$ has vanishing quantum dimension at $t = 1 / m$.
2. **Exact Kac--Peterson $S$-matrix evaluation** (`classicalChar_alcove_eval_eq_sMatrix` and
   `classicalChar_qdim_alcove_eq_sMatrix`): evaluating the character of $L(v_1)$ at
   $2 v_2 + 4\rho$ yields $\overline{S_{v_1, v_2}} / S_{0, v_2}$, and the quantum dimension of
   $L(v)$ equals $S_{0, v} > 0$.
3. **Central-character separation on $(0, 1/m]$**:
   - `vecPieri_central_sep`: for every $w \in P_+^k(\mathfrak{so}_{2r})$ and $t \in (0, 1/m]$,
     the triple `(twistVal, centralChar spinPos, centralChar spinNeg)` separates all $2r$ shifted
     vector weights $w + \mathrm{wt}(V)$.
   - `spinPieri_central_sep`: for all parities $s_1, s_2$ and $t \in (0, 1/m]$,
     `centralChar vecRep` alone separates all weights in the half-spin Pieri set.
-/

@[expose] public section

open scoped BigOperators

namespace CategoryTheory

/-! ### Private Accessor Helpers -/

private lemma soEvenInner4_eq {r : ℕ} (w u : Fin r → ℤ) :
    soEvenInner4 w u = ∑ a : Fin r, w a * u a := rfl

private lemma vecWt_inl_val {r : ℕ} (a b : Fin r) :
    (vecWt r (.inl a)).1 b = if b = a then 2 else 0 := rfl

private lemma vecWt_inr_val {r : ℕ} (a b : Fin r) :
    (vecWt r (.inr a)).1 b = if b = a then -2 else 0 := rfl

private lemma spinWt_val {r : ℕ} (parity : Bool) (s : SpinIdx r parity) (a : Fin r) :
    (spinWt r parity s).1 a = boolSign (s.1 a) := by
  change (if s.1 a then (-1 : ℤ) else 1) = boolSign (s.1 a)
  cases s.1 a <;> rfl

private lemma spinPMax_val {r : ℕ} (hr : 2 ≤ r) (parity : Bool) (a : Fin r) :
    (spinPMax r hr parity).1 a = (parity && decide (a.1 = r - 1)) := rfl

private lemma soEvenAlcove_dominant_aux {r k : ℕ} (hr : 2 ≤ r) (w : soEvenAlcove r k) :
    soEvenDominant r (soEvenAlcoveToWt w) := by
  intro i
  have h4 := soEvenInner4_simpleRoot hr (soEvenAlcoveToWt w) i
  have hcart : 4 * soEvenCartanPair r (soEvenAlcoveToWt w) i =
      soEvenInner4 w.1 (soEvenSimpleRoot r i).1 := by
    rw [← h4, soEvenAlcoveToWt_val]
  have hnonneg : 0 ≤ soEvenInner4 w.1 (soEvenSimpleRoot r i).1 := by
    have hpick : ∀ k : Fin r, (∑ a : Fin r, if a.1 = k.1 then w.1 a * 2 else 0) = w.1 k * 2 :=
      fun k ↦ by
        rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hb; have hne : b.1 ≠ k.1 := fun h' ↦ hb (Fin.ext h'); simp [hne]
        · simp
    rw [soEvenInner4_eq]
    by_cases hi : i.1 + 1 < r
    · have hsum : ∑ a : Fin r, w.1 a * (soEvenSimpleRoot r i).1 a =
          2 * (w.1 i - w.1 ⟨i.1 + 1, hi⟩) := by
        have hvec : ∀ a : Fin r, (soEvenSimpleRoot r i).1 a =
            (if a.1 = i.1 then 2 else 0) - (if a.1 = i.1 + 1 then 2 else 0) := fun a ↦ by
          change (if i.1 + 1 < r then _ else _) = _; simp only [hi, ↓reduceIte]
        simp_rw [hvec, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
        rw [hpick i, hpick ⟨i.1 + 1, hi⟩]; ring
      rw [hsum]
      have hle := w.2.2.2.1 i ⟨i.1 + 1, hi⟩ (show i < ⟨i.1 + 1, hi⟩ from Nat.lt_succ_self _)
      have habs : w.1 ⟨i.1 + 1, hi⟩ ≤ |w.1 ⟨i.1 + 1, hi⟩| := le_abs_self _
      omega
    · have hsum : ∑ a : Fin r, w.1 a * (soEvenSimpleRoot r i).1 a =
          2 * (w.1 ⟨r - 2, by omega⟩ + w.1 ⟨r - 1, by omega⟩) := by
        have hvec : ∀ a : Fin r, (soEvenSimpleRoot r i).1 a =
            (if a.1 = r - 2 then 2 else 0) + (if a.1 = r - 1 then 2 else 0) := fun a ↦ by
          change (if i.1 + 1 < r then _ else _) = _; simp only [hi, ↓reduceIte]
        simp_rw [hvec, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
        rw [hpick ⟨r - 2, by omega⟩, hpick ⟨r - 1, by omega⟩]; ring
      rw [hsum]
      have hle := w.2.2.2.1 ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩
        (show (⟨r - 2, by omega⟩ : Fin r) < ⟨r - 1, by omega⟩ by change r - 2 < r - 1; omega)
      have habs : -w.1 ⟨r - 1, by omega⟩ ≤ |w.1 ⟨r - 1, by omega⟩| := neg_le_abs _
      omega
  omega

/-- Every integrable alcove weight `w : soEvenAlcove r k` ($r \ge 2$) is dominant. -/
theorem soEvenAlcove_dominant {r k : ℕ} (hr : 2 ≤ r) (w : soEvenAlcove r k) :
    soEvenDominant r (soEvenAlcoveToWt w) :=
  soEvenAlcove_dominant_aux hr w

/-! ### Section 1: Weyl Character Formula Specialization to $t = 1 / m$ -/

lemma soEvenAlcoveToWt_add_twoRho {r k : ℕ} (v : soEvenAlcove r k) (a : Fin r) :
    (soEvenAlcoveToWt v + soEvenTwoRho r).1 a = soEvenTwiceShifted r k v a := by
  rw [AddSubgroup.coe_add, Pi.add_apply, soEvenAlcoveToWt_val, soEvenTwoRho_val,
    soEvenTwiceShifted_def]

lemma two_smul_add_fourRho_val {r : ℕ} (w : SoEvenWt r) (a : Fin r) :
    (2 • w + soEvenFourRho r).1 a = 2 * (w + soEvenTwoRho r).1 a := by
  change 2 * w.1 a + (soEvenFourRho r).1 a = 2 * (w.1 a + (soEvenTwoRho r).1 a)
  rw [soEvenFourRho_val, soEvenTwoRho_val]
  ring

lemma qZeta_zpow_inner4_two_add_fourRho {r : ℕ} (t : ℝ) (μ w : SoEvenWt r) :
    qZeta t ^ soEvenInner4 μ.1 (2 • w + soEvenFourRho r).1 =
      Complex.exp (Complex.I * Real.pi * (t : ℂ) *
        (∑ a : Fin r, (μ.1 a : ℂ) * ((w + soEvenTwoRho r).1 a : ℂ)) / 2) := by
  rw [qZeta_zpow_eq_exp]
  congr 1
  have hsum : (soEvenInner4 μ.1 (2 • w + soEvenFourRho r).1 : ℂ) =
      2 * ∑ a : Fin r, (μ.1 a : ℂ) * ((w + soEvenTwoRho r).1 a : ℂ) := by
    rw [soEvenInner4_eq, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [two_smul_add_fourRho_val]
    push_cast; ring
  rw [hsum]; ring

lemma star_soEvenWeylSum (r m : ℕ) (x y : Fin r → ℤ) :
    star (soEvenWeylSum r m x y) =
      ∑ g : SoEvenWeyl r, ((Equiv.Perm.sign g.1 : ℤ) : ℂ) *
        Complex.exp (Complex.I * Real.pi *
          (∑ a : Fin r, (soEvenWeylAct g y a : ℂ) * (x a : ℂ)) / (2 * (m : ℂ))) := by
  rw [soEvenWeylSum_def, star_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Complex.star_def, map_mul, map_intCast, ← Complex.exp_conj]
  congr 2
  simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_sum,
    map_intCast, map_natCast, map_ofNat, soEvenWeylAct_apply, Int.cast_mul]
  have hsum : ∑ a : Fin r, (x a : ℂ) * (boolSign (g.2.1 a) : ℂ) * (y (g.1 a) : ℂ) =
      ∑ a : Fin r, ((boolSign (g.2.1 a) : ℂ) * (y (g.1 a) : ℂ)) * (x a : ℂ) :=
    Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsum]; ring

/-- Specialization of `classical_weyl_char_eval` to the level-$k$ root of unity $t = 1 / m$:
the character sum multiplied by the conjugate denominator Weyl sum equals the conjugate numerator
Weyl sum. -/
theorem classicalChar_eval_weylSum {r : ℕ} (hr : 4 ≤ r) (m : ℕ)
    (w : SoEvenWt r) (hw : soEvenDominant r w)
    (S : Finset (SoEvenWt r)) (hS : ∀ μ, classicalChar r hr w hw μ ≠ 0 → μ ∈ S)
    (u : Fin r → ℤ) :
    (∑ μ ∈ S, (classicalChar r hr w hw μ : ℂ) *
        Complex.exp (Complex.I * Real.pi *
          (∑ a : Fin r, (μ.1 a : ℂ) * (u a : ℂ)) / (2 * (m : ℂ)))) *
      star (soEvenWeylSum r m u (soEvenTwoRho r).1) =
      star (soEvenWeylSum r m u (w + soEvenTwoRho r).1) := by
  let x : Fin r → ℂ := fun a ↦ Complex.I * Real.pi * (u a : ℂ) / (2 * (m : ℂ))
  have harg : ∀ v : Fin r → ℤ,
      (∑ a : Fin r, (v a : ℂ) * x a) =
        Complex.I * Real.pi * (∑ a : Fin r, (v a : ℂ) * (u a : ℂ)) / (2 * (m : ℂ)) := fun v ↦ by
    simp only [x, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  have h := classical_weyl_char_eval hr w hw S hS x
  simp_rw [harg] at h
  rw [star_soEvenWeylSum, star_soEvenWeylSum]
  exact h

lemma soEvenWeylSum_unit_alcove_ne_zero {r k : ℕ} (hr : 4 ≤ r) (v : soEvenAlcove r k) :
    soEvenWeylSum r (soEvenModulus r k) (soEvenTwiceShifted r k v) (soEvenTwoRho r).1 ≠ 0 := by
  obtain ⟨d, hd, hpos⟩ := soEvenSMatrixKP_unit_left_eq_real_pos hr v
  have hne : soEvenSMatrixKP r k v (soEvenUnit r k) ≠ 0 := by
    rw [soEvenSMatrixKP_symm, hpos]
    exact Complex.ofReal_ne_zero.mpr hd.ne'
  rw [soEvenSMatrixKP_eq_weylSum hr] at hne
  have h2ρ : soEvenTwiceShifted r k (soEvenUnit r k) = (soEvenTwoRho r).1 := by
    funext a
    rw [soEvenTwiceShifted_def, soEvenUnit_val, Pi.zero_apply, zero_add, soEvenTwoRho_val]
  rw [h2ρ] at hne
  exact right_ne_zero_of_mul hne

/-- **Affine-wall quantum-dimension vanishing**: for every dominant weight `w : SoEvenWt r`
($r \ge 4$) lying on the affine level-$k$ wall $w_0 + w_1 = 2k + 2$, the quantum dimension of
$L(w)$ at $t = 1 / (k + 2r - 2)$ vanishes. -/
theorem classicalChar_qdim_wall_eq_zero {r k : ℕ} (hr : 4 ≤ r)
    (w : SoEvenWt r) (hw : soEvenDominant r w)
    (hwall : w.1 ⟨0, by omega⟩ + w.1 ⟨1, by omega⟩ = 2 * (k : ℤ) + 2)
    (S : Finset (SoEvenWt r)) (hS : ∀ μ, classicalChar r hr w hw μ ≠ 0 → μ ∈ S) :
    ∑ μ ∈ S, (classicalChar r hr w hw μ : ℂ) *
        qZeta (1 / (soEvenModulus r k : ℝ)) ^ soEvenInner4 μ.1 (soEvenFourRho r).1 = 0 := by
  let m := soEvenModulus r k
  have hm_pos : 0 < m := soEvenModulus_pos hr
  have heval := classicalChar_eval_weylSum hr m w hw S hS (soEvenTwoRho r).1
  have hnotreg : ¬ IsSoEvenReg r m (w + soEvenTwoRho r).1 := by
    rw [isSoEvenReg_iff]
    intro hreg
    have hne01 : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by
      intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
    have hndvd := (hreg ⟨0, by omega⟩ ⟨1, by omega⟩ hne01).2
    apply hndvd
    refine ⟨1, ?_⟩
    rw [AddSubgroup.coe_add, Pi.add_apply, Pi.add_apply, soEvenTwoRho_val, soEvenTwoRho_val]
    have hmdef : (m : ℤ) = (k : ℤ) + 2 * (r : ℤ) - 2 := by
      dsimp only [m]; rw [soEvenModulus_def]; omega
    rw [hmdef]; dsimp only; push_cast; linarith
  have hlat : IsSoEvenLattice r (soEvenTwoRho r).1 := (soEvenTwoRho r).2
  have hrhs0 : soEvenWeylSum r m (soEvenTwoRho r).1 (w + soEvenTwoRho r).1 = 0 :=
    soEvenWeylSum_eq_zero_of_not_reg hm_pos hlat hnotreg
  rw [hrhs0, star_zero] at heval
  have hdenom_ne : star (soEvenWeylSum r m (soEvenTwoRho r).1 (soEvenTwoRho r).1) ≠ 0 := by
    have h2ρ : soEvenTwiceShifted r k (soEvenUnit r k) = (soEvenTwoRho r).1 := by
      funext a
      rw [soEvenTwiceShifted_def, soEvenUnit_val, Pi.zero_apply, zero_add, soEvenTwoRho_val]
    have hne := soEvenWeylSum_unit_alcove_ne_zero hr (soEvenUnit r k)
    rw [h2ρ] at hne
    exact star_ne_zero.mpr hne
  have hlhs0 := (mul_eq_zero.mp heval).resolve_right hdenom_ne
  rw [← hlhs0]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  congr 1
  have h0 := qZeta_zpow_inner4_two_add_fourRho (1 / (m : ℝ)) μ (0 : SoEvenWt r)
  simp only [smul_zero, zero_add] at h0
  rw [h0]
  congr 1
  push_cast
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  field_simp [hm0]

/-- **Exact Kac--Peterson $S$-matrix character evaluation**: evaluating the classical character
of $L(v_1)$ ($v_1 \in P_+^k(\mathfrak{so}_{2r})$) at $2 v_2 + 4\rho$ and $t = 1 / m$ yields
$\overline{S_{v_1, v_2}} / S_{0, v_2}$. -/
theorem classicalChar_alcove_eval_eq_sMatrix {r k : ℕ} (hr : 4 ≤ r)
    (v₁ v₂ : soEvenAlcove r k)
    (S : Finset (SoEvenWt r))
    (hS : ∀ μ, classicalChar r hr (soEvenAlcoveToWt v₁)
      (soEvenAlcove_dominant (by omega) v₁) μ ≠ 0 → μ ∈ S) :
    (∑ μ ∈ S, (classicalChar r hr (soEvenAlcoveToWt v₁)
        (soEvenAlcove_dominant (by omega) v₁) μ : ℂ) *
        qZeta (1 / (soEvenModulus r k : ℝ)) ^
          soEvenInner4 μ.1 (2 • soEvenAlcoveToWt v₂ + soEvenFourRho r).1) *
      soEvenSMatrix r k (soEvenUnit r k) v₂ =
      star (soEvenSMatrix r k v₁ v₂) := by
  let m := soEvenModulus r k
  have hm_pos : 0 < m := soEvenModulus_pos hr
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hw₁ : soEvenDominant r (soEvenAlcoveToWt v₁) := soEvenAlcove_dominant (by omega) v₁
  have heval := classicalChar_eval_weylSum hr m (soEvenAlcoveToWt v₁) hw₁ S hS
    (soEvenTwiceShifted r k v₂)
  have hsum_eq :
      ∑ μ ∈ S, (classicalChar r hr (soEvenAlcoveToWt v₁) hw₁ μ : ℂ) *
          qZeta (1 / (m : ℝ)) ^
            soEvenInner4 μ.1 (2 • soEvenAlcoveToWt v₂ + soEvenFourRho r).1 =
        ∑ μ ∈ S, (classicalChar r hr (soEvenAlcoveToWt v₁) hw₁ μ : ℂ) *
          Complex.exp (Complex.I * Real.pi *
            (∑ a : Fin r, (μ.1 a : ℂ) * (soEvenTwiceShifted r k v₂ a : ℂ)) / (2 * (m : ℂ))) := by
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    congr 1
    rw [qZeta_zpow_inner4_two_add_fourRho]
    congr 1
    have hshift : ∀ a : Fin r,
        ((soEvenAlcoveToWt v₂ + soEvenTwoRho r).1 a : ℂ) = (soEvenTwiceShifted r k v₂ a : ℂ) :=
      fun a ↦ by rw [soEvenAlcoveToWt_add_twoRho]
    simp_rw [hshift]
    push_cast
    field_simp [hm0]
  rw [hsum_eq]
  have h2ρ : soEvenTwiceShifted r k (soEvenUnit r k) = (soEvenTwoRho r).1 := by
    funext a
    rw [soEvenTwiceShifted_def, soEvenUnit_val, Pi.zero_apply, zero_add, soEvenTwoRho_val]
  have hv1shift : (soEvenAlcoveToWt v₁ + soEvenTwoRho r).1 = soEvenTwiceShifted r k v₁ := by
    funext a; exact soEvenAlcoveToWt_add_twoRho v₁ a
  let C : ℂ := Complex.I ^ (r * (r - 1)) /
    (2 * (((m : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ))
  have hkp12 : soEvenSMatrixKP r k v₁ v₂ =
      C * soEvenWeylSum r m (soEvenTwiceShifted r k v₂) (soEvenTwiceShifted r k v₁) := by
    rw [soEvenSMatrixKP_symm, soEvenSMatrixKP_eq_weylSum hr]
  have hkp02 : soEvenSMatrixKP r k (soEvenUnit r k) v₂ =
      C * soEvenWeylSum r m (soEvenTwiceShifted r k v₂) (soEvenTwoRho r).1 := by
    rw [soEvenSMatrixKP_symm, soEvenSMatrixKP_eq_weylSum hr, h2ρ]
  obtain ⟨d₀, hd₀, h00⟩ := soEvenSMatrixKP_unit_left_eq_real_pos hr (soEvenUnit r k)
  obtain ⟨d₂, hd₂, h02⟩ := soEvenSMatrixKP_unit_left_eq_real_pos hr v₂
  have hstar00 : star (soEvenSMatrixKP r k (soEvenUnit r k) (soEvenUnit r k)) =
      soEvenSMatrixKP r k (soEvenUnit r k) (soEvenUnit r k) := by
    rw [h00, Complex.star_def, Complex.conj_ofReal]
  have hstar02 : star (soEvenSMatrixKP r k (soEvenUnit r k) v₂) =
      soEvenSMatrixKP r k (soEvenUnit r k) v₂ := by
    rw [h02, Complex.star_def, Complex.conj_ofReal]
  rw [soEvenSMatrix_def, soEvenSMatrix_def, star_div₀, hstar00, ← hstar02, hkp02, hkp12,
    star_mul, star_mul, ← hv1shift]
  have hmul : (∑ μ ∈ S, (classicalChar r hr (soEvenAlcoveToWt v₁) hw₁ μ : ℂ) *
        Complex.exp (Complex.I * Real.pi *
          (∑ a : Fin r, (μ.1 a : ℂ) * (soEvenTwiceShifted r k v₂ a : ℂ)) / (2 * (m : ℂ)))) *
      (star (soEvenWeylSum r m (soEvenTwiceShifted r k v₂) (soEvenTwoRho r).1) * star C) =
      star (soEvenWeylSum r m (soEvenTwiceShifted r k v₂)
        (soEvenAlcoveToWt v₁ + soEvenTwoRho r).1) * star C := by
    calc _ = ((∑ μ ∈ S, (classicalChar r hr (soEvenAlcoveToWt v₁) hw₁ μ : ℂ) *
              Complex.exp (Complex.I * Real.pi *
                (∑ a : Fin r, (μ.1 a : ℂ) * (soEvenTwiceShifted r k v₂ a : ℂ)) /
                  (2 * (m : ℂ)))) *
            star (soEvenWeylSum r m (soEvenTwiceShifted r k v₂) (soEvenTwoRho r).1)) * star C := by
          ring
      _ = star (soEvenWeylSum r m (soEvenTwiceShifted r k v₂)
            (soEvenAlcoveToWt v₁ + soEvenTwoRho r).1) * star C := by rw [heval]
  rw [mul_div_assoc', hmul]

/-- **Exact Kac--Peterson quantum dimension**: the quantum dimension of $L(v)$ at $t = 1 / m$
equals the positive real normalized $S$-matrix entry `soEvenSMatrix r k (soEvenUnit r k) v`. -/
theorem classicalChar_qdim_alcove_eq_sMatrix {r k : ℕ} (hr : 4 ≤ r) (v : soEvenAlcove r k)
    (S : Finset (SoEvenWt r))
    (hS : ∀ μ, classicalChar r hr (soEvenAlcoveToWt v)
      (soEvenAlcove_dominant (by omega) v) μ ≠ 0 → μ ∈ S) :
    ∑ μ ∈ S, (classicalChar r hr (soEvenAlcoveToWt v)
        (soEvenAlcove_dominant (by omega) v) μ : ℂ) *
        qZeta (1 / (soEvenModulus r k : ℝ)) ^ soEvenInner4 μ.1 (soEvenFourRho r).1 =
      soEvenSMatrix r k (soEvenUnit r k) v := by
  have h := classicalChar_alcove_eval_eq_sMatrix hr v (soEvenUnit r k) S hS
  have h00 : soEvenSMatrix r k (soEvenUnit r k) (soEvenUnit r k) = 1 := by
    rw [soEvenSMatrix_def, div_self (soEvenSMatrixKP_unit_unit_ne_zero hr)]
  have hreal : star (soEvenSMatrix r k v (soEvenUnit r k)) =
      soEvenSMatrix r k (soEvenUnit r k) v := by
    rw [soEvenSMatrix_symm]
    obtain ⟨d, _, hd⟩ := soEvenSMatrix_unit_left_eq_real_pos hr v
    rw [hd, Complex.star_def, Complex.conj_ofReal]
  have hwt0 : soEvenAlcoveToWt (soEvenUnit r k) = 0 := by
    apply Subtype.ext; exact soEvenUnit_val r k
  rw [h00, mul_one, hreal, hwt0, smul_zero, zero_add] at h
  exact h

/-! ### Section 2: Ribbon Twist and Minuscule Central Characters -/

/-- Ribbon twist eigenvalue $\theta_w(t) = \zeta(t)^{\langle w, w + 4\rho \rangle_4}$ on a
highest-weight module of weight `w : SoEvenWt r`. -/
noncomputable def twistVal (r : ℕ) (w : SoEvenWt r) (t : ℝ) : ℂ :=
  qZeta t ^ soEvenInner4 w.1 (w + soEvenFourRho r).1

@[simp] lemma twistVal_zero (r : ℕ) (t : ℝ) : twistVal r 0 t = 1 := by
  simp [twistVal]

/-- Minuscule central character eigenvalue $\chi_G(w, t)$ of the partial trace of the double
braiding with a minuscule representation `G` on a highest-weight module of weight `w`. -/
noncomputable def centralChar (r : ℕ) (G : MinusculeRep r) (w : SoEvenWt r) (t : ℝ) : ℂ :=
  ∑ p : G.idx, qZeta t ^ soEvenInner4 (G.wt p).1 (2 • w + soEvenFourRho r).1

/-- Trigonometric formula for the vector central character $\chi_V(w, t)$. -/
theorem centralChar_vecRep {r : ℕ} (hr : 2 ≤ r) (w : SoEvenWt r) (t : ℝ) :
    centralChar r (vecRep r hr) w t =
      2 * ∑ a : Fin r, (Real.cos (Real.pi * t * ((w + soEvenTwoRho r).1 a : ℝ)) : ℂ) := by
  rw [centralChar]
  change (∑ p : Fin r ⊕ Fin r, _) = _
  rw [Fintype.sum_sum_type, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hin_l : soEvenInner4 ((vecRep r hr).wt (.inl a)).1 (2 • w + soEvenFourRho r).1 =
      4 * (w + soEvenTwoRho r).1 a := by
    rw [soEvenInner4_eq]
    have hterm : ∀ b : Fin r, ((vecRep r hr).wt (.inl a)).1 b * (2 • w + soEvenFourRho r).1 b =
        if b = a then 4 * (w + soEvenTwoRho r).1 a else 0 := fun b ↦ by
      rw [show ((vecRep r hr).wt (.inl a)).1 b = (vecWt r (.inl a)).1 b from rfl, vecWt_inl_val,
        two_smul_add_fourRho_val]
      split_ifs with hba
      · subst hba; ring
      · ring
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hin_r : soEvenInner4 ((vecRep r hr).wt (.inr a)).1 (2 • w + soEvenFourRho r).1 =
      -(4 * (w + soEvenTwoRho r).1 a) := by
    rw [soEvenInner4_eq]
    have hterm : ∀ b : Fin r, ((vecRep r hr).wt (.inr a)).1 b * (2 • w + soEvenFourRho r).1 b =
        if b = a then -(4 * (w + soEvenTwoRho r).1 a) else 0 := fun b ↦ by
      rw [show ((vecRep r hr).wt (.inr a)).1 b = (vecWt r (.inr a)).1 b from rfl, vecWt_inr_val,
        two_smul_add_fourRho_val]
      split_ifs with hba
      · subst hba; ring
      · ring
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hin_l, hin_r, qZeta_zpow_eq_exp, qZeta_zpow_eq_exp, Complex.ofReal_cos, Complex.cos]
  push_cast
  set c : ℂ := (((w.1 + (soEvenTwoRho r).1) a : ℤ) : ℂ)
  have h1 : 4 * c * Real.pi * Complex.I * (t : ℂ) / 4 =
      Real.pi * (t : ℂ) * c * Complex.I := by ring
  have h2 : -(4 * c) * Real.pi * Complex.I * (t : ℂ) / 4 =
      -(Real.pi * (t : ℂ) * c) * Complex.I := by ring
  rw [h1, h2]; ring

private lemma spin_centralChar_term {r : ℕ} (hr : 2 ≤ r) (parity : Bool)
    (s : SpinIdx r parity) (w : SoEvenWt r) (t : ℝ) :
    qZeta t ^ soEvenInner4 ((spinRep r hr parity).wt s).1 (2 • w + soEvenFourRho r).1 =
      ∏ a : Fin r, Complex.exp (Complex.I * Real.pi * (t : ℂ) *
        ((boolSign (s.1 a) : ℂ) * ((w + soEvenTwoRho r).1 a : ℂ)) / 2) := by
  rw [qZeta_zpow_inner4_two_add_fourRho, ← Complex.exp_sum]
  congr 1
  rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show ((spinRep r hr parity).wt s).1 a = (spinWt r parity s).1 a from rfl, spinWt_val]
  ring

private lemma sum_spinIdx_add {r : ℕ} (f : (Fin r → Bool) → ℂ) :
    (∑ s : SpinIdx r false, f s.1) + (∑ s : SpinIdx r true, f s.1) =
      ∑ s : Fin r → Bool, f s := by
  classical
  let P : (Fin r → Bool) → Prop :=
    fun s ↦ ((Finset.univ.filter fun a ↦ s a).card % 2 == 1) = false
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) P]
  congr 1
  · refine Finset.sum_bij (fun s _ ↦ s.1) (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun s hs ↦ ⟨⟨s, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  · refine Finset.sum_bij (fun s _ ↦ s.1)
      (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [P]; rw [s.2]; decide⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun s hs ↦ ⟨⟨s, by
        have h := (Finset.mem_filter.mp hs).2
        cases hval : ((Finset.univ.filter fun a ↦ s a).card % 2 == 1) <;> simp_all [P]⟩,
        Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma sum_spinIdx_sub {r : ℕ} (f : (Fin r → Bool) → ℂ) :
    (∑ s : SpinIdx r false, f s.1) - (∑ s : SpinIdx r true, f s.1) =
      ∑ s : Fin r → Bool, (∏ a : Fin r, (boolSign (s a) : ℂ)) * f s := by
  have hpos : ∀ s : SpinIdx r false, (∏ a : Fin r, (boolSign (s.1 a) : ℂ)) = 1 := fun s ↦ by
    have hev : Even (Finset.univ.filter fun a ↦ s.1 a).card := by
      have h := s.2
      rw [Nat.even_iff]
      by_contra hne
      have h1 : (Finset.univ.filter fun a ↦ s.1 a).card % 2 = 1 := by omega
      simp [h1] at h
    exact prod_boolSign_of_even hev
  have hneg : ∀ s : SpinIdx r true, (∏ a : Fin r, (boolSign (s.1 a) : ℂ)) = -1 := fun s ↦ by
    have hodd : Odd (Finset.univ.filter fun a ↦ s.1 a).card := by
      have h := s.2
      rw [Nat.odd_iff]
      by_contra hne
      have h0 : (Finset.univ.filter fun a ↦ s.1 a).card % 2 = 0 := by omega
      simp [h0] at h
    exact prod_boolSign_of_odd hodd
  rw [← sum_spinIdx_add (fun s ↦ (∏ a : Fin r, (boolSign (s a) : ℂ)) * f s), sub_eq_add_neg]
  congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ by rw [hpos s, one_mul]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by rw [hneg s, neg_one_mul]

/-- Cosine product formula for $\chi_{S_+}(w, t) + \chi_{S_-}(w, t)$. -/
theorem centralChar_spinPos_add_spinNeg {r : ℕ} (hr : 2 ≤ r) (w : SoEvenWt r) (t : ℝ) :
    centralChar r (spinPosRep r hr) w t + centralChar r (spinNegRep r hr) w t =
      ∏ a : Fin r,
        ((2 * Real.cos (Real.pi * t * ((w + soEvenTwoRho r).1 a : ℝ) / 2) : ℝ) : ℂ) := by
  rw [centralChar, centralChar]
  let f : (Fin r → Bool) → ℂ := fun s ↦ ∏ a : Fin r, Complex.exp (Complex.I * Real.pi * (t : ℂ) *
    ((boolSign (s a) : ℂ) * ((w + soEvenTwoRho r).1 a : ℂ)) / 2)
  have hpos : ∑ p : (spinPosRep r hr).idx,
        qZeta t ^ soEvenInner4 ((spinPosRep r hr).wt p).1 (2 • w + soEvenFourRho r).1 =
      ∑ s : SpinIdx r false, f s.1 :=
    Finset.sum_congr rfl fun s _ ↦ spin_centralChar_term hr false s w t
  have hneg : ∑ p : (spinNegRep r hr).idx,
        qZeta t ^ soEvenInner4 ((spinNegRep r hr).wt p).1 (2 • w + soEvenFourRho r).1 =
      ∑ s : SpinIdx r true, f s.1 :=
    Finset.sum_congr rfl fun s _ ↦ spin_centralChar_term hr true s w t
  rw [hpos, hneg, sum_spinIdx_add f]
  dsimp only [f]
  rw [← Fintype.prod_sum (fun a b ↦ Complex.exp (Complex.I * Real.pi * (t : ℂ) *
    ((boolSign b : ℂ) * ((w + soEvenTwoRho r).1 a : ℂ)) / 2))]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_bool, boolSign_true, boolSign_false]
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_cos, Complex.cos]
  push_cast
  set c : ℂ := (((w.1 + (soEvenTwoRho r).1) a : ℤ) : ℂ)
  have h1 : Complex.I * Real.pi * (t : ℂ) * c / 2 =
      Real.pi * (t : ℂ) * c / 2 * Complex.I := by ring
  have h2 : Complex.I * Real.pi * (t : ℂ) * -c / 2 =
      -(Real.pi * (t : ℂ) * c / 2 * Complex.I) := by ring
  rw [h1, h2]; ring

/-- Sine product formula for $\chi_{S_+}(w, t) - \chi_{S_-}(w, t)$. -/
theorem centralChar_spinPos_sub_spinNeg {r : ℕ} (hr : 2 ≤ r) (w : SoEvenWt r) (t : ℝ) :
    centralChar r (spinPosRep r hr) w t - centralChar r (spinNegRep r hr) w t =
      ∏ a : Fin r,
        (2 * Complex.I *
          (Real.sin (Real.pi * t * ((w + soEvenTwoRho r).1 a : ℝ) / 2) : ℂ)) := by
  rw [centralChar, centralChar]
  let f : (Fin r → Bool) → ℂ := fun s ↦ ∏ a : Fin r, Complex.exp (Complex.I * Real.pi * (t : ℂ) *
    ((boolSign (s a) : ℂ) * ((w + soEvenTwoRho r).1 a : ℂ)) / 2)
  have hpos : ∑ p : (spinPosRep r hr).idx,
        qZeta t ^ soEvenInner4 ((spinPosRep r hr).wt p).1 (2 • w + soEvenFourRho r).1 =
      ∑ s : SpinIdx r false, f s.1 :=
    Finset.sum_congr rfl fun s _ ↦ spin_centralChar_term hr false s w t
  have hneg : ∑ p : (spinNegRep r hr).idx,
        qZeta t ^ soEvenInner4 ((spinNegRep r hr).wt p).1 (2 • w + soEvenFourRho r).1 =
      ∑ s : SpinIdx r true, f s.1 :=
    Finset.sum_congr rfl fun s _ ↦ spin_centralChar_term hr true s w t
  rw [hpos, hneg, sum_spinIdx_sub f]
  dsimp only [f]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun a b ↦ (boolSign b : ℂ) * Complex.exp (Complex.I * Real.pi * (t : ℂ) *
    ((boolSign b : ℂ) * ((w + soEvenTwoRho r).1 a : ℂ)) / 2))]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_bool, boolSign_true, boolSign_false]
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, Complex.ofReal_sin, Complex.sin]
  push_cast
  set c : ℂ := (((w.1 + (soEvenTwoRho r).1) a : ℤ) : ℂ)
  have h1 : Complex.I * Real.pi * (t : ℂ) * c / 2 =
      Real.pi * (t : ℂ) * c / 2 * Complex.I := by ring
  have h2 : Complex.I * Real.pi * (t : ℂ) * -c / 2 =
      -(Real.pi * (t : ℂ) * c / 2 * Complex.I) := by ring
  rw [h1, h2]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp [Complex.I_ne_zero]
  ring_nf; rw [hI]; ring

/-! ### Section 3: Exact Central-Character Separation on $(0, 1 / m]$ -/

private lemma soEvenDominant_le_coords {r : ℕ} {w : SoEvenWt r} (hw : soEvenDominant r w) :
    ∀ a b : Fin r, a < b → |w.1 b| ≤ w.1 a := by
  have hstep : ∀ (i : Fin r) (hi : i.1 + 1 < r), w.1 ⟨i.1 + 1, hi⟩ ≤ w.1 i := fun i hi ↦ by
    have h4 := soEvenInner4_simpleRoot (by omega : 2 ≤ r) w i
    have hnn : 0 ≤ soEvenCartanPair r w i := hw i
    have hsum : soEvenInner4 w.1 (soEvenSimpleRoot r i).1 =
        2 * (w.1 i - w.1 ⟨i.1 + 1, hi⟩) := by
      rw [soEvenInner4_eq]
      have hvec : ∀ a : Fin r, (soEvenSimpleRoot r i).1 a =
          (if a.1 = i.1 then 2 else 0) - (if a.1 = i.1 + 1 then 2 else 0) := fun a ↦ by
        change (if i.1 + 1 < r then _ else _) = _
        simp only [hi, ↓reduceIte]
      simp_rw [hvec, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
      have h1 : (∑ a : Fin r, if a.1 = i.1 then w.1 a * 2 else 0) = w.1 i * 2 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hbi; simp [Fin.ext_iff.not.mp hbi]
        · simp
      have h2 : (∑ a : Fin r, if a.1 = i.1 + 1 then w.1 a * 2 else 0) =
          w.1 ⟨i.1 + 1, hi⟩ * 2 := by
        rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
        · simp
        · intro b _ hb
          have hne : b.1 ≠ i.1 + 1 := fun h' ↦ hb (Fin.ext h')
          simp [hne]
        · simp
      rw [h1, h2]; ring
    omega
  have hmono : ∀ a b : Fin r, a.1 ≤ b.1 → w.1 b ≤ w.1 a := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing b with
    | zero =>
      have : a = b := Fin.ext (by omega)
      rw [this]
    | succ d ih =>
      have hlt : a.1 + d < r := by omega
      have h1 := ih ⟨a.1 + d, hlt⟩ (by dsimp; omega) (by dsimp)
      have h2 := hstep ⟨a.1 + d, hlt⟩ (by dsimp; omega)
      have hbeq : b = ⟨a.1 + d + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hbeq]
      exact h2.trans h1
  have hlast : ∀ hr : 2 ≤ r, -w.1 ⟨r - 1, by omega⟩ ≤ w.1 ⟨r - 2, by omega⟩ := fun hr ↦ by
    let last : Fin r := ⟨r - 1, by omega⟩
    have h4 := soEvenInner4_simpleRoot hr w last
    have hnn : 0 ≤ soEvenCartanPair r w last := hw last
    have hnl : ¬ (last.1 + 1 < r) := by dsimp [last]; omega
    have hsum : soEvenInner4 w.1 (soEvenSimpleRoot r last).1 =
        2 * (w.1 ⟨r - 2, by omega⟩ + w.1 ⟨r - 1, by omega⟩) := by
      rw [soEvenInner4_eq]
      have hvec : ∀ a : Fin r, (soEvenSimpleRoot r last).1 a =
          (if a.1 = r - 2 then 2 else 0) + (if a.1 = r - 1 then 2 else 0) := fun a ↦ by
        change (if last.1 + 1 < r then _ else _) = _
        simp only [hnl, ↓reduceIte]
      simp_rw [hvec, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
      have h1 : (∑ a : Fin r, if a.1 = r - 2 then w.1 a * 2 else 0) =
          w.1 ⟨r - 2, by omega⟩ * 2 := by
        rw [Finset.sum_eq_single ⟨r - 2, by omega⟩]
        · simp
        · intro b _ hb
          have hne : b.1 ≠ r - 2 := fun h' ↦ hb (Fin.ext h')
          simp [hne]
        · simp
      have h2 : (∑ a : Fin r, if a.1 = r - 1 then w.1 a * 2 else 0) =
          w.1 ⟨r - 1, by omega⟩ * 2 := by
        rw [Finset.sum_eq_single ⟨r - 1, by omega⟩]
        · simp
        · intro b _ hb
          have hne : b.1 ≠ r - 1 := fun h' ↦ hb (Fin.ext h')
          simp [hne]
        · simp
      rw [h1, h2]; ring
    omega
  intro a b hab
  have hr2 : 2 ≤ r := by
    have : a.1 < b.1 := hab
    omega
  rw [abs_le]
  refine ⟨?_, hmono a b (le_of_lt hab)⟩
  have h1 : -w.1 ⟨r - 1, by omega⟩ ≤ w.1 a :=
    (hlast hr2).trans (hmono a ⟨r - 2, by omega⟩ (by
      have : a.1 < b.1 := hab
      dsimp; omega))
  by_cases hb : b.1 = r - 1
  · have hbeq : b = ⟨r - 1, by omega⟩ := Fin.ext hb
    rw [hbeq]; linarith
  · have hb2 : b.1 ≤ r - 2 := by omega
    have hnonneg : 0 ≤ w.1 ⟨r - 2, by omega⟩ := by
      have h1' := hmono ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩ (by dsimp; omega)
      have h2' := hlast hr2
      omega
    have hwb : 0 ≤ w.1 b := hnonneg.trans (hmono b ⟨r - 2, by omega⟩ hb2)
    have hwa : 0 ≤ w.1 a := hwb.trans (hmono a b (le_of_lt hab))
    linarith

private lemma alcove_shifted_abs_le {r k : ℕ} (w : soEvenAlcove r k) {a b : Fin r} (hab : a < b) :
    |(soEvenAlcoveToWt w + soEvenTwoRho r).1 b| + 2 ≤
      (soEvenAlcoveToWt w + soEvenTwoRho r).1 a := by
  have hle : |w.1 b| ≤ w.1 a := w.2.2.2.1 a b hab
  have ha : (soEvenAlcoveToWt w + soEvenTwoRho r).1 a = w.1 a + 2 * ((r : ℤ) - 1 - (a.1 : ℤ)) := by
    rw [soEvenAlcoveToWt_add_twoRho, soEvenTwiceShifted_def]
  have hb : (soEvenAlcoveToWt w + soEvenTwoRho r).1 b = w.1 b + 2 * ((r : ℤ) - 1 - (b.1 : ℤ)) := by
    rw [soEvenAlcoveToWt_add_twoRho, soEvenTwiceShifted_def]
  have hab' : a.1 < b.1 := hab
  have hwa : 0 ≤ w.1 a := (abs_nonneg _).trans hle
  rw [ha, hb]
  have h1 : w.1 b ≤ |w.1 b| := le_abs_self _
  have h2 : -w.1 b ≤ |w.1 b| := neg_le_abs _
  have h3 : (b.1 : ℤ) ≤ (r : ℤ) - 1 := by omega
  have h4 : (a.1 : ℤ) + 1 ≤ (b.1 : ℤ) := by omega
  have habs : |w.1 b + 2 * ((r : ℤ) - 1 - (b.1 : ℤ))| + 2 ≤
      w.1 a + 2 * ((r : ℤ) - 1 - (a.1 : ℤ)) := by
    rw [← sub_nonneg]
    by_cases hsign : 0 ≤ w.1 b + 2 * ((r : ℤ) - 1 - (b.1 : ℤ))
    · rw [abs_of_nonneg hsign]; linarith
    · rw [abs_of_neg (not_le.mp hsign)]; linarith
  exact habs

private lemma vecShift_twist_ratio {r : ℕ} (w : SoEvenWt r) (σ : ℤ) (hσ : σ * σ = 1) (i : Fin r)
    (δ : SoEvenWt r) (hδ : ∀ a : Fin r, δ.1 a = if a = i then 2 * σ else 0) :
    soEvenInner4 (w + δ).1 ((w + δ) + soEvenFourRho r).1 -
      soEvenInner4 w.1 (w + soEvenFourRho r).1 =
        4 * (σ * (w + soEvenTwoRho r).1 i + 1) := by
  rw [soEvenInner4_eq, soEvenInner4_eq, ← Finset.sum_sub_distrib]
  have hterm : ∀ a : Fin r,
      (w + δ).1 a * ((w + δ) + soEvenFourRho r).1 a - w.1 a * (w + soEvenFourRho r).1 a =
        if a = i then 4 * (σ * (w + soEvenTwoRho r).1 i + 1) else 0 := fun a ↦ by
    simp only [AddSubgroup.coe_add, Pi.add_apply, hδ a, soEvenFourRho_val, soEvenTwoRho_val]
    split_ifs with hai
    · subst hai
      calc (w.1 a + 2 * σ) * (w.1 a + 2 * σ + 4 * ((r : ℤ) - 1 - (a.1 : ℤ))) -
            w.1 a * (w.1 a + 4 * ((r : ℤ) - 1 - (a.1 : ℤ)))
          = 4 * σ * (w.1 a + 2 * ((r : ℤ) - 1 - (a.1 : ℤ))) + 4 * (σ * σ) := by ring
        _ = 4 * (σ * (w.1 a + 2 * ((r : ℤ) - 1 - (a.1 : ℤ))) + 1) := by rw [hσ]; ring
    · ring
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma qParam_zpow_eq_one_iff_exists_even {t : ℝ} {d : ℤ} :
    qParam t ^ d = 1 ↔ ∃ n : ℤ, (d : ℝ) * t = 2 * (n : ℝ) := by
  rw [qParam_zpow_eq_exp, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hmul : (((d : ℝ) * t : ℝ) : ℂ) * (Real.pi * Complex.I) =
        ((2 * (n : ℝ) : ℝ) : ℂ) * (Real.pi * Complex.I) := by
      push_cast
      calc (d : ℂ) * (t : ℂ) * (Real.pi * Complex.I)
          = (d : ℂ) * Real.pi * Complex.I * (t : ℂ) := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        _ = 2 * (n : ℂ) * (Real.pi * Complex.I) := by ring
    have hne : (Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero hpi Complex.I_ne_zero
    exact Complex.ofReal_injective (mul_right_cancel₀ hne hmul)
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hc : (((d : ℝ) * t : ℝ) : ℂ) = ((2 * (n : ℝ) : ℝ) : ℂ) := congrArg Complex.ofReal hn
    push_cast at hc
    calc (d : ℂ) * Real.pi * Complex.I * (t : ℂ)
        = ((d : ℂ) * (t : ℂ)) * (Real.pi * Complex.I) := by ring
      _ = (2 * (n : ℂ)) * (Real.pi * Complex.I) := by rw [hc]
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := by ring

/-- **Vector Pieri central-character separation**: for every rank $r \ge 4$, level $k \ge 1$,
alcove weight $w \in P_+^k(\mathfrak{so}_{2r})$, parameter $t \in (0, 1 / (k + 2r - 2)]$, and
distinct weights $p \ne q$ of the vector representation $V$, the triple
`(twistVal, centralChar spinPosRep, centralChar spinNegRep)` separates $w + \mathrm{wt}(p)$ from
$w + \mathrm{wt}(q)$. -/
theorem vecPieri_central_sep {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k)
    (w : soEvenAlcove r k) {t : ℝ} (ht : t ∈ Set.Ioc 0 (1 / (soEvenModulus r k : ℝ)))
    {p q : (vecRep r (by omega)).idx} (hpq : p ≠ q) :
    let u₁ := soEvenAlcoveToWt w + (vecRep r (by omega)).wt p
    let u₂ := soEvenAlcoveToWt w + (vecRep r (by omega)).wt q
    twistVal r u₁ t ≠ twistVal r u₂ t ∨
      centralChar r (spinPosRep r (by omega)) u₁ t ≠
        centralChar r (spinPosRep r (by omega)) u₂ t ∨
      centralChar r (spinNegRep r (by omega)) u₁ t ≠
        centralChar r (spinNegRep r (by omega)) u₂ t := by
  dsimp only
  by_contra h
  push Not at h
  rcases h with ⟨htw, hsp, hsn⟩
  let m := soEvenModulus r k
  have hm_pos : 0 < m := soEvenModulus_pos hr
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have ht_pos : 0 < t := ht.1
  have ht_le : t ≤ 1 / (m : ℝ) := ht.2
  let x : Fin r → ℤ := (soEvenAlcoveToWt w + soEvenTwoRho r).1
  have hx_strict : ∀ a b : Fin r, a < b → |x b| + 2 ≤ x a := fun a b hab ↦
    alcove_shifted_abs_le w hab
  have hx_ge2 : ∀ a : Fin r, a.1 < r - 1 → 2 ≤ x a := fun a ha ↦ by
    have hlt : a < ⟨r - 1, by omega⟩ := by change a.1 < r - 1; exact ha
    have hle := hx_strict a ⟨r - 1, by omega⟩ hlt
    have habs : 0 ≤ |x ⟨r - 1, by omega⟩| := abs_nonneg _
    omega
  have hx01 : x ⟨0, by omega⟩ + x ⟨1, by omega⟩ ≤ 2 * (m : ℤ) - 2 := by
    have h0 : x ⟨0, by omega⟩ = w.1 ⟨0, by omega⟩ + 2 * ((r : ℤ) - 1) := by
      dsimp only [x]; rw [soEvenAlcoveToWt_add_twoRho, soEvenTwiceShifted_def]; ring
    have h1 : x ⟨1, by omega⟩ = w.1 ⟨1, by omega⟩ + 2 * ((r : ℤ) - 2) := by
      dsimp only [x]; rw [soEvenAlcoveToWt_add_twoRho, soEvenTwiceShifted_def]; ring
    have hwk := w.2.2.2.2 (by omega : 1 < r)
    have hm_int : (m : ℤ) = (k : ℤ) + 2 * (r : ℤ) - 2 := by
      dsimp only [m]; rw [soEvenModulus_def]; omega
    omega
  have hx1_ge4 : 4 ≤ x ⟨1, by omega⟩ := by
    have hlt1 : (⟨1, by omega⟩ : Fin r) < ⟨r - 2, by omega⟩ := by change 1 < r - 2; omega
    have h1 := hx_strict ⟨1, by omega⟩ ⟨r - 2, by omega⟩ hlt1
    have h2 := hx_ge2 ⟨r - 2, by omega⟩ (by dsimp; omega)
    have h3 : x ⟨r - 2, by omega⟩ ≤ |x ⟨r - 2, by omega⟩| := le_abs_self _
    omega
  have hx0_lt_2m : x ⟨0, by omega⟩ < 2 * (m : ℤ) := by omega
  have hx0_pos : 0 < x ⟨0, by omega⟩ := by
    have := hx_ge2 ⟨0, by omega⟩ (by dsimp; omega); omega
  have hx_ge1_lt_m : ∀ a : Fin r, 1 ≤ a.1 → |x a| < (m : ℤ) := fun a ha ↦ by
    have hle1 : |x a| ≤ x ⟨1, by omega⟩ := by
      by_cases ha1 : a.1 = 1
      · have heq : a = ⟨1, by omega⟩ := Fin.ext ha1
        rw [heq, abs_of_nonneg (by omega)]
      · have hlt : (⟨1, by omega⟩ : Fin r) < a := by change 1 < a.1; omega
        have := hx_strict ⟨1, by omega⟩ a hlt
        omega
    have h01' : x ⟨1, by omega⟩ + 2 ≤ x ⟨0, by omega⟩ := by
      have hlt : (⟨0, by omega⟩ : Fin r) < ⟨1, by omega⟩ := by change 0 < 1; omega
      have h1 := hx_strict ⟨0, by omega⟩ ⟨1, by omega⟩ hlt
      have h2 : x ⟨1, by omega⟩ ≤ |x ⟨1, by omega⟩| := le_abs_self _
      omega
    omega
  let toSC : Fin r ⊕ Fin r → ℤ × Fin r
    | .inl i => (1, i)
    | .inr i => (-1, i)
  have hsc_sq : ∀ s : Fin r ⊕ Fin r, (toSC s).1 * (toSC s).1 = 1 := by
    intro s; cases s <;> norm_num [toSC]
  have hsc_wt : ∀ (s : Fin r ⊕ Fin r) (a : Fin r),
      ((vecRep r (by omega)).wt s).1 a = if a = (toSC s).2 then 2 * (toSC s).1 else 0 := by
    intro s a
    cases s with
    | inl i =>
      change (vecWt r (.inl i)).1 a = _
      rw [vecWt_inl_val]; simp [toSC]
    | inr i =>
      change (vecWt r (.inr i)).1 a = _
      rw [vecWt_inr_val]; simp [toSC]
  have hsc_inj : Function.Injective toSC := by
    intro a b h
    cases a <;> cases b <;> simp only [toSC, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h ⊢
    · exact h.2
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact h.2
  let σ₁ := (toSC p).1
  let i₁ := (toSC p).2
  let σ₂ := (toSC q).1
  let i₂ := (toSC q).2
  have hp_wt : ∀ a : Fin r, ((vecRep r (by omega)).wt p).1 a = if a = i₁ then 2 * σ₁ else 0 :=
    hsc_wt p
  have hq_wt : ∀ a : Fin r, ((vecRep r (by omega)).wt q).1 a = if a = i₂ then 2 * σ₂ else 0 :=
    hsc_wt q
  have hdiff_exp :
      soEvenInner4 (soEvenAlcoveToWt w + (vecRep r (by omega)).wt p).1
          ((soEvenAlcoveToWt w + (vecRep r (by omega)).wt p) + soEvenFourRho r).1 -
        soEvenInner4 (soEvenAlcoveToWt w + (vecRep r (by omega)).wt q).1
          ((soEvenAlcoveToWt w + (vecRep r (by omega)).wt q) + soEvenFourRho r).1 =
        4 * (σ₁ * x i₁ - σ₂ * x i₂) := by
    have h1 := vecShift_twist_ratio (soEvenAlcoveToWt w) σ₁ (hsc_sq p) i₁
      ((vecRep r (by omega)).wt p) hp_wt
    have h2 := vecShift_twist_ratio (soEvenAlcoveToWt w) σ₂ (hsc_sq q) i₂
      ((vecRep r (by omega)).wt q) hq_wt
    linarith
  have hqparam1 : qParam t ^ (σ₁ * x i₁ - σ₂ * x i₂) = 1 := by
    rw [← qZeta_zpow_four_mul, ← hdiff_exp, zpow_sub₀ (qZeta_ne_zero t)]
    have htw' : qZeta t ^ soEvenInner4 (soEvenAlcoveToWt w + (vecRep r (by omega)).wt p).1
          ((soEvenAlcoveToWt w + (vecRep r (by omega)).wt p) + soEvenFourRho r).1 =
        qZeta t ^ soEvenInner4 (soEvenAlcoveToWt w + (vecRep r (by omega)).wt q).1
          ((soEvenAlcoveToWt w + (vecRep r (by omega)).wt q) + soEvenFourRho r).1 := htw
    rw [htw', div_self (zpow_ne_zero _ (qZeta_ne_zero t))]
  obtain ⟨n, hn⟩ := qParam_zpow_eq_one_iff_exists_even.mp hqparam1
  by_cases hij : i₁ = i₂
  · have hσ_ne : σ₁ ≠ σ₂ := fun hσ ↦ hpq (hsc_inj (Prod.ext hσ hij))
    have hσ_neg : σ₂ = -σ₁ := by
      cases p <;> cases q <;> simp [σ₁, σ₂, toSC] at hσ_ne ⊢
    have hD : σ₁ * x i₁ - σ₂ * x i₂ = 2 * σ₁ * x i₁ := by rw [hij, hσ_neg]; ring
    rw [hD] at hn
    have hnt : (σ₁ : ℝ) * (x i₁ : ℝ) * t = (n : ℝ) := by
      push_cast at hn; linarith
    by_cases hi0 : i₁.1 = 0
    · have hi0eq : i₁ = ⟨0, by omega⟩ := Fin.ext hi0
      have hxi1_pos : (0 : ℝ) < (x i₁ : ℝ) := by exact_mod_cast (hi0eq ▸ hx0_pos)
      have hnt_abs : |(n : ℝ)| < 2 := by
        rw [← hnt, abs_mul, abs_mul]
        have hσ1 : |(σ₁ : ℝ)| = 1 := by cases p <;> simp [σ₁, toSC]
        rw [hσ1, one_mul, abs_of_pos ht_pos, abs_of_pos hxi1_pos]
        have hlt2m : (x i₁ : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (hi0eq ▸ hx0_lt_2m)
        calc (x i₁ : ℝ) * t ≤ (x i₁ : ℝ) * (1 / (m : ℝ)) :=
              mul_le_mul_of_nonneg_left ht_le hxi1_pos.le
          _ < (2 * (m : ℝ)) * (1 / (m : ℝ)) :=
              mul_lt_mul_of_pos_right hlt2m (one_div_pos.mpr hm_rpos)
          _ = 2 := by field_simp [hm_rpos.ne']
      have hnt_pos : 0 < |(n : ℝ)| := by
        rw [← hnt, abs_mul, abs_mul]
        have hσ1 : |(σ₁ : ℝ)| = 1 := by cases p <;> simp [σ₁, toSC]
        rw [hσ1, one_mul, abs_of_pos ht_pos]
        exact mul_pos (abs_pos.mpr hxi1_pos.ne') ht_pos
      have hn_abs1 : |n| = 1 := by
        have hlt2 : |n| < 2 := by exact_mod_cast hnt_abs
        have hpos0 : 0 < |n| := by exact_mod_cast hnt_pos
        omega
      have hx0t : (x i₁ : ℝ) * t = 1 := by
        have habs : |(x i₁ : ℝ) * t| = 1 := by
          have hσ1 : |(σ₁ : ℝ)| = 1 := by cases p <;> simp [σ₁, toSC]
          calc |(x i₁ : ℝ) * t| = |(σ₁ : ℝ)| * |(x i₁ : ℝ) * t| := by rw [hσ1, one_mul]
            _ = |(σ₁ : ℝ) * (x i₁ : ℝ) * t| := by rw [← abs_mul, mul_assoc]
            _ = |(n : ℝ)| := by rw [hnt]
            _ = 1 := by exact_mod_cast hn_abs1
        rw [abs_of_pos (mul_pos hxi1_pos ht_pos)] at habs
        exact habs
      have hadd_eq :
          centralChar r (spinPosRep r (by omega))
              (soEvenAlcoveToWt w + (vecRep r (by omega)).wt p) t +
            centralChar r (spinNegRep r (by omega))
              (soEvenAlcoveToWt w + (vecRep r (by omega)).wt p) t =
            centralChar r (spinPosRep r (by omega))
              (soEvenAlcoveToWt w + (vecRep r (by omega)).wt q) t +
            centralChar r (spinNegRep r (by omega))
              (soEvenAlcoveToWt w + (vecRep r (by omega)).wt q) t := by
        rw [hsp, hsn]
      rw [centralChar_spinPos_add_spinNeg, centralChar_spinPos_add_spinNeg] at hadd_eq
      have hneg_prod :
          (∏ a : Fin r, ((2 * Real.cos (Real.pi * t *
              (((soEvenAlcoveToWt w + (vecRep r (by omega)).wt p + soEvenTwoRho r).1 a : ℝ)) /
                2) : ℝ) : ℂ)) =
          -(∏ a : Fin r, ((2 * Real.cos (Real.pi * t *
              (((soEvenAlcoveToWt w + (vecRep r (by omega)).wt q + soEvenTwoRho r).1 a : ℝ)) /
                2) : ℝ) : ℂ)) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₁),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₁), ← neg_mul]
        congr 1
        · have hy1 : (((soEvenAlcoveToWt w + (vecRep r (by omega)).wt p +
              soEvenTwoRho r).1 i₁ : ℤ) : ℝ) = (x i₁ : ℝ) + 2 * (σ₁ : ℝ) := by
            have h1 := hp_wt i₁
            simp only [AddSubgroup.coe_add, Pi.add_apply, h1, ↓reduceIte]
            dsimp only [x]; simp only [AddSubgroup.coe_add, Pi.add_apply]; push_cast; ring
          have hy2 : (((soEvenAlcoveToWt w + (vecRep r (by omega)).wt q +
              soEvenTwoRho r).1 i₁ : ℤ) : ℝ) = (x i₁ : ℝ) - 2 * (σ₁ : ℝ) := by
            have h2 := hq_wt i₁
            rw [← hij] at h2
            simp only [AddSubgroup.coe_add, Pi.add_apply, h2, ↓reduceIte, hσ_neg]
            dsimp only [x]; simp only [AddSubgroup.coe_add, Pi.add_apply]; push_cast; ring
          rw [hy1, hy2]
          have hang1 : Real.pi * t * ((x i₁ : ℝ) + 2 * (σ₁ : ℝ)) / 2 =
              Real.pi / 2 + Real.pi * t * (σ₁ : ℝ) := by
            have : Real.pi * t * (x i₁ : ℝ) = Real.pi := by
              calc Real.pi * t * (x i₁ : ℝ) = Real.pi * ((x i₁ : ℝ) * t) := by ring
                _ = Real.pi * 1 := by rw [hx0t]
                _ = Real.pi := mul_one _
            linarith
          have hang2 : Real.pi * t * ((x i₁ : ℝ) - 2 * (σ₁ : ℝ)) / 2 =
              Real.pi / 2 - Real.pi * t * (σ₁ : ℝ) := by
            have : Real.pi * t * (x i₁ : ℝ) = Real.pi := by
              calc Real.pi * t * (x i₁ : ℝ) = Real.pi * ((x i₁ : ℝ) * t) := by ring
                _ = Real.pi * 1 := by rw [hx0t]
                _ = Real.pi := mul_one _
            linarith
          rw [hang1, hang2, Real.cos_add, Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
          push_cast; ring
        · refine Finset.prod_congr rfl fun a ha ↦ ?_
          have hne : a ≠ i₁ := (Finset.mem_erase.mp ha).1
          have h1 := hp_wt a
          have h2 := hq_wt a
          rw [← hij] at h2
          simp only [AddSubgroup.coe_add, Pi.add_apply, h1, h2, hne, ↓reduceIte]
      have hprod_ne :
          (∏ a : Fin r, ((2 * Real.cos (Real.pi * t *
              (((soEvenAlcoveToWt w + (vecRep r (by omega)).wt p + soEvenTwoRho r).1 a : ℝ)) /
                2) : ℝ) : ℂ)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro a _
        refine Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero ?_)
        by_cases hai : a = i₁
        · rw [hai]
          have hy1 : (((soEvenAlcoveToWt w + (vecRep r (by omega)).wt p +
              soEvenTwoRho r).1 i₁ : ℤ) : ℝ) = (x i₁ : ℝ) + 2 * (σ₁ : ℝ) := by
            have h1 := hp_wt i₁
            simp only [AddSubgroup.coe_add, Pi.add_apply, h1, ↓reduceIte]
            dsimp only [x]; simp only [AddSubgroup.coe_add, Pi.add_apply]; push_cast; ring
          rw [hy1]
          have hang1 : Real.pi * t * ((x i₁ : ℝ) + 2 * (σ₁ : ℝ)) / 2 =
              Real.pi / 2 + Real.pi * t * (σ₁ : ℝ) := by
            have : Real.pi * t * (x i₁ : ℝ) = Real.pi := by
              calc Real.pi * t * (x i₁ : ℝ) = Real.pi * ((x i₁ : ℝ) * t) := by ring
                _ = Real.pi * 1 := by rw [hx0t]
                _ = Real.pi := mul_one _
            linarith
          rw [hang1, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
          simp only [zero_mul, one_mul, zero_sub, neg_ne_zero]
          have hltpi : Real.pi * t < Real.pi := by
            have hm2 : (1 : ℝ) < (m : ℝ) := by
              have : 1 < m := by dsimp only [m]; rw [soEvenModulus_def]; omega
              exact_mod_cast this
            have ht1 : t < 1 := lt_of_le_of_lt ht_le (by rw [div_lt_one hm_rpos]; exact hm2)
            nlinarith [Real.pi_pos]
          have hpos_sin : 0 < Real.sin (Real.pi * t) :=
            Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht_pos) hltpi
          cases p <;> simp [σ₁, toSC, Real.sin_neg, hpos_sin.ne']
        · have hy : (((soEvenAlcoveToWt w + (vecRep r (by omega)).wt p +
              soEvenTwoRho r).1 a : ℤ) : ℝ) = (x a : ℝ) := by
            have h1 := hp_wt a
            simp only [AddSubgroup.coe_add, Pi.add_apply, h1, hai, ↓reduceIte, add_zero]
            rfl
          rw [hy]
          have ha1 : 1 ≤ a.1 := by
            by_contra hlt1
            exact hai (hi0eq.symm ▸ Fin.ext (by omega))
          have hxm : |(x a : ℝ)| < (m : ℝ) := by exact_mod_cast hx_ge1_lt_m a ha1
          have hang_lt : |Real.pi * t * (x a : ℝ) / 2| < Real.pi / 2 := by
            rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_mul, abs_mul,
              abs_of_pos Real.pi_pos, abs_of_pos ht_pos]
            have htx : t * |(x a : ℝ)| < 1 := by
              calc t * |(x a : ℝ)| ≤ (1 / (m : ℝ)) * |(x a : ℝ)| := by
                    nlinarith [abs_nonneg (x a : ℝ)]
                _ < (1 / (m : ℝ)) * (m : ℝ) :=
                    mul_lt_mul_of_pos_left hxm (one_div_pos.mpr hm_rpos)
                _ = 1 := one_div_mul_cancel hm_rpos.ne'
            have hpi2 : 0 < Real.pi / 2 := half_pos Real.pi_pos
            nlinarith [Real.pi_pos]
          rcases abs_lt.mp hang_lt with ⟨hlo, hhi⟩
          exact (Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩).ne'
      have h2zero : (2 : ℂ) * (∏ a : Fin r, ((2 * Real.cos (Real.pi * t *
          (((soEvenAlcoveToWt w + (vecRep r (by omega)).wt p + soEvenTwoRho r).1 a : ℝ)) /
            2) : ℝ) : ℂ)) = 0 := by linear_combination hadd_eq + hneg_prod
      exact hprod_ne ((mul_eq_zero.mp h2zero).resolve_left two_ne_zero)
    · have hi1 : 1 ≤ i₁.1 := by omega
      have hxm : |(x i₁ : ℝ)| < (m : ℝ) := by exact_mod_cast hx_ge1_lt_m i₁ hi1
      have hn_lt1 : |(n : ℝ)| < 1 := by
        rw [← hnt, abs_mul, abs_mul]
        have hσ1 : |(σ₁ : ℝ)| = 1 := by cases p <;> simp [σ₁, toSC]
        rw [hσ1, one_mul, abs_of_pos ht_pos]
        calc |(x i₁ : ℝ)| * t ≤ |(x i₁ : ℝ)| * (1 / (m : ℝ)) := by nlinarith [abs_nonneg (x i₁ : ℝ)]
          _ < (m : ℝ) * (1 / (m : ℝ)) :=
            mul_lt_mul_of_pos_right hxm (one_div_pos.mpr hm_rpos)
          _ = 1 := mul_one_div_cancel hm_rpos.ne'
      have hn0 : n = 0 := by
        have h1 : |n| < 1 := by exact_mod_cast hn_lt1
        rcases abs_lt.mp h1 with ⟨hlo, hhi⟩
        omega
      have hxi0 : x i₁ = 0 := by
        rw [hn0, Int.cast_zero] at hnt
        have hσne : (σ₁ : ℝ) ≠ 0 := by cases p <;> norm_num [σ₁, toSC]
        have h0 : (x i₁ : ℝ) = 0 := by
          rcases mul_eq_zero.mp hnt with h1 | h2
          · exact (mul_eq_zero.mp h1).resolve_left hσne
          · exact absurd h2 ht_pos.ne'
        exact_mod_cast h0
      have hir1 : i₁.1 = r - 1 := by
        by_contra hne
        have := hx_ge2 i₁ (by omega)
        omega
      have hsub_eq :
          centralChar r (spinPosRep r (by omega))
              (soEvenAlcoveToWt w + (vecRep r (by omega)).wt p) t -
            centralChar r (spinNegRep r (by omega))
              (soEvenAlcoveToWt w + (vecRep r (by omega)).wt p) t =
            centralChar r (spinPosRep r (by omega))
              (soEvenAlcoveToWt w + (vecRep r (by omega)).wt q) t -
            centralChar r (spinNegRep r (by omega))
              (soEvenAlcoveToWt w + (vecRep r (by omega)).wt q) t := by
        rw [hsp, hsn]
      rw [centralChar_spinPos_sub_spinNeg, centralChar_spinPos_sub_spinNeg] at hsub_eq
      have hneg_prod :
          (∏ a : Fin r, (2 * Complex.I * (Real.sin (Real.pi * t *
              (((soEvenAlcoveToWt w + (vecRep r (by omega)).wt p + soEvenTwoRho r).1 a : ℝ)) /
                2) : ℂ))) =
          -(∏ a : Fin r, (2 * Complex.I * (Real.sin (Real.pi * t *
              (((soEvenAlcoveToWt w + (vecRep r (by omega)).wt q + soEvenTwoRho r).1 a : ℝ)) /
                2) : ℂ))) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₁),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₁), ← neg_mul]
        congr 1
        · have hy1 : (((soEvenAlcoveToWt w + (vecRep r (by omega)).wt p +
              soEvenTwoRho r).1 i₁ : ℤ) : ℝ) = 2 * (σ₁ : ℝ) := by
            have h1 := hp_wt i₁
            simp only [AddSubgroup.coe_add, Pi.add_apply, h1, ↓reduceIte]
            have hx0' : w.1 i₁ + (soEvenTwoRho r).1 i₁ = 0 := hxi0
            have heq : (w.1 i₁ + 2 * σ₁ + (soEvenTwoRho r).1 i₁ : ℤ) = 2 * σ₁ := by omega
            exact_mod_cast heq
          have hy2 : (((soEvenAlcoveToWt w + (vecRep r (by omega)).wt q +
              soEvenTwoRho r).1 i₁ : ℤ) : ℝ) = -(2 * (σ₁ : ℝ)) := by
            have h2 := hq_wt i₁
            rw [← hij] at h2
            simp only [AddSubgroup.coe_add, Pi.add_apply, h2, ↓reduceIte, hσ_neg]
            have hx0' : w.1 i₁ + (soEvenTwoRho r).1 i₁ = 0 := hxi0
            have heq : (w.1 i₁ + 2 * -σ₁ + (soEvenTwoRho r).1 i₁ : ℤ) = -(2 * σ₁) := by omega
            exact_mod_cast heq
          rw [hy1, hy2]
          have hang : Real.pi * t * -(2 * (σ₁ : ℝ)) / 2 = -(Real.pi * t * (2 * (σ₁ : ℝ)) / 2) := by
            ring
          rw [hang, Real.sin_neg]; push_cast; ring
        · refine Finset.prod_congr rfl fun a ha ↦ ?_
          have hne : a ≠ i₁ := (Finset.mem_erase.mp ha).1
          have h1 := hp_wt a
          have h2 := hq_wt a
          rw [← hij] at h2
          simp only [AddSubgroup.coe_add, Pi.add_apply, h1, h2, hne, ↓reduceIte]
      have hprod_ne :
          (∏ a : Fin r, (2 * Complex.I * (Real.sin (Real.pi * t *
              (((soEvenAlcoveToWt w + (vecRep r (by omega)).wt p + soEvenTwoRho r).1 a : ℝ)) /
                2) : ℂ))) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro a _
        refine mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
          (Complex.ofReal_ne_zero.mpr ?_)
        by_cases hai : a = i₁
        · rw [hai]
          have hy1 : (((soEvenAlcoveToWt w + (vecRep r (by omega)).wt p +
              soEvenTwoRho r).1 i₁ : ℤ) : ℝ) = 2 * (σ₁ : ℝ) := by
            have h1 := hp_wt i₁
            simp only [AddSubgroup.coe_add, Pi.add_apply, h1, ↓reduceIte]
            have hx0' : w.1 i₁ + (soEvenTwoRho r).1 i₁ = 0 := hxi0
            have heq : (w.1 i₁ + 2 * σ₁ + (soEvenTwoRho r).1 i₁ : ℤ) = 2 * σ₁ := by omega
            exact_mod_cast heq
          rw [hy1]
          have hang : Real.pi * t * (2 * (σ₁ : ℝ)) / 2 = (σ₁ : ℝ) * (Real.pi * t) := by ring
          rw [hang]
          have hm2 : (1 : ℝ) < (m : ℝ) := by
            have : 1 < m := by dsimp only [m]; rw [soEvenModulus_def]; omega
            exact_mod_cast this
          have hltpi : Real.pi * t < Real.pi := by
            have ht1 : t < 1 := lt_of_le_of_lt ht_le (by rw [div_lt_one hm_rpos]; exact hm2)
            nlinarith [Real.pi_pos]
          have hpos_sin : 0 < Real.sin (Real.pi * t) :=
            Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht_pos) hltpi
          cases p <;> simp [σ₁, toSC, Real.sin_neg, hpos_sin.ne']
        · have hy : (((soEvenAlcoveToWt w + (vecRep r (by omega)).wt p +
              soEvenTwoRho r).1 a : ℤ) : ℝ) = (x a : ℝ) := by
            have h1 := hp_wt a
            simp only [AddSubgroup.coe_add, Pi.add_apply, h1, hai, ↓reduceIte, add_zero]
            rfl
          rw [hy]
          have ha_lt : a.1 < r - 1 := by
            by_contra hge
            exact hai (Fin.ext (by omega))
          have hxa_pos : (0 : ℝ) < (x a : ℝ) := by
            have := hx_ge2 a ha_lt; exact_mod_cast (by omega : 0 < x a)
          have hxa_lt : (x a : ℝ) < 2 * (m : ℝ) := by
            by_cases ha0 : a.1 = 0
            · have : a = ⟨0, by omega⟩ := Fin.ext ha0
              rw [this]; exact_mod_cast hx0_lt_2m
            · have := hx_ge1_lt_m a (by omega)
              have hle : x a ≤ |x a| := le_abs_self _
              exact_mod_cast (by omega : x a < 2 * (m : ℤ))
          have hpos_ang : 0 < Real.pi * t * (x a : ℝ) / 2 := by
            positivity
          have hlt_ang : Real.pi * t * (x a : ℝ) / 2 < Real.pi := by
            have htx : t * (x a : ℝ) < 2 := by
              calc t * (x a : ℝ) ≤ (1 / (m : ℝ)) * (x a : ℝ) := by nlinarith
                _ < (1 / (m : ℝ)) * (2 * (m : ℝ)) :=
                  mul_lt_mul_of_pos_left hxa_lt (one_div_pos.mpr hm_rpos)
                _ = 2 := by field_simp [hm_rpos.ne']
            nlinarith [Real.pi_pos]
          exact (Real.sin_pos_of_pos_of_lt_pi hpos_ang hlt_ang).ne'
      have h2zero : (2 : ℂ) * (∏ a : Fin r, (2 * Complex.I * (Real.sin (Real.pi * t *
          (((soEvenAlcoveToWt w + (vecRep r (by omega)).wt p + soEvenTwoRho r).1 a : ℝ)) /
            2) : ℂ))) = 0 := by linear_combination hsub_eq + hneg_prod
      exact hprod_ne ((mul_eq_zero.mp h2zero).resolve_left two_ne_zero)
  · have hD_lt : |σ₁ * x i₁ - σ₂ * x i₂| < 2 * (m : ℤ) := by
      have hσ1 : |σ₁| = 1 := by cases p <;> simp [σ₁, toSC]
      have hσ2 : |σ₂| = 1 := by cases q <;> simp [σ₂, toSC]
      have htri : |σ₁ * x i₁ - σ₂ * x i₂| ≤ |x i₁| + |x i₂| := by
        calc |σ₁ * x i₁ - σ₂ * x i₂|
            ≤ |σ₁ * x i₁| + |σ₂ * x i₂| := abs_sub _ _
          _ = |σ₁| * |x i₁| + |σ₂| * |x i₂| := by rw [abs_mul, abs_mul]
          _ = |x i₁| + |x i₂| := by rw [hσ1, hσ2, one_mul, one_mul]
      have hsum_le : |x i₁| + |x i₂| ≤ x ⟨0, by omega⟩ + x ⟨1, by omega⟩ := by
        have hord : ∀ u v : Fin r, u < v → |x u| + |x v| ≤ x ⟨0, by omega⟩ + x ⟨1, by omega⟩ := by
          intro u v huv
          have hu_le : |x u| ≤ x ⟨0, by omega⟩ := by
            by_cases hu0 : u.1 = 0
            · have : u = ⟨0, by omega⟩ := Fin.ext hu0
              rw [this, abs_of_pos hx0_pos]
            · have := hx_strict ⟨0, by omega⟩ u (by change 0 < u.1; omega)
              omega
          have hv_le : |x v| ≤ x ⟨1, by omega⟩ := by
            have hv1 : 1 ≤ v.1 := by have : u.1 < v.1 := huv; omega
            by_cases hv1' : v.1 = 1
            · have : v = ⟨1, by omega⟩ := Fin.ext hv1'
              rw [this, abs_of_nonneg (by omega)]
            · have := hx_strict ⟨1, by omega⟩ v (by change 1 < v.1; omega)
              omega
          omega
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hord i₁ i₂ hlt
        · rw [add_comm]; exact hord i₂ i₁ hgt
      omega
    have hn_lt : |(n : ℝ)| < 1 := by
      have h2n : |2 * (n : ℝ)| < 2 := by
        rw [← hn, abs_mul, abs_of_pos ht_pos]
        have hD_r : |((σ₁ * x i₁ - σ₂ * x i₂ : ℤ) : ℝ)| < 2 * (m : ℝ) := by exact_mod_cast hD_lt
        calc |((σ₁ * x i₁ - σ₂ * x i₂ : ℤ) : ℝ)| * t
            ≤ |((σ₁ * x i₁ - σ₂ * x i₂ : ℤ) : ℝ)| * (1 / (m : ℝ)) := by
              nlinarith [abs_nonneg ((σ₁ * x i₁ - σ₂ * x i₂ : ℤ) : ℝ)]
          _ < (2 * (m : ℝ)) * (1 / (m : ℝ)) :=
              mul_lt_mul_of_pos_right hD_r (one_div_pos.mpr hm_rpos)
          _ = 2 := by field_simp [hm_rpos.ne']
      rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h2n
      linarith
    have hn0 : n = 0 := by
      have h1 : |n| < 1 := by exact_mod_cast hn_lt
      rcases abs_lt.mp h1 with ⟨hlo, hhi⟩
      omega
    have hD0 : σ₁ * x i₁ - σ₂ * x i₂ = 0 := by
      rw [hn0, Int.cast_zero, mul_zero] at hn
      have : ((σ₁ * x i₁ - σ₂ * x i₂ : ℤ) : ℝ) = 0 := (mul_eq_zero.mp hn).resolve_right ht_pos.ne'
      exact_mod_cast this
    have habs_eq : |x i₁| = |x i₂| := by
      have h1 : σ₁ * x i₁ = σ₂ * x i₂ := sub_eq_zero.mp hD0
      have h2 := congrArg abs h1
      have hσ1 : |σ₁| = 1 := by cases p <;> simp [σ₁, toSC]
      have hσ2 : |σ₂| = 1 := by cases q <;> simp [σ₂, toSC]
      rw [abs_mul, abs_mul, hσ1, hσ2, one_mul, one_mul] at h2
      exact h2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h1 := hx_strict i₁ i₂ hlt
      have h2 : x i₁ ≤ |x i₁| := le_abs_self _
      omega
    · have h1 := hx_strict i₂ i₁ hgt
      have h2 : x i₂ ≤ |x i₂| := le_abs_self _
      omega

private lemma spinPieri_char_form {r : ℕ} (hr : 4 ≤ r) (s₁ s₂ : Bool)
    {μ : SoEvenWt r}
    (hμ : μ ∈ pieriSet r ((spinRep r (by omega) s₁).wt (spinRep r (by omega) s₁).pMax)
      (spinRep r (by omega) s₂)) :
    ∃ d : ℕ, d ≤ r ∧
      (r - d) % 2 = (if xor s₁ s₂ then 1 else 0) ∧
      (∀ a : Fin r, a.1 < r - 1 → μ.1 a = if a.1 < d then 2 else 0) ∧
      (μ.1 ⟨r - 1, by omega⟩ = if d = r then (if s₁ then -2 else 2) else 0) ∧
      ∀ t : ℝ, centralChar r (vecRep r (by omega)) μ t =
        2 * ((∑ n ∈ Finset.range (r + 1), (Real.cos (2 * Real.pi * t * (n : ℝ)) : ℂ)) -
          (Real.cos (2 * Real.pi * t * ((r - d : ℕ) : ℝ)) : ℂ)) := by
  classical
  rcases mem_pieriSet_iff.mp hμ with ⟨hdom, q, hq⟩
  have hmax : ∀ a : Fin r,
      ((spinRep r (by omega) s₁).wt (spinRep r (by omega) s₁).pMax).1 a =
        boolSign (s₁ && decide (a.1 = r - 1)) := fun a ↦ by
    change (spinWt r s₁ (spinPMax r (by omega) s₁)).1 a = _
    rw [spinWt_val, spinPMax_val]
  have hμ_val : ∀ a : Fin r,
      μ.1 a = boolSign (s₁ && decide (a.1 = r - 1)) + boolSign (q.1 a) := fun a ↦ by
    rw [← hq, AddSubgroup.coe_add, Pi.add_apply, hmax a]
    exact congrArg (boolSign (s₁ && decide (a.1 = r - 1)) + ·) (spinWt_val s₂ q a)
  have hμ_lt : ∀ a : Fin r, a.1 < r - 1 → μ.1 a = if q.1 a then 0 else 2 := fun a ha ↦ by
    rw [hμ_val a]
    have hne : a.1 ≠ r - 1 := by omega
    simp only [hne, decide_false, Bool.and_false, boolSign_false]
    cases q.1 a <;> decide
  have hμ_last : μ.1 ⟨r - 1, by omega⟩ =
      if s₁ then (if q.1 ⟨r - 1, by omega⟩ then -2 else 0)
      else (if q.1 ⟨r - 1, by omega⟩ then 0 else 2) := by
    rw [hμ_val ⟨r - 1, by omega⟩]
    simp only [decide_true, Bool.and_true]
    cases s₁ <;> cases q.1 ⟨r - 1, by omega⟩ <;> decide
  have hcoords := soEvenDominant_le_coords hdom
  let Z : Finset (Fin r) := Finset.univ.filter fun a ↦ μ.1 a ≠ 0
  let d : ℕ := Z.card
  have hd_le : d ≤ r := by
    calc d ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
      _ = r := Fintype.card_fin r
  have hprefix : ∀ a b : Fin r, a < b → μ.1 b ≠ 0 → μ.1 a ≠ 0 := fun a b hab hnb ↦ by
    have hle := hcoords a b hab
    have habs : 0 < |μ.1 b| := abs_pos.mpr hnb
    omega
  have hZ_eq : Z = Finset.univ.filter fun a : Fin r ↦ a.1 < d := by
    by_contra hne
    have hex : ∃ a : Fin r, a ∈ Z ∧ d ≤ a.1 := by
      by_contra hall
      push Not at hall
      have hsub : Z ⊆ Finset.univ.filter fun a : Fin r ↦ a.1 < d := fun a ha ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, hall a ha⟩
      have hcard : (Finset.univ.filter fun a : Fin r ↦ a.1 < d).card = d := by
        have hbij : (Finset.univ.filter fun a : Fin r ↦ a.1 < d).card = (Finset.range d).card :=
          Finset.card_bij (fun a _ ↦ a.1)
            (fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun n hn ↦ ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hd_le⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]))
    obtain ⟨a, haZ, hda⟩ := hex
    have hsub : Finset.univ.filter (fun x : Fin r ↦ x.1 ≤ a.1) ⊆ Z := fun x hx ↦ by
      have hxle : x.1 ≤ a.1 := (Finset.mem_filter.mp hx).2
      by_cases hxa : x = a
      · rwa [hxa]
      · have hlt : x < a := by change x.1 < a.1; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
          hprefix x a hlt (Finset.mem_filter.mp haZ).2⟩
    have hcard_le := Finset.card_le_card hsub
    have hcard_a : (Finset.univ.filter fun x : Fin r ↦ x.1 ≤ a.1).card = a.1 + 1 := by
      have hbij : (Finset.univ.filter fun x : Fin r ↦ x.1 ≤ a.1).card =
          (Finset.range (a.1 + 1)).card :=
        Finset.card_bij (fun x _ ↦ x.1)
          (fun x hx ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2))
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun n hn ↦ ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.mp hn)⟩,
            rfl⟩)
      rw [hbij, Finset.card_range]
    rw [hcard_a] at hcard_le
    omega
  have hmemZ : ∀ a : Fin r, μ.1 a ≠ 0 ↔ a.1 < d := fun a ↦ by
    have := Finset.ext_iff.mp hZ_eq a
    simpa only [Z, Finset.mem_filter, Finset.mem_univ, true_and] using this
  have hlt_eq : ∀ a : Fin r, a.1 < r - 1 → μ.1 a = if a.1 < d then 2 else 0 := fun a ha ↦ by
    have hv := hμ_lt a ha
    by_cases had : a.1 < d
    · have hne0 : μ.1 a ≠ 0 := (hmemZ a).mpr had
      simp only [had, ↓reduceIte]
      cases hq' : q.1 a with
      | true => rw [hq'] at hv; exact absurd (by simpa using hv) hne0
      | false => rw [hq'] at hv; simpa using hv
    · have heq0 : μ.1 a = 0 := not_not.mp (fun h ↦ had ((hmemZ a).mp h))
      simp only [had, ↓reduceIte]; exact heq0
  have hlast_eq : μ.1 ⟨r - 1, by omega⟩ = if d = r then (if s₁ then -2 else 2) else 0 := by
    by_cases hdr : d = r
    · have hne0 : μ.1 ⟨r - 1, by omega⟩ ≠ 0 := (hmemZ ⟨r - 1, by omega⟩).mpr (by dsimp; omega)
      simp only [hdr, ↓reduceIte]
      cases hs1 : s₁ <;> cases hq' : q.1 ⟨r - 1, by omega⟩ <;>
        simp only [hs1, hq', Bool.false_eq_true, ↓reduceIte] at hμ_last ⊢
      · exact hμ_last
      · exact absurd hμ_last hne0
      · exact absurd hμ_last hne0
      · exact hμ_last
    · have hnotlt : ¬ (r - 1 < d) := by omega
      have heq0 : μ.1 ⟨r - 1, by omega⟩ = 0 :=
        not_not.mp (fun h ↦ hnotlt ((hmemZ ⟨r - 1, by omega⟩).mp h))
      simp only [hdr, ↓reduceIte]; exact heq0
  have hpar : (r - d) % 2 = (if xor s₁ s₂ then 1 else 0) := by
    let Z0 : Finset (Fin r) := Finset.univ.filter fun a ↦ μ.1 a = 0
    have hZ0_card : Z0.card = r - d := by
      have hcomp : Z0.card + Z.card = r := by
        have h1 := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := fun a : Fin r ↦ μ.1 a = 0) (f := fun _ ↦ (1 : ℕ))
        simpa [Z0, Z, Fintype.card_fin] using h1
      omega
    have hq_par : (Finset.univ.filter fun a : Fin r ↦ q.1 a).card % 2 = if s₂ then 1 else 0 := by
      have hq2 := q.2
      rcases Nat.mod_two_eq_zero_or_one (Finset.univ.filter fun a : Fin r ↦ q.1 a).card with
        h0 | h1
      · rw [h0] at hq2 ⊢
        have hs2 : s₂ = false := hq2.symm
        rw [hs2]; rfl
      · rw [h1] at hq2 ⊢
        have hs2 : s₂ = true := hq2.symm
        rw [hs2]; rfl
    let last : Fin r := ⟨r - 1, by omega⟩
    have hlt_iff : ∀ a : Fin r, a ≠ last → (μ.1 a = 0 ↔ q.1 a = true) := fun a ha ↦ by
      have halt : a.1 < r - 1 := by
        by_contra hge
        exact ha (Fin.ext (by dsimp [last]; omega))
      rw [hμ_lt a halt]
      cases q.1 a <;> simp
    cases hs1 : s₁ with
    | false =>
      have hZ0_eq : Z0 = Finset.univ.filter fun a : Fin r ↦ q.1 a := by
        ext a
        simp only [Z0, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases ha : a = last
        · rw [ha, hμ_last, hs1]; cases q.1 last <;> simp
        · exact hlt_iff a ha
      rw [← hZ0_card, hZ0_eq, hq_par]; cases s₂ <;> simp
    | true =>
      have hlast_iff : μ.1 last = 0 ↔ q.1 last = false := by
        rw [hμ_last, hs1]; cases q.1 last <;> simp
      have hrest : (Z0.erase last) = (Finset.univ.filter fun a : Fin r ↦ q.1 a).erase last := by
        ext a
        simp only [Z0, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, h0⟩; exact ⟨hne, (hlt_iff a hne).mp h0⟩
        · rintro ⟨hne, hq'⟩; exact ⟨hne, (hlt_iff a hne).mpr hq'⟩
      have hcard_diff : (Z0.card + (Finset.univ.filter fun a : Fin r ↦ q.1 a).card) % 2 = 1 := by
        cases hql : q.1 last with
        | true =>
          have hmemQ : last ∈ Finset.univ.filter fun a : Fin r ↦ q.1 a :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hql⟩
          have hnotZ : last ∉ Z0 := by
            simp only [Z0, Finset.mem_filter, Finset.mem_univ, true_and, hlast_iff, hql]
            decide
          have h1 : Z0.card = (Z0.erase last).card := by rw [Finset.erase_eq_of_notMem hnotZ]
          have h2 := Finset.card_erase_add_one hmemQ
          rw [h1, hrest]; omega
        | false =>
          have hnotQ : last ∉ Finset.univ.filter fun a : Fin r ↦ q.1 a := by
            simp [hql]
          have hmemZ : last ∈ Z0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast_iff.mpr hql⟩
          have h1 := Finset.card_erase_add_one hmemZ
          have h2 : (Finset.univ.filter fun a : Fin r ↦ q.1 a).card =
              ((Finset.univ.filter fun a : Fin r ↦ q.1 a).erase last).card := by
            rw [Finset.erase_eq_of_notMem hnotQ]
          rw [← hrest] at h2; omega
      rw [← hZ0_card]
      by_cases hs2 : s₂ = true
      · simp only [hs2, Bool.xor_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hq_par ⊢
        omega
      · have hs2f : s₂ = false := by cases s₂ <;> simp_all
        simp only [hs2f, Bool.xor_false, Bool.false_eq_true, ↓reduceIte] at hq_par ⊢
        omega
  refine ⟨d, hd_le, hpar, hlt_eq, hlast_eq, fun t ↦ ?_⟩
  rw [centralChar_vecRep]
  congr 1
  let f : Fin r → ℕ := fun a ↦ if a.1 < d then r - a.1 else r - 1 - a.1
  have hcos_eq : ∀ a : Fin r,
      Real.cos (Real.pi * t * ((μ + soEvenTwoRho r).1 a : ℝ)) =
        Real.cos (2 * Real.pi * t * (f a : ℝ)) := fun a ↦ by
    rw [AddSubgroup.coe_add, Pi.add_apply, soEvenTwoRho_val]
    by_cases ha : a.1 < r - 1
    · rw [hlt_eq a ha]
      dsimp only [f]
      by_cases had : a.1 < d
      · simp only [had, ↓reduceIte]
        have heq : (2 + 2 * ((r : ℤ) - 1 - (a.1 : ℤ)) : ℤ) = 2 * ((r - a.1 : ℕ) : ℤ) := by omega
        have heq' : ((2 + 2 * ((r : ℤ) - 1 - (a.1 : ℤ)) : ℤ) : ℝ) = 2 * ((r - a.1 : ℕ) : ℝ) := by
          exact_mod_cast heq
        congr 1; rw [heq']; ring
      · simp only [had, ↓reduceIte]
        have heq : (0 + 2 * ((r : ℤ) - 1 - (a.1 : ℤ)) : ℤ) = 2 * ((r - 1 - a.1 : ℕ) : ℤ) := by
          omega
        have heq' : ((0 + 2 * ((r : ℤ) - 1 - (a.1 : ℤ)) : ℤ) : ℝ) =
            2 * ((r - 1 - a.1 : ℕ) : ℝ) := by exact_mod_cast heq
        congr 1; rw [heq']; ring
    · have haeq : a = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [haeq, hlast_eq]
      dsimp only [f]
      by_cases hdr : d = r
      · have hlt : r - 1 < r := by omega
        simp only [hdr, hlt, ↓reduceIte]
        have hr1 : r - (r - 1) = 1 := by omega
        rw [hr1]
        have h0 : ((r : ℤ) - 1 - ((r - 1 : ℕ) : ℤ)) = 0 := by omega
        cases s₁
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_one, mul_one, h0, mul_zero, add_zero]
          congr 1; push_cast; ring
        · simp only [↓reduceIte, Nat.cast_one, mul_one, h0, mul_zero, add_zero]
          have harg : Real.pi * t * ((-2 : ℤ) : ℝ) = -(2 * Real.pi * t) := by push_cast; ring
          rw [harg, Real.cos_neg]
      · have hnl : ¬ (r - 1 < d) := by omega
        simp only [hdr, hnl, ↓reduceIte]
        have h0 : r - 1 - (r - 1) = 0 := by omega
        have h0z : ((r : ℤ) - 1 - ((r - 1 : ℕ) : ℤ)) = 0 := by omega
        rw [h0, h0z]
        simp only [zero_add, mul_zero, Int.cast_zero, Nat.cast_zero]
  simp_rw [hcos_eq]
  have hsum_er : (∑ a : Fin r, (Real.cos (2 * Real.pi * t * (f a : ℝ)) : ℂ)) =
      ∑ n ∈ (Finset.range (r + 1)).erase (r - d), (Real.cos (2 * Real.pi * t * (n : ℝ)) : ℂ) := by
    refine Finset.sum_bij (fun a _ ↦ f a) (fun a _ ↦ ?_) (fun a b _ _ hab ↦ ?_)
      (fun n hn ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_erase, Finset.mem_range]
      dsimp only [f]
      split_ifs <;> omega
    · dsimp only [f] at hab
      split_ifs at hab <;> exact Fin.ext (by omega)
    · rw [Finset.mem_erase, Finset.mem_range] at hn
      by_cases hlt : n < r - d
      · refine ⟨⟨r - 1 - n, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [f]
        have hnl : ¬ (r - 1 - n < d) := by omega
        simp only [hnl, ↓reduceIte]; omega
      · refine ⟨⟨r - n, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [f]
        have hlt' : r - n < d := by omega
        simp only [hlt', ↓reduceIte]; omega
  rw [hsum_er, Finset.sum_erase_eq_sub (Finset.mem_range.mpr (by omega))]

/-- **Half-spin Pieri central-character separation**: for every rank $r \ge 4$, level $k \ge 1$,
parities $s_1, s_2 \in \mathrm{Bool}$, parameter $t \in (0, 1 / (k + 2r - 2)]$, and distinct
weights $\mu_1 \ne \mu_2$ in the half-spin Pieri set of $S_{s_1} \otimes S_{s_2}$, the vector
central character $\chi_V(\cdot, t)$ separates $\mu_1$ from $\mu_2$. -/
theorem spinPieri_central_sep {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k)
    (s₁ s₂ : Bool) {t : ℝ} (ht : t ∈ Set.Ioc 0 (1 / (soEvenModulus r k : ℝ)))
    {μ₁ μ₂ : SoEvenWt r}
    (h₁ : μ₁ ∈ pieriSet r ((spinRep r (by omega) s₁).wt (spinRep r (by omega) s₁).pMax)
      (spinRep r (by omega) s₂))
    (h₂ : μ₂ ∈ pieriSet r ((spinRep r (by omega) s₁).wt (spinRep r (by omega) s₁).pMax)
      (spinRep r (by omega) s₂))
    (hne : μ₁ ≠ μ₂) :
    centralChar r (vecRep r (by omega)) μ₁ t ≠ centralChar r (vecRep r (by omega)) μ₂ t := by
  obtain ⟨d₁, hd₁, hpar₁, hlt₁, hlast₁, hch₁⟩ := spinPieri_char_form hr s₁ s₂ h₁
  obtain ⟨d₂, hd₂, hpar₂, hlt₂, hlast₂, hch₂⟩ := spinPieri_char_form hr s₁ s₂ h₂
  have hd_ne : d₁ ≠ d₂ := by
    intro heq
    apply hne; apply Subtype.ext; funext a
    by_cases ha : a.1 < r - 1
    · rw [hlt₁ a ha, hlt₂ a ha, heq]
    · have haeq : a = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [haeq, hlast₁, hlast₂, heq]
  intro heq
  rw [hch₁ t, hch₂ t] at heq
  have hcos_c : (Real.cos (2 * Real.pi * t * ((r - d₁ : ℕ) : ℝ)) : ℂ) =
      (Real.cos (2 * Real.pi * t * ((r - d₂ : ℕ) : ℝ)) : ℂ) := by
    linear_combination -heq / 2
  have hcos : Real.cos (2 * Real.pi * t * ((r - d₁ : ℕ) : ℝ)) =
      Real.cos (2 * Real.pi * t * ((r - d₂ : ℕ) : ℝ)) := Complex.ofReal_injective hcos_c
  let n₁ : ℕ := r - d₁
  let n₂ : ℕ := r - d₂
  have hn_ne : n₁ ≠ n₂ := by omega
  have hn_par : n₁ % 2 = n₂ % 2 := hpar₁.trans hpar₂.symm
  have hn1_le : n₁ ≤ r := by omega
  have hn2_le : n₂ ≤ r := by omega
  let m := soEvenModulus r k
  have hm_pos : 0 < m := soEvenModulus_pos hr
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have ht_pos : 0 < t := ht.1
  have ht_le : t ≤ 1 / (m : ℝ) := ht.2
  have hsub0 : Real.cos (2 * Real.pi * t * (n₁ : ℝ)) -
      Real.cos (2 * Real.pi * t * (n₂ : ℝ)) = 0 := sub_eq_zero.mpr hcos
  rw [Real.cos_sub_cos] at hsub0
  rcases mul_eq_zero.mp hsub0 with hleft | hsin_diff
  · have hsin_sum : Real.sin ((2 * Real.pi * t * (n₁ : ℝ) + 2 * Real.pi * t * (n₂ : ℝ)) / 2) = 0 :=
      (mul_eq_zero.mp hleft).resolve_left (by norm_num)
    obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.mp hsin_sum
    have hj_eq : t * ((n₁ : ℝ) + (n₂ : ℝ)) = (j : ℝ) := by
      have hmul : Real.pi * (t * ((n₁ : ℝ) + (n₂ : ℝ))) = Real.pi * (j : ℝ) := by linarith
      exact mul_left_cancel₀ Real.pi_ne_zero hmul
    have hsum_lt_m : n₁ + n₂ < m := by
      have : m = k + 2 * r - 2 := soEvenModulus_def r k
      omega
    have hsum_pos : 0 < n₁ + n₂ := by omega
    have hj_lt : (j : ℝ) < 1 := by
      rw [← hj_eq]
      have hsr : (n₁ : ℝ) + (n₂ : ℝ) < (m : ℝ) := by exact_mod_cast hsum_lt_m
      calc t * ((n₁ : ℝ) + (n₂ : ℝ))
          ≤ (1 / (m : ℝ)) * ((n₁ : ℝ) + (n₂ : ℝ)) := by nlinarith
        _ < (1 / (m : ℝ)) * (m : ℝ) := mul_lt_mul_of_pos_left hsr (one_div_pos.mpr hm_rpos)
        _ = 1 := one_div_mul_cancel hm_rpos.ne'
    have hj_pos : 0 < (j : ℝ) := by
      rw [← hj_eq]
      have hsr : (0 : ℝ) < (n₁ : ℝ) + (n₂ : ℝ) := by exact_mod_cast hsum_pos
      exact mul_pos ht_pos hsr
    have hj_int : j < 1 := by exact_mod_cast hj_lt
    have hj_int_pos : 0 < j := by exact_mod_cast hj_pos
    omega
  · obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.mp hsin_diff
    have hj_eq : t * ((n₁ : ℝ) - (n₂ : ℝ)) = (j : ℝ) := by
      have hmul : Real.pi * (t * ((n₁ : ℝ) - (n₂ : ℝ))) = Real.pi * (j : ℝ) := by linarith
      exact mul_left_cancel₀ Real.pi_ne_zero hmul
    have hdiff_lt_m : |(n₁ : ℤ) - (n₂ : ℤ)| < (m : ℤ) := by
      have : m = k + 2 * r - 2 := soEvenModulus_def r k
      rw [abs_lt]; constructor <;> omega
    have hdiff_pos : 0 < |(n₁ : ℤ) - (n₂ : ℤ)| := abs_pos.mpr (by omega)
    have hj_lt : |(j : ℝ)| < 1 := by
      rw [← hj_eq, abs_mul, abs_of_pos ht_pos]
      have hdr : |((n₁ : ℝ) - (n₂ : ℝ))| < (m : ℝ) := by exact_mod_cast hdiff_lt_m
      calc t * |((n₁ : ℝ) - (n₂ : ℝ))|
          ≤ (1 / (m : ℝ)) * |((n₁ : ℝ) - (n₂ : ℝ))| := by
            nlinarith [abs_nonneg ((n₁ : ℝ) - (n₂ : ℝ))]
        _ < (1 / (m : ℝ)) * (m : ℝ) := mul_lt_mul_of_pos_left hdr (one_div_pos.mpr hm_rpos)
        _ = 1 := one_div_mul_cancel hm_rpos.ne'
    have hj_pos : 0 < |(j : ℝ)| := by
      rw [← hj_eq, abs_mul, abs_of_pos ht_pos]
      have hdr : 0 < |((n₁ : ℝ) - (n₂ : ℝ))| := by exact_mod_cast hdiff_pos
      exact mul_pos ht_pos hdr
    have hj_int : |j| < 1 := by exact_mod_cast hj_lt
    have hj_int_pos : 0 < |j| := by exact_mod_cast hj_pos
    rcases abs_lt.mp hj_int with ⟨hlo, hhi⟩
    have hj0 : j = 0 := by omega
    rw [hj0, abs_zero] at hj_int_pos
    omega

end CategoryTheory

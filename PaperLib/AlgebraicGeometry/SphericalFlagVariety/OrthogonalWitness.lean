module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ParabolicLie
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ClassicalWitness
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ClassicalPoints

/-!
# Type `B_l` and `D_l` Lie-Spherical Double Flag Witnesses

This module proves Lie-level symmetric double-flag sphericity
`t.IsLieSphericalDoubleFlag ht K ({i}ᶜ)` for the orthogonal classical families in the
Littelmann--Stembridge spherical maximal parabolic list over an algebraically closed field `K`
of characteristic zero:
- Type `B_l` (`l ≥ 2`): Bourbaki nodes `1` and `l` (`i = 0` and `i = l - 1`);
- Type `D_l` (`l ≥ 4`): Bourbaki nodes `1`, `l - 1`, and `l`
  (`i = 0`, `i = l - 2`, and `i = l - 1`).

## Main declarations

Under `TauCeti.DynkinType`:
- `isLieSphericalDoubleFlag_B_compl_zero`: sphericity witness for `(B_l, {0}ᶜ)` (`l ≥ 2`).
- `isLieSphericalDoubleFlag_B_compl_last`: sphericity witness for `(B_l, {l - 1}ᶜ)` (`l ≥ 2`).
- `isLieSphericalDoubleFlag_D_compl_zero`: sphericity witness for `(D_l, {0}ᶜ)` (`l ≥ 4`).
- `isLieSphericalDoubleFlag_D_compl_last`: sphericity witness for `(D_l, {l - 1}ᶜ)` (`l ≥ 4`).
- `isLieSphericalDoubleFlag_D_compl_penult`: sphericity witness for `(D_l, {l - 2}ᶜ)` (`l ≥ 4`).
-/

public section

universe u

open scoped Matrix

namespace TauCeti.DynkinType

/-! ### Type `B_l` Classical Witnesses -/

section TypeBWitness

private theorem deltaB_eq_of_ne {l : ℕ} {K : Type u} [Field K] {a : Fin (2 * l + 1)}
    (ha : a.1 ≠ l) : deltaB l K a = 1 := by
  change (if a.1 = l then (2 : K) else 1) = 1
  simp only [eq_false ha, ↓reduceIte]

private theorem deltaB_eq_two {l : ℕ} {K : Type u} [Field K] {a : Fin (2 * l + 1)}
    (ha : a.1 = l) : deltaB l K a = 2 := by
  change (if a.1 = l then (2 : K) else 1) = 2
  simp only [eq_true ha, ↓reduceIte]

private theorem isLieSphericalDoubleFlag_B_of_w0_unip (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (J : Set (Fin (DynkinType.B l).rank))
    (hdeg_anti : ∀ a b : Fin (2 * l + 1), a ≤ b → degB l J b ≤ degB l J a)
    (u : (classicalDatumB l hl).points K)
    (hpeel : ∀ Y : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K,
      Y ∈ soBSubalgebra l K →
      (∀ r s : Fin (2 * l + 1), degB l J r ≤ degB l J s → Y r s = 0) →
      (∀ a b : Fin (2 * l + 1), a ≤ b → degB l J a = degB l J b →
        (toMatB u * Y * toMatB u⁻¹) a b = 0) →
      Y = 0) :
    (DynkinType.B l).IsLieSphericalDoubleFlag hl K J := by
  obtain ⟨w0, hw0⟩ := exists_w0B l hl K
  refine (classicalDatumB l hl).isLieSphericalDoubleFlag_of_nilradical_disjoint K
    (traceBilin_classicalDatumB_nondegenerate l hl K) J w0 (w0 * u) ?_
  intro (Y₁ : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K) hY₁
    (Y₂ : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K) hY₂ hsum
  obtain ⟨_, hY₁_deg⟩ := (mem_map_parabolicNilradical_B_iff l hl K J Y₁).mp hY₁
  obtain ⟨hY₂_so, hY₂_deg⟩ := (mem_map_parabolicNilradical_B_iff l hl K J Y₂).mp hY₂
  obtain ⟨_, hsum_U⟩ := (mem_map_borelNilradical_B_iff l hl K _).mp hsum
  let M : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K := toMatB u * Y₂ * toMatB u⁻¹
  have hfact : ∀ r s : Fin (2 * l + 1), s ≤ r →
      (toMatBHom l hl K w0 * (Y₁ + M) * toMatBHom l hl K w0⁻¹) r s = 0 := by
    intro r s hrs
    have heq : toMatBHom l hl K w0 * (Y₁ + M) * toMatBHom l hl K w0⁻¹ =
        toMatB w0 * Y₁ * toMatB w0⁻¹ + toMatB (w0 * u) * Y₂ * toMatB (w0 * u)⁻¹ := by
      have hwu : toMatB (w0 * u) = toMatB w0 * toMatB u := rfl
      have hwui : toMatB (w0 * u)⁻¹ = toMatB u⁻¹ * toMatB w0⁻¹ := by rw [mul_inv_rev]; rfl
      rw [toMatBHom_apply, toMatBHom_apply, hwu, hwui]
      dsimp only [M]
      rw [mul_add, add_mul]
      simp only [Matrix.mul_assoc]
    rw [heq]
    exact hsum_U r s hrs
  have hlow : ∀ a b : Fin (2 * l + 1), a ≤ b → (Y₁ + M) a b = 0 := fun a b hab ↦
    entry_eq_zero_of_signedPerm_conj_strictUpper hw0 hfact
      (Fin.le_def.mpr (by simp only [involPerm_apply, revB_val]; omega))
  have hY₂_zero : Y₂ = 0 := hpeel Y₂ hY₂_so hY₂_deg fun a b hab hdeg ↦ by
    have h0 := hlow a b hab
    rw [Matrix.add_apply, hY₁_deg a b (le_of_eq hdeg), zero_add] at h0
    exact h0
  refine ⟨?_, hY₂_zero⟩
  have hM0 : M = 0 := by simp [M, hY₂_zero]
  exact eq_zero_of_lower_and_deg hdeg_anti hY₁_deg fun a b hab ↦ by
    simpa [hM0] using hlow a b hab

/-- Over an algebraically closed field `K` of characteristic zero
(`[Field K] [IsAlgClosed K] [CharZero K]`), Bourbaki node `1` (`{⟨0, _⟩}ᶜ`) of type `B_l`
(`l ≥ 2`) is Lie-spherical for the symmetric double flag variety. -/
theorem isLieSphericalDoubleFlag_B_compl_zero (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    (DynkinType.B l).IsLieSphericalDoubleFlag hl K
      ({⟨0, by have := DynkinType.valid_B.mp hl; change 0 < l; omega⟩}ᶜ) := by
  have hl2 : 2 ≤ l := DynkinType.valid_B.mp hl
  let J : Set (Fin (DynkinType.B l).rank) := {⟨0, by change 0 < l; omega⟩}ᶜ
  let e0 : Fin (2 * l + 1) := ⟨0, by omega⟩
  let e1 : Fin (2 * l + 1) := ⟨1, by omega⟩
  let el : Fin (2 * l + 1) := ⟨l, by omega⟩
  let e2l1 : Fin (2 * l + 1) := ⟨2 * l - 1, by omega⟩
  let e2l : Fin (2 * l + 1) := ⟨2 * l, by omega⟩
  have hr0 : revB l e0 = e2l := Fin.ext (by simp only [e0, e2l, revB_val]; omega)
  have hr1 : revB l e1 = e2l1 := Fin.ext (by simp only [e1, e2l1, revB_val])
  obtain ⟨gL, hgL⟩ := exists_longRootExpB l hl K e1 e0
    (by dsimp [e1]; omega) (by dsimp [e0]; omega)
    (Fin.ne_of_val_ne (by dsimp [e1, e0]; omega))
    (Fin.ne_of_val_ne (by simp only [e1, e0, revB_val]; omega)) 1
  obtain ⟨gS, hgS⟩ := exists_shortRootExpB l hl K e0 (by dsimp [e0]; omega) 1
  rw [one_smul, hr0, hr1] at hgL
  rw [one_smul, one_pow, one_smul, hr0] at hgS
  change toMatB gS = 1 + (Matrix.single el e0 1 - Matrix.single e2l el 2) -
    Matrix.single e2l e0 1 at hgS
  let U : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K :=
    1 + Matrix.single e1 e0 1 - Matrix.single e2l e2l1 1 +
      Matrix.single el e0 1 - Matrix.single e2l el 2 - Matrix.single e2l e0 1
  let V : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K :=
    1 - Matrix.single e1 e0 1 + Matrix.single e2l e2l1 1 -
      Matrix.single el e0 1 + Matrix.single e2l el 2 - Matrix.single e2l e0 1
  have hne : e0 ≠ e1 ∧ e0 ≠ el ∧ e0 ≠ e2l1 ∧ e0 ≠ e2l ∧ e1 ≠ el ∧
      e1 ≠ e2l1 ∧ e1 ≠ e2l ∧
      el ≠ e2l1 ∧ el ≠ e2l ∧ e2l1 ≠ e2l := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact Fin.ne_of_val_ne (by dsimp [e0, e1, el, e2l1, e2l]; omega)
  have hU_eq : toMatB (gL * gS) = U := by
    change toMatB gL * toMatB gS = U
    rw [hgL, hgS]
    simp only [U, add_mul, mul_add, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
      matrix_single_mul_single, eq_false hne.2.1, eq_false hne.2.2.2.1,
      eq_false hne.2.2.2.2.2.2.2.1.symm, eq_false hne.2.2.2.2.2.2.2.2.2,
      ↓reduceIte, add_zero, sub_zero]
    abel
  have hUV : U * V = 1 := by
    dsimp only [U, V]
    simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.one_mul,
      matrix_single_mul_single, eq_self, eq_false hne.1, eq_false hne.2.1,
      eq_false hne.2.2.2.1, eq_false hne.2.2.2.2.1.symm, eq_false hne.2.2.2.2.2.1.symm,
      eq_false hne.2.2.2.2.2.2.2.1.symm, eq_false hne.2.2.2.2.2.2.2.2.1,
      eq_false hne.2.2.2.2.2.2.2.2.2, ↓reduceIte, mul_one,
      add_zero, sub_zero]
    ext r s
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> ring
  have hV_eq : toMatB (gL * gS)⁻¹ = V := by
    rw [← toMatBHom_apply l hl K]
    exact map_inv_eq_of_mul_eq_one (toMatBHom l hl K)
      (by rw [toMatBHom_apply]; exact hU_eq) hUV
  refine isLieSphericalDoubleFlag_B_of_w0_unip l hl K J (fun a b hab ↦ ?_) (gL * gS) ?_
  · rw [degB_compl_singleton_zero l hl, degB_compl_singleton_zero l hl]
    split_ifs <;> omega
  · intro Y hY_so hY_deg hM
    rw [hU_eq, hV_eq] at hM
    have hY_row : ∀ r s : Fin (2 * l + 1), r ≠ e0 → s ≠ e2l → Y r s = 0 :=
      fun r s hr hs ↦ by
      apply hY_deg
      rw [degB_compl_singleton_zero l hl, degB_compl_singleton_zero l hl]
      have hr' : r.1 ≠ 0 := fun h ↦ hr (Fin.ext h)
      have hs' : s.1 ≠ 2 * l := fun h ↦ hs (Fin.ext h)
      split_ifs <;> omega
    have hY00 : Y e0 e0 = 0 := hY_deg e0 e0 le_rfl
    have hY02l : Y e0 e2l = 0 := by
      have h := (mem_soBSubalgebra_iff l K Y).mp hY_so e0 e2l
      rw [hr0, show revB l e2l = e0 from by rw [← hr0, revB_revB],
        deltaB_eq_of_ne (by dsimp [e0]; omega), deltaB_eq_of_ne (by dsimp [e2l]; omega)] at h
      have h2 : (2 : K) * Y e0 e2l = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hUY : ∀ a x : Fin (2 * l + 1), a = e0 ∨ a = e1 ∨ a = el →
        (U * Y) a x = Y a x + (if a = e1 ∨ a = el then Y e0 x else 0) := by
      intro a x ha
      dsimp only [U]
      simp only [add_mul, sub_mul, Matrix.add_apply, Matrix.sub_apply,
        single_mul_apply, one_mul]
      rcases ha with rfl | rfl | rfl
      · simp [hne.1, hne.2.1, hne.2.2.2.1]
      · simp [hne.2.2.2.2.1, hne.2.2.2.2.2.2.1]
      · simp [hne.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.1]
    have hMV : ∀ a b : Fin (2 * l + 1),
        (U * Y * V) a b = (U * Y) a b -
          (if b = e0 then (U * Y) a e1 + (U * Y) a el + (U * Y) a e2l else 0) +
          (if b = e2l1 then (U * Y) a e2l else 0) +
          (if b = el then (U * Y) a e2l * 2 else 0) := by
      intro a b
      dsimp only [V]
      simp only [mul_add, mul_sub, Matrix.add_apply, Matrix.sub_apply,
        mul_single_apply, mul_one]
      split_ifs <;> ring
    have hY0_mid : ∀ b : Fin (2 * l + 1), 1 ≤ b.1 → b.1 ≤ 2 * l - 1 →
        b ≠ el → b ≠ e2l1 → Y e0 b = 0 := by
      intro b hb1 hb2 hbl hbe
      have h0 := hM e1 b (Fin.le_def.mpr hb1) (by
        rw [degB_compl_singleton_zero l hl, degB_compl_singleton_zero l hl]
        dsimp [e1]; split_ifs <;> omega)
      rw [hMV, hUY e1 b (Or.inr (Or.inl rfl))] at h0
      have hb0 : b ≠ e0 := Fin.ne_of_val_ne (by dsimp [e0]; omega)
      have hb2l : b ≠ e2l := Fin.ne_of_val_ne (by dsimp [e2l]; omega)
      simp only [eq_false hb0, eq_false hbe, eq_false hbl, true_or, ↓reduceIte,
        sub_zero, add_zero, hY_row e1 b hne.1.symm hb2l, zero_add] at h0
      exact h0
    have hY01 : Y e0 e1 = 0 :=
      hY0_mid e1 le_rfl (by dsimp [e1]; omega) hne.2.2.2.2.1 hne.2.2.2.2.2.1
    have hY0l : Y e0 el = 0 := by
      have h0 := hM e0 e0 le_rfl rfl
      rw [hMV, hUY e0 e0 (Or.inl rfl), hUY e0 e1 (Or.inl rfl),
        hUY e0 el (Or.inl rfl), hUY e0 e2l (Or.inl rfl)] at h0
      simp only [eq_false hne.1, eq_false hne.2.1, eq_false hne.2.2.1, or_self,
        ↓reduceIte, add_zero, hY00, hY01, hY02l, zero_sub, zero_add] at h0
      exact neg_eq_zero.mp h0
    have hYl2l : Y el e2l = 0 := by
      have h := (mem_soBSubalgebra_iff l K Y).mp hY_so el e2l
      have hrl : revB l el = el := Fin.ext (by simp only [el, revB_val]; omega)
      rw [hrl, show revB l e2l = e0 from by rw [← hr0, revB_revB],
        deltaB_eq_two rfl, deltaB_eq_of_ne (by dsimp [e2l]; omega), hY0l, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left two_ne_zero
    have hY02l1 : Y e0 e2l1 = 0 := by
      have h0 := hM el e2l1 (Fin.le_def.mpr (by dsimp [el, e2l1]; omega)) (by
        rw [degB_compl_singleton_zero l hl, degB_compl_singleton_zero l hl]
        dsimp [el, e2l1]; split_ifs <;> omega)
      rw [hMV, hUY el e2l1 (Or.inr (Or.inr rfl)), hUY el e2l (Or.inr (Or.inr rfl))] at h0
      simp only [eq_false hne.2.2.1.symm, eq_false hne.2.2.2.2.2.2.2.1.symm, or_true, ↓reduceIte,
        sub_zero, add_zero, hY_row el e2l1 hne.2.1.symm hne.2.2.2.2.2.2.2.2.2,
        hYl2l, hY02l, zero_add] at h0
      exact h0
    have hY0_all : ∀ s : Fin (2 * l + 1), Y e0 s = 0 := fun s ↦ by
      by_cases hs0 : s = e0
      · subst hs0; exact hY00
      · by_cases hs2l : s = e2l
        · subst hs2l; exact hY02l
        · by_cases hsl : s = el
          · subst hsl; exact hY0l
          · by_cases hs2l1 : s = e2l1
            · subst hs2l1; exact hY02l1
            · exact hY0_mid s (by have : s.1 ≠ 0 := fun h ↦ hs0 (Fin.ext h); omega)
                (by have : s.1 ≠ 2 * l := fun h ↦ hs2l (Fin.ext h); omega) hsl hs2l1
    ext r s
    rw [Matrix.zero_apply]
    by_cases hr : r = e0
    · subst hr; exact hY0_all s
    · by_cases hs : s = e2l
      · subst hs
        have h := (mem_soBSubalgebra_iff l K Y).mp hY_so r e2l
        rw [show revB l e2l = e0 from by rw [← hr0, revB_revB],
          hY0_all (revB l r), mul_zero, add_zero] at h
        have hd : deltaB l K r ≠ 0 := by
          by_cases hrl : r.1 = l
          · rw [deltaB_eq_two hrl]; exact two_ne_zero
          · rw [deltaB_eq_of_ne hrl]; exact one_ne_zero
        exact (mul_eq_zero.mp h).resolve_left hd
      · exact hY_row r s hr hs

/-- Over an algebraically closed field `K` of characteristic zero
(`[Field K] [IsAlgClosed K] [CharZero K]`), Bourbaki node `l` (`{⟨l - 1, _⟩}ᶜ`) of type `B_l`
(`l ≥ 2`) is Lie-spherical for the symmetric double flag variety. -/
theorem isLieSphericalDoubleFlag_B_compl_last (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    (DynkinType.B l).IsLieSphericalDoubleFlag hl K
      ({⟨l - 1, by have := DynkinType.valid_B.mp hl; change l - 1 < l; omega⟩}ᶜ) := by
  have hl2 : 2 ≤ l := DynkinType.valid_B.mp hl
  let J : Set (Fin (DynkinType.B l).rank) := {⟨l - 1, by change l - 1 < l; omega⟩}ᶜ
  let N : Fin (l - 1) → Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K := fun i ↦
    Matrix.single ⟨2 * l - 1 - i.1, by omega⟩ ⟨i.1, by omega⟩ 1 -
      Matrix.single ⟨2 * l - i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ 1
  have hN_supp_strict : ∀ i r s, ¬(l + 1 ≤ r.1 ∧ s.1 < l) → N i r s = 0 :=
    fun i r s hrs ↦ by
    dsimp only [N]
    rw [Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
    have h1 : ¬((⟨2 * l - 1 - i.1, by omega⟩ : Fin (2 * l + 1)) = r ∧
        (⟨i.1, by omega⟩ : Fin (2 * l + 1)) = s) := by
      rintro ⟨rfl, rfl⟩; exact hrs ⟨by dsimp; omega, by dsimp; omega⟩
    have h2 : ¬((⟨2 * l - i.1, by omega⟩ : Fin (2 * l + 1)) = r ∧
        (⟨i.1 + 1, by omega⟩ : Fin (2 * l + 1)) = s) := by
      rintro ⟨rfl, rfl⟩; exact hrs ⟨by dsimp; omega, by dsimp; omega⟩
    simp only [eq_false h1, eq_false h2, ↓reduceIte, sub_self]
  have hN_supp : ∀ i r s, ¬(l + 1 ≤ r.1 ∧ ¬(l + 1 ≤ s.1)) → N i r s = 0 :=
    fun i r s hrs ↦ hN_supp_strict i r s (by omega)
  obtain ⟨gL, hgL, hgLi⟩ :=
    exists_prod_unip_block (toMatBHom l hl K) (fun r ↦ l + 1 ≤ r.1) N
    hN_supp fun i ↦ by
      obtain ⟨g, hg⟩ := exists_longRootExpB l hl K
        ⟨2 * l - 1 - i.1, by omega⟩ ⟨i.1, by omega⟩
        (by dsimp; omega) (by dsimp; omega)
        (Fin.ne_of_val_ne (by dsimp; omega))
        (Fin.ne_of_val_ne (by simp only [revB_val]; omega)) 1
      refine ⟨g, ?_⟩
      rw [toMatBHom_apply, hg, one_smul]
      congr 1; dsimp only [N]
      have hr1 : revB l ⟨i.1, by omega⟩ = ⟨2 * l - i.1, by omega⟩ :=
        Fin.ext (by simp only [revB_val])
      have hr2 : revB l ⟨2 * l - 1 - i.1, by omega⟩ = ⟨i.1 + 1, by omega⟩ :=
        Fin.ext (by simp only [revB_val]; omega)
      rw [hr1, hr2]
  let elm1 : Fin (2 * l + 1) := ⟨l - 1, by omega⟩
  let el : Fin (2 * l + 1) := ⟨l, by omega⟩
  let elp1 : Fin (2 * l + 1) := ⟨l + 1, by omega⟩
  have hrlm1 : revB l elm1 = elp1 := Fin.ext (by simp only [elm1, elp1, revB_val]; omega)
  obtain ⟨gS, hgS⟩ := exists_shortRootExpB l hl K elm1 (by dsimp [elm1]; omega) 1
  rw [one_smul, one_pow, one_smul, hrlm1] at hgS
  let L : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K := ∑ i : Fin (l - 1), N i
  let S : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K :=
    Matrix.single el elm1 1 - Matrix.single elp1 el 2 - Matrix.single elp1 elm1 1
  let Sinv : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K :=
    -Matrix.single el elm1 1 + Matrix.single elp1 el 2 - Matrix.single elp1 elm1 1
  have hSL : S * L = 0 := by
    ext r s; rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hc : c.1 < l + 1
    · have hLc : L c s = 0 := by
        dsimp only [L]; rw [Matrix.sum_apply]
        exact Finset.sum_eq_zero fun i _ ↦ hN_supp_strict i c s (by omega)
      rw [hLc, mul_zero]
    · have hSc : S r c = 0 := by
        dsimp only [S]
        simp only [Matrix.sub_apply, Matrix.single_apply]
        have h1 : elm1 ≠ c := Fin.ne_of_val_ne (by dsimp [elm1]; omega)
        have h2 : el ≠ c := Fin.ne_of_val_ne (by dsimp [el]; omega)
        simp [h1, h2]
      rw [hSc, zero_mul]
  have hS_inv : (1 + S) * (1 + Sinv) = 1 := by
    have hne1 : el ≠ elm1 := Fin.ne_of_val_ne (by dsimp [el, elm1]; omega)
    have hne2 : elp1 ≠ elm1 := Fin.ne_of_val_ne (by dsimp [elp1, elm1]; omega)
    have hne3 : elp1 ≠ el := Fin.ne_of_val_ne (by dsimp [elp1, el]; omega)
    dsimp only [S, Sinv]
    simp only [add_mul, mul_add, sub_mul, mul_sub, mul_neg, Matrix.one_mul,
      matrix_single_mul_single, eq_self, eq_false hne1.symm,
      eq_false hne2.symm, eq_false hne3.symm, ↓reduceIte,
      mul_one, add_zero, sub_zero, zero_sub]
    ext r s
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply,
      Matrix.single_apply]
    split_ifs <;> ring
  have hgSi : toMatB gS⁻¹ = 1 + Sinv := by
    rw [← toMatBHom_apply l hl K]
    exact map_inv_eq_of_mul_eq_one (toMatBHom l hl K)
      (by rw [toMatBHom_apply, hgS]; dsimp [S]; abel) hS_inv
  have hU_eq : toMatB (gS * gL) = 1 + S + L := by
    change toMatB gS * toMatB gL = 1 + S + L
    have hgL' : toMatB gL = 1 + L := by rw [← toMatBHom_apply l hl K]; exact hgL
    have hgS' : toMatB gS = 1 + S := by rw [hgS]; dsimp [S]; abel
    rw [hgS', hgL', add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hSL]
    abel
  have hV_eq : toMatB (gS * gL)⁻¹ = 1 + Sinv - L := by
    rw [mul_inv_rev]
    change toMatB gL⁻¹ * toMatB gS⁻¹ = 1 + Sinv - L
    have hgLi' : toMatB gL⁻¹ = 1 - L := by rw [← toMatBHom_apply l hl K]; exact hgLi
    rw [hgLi', hgSi, sub_mul, mul_add, mul_add, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    have hLSinv : L * Sinv = 0 := by
      ext r s; rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hc : c.1 < l
      · have hSc : Sinv c s = 0 := by
          dsimp only [Sinv]
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.single_apply]
          have h1 : el ≠ c := Fin.ne_of_val_ne (by dsimp [el]; omega)
          have h2 : elp1 ≠ c := Fin.ne_of_val_ne (by dsimp [elp1]; omega)
          simp [h1, h2]
        rw [hSc, mul_zero]
      · have hLc : L r c = 0 := by
          dsimp only [L]; rw [Matrix.sum_apply]
          exact Finset.sum_eq_zero fun i _ ↦ hN_supp_strict i r c (by omega)
        rw [hLc, zero_mul]
    rw [hLSinv]
    abel
  refine isLieSphericalDoubleFlag_B_of_w0_unip l hl K J (fun a b hab ↦ ?_) (gS * gL) ?_
  · rw [degB_compl_singleton_last l hl, degB_compl_singleton_last l hl]
    split_ifs <;> omega
  · intro Y hY_so hY_deg hM
    rw [hU_eq, hV_eq] at hM
    have hY_row : ∀ a : Fin (2 * l + 1), a.1 < l → ∀ x : Fin (2 * l + 1),
        ((1 + S + L) * Y) a x = Y a x := by
      intro a ha x
      rw [add_mul, add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.add_apply]
      have hSY : (S * Y) a x = 0 := by
        dsimp only [S]
        simp only [sub_mul, Matrix.sub_apply, single_mul_apply]
        have h1 : a ≠ el := Fin.ne_of_val_ne (by dsimp [el]; omega)
        have h2 : a ≠ elp1 := Fin.ne_of_val_ne (by dsimp [elp1]; omega)
        simp [h1, h2]
      have hLY : (L * Y) a x = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun c _ ↦ by
          have hLa : L a c = 0 := by
            dsimp only [L]; rw [Matrix.sum_apply]
            exact Finset.sum_eq_zero fun i _ ↦ hN_supp_strict i a c (by omega)
          rw [hLa, zero_mul]
      rw [hSY, hLY, add_zero, add_zero]
    have hYL_apply : ∀ (a b : Fin (2 * l + 1)), a.1 < l → b.1 + 1 < l →
        (Y * L) a b = Y a ⟨2 * l - 1 - b.1, by omega⟩ -
          (if h : 1 ≤ b.1 then Y a ⟨2 * l + 1 - b.1, by omega⟩ else 0) := by
      intro a b ha hb
      dsimp only [L]
      rw [Matrix.mul_sum, Matrix.sum_apply]
      simp only [N, mul_sub, Matrix.sub_apply, mul_single_apply, mul_one]
      rw [Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single (⟨b.1, by omega⟩ : Fin (l - 1))]
        · simp
        · intro i _ hi
          have hne : b ≠ ⟨i.1, by omega⟩ := fun h ↦ hi (Fin.ext (congrArg Fin.val h).symm)
          simp only [eq_false hne, ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · by_cases hb1 : 1 ≤ b.1
        · rw [dite_eq_left hb1]
          rw [Finset.sum_eq_single (⟨b.1 - 1, by omega⟩ : Fin (l - 1))]
          · have hbe : b = ⟨b.1 - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hce : (⟨2 * l - (b.1 - 1), by omega⟩ : Fin (2 * l + 1)) =
                ⟨2 * l + 1 - b.1, by omega⟩ := Fin.ext (by dsimp; omega)
            simp only [eq_true hbe, ↓reduceIte, hce]
          · intro i _ hi
            have hne : b ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦
              hi (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))
            simp only [eq_false hne, ↓reduceIte]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [dite_eq_right hb1]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hne : b ≠ ⟨i.1 + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          simp only [eq_false hne, ↓reduceIte]
    let X : Fin l → Fin l → K := fun a k ↦ Y ⟨a.1, by omega⟩ (revB l ⟨k.1, by omega⟩)
    have hX_zero : ∀ a k : Fin l, X a k = 0 := by
      refine skew_zero_of_step2 X ?_ ?_ ?_
      · intro a k
        have h :=
          (mem_soBSubalgebra_iff l K Y).mp hY_so ⟨a.1, by omega⟩ (revB l ⟨k.1, by omega⟩)
        rw [revB_revB, deltaB_eq_of_ne (by dsimp; omega),
          deltaB_eq_of_ne (by simp only [revB_val]; omega)] at h
        dsimp only [X]; linear_combination h
      · intro h0 h1
        let e0 : Fin (2 * l + 1) := ⟨0, by omega⟩
        have h00 := hM e0 e0 le_rfl rfl
        have hUY : ((1 + S + L) * Y * (1 + Sinv - L)) e0 e0 = -(Y * L) e0 e0 := by
          rw [Matrix.mul_apply]
          have hsum : ∀ x,
              ((1 + S + L) * Y) e0 x * (1 + Sinv - L) x e0 =
              Y e0 x * (1 + Sinv - L) x e0 := fun x ↦ by
            rw [hY_row e0 (by dsimp [e0]; omega) x]
          simp_rw [hsum, ← Matrix.mul_apply]
          rw [mul_sub, mul_add, Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply]
          have hY00 : Y e0 e0 = 0 := hY_deg _ _ le_rfl
          have hYS : (Y * Sinv) e0 e0 = 0 := by
            dsimp only [Sinv]
            simp only [mul_add, mul_sub, mul_neg, Matrix.add_apply, Matrix.sub_apply,
              Matrix.neg_apply, mul_single_apply]
            have hne1 : e0 ≠ elm1 := Fin.ne_of_val_ne (by dsimp [e0, elm1]; omega)
            have hne2 : e0 ≠ el := Fin.ne_of_val_ne (by dsimp [e0, el]; omega)
            simp [hne1, hne2]
          rw [hY00, hYS, zero_add, zero_sub]
        rw [hUY, hYL_apply e0 e0 (by dsimp [e0]; omega) (by dsimp [e0]; omega)] at h00
        have hnot1 : ¬(1 ≤ e0.1) := by dsimp [e0]; omega
        rw [dite_eq_right hnot1, sub_zero, neg_eq_zero] at h00
        dsimp only [X]
        have heq : revB l ⟨1, by omega⟩ = ⟨2 * l - 1 - e0.1, by omega⟩ :=
          Fin.ext (by simp only [e0, revB_val]; omega)
        rw [heq]; exact h00
      · intro a b hab hb1 hbl
        let a' : Fin (2 * l + 1) := ⟨a.1, by omega⟩
        let b' : Fin (2 * l + 1) := ⟨b.1, by omega⟩
        have h0 := hM a' b' (Fin.le_def.mpr hab) (by
          rw [degB_compl_singleton_last l hl, degB_compl_singleton_last l hl]
          have ha' : a'.1 < l := a.2
          have hb' : b'.1 < l := b.2
          simp only [eq_true ha', eq_true hb', ↓reduceIte])
        have hUY : ((1 + S + L) * Y * (1 + Sinv - L)) a' b' = -(Y * L) a' b' := by
          rw [Matrix.mul_apply]
          have hsum : ∀ x, ((1 + S + L) * Y) a' x * (1 + Sinv - L) x b' =
              Y a' x * (1 + Sinv - L) x b' := fun x ↦ by rw [hY_row a' a.2 x]
          simp_rw [hsum, ← Matrix.mul_apply]
          rw [mul_sub, mul_add, Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply]
          have hYab : Y a' b' = 0 := hY_deg a' b' (by
            rw [degB_compl_singleton_last l hl, degB_compl_singleton_last l hl]
            have ha' : a'.1 < l := a.2
            have hb' : b'.1 < l := b.2
            simp only [eq_true ha', eq_true hb', ↓reduceIte]; exact le_rfl)
          have hYS : (Y * Sinv) a' b' = 0 := by
            dsimp only [Sinv]
            simp only [mul_add, mul_sub, mul_neg, Matrix.add_apply, Matrix.sub_apply,
              Matrix.neg_apply, mul_single_apply]
            have hne1 : b' ≠ elm1 := Fin.ne_of_val_ne (by dsimp [b', elm1]; omega)
            have hne2 : b' ≠ el := Fin.ne_of_val_ne (by dsimp [b', el]; omega)
            simp [hne1, hne2]
          rw [hYab, hYS, zero_add, zero_sub]
        rw [hUY, hYL_apply a' b' a.2 hbl, dite_eq_left hb1, neg_eq_zero, sub_eq_zero] at h0
        dsimp only [X]
        have hr1 : revB l ⟨b.1 + 1, by omega⟩ = ⟨2 * l - 1 - b'.1, by omega⟩ :=
          Fin.ext (by simp only [b', revB_val]; omega)
        have hr2 : revB l ⟨b.1 - 1, by omega⟩ = ⟨2 * l + 1 - b'.1, by dsimp [b']; omega⟩ :=
          Fin.ext (by simp only [b', revB_val]; omega)
        rw [hr1, hr2]
        exact h0
    have hY_topRight : ∀ r s : Fin (2 * l + 1), r.1 < l → l < s.1 → Y r s = 0 := by
      intro r s hr hs
      have h := hX_zero ⟨r.1, hr⟩ ⟨(revB l s).1, by simp only [revB_val]; omega⟩
      dsimp only [X] at h
      have hre : (⟨(revB l s).1, by simp only [revB_val]; omega⟩ : Fin (2 * l + 1)) =
          revB l s :=
        Fin.ext rfl
      rw [hre, revB_revB] at h
      exact h
    have hY_midCol : ∀ r : Fin (2 * l + 1), r.1 < l → Y r el = 0 := by
      intro r hr
      have h0 := hM r elm1 (Fin.le_def.mpr (by dsimp [elm1]; omega)) (by
        rw [degB_compl_singleton_last l hl, degB_compl_singleton_last l hl]
        have hlm1 : elm1.1 < l := by dsimp [elm1]; omega
        simp only [eq_true hr, eq_true hlm1, ↓reduceIte])
      have hUY : ((1 + S + L) * Y * (1 + Sinv - L)) r elm1 = -Y r el := by
        rw [Matrix.mul_apply]
        have hsum : ∀ x, ((1 + S + L) * Y) r x * (1 + Sinv - L) x elm1 =
            Y r x * (1 + Sinv - L) x elm1 := fun x ↦ by rw [hY_row r hr x]
        simp_rw [hsum, ← Matrix.mul_apply]
        rw [mul_sub, mul_add, Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply]
        have hYre : Y r elm1 = 0 := hY_deg r elm1 (by
          rw [degB_compl_singleton_last l hl, degB_compl_singleton_last l hl]
          have hlm1 : elm1.1 < l := by dsimp [elm1]; omega
          simp only [eq_true hr, eq_true hlm1, ↓reduceIte]; exact le_rfl)
        have hYL : (Y * L) r elm1 = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          by_cases hc : l < c.1
          · rw [hY_topRight r c hr hc, zero_mul]
          · have hLc : L c elm1 = 0 := by
              dsimp only [L]; rw [Matrix.sum_apply]
              exact Finset.sum_eq_zero fun i _ ↦ hN_supp_strict i c elm1 (by omega)
            rw [hLc, mul_zero]
        have hYS : (Y * Sinv) r elm1 = -Y r el := by
          dsimp only [Sinv]
          simp only [mul_add, mul_sub, mul_neg, Matrix.add_apply, Matrix.sub_apply,
            Matrix.neg_apply, mul_single_apply, mul_one]
          have hne : elm1 ≠ el := Fin.ne_of_val_ne (by dsimp [elm1, el]; omega)
          simp only [eq_false hne, ↓reduceIte, add_zero]
          rw [hY_topRight r elp1 hr (by dsimp [elp1]; omega), sub_zero]
        rw [hYre, hYS, hYL, zero_add, sub_zero]
      rw [hUY] at h0
      exact neg_eq_zero.mp h0
    ext r s
    rw [Matrix.zero_apply]
    by_cases hr : r.1 < l
    · by_cases hs : s.1 < l
      · exact hY_deg r s (by
          rw [degB_compl_singleton_last l hl, degB_compl_singleton_last l hl]
          simp only [eq_true hr, eq_true hs, ↓reduceIte]; exact le_rfl)
      · by_cases hsl : s.1 = l
        · have hs' : s = el := Fin.ext hsl
          rw [hs']; exact hY_midCol r hr
        · exact hY_topRight r s hr (by omega)
    · by_cases hrl : r.1 = l
      · by_cases hs : l < s.1
        · have h := (mem_soBSubalgebra_iff l K Y).mp hY_so r s
          have hrr : revB l r = el := Fin.ext (by simp only [el, revB_val]; omega)
          rw [hrr, hY_midCol (revB l s) (by simp only [revB_val]; omega), mul_zero, add_zero,
            deltaB_eq_two hrl] at h
          exact (mul_eq_zero.mp h).resolve_left two_ne_zero
        · exact hY_deg r s (by
            rw [degB_compl_singleton_last l hl, degB_compl_singleton_last l hl]
            split_ifs <;> omega)
      · exact hY_deg r s (by
          rw [degB_compl_singleton_last l hl, degB_compl_singleton_last l hl]
          split_ifs <;> omega)

end TypeBWitness

/-! ### Type `D_l` Classical Witnesses -/

section TypeDWitness

private theorem isLieSphericalDoubleFlag_D_of_w0_unip (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (J : Set (Fin (DynkinType.D l).rank))
    (hdeg_anti : ∀ a b : Fin (2 * l), a ≤ b →
      degD l (DynkinType.valid_D.mp hl) J b ≤ degD l (DynkinType.valid_D.mp hl) J a)
    (u : (classicalDatumD l hl).points K)
    (hpeel : ∀ Y : Matrix (Fin (2 * l)) (Fin (2 * l)) K,
      Y ∈ soDSubalgebra l K →
      (∀ r s : Fin (2 * l),
        degD l (DynkinType.valid_D.mp hl) J r ≤ degD l (DynkinType.valid_D.mp hl) J s →
        Y r s = 0) →
      (∀ a b : Fin (2 * l), a ≤ b →
        degD l (DynkinType.valid_D.mp hl) J a = degD l (DynkinType.valid_D.mp hl) J b →
        (toMatD u * Y * toMatD u⁻¹) a b = 0) →
      Y = 0) :
    (DynkinType.D l).IsLieSphericalDoubleFlag hl K J := by
  have hl4 : 4 ≤ l := DynkinType.valid_D.mp hl
  have hlow_of_w0 : ∃ w0 : (classicalDatumD l hl).points K,
      ∀ X : Matrix (Fin (2 * l)) (Fin (2 * l)) K, X ∈ soDSubalgebra l K →
        (∀ r s : Fin (2 * l), s ≤ r →
          (toMatDHom l hl K w0 * X * toMatDHom l hl K w0⁻¹) r s = 0) →
        ∀ a b : Fin (2 * l), a ≤ b → X a b = 0 := by
    rcases Nat.even_or_odd l with heven | hodd
    · obtain ⟨w0, hw0⟩ := exists_w0D_even l hl heven K
      refine ⟨w0, fun X _ hU a b hab ↦
        entry_eq_zero_of_signedPerm_conj_strictUpper hw0 hU
          (Fin.le_def.mpr (by simp only [involPerm_apply, revD_val]; omega))⟩
    · obtain ⟨w0, hw0⟩ := exists_w0D_odd l hl hodd K
      refine ⟨w0, fun X hX hU a b hab ↦ ?_⟩
      by_cases hpair : a.1 = l - 1 ∧ b.1 = l
      · have hrev1 : revD l b = a := Fin.ext (by simp only [revD_val]; omega)
        have hrev2 : revD l a = b := Fin.ext (by simp only [revD_val]; omega)
        have h0 := (mem_soDSubalgebra_iff l K X).mp hX a b
        rw [hrev1, hrev2] at h0
        have h2 : (2 : K) * X a b = 0 := by linear_combination h0
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      · refine entry_eq_zero_of_signedPerm_conj_strictUpper hw0 hU (Fin.le_def.mpr ?_)
        simp only [w0PermDOdd_apply]
        have hab' : a.1 ≤ b.1 := Fin.le_def.mp hab
        split_ifs with h1 h2 <;> (try simp only [revD_val]) <;> omega
  obtain ⟨w0, hw0⟩ := hlow_of_w0
  refine (classicalDatumD l hl).isLieSphericalDoubleFlag_of_nilradical_disjoint K
    (traceBilin_classicalDatumD_nondegenerate l hl K) J w0 (w0 * u) ?_
  intro (Y₁ : Matrix (Fin (2 * l)) (Fin (2 * l)) K) hY₁
    (Y₂ : Matrix (Fin (2 * l)) (Fin (2 * l)) K) hY₂ hsum
  obtain ⟨hY₁_so, hY₁_deg⟩ := (mem_map_parabolicNilradical_D_iff l hl K J Y₁).mp hY₁
  obtain ⟨hY₂_so, hY₂_deg⟩ := (mem_map_parabolicNilradical_D_iff l hl K J Y₂).mp hY₂
  obtain ⟨_, hsum_U⟩ := (mem_map_borelNilradical_D_iff l hl K _).mp hsum
  let M : Matrix (Fin (2 * l)) (Fin (2 * l)) K := toMatD u * Y₂ * toMatD u⁻¹
  have hM_so : M ∈ soDSubalgebra l K := by
    obtain ⟨z₂, _, hz₂⟩ := hY₂
    have hmem : M ∈ (classicalDatumD l hl).lieImage K := by
      refine ⟨(classicalDatumD l hl).adjointActionGL K u • z₂, ?_⟩
      have had := (classicalDatumD l hl).matrixRep_adjointActionGL K u z₂
      have hz₂' : (classicalDatumD l hl).matrixRep K z₂ =
          (Y₂ : Matrix (Fin (classicalDatumD l hl).dim) (Fin (classicalDatumD l hl).dim) K) := hz₂
      rw [hz₂'] at had
      exact had
    rwa [lieImage_classicalDatumD l hl K] at hmem
  have hsum_so : Y₁ + M ∈ soDSubalgebra l K := by
    rw [mem_soDSubalgebra_iff] at hY₁_so hM_so ⊢
    intro r s
    rw [Matrix.add_apply, Matrix.add_apply]
    linear_combination hY₁_so r s + hM_so r s
  have hfact : ∀ r s : Fin (2 * l),
      s ≤ r → (toMatDHom l hl K w0 * (Y₁ + M) * toMatDHom l hl K w0⁻¹) r s = 0 := by
    intro r s hrs
    have heq : toMatDHom l hl K w0 * (Y₁ + M) * toMatDHom l hl K w0⁻¹ =
        toMatD w0 * Y₁ * toMatD w0⁻¹ + toMatD (w0 * u) * Y₂ * toMatD (w0 * u)⁻¹ := by
      have hwu : toMatD (w0 * u) = toMatD w0 * toMatD u := rfl
      have hwui : toMatD (w0 * u)⁻¹ = toMatD u⁻¹ * toMatD w0⁻¹ := by rw [mul_inv_rev]; rfl
      rw [toMatDHom_apply, toMatDHom_apply, hwu, hwui]
      dsimp only [M]
      rw [mul_add, add_mul]
      simp only [Matrix.mul_assoc]
    rw [heq]
    exact hsum_U r s hrs
  have hlow : ∀ a b : Fin (2 * l), a ≤ b → (Y₁ + M) a b = 0 := hw0 (Y₁ + M) hsum_so hfact
  have hY₂_zero : Y₂ = 0 := hpeel Y₂ hY₂_so hY₂_deg fun a b hab hdeg ↦ by
    have h0 := hlow a b hab
    rw [Matrix.add_apply, hY₁_deg a b (le_of_eq hdeg), zero_add] at h0
    exact h0
  refine ⟨?_, hY₂_zero⟩
  have hM0 : M = 0 := by simp [M, hY₂_zero]
  exact eq_zero_of_lower_and_deg hdeg_anti hY₁_deg fun a b hab ↦ by
    simpa [hM0] using hlow a b hab

/-- Over an algebraically closed field `K` of characteristic zero
(`[Field K] [IsAlgClosed K] [CharZero K]`), Bourbaki node `1` (`{⟨0, _⟩}ᶜ`) of type `D_l`
(`l ≥ 4`) is Lie-spherical for the symmetric double flag variety. -/
theorem isLieSphericalDoubleFlag_D_compl_zero (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    (DynkinType.D l).IsLieSphericalDoubleFlag hl K
      ({⟨0, by have := DynkinType.valid_D.mp hl; change 0 < l; omega⟩}ᶜ) := by
  have hl4 : 4 ≤ l := DynkinType.valid_D.mp hl
  let J : Set (Fin (DynkinType.D l).rank) := {⟨0, by change 0 < l; omega⟩}ᶜ
  let e0 : Fin (2 * l) := ⟨0, by omega⟩
  let e1 : Fin (2 * l) := ⟨1, by omega⟩
  let ea : Fin (2 * l) := ⟨l - 1, by omega⟩
  let eb : Fin (2 * l) := ⟨l, by omega⟩
  let e2 : Fin (2 * l) := ⟨2 * l - 2, by omega⟩
  let e3 : Fin (2 * l) := ⟨2 * l - 1, by omega⟩
  have hr0 : revD l e0 = e3 := Fin.ext (by simp only [e0, e3, revD_val]; omega)
  have hr1 : revD l e1 = e2 := Fin.ext (by simp only [e1, e2, revD_val]; omega)
  have hra : revD l ea = eb := Fin.ext (by simp only [ea, eb, revD_val]; omega)
  have hrb : revD l eb = ea := Fin.ext (by simp only [ea, eb, revD_val]; omega)
  have hr3 : revD l e3 = e0 := Fin.ext (by simp only [e0, e3, revD_val]; omega)
  obtain ⟨g1, hg1⟩ := exists_rootExpD l hl K e1 e0
    (Fin.ne_of_val_ne (by dsimp [e1, e0]; omega))
    (Fin.ne_of_val_ne (by simp only [e1, e0, revD_val]; omega)) 1
  obtain ⟨g2, hg2⟩ := exists_rootExpD l hl K ea e0
    (Fin.ne_of_val_ne (by dsimp [ea, e0]; omega))
    (Fin.ne_of_val_ne (by simp only [ea, e0, revD_val]; omega)) 1
  obtain ⟨g3, hg3⟩ := exists_rootExpD l hl K eb e0
    (Fin.ne_of_val_ne (by dsimp [eb, e0]; omega))
    (Fin.ne_of_val_ne (by simp only [eb, e0, revD_val]; omega)) 1
  rw [one_smul, hr0, hr1] at hg1
  rw [one_smul, hr0, hra] at hg2
  rw [one_smul, hr0, hrb] at hg3
  let U : Matrix (Fin (2 * l)) (Fin (2 * l)) K :=
    1 + Matrix.single e1 e0 1 + Matrix.single ea e0 1 + Matrix.single eb e0 1 -
      Matrix.single e3 e2 1 - Matrix.single e3 eb 1 - Matrix.single e3 ea 1 -
      Matrix.single e3 e0 1
  let V : Matrix (Fin (2 * l)) (Fin (2 * l)) K :=
    1 - Matrix.single e1 e0 1 - Matrix.single ea e0 1 - Matrix.single eb e0 1 +
      Matrix.single e3 e2 1 + Matrix.single e3 eb 1 + Matrix.single e3 ea 1 -
      Matrix.single e3 e0 1
  have hd : ∀ (x y : Fin (2 * l)), x.1 ≠ y.1 → x ≠ y := fun _ _ h ↦ Fin.ne_of_val_ne h
  have h01 : e0 ≠ e1 := hd _ _ (by dsimp [e0, e1]; omega)
  have h0a : e0 ≠ ea := hd _ _ (by dsimp [e0, ea]; omega)
  have h0b : e0 ≠ eb := hd _ _ (by dsimp [e0, eb]; omega)
  have h02 : e0 ≠ e2 := hd _ _ (by dsimp [e0, e2]; omega)
  have h03 : e0 ≠ e3 := hd _ _ (by dsimp [e0, e3]; omega)
  have h1a : e1 ≠ ea := hd _ _ (by dsimp [e1, ea]; omega)
  have h1b : e1 ≠ eb := hd _ _ (by dsimp [e1, eb]; omega)
  have h12 : e1 ≠ e2 := hd _ _ (by dsimp [e1, e2]; omega)
  have h13 : e1 ≠ e3 := hd _ _ (by dsimp [e1, e3]; omega)
  have hab : ea ≠ eb := hd _ _ (by dsimp [ea, eb]; omega)
  have ha2 : ea ≠ e2 := hd _ _ (by dsimp [ea, e2]; omega)
  have ha3 : ea ≠ e3 := hd _ _ (by dsimp [ea, e3]; omega)
  have hb2 : eb ≠ e2 := hd _ _ (by dsimp [eb, e2]; omega)
  have hb3 : eb ≠ e3 := hd _ _ (by dsimp [eb, e3]; omega)
  have h23 : e2 ≠ e3 := hd _ _ (by dsimp [e2, e3]; omega)
  have hU_eq : toMatD (g1 * g2 * g3) = U := by
    change toMatD g1 * toMatD g2 * toMatD g3 = U
    rw [hg1, hg2, hg3]
    simp only [U, add_mul, mul_add, sub_mul, mul_sub, Matrix.one_mul,
      matrix_single_mul_single, eq_self, eq_false h0a, eq_false h0b, eq_false h03,
      eq_false ha2.symm, eq_false hb2.symm, eq_false hb3, eq_false h23,
      ↓reduceIte, mul_one, add_zero, sub_zero, zero_sub]
    abel
  have hUV : U * V = 1 := by
    dsimp only [U, V]
    simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.one_mul,
      matrix_single_mul_single, eq_self, eq_false h01, eq_false h0a, eq_false h0b,
      eq_false h03, eq_false h12.symm, eq_false ha2.symm, eq_false hb2.symm, eq_false h23,
      eq_false h1b.symm, eq_false hab.symm, eq_false hb3, eq_false h1a.symm, eq_false hab,
      eq_false ha3, ↓reduceIte, mul_one, add_zero, sub_zero]
    ext r s
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> ring
  have hV_eq : toMatD (g1 * g2 * g3)⁻¹ = V := by
    rw [← toMatDHom_apply l hl K]
    exact map_inv_eq_of_mul_eq_one (toMatDHom l hl K)
      (by rw [toMatDHom_apply]; exact hU_eq) hUV
  refine isLieSphericalDoubleFlag_D_of_w0_unip l hl K J (fun a b hab ↦ ?_) (g1 * g2 * g3) ?_
  · rw [degD_compl_singleton_zero l hl4, degD_compl_singleton_zero l hl4]
    split_ifs <;> omega
  · intro Y hY_so hY_deg hM
    rw [hU_eq, hV_eq] at hM
    have hY_row : ∀ r s : Fin (2 * l), r ≠ e0 → s ≠ e3 → Y r s = 0 := fun r s hr hs ↦ by
      apply hY_deg
      rw [degD_compl_singleton_zero l hl4, degD_compl_singleton_zero l hl4]
      have hr' : r.1 ≠ 0 := fun h ↦ hr (Fin.ext h)
      have hs' : s.1 ≠ 2 * l - 1 := fun h ↦ hs (Fin.ext h)
      split_ifs <;> omega
    have hY00 : Y e0 e0 = 0 := hY_deg e0 e0 le_rfl
    have hY03 : Y e0 e3 = 0 := by
      have h := (mem_soDSubalgebra_iff l K Y).mp hY_so e0 e3
      rw [hr0, hr3] at h
      have h2 : (2 : K) * Y e0 e3 = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hUY : ∀ a x : Fin (2 * l), a = e0 ∨ a = e1 ∨ a = ea →
        (U * Y) a x = Y a x + (if a = e1 ∨ a = ea then Y e0 x else 0) := by
      intro a x ha
      dsimp only [U]
      simp only [add_mul, sub_mul, Matrix.add_apply, Matrix.sub_apply,
        single_mul_apply, one_mul]
      rcases ha with rfl | rfl | rfl
      · simp [h01, h0a, h0b, h03]
      · simp [h1a, h1b, h13]
      · simp [h1a.symm, hab, ha3]
    have hMV : ∀ a b : Fin (2 * l),
        (U * Y * V) a b = (U * Y) a b -
          (if b = e0 then (U * Y) a e1 + (U * Y) a ea + (U * Y) a eb + (U * Y) a e3 else 0) +
          (if b = e2 ∨ b = eb ∨ b = ea then (U * Y) a e3 else 0) := by
      intro a b
      dsimp only [V]
      simp only [mul_add, mul_sub, Matrix.add_apply, Matrix.sub_apply,
        mul_single_apply, mul_one]
      by_cases hbe0 : b = e0
      · subst hbe0; simp [h02, h0b, h0a]; ring
      · by_cases hbe2 : b = e2
        · subst hbe2; simp [h02.symm, hb2.symm, ha2.symm]
        · by_cases hbeb : b = eb
          · subst hbeb; simp [h0b.symm, hb2, hab.symm]
          · by_cases hbea : b = ea
            · subst hbea; simp [h0a.symm, ha2, hab]
            · simp [hbe0, hbe2, hbeb, hbea]
    have hY0_mid : ∀ b : Fin (2 * l), 1 ≤ b.1 → b.1 ≤ 2 * l - 2 →
        b ≠ ea → b ≠ eb → b ≠ e2 → Y e0 b = 0 := by
      intro b hb1 hb2 hba hbb hb2'
      have h0 := hM e1 b (Fin.le_def.mpr hb1) (by
        rw [degD_compl_singleton_zero l hl4, degD_compl_singleton_zero l hl4]
        dsimp [e1]; split_ifs <;> omega)
      rw [hMV, hUY e1 b (Or.inr (Or.inl rfl))] at h0
      have hb0 : b ≠ e0 := Fin.ne_of_val_ne (by dsimp [e0]; omega)
      have hb3 : b ≠ e3 := Fin.ne_of_val_ne (by dsimp [e3]; omega)
      simp only [eq_false hb0, eq_false hb2', eq_false hbb, eq_false hba, or_self, true_or,
        ↓reduceIte, sub_zero, add_zero, hY_row e1 b h01.symm hb3, zero_add] at h0
      exact h0
    have hY01 : Y e0 e1 = 0 := hY0_mid e1 le_rfl (by dsimp [e1]; omega) h1a h1b h12
    have hYa3 : Y ea e3 = -Y e0 eb := by
      have h := (mem_soDSubalgebra_iff l K Y).mp hY_so ea e3
      rw [hr3, hra] at h
      linear_combination h
    have hY0ab : Y e0 ea = Y e0 eb := by
      have h0 := hM ea ea le_rfl rfl
      rw [hMV, hUY ea ea (Or.inr (Or.inr rfl)), hUY ea e3 (Or.inr (Or.inr rfl))] at h0
      simp only [eq_false h0a.symm, or_true, ↓reduceIte, sub_zero,
        hY_row ea ea h0a.symm ha3, hYa3, hY03, zero_add, add_zero] at h0
      linear_combination h0
    have hY0b : Y e0 eb = 0 := by
      have h0 := hM e0 e0 le_rfl rfl
      rw [hMV, hUY e0 e0 (Or.inl rfl), hUY e0 e1 (Or.inl rfl),
        hUY e0 ea (Or.inl rfl), hUY e0 eb (Or.inl rfl), hUY e0 e3 (Or.inl rfl)] at h0
      simp only [eq_false h01, eq_false h0a, eq_false h02, eq_false h0b, or_self, ↓reduceIte,
        add_zero, hY00, hY01, hY03, hY0ab, zero_sub, zero_add] at h0
      have h2 : (2 : K) * Y e0 eb = 0 := by linear_combination -h0
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hY0a : Y e0 ea = 0 := by rw [hY0ab, hY0b]
    have hY02 : Y e0 e2 = 0 := by
      have h0 := hM ea e2 (Fin.le_def.mpr (by dsimp [ea, e2]; omega)) (by
        rw [degD_compl_singleton_zero l hl4, degD_compl_singleton_zero l hl4]
        dsimp [ea, e2]; split_ifs <;> omega)
      rw [hMV, hUY ea e2 (Or.inr (Or.inr rfl)), hUY ea e3 (Or.inr (Or.inr rfl))] at h0
      simp only [eq_false h02.symm, true_or, or_true, ↓reduceIte, sub_zero,
        hY_row ea e2 h0a.symm h23, hYa3, hY0b, neg_zero, hY03, zero_add, add_zero] at h0
      exact h0
    have hY0_all : ∀ s : Fin (2 * l), Y e0 s = 0 := fun s ↦ by
      by_cases hs0 : s = e0
      · subst hs0; exact hY00
      · by_cases hsa : s = ea
        · subst hsa; exact hY0a
        · by_cases hsb : s = eb
          · subst hsb; exact hY0b
          · by_cases hs2 : s = e2
            · subst hs2; exact hY02
            · by_cases hs3 : s = e3
              · subst hs3; exact hY03
              · exact hY0_mid s (by have : s.1 ≠ 0 := fun h ↦ hs0 (Fin.ext h); omega)
                  (by have : s.1 ≠ 2 * l - 1 := fun h ↦ hs3 (Fin.ext h); omega) hsa hsb hs2
    ext r s
    rw [Matrix.zero_apply]
    by_cases hr : r = e0
    · subst hr; exact hY0_all s
    · by_cases hs : s = e3
      · subst hs
        have h := (mem_soDSubalgebra_iff l K Y).mp hY_so r e3
        rw [hr3, hY0_all (revD l r), add_zero] at h
        exact h
      · exact hY_row r s hr hs

/-- Over an algebraically closed field `K` of characteristic zero
(`[Field K] [IsAlgClosed K] [CharZero K]`), Bourbaki node `l` (`{⟨l - 1, _⟩}ᶜ`) of type `D_l`
(both even and odd `l ≥ 4`) is Lie-spherical for the symmetric double flag variety. -/
theorem isLieSphericalDoubleFlag_D_compl_last (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    (DynkinType.D l).IsLieSphericalDoubleFlag hl K
      ({⟨l - 1, by have := DynkinType.valid_D.mp hl; change l - 1 < l; omega⟩}ᶜ) := by
  have hl4 : 4 ≤ l := DynkinType.valid_D.mp hl
  let J : Set (Fin (DynkinType.D l).rank) := {⟨l - 1, by change l - 1 < l; omega⟩}ᶜ
  let N : Fin (l - 1) → Matrix (Fin (2 * l)) (Fin (2 * l)) K := fun i ↦
    Matrix.single ⟨2 * l - 2 - i.1, by omega⟩ ⟨i.1, by omega⟩ 1 -
      Matrix.single ⟨2 * l - 1 - i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ 1
  have hN_supp : ∀ i r s, ¬(l ≤ r.1 ∧ ¬(l ≤ s.1)) → N i r s = 0 := fun i r s hrs ↦ by
    dsimp only [N]
    rw [Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
    have h1 : ¬((⟨2 * l - 2 - i.1, by omega⟩ : Fin (2 * l)) = r ∧
        (⟨i.1, by omega⟩ : Fin (2 * l)) = s) := by
      rintro ⟨rfl, rfl⟩; exact hrs ⟨by dsimp; omega, by dsimp; omega⟩
    have h2 : ¬((⟨2 * l - 1 - i.1, by omega⟩ : Fin (2 * l)) = r ∧
        (⟨i.1 + 1, by omega⟩ : Fin (2 * l)) = s) := by
      rintro ⟨rfl, rfl⟩; exact hrs ⟨by dsimp; omega, by dsimp; omega⟩
    simp only [eq_false h1, eq_false h2, ↓reduceIte, sub_self]
  obtain ⟨u, hu, hui⟩ := exists_prod_unip_block (toMatDHom l hl K) (fun r ↦ l ≤ r.1) N
    hN_supp fun i ↦ by
      obtain ⟨g, hg⟩ := exists_rootExpD l hl K
        ⟨2 * l - 2 - i.1, by omega⟩ ⟨i.1, by omega⟩
        (Fin.ne_of_val_ne (by dsimp; omega))
        (Fin.ne_of_val_ne (by simp only [revD_val]; omega)) 1
      refine ⟨g, ?_⟩
      rw [toMatDHom_apply, hg, one_smul]
      congr 1; dsimp only [N]
      have hr1 : revD l ⟨i.1, by omega⟩ = ⟨2 * l - 1 - i.1, by omega⟩ :=
        Fin.ext (by simp only [revD_val])
      have hr2 : revD l ⟨2 * l - 2 - i.1, by omega⟩ = ⟨i.1 + 1, by omega⟩ :=
        Fin.ext (by simp only [revD_val]; omega)
      rw [hr1, hr2]
  let L : Matrix (Fin (2 * l)) (Fin (2 * l)) K := ∑ i : Fin (l - 1), N i
  have hL_supp : ∀ r s : Fin (2 * l), ¬(l ≤ r.1 ∧ s.1 < l) → L r s = 0 :=
    fun r s hrs ↦ by
    dsimp only [L]; rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ hN_supp i r s (by omega)
  refine isLieSphericalDoubleFlag_D_of_w0_unip l hl K J (fun a b hab ↦ ?_) u ?_
  · rw [degD_compl_singleton_last l hl4, degD_compl_singleton_last l hl4]
    split_ifs <;> omega
  · intro Y hY_so hY_deg hM
    have hu' : toMatD u = 1 + L := by rw [← toMatDHom_apply l hl K]; exact hu
    have hui' : toMatD u⁻¹ = 1 - L := by rw [← toMatDHom_apply l hl K]; exact hui
    rw [hu', hui'] at hM
    have hM_tl : ∀ (a b : Fin (2 * l)), a ≤ b → b.1 < l → (Y * L) a b = 0 := by
      intro a b hab hb
      have ha : a.1 < l := by have := Fin.le_def.mp hab; omega
      have h0 := hM a b hab (by
        rw [degD_compl_singleton_last l hl4, degD_compl_singleton_last l hl4]
        simp only [eq_true ha, eq_true hb, ↓reduceIte])
      rw [mul_sub, Matrix.mul_one, add_mul, Matrix.one_mul, add_mul,
        Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply] at h0
      have hLY : ∀ x, (L * Y) a x = 0 := fun x ↦ by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun c _ ↦ by rw [hL_supp a c (by omega), zero_mul]
      have hLYL : (L * Y * L) a b = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun c _ ↦ by rw [hLY c, zero_mul]
      have hYab : Y a b = 0 := hY_deg a b (by
        rw [degD_compl_singleton_last l hl4, degD_compl_singleton_last l hl4]
        simp only [eq_true ha, eq_true hb, ↓reduceIte]; exact le_rfl)
      rw [hYab, hLY b, hLYL] at h0
      linear_combination -h0
    have hYL_apply : ∀ (a b : Fin (2 * l)), a.1 < l → b.1 + 1 < l →
        (Y * L) a b = Y a ⟨2 * l - 2 - b.1, by omega⟩ -
          (if h : 1 ≤ b.1 then Y a ⟨2 * l - b.1, by omega⟩ else 0) := by
      intro a b ha hb
      dsimp only [L]
      rw [Matrix.mul_sum, Matrix.sum_apply]
      simp only [N, mul_sub, Matrix.sub_apply, mul_single_apply, mul_one]
      rw [Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single (⟨b.1, by omega⟩ : Fin (l - 1))]
        · simp
        · intro i _ hi
          have hne : b ≠ ⟨i.1, by omega⟩ := fun h ↦ hi (Fin.ext (congrArg Fin.val h).symm)
          simp only [eq_false hne, ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · by_cases hb1 : 1 ≤ b.1
        · rw [dite_eq_left hb1]
          rw [Finset.sum_eq_single (⟨b.1 - 1, by omega⟩ : Fin (l - 1))]
          · have hbe : b = ⟨b.1 - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hce : (⟨2 * l - 1 - (b.1 - 1), by omega⟩ : Fin (2 * l)) =
                ⟨2 * l - b.1, by omega⟩ := Fin.ext (by dsimp; omega)
            simp only [eq_true hbe, ↓reduceIte, hce]
          · intro i _ hi
            have hne : b ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦
              hi (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))
            simp only [eq_false hne, ↓reduceIte]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [dite_eq_right hb1]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hne : b ≠ ⟨i.1 + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          simp only [eq_false hne, ↓reduceIte]
    let X : Fin l → Fin l → K := fun a k ↦ Y ⟨a.1, by omega⟩ (revD l ⟨k.1, by omega⟩)
    have hX_zero : ∀ a k : Fin l, X a k = 0 := by
      refine skew_zero_of_step2 X ?_ ?_ ?_
      · intro a k
        have h :=
          (mem_soDSubalgebra_iff l K Y).mp hY_so ⟨a.1, by omega⟩ (revD l ⟨k.1, by omega⟩)
        rw [revD_revD] at h
        dsimp only [X]; linear_combination h
      · intro h0 h1
        let e0 : Fin (2 * l) := ⟨0, by omega⟩
        have h00 := hM_tl e0 e0 le_rfl (by dsimp [e0]; omega)
        rw [hYL_apply e0 e0 (by dsimp [e0]; omega) (by dsimp [e0]; omega)] at h00
        have hnot1 : ¬(1 ≤ e0.1) := by dsimp [e0]; omega
        rw [dite_eq_right hnot1, sub_zero] at h00
        dsimp only [X]
        have hr1 : revD l ⟨1, by omega⟩ = ⟨2 * l - 2 - e0.1, by omega⟩ :=
          Fin.ext (by simp only [e0, revD_val]; dsimp; omega)
        rw [hr1]; exact h00
      · intro a b hab hb1 hbl
        have h0 := hM_tl ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ (Fin.le_def.mpr hab) b.2
        rw [hYL_apply ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ a.2 hbl,
          dite_eq_left hb1, sub_eq_zero] at h0
        dsimp only [X]
        have hr1 : revD l ⟨b.1 + 1, by omega⟩ = ⟨2 * l - 2 - b.1, by omega⟩ :=
          Fin.ext (by simp only [revD_val]; omega)
        have hr2 : revD l ⟨b.1 - 1, by omega⟩ = ⟨2 * l - b.1, by omega⟩ :=
          Fin.ext (by simp only [revD_val]; omega)
        rw [hr1, hr2]; exact h0
    ext r s
    rw [Matrix.zero_apply]
    by_cases hrs : r.1 < l ∧ l ≤ s.1
    · have h := hX_zero ⟨r.1, hrs.1⟩ ⟨(revD l s).1, by simp only [revD_val]; omega⟩
      dsimp only [X] at h
      have hre : (⟨(revD l s).1, by simp only [revD_val]; omega⟩ : Fin (2 * l)) = revD l s :=
        Fin.ext rfl
      rw [hre, revD_revD] at h
      exact h
    · exact hY_deg r s (by
        rw [degD_compl_singleton_last l hl4, degD_compl_singleton_last l hl4]
        split_ifs <;> omega)

/-- Over an algebraically closed field `K` of characteristic zero
(`[Field K] [IsAlgClosed K] [CharZero K]`), Bourbaki node `l - 1` (`{⟨l - 2, _⟩}ᶜ`) of type
`D_l` (`l ≥ 4`) is Lie-spherical for the symmetric double flag variety, deduced from node `l`
via the fork diagram automorphism `graphPermD`. -/
theorem isLieSphericalDoubleFlag_D_compl_penult (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    (DynkinType.D l).IsLieSphericalDoubleFlag hl K
      ({⟨l - 2, by have := DynkinType.valid_D.mp hl; change l - 2 < l; omega⟩}ᶜ) := by
  have hl4 : 4 ≤ l := DynkinType.valid_D.mp hl
  let σ : Equiv.Perm (Fin (DynkinType.D l).rank) := graphPermD l (by omega)
  have hσ : σ ∈ (DynkinType.D l).diagramSymmetry :=
    DynkinType.mem_diagramSymmetry_iff.mpr (cartanMatrix_D_graphPermD l hl4)
  have hlast := isLieSphericalDoubleFlag_D_compl_last l hl K
  let ilast : Fin (DynkinType.D l).rank := ⟨l - 1, by change l - 1 < l; omega⟩
  let ipen : Fin (DynkinType.D l).rank := ⟨l - 2, by change l - 2 < l; omega⟩
  have hinv : ∀ x : Fin (DynkinType.D l).rank, σ (σ x) = x := fun x ↦
    graphPermD_apply_apply l (by omega) x
  have hleft : σ ipen = ilast := graphPermD_apply_left l (by omega)
  have hright : σ ilast = ipen := graphPermD_apply_right l (by omega)
  have himg : σ '' ({ilast}ᶜ : Set (Fin (DynkinType.D l).rank)) = {ipen}ᶜ := by
    ext j
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hj ↦ ⟨σ j, fun h ↦ hj ?_, hinv j⟩⟩
    · rintro ⟨x, hx, rfl⟩ h
      have h1 := congrArg σ h
      rw [hinv x, hleft] at h1
      exact hx h1
    · have h1 := congrArg σ h
      rw [hinv j, hright] at h1
      exact h1
  rw [← himg]
  exact ((DynkinType.D l).isLieSphericalDoubleFlag_diagramSymmetry_iff hl K hσ ({ilast}ᶜ)).mp
    hlast

end TypeDWitness

end TauCeti.DynkinType

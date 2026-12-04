module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.GramObstruction

/-!
# Gram-Invariant and Root-Count Obstructions for Types `B_l` and `D_l`

This module proves non-sphericity of the symmetric double flag for every proper non-spherical
parabolic subset `J` in types `B_l` (`l ≥ 2`) and `D_l` (`l ≥ 4`):

- For type `B_l` (`l ≥ 2`): intermediate maximal parabolics (`2 ≤ m ≤ l - 1`) are ruled out using
  the Gram invariant from `GramObstruction` on `(classicalDatumB l hl).points K`, and the
  remaining non-maximal pair `{0, l - 1}ᶜ` is ruled out via the nilradical root-count bound.
- For type `D_l` (`l ≥ 4`): intermediate maximal parabolics (`2 ≤ m ≤ l - 2`) are ruled out using
  the Gram invariant from `GramObstruction` on `(classicalDatumD l hl).points K`, and the
  remaining non-maximal pairs `{0, l - 1}ᶜ`, `{l - 2, l - 1}ᶜ`, and `{0, l - 2}ᶜ` (reduced to
  `{0, l - 1}ᶜ` via `graphPermD`) are ruled out via the nilradical root-count bound.

## Main declarations

Under `TauCeti.DynkinType`:
- `not_isLieSphericalDoubleFlag_B`: non-sphericity of every proper parabolic `J` in type `B_l`
  (`l ≥ 2`) other than `{0}ᶜ` and `{l - 1}ᶜ`.
- `not_isLieSphericalDoubleFlag_D`: non-sphericity of every proper parabolic `J` in type `D_l`
  (`l ≥ 4`) other than `{0}ᶜ`, `{l - 2}ᶜ`, and `{l - 1}ᶜ`.
-/

public section

open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.DynkinType

universe u

section TypeBObstruction

private theorem deltaB_apply (l : ℕ) (R : Type*) [Ring R] (a : Fin (2 * l + 1)) :
    deltaB l R a = if a.1 = l then 2 else 1 :=
  rfl

private theorem degB_apply (l : ℕ) (J : Set (Fin (DynkinType.B l).rank))
    (a : Fin (2 * l + 1)) :
    degB l J a =
      if a.1 < l then
        ∑ i : Fin (DynkinType.B l).rank,
          @ite ℤ (a.1 ≤ i.1 ∧ i ∉ J) (Classical.propDecidable _) 1 0
      else if a.1 = l then 0
      else
        -(∑ i : Fin (DynkinType.B l).rank,
          @ite ℤ ((revB l a).1 ≤ i.1 ∧ i ∉ J) (Classical.propDecidable _) 1 0) :=
  rfl

private theorem degB_compl_singleton_mid (l : ℕ) {i : Fin (DynkinType.B l).rank}
    (hi : i.1 + 1 < l) (a : Fin (2 * l + 1)) :
    (a.1 ≤ i.1 → degB l ({i}ᶜ) a = 1) ∧ (i.1 < a.1 → degB l ({i}ᶜ) a ≤ 0) := by
  have hsum : ∀ n : ℕ, n < l →
      (∑ k : Fin (DynkinType.B l).rank,
        @ite ℤ (n ≤ k.1 ∧ k ∉ ({i}ᶜ : Set (Fin (DynkinType.B l).rank)))
          (Classical.propDecidable _) 1 0) = if n ≤ i.1 then 1 else 0 := fun n _ ↦ by
    rw [Finset.sum_eq_single i]
    · have hnot : i ∉ ({i}ᶜ : Set (Fin (DynkinType.B l).rank)) := fun h ↦ h rfl
      simp only [eq_true hnot, and_true]
    · intro k _ hk
      have hnot : ¬(n ≤ k.1 ∧ k ∉ ({i}ᶜ : Set (Fin (DynkinType.B l).rank))) := fun ⟨_, h⟩ ↦ h hk
      simp only [eq_false hnot, ↓reduceIte]
    · intro h; exact (h (Finset.mem_univ _)).elim
  constructor
  · intro ha
    rw [degB_apply]
    have halt : a.1 < l := by omega
    simp only [eq_true halt, ↓reduceIte]
    rw [hsum a.1 halt]; simp only [eq_true ha, ↓reduceIte]
  · intro ha
    rw [degB_apply]
    by_cases h1 : a.1 < l
    · simp only [eq_true h1, ↓reduceIte]
      rw [hsum a.1 h1]; simp only [eq_false (show ¬(a.1 ≤ i.1) by omega), ↓reduceIte, le_refl]
    · by_cases h2 : a.1 = l
      · simp only [eq_false h1, eq_true h2, ↓reduceIte, le_refl]
      · have hrev : (revB l a).1 < l := by simp only [revB_val]; omega
        simp only [eq_false h1, eq_false h2, ↓reduceIte]
        rw [hsum (revB l a).1 hrev]; split_ifs <;> omega

private theorem not_isLieSphericalDoubleFlag_B_mid (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {i : Fin (DynkinType.B l).rank} (hi0 : 1 ≤ i.1) (hi1 : i.1 + 1 < l) :
    ¬ (DynkinType.B l).IsLieSphericalDoubleFlag hl K ({i}ᶜ) := by
  have hl3 : 3 ≤ l := by omega
  let m : ℕ := i.1 + 1
  let n : ℕ := 2 * l + 1
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  have hmn : m + 2 ≤ n := by dsimp [m, n]; omega
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  let pm : Fin n := ⟨m, by omega⟩
  let pl : Fin n := ⟨l, by omega⟩
  let prm : Fin n := ⟨n - 1 - m, by omega⟩
  let pn2 : Fin n := ⟨n - 2, by omega⟩
  let pn1 : Fin n := ⟨n - 1, by omega⟩
  have hrev0 : revB l p0 = pn1 := Fin.ext (by simp only [revB_val, p0, pn1, n]; omega)
  have hrev1 : revB l p1 = pn2 := Fin.ext (by simp only [revB_val, p1, pn2, n]; omega)
  have hrevm : revB l pm = prm := Fin.ext (by simp only [revB_val, pm, prm, n]; omega)
  have hrevrm : revB l prm = pm := Fin.ext (by simp only [revB_val, pm, prm, n]; omega)
  have hrevn2 : revB l pn2 = p1 := Fin.ext (by simp only [revB_val, pn2, p1, n]; omega)
  obtain ⟨g0, ε, hε, hg0, _⟩ := exists_w0B l hl K
  have hg0_entry : ∀ r c : Fin n, c.1 < m →
      toMatB g0 r c = if r.1 = n - 1 - c.1 then ε c else 0 := fun r c _ ↦ by
    have h := hg0 r c
    rw [toMatBHom_apply] at h
    rw [h, involPerm_apply]
    have hiff : (r = revB l c) ↔ r.1 = n - 1 - c.1 := by
      simp only [Fin.ext_iff, revB_val, n]; omega
    simp only [hiff]
  obtain ⟨a1_0, ha1_0⟩ := exists_longRootExpB l hl K pn2 p0
    (by dsimp [pn2, n]; omega) (by dsimp [p0]; omega)
    (Fin.ne_of_val_ne (by dsimp [pn2, p0, n]; omega))
    (Fin.ne_of_val_ne (by rw [hrev0]; dsimp [pn2, pn1, n]; omega)) 0
  obtain ⟨a1_1, ha1_1⟩ := exists_longRootExpB l hl K pn2 p0
    (by dsimp [pn2, n]; omega) (by dsimp [p0]; omega)
    (Fin.ne_of_val_ne (by dsimp [pn2, p0, n]; omega))
    (Fin.ne_of_val_ne (by rw [hrev0]; dsimp [pn2, pn1, n]; omega)) 1
  obtain ⟨a2, ha2⟩ := exists_longRootExpB l hl K prm p0
    (by dsimp [prm, m, n]; omega) (by dsimp [p0]; omega)
    (Fin.ne_of_val_ne (by dsimp [prm, p0, m, n]; omega))
    (Fin.ne_of_val_ne (by rw [hrev0]; dsimp [prm, pn1, m, n]; omega)) 1
  obtain ⟨a3, ha3⟩ := exists_longRootExpB l hl K pm p0
    (by dsimp [pm, m]; omega) (by dsimp [p0]; omega)
    (Fin.ne_of_val_ne (by dsimp [pm, p0, m]; omega))
    (Fin.ne_of_val_ne (by rw [hrev0]; dsimp [pm, pn1, m, n]; omega)) 1
  obtain ⟨a4, ha4⟩ := exists_shortRootExpB l hl K p1 (by dsimp [p1]; omega) 1
  have hlong_top : ∀ (p q : Fin n) (u : K), m ≤ p.1 → m ≤ (revB l q).1 →
      ∀ r c : Fin n, r.1 < m →
        ((1 : Matrix (Fin n) (Fin n) K) +
          u • (Matrix.single p q (1 : K) - Matrix.single (revB l q) (revB l p) (1 : K))) r c =
          if r = c then 1 else 0 := fun p q u hp hq r c hr ↦ by
    have h1 : p ≠ r := Fin.ne_of_val_ne (by omega)
    have h2 : revB l q ≠ r := Fin.ne_of_val_ne (by omega)
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.single_apply, eq_false h1, eq_false h2, false_and, ↓reduceIte, sub_self, smul_zero,
      add_zero]
  have ha4_top : ∀ r c : Fin n, r.1 < m → toMatB a4 r c = if r = c then 1 else 0 := fun r c hr ↦ by
    rw [ha4]
    have h1 : (⟨l, by omega⟩ : Fin n) ≠ r := Fin.ne_of_val_ne (by dsimp [m]; omega)
    have h2 : revB l p1 ≠ r := Fin.ne_of_val_ne (by rw [hrev1]; dsimp [pn2, m, n]; omega)
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.single_apply, eq_false h1, eq_false h2, false_and, ↓reduceIte, sub_self, smul_zero,
      add_zero, sub_zero]
  have ha_top : ∀ (a1 : (classicalDatumB l hl).points K) (t : K),
      toMatB a1 = 1 + t • (Matrix.single pn2 p0 (1 : K) -
        Matrix.single (revB l p0) (revB l pn2) (1 : K)) →
      ∀ r c : Fin n, r.1 < m → toMatB (a1 * a2 * a3 * a4) r c = if r = c then 1 else 0 := by
    intro a1 t ha1
    change ∀ r c : Fin n, r.1 < m →
      (toMatB a1 * toMatB a2 * toMatB a3 * toMatB a4) r c = if r = c then 1 else 0
    refine upperId_mul (upperId_mul (upperId_mul ?_ ?_) ?_) ha4_top
    · rw [ha1]
      exact hlong_top pn2 p0 t (by dsimp [pn2, m, n]; omega)
        (by rw [hrev0]; dsimp [pn1, m, n]; omega)
    · rw [ha2]
      exact hlong_top prm p0 1 (by dsimp [prm, m, n]; omega)
        (by rw [hrev0]; dsimp [pn1, m, n]; omega)
    · rw [ha3]
      exact hlong_top pm p0 1 (by dsimp [pm, m]; omega)
        (by rw [hrev0]; dsimp [pn1, m, n]; omega)
  have hcol : ∀ (a1 : (classicalDatumB l hl).points K) (t : K),
      toMatB a1 = 1 + t • (Matrix.single pn2 p0 (1 : K) -
        Matrix.single (revB l p0) (revB l pn2) (1 : K)) →
      toMatB (a1 * a2 * a3 * a4) pn2 p0 = t ∧
      toMatB (a1 * a2 * a3 * a4) pn1 p0 = -1 ∧
      toMatB (a1 * a2 * a3 * a4) pn2 p1 = -1 ∧
      toMatB (a1 * a2 * a3 * a4) pn1 p1 = -t := by
    intro a1 t ha1
    have hv0 : toMatB (a1 * a2 * a3 * a4) *ᵥ Pi.single p0 (1 : K) =
        Pi.single p0 1 + Pi.single pm 1 + Pi.single prm 1 + t • Pi.single pn2 1 -
          Pi.single pn1 1 := by
      change (toMatB a1 * toMatB a2 * toMatB a3 * toMatB a4) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have h4 : toMatB a4 *ᵥ Pi.single p0 (1 : K) = Pi.single p0 1 := by
        rw [ha4, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
          Matrix.sub_mulVec, Matrix.smul_mulVec, single_mulVec_eq, single_mulVec_eq,
          single_mulVec_eq]
        have hne1 : p1 ≠ p0 := Fin.ne_of_val_ne (by dsimp [p0, p1]; omega)
        have hne2 : (⟨l, by omega⟩ : Fin n) ≠ p0 := Fin.ne_of_val_ne (by dsimp [p0]; omega)
        simp only [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, mul_zero, zero_smul, sub_zero,
          smul_zero, add_zero]
      have h3 : toMatB a3 *ᵥ Pi.single p0 (1 : K) = Pi.single p0 1 + Pi.single pm 1 := by
        rw [ha3, hrev0, hrevm, one_smul, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec,
          single_mulVec_eq, single_mulVec_eq]
        have hne : prm ≠ p0 := Fin.ne_of_val_ne (by dsimp [prm, p0, m, n]; omega)
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne, mul_one, mul_zero, one_smul,
          zero_smul, sub_zero]
      have h2 : toMatB a2 *ᵥ (Pi.single p0 (1 : K) + Pi.single pm 1) =
          Pi.single p0 1 + Pi.single pm 1 + Pi.single prm 1 - Pi.single pn1 1 := by
        rw [ha2, hrev0, hrevrm, one_smul, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec,
          single_mulVec_eq, single_mulVec_eq]
        have hne1 : p0 ≠ pm := Fin.ne_of_val_ne (by dsimp [p0, pm, m]; omega)
        have hne2 : pm ≠ p0 := hne1.symm
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne1,
          Pi.single_eq_of_ne hne2, add_zero, zero_add, mul_one, one_smul]; abel
      rw [h4, h3, h2, ha1, hrev0, hrevn2, Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, Matrix.sub_mulVec, single_mulVec_eq, single_mulVec_eq]
      have h0m : p0 ≠ pm := Fin.ne_of_val_ne (by dsimp [p0, pm, m]; omega)
      have h0r : p0 ≠ prm := Fin.ne_of_val_ne (by dsimp [p0, prm, m, n]; omega)
      have h0n : p0 ≠ pn1 := Fin.ne_of_val_ne (by dsimp [p0, pn1, n]; omega)
      have h10 : p1 ≠ p0 := Fin.ne_of_val_ne (by dsimp [p1, p0]; omega)
      have h1m : p1 ≠ pm := Fin.ne_of_val_ne (by dsimp [p1, pm, m]; omega)
      have h1r : p1 ≠ prm := Fin.ne_of_val_ne (by dsimp [p1, prm, m, n]; omega)
      have h1n : p1 ≠ pn1 := Fin.ne_of_val_ne (by dsimp [p1, pn1, n]; omega)
      simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h0m,
        Pi.single_eq_of_ne h0r, Pi.single_eq_of_ne h0n, Pi.single_eq_of_ne h10,
        Pi.single_eq_of_ne h1m, Pi.single_eq_of_ne h1r, Pi.single_eq_of_ne h1n,
        add_zero, sub_zero, mul_one, mul_zero, one_smul, zero_smul]; abel
    have hv1 : toMatB (a1 * a2 * a3 * a4) *ᵥ Pi.single p1 (1 : K) =
        Pi.single p1 1 + Pi.single pl 1 - Pi.single pn2 1 - t • Pi.single pn1 1 := by
      change (toMatB a1 * toMatB a2 * toMatB a3 * toMatB a4) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have h4 : toMatB a4 *ᵥ Pi.single p1 (1 : K) =
          Pi.single p1 1 + Pi.single pl 1 - Pi.single pn2 1 := by
        rw [ha4, hrev1, one_smul, one_pow, one_smul, Matrix.sub_mulVec, Matrix.add_mulVec,
          Matrix.one_mulVec, Matrix.sub_mulVec, single_mulVec_eq, single_mulVec_eq,
          single_mulVec_eq]
        have hlp1 : (⟨l, by omega⟩ : Fin n) ≠ p1 := Fin.ne_of_val_ne (by dsimp [p1]; omega)
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hlp1, mul_one, mul_zero, one_smul,
          zero_smul, sub_zero]; rfl
      have h3 : toMatB a3 *ᵥ (Pi.single p1 (1 : K) + Pi.single pl 1 - Pi.single pn2 1) =
          Pi.single p1 1 + Pi.single pl 1 - Pi.single pn2 1 := by
        rw [ha3, hrev0, hrevm, one_smul, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec,
          single_mulVec_eq, single_mulVec_eq]
        have h01 : p0 ≠ p1 := Fin.ne_of_val_ne (by dsimp [p0, p1]; omega)
        have h0l : p0 ≠ pl := Fin.ne_of_val_ne (by dsimp [p0, pl]; omega)
        have h02 : p0 ≠ pn2 := Fin.ne_of_val_ne (by dsimp [p0, pn2, n]; omega)
        have hr1 : prm ≠ p1 := Fin.ne_of_val_ne (by dsimp [prm, p1, m, n]; omega)
        have hrl : prm ≠ pl := Fin.ne_of_val_ne (by dsimp [prm, pl, m, n]; omega)
        have hr2 : prm ≠ pn2 := Fin.ne_of_val_ne (by dsimp [prm, pn2, m, n]; omega)
        simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h0l,
          Pi.single_eq_of_ne h02, Pi.single_eq_of_ne hr1, Pi.single_eq_of_ne hrl,
          Pi.single_eq_of_ne hr2, add_zero, sub_zero, mul_zero, zero_smul]
      have h2 : toMatB a2 *ᵥ (Pi.single p1 (1 : K) + Pi.single pl 1 - Pi.single pn2 1) =
          Pi.single p1 1 + Pi.single pl 1 - Pi.single pn2 1 := by
        rw [ha2, hrev0, hrevrm, one_smul, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec,
          single_mulVec_eq, single_mulVec_eq]
        have h01 : p0 ≠ p1 := Fin.ne_of_val_ne (by dsimp [p0, p1]; omega)
        have h0l : p0 ≠ pl := Fin.ne_of_val_ne (by dsimp [p0, pl]; omega)
        have h02 : p0 ≠ pn2 := Fin.ne_of_val_ne (by dsimp [p0, pn2, n]; omega)
        have hm1 : pm ≠ p1 := Fin.ne_of_val_ne (by dsimp [pm, p1, m]; omega)
        have hml : pm ≠ pl := Fin.ne_of_val_ne (by dsimp [pm, pl, m]; omega)
        have hm2 : pm ≠ pn2 := Fin.ne_of_val_ne (by dsimp [pm, pn2, m, n]; omega)
        simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h0l,
          Pi.single_eq_of_ne h02, Pi.single_eq_of_ne hm1, Pi.single_eq_of_ne hml,
          Pi.single_eq_of_ne hm2, add_zero, sub_zero, mul_zero, zero_smul]
      rw [h4, h3, h2, ha1, hrev0, hrevn2, Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, Matrix.sub_mulVec, single_mulVec_eq, single_mulVec_eq]
      have h01 : p0 ≠ p1 := Fin.ne_of_val_ne (by dsimp [p0, p1]; omega)
      have h0l : p0 ≠ pl := Fin.ne_of_val_ne (by dsimp [p0, pl]; omega)
      have h02 : p0 ≠ pn2 := Fin.ne_of_val_ne (by dsimp [p0, pn2, n]; omega)
      have h1l : p1 ≠ pl := Fin.ne_of_val_ne (by dsimp [p1, pl]; omega)
      have h12 : p1 ≠ pn2 := Fin.ne_of_val_ne (by dsimp [p1, pn2, n]; omega)
      simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01,
        Pi.single_eq_of_ne h0l, Pi.single_eq_of_ne h02, Pi.single_eq_of_ne h1l,
        Pi.single_eq_of_ne h12, add_zero, sub_zero, mul_one, mul_zero, one_smul, zero_smul,
        zero_sub, smul_neg]; abel
    have hn20 : pn2 ≠ p0 := Fin.ne_of_val_ne (by dsimp [pn2, p0, n]; omega)
    have hn21 : pn2 ≠ p1 := Fin.ne_of_val_ne (by dsimp [pn2, p1, n]; omega)
    have hn2m : pn2 ≠ pm := Fin.ne_of_val_ne (by dsimp [pn2, pm, m, n]; omega)
    have hn2l : pn2 ≠ pl := Fin.ne_of_val_ne (by dsimp [pn2, pl, n]; omega)
    have hn2r : pn2 ≠ prm := Fin.ne_of_val_ne (by dsimp [pn2, prm, m, n]; omega)
    have hn2n1 : pn2 ≠ pn1 := Fin.ne_of_val_ne (by dsimp [pn2, pn1, n]; omega)
    have hn10 : pn1 ≠ p0 := Fin.ne_of_val_ne (by dsimp [pn1, p0, n]; omega)
    have hn11 : pn1 ≠ p1 := Fin.ne_of_val_ne (by dsimp [pn1, p1, n]; omega)
    have hn1m : pn1 ≠ pm := Fin.ne_of_val_ne (by dsimp [pn1, pm, m, n]; omega)
    have hn1l : pn1 ≠ pl := Fin.ne_of_val_ne (by dsimp [pn1, pl, n]; omega)
    have hn1r : pn1 ≠ prm := Fin.ne_of_val_ne (by dsimp [pn1, prm, m, n]; omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mat_apply_eq_mulVec (toMatB _), hv0]
      simp [Pi.single_eq_of_ne hn20, Pi.single_eq_of_ne hn2m, Pi.single_eq_of_ne hn2r,
        Pi.single_eq_of_ne hn2n1]
    · rw [mat_apply_eq_mulVec (toMatB _), hv0]
      simp [Pi.single_eq_of_ne hn10, Pi.single_eq_of_ne hn1m, Pi.single_eq_of_ne hn1r,
        Pi.single_eq_of_ne hn2n1.symm]
    · rw [mat_apply_eq_mulVec (toMatB _), hv1]
      simp [Pi.single_eq_of_ne hn21, Pi.single_eq_of_ne hn2l, Pi.single_eq_of_ne hn2n1]
    · rw [mat_apply_eq_mulVec (toMatB _), hv1]
      simp [Pi.single_eq_of_ne hn11, Pi.single_eq_of_ne hn1l, Pi.single_eq_of_ne hn2n1.symm]
  have hΩ_row : ∀ (j : Fin m) (k : Fin n),
      omegaB l K ⟨n - 1 - j.1, by omega⟩ k = if k.1 = j.1 then (1 : K) else 0 := fun j k ↦ by
    rw [omegaB_apply]
    have hiff : ((⟨n - 1 - j.1, by omega⟩ : Fin n) = revB l k) ↔ k.1 = j.1 := by
      simp only [Fin.ext_iff, revB_val, n]; omega
    have hdel : deltaB l K ⟨n - 1 - j.1, by omega⟩ = 1 := by
      rw [deltaB_apply]
      have hne : ¬((⟨n - 1 - j.1, by omega⟩ : Fin n).1 = l) := by dsimp [m, n]; omega
      simp only [eq_false hne, ↓reduceIte]
    simp only [hiff, hdel]
  obtain ⟨h0_20, h0_10, h0_21, h0_11⟩ := hcol a1_0 0 ha1_0
  obtain ⟨h1_20, h1_10, h1_21, h1_11⟩ := hcol a1_1 1 ha1_1
  refine not_isLieSphericalDoubleFlag_of_antiDiag_upperId (classicalDatumB l hl) K (J := {i}ᶜ)
    (m := m) hm2 hmn (omegaB l K)
    (fun g ↦ points_preserve_omegaB l hl K g)
    (fun b r s hrs ↦ borelSubgroup_B_apply_eq_zero l hl K b hrs)
    (fun p r s hs hr ↦ standardParabolic_B_apply_eq_zero l hl K ({i}ᶜ) p (by
      have h1 := (degB_compl_singleton_mid l hi1 s).1 (by dsimp [m] at hs; omega)
      have h2 := (degB_compl_singleton_mid l hi1 r).2 (by dsimp [m] at hr; omega)
      omega))
    g0 (a1_0 * a2 * a3 * a4) (a1_1 * a2 * a3 * a4) ε hε 1 (one_mul 1) hΩ_row hg0_entry
    (ha_top a1_0 0 ha1_0) (ha_top a1_1 1 ha1_1) ?_ ?_
  · change toMatB (a1_0 * a2 * a3 * a4) pn2 p1 * toMatB (a1_0 * a2 * a3 * a4) pn1 p0 -
      toMatB (a1_0 * a2 * a3 * a4) pn2 p0 * toMatB (a1_0 * a2 * a3 * a4) pn1 p1 ≠ 0
    rw [h0_20, h0_10, h0_21, h0_11]; norm_num
  · change (toMatB (a1_0 * a2 * a3 * a4) pn1 p1 - toMatB (a1_0 * a2 * a3 * a4) pn2 p0) ^ 2 *
      (toMatB (a1_1 * a2 * a3 * a4) pn2 p1 * toMatB (a1_1 * a2 * a3 * a4) pn1 p0 -
       toMatB (a1_1 * a2 * a3 * a4) pn2 p0 * toMatB (a1_1 * a2 * a3 * a4) pn1 p1) ≠
      (toMatB (a1_1 * a2 * a3 * a4) pn1 p1 - toMatB (a1_1 * a2 * a3 * a4) pn2 p0) ^ 2 *
      (toMatB (a1_0 * a2 * a3 * a4) pn2 p1 * toMatB (a1_0 * a2 * a3 * a4) pn1 p0 -
       toMatB (a1_0 * a2 * a3 * a4) pn2 p0 * toMatB (a1_0 * a2 * a3 * a4) pn1 p1)
    rw [h0_20, h0_10, h0_21, h0_11, h1_20, h1_10, h1_21, h1_11]; norm_num

private theorem not_isLieSphericalDoubleFlag_B_zero_last (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [CharZero K] :
    let i0 : Fin (DynkinType.B l).rank :=
      ⟨0, by have := DynkinType.valid_B.mp hl; change 0 < l; omega⟩
    let il : Fin (DynkinType.B l).rank :=
      ⟨l - 1, by have := DynkinType.valid_B.mp hl; change l - 1 < l; omega⟩
    ¬ (DynkinType.B l).IsLieSphericalDoubleFlag hl K ({i0, il}ᶜ) := by
  have hl2 : 2 ≤ l := DynkinType.valid_B.mp hl
  intro i0 il
  let J : Set (Fin (DynkinType.B l).rank) := {i0, il}ᶜ
  have hdegJ : ∀ a : Fin (2 * l + 1), degB l J a =
      if a.1 = 0 then 2 else if a.1 < l then 1 else if a.1 = l then 0
      else if a.1 < 2 * l then -1 else -2 := fun a ↦ by
    have hsum : ∀ n : ℕ, n < l →
        (∑ k : Fin (DynkinType.B l).rank,
          @ite ℤ (n ≤ k.1 ∧ k ∉ J) (Classical.propDecidable _) 1 0) =
          if n = 0 then 2 else 1 := fun n hn ↦ by
      have hne : i0 ≠ il := Fin.ne_of_val_ne (by dsimp [i0, il]; omega)
      have hmem : ∀ k : Fin (DynkinType.B l).rank, k ∉ ({i0, il} : Finset _) →
          @ite ℤ (n ≤ k.1 ∧ k ∉ J) (Classical.propDecidable _) 1 0 = 0 := fun k hk ↦ by
        have hnot : ¬(n ≤ k.1 ∧ k ∉ J) := fun ⟨_, hj⟩ ↦ hj (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rintro (rfl | rfl)
          · exact hk.1 rfl
          · exact hk.2 rfl)
        simp only [eq_false hnot, ↓reduceIte]
      rw [← Finset.sum_subset (Finset.subset_univ ({i0, il} : Finset _)) (fun k _ hk ↦ hmem k hk),
        Finset.sum_pair hne]
      have hi0_not : i0 ∉ J := fun h ↦ h (Or.inl rfl)
      have hil_not : il ∉ J := fun h ↦ h (Or.inr rfl)
      have hle_il : n ≤ il.1 := by dsimp [il]; omega
      simp only [eq_true hi0_not, eq_true hil_not, eq_true hle_il, and_true, ↓reduceIte, i0]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have : ¬(n ≤ 0) := by omega
        simp [hn0, this]
    rw [degB_apply]
    by_cases h1 : a.1 < l
    · simp only [eq_true h1, ↓reduceIte]; rw [hsum a.1 h1]
    · by_cases h2 : a.1 = l
      · have h0 : a.1 ≠ 0 := by omega
        simp only [eq_false h1, eq_true h2, eq_false h0, ↓reduceIte]
      · have hrev : (revB l a).1 < l := by simp only [revB_val]; omega
        have h0 : a.1 ≠ 0 := by omega
        simp only [eq_false h1, eq_false h2, eq_false h0, ↓reduceIte]
        rw [hsum (revB l a).1 hrev]
        have hiff : ((revB l a).1 = 0) ↔ ¬(a.1 < 2 * l) := by simp only [revB_val]; omega
        by_cases hlt2 : a.1 < 2 * l
        · have hne0 : (revB l a).1 ≠ 0 := fun h ↦ (hiff.mp h) hlt2
          simp only [eq_true hlt2, eq_false hne0, ↓reduceIte]
        · have heq0 : (revB l a).1 = 0 := hiff.mpr hlt2
          simp only [eq_false hlt2, eq_true heq0, ↓reduceIte]
  let ι := Fin (2 * l - 1) ⊕ {p : Fin l × Fin l // p.1 < p.2}
  let pair : ι → Fin (2 * l + 1) × Fin (2 * l + 1) := fun x ↦ match x with
    | Sum.inl k => (⟨0, by omega⟩, ⟨k.1 + 1, by omega⟩)
    | Sum.inr p => (⟨p.1.1.1 + 1, by omega⟩, ⟨2 * l - 1 - p.1.2.1, by omega⟩)
  have hpair_sum : ∀ x : ι, (pair x).1.1 + (pair x).2.1 < 2 * l := fun x ↦ by
    rcases x with k | ⟨⟨a, b⟩, hab⟩
    · dsimp [pair]; omega
    · have hab' : a.1 < b.1 := hab; dsimp only [pair]; omega
  have hpair_deg : ∀ x : ι, degB l J (pair x).2 < degB l J (pair x).1 := fun x ↦ by
    rcases x with k | ⟨⟨a, b⟩, hab⟩
    · change degB l J ⟨k.1 + 1, by omega⟩ < degB l J ⟨0, by omega⟩
      rw [hdegJ, hdegJ]; dsimp; split_ifs <;> omega
    · have : a.1 < b.1 := hab
      change degB l J ⟨2 * l - 1 - b.1, by omega⟩ < degB l J ⟨a.1 + 1, by omega⟩
      rw [hdegJ, hdegJ]; dsimp; split_ifs <;> omega
  have hpair_inj : Function.Injective pair := by
    intro x y h
    rcases x with k₁ | ⟨⟨a₁, b₁⟩, h₁⟩ <;> rcases y with k₂ | ⟨⟨a₂, b₂⟩, h₂⟩
    · have h2 : k₁.1 + 1 = k₂.1 + 1 := congrArg (fun p ↦ p.2.1) h
      exact congrArg Sum.inl (Fin.ext (by omega))
    · have h1 : 0 = a₂.1 + 1 := congrArg (fun p ↦ p.1.1) h; omega
    · have h1 : a₁.1 + 1 = 0 := congrArg (fun p ↦ p.1.1) h; omega
    · have hb1 : b₁.1 < l := b₁.2; have hb2 : b₂.1 < l := b₂.2
      have h1 : a₁.1 + 1 = a₂.1 + 1 := congrArg (fun p ↦ p.1.1) h
      have h2 : 2 * l - 1 - b₁.1 = 2 * l - 1 - b₂.1 := congrArg (fun p ↦ p.2.1) h
      have ha : a₁ = a₂ := Fin.ext (by omega); have hb : b₁ = b₂ := Fin.ext (by omega)
      subst ha hb; rfl
  let v : ι → Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) K := fun x ↦
    Matrix.single (pair x).1 (pair x).2 (deltaB l K (pair x).2) -
      Matrix.single (revB l (pair x).2) (revB l (pair x).1) (deltaB l K (pair x).1)
  refine not_isLieSphericalDoubleFlag_of_nilradical_indep (classicalDatumB l hl) K v ?_ ?_ ?_
  · intro x
    suffices hv : v x ∈ ((DynkinType.B l).parabolicNilradical hl K J).map
        ((classicalDatumB l hl).matrixRep K) by
      rcases hv with ⟨y, hy, heq⟩; exact ⟨y, hy, heq⟩
    rw [mem_map_parabolicNilradical_B_iff]
    refine ⟨single_sub_rev_mem_soBSubalgebra l K _ _, fun r s hrs ↦ ?_⟩
    have h1 : ¬((pair x).1 = r ∧ (pair x).2 = s) := by
      rintro ⟨rfl, rfl⟩; exact not_le_of_gt (hpair_deg x) hrs
    have h2 : ¬(revB l (pair x).2 = r ∧ revB l (pair x).1 = s) := by
      rintro ⟨rfl, rfl⟩
      rw [degB_revB, degB_revB] at hrs
      exact not_le_of_gt (hpair_deg x) (by omega)
    simp only [v, Matrix.sub_apply, Matrix.single_apply, eq_false h1, eq_false h2, ↓reduceIte,
      sub_self]
  · change LinearIndependent K v; rw [Fintype.linearIndependent_iff]
    intro g hg x
    have hent := congrFun (congrFun hg (pair x).1) (pair x).2
    rw [Matrix.zero_apply, Matrix.sum_apply] at hent
    rw [Finset.sum_eq_single x] at hent
    · have hne : ¬(revB l (pair x).2 = (pair x).1 ∧ revB l (pair x).1 = (pair x).2) := by
        rintro ⟨h1, h2⟩
        have hv1 : 2 * l - (pair x).2.1 = (pair x).1.1 := congrArg Fin.val h1
        have hs := hpair_sum x; omega
      simp only [Matrix.smul_apply, smul_eq_mul, v, Matrix.sub_apply, Matrix.single_apply,
        and_self, eq_false hne, ↓reduceIte, sub_zero] at hent
      exact (mul_eq_zero.mp hent).resolve_right (deltaB_ne_zero l K _)
    · intro y _ hy
      have h1 : ¬((pair y).1 = (pair x).1 ∧ (pair y).2 = (pair x).2) :=
        fun ⟨ha, hb⟩ ↦ hy (hpair_inj (Prod.ext ha hb))
      have h2 : ¬(revB l (pair y).2 = (pair x).1 ∧ revB l (pair y).1 = (pair x).2) := by
        rintro ⟨ha, hb⟩
        have hva : 2 * l - (pair y).2.1 = (pair x).1.1 := congrArg Fin.val ha
        have hvb : 2 * l - (pair y).1.1 = (pair x).2.1 := congrArg Fin.val hb
        have hx := hpair_sum x; have hy' := hpair_sum y; omega
      simp only [Matrix.smul_apply, smul_eq_mul, v, Matrix.sub_apply, Matrix.single_apply,
        eq_false h1, eq_false h2, ↓reduceIte, sub_self, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have htri := two_mul_card_strictPairs l
    have hcard : Fintype.card ι = (2 * l - 1) + Fintype.card {p : Fin l × Fin l // p.1 < p.2} := by
      simp only [ι, Fintype.card_sum, Fintype.card_fin]
    have hnum : (DynkinType.B l).numRoots = 2 * l ^ 2 := rfl
    have hrk : (DynkinType.B l).rank = l := rfl
    rw [hnum, hrk, hcard]
    have hsq : l ^ 2 = l * l := sq l
    omega

/-- In type `B_l` (`l ≥ 2`) over an algebraically closed field `K` of characteristic zero
(`[Field K] [IsAlgClosed K] [CharZero K]`), every proper parabolic subset `J ≠ Set.univ` other
than `{0}ᶜ` and `{l - 1}ᶜ` is not Lie-spherical for the symmetric double flag. -/
theorem not_isLieSphericalDoubleFlag_B (l : ℕ) (hl : (DynkinType.B l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {J : Set (Fin (DynkinType.B l).rank)} (hJ : J ≠ Set.univ)
    (h0 : J ≠ ({⟨0, by have := DynkinType.valid_B.mp hl; change 0 < l; omega⟩}ᶜ))
    (hlast : J ≠ ({⟨l - 1, by have := DynkinType.valid_B.mp hl; change l - 1 < l; omega⟩}ᶜ)) :
    ¬ (DynkinType.B l).IsLieSphericalDoubleFlag hl K J := by
  have hl2 : 2 ≤ l := DynkinType.valid_B.mp hl
  let i0 : Fin (DynkinType.B l).rank := ⟨0, by change 0 < l; omega⟩
  let il : Fin (DynkinType.B l).rank := ⟨l - 1, by change l - 1 < l; omega⟩
  have hex : ∃ i : Fin (DynkinType.B l).rank, i ∉ J := by
    by_contra hall
    exact hJ (Set.eq_univ_iff_forall.mpr fun i ↦ by by_contra hi; exact hall ⟨i, hi⟩)
  by_cases hmid : ∃ i : Fin (DynkinType.B l).rank, i ∉ J ∧ 1 ≤ i.1 ∧ i.1 + 1 < l
  · obtain ⟨i, hi, hi0, hi1⟩ := hmid
    intro hsph
    have hsub : J ⊆ {i}ᶜ := fun k hk hki ↦ hi (by rwa [Set.mem_singleton_iff.mp hki] at hk)
    exact not_isLieSphericalDoubleFlag_B_mid l hl K hi0 hi1
      ((DynkinType.B l).isLieSphericalDoubleFlag_mono hl K hsub hsph)
  · have hi0_not : i0 ∉ J := by
      intro hmem
      apply hlast
      ext k
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      refine ⟨fun hk hkl ↦ ?_, fun hk ↦ ?_⟩
      · subst hkl
        obtain ⟨i, hi⟩ := hex
        have hlt : i.1 < l := i.2
        by_cases h0i : i.1 = 0
        · exact hi (by convert hmem; exact Fin.ext h0i)
        · by_cases hli : i.1 + 1 < l
          · exact hmid ⟨i, hi, by omega, hli⟩
          · exact hi (by rwa [show i = il from Fin.ext (by dsimp [il]; omega)])
      · by_contra hkn
        have hlt : k.1 < l := k.2
        by_cases h0k : k.1 = 0
        · exact hkn (by convert hmem; exact Fin.ext h0k)
        · by_cases hlk : k.1 + 1 < l
          · exact hmid ⟨k, hkn, by omega, hlk⟩
          · exact hk (Fin.ext (by dsimp [il]; omega))
    have hil_not : il ∉ J := by
      intro hmem
      apply h0
      ext k
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      refine ⟨fun hk hk0 ↦ hi0_not (by rwa [hk0] at hk), fun hk ↦ ?_⟩
      by_contra hkn
      have hlt : k.1 < l := k.2
      by_cases h0k : k.1 = 0
      · exact hk (Fin.ext h0k)
      · by_cases hlk : k.1 + 1 < l
        · exact hmid ⟨k, hkn, by omega, hlk⟩
        · exact hkn (by convert hmem; exact Fin.ext (by dsimp [il]; omega))
    intro hsph
    have hsub : J ⊆ ({i0, il}ᶜ : Set (Fin (DynkinType.B l).rank)) := by
      intro k hk hmem
      rcases hmem with rfl | rfl
      · exact hi0_not hk
      · exact hil_not hk
    exact not_isLieSphericalDoubleFlag_B_zero_last l hl K
      ((DynkinType.B l).isLieSphericalDoubleFlag_mono hl K hsub hsph)

end TypeBObstruction

section TypeDObstruction

private theorem degDPos_apply (l : ℕ) (hl : 4 ≤ l) (J : Set (Fin (DynkinType.D l).rank))
    (n : ℕ) :
    degDPos l hl J n =
      let c1 : ℤ :=
        @ite ℤ (⟨l - 2, by change l - 2 < l; omega⟩ ∉ J) (Classical.propDecidable _) 1 0
      let c2 : ℤ :=
        @ite ℤ (⟨l - 1, by change l - 1 < l; omega⟩ ∉ J) (Classical.propDecidable _) 1 0
      if n + 1 < l then
        (∑ i : Fin (DynkinType.D l).rank,
          @ite ℤ (n ≤ i.1 ∧ i.1 + 2 < l ∧ i ∉ J) (Classical.propDecidable _) 2 0) + c1 + c2
      else
        c2 - c1 :=
  rfl

private theorem degD_apply (l : ℕ) (hl : 4 ≤ l) (J : Set (Fin (DynkinType.D l).rank))
    (a : Fin (2 * l)) :
    degD l hl J a = if a.1 < l then degDPos l hl J a.1 else -degDPos l hl J (revD l a).1 :=
  rfl


private theorem degD_compl_singleton_mid (l : ℕ) (hl : 4 ≤ l) {i : Fin (DynkinType.D l).rank}
    (hi : i.1 + 2 < l) (a : Fin (2 * l)) :
    (a.1 ≤ i.1 → degD l hl ({i}ᶜ) a = 2) ∧ (i.1 < a.1 → degD l hl ({i}ᶜ) a ≤ 0) := by
  have h1 : ¬((⟨l - 2, by change l - 2 < l; omega⟩ : Fin (DynkinType.D l).rank) ∉ ({i}ᶜ : Set _)) :=
    fun h ↦ h (Fin.ne_of_val_ne (by dsimp; omega))
  have h2 : ¬((⟨l - 1, by change l - 1 < l; omega⟩ : Fin (DynkinType.D l).rank) ∉ ({i}ᶜ : Set _)) :=
    fun h ↦ h (Fin.ne_of_val_ne (by dsimp; omega))
  have hpos : ∀ n : ℕ, n < l → degDPos l hl ({i}ᶜ) n = if n ≤ i.1 then 2 else 0 := fun n _ ↦ by
    rw [degDPos_apply]
    simp only [eq_false h1, eq_false h2, ↓reduceIte, add_zero, sub_zero]
    by_cases hn1 : n + 1 < l
    · simp only [eq_true hn1, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · have hi_not : i ∉ ({i}ᶜ : Set (Fin (DynkinType.D l).rank)) := fun h ↦ h rfl
        simp only [eq_true hi, eq_true hi_not, and_true]
      · intro k _ hk
        have hnot : ¬(n ≤ k.1 ∧ k.1 + 2 < l ∧ k ∉ ({i}ᶜ : Set (Fin (DynkinType.D l).rank))) :=
          fun ⟨_, _, h⟩ ↦ h hk
        simp only [eq_false hnot, ↓reduceIte]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hnot : ¬(n ≤ i.1) := by omega
      simp only [eq_false hn1, eq_false hnot, ↓reduceIte]
  constructor
  · intro ha
    rw [degD_apply]
    have halt : a.1 < l := by omega
    simp only [eq_true halt, ↓reduceIte]
    rw [hpos a.1 halt]; simp only [eq_true ha, ↓reduceIte]
  · intro ha
    rw [degD_apply]
    by_cases hlt : a.1 < l
    · simp only [eq_true hlt, ↓reduceIte]
      rw [hpos a.1 hlt]; simp only [eq_false (show ¬(a.1 ≤ i.1) by omega), ↓reduceIte, le_refl]
    · have hrev : (revD l a).1 < l := by simp only [revD_val]; omega
      simp only [eq_false hlt, ↓reduceIte]
      rw [hpos (revD l a).1 hrev]; split_ifs <;> omega

private theorem not_isLieSphericalDoubleFlag_D_mid (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {i : Fin (DynkinType.D l).rank} (hi0 : 1 ≤ i.1) (hi2 : i.1 + 2 < l) :
    ¬ (DynkinType.D l).IsLieSphericalDoubleFlag hl K ({i}ᶜ) := by
  have hl4 : 4 ≤ l := DynkinType.valid_D.mp hl
  let m : ℕ := i.1 + 1
  let n : ℕ := 2 * l
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  have hmn : m + 2 ≤ n := by dsimp [m, n]; omega
  have hex_g0 : ∃ (g0 : (classicalDatumD l hl).points K) (ε : Fin n → K),
      (∀ c, ε c * ε c = 1) ∧
      ∀ r c : Fin n, c.1 < m → toMatD g0 r c = if r.1 = n - 1 - c.1 then ε c else 0 := by
    rcases Nat.even_or_odd l with hev | hodd
    · obtain ⟨g0, ε, hε, hg0, _⟩ := exists_w0D_even l hl hev K
      refine ⟨g0, ε, hε, fun r c _ ↦ ?_⟩
      have h := hg0 r c
      rw [toMatDHom_apply] at h
      rw [h, involPerm_apply]
      have hiff : (r = revD l c) ↔ r.1 = n - 1 - c.1 := by
        simp only [Fin.ext_iff, revD_val, n]
      simp only [hiff]
    · obtain ⟨g0, ε, hε, hg0, _⟩ := exists_w0D_odd l hl hodd K
      refine ⟨g0, ε, hε, fun r c hc ↦ ?_⟩
      have h := hg0 r c
      rw [toMatDHom_apply] at h
      rw [h, w0PermDOdd_apply]
      have hnot : ¬(c.1 = l - 1 ∨ c.1 = l) := by dsimp [m] at hc; omega
      simp only [eq_false hnot, ↓reduceIte]
      have hiff : (r = revD l c) ↔ r.1 = n - 1 - c.1 := by
        simp only [Fin.ext_iff, revD_val, n]
      simp only [hiff]
  obtain ⟨g0, ε, hε, hg0_entry⟩ := hex_g0
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  let pm : Fin n := ⟨m, by omega⟩
  let pm1 : Fin n := ⟨m + 1, by omega⟩
  let prm1 : Fin n := ⟨n - 2 - m, by omega⟩
  let prm : Fin n := ⟨n - 1 - m, by omega⟩
  let pn2 : Fin n := ⟨n - 2, by omega⟩
  let pn1 : Fin n := ⟨n - 1, by omega⟩
  have hrev0 : revD l p0 = pn1 := Fin.ext (by simp only [revD_val, p0, pn1, n]; omega)
  have hrev1 : revD l p1 = pn2 := Fin.ext (by simp only [revD_val, p1, pn2, n]; omega)
  have hrevm : revD l pm = prm := Fin.ext (by simp only [revD_val, pm, prm, n])
  have hrevm1 : revD l pm1 = prm1 := Fin.ext (by simp only [revD_val, pm1, prm1, n]; omega)
  have hrevrm : revD l prm = pm := Fin.ext (by simp only [revD_val, pm, prm, n]; omega)
  have hrevrm1 : revD l prm1 = pm1 := Fin.ext (by simp only [revD_val, pm1, prm1, n]; omega)
  have hrevn2 : revD l pn2 = p1 := Fin.ext (by simp only [revD_val, pn2, p1, n]; omega)
  obtain ⟨a1_0, ha1_0⟩ := exists_rootExpD l hl K pn2 p0
    (Fin.ne_of_val_ne (by dsimp [pn2, p0, n]; omega))
    (Fin.ne_of_val_ne (by rw [hrev0]; dsimp [pn2, pn1, n]; omega)) 0
  obtain ⟨a1_1, ha1_1⟩ := exists_rootExpD l hl K pn2 p0
    (Fin.ne_of_val_ne (by dsimp [pn2, p0, n]; omega))
    (Fin.ne_of_val_ne (by rw [hrev0]; dsimp [pn2, pn1, n]; omega)) 1
  obtain ⟨a2, ha2⟩ := exists_rootExpD l hl K prm p0
    (Fin.ne_of_val_ne (by dsimp [prm, p0, m, n]; omega))
    (Fin.ne_of_val_ne (by rw [hrev0]; dsimp [prm, pn1, m, n]; omega)) 1
  obtain ⟨a3, ha3⟩ := exists_rootExpD l hl K pm p0
    (Fin.ne_of_val_ne (by dsimp [pm, p0, m]; omega))
    (Fin.ne_of_val_ne (by rw [hrev0]; dsimp [pm, pn1, m, n]; omega)) 1
  obtain ⟨a4, ha4⟩ := exists_rootExpD l hl K prm1 p1
    (Fin.ne_of_val_ne (by dsimp [prm1, p1, m, n]; omega))
    (Fin.ne_of_val_ne (by rw [hrev1]; dsimp [prm1, pn2, m, n]; omega)) 1
  obtain ⟨a5, ha5⟩ := exists_rootExpD l hl K pm1 p1
    (Fin.ne_of_val_ne (by dsimp [pm1, p1, m]; omega))
    (Fin.ne_of_val_ne (by rw [hrev1]; dsimp [pm1, pn2, m, n]; omega)) 1
  have hroot_top : ∀ (p q : Fin n) (u : K), m ≤ p.1 → m ≤ (revD l q).1 →
      ∀ r c : Fin n, r.1 < m →
        ((1 : Matrix (Fin n) (Fin n) K) +
          u • (Matrix.single p q (1 : K) - Matrix.single (revD l q) (revD l p) (1 : K))) r c =
          if r = c then 1 else 0 := fun p q u hp hq r c hr ↦ by
    have h1 : p ≠ r := Fin.ne_of_val_ne (by omega)
    have h2 : revD l q ≠ r := Fin.ne_of_val_ne (by omega)
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.single_apply, eq_false h1, eq_false h2, false_and, ↓reduceIte, sub_self, smul_zero,
      add_zero]
  have ha_top : ∀ (a1 : (classicalDatumD l hl).points K) (t : K),
      toMatD a1 = 1 + t • (Matrix.single pn2 p0 (1 : K) -
        Matrix.single (revD l p0) (revD l pn2) (1 : K)) →
      ∀ r c : Fin n, r.1 < m → toMatD (a1 * a2 * a3 * a4 * a5) r c = if r = c then 1 else 0 := by
    intro a1 t ha1
    change ∀ r c : Fin n, r.1 < m →
      (toMatD a1 * toMatD a2 * toMatD a3 * toMatD a4 * toMatD a5) r c = if r = c then 1 else 0
    refine upperId_mul (upperId_mul (upperId_mul (upperId_mul ?_ ?_) ?_) ?_) ?_
    · rw [ha1]
      exact hroot_top pn2 p0 t (by dsimp [pn2, m, n]; omega)
        (by rw [hrev0]; dsimp [pn1, m, n]; omega)
    · rw [ha2]
      exact hroot_top prm p0 1 (by dsimp [prm, m, n]; omega)
        (by rw [hrev0]; dsimp [pn1, m, n]; omega)
    · rw [ha3]
      exact hroot_top pm p0 1 (by dsimp [pm, m]; omega)
        (by rw [hrev0]; dsimp [pn1, m, n]; omega)
    · rw [ha4]
      exact hroot_top prm1 p1 1 (by dsimp [prm1, m, n]; omega)
        (by rw [hrev1]; dsimp [pn2, m, n]; omega)
    · rw [ha5]
      exact hroot_top pm1 p1 1 (by dsimp [pm1, m]; omega)
        (by rw [hrev1]; dsimp [pn2, m, n]; omega)
  have hcol : ∀ (a1 : (classicalDatumD l hl).points K) (t : K),
      toMatD a1 = 1 + t • (Matrix.single pn2 p0 (1 : K) -
        Matrix.single (revD l p0) (revD l pn2) (1 : K)) →
      toMatD (a1 * a2 * a3 * a4 * a5) pn2 p0 = t ∧
      toMatD (a1 * a2 * a3 * a4 * a5) pn1 p0 = -1 ∧
      toMatD (a1 * a2 * a3 * a4 * a5) pn2 p1 = -1 ∧
      toMatD (a1 * a2 * a3 * a4 * a5) pn1 p1 = -t := by
    intro a1 t ha1
    have hv0 : toMatD (a1 * a2 * a3 * a4 * a5) *ᵥ Pi.single p0 (1 : K) =
        Pi.single p0 1 + Pi.single pm 1 + Pi.single prm 1 + t • Pi.single pn2 1 -
          Pi.single pn1 1 := by
      change (toMatD a1 * toMatD a2 * toMatD a3 * toMatD a4 * toMatD a5) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
      have h5 : toMatD a5 *ᵥ Pi.single p0 (1 : K) = Pi.single p0 1 := by
        rw [ha5, hrev1, hrevm1, one_smul, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec,
          single_mulVec_eq, single_mulVec_eq]
        have h10 : p1 ≠ p0 := Fin.ne_of_val_ne (by dsimp [p1, p0]; omega)
        have hr0 : prm1 ≠ p0 := Fin.ne_of_val_ne (by dsimp [prm1, p0, m, n]; omega)
        simp only [Pi.single_eq_of_ne h10, Pi.single_eq_of_ne hr0, mul_zero, zero_smul, sub_zero,
          add_zero]
      have h4 : toMatD a4 *ᵥ Pi.single p0 (1 : K) = Pi.single p0 1 := by
        rw [ha4, hrev1, hrevrm1, one_smul, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec,
          single_mulVec_eq, single_mulVec_eq]
        have h10 : p1 ≠ p0 := Fin.ne_of_val_ne (by dsimp [p1, p0]; omega)
        have hm0 : pm1 ≠ p0 := Fin.ne_of_val_ne (by dsimp [pm1, p0, m]; omega)
        simp only [Pi.single_eq_of_ne h10, Pi.single_eq_of_ne hm0, mul_zero, zero_smul, sub_zero,
          add_zero]
      have h3 : toMatD a3 *ᵥ Pi.single p0 (1 : K) = Pi.single p0 1 + Pi.single pm 1 := by
        rw [ha3, hrev0, hrevm, one_smul, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec,
          single_mulVec_eq, single_mulVec_eq]
        have hr0 : prm ≠ p0 := Fin.ne_of_val_ne (by dsimp [prm, p0, m, n]; omega)
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hr0, mul_one, mul_zero, one_smul,
          zero_smul, sub_zero]
      have h2 : toMatD a2 *ᵥ (Pi.single p0 (1 : K) + Pi.single pm 1) =
          Pi.single p0 1 + Pi.single pm 1 + Pi.single prm 1 - Pi.single pn1 1 := by
        rw [ha2, hrev0, hrevrm, one_smul, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec,
          single_mulVec_eq, single_mulVec_eq]
        have h0m : p0 ≠ pm := Fin.ne_of_val_ne (by dsimp [p0, pm, m]; omega)
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h0m,
          Pi.single_eq_of_ne h0m.symm, add_zero, zero_add, mul_one, one_smul]; abel
      rw [h5, h4, h3, h2, ha1, hrev0, hrevn2, Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, Matrix.sub_mulVec, single_mulVec_eq, single_mulVec_eq]
      have h0m : p0 ≠ pm := Fin.ne_of_val_ne (by dsimp [p0, pm, m]; omega)
      have h0r : p0 ≠ prm := Fin.ne_of_val_ne (by dsimp [p0, prm, m, n]; omega)
      have h0n : p0 ≠ pn1 := Fin.ne_of_val_ne (by dsimp [p0, pn1, n]; omega)
      have h10 : p1 ≠ p0 := Fin.ne_of_val_ne (by dsimp [p1, p0]; omega)
      have h1m : p1 ≠ pm := Fin.ne_of_val_ne (by dsimp [p1, pm, m]; omega)
      have h1r : p1 ≠ prm := Fin.ne_of_val_ne (by dsimp [p1, prm, m, n]; omega)
      have h1n : p1 ≠ pn1 := Fin.ne_of_val_ne (by dsimp [p1, pn1, n]; omega)
      simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h0m,
        Pi.single_eq_of_ne h0r, Pi.single_eq_of_ne h0n, Pi.single_eq_of_ne h10,
        Pi.single_eq_of_ne h1m, Pi.single_eq_of_ne h1r, Pi.single_eq_of_ne h1n,
        add_zero, sub_zero, mul_one, mul_zero, one_smul, zero_smul]; abel
    have hv1 : toMatD (a1 * a2 * a3 * a4 * a5) *ᵥ Pi.single p1 (1 : K) =
        Pi.single p1 1 + Pi.single pm1 1 + Pi.single prm1 1 - Pi.single pn2 1 -
          t • Pi.single pn1 1 := by
      change (toMatD a1 * toMatD a2 * toMatD a3 * toMatD a4 * toMatD a5) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
      have h5 : toMatD a5 *ᵥ Pi.single p1 (1 : K) = Pi.single p1 1 + Pi.single pm1 1 := by
        rw [ha5, hrev1, hrevm1, one_smul, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec,
          single_mulVec_eq, single_mulVec_eq]
        have hr1 : prm1 ≠ p1 := Fin.ne_of_val_ne (by dsimp [prm1, p1, m, n]; omega)
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hr1, mul_one, mul_zero, one_smul,
          zero_smul, sub_zero]
      have h4 : toMatD a4 *ᵥ (Pi.single p1 (1 : K) + Pi.single pm1 1) =
          Pi.single p1 1 + Pi.single pm1 1 + Pi.single prm1 1 - Pi.single pn2 1 := by
        rw [ha4, hrev1, hrevrm1, one_smul, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec,
          single_mulVec_eq, single_mulVec_eq]
        have h1m : p1 ≠ pm1 := Fin.ne_of_val_ne (by dsimp [p1, pm1, m]; omega)
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h1m,
          Pi.single_eq_of_ne h1m.symm, add_zero, zero_add, mul_one, one_smul]; abel
      have h3 : toMatD a3 *ᵥ (Pi.single p1 (1 : K) + Pi.single pm1 1 + Pi.single prm1 1 -
            Pi.single pn2 1) =
          Pi.single p1 1 + Pi.single pm1 1 + Pi.single prm1 1 - Pi.single pn2 1 := by
        rw [ha3, hrev0, hrevm, one_smul, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec,
          single_mulVec_eq, single_mulVec_eq]
        have h01 : p0 ≠ p1 := Fin.ne_of_val_ne (by dsimp [p0, p1]; omega)
        have h0m : p0 ≠ pm1 := Fin.ne_of_val_ne (by dsimp [p0, pm1, m]; omega)
        have h0r : p0 ≠ prm1 := Fin.ne_of_val_ne (by dsimp [p0, prm1, m, n]; omega)
        have h02 : p0 ≠ pn2 := Fin.ne_of_val_ne (by dsimp [p0, pn2, n]; omega)
        have hr1 : prm ≠ p1 := Fin.ne_of_val_ne (by dsimp [prm, p1, m, n]; omega)
        have hrm : prm ≠ pm1 := Fin.ne_of_val_ne (by dsimp [prm, pm1, m, n]; omega)
        have hrr : prm ≠ prm1 := Fin.ne_of_val_ne (by dsimp [prm, prm1, m, n]; omega)
        have hr2 : prm ≠ pn2 := Fin.ne_of_val_ne (by dsimp [prm, pn2, m, n]; omega)
        simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h0m,
          Pi.single_eq_of_ne h0r, Pi.single_eq_of_ne h02, Pi.single_eq_of_ne hr1,
          Pi.single_eq_of_ne hrm, Pi.single_eq_of_ne hrr, Pi.single_eq_of_ne hr2,
          add_zero, sub_zero, mul_zero, zero_smul]
      have h2 : toMatD a2 *ᵥ (Pi.single p1 (1 : K) + Pi.single pm1 1 + Pi.single prm1 1 -
            Pi.single pn2 1) =
          Pi.single p1 1 + Pi.single pm1 1 + Pi.single prm1 1 - Pi.single pn2 1 := by
        rw [ha2, hrev0, hrevrm, one_smul, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec,
          single_mulVec_eq, single_mulVec_eq]
        have h01 : p0 ≠ p1 := Fin.ne_of_val_ne (by dsimp [p0, p1]; omega)
        have h0m : p0 ≠ pm1 := Fin.ne_of_val_ne (by dsimp [p0, pm1, m]; omega)
        have h0r : p0 ≠ prm1 := Fin.ne_of_val_ne (by dsimp [p0, prm1, m, n]; omega)
        have h02 : p0 ≠ pn2 := Fin.ne_of_val_ne (by dsimp [p0, pn2, n]; omega)
        have hm1 : pm ≠ p1 := Fin.ne_of_val_ne (by dsimp [pm, p1, m]; omega)
        have hmm : pm ≠ pm1 := Fin.ne_of_val_ne (by dsimp [pm, pm1, m]; omega)
        have hmr : pm ≠ prm1 := Fin.ne_of_val_ne (by dsimp [pm, prm1, m, n]; omega)
        have hm2 : pm ≠ pn2 := Fin.ne_of_val_ne (by dsimp [pm, pn2, m, n]; omega)
        simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h0m,
          Pi.single_eq_of_ne h0r, Pi.single_eq_of_ne h02, Pi.single_eq_of_ne hm1,
          Pi.single_eq_of_ne hmm, Pi.single_eq_of_ne hmr, Pi.single_eq_of_ne hm2,
          add_zero, sub_zero, mul_zero, zero_smul]
      rw [h5, h4, h3, h2, ha1, hrev0, hrevn2, Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, Matrix.sub_mulVec, single_mulVec_eq, single_mulVec_eq]
      have h01 : p0 ≠ p1 := Fin.ne_of_val_ne (by dsimp [p0, p1]; omega)
      have h0m : p0 ≠ pm1 := Fin.ne_of_val_ne (by dsimp [p0, pm1, m]; omega)
      have h0r : p0 ≠ prm1 := Fin.ne_of_val_ne (by dsimp [p0, prm1, m, n]; omega)
      have h02 : p0 ≠ pn2 := Fin.ne_of_val_ne (by dsimp [p0, pn2, n]; omega)
      have h1m : p1 ≠ pm1 := Fin.ne_of_val_ne (by dsimp [p1, pm1, m]; omega)
      have h1r : p1 ≠ prm1 := Fin.ne_of_val_ne (by dsimp [p1, prm1, m, n]; omega)
      have h12 : p1 ≠ pn2 := Fin.ne_of_val_ne (by dsimp [p1, pn2, n]; omega)
      simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01,
        Pi.single_eq_of_ne h0m, Pi.single_eq_of_ne h0r, Pi.single_eq_of_ne h02,
        Pi.single_eq_of_ne h1m, Pi.single_eq_of_ne h1r, Pi.single_eq_of_ne h12,
        add_zero, sub_zero, mul_one, mul_zero, one_smul, zero_smul, zero_sub, smul_neg]; abel
    have hn20 : pn2 ≠ p0 := Fin.ne_of_val_ne (by dsimp [pn2, p0, n]; omega)
    have hn21 : pn2 ≠ p1 := Fin.ne_of_val_ne (by dsimp [pn2, p1, n]; omega)
    have hn2m : pn2 ≠ pm := Fin.ne_of_val_ne (by dsimp [pn2, pm, m, n]; omega)
    have hn2m1 : pn2 ≠ pm1 := Fin.ne_of_val_ne (by dsimp [pn2, pm1, m, n]; omega)
    have hn2r1 : pn2 ≠ prm1 := Fin.ne_of_val_ne (by dsimp [pn2, prm1, m, n]; omega)
    have hn2r : pn2 ≠ prm := Fin.ne_of_val_ne (by dsimp [pn2, prm, m, n]; omega)
    have hn2n1 : pn2 ≠ pn1 := Fin.ne_of_val_ne (by dsimp [pn2, pn1, n]; omega)
    have hn10 : pn1 ≠ p0 := Fin.ne_of_val_ne (by dsimp [pn1, p0, n]; omega)
    have hn11 : pn1 ≠ p1 := Fin.ne_of_val_ne (by dsimp [pn1, p1, n]; omega)
    have hn1m : pn1 ≠ pm := Fin.ne_of_val_ne (by dsimp [pn1, pm, m, n]; omega)
    have hn1m1 : pn1 ≠ pm1 := Fin.ne_of_val_ne (by dsimp [pn1, pm1, m, n]; omega)
    have hn1r1 : pn1 ≠ prm1 := Fin.ne_of_val_ne (by dsimp [pn1, prm1, m, n]; omega)
    have hn1r : pn1 ≠ prm := Fin.ne_of_val_ne (by dsimp [pn1, prm, m, n]; omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mat_apply_eq_mulVec (toMatD _), hv0]
      simp [Pi.single_eq_of_ne hn20, Pi.single_eq_of_ne hn2m, Pi.single_eq_of_ne hn2r,
        Pi.single_eq_of_ne hn2n1]
    · rw [mat_apply_eq_mulVec (toMatD _), hv0]
      simp [Pi.single_eq_of_ne hn10, Pi.single_eq_of_ne hn1m, Pi.single_eq_of_ne hn1r,
        Pi.single_eq_of_ne hn2n1.symm]
    · rw [mat_apply_eq_mulVec (toMatD _), hv1]
      simp [Pi.single_eq_of_ne hn21, Pi.single_eq_of_ne hn2m1, Pi.single_eq_of_ne hn2r1,
        Pi.single_eq_of_ne hn2n1]
    · rw [mat_apply_eq_mulVec (toMatD _), hv1]
      simp [Pi.single_eq_of_ne hn11, Pi.single_eq_of_ne hn1m1, Pi.single_eq_of_ne hn1r1,
        Pi.single_eq_of_ne hn2n1.symm]
  have hΩ_row : ∀ (j : Fin m) (k : Fin n),
      omegaD l K ⟨n - 1 - j.1, by omega⟩ k = if k.1 = j.1 then (1 : K) else 0 := fun j k ↦ by
    rw [omegaD_apply]
    have hiff : ((⟨n - 1 - j.1, by omega⟩ : Fin n) = revD l k) ↔ k.1 = j.1 := by
      simp only [Fin.ext_iff, revD_val, n]; omega
    simp only [hiff]
  obtain ⟨h0_20, h0_10, h0_21, h0_11⟩ := hcol a1_0 0 ha1_0
  obtain ⟨h1_20, h1_10, h1_21, h1_11⟩ := hcol a1_1 1 ha1_1
  refine not_isLieSphericalDoubleFlag_of_antiDiag_upperId (classicalDatumD l hl) K (J := {i}ᶜ)
    (m := m) hm2 hmn (omegaD l K)
    (fun g ↦ points_preserve_omegaD l hl K g)
    (fun b r s hrs ↦ borelSubgroup_D_apply_eq_zero l hl K b hrs)
    (fun p r s hs hr ↦ standardParabolic_D_apply_eq_zero l hl K ({i}ᶜ) p (by
      have h1 := (degD_compl_singleton_mid l hl4 hi2 s).1 (by dsimp [m] at hs; omega)
      have h2 := (degD_compl_singleton_mid l hl4 hi2 r).2 (by dsimp [m] at hr; omega)
      omega))
    g0 (a1_0 * a2 * a3 * a4 * a5) (a1_1 * a2 * a3 * a4 * a5) ε hε 1 (one_mul 1) hΩ_row hg0_entry
    (ha_top a1_0 0 ha1_0) (ha_top a1_1 1 ha1_1) ?_ ?_
  · change toMatD (a1_0 * a2 * a3 * a4 * a5) pn2 p1 * toMatD (a1_0 * a2 * a3 * a4 * a5) pn1 p0 -
      toMatD (a1_0 * a2 * a3 * a4 * a5) pn2 p0 * toMatD (a1_0 * a2 * a3 * a4 * a5) pn1 p1 ≠ 0
    rw [h0_20, h0_10, h0_21, h0_11]; norm_num
  · change (toMatD (a1_0 * a2 * a3 * a4 * a5) pn1 p1 -
        toMatD (a1_0 * a2 * a3 * a4 * a5) pn2 p0) ^ 2 *
      (toMatD (a1_1 * a2 * a3 * a4 * a5) pn2 p1 * toMatD (a1_1 * a2 * a3 * a4 * a5) pn1 p0 -
       toMatD (a1_1 * a2 * a3 * a4 * a5) pn2 p0 * toMatD (a1_1 * a2 * a3 * a4 * a5) pn1 p1) ≠
      (toMatD (a1_1 * a2 * a3 * a4 * a5) pn1 p1 -
        toMatD (a1_1 * a2 * a3 * a4 * a5) pn2 p0) ^ 2 *
      (toMatD (a1_0 * a2 * a3 * a4 * a5) pn2 p1 * toMatD (a1_0 * a2 * a3 * a4 * a5) pn1 p0 -
       toMatD (a1_0 * a2 * a3 * a4 * a5) pn2 p0 * toMatD (a1_0 * a2 * a3 * a4 * a5) pn1 p1)
    rw [h0_20, h0_10, h0_21, h0_11, h1_20, h1_10, h1_21, h1_11]; norm_num

private theorem not_isLieSphericalDoubleFlag_D_of_pairs (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [CharZero K] {J : Set (Fin (DynkinType.D l).rank)}
    {ι : Type*} [Fintype ι] (pair : ι → Fin (2 * l) × Fin (2 * l))
    (hsum : ∀ x : ι, (pair x).1.1 + (pair x).2.1 < 2 * l - 1)
    (hdeg : ∀ x : ι, degD l (DynkinType.valid_D.mp hl) J (pair x).2 <
      degD l (DynkinType.valid_D.mp hl) J (pair x).1)
    (hinj : Function.Injective pair)
    (hcard : 2 * l * (l - 1) + 2 * l < 4 * Fintype.card ι) :
    ¬ (DynkinType.D l).IsLieSphericalDoubleFlag hl K J := by
  have hl4 : 4 ≤ l := DynkinType.valid_D.mp hl
  let v : ι → Matrix (Fin (2 * l)) (Fin (2 * l)) K := fun x ↦
    Matrix.single (pair x).1 (pair x).2 1 -
      Matrix.single (revD l (pair x).2) (revD l (pair x).1) 1
  refine not_isLieSphericalDoubleFlag_of_nilradical_indep (classicalDatumD l hl) K v ?_ ?_ hcard
  · intro x
    suffices hv : v x ∈ ((DynkinType.D l).parabolicNilradical hl K J).map
        ((classicalDatumD l hl).matrixRep K) by
      rcases hv with ⟨y, hy, heq⟩; exact ⟨y, hy, heq⟩
    rw [mem_map_parabolicNilradical_D_iff]
    refine ⟨single_sub_rev_mem_soDSubalgebra l K _ _, fun r s hrs ↦ ?_⟩
    have h1 : ¬((pair x).1 = r ∧ (pair x).2 = s) := by
      rintro ⟨rfl, rfl⟩; exact not_le_of_gt (hdeg x) hrs
    have h2 : ¬(revD l (pair x).2 = r ∧ revD l (pair x).1 = s) := by
      rintro ⟨rfl, rfl⟩
      rw [degD_revD l hl4, degD_revD l hl4] at hrs
      exact not_le_of_gt (hdeg x) (by omega)
    simp only [v, Matrix.sub_apply, Matrix.single_apply, eq_false h1, eq_false h2, ↓reduceIte,
      sub_self]
  · change LinearIndependent K v; rw [Fintype.linearIndependent_iff]
    intro g hg x
    have hent := congrFun (congrFun hg (pair x).1) (pair x).2
    rw [Matrix.zero_apply, Matrix.sum_apply] at hent
    rw [Finset.sum_eq_single x] at hent
    · have hne : ¬(revD l (pair x).2 = (pair x).1 ∧ revD l (pair x).1 = (pair x).2) := by
        rintro ⟨h1, _⟩
        have hv1 : 2 * l - 1 - (pair x).2.1 = (pair x).1.1 := congrArg Fin.val h1
        have hs := hsum x; omega
      simp only [Matrix.smul_apply, smul_eq_mul, v, Matrix.sub_apply, Matrix.single_apply,
        and_self, eq_false hne, ↓reduceIte, sub_zero, mul_one] at hent
      exact hent
    · intro y _ hy
      have h1 : ¬((pair y).1 = (pair x).1 ∧ (pair y).2 = (pair x).2) :=
        fun ⟨ha, hb⟩ ↦ hy (hinj (Prod.ext ha hb))
      have h2 : ¬(revD l (pair y).2 = (pair x).1 ∧ revD l (pair y).1 = (pair x).2) := by
        rintro ⟨ha, hb⟩
        have hva : 2 * l - 1 - (pair y).2.1 = (pair x).1.1 := congrArg Fin.val ha
        have hvb : 2 * l - 1 - (pair y).1.1 = (pair x).2.1 := congrArg Fin.val hb
        have hx := hsum x; have hy' := hsum y; omega
      simp only [Matrix.smul_apply, smul_eq_mul, v, Matrix.sub_apply, Matrix.single_apply,
        eq_false h1, eq_false h2, ↓reduceIte, sub_self, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim

private theorem not_isLieSphericalDoubleFlag_D_zero_last (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [CharZero K] :
    let i0 : Fin (DynkinType.D l).rank :=
      ⟨0, by have := DynkinType.valid_D.mp hl; change 0 < l; omega⟩
    let il : Fin (DynkinType.D l).rank :=
      ⟨l - 1, by have := DynkinType.valid_D.mp hl; change l - 1 < l; omega⟩
    ¬ (DynkinType.D l).IsLieSphericalDoubleFlag hl K ({i0, il}ᶜ) := by
  have hl4 : 4 ≤ l := DynkinType.valid_D.mp hl
  intro i0 il
  let J : Set (Fin (DynkinType.D l).rank) := {i0, il}ᶜ
  have hdegJ : ∀ a : Fin (2 * l), degD l hl4 J a =
      if a.1 = 0 then 3 else if a.1 < l then 1 else if a.1 < 2 * l - 1 then -1 else -3 := fun a ↦ by
    have hpos : ∀ n : ℕ, n < l → degDPos l hl4 J n = if n = 0 then 3 else 1 := fun n _ ↦ by
      rw [degDPos_apply]
      have h1 : ¬((⟨l - 2, by change l - 2 < l; omega⟩ : Fin (DynkinType.D l).rank) ∉ J) :=
        fun h ↦ h (by
          rintro (h' | h')
          · have hv := congrArg Fin.val h'; dsimp [i0] at hv; omega
          · have hv := congrArg Fin.val h'; dsimp [il] at hv; omega)
      have h2 : (⟨l - 1, by change l - 1 < l; omega⟩ : Fin (DynkinType.D l).rank) ∉ J :=
        fun h ↦ h (Or.inr rfl)
      simp only [eq_false h1, eq_true h2, ↓reduceIte, add_zero, sub_zero]
      by_cases hn1 : n + 1 < l
      · simp only [eq_true hn1, ↓reduceIte]
        rw [Finset.sum_eq_single i0]
        · have hi0_not : i0 ∉ J := fun h ↦ h (Or.inl rfl)
          have h0lt : i0.1 + 2 < l := by dsimp [i0]; omega
          simp only [eq_true hi0_not, eq_true h0lt, and_true, i0]
          by_cases hn0 : n = 0
          · subst hn0; simp
          · have : ¬(n ≤ 0) := by omega
            simp [hn0, this]
        · intro k _ hk
          have hnot : ¬(n ≤ k.1 ∧ k.1 + 2 < l ∧ k ∉ J) := fun ⟨_, hlt, hj⟩ ↦ hj (by
            rintro (rfl | rfl)
            · exact hk rfl
            · dsimp [il] at hlt; omega)
          simp only [eq_false hnot, ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hn0 : n ≠ 0 := by omega
        simp only [eq_false hn1, eq_false hn0, ↓reduceIte]
    rw [degD_apply]
    by_cases h1 : a.1 < l
    · simp only [eq_true h1, ↓reduceIte]; rw [hpos a.1 h1]
    · have hrev : (revD l a).1 < l := by simp only [revD_val]; omega
      have h0 : a.1 ≠ 0 := by omega
      simp only [eq_false h1, eq_false h0, ↓reduceIte]
      rw [hpos (revD l a).1 hrev]
      have hiff : ((revD l a).1 = 0) ↔ ¬(a.1 < 2 * l - 1) := by simp only [revD_val]; omega
      by_cases hlt2 : a.1 < 2 * l - 1
      · have hne0 : (revD l a).1 ≠ 0 := fun h ↦ (hiff.mp h) hlt2
        simp only [eq_true hlt2, eq_false hne0, ↓reduceIte]
      · have heq0 : (revD l a).1 = 0 := hiff.mpr hlt2
        simp only [eq_false hlt2, eq_true heq0, ↓reduceIte]
  let ι := Fin (2 * l - 2) ⊕ {p : Fin (l - 1) × Fin (l - 1) // p.1 < p.2}
  let pair : ι → Fin (2 * l) × Fin (2 * l) := fun x ↦ match x with
    | Sum.inl k => (⟨0, by omega⟩, ⟨k.1 + 1, by omega⟩)
    | Sum.inr p => (⟨p.1.1.1 + 1, by omega⟩, ⟨2 * l - 2 - p.1.2.1, by omega⟩)
  refine not_isLieSphericalDoubleFlag_D_of_pairs l hl K (J := J) pair ?_ ?_ ?_ ?_
  · rintro (k | ⟨⟨a, b⟩, hab⟩)
    · dsimp [pair]; omega
    · have : a.1 < b.1 := hab; dsimp [pair]; omega
  · rintro (k | ⟨⟨a, b⟩, hab⟩)
    · dsimp only [pair]; rw [hdegJ, hdegJ]; dsimp; split_ifs <;> omega
    · have : a.1 < b.1 := hab
      dsimp only [pair]; rw [hdegJ, hdegJ]; dsimp; split_ifs <;> omega
  · intro x y h
    rcases x with k₁ | ⟨⟨a₁, b₁⟩, _⟩ <;> rcases y with k₂ | ⟨⟨a₂, b₂⟩, _⟩
    · have h2 : k₁.1 + 1 = k₂.1 + 1 := congrArg (fun p ↦ p.2.1) h
      exact congrArg Sum.inl (Fin.ext (by omega))
    · have h1 : 0 = a₂.1 + 1 := congrArg (fun p ↦ p.1.1) h; omega
    · have h1 : a₁.1 + 1 = 0 := congrArg (fun p ↦ p.1.1) h; omega
    · have hb1 : b₁.1 < l - 1 := b₁.2; have hb2 : b₂.1 < l - 1 := b₂.2
      have h1 : a₁.1 + 1 = a₂.1 + 1 := congrArg (fun p ↦ p.1.1) h
      have h2 : 2 * l - 2 - b₁.1 = 2 * l - 2 - b₂.1 := congrArg (fun p ↦ p.2.1) h
      have ha : a₁ = a₂ := Fin.ext (by omega); have hb : b₁ = b₂ := Fin.ext (by omega)
      subst ha hb; rfl
  · have htri := two_mul_card_strictPairs (l - 1)
    have hcard : Fintype.card ι =
        (2 * l - 2) + Fintype.card {p : Fin (l - 1) × Fin (l - 1) // p.1 < p.2} := by
      simp only [ι, Fintype.card_sum, Fintype.card_fin]
    rw [hcard]
    have hm1 : (l - 1) * (l - 1) + 2 * l = l * l + 1 := by
      cases l with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel]; ring
    have hm2 : 2 * l * (l - 1) + 2 * l = 2 * (l * l) := by
      cases l with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel]; ring
    omega

private theorem not_isLieSphericalDoubleFlag_D_penult_last (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [CharZero K] :
    let ip : Fin (DynkinType.D l).rank :=
      ⟨l - 2, by have := DynkinType.valid_D.mp hl; change l - 2 < l; omega⟩
    let il : Fin (DynkinType.D l).rank :=
      ⟨l - 1, by have := DynkinType.valid_D.mp hl; change l - 1 < l; omega⟩
    ¬ (DynkinType.D l).IsLieSphericalDoubleFlag hl K ({ip, il}ᶜ) := by
  have hl4 : 4 ≤ l := DynkinType.valid_D.mp hl
  intro ip il
  let J : Set (Fin (DynkinType.D l).rank) := {ip, il}ᶜ
  have hdegJ : ∀ a : Fin (2 * l), degD l hl4 J a =
      if a.1 + 1 < l then 2 else if a.1 ≤ l then 0 else -2 := fun a ↦ by
    have hpos : ∀ n : ℕ, n < l → degDPos l hl4 J n = if n + 1 < l then 2 else 0 := fun n _ ↦ by
      rw [degDPos_apply]
      have h1 : (⟨l - 2, by change l - 2 < l; omega⟩ : Fin (DynkinType.D l).rank) ∉ J :=
        fun h ↦ h (Or.inl rfl)
      have h2 : (⟨l - 1, by change l - 1 < l; omega⟩ : Fin (DynkinType.D l).rank) ∉ J :=
        fun h ↦ h (Or.inr rfl)
      have hsum0 : (∑ k : Fin (DynkinType.D l).rank,
          @ite ℤ (n ≤ k.1 ∧ k.1 + 2 < l ∧ k ∉ J) (Classical.propDecidable _) 2 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hnot : ¬(n ≤ k.1 ∧ k.1 + 2 < l ∧ k ∉ J) := fun ⟨_, hlt, hj⟩ ↦ hj (by
            rintro (rfl | rfl)
            · dsimp [ip] at hlt; omega
            · dsimp [il] at hlt; omega)
          simp only [eq_false hnot, ↓reduceIte]
      simp only [eq_true h1, eq_true h2, hsum0, ↓reduceIte, zero_add, sub_self]
      split_ifs <;> rfl
    rw [degD_apply]
    by_cases h1 : a.1 < l
    · simp only [eq_true h1, ↓reduceIte]; rw [hpos a.1 h1]
      by_cases h2 : a.1 + 1 < l
      · simp only [eq_true h2, ↓reduceIte]
      · have hle : a.1 ≤ l := by omega
        simp only [eq_false h2, eq_true hle, ↓reduceIte]
    · have hrev : (revD l a).1 < l := by simp only [revD_val]; omega
      have h2 : ¬(a.1 + 1 < l) := by omega
      simp only [eq_false h1, eq_false h2, ↓reduceIte]
      rw [hpos (revD l a).1 hrev]
      have hiff : ((revD l a).1 + 1 < l) ↔ ¬(a.1 ≤ l) := by simp only [revD_val]; omega
      by_cases hle : a.1 ≤ l
      · have hnot : ¬((revD l a).1 + 1 < l) := fun h ↦ (hiff.mp h) hle
        simp only [eq_true hle, eq_false hnot, ↓reduceIte, neg_zero]
      · have hok : (revD l a).1 + 1 < l := hiff.mpr hle
        simp only [eq_false hle, eq_true hok, ↓reduceIte]
  let ι := Fin (l - 1) ⊕ {p : Fin l × Fin l // p.1 < p.2}
  let pair : ι → Fin (2 * l) × Fin (2 * l) := fun x ↦ match x with
    | Sum.inl k => (⟨k.1, by omega⟩, ⟨l - 1, by omega⟩)
    | Sum.inr p => (⟨p.1.1.1, by omega⟩, ⟨2 * l - 1 - p.1.2.1, by omega⟩)
  refine not_isLieSphericalDoubleFlag_D_of_pairs l hl K (J := J) pair ?_ ?_ ?_ ?_
  · rintro (k | ⟨⟨a, b⟩, hab⟩)
    · dsimp [pair]; omega
    · have : a.1 < b.1 := hab; dsimp [pair]; omega
  · rintro (k | ⟨⟨a, b⟩, hab⟩)
    · dsimp only [pair]; rw [hdegJ, hdegJ]; dsimp; split_ifs <;> omega
    · have : a.1 < b.1 := hab
      dsimp only [pair]; rw [hdegJ, hdegJ]; dsimp; split_ifs <;> omega
  · intro x y h
    rcases x with k₁ | ⟨⟨a₁, b₁⟩, _⟩ <;> rcases y with k₂ | ⟨⟨a₂, b₂⟩, _⟩
    · have h1 : k₁.1 = k₂.1 := congrArg (fun p ↦ p.1.1) h
      exact congrArg Sum.inl (Fin.ext h1)
    · have h2 : l - 1 = 2 * l - 1 - b₂.1 := congrArg (fun p ↦ p.2.1) h; omega
    · have h2 : 2 * l - 1 - b₁.1 = l - 1 := congrArg (fun p ↦ p.2.1) h; omega
    · have hb1 : b₁.1 < l := b₁.2; have hb2 : b₂.1 < l := b₂.2
      have h1 : a₁.1 = a₂.1 := congrArg (fun p ↦ p.1.1) h
      have h2 : 2 * l - 1 - b₁.1 = 2 * l - 1 - b₂.1 := congrArg (fun p ↦ p.2.1) h
      have ha : a₁ = a₂ := Fin.ext h1; have hb : b₁ = b₂ := Fin.ext (by omega)
      subst ha hb; rfl
  · have htri := two_mul_card_strictPairs l
    have hcard : Fintype.card ι = (l - 1) + Fintype.card {p : Fin l × Fin l // p.1 < p.2} := by
      simp only [ι, Fintype.card_sum, Fintype.card_fin]
    rw [hcard]
    have hm2 : 2 * l * (l - 1) + 2 * l = 2 * (l * l) := by
      cases l with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel]; ring
    omega

private theorem not_isLieSphericalDoubleFlag_D_zero_penult (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [CharZero K] :
    let i0 : Fin (DynkinType.D l).rank :=
      ⟨0, by have := DynkinType.valid_D.mp hl; change 0 < l; omega⟩
    let ip : Fin (DynkinType.D l).rank :=
      ⟨l - 2, by have := DynkinType.valid_D.mp hl; change l - 2 < l; omega⟩
    ¬ (DynkinType.D l).IsLieSphericalDoubleFlag hl K ({i0, ip}ᶜ) := by
  have hl4 : 4 ≤ l := DynkinType.valid_D.mp hl
  intro i0 ip
  let il : Fin (DynkinType.D l).rank := ⟨l - 1, by change l - 1 < l; omega⟩
  let σ : Equiv.Perm (Fin (DynkinType.D l).rank) := graphPermD l (by omega)
  have hσ : σ ∈ (DynkinType.D l).diagramSymmetry :=
    DynkinType.mem_diagramSymmetry_iff.mpr (cartanMatrix_D_graphPermD l hl4)
  have hinv : ∀ x : Fin (DynkinType.D l).rank, σ (σ x) = x :=
    graphPermD_apply_apply l (by omega)
  have h0 : σ i0 = i0 := graphPermD_apply_of_ne_of_ne l (by omega) i0
    (fun h ↦ by dsimp [i0] at h; omega)
    (fun h ↦ by dsimp [i0] at h; omega)
  have hleft : σ ip = il := graphPermD_apply_left l (by omega)
  have hright : σ il = ip := graphPermD_apply_right l (by omega)
  have himg : σ '' ({i0, ip}ᶜ : Set (Fin (DynkinType.D l).rank)) = {i0, il}ᶜ := by
    ext x
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hx ↦ ⟨σ x, fun h ↦ hx ?_, hinv x⟩⟩
    · rintro ⟨y, hy, rfl⟩ (h | h)
      · exact hy (Or.inl ((hinv y).symm.trans ((congrArg σ h).trans h0)))
      · exact hy (Or.inr ((hinv y).symm.trans ((congrArg σ h).trans hright)))
    · rcases h with h | h
      · exact Or.inl ((hinv x).symm.trans ((congrArg σ h).trans h0))
      · exact Or.inr ((hinv x).symm.trans ((congrArg σ h).trans hleft))
  intro hsph
  have hsph' := ((DynkinType.D l).isLieSphericalDoubleFlag_diagramSymmetry_iff hl K hσ
    ({i0, ip}ᶜ)).mp hsph
  rw [himg] at hsph'
  exact not_isLieSphericalDoubleFlag_D_zero_last l hl K hsph'

/-- In type `D_l` (`l ≥ 4`) over an algebraically closed field `K` of characteristic zero
(`[Field K] [IsAlgClosed K] [CharZero K]`), every proper parabolic subset `J ≠ Set.univ` other
than `{0}ᶜ`, `{l - 2}ᶜ`, and `{l - 1}ᶜ` is not Lie-spherical for the symmetric double flag. -/
theorem not_isLieSphericalDoubleFlag_D (l : ℕ) (hl : (DynkinType.D l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {J : Set (Fin (DynkinType.D l).rank)} (hJ : J ≠ Set.univ)
    (h0 : J ≠ ({⟨0, by have := DynkinType.valid_D.mp hl; change 0 < l; omega⟩}ᶜ))
    (hpen : J ≠ ({⟨l - 2, by have := DynkinType.valid_D.mp hl; change l - 2 < l; omega⟩}ᶜ))
    (hlast : J ≠ ({⟨l - 1, by have := DynkinType.valid_D.mp hl; change l - 1 < l; omega⟩}ᶜ)) :
    ¬ (DynkinType.D l).IsLieSphericalDoubleFlag hl K J := by
  have hl4 : 4 ≤ l := DynkinType.valid_D.mp hl
  let i0 : Fin (DynkinType.D l).rank := ⟨0, by change 0 < l; omega⟩
  let ip : Fin (DynkinType.D l).rank := ⟨l - 2, by change l - 2 < l; omega⟩
  let il : Fin (DynkinType.D l).rank := ⟨l - 1, by change l - 1 < l; omega⟩
  by_cases hmid : ∃ i : Fin (DynkinType.D l).rank, i ∉ J ∧ 1 ≤ i.1 ∧ i.1 + 2 < l
  · obtain ⟨i, hi, hi0, hi2⟩ := hmid
    intro hsph
    have hsub : J ⊆ {i}ᶜ := fun k hk hki ↦ hi (by rwa [Set.mem_singleton_iff.mp hki] at hk)
    exact not_isLieSphericalDoubleFlag_D_mid l hl K hi0 hi2
      ((DynkinType.D l).isLieSphericalDoubleFlag_mono hl K hsub hsph)
  · have hcompl_sub : ∀ k : Fin (DynkinType.D l).rank, k ∉ J → k = i0 ∨ k = ip ∨ k = il := by
      intro k hk
      have hlt : k.1 < l := k.2
      by_cases h0k : k.1 = 0
      · exact Or.inl (Fin.ext h0k)
      · by_cases h2k : k.1 + 2 < l
        · exact (hmid ⟨k, hk, by omega, h2k⟩).elim
        · by_cases hpk : k.1 = l - 2
          · exact Or.inr (Or.inl (Fin.ext hpk))
          · exact Or.inr (Or.inr (Fin.ext (by dsimp [il]; omega)))
    have htwo : (i0 ∉ J ∧ il ∉ J) ∨ (i0 ∉ J ∧ ip ∉ J) ∨ (ip ∉ J ∧ il ∉ J) := by
      by_cases h0J : i0 ∉ J
      · by_cases hlJ : il ∉ J
        · exact Or.inl ⟨h0J, hlJ⟩
        · by_cases hpJ : ip ∉ J
          · exact Or.inr (Or.inl ⟨h0J, hpJ⟩)
          · exfalso; apply h0; ext k; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            refine ⟨fun hk hk0 ↦ h0J (by subst hk0; exact hk), fun hk ↦ ?_⟩
            by_contra hkn
            rcases hcompl_sub k hkn with rfl | rfl | rfl
            · exact hk rfl
            · exact hpJ hkn
            · exact hlJ hkn
      · by_cases hpJ : ip ∉ J
        · by_cases hlJ : il ∉ J
          · exact Or.inr (Or.inr ⟨hpJ, hlJ⟩)
          · exfalso; apply hpen; ext k; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            refine ⟨fun hk hkp ↦ hpJ (by subst hkp; exact hk), fun hk ↦ ?_⟩
            by_contra hkn
            rcases hcompl_sub k hkn with rfl | rfl | rfl
            · exact h0J hkn
            · exact hk rfl
            · exact hlJ hkn
        · by_cases hlJ : il ∉ J
          · exfalso; apply hlast; ext k; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            refine ⟨fun hk hkl ↦ hlJ (by subst hkl; exact hk), fun hk ↦ ?_⟩
            by_contra hkn
            rcases hcompl_sub k hkn with rfl | rfl | rfl
            · exact h0J hkn
            · exact hpJ hkn
            · exact hk rfl
          · exfalso; apply hJ; ext k; simp only [Set.mem_univ, iff_true]
            by_contra hkn
            rcases hcompl_sub k hkn with rfl | rfl | rfl
            · exact h0J hkn
            · exact hpJ hkn
            · exact hlJ hkn
    intro hsph
    rcases htwo with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hsub : J ⊆ ({i0, il}ᶜ : Set (Fin (DynkinType.D l).rank)) := by
        intro k hk hmem; rcases hmem with rfl | rfl
        · exact h1 hk
        · exact h2 hk
      exact not_isLieSphericalDoubleFlag_D_zero_last l hl K
        ((DynkinType.D l).isLieSphericalDoubleFlag_mono hl K hsub hsph)
    · have hsub : J ⊆ ({i0, ip}ᶜ : Set (Fin (DynkinType.D l).rank)) := by
        intro k hk hmem; rcases hmem with rfl | rfl
        · exact h1 hk
        · exact h2 hk
      exact not_isLieSphericalDoubleFlag_D_zero_penult l hl K
        ((DynkinType.D l).isLieSphericalDoubleFlag_mono hl K hsub hsph)
    · have hsub : J ⊆ ({ip, il}ᶜ : Set (Fin (DynkinType.D l).rank)) := by
        intro k hk hmem; rcases hmem with rfl | rfl
        · exact h1 hk
        · exact h2 hk
      exact not_isLieSphericalDoubleFlag_D_penult_last l hl K
        ((DynkinType.D l).isLieSphericalDoubleFlag_mono hl K hsub hsph)

end TypeDObstruction

end TauCeti.DynkinType

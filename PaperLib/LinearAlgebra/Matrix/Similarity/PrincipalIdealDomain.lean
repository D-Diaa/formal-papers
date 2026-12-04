module

public import PaperLib.LinearAlgebra.Matrix.Similarity.Basic
public import PaperLib.LinearAlgebra.Matrix.Similarity.UnimodularCompression
public import PaperLib.LinearAlgebra.Matrix.Similarity.TransvectionReduction

import PaperLib.LinearAlgebra.GeneralLinearGroup.NoncommElementary

/-!
# Laffey–Reams–Stasinski Normal Form over Principal Ideal Domains

This module proves the Laffey–Reams–Stasinski normal form: every non-scalar `n × n` matrix `A`
with `3 ≤ n` over a principal ideal domain `R` is `GL (Fin n) R`-similar to a matrix `B` whose
reduction modulo the principal ideal `(B ⟨0, _⟩ ⟨1, _⟩)` is a scalar matrix (equivalently,
`Ideal.span {B ⟨0, _⟩ ⟨1, _⟩} = PaperLib.Matrix.nonScalarIdeal A`). When
`PaperLib.Matrix.nonScalarIdeal A = ⊤`, `A` is similar over `R` to a matrix with `(0, 1)`-entry
equal to `1` and hence to matrices realizing every trace-compatible prescribed diagonal over `R`.

## Main declarations

- `PaperLib.Matrix.exists_entry_zero_one_eq_one_and_isSimilar_of_nonScalarIdeal_eq_top`: over a
  PID `R`, any `n × n` matrix `A` with `3 ≤ n` and `PaperLib.Matrix.nonScalarIdeal A = ⊤` is
  `GL (Fin n) R`-similar to a matrix `B` with `B ⟨0, _⟩ ⟨1, _⟩ = 1`.
- `PaperLib.Matrix.exists_isSimilar_map_quotient_entry_zero_one_mem_range_scalar`: the
  Laffey–Reams–Stasinski normal form over a PID `R` (`3 ≤ n`), conjugating any non-scalar
  `A : Matrix (Fin n) (Fin n) R` to a matrix `B` whose quotient image modulo
  `Ideal.span {B ⟨0, _⟩ ⟨1, _⟩}` is scalar
  (`Ideal.span {B ⟨0, _⟩ ⟨1, _⟩} = PaperLib.Matrix.nonScalarIdeal A`).
- `PaperLib.Matrix.exists_diag_eq_and_isSimilar_of_nonScalarIdeal_eq_top`: Fillmore's
  prescribed-diagonal similarity theorem over a PID `R` for `3 ≤ n` and
  `PaperLib.Matrix.nonScalarIdeal A = ⊤`.
- `PaperLib.Matrix.exists_isSimilar_finThree_int_entry_zero_one_eq_one` and
  `PaperLib.Matrix.not_isSimilar_finTwo_int_diag_zero`: concrete `3 × 3` integer witness and `2 × 2`
  sharpness counterexample.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Section 1: Laffey–Reams–Stasinski Normal Form over a PID -/

section LaffeyReamsStasinski

private lemma single_mul_apply' {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (p q : ι) (c : R) (M : Matrix ι ι R) (x y : ι) :
    (Matrix.single p q c * M) x y = if x = p then c * M q y else 0 := by
  rw [Matrix.mul_apply]
  by_cases hx : x = p
  · subst hx
    simp only [↓reduceIte]
    exact (Finset.sum_eq_single q (fun k _ hkq ↦ by simp [Matrix.single, hkq.symm])
      (fun hq ↦ absurd (Finset.mem_univ q) hq)).trans (by simp)
  · simp only [hx, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.single, Ne.symm hx]

private lemma mul_single_apply' {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (M : Matrix ι ι R) (p q : ι) (c : R) (x y : ι) :
    (M * Matrix.single p q c) x y = if y = q then M x p * c else 0 := by
  rw [Matrix.mul_apply]
  by_cases hy : y = q
  · subst hy
    simp only [↓reduceIte]
    exact (Finset.sum_eq_single p (fun k _ hkp ↦ by simp [Matrix.single, hkp.symm])
      (fun hp ↦ absurd (Finset.mem_univ p) hp)).trans (by simp)
  · simp only [hy, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.single, Ne.symm hy]

private def conjTransvection {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    {p q : ι} (hpq : p ≠ q) (c : R) (M : Matrix ι ι R) : Matrix ι ι R :=
  (Matrix.GeneralLinearGroup.noncommTransvection hpq c : Matrix ι ι R) * M *
    (((Matrix.GeneralLinearGroup.noncommTransvection hpq c)⁻¹ : GL ι R) : Matrix ι ι R)

private lemma isSimilar_conjTransvection {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    {p q : ι} (hpq : p ≠ q) (c : R) (M : Matrix ι ι R) :
    M.IsSimilar (conjTransvection hpq c M) :=
  isSimilar_iff.mpr ⟨Matrix.GeneralLinearGroup.noncommTransvection hpq c, rfl⟩

private lemma conjTransvection_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    {p q : ι} (hpq : p ≠ q) (c : R) (M : Matrix ι ι R) (x y : ι) :
    conjTransvection hpq c M x y =
      M x y + (if x = p then c * M q y else 0) -
        (if y = q then (M x p + (if x = p then c * M q p else 0)) * c else 0) := by
  rw [conjTransvection, Matrix.GeneralLinearGroup.noncommTransvection_val,
    Matrix.GeneralLinearGroup.noncommTransvection_inv_val]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply,
    Matrix.add_apply, single_mul_apply', mul_single_apply']
  by_cases hy : y = q <;> simp [hy, add_mul]

private lemma conjTransvection_apply_of_ne {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    {p q : ι} (hpq : p ≠ q) (c : R) (M : Matrix ι ι R) {x y : ι} (hxp : x ≠ p) (hyq : y ≠ q) :
    conjTransvection hpq c M x y = M x y := by
  simp [conjTransvection_apply, hxp, hyq]

private lemma conjTransvection_apply_left {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    {p q : ι} (hpq : p ≠ q) (c : R) (M : Matrix ι ι R) {y : ι} (hyq : y ≠ q) :
    conjTransvection hpq c M p y = M p y + c * M q y := by
  simp [conjTransvection_apply, hyq]

private lemma conjTransvection_apply_right {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    {p q : ι} (hpq : p ≠ q) (c : R) (M : Matrix ι ι R) {x : ι} (hxp : x ≠ p) :
    conjTransvection hpq c M x q = M x q - M x p * c := by
  simp [conjTransvection_apply, hxp]

private lemma conjTransvection_apply_diag {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    {p q : ι} (hpq : p ≠ q) (c : R) (M : Matrix ι ι R) :
    conjTransvection hpq c M p q = M p q + c * M q q - (M p p + c * M q p) * c := by
  simp [conjTransvection_apply]

/-- Helper step: if `s, r` are distinct nonzero indices with `N s 0 = g`, `N r 0 = 0`, and
not both `N 0 0 - N r r ∈ Ideal.span {g}` and `N 0 r ∈ Ideal.span {g}`, then `N` is similar to a
matrix `N'` whose `colZeroOffIdeal` strictly contains `Ideal.span {g}`. -/
private lemma exists_isSimilar_colZeroOffIdeal_gt_of_distinct_nonzero {k : ℕ} {R : Type*}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {N : Matrix (Fin (k + 3)) (Fin (k + 3)) R} {g : R}
    {s r : Fin (k + 3)} (hs0 : s ≠ 0) (hr0 : r ≠ 0) (hsr : s ≠ r)
    (hNs0 : N s 0 = g) (hNr0 : N r 0 = 0)
    (hnot : ¬ (N 0 0 - N r r ∈ Ideal.span {g} ∧ N 0 r ∈ Ideal.span {g})) :
    ∃ N' : Matrix (Fin (k + 3)) (Fin (k + 3)) R,
      N.IsSimilar N' ∧ Ideal.span {g} < colZeroOffIdeal N' := by
  by_cases hNsr : N s r ∈ Ideal.span {g}
  · obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hNsr
    let M₀ := conjTransvection hr0.symm u N
    have hM₀_s0 : M₀ s 0 = g :=
      (conjTransvection_apply_of_ne hr0.symm u N hs0 hr0.symm).trans hNs0
    have hM₀_r0 : M₀ r 0 = 0 :=
      (conjTransvection_apply_of_ne hr0.symm u N hr0 hr0.symm).trans hNr0
    have hM₀_sr : M₀ s r = 0 := by
      dsimp only [M₀]
      rw [conjTransvection_apply_right hr0.symm u N hs0, hNs0, hu]
      ring
    have hM₀_00 : M₀ 0 0 = N 0 0 := by
      dsimp only [M₀]
      rw [conjTransvection_apply_left hr0.symm u N hr0.symm, hNr0, mul_zero, add_zero]
    have hM₀_rr : M₀ r r = N r r := by
      dsimp only [M₀]
      rw [conjTransvection_apply_right hr0.symm u N hr0, hNr0, zero_mul, sub_zero]
    have hnot₀ : ¬ (M₀ 0 0 - M₀ r r ∈ Ideal.span {g} ∧ M₀ 0 r ∈ Ideal.span {g}) := by
      rintro ⟨hd₀, h0r₀⟩
      have hd : N 0 0 - N r r ∈ Ideal.span {g} := by rwa [hM₀_00, hM₀_rr] at hd₀
      have hv0r : M₀ 0 r = N 0 r - u * (N 0 0 - N r r) := by
        dsimp only [M₀]
        rw [conjTransvection_apply_diag hr0.symm u N, hNr0]
        ring
      rw [hv0r] at h0r₀
      have h0r : N 0 r ∈ Ideal.span {g} := by
        have hsum := (Ideal.span {g}).add_mem h0r₀ ((Ideal.span {g}).mul_mem_left u hd)
        have heq : N 0 r - u * (N 0 0 - N r r) + u * (N 0 0 - N r r) = N 0 r := by ring
        exact heq ▸ hsum
      exact hnot ⟨hd, h0r⟩
    have hstep₀ : ∃ N' : Matrix (Fin (k + 3)) (Fin (k + 3)) R,
        M₀.IsSimilar N' ∧ Ideal.span {g} < colZeroOffIdeal N' := by
      by_cases hdiff : (M₀ 0 0 - M₀ r r) - M₀ 0 r ∈ Ideal.span {g}
      · have hdiag : M₀ 0 0 - M₀ r r ∉ Ideal.span {g} := fun hd ↦ hnot₀ ⟨hd, by
          have heq : M₀ 0 r = (M₀ 0 0 - M₀ r r) - ((M₀ 0 0 - M₀ r r) - M₀ 0 r) := by ring
          rw [heq]; exact (Ideal.span {g}).sub_mem hd hdiff⟩
        have hfrom_rs_not_mem : ∀ (W : Matrix (Fin (k + 3)) (Fin (k + 3)) R),
            W s 0 = g → W r 0 = 0 → W s r = 0 → W r s ∉ Ideal.span {g} →
            ∃ N' : Matrix (Fin (k + 3)) (Fin (k + 3)) R,
              W.IsSimilar N' ∧ Ideal.span {g} < colZeroOffIdeal N' := by
          intro W hWs0 hWr0 hWsr hWrs
          let T₂ := conjTransvection hsr.symm (1 : R) W
          have hT₂_s0 : T₂ s 0 = g :=
            (conjTransvection_apply_of_ne hsr.symm 1 W hsr hs0.symm).trans hWs0
          have hT₂_r0 : T₂ r 0 = g := by
            dsimp only [T₂]
            rw [conjTransvection_apply_left hsr.symm 1 W hs0.symm, hWr0, hWs0]
            ring
          have hT₂_sr : T₂ s r = 0 := by
            dsimp only [T₂]
            rw [conjTransvection_apply_of_ne hsr.symm 1 W hsr hsr.symm, hWsr]
          by_cases hT₂_rs : T₂ r s ∈ Ideal.span {g}
          · have hnot_both :
                ¬ (T₂ 0 0 - T₂ r r ∈ Ideal.span {g} ∧ T₂ 0 0 - T₂ s s ∈ Ideal.span {g}) := by
              rintro ⟨h0r, h0s⟩
              have hv : T₂ r s = W r s + ((T₂ 0 0 - T₂ r r) - (T₂ 0 0 - T₂ s s)) := by
                dsimp only [T₂]
                rw [conjTransvection_apply_diag hsr.symm 1 W,
                  conjTransvection_apply_of_ne hsr.symm 1 W hr0.symm hs0.symm,
                  conjTransvection_apply_left hsr.symm 1 W hsr.symm,
                  conjTransvection_apply_right hsr.symm 1 W hsr, hWsr]
                ring
              rw [hv] at hT₂_rs
              have hsub := (Ideal.span {g}).sub_mem hT₂_rs ((Ideal.span {g}).sub_mem h0r h0s)
              rw [add_sub_cancel_right] at hsub
              exact hWrs hsub
            obtain ⟨N', hsimT₂, hltT₂⟩ := exists_isSimilar_colZeroOffIdeal_gt_of_both_eq_g
              hs0 hr0 hsr hT₂_s0 hT₂_r0 hT₂_sr hT₂_rs hnot_both
            exact ⟨N', (isSimilar_conjTransvection hsr.symm 1 W).trans hsimT₂, hltT₂⟩
          · let T₂' := conjTransvection hsr (-1 : R) T₂
            have hT₂'_r0 : T₂' r 0 = g :=
              (conjTransvection_apply_of_ne hsr (-1) T₂ hsr.symm hr0.symm).trans hT₂_r0
            have hT₂'_s0 : T₂' s 0 = 0 := by
              dsimp only [T₂']
              rw [conjTransvection_apply_left hsr (-1) T₂ hr0.symm, hT₂_s0, hT₂_r0]
              ring
            have hT₂'_rs : T₂' r s ∉ Ideal.span {g} := by
              have hv : T₂' r s = T₂ r s :=
                conjTransvection_apply_of_ne hsr (-1) T₂ hsr.symm hsr
              rwa [hv]
            obtain ⟨N', hsimT₂', hltT₂'⟩ := exists_isSimilar_colZeroOffIdeal_gt_of_off_not_mem
              hr0 hs0 hsr.symm hT₂'_r0 hT₂'_s0 hT₂'_rs
            exact ⟨N', ((isSimilar_conjTransvection hsr.symm 1 W).trans
              (isSimilar_conjTransvection hsr (-1) T₂)).trans hsimT₂', hltT₂'⟩
        by_cases hrrss : M₀ r r - M₀ s s ∈ Ideal.span {g}
        · by_cases hrs : M₀ r s ∈ Ideal.span {g}
          · let T₂ := conjTransvection hsr.symm (1 : R) M₀
            have hT₂_s0 : T₂ s 0 = g :=
              (conjTransvection_apply_of_ne hsr.symm 1 M₀ hsr hs0.symm).trans hM₀_s0
            have hT₂_r0 : T₂ r 0 = g := by
              dsimp only [T₂]
              rw [conjTransvection_apply_left hsr.symm 1 M₀ hs0.symm, hM₀_r0, hM₀_s0]
              ring
            have hT₂_sr : T₂ s r = 0 := by
              dsimp only [T₂]
              rw [conjTransvection_apply_of_ne hsr.symm 1 M₀ hsr hsr.symm, hM₀_sr]
            have hT₂_rs : T₂ r s ∈ Ideal.span {g} := by
              have hv : T₂ r s = M₀ r s + (M₀ s s - M₀ r r) := by
                dsimp only [T₂]
                rw [conjTransvection_apply_diag hsr.symm 1 M₀, hM₀_sr]
                ring
              rw [hv]
              have heq : M₀ r s + (M₀ s s - M₀ r r) = M₀ r s - (M₀ r r - M₀ s s) := by ring
              rw [heq]; exact (Ideal.span {g}).sub_mem hrs hrrss
            have hnot_both :
                ¬ (T₂ 0 0 - T₂ r r ∈ Ideal.span {g} ∧ T₂ 0 0 - T₂ s s ∈ Ideal.span {g}) := by
              rintro ⟨_, h0s⟩
              have hv : T₂ 0 0 - T₂ s s = M₀ 0 0 - M₀ s s := by
                dsimp only [T₂]
                rw [conjTransvection_apply_of_ne hsr.symm 1 M₀ hr0.symm hs0.symm,
                  conjTransvection_apply_right hsr.symm 1 M₀ hsr, hM₀_sr]
                ring
              have h0s' : M₀ 0 0 - M₀ s s ∈ Ideal.span {g} := hv ▸ h0s
              have heq : M₀ 0 0 - M₀ r r = (M₀ 0 0 - M₀ s s) - (M₀ r r - M₀ s s) := by ring
              exact hdiag (heq ▸ (Ideal.span {g}).sub_mem h0s' hrrss)
            obtain ⟨N', hsimT₂, hltT₂⟩ := exists_isSimilar_colZeroOffIdeal_gt_of_both_eq_g
              hs0 hr0 hsr hT₂_s0 hT₂_r0 hT₂_sr hT₂_rs hnot_both
            exact ⟨N', (isSimilar_conjTransvection hsr.symm 1 M₀).trans hsimT₂, hltT₂⟩
          · exact hfrom_rs_not_mem M₀ hM₀_s0 hM₀_r0 hM₀_sr hrs
        · by_cases hrs : M₀ r s ∈ Ideal.span {g}
          · let T := conjTransvection hsr (1 : R) M₀
            have hT_s0 : T s 0 = g := by
              dsimp only [T]
              rw [conjTransvection_apply_left hsr 1 M₀ hr0.symm, hM₀_s0, hM₀_r0]
              ring
            have hT_r0 : T r 0 = 0 :=
              (conjTransvection_apply_of_ne hsr 1 M₀ hsr.symm hr0.symm).trans hM₀_r0
            have hT_sr : T s r ∉ Ideal.span {g} := by
              have hv : T s r = (M₀ r r - M₀ s s) - M₀ r s := by
                dsimp only [T]
                rw [conjTransvection_apply_diag hsr 1 M₀, hM₀_sr]
                ring
              rw [hv]
              intro hmem
              have hsum := (Ideal.span {g}).add_mem hmem hrs
              have heq : (M₀ r r - M₀ s s) - M₀ r s + M₀ r s = M₀ r r - M₀ s s := by ring
              exact hrrss (heq ▸ hsum)
            obtain ⟨N', hsimT, hltT⟩ := exists_isSimilar_colZeroOffIdeal_gt_of_off_not_mem
              hs0 hr0 hsr hT_s0 hT_r0 hT_sr
            exact ⟨N', (isSimilar_conjTransvection hsr 1 M₀).trans hsimT, hltT⟩
          · exact hfrom_rs_not_mem M₀ hM₀_s0 hM₀_r0 hM₀_sr hrs
      · let N₁ := conjTransvection hr0 (1 : R) M₀
        have hN₁_s0 : N₁ s 0 = g := by
          simp only [N₁, conjTransvection_apply, hsr, ↓reduceIte, add_zero, hM₀_s0, hM₀_sr,
            zero_mul, sub_zero]
        have hN₁_r0 : N₁ r 0 ∉ Ideal.span {g} := by
          have hv : N₁ r 0 = M₀ 0 0 - (M₀ r r + M₀ 0 r) := by
            simp only [N₁, conjTransvection_apply, ↓reduceIte, hM₀_r0, one_mul, zero_add, mul_one]
          rw [hv]
          intro hmem
          have heq : M₀ 0 0 - (M₀ r r + M₀ 0 r) = (M₀ 0 0 - M₀ r r) - M₀ 0 r := by ring
          exact hdiff (heq ▸ hmem)
        have hle₁ : Ideal.span {g} ≤ colZeroOffIdeal N₁ := by
          rw [← hN₁_s0]
          exact (Ideal.span_singleton_le_iff_mem _).mpr (mem_colZeroOffIdeal_of_ne_zero N₁ hs0)
        refine ⟨N₁, isSimilar_conjTransvection hr0 1 M₀, lt_of_le_of_ne hle₁ ?_⟩
        intro heq
        exact hN₁_r0 (heq ▸ mem_colZeroOffIdeal_of_ne_zero N₁ hr0)
    obtain ⟨N', hsim₀, hlt⟩ := hstep₀
    exact ⟨N', (isSimilar_conjTransvection hr0.symm u N).trans hsim₀, hlt⟩
  · exact exists_isSimilar_colZeroOffIdeal_gt_of_off_not_mem hs0 hr0 hsr hNs0 hNr0 hNsr

/-- When `nonScalarIdeal M = ⊤` and `colZeroOffIdeal M ≠ ⊤`, a finite sequence of elementary
transvection conjugations and `2 × 2` Bezout updates produces a similar matrix whose
`colZeroOffIdeal` strictly ascends. -/
private lemma exists_isSimilar_colZeroOffIdeal_gt {k : ℕ} {R : Type*} [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R] {M : Matrix (Fin (k + 3)) (Fin (k + 3)) R}
    (hns : nonScalarIdeal M = ⊤) (hne_top : colZeroOffIdeal M ≠ ⊤) :
    ∃ M' : Matrix (Fin (k + 3)) (Fin (k + 3)) R,
      M.IsSimilar M' ∧ colZeroOffIdeal M < colZeroOffIdeal M' := by
  obtain ⟨g, M₁, hsim₁, hg_span, hM₁_10, hM₁_tail⟩ := exists_colZero_compressed M
  have hns₁ : nonScalarIdeal M₁ = ⊤ := (IsSimilar.nonScalarIdeal_eq hsim₁).symm.trans hns
  have hg_ne_top : Ideal.span {g} ≠ ⊤ := by rwa [hg_span]
  have hnot_le : ¬ (nonScalarIdeal M₁ ≤ Ideal.span {g}) := by
    rw [hns₁, top_le_iff]; exact hg_ne_top
  rw [nonScalarIdeal_le_iff, not_and_or] at hnot_le
  have h10 : (1 : Fin (k + 3)) ≠ 0 := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  have h20 : (2 : Fin (k + 3)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    change 2 % (k + 3) = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have h12 : (1 : Fin (k + 3)) ≠ 2 := by
    intro h
    have hv := congrArg Fin.val h
    change 1 = 2 % (k + 3) at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hswap0 : Equiv.swap (1 : Fin (k + 3)) 2 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne h10.symm h20.symm
  have hfrom_20_10_02 : ∀ (W : Matrix (Fin (k + 3)) (Fin (k + 3)) R),
      W 2 0 = g → W 1 0 = 0 → W 0 2 ∉ Ideal.span {g} →
      ∃ M' : Matrix (Fin (k + 3)) (Fin (k + 3)) R,
        W.IsSimilar M' ∧ Ideal.span {g} < colZeroOffIdeal M' := by
    intro W hW20 hW10 hW02
    by_cases hW01 : W 0 1 ∈ Ideal.span {g}
    · let M₃ := conjTransvection h12.symm (-1 : R) W
      have hM₃_20 : M₃ 2 0 = g := by
        simp [M₃, conjTransvection_apply, hW20, hW10]
      have hM₃_10 : M₃ 1 0 = 0 := by
        simp [M₃, conjTransvection_apply, h12, hW10]
      have hM₃_01 : M₃ 0 1 ∉ Ideal.span {g} := by
        have hv : M₃ 0 1 = W 0 1 + W 0 2 := by
          simp [M₃, conjTransvection_apply, h20.symm]
        rw [hv]
        intro hmem
        have hsub : W 0 1 + W 0 2 - W 0 1 ∈ Ideal.span {g} :=
          (Ideal.span {g}).sub_mem hmem hW01
        rw [add_sub_cancel_left] at hsub
        exact hW02 hsub
      obtain ⟨M', hsim₃, hlt⟩ := exists_isSimilar_colZeroOffIdeal_gt_of_distinct_nonzero
        h20 h10 h12.symm hM₃_20 hM₃_10 (fun h ↦ hM₃_01 h.2)
      exact ⟨M', (isSimilar_conjTransvection h12.symm (-1) W).trans hsim₃, hlt⟩
    · exact exists_isSimilar_colZeroOffIdeal_gt_of_distinct_nonzero
        h20 h10 h12.symm hW20 hW10 (fun h ↦ hW01 h.2)
  have hfrom_10_20_01 : ∀ (W : Matrix (Fin (k + 3)) (Fin (k + 3)) R),
      W 1 0 = g → W 2 0 = 0 → W 0 1 ∉ Ideal.span {g} →
      ∃ M' : Matrix (Fin (k + 3)) (Fin (k + 3)) R,
        W.IsSimilar M' ∧ Ideal.span {g} < colZeroOffIdeal M' := by
    intro W hW10 hW20 hW01
    let σ := Equiv.swap (1 : Fin (k + 3)) 2
    let M₂ := W.reindex σ σ
    have hM₂_20 : M₂ 2 0 = g := by change W (σ 2) (σ 0) = g; simp [σ, hswap0, hW10]
    have hM₂_10 : M₂ 1 0 = 0 := by change W (σ 1) (σ 0) = 0; simp [σ, hswap0, hW20]
    have hM₂_02 : M₂ 0 2 ∉ Ideal.span {g} := by
      change W (σ 0) (σ 2) ∉ Ideal.span {g}; simpa [σ, hswap0] using hW01
    obtain ⟨M', hsim₂, hlt⟩ := hfrom_20_10_02 M₂ hM₂_20 hM₂_10 hM₂_02
    exact ⟨M', (isSimilar_reindex_self W σ).trans hsim₂, hlt⟩
  have hstep : ∃ M' : Matrix (Fin (k + 3)) (Fin (k + 3)) R,
      M₁.IsSimilar M' ∧ Ideal.span {g} < colZeroOffIdeal M' := by
    rcases hnot_le with hdiag | hoff
    · push Not at hdiag
      rcases hdiag with ⟨p, q, hpq_not_mem⟩
      have hex_r : ∃ r : Fin (k + 3), r ≠ 0 ∧ M₁ 0 0 - M₁ r r ∉ Ideal.span {g} := by
        by_cases hp : M₁ 0 0 - M₁ p p ∈ Ideal.span {g}
        · have hq : M₁ 0 0 - M₁ q q ∉ Ideal.span {g} := fun hq ↦ hpq_not_mem <| by
            have heq : M₁ p p - M₁ q q = (M₁ 0 0 - M₁ q q) - (M₁ 0 0 - M₁ p p) := by ring
            rw [heq]; exact (Ideal.span {g}).sub_mem hq hp
          exact ⟨q, fun h0 ↦ hq (by subst h0; simp), hq⟩
        · exact ⟨p, fun h0 ↦ hp (by subst h0; simp), hp⟩
      rcases hex_r with ⟨r, hr0, hr_diag⟩
      by_cases hr1 : r = 1
      · subst hr1
        by_cases hM₁_01 : M₁ 0 1 ∈ Ideal.span {g}
        · let N := conjTransvection h10.symm (1 : R) M₁
          have hN_10 : N 1 0 = g := by
            simp [N, conjTransvection_apply, h10, h10.symm, hM₁_10]
          have hN_20 : N 2 0 = 0 := by
            simp [N, conjTransvection_apply, h20, h10.symm, hM₁_tail 2 h20 h12.symm]
          have hN_01 : N 0 1 ∉ Ideal.span {g} := by
            have hv : N 0 1 = M₁ 0 1 + M₁ 1 1 - (M₁ 0 0 + M₁ 1 0) := by
              simp [N, conjTransvection_apply]
            rw [hv, hM₁_10]
            intro hmem
            have hsub1 : (M₁ 0 1 + M₁ 1 1 - (M₁ 0 0 + g)) - M₁ 0 1 ∈ Ideal.span {g} :=
              (Ideal.span {g}).sub_mem hmem hM₁_01
            have hadd :
                ((M₁ 0 1 + M₁ 1 1 - (M₁ 0 0 + g)) - M₁ 0 1) + g ∈ Ideal.span {g} :=
              (Ideal.span {g}).add_mem hsub1 (Ideal.subset_span (Set.mem_singleton g))
            have hneg :
                -(((M₁ 0 1 + M₁ 1 1 - (M₁ 0 0 + g)) - M₁ 0 1) + g) ∈ Ideal.span {g} :=
              (Ideal.span {g}).neg_mem hadd
            have heq :
                -(((M₁ 0 1 + M₁ 1 1 - (M₁ 0 0 + g)) - M₁ 0 1) + g) = M₁ 0 0 - M₁ 1 1 := by
              ring
            exact hr_diag (heq ▸ hneg)
          obtain ⟨M', hsimN, hlt⟩ := hfrom_10_20_01 N hN_10 hN_20 hN_01
          exact ⟨M', (isSimilar_conjTransvection h10.symm 1 M₁).trans hsimN, hlt⟩
        · exact hfrom_10_20_01 M₁ hM₁_10 (hM₁_tail 2 h20 h12.symm) hM₁_01
      · exact exists_isSimilar_colZeroOffIdeal_gt_of_distinct_nonzero
          h10 hr0 (Ne.symm hr1) hM₁_10 (hM₁_tail r hr0 hr1) (fun h ↦ hr_diag h.1)
    · push Not at hoff
      rcases hoff with ⟨p, q, hpq, hpq_not_mem⟩
      have hq0 : q ≠ 0 := by
        rintro rfl
        have hmem : M₁ p 0 ∈ Ideal.span {g} := by
          by_cases hp1 : p = 1
          · subst hp1; rw [hM₁_10]; exact Ideal.subset_span (Set.mem_singleton g)
          · rw [hM₁_tail p hpq hp1]; exact Ideal.zero_mem _
        exact hpq_not_mem hmem
      by_cases hp0 : p = 0
      · subst hp0
        by_cases hq1 : q = 1
        · subst hq1
          exact hfrom_10_20_01 M₁ hM₁_10 (hM₁_tail 2 h20 h12.symm) hpq_not_mem
        · exact exists_isSimilar_colZeroOffIdeal_gt_of_distinct_nonzero
            h10 hq0 (Ne.symm hq1) hM₁_10 (hM₁_tail q hq0 hq1) (fun h ↦ hpq_not_mem h.2)
      · by_cases hq1 : q = 1
        · subst hq1
          let σ := Equiv.swap (1 : Fin (k + 3)) 2
          let M₂ := M₁.reindex σ σ
          have hM₂_20 : M₂ 2 0 = g := by
            change M₁ (σ 2) (σ 0) = g; simp [σ, hswap0, hM₁_10]
          have hM₂_10 : M₂ 1 0 = 0 := by
            change M₁ (σ 1) (σ 0) = 0; simp [σ, hswap0, hM₁_tail 2 h20 h12.symm]
          let p' := σ p
          have hp'0 : p' ≠ 0 := fun h ↦ hp0 (σ.injective (h.trans hswap0.symm))
          have hp'2 : p' ≠ 2 := fun h ↦
            hpq (σ.injective (h.trans (Equiv.swap_apply_left (1 : Fin (k + 3)) 2).symm))
          have hM₂_p'2 : M₂ p' 2 ∉ Ideal.span {g} := by
            change M₁ (σ (σ p)) (σ 2) ∉ Ideal.span {g}
            simpa [σ] using hpq_not_mem
          by_cases hp'1 : p' = 1
          · rw [hp'1] at hM₂_p'2
            by_cases hM₂_02 : M₂ 0 2 ∈ Ideal.span {g}
            · let M₃ := conjTransvection h10.symm (1 : R) M₂
              have hM₃_20 : M₃ 2 0 = g := by
                simp [M₃, conjTransvection_apply, h20, h10.symm, hM₂_20]
              have hM₃_10 : M₃ 1 0 = 0 := by
                simp [M₃, conjTransvection_apply, h10, h10.symm, hM₂_10]
              have hM₃_02 : M₃ 0 2 ∉ Ideal.span {g} := by
                have hv : M₃ 0 2 = M₂ 0 2 + M₂ 1 2 := by
                  simp [M₃, conjTransvection_apply, h12.symm]
                rw [hv]
                intro hmem
                have hsub : M₂ 0 2 + M₂ 1 2 - M₂ 0 2 ∈ Ideal.span {g} :=
                  (Ideal.span {g}).sub_mem hmem hM₂_02
                rw [add_sub_cancel_left] at hsub
                exact hM₂_p'2 hsub
              obtain ⟨M', hsim₃, hlt⟩ := hfrom_20_10_02 M₃ hM₃_20 hM₃_10 hM₃_02
              exact ⟨M', ((isSimilar_reindex_self M₁ σ).trans
                (isSimilar_conjTransvection h10.symm 1 M₂)).trans hsim₃, hlt⟩
            · obtain ⟨M', hsim₂, hlt⟩ := hfrom_20_10_02 M₂ hM₂_20 hM₂_10 hM₂_02
              exact ⟨M', (isSimilar_reindex_self M₁ σ).trans hsim₂, hlt⟩
          · by_cases hM₂_02 : M₂ 0 2 ∈ Ideal.span {g}
            · let M₃ := conjTransvection (Ne.symm hp'0) (1 : R) M₂
              have hM₃_20 : M₃ 2 0 = g := by
                simp [M₃, conjTransvection_apply, h20, Ne.symm hp'0, hM₂_20]
              have hM₃_10 : M₃ 1 0 = 0 := by
                simp [M₃, conjTransvection_apply, h10, Ne.symm hp'0, hM₂_10]
              have hM₃_02 : M₃ 0 2 ∉ Ideal.span {g} := by
                have hv : M₃ 0 2 = M₂ 0 2 + M₂ p' 2 := by
                  simp [M₃, conjTransvection_apply, Ne.symm hp'2]
                rw [hv]
                intro hmem
                have hsub : M₂ 0 2 + M₂ p' 2 - M₂ 0 2 ∈ Ideal.span {g} :=
                  (Ideal.span {g}).sub_mem hmem hM₂_02
                rw [add_sub_cancel_left] at hsub
                exact hM₂_p'2 hsub
              obtain ⟨M', hsim₃, hlt⟩ := hfrom_20_10_02 M₃ hM₃_20 hM₃_10 hM₃_02
              exact ⟨M', ((isSimilar_reindex_self M₁ σ).trans
                (isSimilar_conjTransvection (Ne.symm hp'0) 1 M₂)).trans hsim₃, hlt⟩
            · obtain ⟨M', hsim₂, hlt⟩ := hfrom_20_10_02 M₂ hM₂_20 hM₂_10 hM₂_02
              exact ⟨M', (isSimilar_reindex_self M₁ σ).trans hsim₂, hlt⟩
        · by_cases hp1 : p = 1
          · subst hp1
            let σ := Equiv.swap (1 : Fin (k + 3)) q
            let M₂ := M₁.reindex σ σ
            have hswapq0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne h10.symm hq0.symm
            have hM₂_q0 : M₂ q 0 = g := by
              change M₁ (σ q) (σ 0) = g
              rw [Equiv.swap_apply_right, hswapq0]; exact hM₁_10
            have hM₂_10 : M₂ 1 0 = 0 := by
              change M₁ (σ 1) (σ 0) = 0
              rw [Equiv.swap_apply_left, hswapq0]; exact hM₁_tail q hq0 hq1
            have hM₂_q1 : M₂ q 1 ∉ Ideal.span {g} := by
              change M₁ (σ q) (σ 1) ∉ Ideal.span {g}; simpa [σ] using hpq_not_mem
            by_cases hM₂_01 : M₂ 0 1 ∈ Ideal.span {g}
            · let M₃ := conjTransvection hq0.symm (1 : R) M₂
              have hM₃_q0 : M₃ q 0 = g := by
                simp [M₃, conjTransvection_apply, hq0, hq0.symm, hM₂_q0]
              have hM₃_10 : M₃ 1 0 = 0 := by
                simp [M₃, conjTransvection_apply, h10, hq0.symm, hM₂_10]
              have hM₃_01 : M₃ 0 1 ∉ Ideal.span {g} := by
                have hv : M₃ 0 1 = M₂ 0 1 + M₂ q 1 := by
                  simp [M₃, conjTransvection_apply, Ne.symm hq1]
                rw [hv]
                intro hmem
                have hsub : M₂ 0 1 + M₂ q 1 - M₂ 0 1 ∈ Ideal.span {g} :=
                  (Ideal.span {g}).sub_mem hmem hM₂_01
                rw [add_sub_cancel_left] at hsub
                exact hM₂_q1 hsub
              obtain ⟨M', hsim₃, hlt⟩ := exists_isSimilar_colZeroOffIdeal_gt_of_distinct_nonzero
                hq0 h10 hq1 hM₃_q0 hM₃_10 (fun h ↦ hM₃_01 h.2)
              exact ⟨M', ((isSimilar_reindex_self M₁ σ).trans
                (isSimilar_conjTransvection hq0.symm 1 M₂)).trans hsim₃, hlt⟩
            · obtain ⟨M', hsim₂, hlt⟩ := exists_isSimilar_colZeroOffIdeal_gt_of_distinct_nonzero
                hq0 h10 hq1 hM₂_q0 hM₂_10 (fun h ↦ hM₂_01 h.2)
              exact ⟨M', (isSimilar_reindex_self M₁ σ).trans hsim₂, hlt⟩
          · by_cases hM₁_0q : M₁ 0 q ∈ Ideal.span {g}
            · let M₂ := conjTransvection (Ne.symm hp0) (1 : R) M₁
              have hM₂_10 : M₂ 1 0 = g := by
                simp [M₂, conjTransvection_apply, h10, Ne.symm hp0, hM₁_10]
              have hM₂_q0 : M₂ q 0 = 0 := by
                simp [M₂, conjTransvection_apply, hq0, Ne.symm hp0, hM₁_tail q hq0 hq1]
              have hM₂_0q : M₂ 0 q ∉ Ideal.span {g} := by
                have hv : M₂ 0 q = M₁ 0 q + M₁ p q := by
                  simp [M₂, conjTransvection_apply, hpq.symm]
                rw [hv]
                intro hmem
                have hsub : M₁ 0 q + M₁ p q - M₁ 0 q ∈ Ideal.span {g} :=
                  (Ideal.span {g}).sub_mem hmem hM₁_0q
                rw [add_sub_cancel_left] at hsub
                exact hpq_not_mem hsub
              obtain ⟨M', hsim₂, hlt⟩ := exists_isSimilar_colZeroOffIdeal_gt_of_distinct_nonzero
                h10 hq0 (Ne.symm hq1) hM₂_10 hM₂_q0 (fun h ↦ hM₂_0q h.2)
              exact ⟨M', (isSimilar_conjTransvection (Ne.symm hp0) 1 M₁).trans hsim₂, hlt⟩
            · exact exists_isSimilar_colZeroOffIdeal_gt_of_distinct_nonzero
                h10 hq0 (Ne.symm hq1) hM₁_10 (hM₁_tail q hq0 hq1) (fun h ↦ hM₁_0q h.2)
  obtain ⟨M', hsim', hlt⟩ := hstep
  exact ⟨M', hsim₁.trans hsim', hg_span ▸ hlt⟩

private lemma exists_entry_zero_one_eq_one_of_colZeroOffIdeal_eq_top {k : ℕ} {R : Type*}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {M : Matrix (Fin (k + 3)) (Fin (k + 3)) R} (hcol : colZeroOffIdeal M = ⊤) :
    ∃ B : Matrix (Fin (k + 3)) (Fin (k + 3)) R, M.IsSimilar B ∧ B 0 1 = 1 := by
  obtain ⟨g, M₁, hsim₁, hg_span, hM₁_10, _⟩ := exists_colZero_compressed M
  have hg_top : Ideal.span {g} = ⊤ := hg_span.trans hcol
  have hgu : IsUnit g := Ideal.span_singleton_eq_top.mp hg_top
  let d := Matrix.GeneralLinearGroup.diagUpdate (1 : Fin (k + 3)) hgu.unit⁻¹
  let M₂ : Matrix (Fin (k + 3)) (Fin (k + 3)) R :=
    (d : Matrix _ _ R) * M₁ * ((d⁻¹ : GL (Fin (k + 3)) R) : Matrix _ _ R)
  have hM₂_10 : M₂ 1 0 = 1 := by
    have h01 : (0 : Fin (k + 3)) ≠ 1 := by intro h; have hv := congrArg Fin.val h; simp at hv
    dsimp only [M₂, d]
    rw [Matrix.GeneralLinearGroup.diagUpdate_val, Matrix.GeneralLinearGroup.diagUpdate_inv_val]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.add_apply,
      single_mul_apply', mul_single_apply', h01, ↓reduceIte, add_zero, hM₁_10]
    calc
      g + ((↑hgu.unit⁻¹ : R) - 1) * g = (↑hgu.unit⁻¹ : R) * (hgu.unit : R) := by
        rw [sub_mul, one_mul, add_sub_cancel, IsUnit.unit_spec]
      _ = 1 := Units.inv_mul hgu.unit
  let τ := Equiv.swap (0 : Fin (k + 3)) 1
  let B := M₂.reindex τ τ
  refine ⟨B, (hsim₁.trans (isSimilar_iff.mpr ⟨d, rfl⟩)).trans
    (isSimilar_reindex_self M₂ τ), ?_⟩
  change M₂ (τ 0) (τ 1) = 1
  simp [τ, hM₂_10]

private lemma exists_entry_zero_one_eq_one_of_wellFounded {k : ℕ} {R : Type*} [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R] :
    ∀ (J : Ideal R) (M : Matrix (Fin (k + 3)) (Fin (k + 3)) R),
      colZeroOffIdeal M = J →
      nonScalarIdeal M = ⊤ →
      ∃ B : Matrix (Fin (k + 3)) (Fin (k + 3)) R, M.IsSimilar B ∧ B 0 1 = 1 := by
  intro J
  induction J using (inferInstance : WellFounded (fun a b : Ideal R ↦ b < a)).induction with
  | h J ih =>
    intro M hJ hns
    by_cases htop : J = ⊤
    · exact exists_entry_zero_one_eq_one_of_colZeroOffIdeal_eq_top (hJ.trans htop)
    · obtain ⟨M', hsim', hlt⟩ := exists_isSimilar_colZeroOffIdeal_gt hns (hJ ▸ htop)
      have hns' : nonScalarIdeal M' = ⊤ := (IsSimilar.nonScalarIdeal_eq hsim').symm.trans hns
      obtain ⟨B, hsimB, hB01⟩ := ih (colZeroOffIdeal M') (hJ ▸ hlt) M' rfl hns'
      exact ⟨B, hsim'.trans hsimB, hB01⟩

private lemma nonScalarIdeal_reindex_eq {ι ι' R : Type*} [CommRing R] (e : ι ≃ ι')
    (A : Matrix ι ι R) :
    nonScalarIdeal (A.reindex e e) = nonScalarIdeal A := by
  apply le_antisymm
  · rw [nonScalarIdeal_le_iff]
    refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
    · exact diag_sub_diag_mem_nonScalarIdeal A (e.symm i) (e.symm j)
    · exact offDiag_mem_nonScalarIdeal A (fun h ↦ hij (e.symm.injective h))
  · rw [nonScalarIdeal_le_iff]
    refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
    · simpa using diag_sub_diag_mem_nonScalarIdeal (A.reindex e e) (e i) (e j)
    · simpa using offDiag_mem_nonScalarIdeal (A.reindex e e) (fun h ↦ hij (e.injective h))

private lemma reindex_mul_reindex {ι ι' R : Type*} [Fintype ι] [Fintype ι']
    [NonUnitalNonAssocSemiring R] (e : ι ≃ ι') (P Q : Matrix ι' ι' R) :
    P.reindex e.symm e.symm * Q.reindex e.symm e.symm = (P * Q).reindex e.symm e.symm := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  exact Equiv.sum_comp e (fun k ↦ P (e i) k * Q k (e j))

private lemma isSimilar_of_reindex_isSimilar {ι ι' R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] [CommRing R] (e : ι ≃ ι')
    {A B : Matrix ι ι R} (hsim : (A.reindex e e).IsSimilar (B.reindex e e)) :
    A.IsSimilar B := by
  obtain ⟨g', hg'⟩ := isSimilar_iff.mp hsim
  have hre_one : (1 : Matrix ι' ι' R).reindex e.symm e.symm = 1 := by
    ext i j; simp [Matrix.one_apply]
  let g : GL ι R :=
    { val := (g' : Matrix ι' ι' R).reindex e.symm e.symm
      inv := g'.inv.reindex e.symm e.symm
      val_inv := by rw [reindex_mul_reindex, g'.val_inv, hre_one]
      inv_val := by rw [reindex_mul_reindex, g'.inv_val, hre_one] }
  refine isSimilar_iff.mpr ⟨g, ?_⟩
  have h1 : (A.reindex e e).reindex e.symm e.symm = A := by
    ext i j; simp
  have h2 : (B.reindex e e).reindex e.symm e.symm = B := by
    ext i j; simp
  calc
    (g : Matrix ι ι R) * A * g.inv
      = ((g' : Matrix ι' ι' R) * (A.reindex e e) * g'.inv).reindex e.symm e.symm := by
          change ((g' : Matrix ι' ι' R).reindex e.symm e.symm) * A *
              (g'.inv.reindex e.symm e.symm) =
            ((g' : Matrix ι' ι' R) * (A.reindex e e) * g'.inv).reindex e.symm e.symm
          conv_lhs => rw [← h1]
          rw [reindex_mul_reindex, reindex_mul_reindex]
    _ = (B.reindex e e).reindex e.symm e.symm := by rw [hg']
    _ = B := h2

/-- Over a principal ideal domain `R`, if `3 ≤ n` and `A : Matrix (Fin n) (Fin n) R` has unit
non-scalar ideal `nonScalarIdeal A = ⊤`, then `A` is `GL (Fin n) R`-similar to a matrix `B` with
`B ⟨0, _⟩ ⟨1, _⟩ = 1`. -/
theorem exists_entry_zero_one_eq_one_and_isSimilar_of_nonScalarIdeal_eq_top {R : Type*}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {n : ℕ} (hn : 3 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hns : nonScalarIdeal A = ⊤) :
    ∃ B : Matrix (Fin n) (Fin n) R, A.IsSimilar B ∧ B ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  let e : Fin (3 + k) ≃ Fin (k + 3) := finCongr (Nat.add_comm 3 k)
  let A' : Matrix (Fin (k + 3)) (Fin (k + 3)) R := A.reindex e e
  have hns' : nonScalarIdeal A' = ⊤ := (nonScalarIdeal_reindex_eq e A).trans hns
  obtain ⟨B', hsim', hB'01⟩ :=
    exists_entry_zero_one_eq_one_of_wellFounded (colZeroOffIdeal A') A' rfl hns'
  let B : Matrix (Fin (3 + k)) (Fin (3 + k)) R := B'.reindex e.symm e.symm
  have hB_reindex : B.reindex e e = B' := by
    ext i j; simp [B]
  refine ⟨B, isSimilar_of_reindex_isSimilar e (hB_reindex ▸ hsim'), ?_⟩
  change B' (e ⟨0, by omega⟩) (e ⟨1, by omega⟩) = 1
  exact hB'01

/-- **Laffey–Reams–Stasinski Normal Form over Principal Ideal Domains.** Let `R` be a principal
ideal domain, `3 ≤ n`, and `A : Matrix (Fin n) (Fin n) R` be a non-scalar matrix. Then `A` is
`GL (Fin n) R`-similar to a matrix `B` whose image in
`Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {B ⟨0, _⟩ ⟨1, _⟩})` is a scalar matrix
(equivalently, `Ideal.span {B ⟨0, _⟩ ⟨1, _⟩} = nonScalarIdeal A`). -/
theorem exists_isSimilar_map_quotient_entry_zero_one_mem_range_scalar {R : Type*}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {n : ℕ} (hn : 3 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : A ∉ Set.range (Matrix.scalar (Fin n))) :
    ∃ B : Matrix (Fin n) (Fin n) R,
      A.IsSimilar B ∧
      B.map (Ideal.Quotient.mk (Ideal.span {B ⟨0, by omega⟩ ⟨1, by omega⟩})) ∈
        Set.range (Matrix.scalar (Fin n)) := by
  have hn_pos : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn_pos⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let d : R := Submodule.IsPrincipal.generator (nonScalarIdeal A)
  have hd_span : Ideal.span {d} = nonScalarIdeal A :=
    Submodule.IsPrincipal.span_singleton_generator (nonScalarIdeal A)
  have hd0 : d ≠ 0 := by
    intro h0
    apply hA
    rw [← nonScalarIdeal_eq_bot_iff, ← hd_span, h0, Ideal.span_singleton_eq_bot]
  have hentry : ∀ i j : Fin n, ∃ c : R, A i j - (if i = j then A i₀ i₀ else 0) = d * c := by
    intro i j
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      have hmem : A j j - A i₀ i₀ ∈ Ideal.span {d} :=
        hd_span ▸ diag_sub_diag_mem_nonScalarIdeal A j i₀
      exact Ideal.mem_span_singleton.mp hmem
    · simp only [hij, ↓reduceIte, sub_zero]
      have hmem : A i j ∈ Ideal.span {d} := hd_span ▸ offDiag_mem_nonScalarIdeal A hij
      exact Ideal.mem_span_singleton.mp hmem
  let A' : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ Classical.choose (hentry i j)
  have hA' : ∀ i j : Fin n, A i j - (if i = j then A i₀ i₀ else 0) = d * A' i j :=
    fun i j ↦ Classical.choose_spec (hentry i j)
  have hA_eq : A = Matrix.scalar (Fin n) (A i₀ i₀) + d • A' := by
    ext i j
    have hij := hA' i j
    by_cases h : i = j
    · simp only [h, ↓reduceIte] at hij
      rw [h]
      simp only [Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
        smul_eq_mul]
      calc
        A j j = A i₀ i₀ + (A j j - A i₀ i₀) := by ring
        _ = A i₀ i₀ + d * A' j j := by rw [hij]
    · simp only [h, ↓reduceIte, sub_zero] at hij
      have hsc : (Matrix.scalar (Fin n) (A i₀ i₀)) i j = 0 := by
        simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h]
      simp only [Matrix.add_apply, hsc, zero_add, Matrix.smul_apply, smul_eq_mul]
      exact hij
  have hns' : nonScalarIdeal A' = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hle : nonScalarIdeal A ≤ Ideal.span {d} * nonScalarIdeal A' := by
      rw [nonScalarIdeal_le_iff]
      refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
      · have hdiff : A i i - A j j = d * (A' i i - A' j j) := by
          have hi := hA' i i
          have hj := hA' j j
          simp only [↓reduceIte] at hi hj
          calc
            A i i - A j j = (A i i - A i₀ i₀) - (A j j - A i₀ i₀) := by ring
            _ = d * A' i i - d * A' j j := by rw [hi, hj]
            _ = d * (A' i i - A' j j) := by ring
        rw [hdiff]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton d))
          (diag_sub_diag_mem_nonScalarIdeal A' i j)
      · have hoff : A i j = d * A' i j := by
          have hij' := hA' i j
          simp only [hij, ↓reduceIte, sub_zero] at hij'
          exact hij'
        rw [hoff]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton d))
          (offDiag_mem_nonScalarIdeal A' hij)
    have hd_prod : d ∈ Ideal.span {d} * nonScalarIdeal A' :=
      hle (hd_span ▸ Ideal.subset_span (Set.mem_singleton d))
    have hex : ∀ x ∈ Ideal.span {d} * nonScalarIdeal A', ∃ z ∈ nonScalarIdeal A', x = d * z := by
      intro x hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha y hy
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
        exact ⟨r * y, (nonScalarIdeal A').mul_mem_left r hy, by ring⟩
      · rintro a b ⟨z₁, hz₁, ha⟩ ⟨z₂, hz₂, hb⟩
        exact ⟨z₁ + z₂, (nonScalarIdeal A').add_mem hz₁ hz₂, by rw [ha, hb, mul_add]⟩
    obtain ⟨z, hz_mem, hz_eq⟩ := hex d hd_prod
    have hz1 : z = 1 := mul_left_cancel₀ hd0 (by rw [← hz_eq, mul_one])
    rwa [hz1] at hz_mem
  obtain ⟨B', hsim', hB'01⟩ :=
    exists_entry_zero_one_eq_one_and_isSimilar_of_nonScalarIdeal_eq_top hn hns'
  let B : Matrix (Fin n) (Fin n) R := Matrix.scalar (Fin n) (A i₀ i₀) + d • B'
  have hsim : A.IsSimilar B := by
    rw [hA_eq]
    exact IsSimilar.scalar_add (IsSimilar.smul hsim' d) (A i₀ i₀)
  have hB01 : B i₀ i₁ = d := by
    dsimp only [B, i₀, i₁]
    simp [Matrix.scalar_apply, hB'01]
  refine ⟨B, hsim, ?_⟩
  rw [map_quotient_mem_range_scalar_iff_nonScalarIdeal_le]
  change nonScalarIdeal B ≤ Ideal.span {B i₀ i₁}
  rw [hB01, hd_span, IsSimilar.nonScalarIdeal_eq hsim]

/-- Over a principal ideal domain `R`, if `3 ≤ n` and `A : Matrix (Fin n) (Fin n) R` has
`nonScalarIdeal A = ⊤`, then for every prescribed tuple `γ : Fin n → R` with `∑ i, γ i = A.trace`,
there exists `B : Matrix (Fin n) (Fin n) R` with `B.diag = γ` and `A.IsSimilar B`. -/
theorem exists_diag_eq_and_isSimilar_of_nonScalarIdeal_eq_top {R : Type*}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {n : ℕ} (hn : 3 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hns : nonScalarIdeal A = ⊤)
    (γ : Fin n → R) (hγ : ∑ i : Fin n, γ i = A.trace) :
    ∃ B : Matrix (Fin n) (Fin n) R, B.diag = γ ∧ A.IsSimilar B := by
  obtain ⟨C, hsimAC, hC01⟩ :=
    exists_entry_zero_one_eq_one_and_isSimilar_of_nonScalarIdeal_eq_top hn hns
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  obtain ⟨B, hB_diag, hsimCB⟩ :=
    exists_diag_eq_and_isSimilar_of_offDiag_eq_one ⟨⟨0, by omega⟩, ⟨1, by omega⟩, h01, hC01⟩ γ
      (hγ.trans hsimAC.trace_eq)
  exact ⟨B, hB_diag, hsimAC.trans hsimCB⟩

end LaffeyReamsStasinski

/-! ### Section 3: Concrete `3 × 3` Witness and `2 × 2` Sharpness Counterexample -/

section IntegerBenchmarks

private lemma not_int_quad_eq_pm_one_or_five (x y c : ℤ)
    (hc : c = 1 ∨ c = -1 ∨ c = 5 ∨ c = -5) :
    2 * x ^ 2 - 2 * x * y + 3 * y ^ 2 ≠ c := by
  intro heq
  have hc_le : 2 * c ≤ 10 := by
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num
  have h2c : (2 * x - y) ^ 2 + 5 * y ^ 2 = 2 * c := by
    calc
      (2 * x - y) ^ 2 + 5 * y ^ 2 = 2 * (2 * x ^ 2 - 2 * x * y + 3 * y ^ 2) := by ring
      _ = 2 * c := by rw [heq]
  have hy_sq : y ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (2 * x - y)]
  have hy1 : -1 ≤ y := by nlinarith [sq_nonneg (y + 2)]
  have hy2 : y ≤ 1 := by nlinarith [sq_nonneg (y - 2)]
  have hxy_sq : (2 * x - y) ^ 2 ≤ 10 := by
    nlinarith [sq_nonneg y]
  have hxy1 : -3 ≤ 2 * x - y := by nlinarith [sq_nonneg (2 * x - y + 4)]
  have hxy2 : 2 * x - y ≤ 3 := by nlinarith [sq_nonneg (2 * x - y - 4)]
  have hx1 : -2 ≤ x := by omega
  have hx2 : x ≤ 2 := by omega
  interval_cases y <;> interval_cases x <;> omega

/-- Concrete `3 × 3` integer witness: the trace-zero matrix `[[1, 2, 0], [-3, -1, 0], [0, 0, 0]]`
has unit non-scalar ideal `⊤` and is `GL (Fin 3) ℤ`-similar to
`[[1, 1, 2], [0, 0, 0], [-3, -3, -1]]`, whose `(0, 1)`-entry is `1`. -/
theorem exists_isSimilar_finThree_int_entry_zero_one_eq_one :
    let A₃ : Matrix (Fin 3) (Fin 3) ℤ :=
      Matrix.of ![![1, 2, 0], ![-3, -1, 0], ![0, 0, 0]]
    let B₃ : Matrix (Fin 3) (Fin 3) ℤ :=
      Matrix.of ![![1, 1, 2], ![0, 0, 0], ![-3, -3, -1]]
    nonScalarIdeal A₃ = ⊤ ∧ A₃.IsSimilar B₃ ∧ B₃ 0 1 = 1 := by
  intro A₃ B₃
  have hns : nonScalarIdeal A₃ = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h2 : (2 : ℤ) ∈ nonScalarIdeal A₃ :=
      offDiag_mem_nonScalarIdeal A₃ (by decide : (0 : Fin 3) ≠ 1)
    have hm3 : (-3 : ℤ) ∈ nonScalarIdeal A₃ :=
      offDiag_mem_nonScalarIdeal A₃ (by decide : (1 : Fin 3) ≠ 0)
    have hone : (1 : ℤ) = 2 * 2 + (-3) := by norm_num
    rw [hone]
    exact (nonScalarIdeal A₃).add_mem ((nonScalarIdeal A₃).mul_mem_left 2 h2) hm3
  let Umat : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 0, 1], ![0, 0, -1], ![0, 1, 0]]
  let Vmat : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 1, 0], ![0, 0, 1], ![0, -1, 0]]
  have hUV : Umat * Vmat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Umat, Vmat, Matrix.mul_apply, Fin.sum_univ_three]
  have hVU : Vmat * Umat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Umat, Vmat, Matrix.mul_apply, Fin.sum_univ_three]
  let U : GL (Fin 3) ℤ := ⟨Umat, Vmat, hUV, hVU⟩
  have hconj :
      (U : Matrix (Fin 3) (Fin 3) ℤ) * A₃ * ((U⁻¹ : GL (Fin 3) ℤ) : Matrix _ _ ℤ) = B₃ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Umat, Vmat, A₃, B₃, Matrix.mul_apply, Fin.sum_univ_three]
  exact ⟨hns, isSimilar_iff.mpr ⟨U, hconj⟩, by decide⟩

/-- Sharpness of `3 ≤ n`: the `2 × 2` integer matrix `[[1, 2], [-3, -1]]` has unit non-scalar
ideal `⊤` and trace `0`, yet is not `GL (Fin 2) ℤ`-similar to any matrix with diagonal `![0, 0]`. -/
theorem not_isSimilar_finTwo_int_diag_zero :
    let A₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 2], ![-3, -1]]
    nonScalarIdeal A₂ = ⊤ ∧
      ¬ ∃ B : Matrix (Fin 2) (Fin 2) ℤ, B.diag = ![(0 : ℤ), 0] ∧ A₂.IsSimilar B := by
  intro A₂
  have hns : nonScalarIdeal A₂ = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h2 : (2 : ℤ) ∈ nonScalarIdeal A₂ :=
      offDiag_mem_nonScalarIdeal A₂ (by decide : (0 : Fin 2) ≠ 1)
    have hm3 : (-3 : ℤ) ∈ nonScalarIdeal A₂ :=
      offDiag_mem_nonScalarIdeal A₂ (by decide : (1 : Fin 2) ≠ 0)
    have hone : (1 : ℤ) = 2 * 2 + (-3) := by norm_num
    rw [hone]
    exact (nonScalarIdeal A₂).add_mem ((nonScalarIdeal A₂).mul_mem_left 2 h2) hm3
  refine ⟨hns, ?_⟩
  rintro ⟨B, hB_diag, hsim⟩
  obtain ⟨g, hmul⟩ := isSimilar_iff_exists_mul_eq_mul.mp hsim
  have hB00 : B 0 0 = 0 := congrFun hB_diag 0
  have hB11 : B 1 1 = 0 := congrFun hB_diag 1
  have hdetB : B.det = A₂.det := hsim.det_eq.symm
  rw [det_fin_two, hB00, hB11] at hdetB
  have hdetA : A₂.det = 5 := by simp [A₂, det_fin_two]
  rw [hdetA] at hdetB
  set x : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set y : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  set z : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set w : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  have h00 : x - 3 * y = B 0 1 * z := by
    have e := congrFun (congrFun hmul 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, A₂, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hB00, zero_mul, zero_add] at e
    linarith
  have h01 : 2 * x - y = B 0 1 * w := by
    have e := congrFun (congrFun hmul 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, A₂, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hB00, zero_mul, zero_add] at e
    linarith
  have hdet_g : IsUnit (g : Matrix (Fin 2) (Fin 2) ℤ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
  have hdet_eq : x * w - y * z = 1 ∨ x * w - y * z = -1 := by
    have h := Int.isUnit_iff.mp hdet_g
    simpa [det_fin_two, x, y, z, w] using h
  have hquad : B 0 1 * (x * w - y * z) = 2 * x ^ 2 - 2 * x * y + 3 * y ^ 2 := by
    calc
      B 0 1 * (x * w - y * z) = x * (B 0 1 * w) - y * (B 0 1 * z) := by ring
      _ = x * (2 * x - y) - y * (x - 3 * y) := by rw [h01, h00]
      _ = 2 * x ^ 2 - 2 * x * y + 3 * y ^ 2 := by ring
  have hb_cases : B 0 1 = 1 ∨ B 0 1 = -1 ∨ B 0 1 = 5 ∨ B 0 1 = -5 := by
    have hdvd : B 0 1 ∣ 5 := ⟨-B 1 0, by linarith⟩
    have habs : (B 0 1).natAbs ∣ 5 := Int.natAbs_dvd_natAbs.mpr hdvd
    have hle : (B 0 1).natAbs ≤ 5 := Nat.le_of_dvd (by decide) habs
    have hcases := Int.natAbs_eq (B 0 1)
    interval_cases (B 0 1).natAbs
    · norm_num at habs
    · omega
    · norm_num at habs
    · norm_num at habs
    · norm_num at habs
    · omega
  have hc_cases :
      B 0 1 * (x * w - y * z) = 1 ∨ B 0 1 * (x * w - y * z) = -1 ∨
      B 0 1 * (x * w - y * z) = 5 ∨ B 0 1 * (x * w - y * z) = -5 := by
    rcases hb_cases with hb | hb | hb | hb <;> rcases hdet_eq with hd | hd <;>
      simp [hb, hd]
  exact not_int_quad_eq_pm_one_or_five x y (B 0 1 * (x * w - y * z)) hc_cases hquad.symm

end IntegerBenchmarks

end PaperLib.Matrix

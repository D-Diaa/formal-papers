module

public import PaperLib.NumberTheory.LSeries.SubringZeta.LeadingFamilies

import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Peak Irreducible Composition Family

This module proves the closed-form counting formula for two-peak positive compositions
$\alpha = (2, 1^{k-1}, \beta, 1^r)$ with $k \ge 1$, $r \ge 0$, and $\beta \ge 2$ at any prime $p$:
$$
  g_{(2, 1^{k-1}, \beta, 1^r)}(p) =
  \begin{cases}
    p^{k + 2r - 1} + (r + 1)\,p^{k + r - 1}\,(p - 1) & \text{if } \beta = 2,\\
    (r + 1)\,\bigl(p^{k + 2r - 1} + p^{k + r - 1}\,(p - 1)\bigr) & \text{if } \beta > 2.
  \end{cases}
$$

## Main declarations

* `NumberTheory.irredCompCount_two_one_beta_one`: closed-form formula for
  `irredCompCount p (2 :: List.replicate (k - 1) 1 ++ β :: List.replicate r 1)`.
-/

open scoped Matrix

namespace NumberTheory

open Matrix (ofIrredOffDiag intLatticeSubgroup ofIrredOffDiag_diag ofIrredOffDiag_of_lt
  ofIrredOffDiag_isUpperTriangular col_mem_intLatticeSubgroup col_mul_mem_iff_sub_smul)

section TwoPeakFamily

private lemma mod_zero_or_one_and_div_dvd_prime {p d v : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (hv_lt : v < p ^ d * p) (hv_mod : v % p ^ d = 0 ∨ v % p ^ d = 1)
    (hdiv : (p : ℤ) ∣ ((v : ℤ) * ((v : ℤ) - 1) / ((p ^ d : ℕ) : ℤ))) : v = 0 ∨ v = 1 := by
  let M := p ^ d; have hM : 0 < M := pow_pos hp.pos d
  have hpZ : (p : ℤ) ∣ (M : ℤ) := by exact_mod_cast dvd_pow_self p (by omega)
  have hc_lt : v / M < p := by rw [Nat.div_lt_iff_lt_mul hM]; simpa [M, mul_comm] using hv_lt
  rcases hv_mod with h0 | h1
  · have hv_eq : v = (v / M) * M := by
      have := Nat.div_add_mod v M; change v % M = 0 at h0; rw [mul_comm] at this; omega
    have hfac : ((v : ℤ) * ((v : ℤ) - 1)) / (M : ℤ) =
        ((v / M : ℕ) : ℤ) * (((v / M : ℕ) : ℤ) * (M : ℤ) - 1) := by
      have hcast : (v : ℤ) = ((v / M : ℕ) : ℤ) * (M : ℤ) := by exact_mod_cast hv_eq
      rw [hcast, show ((v / M : ℕ) : ℤ) * (M : ℤ) * (((v / M : ℕ) : ℤ) * (M : ℤ) - 1) =
        (((v / M : ℕ) : ℤ) * (((v / M : ℕ) : ℤ) * (M : ℤ) - 1)) * (M : ℤ) by ring]
      exact Int.mul_ediv_cancel _ (Int.natCast_ne_zero.mpr hM.ne')
    rw [hfac] at hdiv; rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdiv with hc | hneg
    · left; rw [hv_eq, Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.mp hc) hc_lt, zero_mul]
    · exfalso; exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by
        simpa using dvd_sub (dvd_mul_of_dvd_right hpZ ((v / M : ℕ) : ℤ)) hneg))
  · have hv_eq : v = (v / M) * M + 1 := by
      have := Nat.div_add_mod v M; change v % M = 1 at h1; rw [mul_comm] at this; omega
    have hfac : ((v : ℤ) * ((v : ℤ) - 1)) / (M : ℤ) =
        ((v / M : ℕ) : ℤ) * (((v / M : ℕ) : ℤ) * (M : ℤ) + 1) := by
      have hcast : (v : ℤ) = ((v / M : ℕ) : ℤ) * (M : ℤ) + 1 := by exact_mod_cast hv_eq
      rw [hcast, show (((v / M : ℕ) : ℤ) * (M : ℤ) + 1) *
          ((((v / M : ℕ) : ℤ) * (M : ℤ) + 1) - 1) =
        (((v / M : ℕ) : ℤ) * (((v / M : ℕ) : ℤ) * (M : ℤ) + 1)) * (M : ℤ) by ring]
      exact Int.mul_ediv_cancel _ (Int.natCast_ne_zero.mpr hM.ne')
    rw [hfac] at hdiv; rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdiv with hc | hpos
    · right
      rw [hv_eq, Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.mp hc) hc_lt, zero_mul, zero_add]
    · exfalso; exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by
        simpa using dvd_sub hpos (dvd_mul_of_dvd_right hpZ ((v / M : ℕ) : ℤ))))

private def equivNeZeroFin {p : ℕ} [NeZero p] : {x : Fin p // x ≠ 0} ≃ Fin (p - 1) where
  toFun x := ⟨x.1.val - 1, by
    have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    have : 0 < x.1.val := Nat.pos_of_ne_zero fun h ↦ x.2 (Fin.ext h); omega⟩
  invFun y := ⟨⟨y.val + 1, by have := y.isLt; omega⟩,
    fun h ↦ by have := congrArg Fin.val h; simp at this⟩
  left_inv x := Subtype.ext (Fin.ext (by
    have : 0 < x.1.val := Nat.pos_of_ne_zero fun h ↦ x.2 (Fin.ext h); dsimp only; omega))
  right_inv y := Fin.ext (by dsimp only; omega)

private noncomputable def equivZeroOrOneTuples (r : ℕ) :
    {v : Fin r → ℕ // (∀ i, v i = 0 ∨ v i = 1) ∧
        (∀ i j : Fin r, i < j → ¬ (v i = 1 ∧ v j = 1))} ≃ Option (Fin r) :=
  (Equiv.subtypeEquivRight fun v ↦ by
    constructor
    · rintro ⟨hv, hne⟩; refine ⟨fun i ↦ by rcases hv i with h | h <;> omega,
        fun i ↦ by rcases hv i with h | h <;> simp [h], fun i j hij ↦ ?_⟩
      rcases hv i with hi | hi <;> rcases hv j with hj | hj
      · simp [hi]
      · simp [hi]
      · simp [hj]
      · exact absurd ⟨hi, hj⟩ (hne i j hij)
    · rintro ⟨hlt, _, hmul⟩; refine ⟨fun i ↦ by have := hlt i; omega, fun i j hij ⟨hi, hj⟩ ↦ ?_⟩
      have h := hmul i j hij; rw [hi, hj] at h; omega).trans
    ((equivModZeroOrOneTuples (p := 1) (r := r) (M := 2) Nat.one_pos le_rfl).trans
      (Equiv.prodUnique _ _))

private lemma getElem_two_one_beta_one {k' r β i : ℕ}
    (hi : i < (2 :: List.replicate k' 1 ++ β :: List.replicate r 1).length) :
    (2 :: List.replicate k' 1 ++ β :: List.replicate r 1)[i] =
      if i = 0 then 2 else if i ≤ k' then 1 else if i = k' + 1 then β else 1 := by
  cases i with
  | zero => simp
  | succ j =>
    simp only [List.length_cons, List.length_append, List.length_replicate] at hi
    change (List.replicate k' 1 ++ β :: List.replicate r 1)[j]'(by simp; omega) = _
    by_cases hj1 : j < k'
    · rw [List.getElem_append_left (by simpa using hj1), List.getElem_replicate]
      simp [show j + 1 ≤ k' by omega]
    · rw [List.getElem_append_right (by simpa using hj1)]; simp only [List.length_replicate]
      by_cases hj2 : j = k'; · subst hj2; simp
      · obtain ⟨s, hs⟩ : ∃ s, j - k' = s + 1 := ⟨j - k' - 1, by omega⟩
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp [hs]

private lemma ofIrredOffDiag_two_row_col_mul_mem_iff {p β : ℕ} (hp : p.Prime)
    {α : List ℕ} (hα_pos : 0 < α.length) (a : ∀ i j : Fin α.length, i < j → ℕ)
    {k₀ i j : Fin α.length} (h0k : ⟨0, hα_pos⟩ < k₀) (hki : k₀ < i) (hij : i ≤ j)
    (hα0 : α[0] = 2) (hαk : α[k₀] = β) (hαi : α[i] = 1)
    (hk_col : ∀ s : Fin α.length, 0 < s.val → s < k₀ →
      ofIrredOffDiag p α a s.castSucc k₀.castSucc = 0)
    (hw_ab : ∀ r' : Fin (α.length + 1), k₀.castSucc < r' →
      ((ofIrredOffDiag p α a).col i.castSucc * (ofIrredOffDiag p α a).col j.castSucc -
        (if i = j then ofIrredOffDiag p α a i.castSucc i.castSucc else 0) •
          (ofIrredOffDiag p α a).col i.castSucc) r' = 0)
    (hw_mid : ∀ r'' : Fin α.length, 0 < r''.val → r'' < k₀ →
      ((ofIrredOffDiag p α a).col i.castSucc * (ofIrredOffDiag p α a).col j.castSucc -
        (if i = j then ofIrredOffDiag p α a i.castSucc i.castSucc else 0) •
          (ofIrredOffDiag p α a).col i.castSucc) r''.castSucc = 0) :
    (ofIrredOffDiag p α a).col i.castSucc * (ofIrredOffDiag p α a).col j.castSucc ∈
      intLatticeSubgroup (ofIrredOffDiag p α a) ↔
      (p : ℤ) ^ β ∣ (p : ℤ) ^ 2 * (a k₀ i hki : ℤ) *
        ((a k₀ j (lt_of_lt_of_le hki hij) : ℤ) - if i = j then 1 else 0) ∧
      (p : ℤ) ∣ (((p : ℤ) ^ 2 * (a k₀ i hki : ℤ) *
        ((a k₀ j (lt_of_lt_of_le hki hij) : ℤ) - if i = j then 1 else 0)) / (p : ℤ) ^ β) *
        (a ⟨0, hα_pos⟩ k₀ h0k : ℤ) := by
  let A := ofIrredOffDiag p α a; let s : ℤ := if i = j then A i.castSucc i.castSucc else 0
  have hshift : A.col i.castSucc * A.col j.castSucc ∈ intLatticeSubgroup A ↔
      (A.col i.castSucc * A.col j.castSucc - s • A.col i.castSucc) ∈ intLatticeSubgroup A := by
    by_cases heq : i = j
    · subst heq; simpa [s] using col_mul_mem_iff_sub_smul A i.castSucc i.castSucc
    · simp [s, heq]
  rw [hshift, ofIrredOffDiag_mem_two_row_iff hp.pos hα_pos a k₀ hk_col hw_ab hw_mid, hαk, hα0]
  have h0i : ⟨0, hα_pos⟩ < i := lt_trans h0k hki
  have h0j : ⟨0, hα_pos⟩ < j := lt_of_lt_of_le h0i hij
  have hwk : (A.col i.castSucc * A.col j.castSucc - s • A.col i.castSucc) k₀.castSucc =
      (p : ℤ) ^ 2 * (a k₀ i hki : ℤ) *
        ((a k₀ j (lt_of_lt_of_le hki hij) : ℤ) - if i = j then 1 else 0) := by
    simp only [A, s, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
      ofIrredOffDiag_of_lt p α a hki, ofIrredOffDiag_of_lt p α a (lt_of_lt_of_le hki hij),
      ofIrredOffDiag_diag, hαi, pow_one]
    split_ifs with heq <;> [subst heq; skip] <;> ring
  have hw0 : (p : ℤ) ^ 2 ∣ (A.col i.castSucc * A.col j.castSucc - s • A.col i.castSucc) 0 := by
    rw [show (0 : Fin (α.length + 1)) = (⟨0, hα_pos⟩ : Fin α.length).castSucc from rfl]
    simp only [A, s, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
      ofIrredOffDiag_of_lt p α a h0i, ofIrredOffDiag_of_lt p α a h0j, ofIrredOffDiag_diag,
      hαi, pow_one]
    by_cases heq : i = j
    · subst heq; simp only [↓reduceIte]; exact ⟨(a _ i h0i : ℤ) ^ 2 - (a _ i h0i : ℤ), by ring⟩
    · simp only [heq, ↓reduceIte]; exact ⟨(a _ i h0i : ℤ) * (a _ j h0j : ℤ), by ring⟩
  have hA0k : ofIrredOffDiag p α a 0 k₀.castSucc = (p : ℤ) * (a ⟨0, hα_pos⟩ k₀ h0k : ℤ) := by
    rw [show (0 : Fin (α.length + 1)) = (⟨0, hα_pos⟩ : Fin α.length).castSucc from rfl,
      ofIrredOffDiag_of_lt p α a h0k]
  rw [hwk, hA0k, and_congr_right_iff]; intro _; obtain ⟨Q, hQ⟩ := hw0
  set M := (p : ℤ) ^ 2 * (a k₀ i hki : ℤ) *
    ((a k₀ j (lt_of_lt_of_le hki hij) : ℤ) - if i = j then 1 else 0) / (p : ℤ) ^ β
  rw [hQ, show (p : ℤ) ^ 2 * Q - M * ((p : ℤ) * (a ⟨0, hα_pos⟩ k₀ h0k : ℤ)) =
      (p : ℤ) * ((p : ℤ) * Q - M * (a ⟨0, hα_pos⟩ k₀ h0k : ℤ)) by ring,
    show (p : ℤ) ^ 2 = (p : ℤ) * (p : ℤ) by ring,
    mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.ne_zero)]
  exact ⟨fun h ↦ by simpa [sub_sub_cancel] using dvd_sub (dvd_mul_right (p : ℤ) Q) h,
    fun h ↦ dvd_sub (dvd_mul_right (p : ℤ) Q) h⟩

private lemma two_one_beta_one_col_mul_mem_iff {p k' r β : ℕ} (hp : p.Prime) (_hβ : 2 ≤ β)
    (a : ∀ i j : Fin (2 :: List.replicate k' 1 ++ β :: List.replicate r 1).length, i < j → ℕ)
    (ha : ∀ (i j : Fin (2 :: List.replicate k' 1 ++ β :: List.replicate r 1).length) (hij : i < j),
      a i j hij < p ^ ((2 :: List.replicate k' 1 ++ β :: List.replicate r 1)[i.val] - 1)) :
    let α := 2 :: List.replicate k' 1 ++ β :: List.replicate r 1
    let uk := a ⟨0, by simp⟩ ⟨k' + 1, by simp⟩ (Fin.lt_def.mpr (by simp))
    let v : Fin r → ℕ := fun t ↦ a ⟨k' + 1, by simp⟩ ⟨k' + 2 + t.val, by simp; omega⟩
      (Fin.lt_def.mpr (by simp; omega))
    (∀ i j : Fin α.length, 0 < i.val → i ≤ j →
      (ofIrredOffDiag p α a).col i.castSucc * (ofIrredOffDiag p α a).col j.castSucc ∈
        intLatticeSubgroup (ofIrredOffDiag p α a)) ↔
      (∀ t : Fin r, (p : ℤ) ^ β ∣ (p : ℤ) ^ 2 * (v t : ℤ) * ((v t : ℤ) - 1) ∧
        (p : ℤ) ∣ (((p : ℤ) ^ 2 * (v t : ℤ) * ((v t : ℤ) - 1)) / (p : ℤ) ^ β) * (uk : ℤ)) ∧
      (∀ t₁ t₂ : Fin r, t₁ < t₂ → (p : ℤ) ^ β ∣ (p : ℤ) ^ 2 * (v t₁ : ℤ) * (v t₂ : ℤ) ∧
        (p : ℤ) ∣ (((p : ℤ) ^ 2 * (v t₁ : ℤ) * (v t₂ : ℤ)) / (p : ℤ) ^ β) * (uk : ℤ)) := by
  intro α uk v; have hlen : α.length = k' + r + 2 := by simp [α]; omega
  let A := ofIrredOffDiag p α a; let k₀ : Fin α.length := ⟨k' + 1, by rw [hlen]; omega⟩
  have ha1 : ∀ {i j : Fin α.length} (hij : i < j), 0 < i.val → i ≠ k₀ → a i j hij = 0 := by
    intro i j hij hi hne; have hlt := ha i j hij
    rw [getElem_two_one_beta_one i.isLt, ite_eq_right (by omega)] at hlt
    split_ifs at hlt with h1 h2
    · simpa using hlt
    · exact absurd (Fin.ext h2) hne
    · simpa using hlt
  have hα0 : α[0] = 2 := rfl
  have hαk : α[k₀] = β := by change α[k₀.val] = β; rw [getElem_two_one_beta_one k₀.isLt]; simp [k₀]
  have hk_col : ∀ s : Fin α.length, 0 < s.val → s < k₀ → A s.castSucc k₀.castSucc = 0 :=
    fun s hs hsk ↦ by
      dsimp only [A]; rw [ofIrredOffDiag_of_lt p α a hsk, ha1 hsk hs (ne_of_lt hsk)]; simp
  have hpre_mem : ∀ i j : Fin α.length, 0 < i.val → i ≤ k₀ → i ≤ j →
      A.col i.castSucc * A.col j.castSucc ∈ intLatticeSubgroup A := fun i j hi hik hij ↦ by
    let s : ℤ := if i = j then A i.castSucc i.castSucc else A i.castSucc j.castSucc
    have hshift :
        (A.col i.castSucc * A.col j.castSucc - s • A.col i.castSucc) ∈ intLatticeSubgroup A →
        A.col i.castSucc * A.col j.castSucc ∈ intLatticeSubgroup A := fun h ↦ by
      simpa using (intLatticeSubgroup A).add_mem h
        ((intLatticeSubgroup A).zsmul_mem (col_mem_intLatticeSubgroup A i.castSucc) s)
    apply hshift
    have hw : ∀ r' : Fin (α.length + 1), 0 < r' →
        (A.col i.castSucc * A.col j.castSucc - s • A.col i.castSucc) r' = 0 := fun r' hr' ↦
      ofIrredOffDiag_col_mul_sub_eq_zero a hij k₀ (fun h h0 hne ↦ ha1 h h0 hne) s
        (by dsimp only [s, A]; simp only [hik, ↓reduceIte, ofIrredOffDiag_diag, Fin.getElem_fin]
            split_ifs <;> rfl) hr' (Or.inr hik)
    rw [(ofIrredOffDiag_isUpperTriangular p α a).mem_intLatticeSubgroup_iff_of_pos_eq_zero
      (ofIrredOffDiag_diag_vec_ne_zero hp.pos a) hw,
      show (0 : Fin (α.length + 1)) = (⟨0, by rw [hlen]; omega⟩ : Fin α.length).castSucc from rfl]
    have h0i : (⟨0, by rw [hlen]; omega⟩ : Fin α.length) < i := Fin.lt_def.mpr hi
    have h0j : (⟨0, by rw [hlen]; omega⟩ : Fin α.length) < j :=
      Fin.lt_def.mpr (lt_of_lt_of_le hi hij)
    simp only [A, s, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
      ofIrredOffDiag_diag, Fin.getElem_fin, ofIrredOffDiag_of_lt p α a h0i,
      ofIrredOffDiag_of_lt p α a h0j, hα0]
    split_ifs with heq
    · subst heq
      have hαi : 1 ≤ α[i.val] := by rw [getElem_two_one_beta_one i.isLt]; split_ifs <;> omega
      obtain ⟨q, hq⟩ := show (p : ℤ) ^ 2 ∣ (p : ℤ) ^ α[i.val] * (p : ℤ) by
        rw [← pow_succ]; exact pow_dvd_pow (p : ℤ) (by omega)
      exact dvd_sub ⟨(a _ i h0i : ℤ) ^ 2, by ring⟩ ⟨q * (a _ i h0i : ℤ), by
        calc (p : ℤ) ^ α[i.val] * ((p : ℤ) * (a _ i h0i : ℤ)) =
            ((p : ℤ) ^ α[i.val] * (p : ℤ)) * (a _ i h0i : ℤ) := by ring
          _ = (p : ℤ) ^ 2 * (q * (a _ i h0i : ℤ)) := by rw [hq]; ring⟩
    · have hij' : i < j := lt_of_le_of_ne hij heq; rw [ofIrredOffDiag_of_lt p α a hij']
      exact dvd_sub ⟨(a _ i h0i : ℤ) * (a _ j h0j : ℤ), by ring⟩
        ⟨(a i j hij' : ℤ) * (a _ i h0i : ℤ), by ring⟩
  have htail_iff : ∀ {i j : Fin α.length} (hi : k' + 2 ≤ i.val) (hij : i ≤ j),
      A.col i.castSucc * A.col j.castSucc ∈ intLatticeSubgroup A ↔
        (p : ℤ) ^ β ∣ (p : ℤ) ^ 2 *
          (v ⟨i.val - (k' + 2), by have : i.val < k' + r + 2 := hlen ▸ i.isLt; omega⟩ : ℤ) *
          ((v ⟨j.val - (k' + 2), by have : j.val < k' + r + 2 := hlen ▸ j.isLt; omega⟩ : ℤ) -
            if i = j then 1 else 0) ∧
        (p : ℤ) ∣ (((p : ℤ) ^ 2 *
          (v ⟨i.val - (k' + 2), by have : i.val < k' + r + 2 := hlen ▸ i.isLt; omega⟩ : ℤ) *
          ((v ⟨j.val - (k' + 2), by have : j.val < k' + r + 2 := hlen ▸ j.isLt; omega⟩ : ℤ) -
            if i = j then 1 else 0)) / (p : ℤ) ^ β) * (uk : ℤ) := fun {i j} hi hij ↦ by
    have hαi : α[i] = 1 := by
      change α[i.val] = 1; rw [getElem_two_one_beta_one i.isLt]; split_ifs <;> omega
    have hki : k₀ < i := Fin.lt_def.mpr (by simp [k₀]; omega)
    have hkj : k₀ < j := lt_of_lt_of_le hki hij
    have h0k : (⟨0, by rw [hlen]; omega⟩ : Fin α.length) < k₀ := Fin.lt_def.mpr (by simp [k₀])
    have hw_ab : ∀ r' : Fin (α.length + 1), k₀.castSucc < r' →
        (A.col i.castSucc * A.col j.castSucc -
          (if i = j then A i.castSucc i.castSucc else 0) • A.col i.castSucc) r' = 0 := fun r' hr' ↦
      ofIrredOffDiag_col_mul_sub_eq_zero a hij k₀ (fun h h0 hne ↦ ha1 h h0 hne) _
        (by dsimp only [A]; simp only [hki.not_ge, ↓reduceIte, ofIrredOffDiag_diag, Fin.getElem_fin]
            split_ifs <;> rfl)
        (lt_trans (Fin.lt_def.mpr (by simp [k₀])) hr') (Or.inl (ne_of_gt hr'))
    have hw_mid : ∀ r'' : Fin α.length, 0 < r''.val → r'' < k₀ →
        (A.col i.castSucc * A.col j.castSucc -
          (if i = j then A i.castSucc i.castSucc else 0) • A.col i.castSucc) r''.castSucc = 0 :=
      fun r'' hr'' hr''k ↦
        ofIrredOffDiag_col_mul_sub_eq_zero a hij k₀ (fun h h0 hne ↦ ha1 h h0 hne) _
          (by dsimp only [A]
              simp only [hki.not_ge, ↓reduceIte, ofIrredOffDiag_diag, Fin.getElem_fin]
              split_ifs <;> rfl) hr'' (Or.inl (ne_of_lt (Fin.castSucc_lt_castSucc_iff.mpr hr''k)))
    have hi_lt : k' + 2 + (i.val - (k' + 2)) < α.length :=
      Nat.lt_of_lt_of_eq (by have : i.val < k' + r + 2 := hlen ▸ i.isLt; omega) hlen.symm
    have hj_lt : k' + 2 + (j.val - (k' + 2)) < α.length :=
      Nat.lt_of_lt_of_eq (by have : j.val < k' + r + 2 := hlen ▸ j.isLt; omega) hlen.symm
    have huk : uk = a ⟨0, by rw [hlen]; omega⟩ k₀ h0k :=
      congr_irredOffDiag a rfl rfl (Fin.lt_def.mpr (by simp [k₀])) h0k
    rw [ofIrredOffDiag_two_row_col_mul_mem_iff hp (by rw [hlen]; omega) a h0k hki hij hα0 hαk hαi
      hk_col hw_ab hw_mid,
      ← congr_irredOffDiag a rfl (Fin.ext (by dsimp; omega) :
        (⟨k' + 2 + (i.val - (k' + 2)), hi_lt⟩ : Fin α.length) = i)
        (Fin.lt_def.mpr (by simp [k₀]; omega)) hki,
      ← congr_irredOffDiag a rfl (Fin.ext (by dsimp; omega) :
        (⟨k' + 2 + (j.val - (k' + 2)), hj_lt⟩ : Fin α.length) = j)
        (Fin.lt_def.mpr (by simp [k₀]; omega)) hkj,
      huk]
  constructor
  · intro hcol; refine ⟨fun t ↦ ?_, fun t₁ t₂ ht ↦ ?_⟩
    · simpa using (htail_iff (i := ⟨k' + 2 + t.val, by rw [hlen]; omega⟩)
        (j := ⟨k' + 2 + t.val, by rw [hlen]; omega⟩) (by simp) le_rfl).mp
        (hcol _ _ (by simp) le_rfl)
    · have hij : (⟨k' + 2 + t₁.val, by rw [hlen]; omega⟩ : Fin α.length) ≤
          ⟨k' + 2 + t₂.val, by rw [hlen]; omega⟩ := Fin.le_def.mpr (by simp; omega)
      have hne : (⟨k' + 2 + t₁.val, by rw [hlen]; omega⟩ : Fin α.length) ≠
          ⟨k' + 2 + t₂.val, by rw [hlen]; omega⟩ := Fin.ne_of_lt (Fin.lt_def.mpr (by simp; omega))
      simpa [hne] using (htail_iff (by simp) hij).mp (hcol _ _ (by simp) hij)
  · rintro ⟨h1, h2⟩ i j hi hij
    by_cases hik : i ≤ k₀
    · exact hpre_mem i j hi hik hij
    · have hi2 : k' + 2 ≤ i.val := by
        have hlt : k₀ < i := lt_of_not_ge hik; simp only [k₀, Fin.lt_def] at hlt; omega
      rw [htail_iff hi2 hij]
      by_cases heq : i = j
      · simpa [heq] using h1 ⟨i.val - (k' + 2), by rw [hlen] at i; omega⟩
      · have hij' : i.val < j.val := Fin.lt_def.mp (lt_of_le_of_ne hij heq)
        simpa [heq] using h2 ⟨i.val - (k' + 2), by rw [hlen] at i; omega⟩
          ⟨j.val - (k' + 2), by rw [hlen] at j; omega⟩ (Fin.lt_def.mpr (by simp; omega))

private lemma card_two_one_beta_one_core {p r β : ℕ} (hp : p.Prime) (hβ : 2 ≤ β) :
    Nat.card {uv : Fin p × (Fin r → ℕ) // (∀ t, uv.2 t < p ^ (β - 1)) ∧
      (∀ t : Fin r, (p : ℤ) ^ β ∣ (p : ℤ) ^ 2 * (uv.2 t : ℤ) * ((uv.2 t : ℤ) - 1) ∧
        (p : ℤ) ∣ (((p : ℤ) ^ 2 * (uv.2 t : ℤ) * ((uv.2 t : ℤ) - 1)) / (p : ℤ) ^ β) *
          (uv.1.val : ℤ)) ∧
      (∀ t₁ t₂ : Fin r, t₁ < t₂ → (p : ℤ) ^ β ∣ (p : ℤ) ^ 2 * (uv.2 t₁ : ℤ) * (uv.2 t₂ : ℤ) ∧
        (p : ℤ) ∣ (((p : ℤ) ^ 2 * (uv.2 t₁ : ℤ) * (uv.2 t₂ : ℤ)) / (p : ℤ) ^ β) *
          (uv.1.val : ℤ))} =
      if β = 2 then p ^ r + (p - 1) * (r + 1) else (r + 1) * p ^ r + (p - 1) * (r + 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpZ2 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.natCast_ne_zero.mpr hp.ne_zero)
  have hcop : ∀ {uk : Fin p}, uk ≠ 0 → IsCoprime (p : ℤ) (uk.val : ℤ) := fun {uk} h0 ↦
    (Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr fun hc ↦
      h0 (Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.mp hc) uk.isLt))
  let CoreZ := {v : Fin r → ℕ // (∀ t, v t < p ^ (β - 1)) ∧
    (∀ t : Fin r, (p : ℤ) ^ β ∣ (p : ℤ) ^ 2 * (v t : ℤ) * ((v t : ℤ) - 1)) ∧
    (∀ t₁ t₂ : Fin r, t₁ < t₂ → (p : ℤ) ^ β ∣ (p : ℤ) ^ 2 * (v t₁ : ℤ) * (v t₂ : ℤ))}
  let CoreNz := {v : Fin r → ℕ // (∀ t, v t = 0 ∨ v t = 1) ∧
    (∀ t₁ t₂ : Fin r, t₁ < t₂ → ¬ (v t₁ = 1 ∧ v t₂ = 1))}
  have hNz_dvd : ∀ {v : Fin r → ℕ} (hv : ∀ t, v t = 0 ∨ v t = 1)
      (hne : ∀ t₁ t₂, t₁ < t₂ → ¬ (v t₁ = 1 ∧ v t₂ = 1)), (∀ t, v t < p ^ (β - 1)) ∧
      (∀ t, (p : ℤ) ^ β ∣ (p : ℤ) ^ 2 * (v t : ℤ) * ((v t : ℤ) - 1) ∧
        (p : ℤ) ∣ ((p : ℤ) ^ 2 * (v t : ℤ) * ((v t : ℤ) - 1)) / (p : ℤ) ^ β) ∧
      (∀ t₁ t₂, t₁ < t₂ → (p : ℤ) ^ β ∣ (p : ℤ) ^ 2 * (v t₁ : ℤ) * (v t₂ : ℤ) ∧
        (p : ℤ) ∣ ((p : ℤ) ^ 2 * (v t₁ : ℤ) * (v t₂ : ℤ)) / (p : ℤ) ^ β) := fun {v} hv hne ↦ by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t₁ t₂ ht ↦ ?_⟩
    · rcases hv t with h | h
      · rw [h]; exact pow_pos hp.pos _
      · rw [h]; exact one_lt_pow₀ hp.one_lt (by omega)
    · rcases hv t with h | h <;> simp [h]
    · have hzero : v t₁ * v t₂ = 0 := by
        rcases hv t₁ with h1 | h1 <;> rcases hv t₂ with h2 | h2
        · simp [h1]
        · simp [h1]
        · simp [h2]
        · exact absurd ⟨h1, h2⟩ (hne t₁ t₂ ht)
      have hzeroZ : (v t₁ : ℤ) * (v t₂ : ℤ) = 0 := by exact_mod_cast hzero
      simp [mul_assoc, hzeroZ]
  have hsplit : {uv : Fin p × (Fin r → ℕ) // (∀ t, uv.2 t < p ^ (β - 1)) ∧
      (∀ t : Fin r, (p : ℤ) ^ β ∣ (p : ℤ) ^ 2 * (uv.2 t : ℤ) * ((uv.2 t : ℤ) - 1) ∧
        (p : ℤ) ∣ (((p : ℤ) ^ 2 * (uv.2 t : ℤ) * ((uv.2 t : ℤ) - 1)) / (p : ℤ) ^ β) *
          (uv.1.val : ℤ)) ∧
      (∀ t₁ t₂ : Fin r, t₁ < t₂ → (p : ℤ) ^ β ∣ (p : ℤ) ^ 2 * (uv.2 t₁ : ℤ) * (uv.2 t₂ : ℤ) ∧
        (p : ℤ) ∣ (((p : ℤ) ^ 2 * (uv.2 t₁ : ℤ) * (uv.2 t₂ : ℤ)) / (p : ℤ) ^ β) *
          (uv.1.val : ℤ))} ≃
      CoreZ ⊕ ({x : Fin p // x ≠ 0} × CoreNz) :=
    { toFun := fun ⟨⟨uk, v⟩, hv⟩ ↦
        if h0 : uk = 0 then
          Sum.inl ⟨v, hv.1, fun t ↦ (hv.2.1 t).1, fun t₁ t₂ ht ↦ (hv.2.2 t₁ t₂ ht).1⟩
        else Sum.inr (⟨uk, h0⟩, ⟨v,
          fun t ↦ by
            have hdvd2 := (hcop h0).dvd_of_dvd_mul_right (hv.2.1 t).2
            rcases eq_or_ne β 2 with rfl | hβne
            · have hlt : v t < p := by simpa using hv.1 t
              rw [show ((p : ℤ) ^ 2 * (v t : ℤ) * ((v t : ℤ) - 1)) / (p : ℤ) ^ 2 =
                  (v t : ℤ) * ((v t : ℤ) - 1) by rw [mul_assoc, Int.mul_ediv_cancel_left _ hpZ2],
                ← pow_one (p : ℤ)] at hdvd2
              rcases (prime_pow_dvd_mul_sub_one_iff hp le_rfl (v t)).mp hdvd2 with h | h
              · left; simpa [Nat.mod_eq_of_lt hlt] using h
              · right; simpa [Nat.mod_eq_of_lt hlt] using h
            · let d := β - 2; have hd1 : 1 ≤ d := by omega
              have hβ_eq : β = 2 + d := by omega
              have hpow_eq : p ^ (β - 1) = p ^ d * p := by
                rw [show β - 1 = d + 1 by omega, pow_succ]
              have hdvd1 := (prime_pow_dvd_mul_sub_one_iff hp hd1 (v t)).mp (by
                have := (hv.2.1 t).1
                rwa [hβ_eq, pow_add, mul_assoc, mul_dvd_mul_iff_left hpZ2] at this)
              have hdiv_eq : ((p : ℤ) ^ 2 * (v t : ℤ) * ((v t : ℤ) - 1)) / (p : ℤ) ^ β =
                  ((v t : ℤ) * ((v t : ℤ) - 1)) / ((p ^ d : ℕ) : ℤ) := by
                rw [hβ_eq, pow_add, mul_assoc,
                  Int.mul_ediv_mul_of_pos _ _ (pow_pos (by exact_mod_cast hp.pos) 2), Nat.cast_pow]
              rw [hdiv_eq] at hdvd2
              exact mod_zero_or_one_and_div_dvd_prime hp hd1 (hpow_eq ▸ hv.1 t) hdvd1 hdvd2,
          fun t₁ t₂ ht ⟨h1, h2⟩ ↦ by
            have hdvd := (hv.2.2 t₁ t₂ ht).1
            have hdvd2 := (hcop h0).dvd_of_dvd_mul_right (hv.2.2 t₁ t₂ ht).2
            rcases eq_or_ne β 2 with rfl | hβne
            · rw [show ((p : ℤ) ^ 2 * (v t₁ : ℤ) * (v t₂ : ℤ)) / (p : ℤ) ^ 2 =
                  (v t₁ : ℤ) * (v t₂ : ℤ) by rw [mul_assoc, Int.mul_ediv_cancel_left _ hpZ2],
                h1, h2] at hdvd2
              exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hdvd2))
            · let d := β - 2
              have hd1 : 1 ≤ d := by omega
              rw [show β = 2 + d by omega, pow_add, mul_assoc, mul_dvd_mul_iff_left hpZ2] at hdvd
              have hdvdN : p ^ d ∣ v t₁ * v t₂ := by exact_mod_cast hdvd
              rw [h1, h2, mul_one] at hdvdN
              exact absurd (Nat.le_of_dvd Nat.one_pos hdvdN)
                (not_le_of_gt (one_lt_pow₀ hp.one_lt (by omega)))⟩)
      invFun := fun s ↦ match s with
        | Sum.inl v => ⟨⟨0, v.1⟩, v.2.1, fun t ↦ ⟨v.2.2.1 t, by simp⟩,
            fun t₁ t₂ ht ↦ ⟨v.2.2.2 t₁ t₂ ht, by simp⟩⟩
        | Sum.inr ⟨x, v⟩ => have h := hNz_dvd v.2.1 v.2.2
          ⟨⟨x.1, v.1⟩, h.1, fun t ↦ ⟨(h.2.1 t).1, dvd_mul_of_dvd_left (h.2.1 t).2 _⟩,
            fun t₁ t₂ ht ↦ ⟨(h.2.2 t₁ t₂ ht).1, dvd_mul_of_dvd_left (h.2.2 t₁ t₂ ht).2 _⟩⟩
      left_inv := fun ⟨⟨uk, _⟩, _⟩ ↦ by
        dsimp only; split_ifs with h0
        · subst h0; rfl
        · ext t <;> simp
      right_inv := fun s ↦ by
        rcases s with v | ⟨x, v⟩
        · simp
        · simp [x.2] }
  have hFinCoreZ : Finite CoreZ := Finite.of_injective
    (fun v : CoreZ ↦ fun t : Fin r ↦ (⟨v.1 t, v.2.1 t⟩ : Fin (p ^ (β - 1))))
    fun _ _ h ↦ Subtype.ext (funext fun t ↦ congrArg Fin.val (congrFun h t))
  have hFinCoreNz : Finite CoreNz := Finite.of_injective
    (fun v : CoreNz ↦ fun t : Fin r ↦
      (⟨v.1 t, by rcases v.2.1 t with h0 | h1 <;> [rw [h0]; rw [h1]] <;> omega⟩ : Fin 2))
    fun _ _ h ↦ Subtype.ext (funext fun t ↦ congrArg Fin.val (congrFun h t))
  rw [Nat.card_congr hsplit, Nat.card_sum, Nat.card_prod, Nat.card_congr equivNeZeroFin,
    Nat.card_fin, Nat.card_congr (equivZeroOrOneTuples r), natCard_option, Nat.card_fin,
    card_irredTailCore hp hβ]
  split_ifs <;> rfl

/-- Closed-form count for two-peak compositions `(2, 1^(k - 1), β, 1^r)` with `k ≥ 1` and
`β ≥ 2`. -/
public theorem irredCompCount_two_one_beta_one {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k)
    (r : ℕ) {β : ℕ} (hβ : 2 ≤ β) :
    irredCompCount p (2 :: List.replicate (k - 1) 1 ++ β :: List.replicate r 1) =
      if β = 2 then p ^ (k + r - 1 + r) + (r + 1) * p ^ (k + r - 1) * (p - 1)
      else (r + 1) * (p ^ (k + r - 1 + r) + p ^ (k + r - 1) * (p - 1)) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show k' + 1 - 1 = k' by omega, show k' + 1 + r - 1 = k' + r by omega]
  let α := 2 :: List.replicate k' 1 ++ β :: List.replicate r 1
  have hα_pos : ∀ x ∈ α, 1 ≤ x := fun x hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hx; · omega
    rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_replicate] at hx; omega
    · rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · simp only [List.mem_replicate] at hx; omega
  have hlen : α.length = k' + r + 2 := by simp [α]; omega
  rw [irredCompCount_def, Nat.card_congr (irredCompEquivOffDiag hp hα_pos)]
  let Core := {uv : Fin p × (Fin r → ℕ) // (∀ t, uv.2 t < p ^ (β - 1)) ∧
    (∀ t : Fin r, (p : ℤ) ^ β ∣ (p : ℤ) ^ 2 * (uv.2 t : ℤ) * ((uv.2 t : ℤ) - 1) ∧
      (p : ℤ) ∣ (((p : ℤ) ^ 2 * (uv.2 t : ℤ) * ((uv.2 t : ℤ) - 1)) / (p : ℤ) ^ β) *
        (uv.1.val : ℤ)) ∧
    (∀ t₁ t₂ : Fin r, t₁ < t₂ → (p : ℤ) ^ β ∣ (p : ℤ) ^ 2 * (uv.2 t₁ : ℤ) * (uv.2 t₂ : ℤ) ∧
      (p : ℤ) ∣ (((p : ℤ) ^ 2 * (uv.2 t₁ : ℤ) * (uv.2 t₂ : ℤ)) / (p : ℤ) ^ β) *
        (uv.1.val : ℤ))}
  let idx0 : Fin α.length := ⟨0, by rw [hlen]; omega⟩
  let idxK : Fin α.length := ⟨k' + 1, by rw [hlen]; omega⟩
  let idxL (t : Fin k') : Fin α.length := ⟨t.val + 1, by rw [hlen]; omega⟩
  let idxR (t : Fin r) : Fin α.length := ⟨k' + 2 + t.val, by rw [hlen]; omega⟩
  let equivProd : IrredOffDiag p α ≃ (Fin k' → Fin p) × (Fin r → Fin p) × Core :=
    { toFun := fun a ↦
        let hiff := (two_one_beta_one_col_mul_mem_iff hp hβ a.1 a.2.1).mp a.2.2
        have hα0 : α[0] = 2 := rfl
        have hαk : α[k' + 1] = β := by rw [getElem_two_one_beta_one (by rw [hlen]; omega)]; simp
        (fun t ↦ ⟨a.1 idx0 (idxL t) (Fin.lt_def.mpr (by simp [idx0, idxL])),
            by simpa [idx0, hα0] using a.2.1 idx0 (idxL t) (Fin.lt_def.mpr (by simp [idx0, idxL]))⟩,
          fun t ↦ ⟨a.1 idx0 (idxR t) (Fin.lt_def.mpr (by simp [idx0, idxR])),
            by simpa [idx0, hα0] using a.2.1 idx0 (idxR t) (Fin.lt_def.mpr (by simp [idx0, idxR]))⟩,
          ⟨⟨⟨a.1 idx0 idxK (Fin.lt_def.mpr (by simp [idx0, idxK])),
              by simpa [idx0, hα0] using a.2.1 idx0 idxK (Fin.lt_def.mpr (by simp [idx0, idxK]))⟩,
            fun t ↦ a.1 idxK (idxR t) (Fin.lt_def.mpr (by simp [idxK, idxR]; omega))⟩,
            fun t ↦ by
              simpa [idxK, hαk] using
                a.2.1 idxK (idxR t) (Fin.lt_def.mpr (by simp [idxK, idxR]; omega)),
            hiff.1, hiff.2⟩)
      invFun := fun ⟨u₁, u₂, uv⟩ ↦
        let a : ∀ i j : Fin α.length, i < j → ℕ := fun i j hij ↦
          if i.val = 0 then
            if h1 : j.val ≤ k' then (u₁ ⟨j.val - 1, by omega⟩).val
            else if h2 : j.val = k' + 1 then uv.1.1.val
            else (u₂ ⟨j.val - (k' + 2), by have : j.val < k' + r + 2 := hlen ▸ j.isLt; omega⟩).val
          else if h3 : i.val = k' + 1 then uv.1.2 ⟨j.val - (k' + 2), by
            have hij_v : i.val < j.val := hij; have : j.val < k' + r + 2 := hlen ▸ j.isLt; omega⟩
          else 0
        have ha_bound : ∀ (i j : Fin α.length) (hij : i < j),
            a i j hij < p ^ (α[i.val] - 1) := fun i j hij ↦ by
          dsimp only [a]; rw [getElem_two_one_beta_one i.isLt]
          by_cases h0 : i.val = 0
          · simp only [h0, ↓reduceIte]; by_cases h1 : j.val ≤ k'
            · simp only [h1, ↓reduceDIte]; simp [(u₁ ⟨j.val - 1, by omega⟩).isLt]
            · simp only [h1, ↓reduceDIte]; by_cases h2 : j.val = k' + 1
              · simp only [h2, ↓reduceDIte]; simp [uv.1.1.isLt]
              · simp only [h2, ↓reduceDIte]
                simp [(u₂ ⟨j.val - (k' + 2), by
                  have : j.val < k' + r + 2 := hlen ▸ j.isLt; omega⟩).isLt]
          · simp only [h0, ↓reduceIte]; by_cases h3 : i.val = k' + 1
            · simp only [h3, Nat.not_add_one_le_self, ↓reduceDIte]
              exact uv.2.1 ⟨j.val - (k' + 2), by
                have hij_v : i.val < j.val := hij
                have : j.val < k' + r + 2 := hlen ▸ j.isLt; omega⟩
            · simp only [h3, ↓reduceDIte]; split_ifs <;> simp [hp.pos]
        ⟨a, ha_bound, (two_one_beta_one_col_mul_mem_iff hp hβ a ha_bound).mpr
          ⟨fun t ↦ by have := uv.2.2.1 t; simpa [a, show ¬ k' + 2 + t.val ≤ k' by omega,
              show k' + 2 + t.val ≠ k' + 1 by omega, show ¬ k' + 1 ≤ k' by omega] using this,
            fun t₁ t₂ ht ↦ by
              have := uv.2.2.2 t₁ t₂ ht
              simpa [a, show ¬ k' + 2 + t₁.val ≤ k' by omega,
                show ¬ k' + 2 + t₂.val ≤ k' by omega, show k' + 2 + t₁.val ≠ k' + 1 by omega,
                show k' + 2 + t₂.val ≠ k' + 1 by omega, show ¬ k' + 1 ≤ k' by omega] using this⟩⟩
      left_inv := fun ⟨a, ha, _⟩ ↦ Subtype.ext (funext fun i ↦ funext fun j ↦ funext fun hij ↦ by
        dsimp only; have hij_v : i.val < j.val := Fin.lt_def.mp hij
        have hj_len : j.val < k' + r + 2 := hlen ▸ j.isLt
        split_ifs with h0 h1 h2 h3
        · exact congr_irredOffDiag a (Fin.ext h0.symm) (Fin.ext (by dsimp; omega) :
            (⟨j.val - 1 + 1, Nat.lt_of_lt_of_eq (by omega) hlen.symm⟩ : Fin α.length) = j)
            (Fin.lt_def.mpr (by simp [idx0])) hij
        · exact congr_irredOffDiag a (Fin.ext h0.symm) (Fin.ext h2.symm)
            (Fin.lt_def.mpr (by simp [idx0, idxK])) hij
        · exact congr_irredOffDiag a (Fin.ext h0.symm) (Fin.ext (by dsimp; omega) :
            (⟨k' + 2 + (j.val - (k' + 2)),
              Nat.lt_of_lt_of_eq (by omega) hlen.symm⟩ : Fin α.length) = j)
            (Fin.lt_def.mpr (by simp [idx0])) hij
        · exact congr_irredOffDiag a (Fin.ext h3.symm) (Fin.ext (by dsimp; omega) :
            (⟨k' + 2 + (j.val - (k' + 2)),
              Nat.lt_of_lt_of_eq (by omega) hlen.symm⟩ : Fin α.length) = j)
            (Fin.lt_def.mpr (by simp [idxK]; omega)) hij
        · have hlt := ha i j hij
          rw [getElem_two_one_beta_one i.isLt, ite_eq_right (fun h ↦ h0 h)] at hlt
          by_cases h_le : i.val ≤ k'
          · simp only [h_le, ↓reduceIte] at hlt; exact (by simpa using hlt : a i j hij = 0).symm
          · simp only [h_le, ↓reduceIte, h3] at hlt
            exact (by simpa using hlt : a i j hij = 0).symm)
      right_inv := fun ⟨u₁, u₂, ⟨⟨uk, v⟩, hv⟩⟩ ↦ by
        ext t
        · simp [idx0, idxL]
        · simp [idx0, idxR,
            show ¬ k' + 2 + t.val ≤ k' by omega, show k' + 2 + t.val ≠ k' + 1 by omega]
        · simp [idx0, idxK, show ¬ k' + 1 ≤ k' by omega]
        · simp [idxK, idxR] }
  rw [Nat.card_congr equivProd, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_fin, Nat.card_fin, Nat.card_fin]
  dsimp only [Core]; rw [card_two_one_beta_one_core hp hβ]
  split_ifs
  · rw [show p ^ k' * (p ^ r * (p ^ r + (p - 1) * (r + 1))) =
      p ^ (k' + r + r) + (r + 1) * p ^ (k' + r) * (p - 1) by rw [pow_add, pow_add]; ring]
  · rw [show p ^ k' * (p ^ r * ((r + 1) * p ^ r + (p - 1) * (r + 1))) =
      (r + 1) * (p ^ (k' + r + r) + p ^ (k' + r) * (p - 1)) by rw [pow_add, pow_add]; ring]

end TwoPeakFamily

end NumberTheory

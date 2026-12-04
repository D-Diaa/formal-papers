/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.OrthogonalTraceExhaustion

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stable Orthogonal Invariant Exterior Forms on Real Symmetric Matrices

Building on `PaperLib.Algebra.KTheory.BorelRegulator.OrthogonalTraceExhaustion`, this module proves
vanishing of $\mathrm{O}(N)$-anti-invariant exterior $q$-forms on $\mathfrak{p}_{\mathbb{R}}(N)$
throughout the stable range $q < N$, thereby establishing exhaustive generation of
$\mathrm{SO}(N)$-invariant exterior forms by real odd trace wedges $\omega_{N, 4m+1}$
(H. Weyl, *The Classical Groups*, 1939, Ch. II; A. Borel, *Ann. Sci. Éc. Norm. Supér.* (4) **7**
(1974), 235–272, §§7–9):

1. **Stable $\mathrm{O}(N)$-Anti-Invariant Vanishing ($q < N$)**:
   `antiOrthogInvSubmodule_eq_bot`, proved by outer induction on $N$ and inner degree-energy
   descent using coordinate reflections, $90^\circ$ Cayley rotations, and rank-$(N-2)$ reduction.
2. **Stable $\mathrm{SO}(N)$-Invariant Exhaustion and Even Decomposability ($q < N$)**:
   `weylUnitaryInvRealSubmodule_eq_orthogTraceSpan`,
   `weylUnitaryInvRealSubmodule_even_eq_decomp`, `orthogPrimQuot`, `orthogPrimQuot_even_eq_bot`,
   and `finrank_orthogPrimQuot_even`.
3. **Ground Witnesses and Rank-$2$ Sharpness**:
   `weylUnitaryInvRealSubmodule_three_eq_bot`, `weylUnitaryInvRealSubmodule_four_eq_bot`, and
   `antiOrthogInvSubmodule_two_ne_bot` (showing that the Euler $2$-form at $q = N = 2$ prevents
   relaxing $q < N$ to $q \le N$).
-/

public noncomputable section

open Matrix Equiv PaperLib.NumberTheory.Iwasawa.BorelRegulator
open PaperLib.NumberTheory.Iwasawa.BorelRationalVanish
open PaperLib.Algebra.KTheory.BorelRegulator.OrthogonalTraceExhaustion
open scoped PaperLib.NumberTheory.Iwasawa.BorelRegulator

namespace PaperLib.Algebra.KTheory.BorelRegulator.OrthogonalInvariantForms

/-! ### 1. $90^\circ$ Cayley Plane Rotations and Block Lifting -/

private theorem cayleyOrthogMat_one_conj_symmUnit {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    let R := cayleyOrthogMat a b 1
    R * symmUnit a b * Rᵀ = -symmUnit a b ∧
    R * (symmUnit a a + symmUnit b b) * Rᵀ = symmUnit a a + symmUnit b b ∧
    ∀ x y : Fin N, x ≠ a → x ≠ b → y ≠ a → y ≠ b → R * symmUnit x y * Rᵀ = symmUnit x y := by
  intro R
  have hcos : cayleyCos 1 = 0 := by change (1 - (1 : ℝ) ^ 2) / (1 + (1 : ℝ) ^ 2) = 0; norm_num
  have hsin : cayleySin 1 = 1 := by change 2 * (1 : ℝ) / (1 + (1 : ℝ) ^ 2) = 1; norm_num
  have hR : ∀ u v : Fin N, R u v =
      if u = a ∧ v = b then 1 else if u = b ∧ v = a then -1
      else if u = v ∧ u ≠ a ∧ u ≠ b then 1 else 0 := fun u v ↦ by
    change (((1 : Matrix (Fin N) (Fin N) ℝ) +
      (cayleyCos 1 - 1) • (Matrix.single a a (1 : ℝ) + Matrix.single b b 1) +
      cayleySin 1 • (Matrix.single a b 1 - Matrix.single b a 1)) :
        Matrix (Fin N) (Fin N) ℝ) u v = _
    simp only [hcos, hsin, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.single_apply, smul_eq_mul]
    by_cases hua : u = a
    · rw [hua]; by_cases hvb : v = b
      · rw [hvb]; simp [hab, hab.symm]
      · by_cases hva : v = a
        · rw [hva]; simp [hab, hab.symm]
        · simp [hab, hab.symm, hvb, Ne.symm hvb, Ne.symm hva]
    · by_cases hub : u = b
      · rw [hub]; by_cases hva : v = a
        · rw [hva]; simp [hab, hab.symm]
        · by_cases hvb : v = b
          · rw [hvb]; simp [hab, hab.symm]
          · simp [hab, hab.symm, hva, Ne.symm hva, Ne.symm hvb]
      · by_cases huv : u = v
        · rw [huv]; simp [huv ▸ hua, huv ▸ hub, Ne.symm (huv ▸ hua), Ne.symm (huv ▸ hub)]
        · simp [hua, hub, huv, Ne.symm hua, Ne.symm hub]
  have hmul : ∀ (p q : Fin N),
      R * Matrix.single p q 1 =
        if p = a then (-1 : ℝ) • Matrix.single b q 1 else if p = b then Matrix.single a q 1
        else Matrix.single p q 1 := fun p q ↦ by
    ext u v; rw [Matrix.mul_apply, Finset.sum_eq_single p]
    · simp only [Matrix.single_apply, hR u p]
      by_cases hpa : p = a
      · subst hpa; by_cases hub : u = b <;> by_cases hvq : v = q <;>
          simp [hab, hab.symm, hub, hvq, Ne.symm]
      · by_cases hpb : p = b
        · subst hpb; by_cases hua : u = a <;> by_cases hvq : v = q <;>
            simp [hab.symm, hua, hvq, Ne.symm]
        · by_cases hup : u = p <;> by_cases hvq : v = q <;>
            simp [hpa, hpb, hup, hvq, Ne.symm]
    · intro k _ hkp; simp [hkp.symm]
    · intro habs; exact False.elim (habs (Finset.mem_univ p))
  have hmulR : ∀ (p q : Fin N),
      Matrix.single p q 1 * Rᵀ =
        if q = a then (-1 : ℝ) • Matrix.single p b 1 else if q = b then Matrix.single p a 1
        else Matrix.single p q 1 := fun p q ↦ by
    ext u v; rw [Matrix.mul_apply, Finset.sum_eq_single q]
    · simp only [Matrix.single_apply, Matrix.transpose_apply, hR v q]
      by_cases hqa : q = a
      · subst hqa; by_cases hvb : v = b <;> by_cases hup : u = p <;>
          simp [hab, hab.symm, hvb, hup, Ne.symm]
      · by_cases hqb : q = b
        · subst hqb; by_cases hva : v = a <;> by_cases hup : u = p <;>
            simp [hab.symm, hva, hup, Ne.symm]
        · by_cases hvq : v = q <;> by_cases hup : u = p <;>
            simp [hqa, hqb, hvq, hup, Ne.symm]
    · intro k _ hkq; simp [hkq.symm]
    · intro habs; exact False.elim (habs (Finset.mem_univ q))
  have hconj : ∀ p q : Fin N, R * Matrix.single p q 1 * Rᵀ =
      let p' := if p = a then b else if p = b then a else p
      let q' := if q = a then b else if q = b then a else q
      ((if p = a then (-1 : ℝ) else 1) * (if q = a then (-1 : ℝ) else 1)) •
        Matrix.single p' q' 1 := fun p q ↦ by
    rw [hmul p q]
    by_cases hpa : p = a <;> by_cases hpb : p = b <;>
      by_cases hqa : q = a <;> by_cases hqb : q = b
    all_goals first
      | exact False.elim (hab (hpa.symm.trans hpb))
      | exact False.elim (hab (hqa.symm.trans hqb))
      | simp [hpa, hpb, hqa, hqb, hab.symm, hmulR]
  refine ⟨?_, ?_, fun x y hxa hxb hya hyb ↦ ?_⟩
  · simp only [symmUnit_eq_single_add, mul_add, add_mul, hconj, hab.symm, ↓reduceIte]
    ext u v; simp
  · simp only [symmUnit_eq_single_add, mul_add, add_mul, hconj, hab.symm, ↓reduceIte]
    ext u v; simp; ring
  · simp only [symmUnit_eq_single_add, mul_add, add_mul, hconj, hxa, hxb, hya, hyb, ↓reduceIte,
      mul_one, one_smul]

private def edgeEnergy {N q : ℕ} (i j : Fin q → Fin N) : ℕ :=
  ∑ x : Fin N, (edgeDeg i j x) ^ 2

private theorem lift_orthog_two {N : ℕ} {a b : Fin N} (hab : a ≠ b)
    (eV : Fin (N - 2) ≃ {x : Fin N // x ≠ a ∧ x ≠ b})
    (k' : Matrix (Fin (N - 2)) (Fin (N - 2)) ℝ) (hk' : k' * k'ᵀ = 1) :
    ∃ k : Matrix (Fin N) (Fin N) ℝ, k * kᵀ = 1 ∧ k.det = k'.det ∧
      (∀ x y : Fin (N - 2),
        k * Matrix.single (eV x).1 (eV y).1 1 * kᵀ =
          ∑ u : Fin (N - 2), ∑ v : Fin (N - 2),
            (k' u x * k' v y) • Matrix.single (eV u).1 (eV v).1 1) ∧
      k * (symmUnit a a - symmUnit b b) * kᵀ = symmUnit a a - symmUnit b b ∧
      k * symmUnit a b * kᵀ = symmUnit a b := by
  classical
  have hN2 : 2 ≤ N := by
    have h2 : ({a, b} : Finset (Fin N)).card ≤ (Finset.univ : Finset (Fin N)).card :=
      Finset.card_le_univ _
    rw [Finset.card_pair hab, Finset.card_univ, Fintype.card_fin] at h2; exact h2
  let eSum_fn : Fin 2 ⊕ Fin (N - 2) → Fin N
    | Sum.inl 0 => a
    | Sum.inl 1 => b
    | Sum.inr x => (eV x).1
  have heSum_inj : Function.Injective eSum_fn := by
    rintro (u | x) (v | y) h
    · fin_cases u <;> fin_cases v
      · rfl
      · exact False.elim (hab h)
      · exact False.elim (hab h.symm)
      · rfl
    · fin_cases u
      · exact False.elim ((eV y).2.1 h.symm)
      · exact False.elim ((eV y).2.2 h.symm)
    · fin_cases v
      · exact False.elim ((eV x).2.1 h)
      · exact False.elim ((eV x).2.2 h)
    · exact congrArg Sum.inr (eV.injective (Subtype.ext h))
  let eSum : Fin 2 ⊕ Fin (N - 2) ≃ Fin N :=
    Equiv.ofBijective eSum_fn ((Fintype.bijective_iff_injective_and_card eSum_fn).mpr
      ⟨heSum_inj, by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega⟩)
  let B : Matrix (Fin 2 ⊕ Fin (N - 2)) (Fin 2 ⊕ Fin (N - 2)) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 k'
  let k : Matrix (Fin N) (Fin N) ℝ := Matrix.reindex eSum eSum B
  have hB_orth : B * Bᵀ = 1 := by
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp [Matrix.transpose_one, hk', ← Matrix.fromBlocks_one]
  have hk_orth : k * kᵀ = 1 := by
    change Matrix.reindex eSum eSum B * (Matrix.reindex eSum eSum B)ᵀ = 1
    rw [Matrix.transpose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, hB_orth, Matrix.submatrix_one_equiv]
  have hk_det : k.det = k'.det := by
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have hk_apply : ∀ (u v : Fin 2 ⊕ Fin (N - 2)), k (eSum u) (eSum v) = B u v := fun u v ↦ by
    simp [k, Matrix.reindex_apply]
  have hsingle_conj : ∀ (p q : Fin 2 ⊕ Fin (N - 2)),
      k * Matrix.single (eSum p) (eSum q) 1 * kᵀ =
        ∑ u : Fin 2 ⊕ Fin (N - 2), ∑ v : Fin 2 ⊕ Fin (N - 2),
          (B u p * B v q) • Matrix.single (eSum u) (eSum v) 1 := fun p q ↦ by
    ext x y
    rw [← eSum.apply_symm_apply x, ← eSum.apply_symm_apply y]
    set u₀ := eSum.symm x; set v₀ := eSum.symm y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (eSum q)]
    · rw [Finset.sum_eq_single (eSum p)]
      · rw [Finset.sum_eq_single u₀]
        · rw [Finset.sum_eq_single v₀]
          · simp [hk_apply]
          · intro v _ hv; simp [show eSum v ≠ eSum v₀ from fun h ↦ hv (eSum.injective h)]
          · intro habs; exact False.elim (habs (Finset.mem_univ _))
        · intro u _ hu
          exact Finset.sum_eq_zero fun v _ ↦ by
            simp [show eSum u ≠ eSum u₀ from fun h ↦ hu (eSum.injective h)]
        · intro habs; exact False.elim (habs (Finset.mem_univ _))
      · intro r _ hr; simp [hr.symm]
      · intro habs; exact False.elim (habs (Finset.mem_univ _))
    · intro r _ hr; rw [Finset.sum_eq_zero fun _ _ ↦ by simp [hr.symm], zero_mul]
    · intro habs; exact False.elim (habs (Finset.mem_univ _))
  have hfix : ∀ (i₀ j₀ : Fin 2),
      k * Matrix.single (eSum (Sum.inl i₀)) (eSum (Sum.inl j₀)) 1 * kᵀ =
        Matrix.single (eSum (Sum.inl i₀)) (eSum (Sum.inl j₀)) 1 := fun i₀ j₀ ↦ by
    rw [hsingle_conj (Sum.inl i₀) (Sum.inl j₀)]
    simp only [Fintype.sum_sum_type]
    have h0l : ∀ (u : Fin (N - 2)), B (Sum.inr u) (Sum.inl i₀) = 0 := fun _ ↦ rfl
    have h0r : ∀ (v : Fin (N - 2)), B (Sum.inr v) (Sum.inl j₀) = 0 := fun _ ↦ rfl
    simp only [h0l, h0r, zero_mul, mul_zero, zero_smul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · simp [B]
      · intro v _ hv; simp [B, Matrix.one_apply_ne hv]
      · intro habs; exact False.elim (habs (Finset.mem_univ _))
    · intro u _ hu; exact Finset.sum_eq_zero fun v _ ↦ by simp [B, Matrix.one_apply_ne hu]
    · intro habs; exact False.elim (habs (Finset.mem_univ _))
  have ha : eSum (Sum.inl 0) = a := rfl
  have hb : eSum (Sum.inl 1) = b := rfl
  refine ⟨k, hk_orth, hk_det, ?_, ?_, ?_⟩
  · intro x y
    have h := hsingle_conj (Sum.inr x) (Sum.inr y)
    simp only [Fintype.sum_sum_type] at h
    have h0 : ∀ (u : Fin 2), B (Sum.inl u) (Sum.inr x) = 0 := fun _ ↦ rfl
    have h0' : ∀ (v : Fin 2), B (Sum.inl v) (Sum.inr y) = 0 := fun _ ↦ rfl
    simp only [h0, h0', zero_mul, mul_zero, zero_smul, Finset.sum_const_zero, zero_add] at h
    exact h
  · simp only [symmUnit_eq_single_add, mul_sub, sub_mul, mul_add, add_mul, ← ha, ← hb, hfix]
  · simp only [symmUnit_eq_single_add, mul_add, add_mul, ← ha, ← hb, hfix]

/-! ### 2. Stable Vanishing of $\mathrm{O}(N)$-Anti-Invariant Forms ($q < N$) -/

/-- Degree-energy drop lemma when shifting two incidences from vertex `v` (`deg v ≥ 5`) to leaf
`a` (`deg a = 1`). -/
private theorem edgeEnergy_lt_of_shift_two {N q : ℕ} {i j i_new j_new : Fin q → Fin N}
    {v a : Fin N} (hva : v ≠ a) (hdv : 5 ≤ edgeDeg i j v) (hda : edgeDeg i j a = 1)
    (hdeg_new : ∀ x : Fin N, edgeDeg i_new j_new x =
      if x = v then edgeDeg i j v - 2 else if x = a then 3 else edgeDeg i j x) :
    edgeEnergy i_new j_new < edgeEnergy i j := by
  simp only [edgeEnergy]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase (Finset.univ.erase v) _
      (Finset.mem_erase.mpr ⟨hva.symm, Finset.mem_univ a⟩)]
  conv_rhs =>
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
      ← Finset.add_sum_erase (Finset.univ.erase v) _
        (Finset.mem_erase.mpr ⟨hva.symm, Finset.mem_univ a⟩)]
  have hrest_E : ∑ x ∈ (Finset.univ.erase v).erase a, (edgeDeg i_new j_new x) ^ 2 =
      ∑ x ∈ (Finset.univ.erase v).erase a, (edgeDeg i j x) ^ 2 :=
    Finset.sum_congr rfl fun x hx ↦ by
      have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
      have hxv : x ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      rw [hdeg_new x]; simp [hxv, hxa]
  rw [hrest_E, hdeg_new v, hdeg_new a, hda]
  simp only [↓reduceIte, hva.symm]
  have hsub : edgeDeg i j v = (edgeDeg i j v - 2) + 2 := by omega
  have hge3 : 3 ≤ edgeDeg i j v - 2 := by omega
  generalize edgeDeg i j v - 2 = t at hsub hge3 ⊢
  rw [hsub]; nlinarith

/-- Helper computing updated vertex degrees after replacing slot `r_b` (`v — b`) with `a — b` and
slot `r` (`v — w`) with `a — w`. -/
private theorem edgeDeg_shift_two {N q : ℕ} {i j : Fin q → Fin N} {v a b w : Fin N}
    {r_b r : Fin q} (hrb_ne : r ≠ r_b) (hva : v ≠ a) (hvb : v ≠ b) (_hab : a ≠ b)
    (hrb_eq : symmUnit (i r_b) (j r_b) = symmUnit v b)
    (hr_eq : symmUnit (i r) (j r) = symmUnit v w)
    (hda : edgeDeg i j a = 1) (hdv : 5 ≤ edgeDeg i j v)
    (i_new j_new : Fin q → Fin N)
    (hnew_rb : symmUnit (i_new r_b) (j_new r_b) = symmUnit a b)
    (hnew_r : symmUnit (i_new r) (j_new r) = symmUnit a w)
    (hnew_rest : ∀ s, s ≠ r_b → s ≠ r → i_new s = i s ∧ j_new s = j s) :
    ∀ x : Fin N, edgeDeg i_new j_new x =
      if x = v then edgeDeg i j v - 2 else if x = a then 3 else edgeDeg i j x := by
  have hslot : ∀ (p₁ q₁ p₂ q₂ x : Fin N), symmUnit p₁ q₁ = symmUnit p₂ q₂ →
      (if p₁ = x then 1 else 0) + (if q₁ = x then 1 else 0) =
      (if p₂ = x then 1 else 0) + (if q₂ = x then 1 else 0) := fun p₁ q₁ p₂ q₂ x heq ↦ by
    have hz := (symmUnit_apply_ne_zero_iff p₁ q₁ p₂ q₂).mp
      (by rw [heq]; exact (symmUnit_apply_ne_zero_iff p₂ q₂ p₂ q₂).mpr (Or.inl ⟨rfl, rfl⟩))
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; omega
  intro x
  have hsum_old : edgeDeg i j x =
      ((if v = x then 1 else 0) + (if b = x then 1 else 0)) +
      ((if v = x then 1 else 0) + (if w = x then 1 else 0)) +
      ∑ s ∈ (Finset.univ.erase r_b).erase r,
        ((if i s = x then 1 else 0) + (if j s = x then 1 else 0)) := by
    rw [edgeDeg_eq_sum]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r_b),
      ← Finset.add_sum_erase (Finset.univ.erase r_b) _
        (Finset.mem_erase.mpr ⟨hrb_ne, Finset.mem_univ r⟩),
      hslot _ _ _ _ x hrb_eq, hslot _ _ _ _ x hr_eq]
    ring
  have hsum_new : edgeDeg i_new j_new x =
      ((if a = x then 1 else 0) + (if b = x then 1 else 0)) +
      ((if a = x then 1 else 0) + (if w = x then 1 else 0)) +
      ∑ s ∈ (Finset.univ.erase r_b).erase r,
        ((if i s = x then 1 else 0) + (if j s = x then 1 else 0)) := by
    rw [edgeDeg_eq_sum]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r_b),
      ← Finset.add_sum_erase (Finset.univ.erase r_b) _
        (Finset.mem_erase.mpr ⟨hrb_ne, Finset.mem_univ r⟩),
      hslot _ _ _ _ x hnew_rb, hslot _ _ _ _ x hnew_r]
    have hrest_eq : ∑ s ∈ (Finset.univ.erase r_b).erase r,
        ((if i_new s = x then 1 else 0) + (if j_new s = x then 1 else 0)) =
        ∑ s ∈ (Finset.univ.erase r_b).erase r,
          ((if i s = x then 1 else 0) + (if j s = x then 1 else 0)) :=
      Finset.sum_congr rfl fun s hs ↦ by
        obtain ⟨h1, h2⟩ := hnew_rest s
          (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1 (Finset.mem_erase.mp hs).1
        rw [h1, h2]
    rw [hrest_eq]; ring
  by_cases hxv : x = v
  · subst hxv; simp only [↓reduceIte, hva.symm, hvb.symm] at hsum_old hsum_new ⊢; omega
  · by_cases hxa : x = a
    · rw [hxa] at hsum_old hsum_new ⊢
      simp only [hva, hva.symm, ↓reduceIte] at hsum_old hsum_new ⊢; omega
    · simp only [hxv, hxa, Ne.symm hxv, Ne.symm hxa, ↓reduceIte] at hsum_old hsum_new ⊢; omega

/-- Core anti-invariant vanishing theorem on `Matrix (Fin N) (Fin N) ℝ` for $q < N$. -/
private theorem orthog_anti_inv_eq_zero :
    ∀ (N : ℕ) (q : ℕ), q < N →
      ∀ (Φ : Matrix (Fin N) (Fin N) ℝ [⋀^Fin q]→ₗ[ℝ] ℝ),
        (∀ (k : Matrix (Fin N) (Fin N) ℝ), k * kᵀ = 1 →
          ∀ A, Φ (fun r ↦ k * A r * kᵀ) = k.det • Φ A) →
        (∀ A r X, Φ (Function.update A r Xᵀ) = Φ (Function.update A r X)) →
        Φ = 0 := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ihN =>
    intro q hq Φ hAnti hTrans
    have hSO : ∀ (k : Matrix (Fin N) (Fin N) ℝ), k * kᵀ = 1 → k.det = 1 →
        ∀ A, Φ (fun r ↦ k * A r * kᵀ) = Φ A := fun k hk hdet A ↦ by
      rw [hAnti k hk A, hdet, one_smul]
    have hLie : ∀ {a b : Fin N}, a ≠ b → ∀ A,
        lieDerivMultilin (Matrix.single a b 1 - Matrix.single b a 1) Φ.toMultilinearMap A = 0 :=
      fun hab A ↦ lieDerivMultilin_orthog_eq_zero Φ.toMultilinearMap hSO hab A
    have hOddDeg : ∀ (i j : Fin q → Fin N) (x : Fin N),
        Even (edgeDeg i j x) → Φ (fun r ↦ symmUnit (i r) (j r)) = 0 := fun i j x hev ↦ by
      have h1 := hAnti (coordReflect x) (coordReflect_orthog x) (fun r ↦ symmUnit (i r) (j r))
      rw [coordReflect_det x] at h1
      simp only [coordReflect_conj_symmUnit] at h1
      change Φ.toMultilinearMap _ = _ at h1
      rw [Φ.toMultilinearMap.map_smul_univ] at h1
      simp only [RingHom.id_apply, prod_coordReflect_sign, hev.neg_one_pow, one_smul,
        neg_one_smul, AlternatingMap.coe_multilinearMap] at h1
      linarith
    have hIso : ∀ {a b : Fin N} (hab : a ≠ b) (r₀ : Fin q)
        (A : Fin q → Matrix (Fin N) (Fin N) ℝ),
        A r₀ = symmUnit a b →
        (∀ r : Fin q, r ≠ r₀ → ∃ x y : Fin N, x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧
          A r = symmUnit x y) → Φ A = 0 := by
      intro a b hab r₀ A hr₀ hrest
      let R := cayleyOrthogMat a b 1
      obtain ⟨hRab, _, hRxy⟩ := cayleyOrthogMat_one_conj_symmUnit hab
      have h1 := hSO R (cayleyOrthogMat_mul_transpose hab 1) (cayleyOrthogMat_det hab 1) A
      have hfn : (fun r ↦ R * A r * Rᵀ) = Function.update A r₀ (-A r₀) := funext fun r ↦ by
        by_cases hrr : r = r₀
        · subst hrr; rw [Function.update_self, hr₀]; exact hRab
        · obtain ⟨x, y, hxa, hxb, hya, hyb, hAr⟩ := hrest r hrr
          rw [Function.update_of_ne hrr, hAr]; exact hRxy x y hxa hxb hya hyb
      rw [hfn, Φ.map_update_neg, Function.update_eq_self] at h1
      linarith
    have hPair : ∀ {a b : Fin N} (hab : a ≠ b) {r_a r_b : Fin q} (hrab : r_a ≠ r_b)
        (A : Fin q → Matrix (Fin N) (Fin N) ℝ),
        A r_a = symmUnit a a → A r_b = symmUnit a b →
        (∀ r : Fin q, r ≠ r_a → r ≠ r_b → ∃ x y : Fin N, x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧
          A r = symmUnit x y) → Φ A = 0 := by
      intro a b hab r_a r_b hrab A hra hrb hrest
      have hsplit : symmUnit a a =
          (2⁻¹ : ℝ) • (symmUnit a a + symmUnit b b) +
            (2⁻¹ : ℝ) • (symmUnit a a - symmUnit b b) := by
        ext x y; simp; ring
      have hsum : Φ A = (2⁻¹ : ℝ) * Φ (Function.update A r_a (symmUnit a a + symmUnit b b)) +
          (2⁻¹ : ℝ) * Φ (Function.update A r_a (symmUnit a a - symmUnit b b)) := by
        conv_lhs => rw [← Function.update_eq_self r_a A, hra, hsplit]
        rw [Φ.map_update_add, Φ.map_update_smul, Φ.map_update_smul, smul_eq_mul, smul_eq_mul]
      have hplus : Φ (Function.update A r_a (symmUnit a a + symmUnit b b)) = 0 := by
        let R := cayleyOrthogMat a b 1
        obtain ⟨hRab, hRplus, hRxy⟩ := cayleyOrthogMat_one_conj_symmUnit hab
        let Aplus := Function.update A r_a (symmUnit a a + symmUnit b b)
        have h1 := hSO R (cayleyOrthogMat_mul_transpose hab 1) (cayleyOrthogMat_det hab 1) Aplus
        have hfn : (fun r ↦ R * Aplus r * Rᵀ) = Function.update Aplus r_b (-Aplus r_b) :=
          funext fun r ↦ by
            by_cases hr1 : r = r_b
            · subst hr1
              rw [Function.update_self]
              have hAr : Aplus r = symmUnit a b := by
                rw [show Aplus r = A r from Function.update_of_ne hrab.symm _ _, hrb]
              rw [hAr]; exact hRab
            · by_cases hr2 : r = r_a
              · subst hr2
                rw [Function.update_of_ne hr1]
                have hAr : Aplus r = symmUnit a a + symmUnit b b := Function.update_self r _ A
                rw [hAr]; exact hRplus
              · obtain ⟨x, y, hxa, hxb, hya, hyb, hAr⟩ := hrest r hr2 hr1
                rw [Function.update_of_ne hr1]
                have hAr' : Aplus r = symmUnit x y := by
                  rw [show Aplus r = A r from Function.update_of_ne hr2 _ _, hAr]
                rw [hAr']; exact hRxy x y hxa hxb hya hyb
        rw [hfn, Φ.map_update_neg, Function.update_eq_self] at h1
        linarith
      have hminus : Φ (Function.update A r_a (symmUnit a a - symmUnit b b)) = 0 := by
        classical
        have hq2 : 2 ≤ q := by
          have h2 : ({r_a, r_b} : Finset (Fin q)).card ≤ (Finset.univ : Finset (Fin q)).card :=
            Finset.card_le_univ _
          rw [Finset.card_pair hrab, Finset.card_univ, Fintype.card_fin] at h2; exact h2
        have hN2 : 2 ≤ N := by omega
        have hcV : Fintype.card {x : Fin N // x ≠ a ∧ x ≠ b} = N - 2 := by
          have h1 : (Finset.univ.filter fun x : Fin N ↦ x ≠ a ∧ x ≠ b) =
              Finset.univ \ {a, b} := by ext x; simp
          rw [Fintype.card_subtype, h1, Finset.card_sdiff, Finset.inter_univ,
            Finset.card_univ, Fintype.card_fin, Finset.card_pair hab]
        have hcS : Fintype.card {r : Fin q // r ≠ r_a ∧ r ≠ r_b} = q - 2 := by
          have h1 : (Finset.univ.filter fun r : Fin q ↦ r ≠ r_a ∧ r ≠ r_b) =
              Finset.univ \ {r_a, r_b} := by ext r; simp
          rw [Fintype.card_subtype, h1, Finset.card_sdiff, Finset.inter_univ,
            Finset.card_univ, Fintype.card_fin, Finset.card_pair hrab]
        let eV : Fin (N - 2) ≃ {x : Fin N // x ≠ a ∧ x ≠ b} :=
          Fintype.equivOfCardEq ((Fintype.card_fin (N - 2)).trans hcV.symm)
        let eS : Fin (q - 2) ≃ {r : Fin q // r ≠ r_a ∧ r ≠ r_b} :=
          Fintype.equivOfCardEq ((Fintype.card_fin (q - 2)).trans hcS.symm)
        let embedMat : Matrix (Fin (N - 2)) (Fin (N - 2)) ℝ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ :=
          { toFun := fun B ↦ ∑ u : Fin (N - 2), ∑ v : Fin (N - 2),
              B u v • Matrix.single (eV u).1 (eV v).1 1
            map_add' := fun B₁ B₂ ↦ by
              simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
            map_smul' := fun c B ↦ by
              simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
                RingHom.id_apply] }
        let liftTuple (B : Fin (q - 2) → Matrix (Fin (N - 2)) (Fin (N - 2)) ℝ) :
            Fin q → Matrix (Fin N) (Fin N) ℝ := fun r ↦
          if hr1 : r = r_a then symmUnit a a - symmUnit b b
          else if hr2 : r = r_b then symmUnit a b
          else embedMat (B (eS.symm ⟨r, hr1, hr2⟩))
        have hlift_upd : ∀ B s X,
            liftTuple (Function.update B s X) =
              Function.update (liftTuple B) (eS s).1 (embedMat X) := fun B s X ↦ funext fun r ↦ by
          by_cases hr1 : r = r_a
          · have hne : r ≠ (eS s).1 := hr1 ▸ (eS s).2.1.symm
            rw [Function.update_of_ne hne]; simp [liftTuple, hr1]
          · by_cases hr2 : r = r_b
            · have hne : r ≠ (eS s).1 := hr2 ▸ (eS s).2.2.symm
              rw [Function.update_of_ne hne]; subst hr2; simp [liftTuple, hrab.symm]
            · by_cases hrs : r = (eS s).1
              · have hs' : eS.symm ⟨r, hr1, hr2⟩ = s :=
                  eS.injective (Subtype.ext (by simp [hrs]))
                rw [hrs, Function.update_self]; simp [liftTuple, ← hrs, hr1, hr2, hs']
              · have hs' : eS.symm ⟨r, hr1, hr2⟩ ≠ s := fun h ↦ hrs (by
                  have := congrArg (fun z ↦ (eS z).1) h; simpa using this)
                rw [Function.update_of_ne hrs]; simp [liftTuple, hr1, hr2, hs']
        let Φ' : Matrix (Fin (N - 2)) (Fin (N - 2)) ℝ [⋀^Fin (q - 2)]→ₗ[ℝ] ℝ :=
          { toFun := fun B ↦ Φ (liftTuple B)
            map_update_add' := fun B s X Y ↦ by
              cases Subsingleton.elim ‹DecidableEq (Fin (q - 2))› (instDecidableEqFin (q - 2))
              rw [hlift_upd, map_add, Φ.map_update_add, ← hlift_upd, ← hlift_upd]
            map_update_smul' := fun B s c X ↦ by
              cases Subsingleton.elim ‹DecidableEq (Fin (q - 2))› (instDecidableEqFin (q - 2))
              rw [hlift_upd, map_smul, Φ.map_update_smul, ← hlift_upd, RingHom.id_apply]
            map_eq_zero_of_eq' := fun B s₁ s₂ hB hs ↦ by
              refine Φ.map_eq_zero_of_eq (liftTuple B) (i := (eS s₁).1) (j := (eS s₂).1) ?_
                (fun h ↦ hs (eS.injective (Subtype.ext h)))
              simp only [liftTuple, (eS s₁).2.1, (eS s₁).2.2, (eS s₂).2.1, (eS s₂).2.2,
                ↓reduceDIte, Subtype.coe_eta, eS.symm_apply_apply, hB] }
        have hΦ'_anti : ∀ (k' : Matrix (Fin (N - 2)) (Fin (N - 2)) ℝ), k' * k'ᵀ = 1 →
            ∀ B, Φ' (fun s ↦ k' * B s * k'ᵀ) = k'.det • Φ' B := fun k' hk' B ↦ by
          obtain ⟨k, hk_orth, hk_det, hk_emb, hk_ab1, hk_ab2⟩ := lift_orthog_two hab eV k' hk'
          have hconj_emb : ∀ M : Matrix (Fin (N - 2)) (Fin (N - 2)) ℝ,
              k * embedMat M * kᵀ = embedMat (k' * M * k'ᵀ) := fun M ↦ by
            simp only [embedMat, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, Finset.sum_mul,
              Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hk_emb]
            ext p q'
            simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
              Matrix.transpose_apply,
              smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
            conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext u'; arg 2; ext u; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext u'; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun v' _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_; ring
          have hfn : liftTuple (fun s ↦ k' * B s * k'ᵀ) = fun r ↦ k * liftTuple B r * kᵀ :=
            funext fun r ↦ by
              by_cases hr1 : r = r_a
              · simp [liftTuple, hr1, hk_ab1]
              · by_cases hr2 : r = r_b
                · subst hr2; simp [liftTuple, hrab.symm, hk_ab2]
                · simp [liftTuple, hr1, hr2, hconj_emb]
          change Φ (liftTuple (fun s ↦ k' * B s * k'ᵀ)) = k'.det • Φ (liftTuple B)
          rw [hfn, hAnti k hk_orth, hk_det]
        have hΦ'_trans : ∀ B s X, Φ' (Function.update B s Xᵀ) = Φ' (Function.update B s X) := by
          intro B s X
          change Φ (liftTuple (Function.update B s Xᵀ)) = Φ (liftTuple (Function.update B s X))
          have htr : embedMat Xᵀ = (embedMat X)ᵀ := by
            simp only [embedMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_sum,
              Matrix.transpose_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            ext p q'; simp [Matrix.single_apply, and_comm]
          rw [hlift_upd, hlift_upd, htr, hTrans]
        have hΦ'_zero : Φ' = 0 := ihN (N - 2) (by omega) (q - 2) (by omega) Φ' hΦ'_anti hΦ'_trans
        let B₀ : Fin (q - 2) → Matrix (Fin (N - 2)) (Fin (N - 2)) ℝ := fun s ↦
          Matrix.of fun u v ↦ A (eS s).1 (eV u).1 (eV v).1
        have hlift_B₀ : liftTuple B₀ = Function.update A r_a (symmUnit a a - symmUnit b b) :=
          funext fun r ↦ by
            by_cases hr1 : r = r_a
            · subst hr1; rw [Function.update_self]; simp [liftTuple]
            · by_cases hr2 : r = r_b
              · rw [Function.update_of_ne hr1]; subst hr2; simp [liftTuple, hrab.symm, hrb]
              · rw [Function.update_of_ne hr1]
                obtain ⟨x, y, hxa, hxb, hya, hyb, hAr⟩ := hrest r hr1 hr2
                ext p q'
                simp only [liftTuple, hr1, hr2, ↓reduceDIte, embedMat, LinearMap.coe_mk,
                  AddHom.coe_mk, B₀, Matrix.of_apply, eS.apply_symm_apply, Matrix.sum_apply,
                  Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
                by_cases hp : p ≠ a ∧ p ≠ b
                · by_cases hq' : q' ≠ a ∧ q' ≠ b
                  · let u₀ := eV.symm ⟨p, hp⟩; let v₀ := eV.symm ⟨q', hq'⟩
                    rw [Finset.sum_eq_single u₀]
                    · rw [Finset.sum_eq_single v₀]
                      · simp [u₀, v₀]
                      · intro v _ hv
                        have hne : (eV v).1 ≠ q' :=
                          fun h ↦ hv (eV.injective (Subtype.ext (by simp [v₀, h])))
                        simp [hne]
                      · intro habs; exact False.elim (habs (Finset.mem_univ _))
                    · intro u _ hu
                      exact Finset.sum_eq_zero fun v _ ↦ by
                        have hne : (eV u).1 ≠ p :=
                          fun h ↦ hu (eV.injective (Subtype.ext (by simp [u₀, h])))
                        simp [hne]
                    · intro habs; exact False.elim (habs (Finset.mem_univ _))
                  · rw [Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by
                      have hne : (eV v).1 ≠ q' := fun h ↦ hq' (h ▸ (eV v).2)
                      simp [hne]]
                    rw [hAr]; simp only [symmUnit_eq_single_add, Matrix.add_apply,
                      Matrix.single_apply]
                    have h1 : ¬ (x = p ∧ y = q') := fun ⟨_, h2⟩ ↦ hq' (h2 ▸ ⟨hya, hyb⟩)
                    have h2 : ¬ (y = p ∧ x = q') := fun ⟨_, h2⟩ ↦ hq' (h2 ▸ ⟨hxa, hxb⟩)
                    simp [h1, h2]
                · rw [Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by
                    have hne : (eV u).1 ≠ p := fun h ↦ hp (h ▸ (eV u).2)
                    simp [hne]]
                  rw [hAr]; simp only [symmUnit_eq_single_add, Matrix.add_apply,
                    Matrix.single_apply]
                  have h1 : ¬ (x = p ∧ y = q') := fun ⟨h1, _⟩ ↦ hp (h1 ▸ ⟨hxa, hxb⟩)
                  have h2 : ¬ (y = p ∧ x = q') := fun ⟨h1, _⟩ ↦ hp (h1 ▸ ⟨hya, hyb⟩)
                  simp [h1, h2]
        rw [← hlift_B₀]; exact congrArg (fun f ↦ f B₀) hΦ'_zero
      rw [hsum, hplus, hminus]; ring
    suffices hsymm : ∀ E : ℕ, ∀ (i j : Fin q → Fin N),
        edgeEnergy i j ≤ E → Φ (fun r ↦ symmUnit (i r) (j r)) = 0 by
      exact AlternatingMap.ext (multilin_eq_zero_of_symmUnit Φ.toMultilinearMap hTrans
        fun i j ↦ hsymm (edgeEnergy i j) i j le_rfl)
    intro E
    induction E using Nat.strongRecOn with
    | ind E ihE =>
      intro i j hE
      by_cases hall_odd : ∀ x : Fin N, Odd (edgeDeg i j x)
      · classical
        let L : Finset (Fin N) := Finset.univ.filter fun x ↦ edgeDeg i j x = 1
        let H : Finset (Fin N) := Finset.univ.filter fun x ↦ 3 ≤ edgeDeg i j x
        have hLH_disj : Disjoint L H := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          have h1 := (Finset.mem_filter.mp hx1).2
          have h2 := (Finset.mem_filter.mp hx2).2; omega
        have hLH_union : L ∪ H = Finset.univ := by
          ext x; simp only [L, H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          obtain ⟨t, ht⟩ := hall_odd x; omega
        have hLH_card : L.card + H.card = N := by
          rw [← Finset.card_union_of_disjoint hLH_disj, hLH_union, Finset.card_univ,
            Fintype.card_fin]
        have hLH_sum : L.card + 3 * H.card ≤ 2 * q := by
          rw [← sum_edgeDeg i j, ← hLH_union, Finset.sum_union hLH_disj]
          have hL_s : ∑ x ∈ L, edgeDeg i j x = L.card := by
            rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2, Finset.sum_const,
              smul_eq_mul, mul_one]
          have hH_s : 3 * H.card ≤ ∑ x ∈ H, edgeDeg i j x := by
            calc 3 * H.card = ∑ _x ∈ H, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ x ∈ H, edgeDeg i j x := Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2
          omega
        have hH_lt_L : H.card < L.card := by omega
        have hleaf : ∀ a ∈ L, ∃ r : Fin q, ∃ w : Fin N, w ≠ a ∧
            symmUnit (i r) (j r) = symmUnit w a ∧
            ∀ s : Fin q, s ≠ r → i s ≠ a ∧ j s ≠ a := by
          intro a ha
          have hda : edgeDeg i j a = 1 := (Finset.mem_filter.mp ha).2
          have hmem : a ∈ edgeVerts i j := (edgeDeg_pos_iff i j a).mp (by omega)
          obtain ⟨r, hr⟩ := (mem_edgeVerts_iff i j a).mp hmem
          have huniq : ∀ s : Fin q, s ≠ r → i s ≠ a ∧ j s ≠ a := fun s hs ↦ by
            have hsum_a : edgeDeg i j a =
                ((if i r = a then 1 else 0) + (if j r = a then 1 else 0)) +
                ((if i s = a then 1 else 0) + (if j s = a then 1 else 0)) +
                ∑ t ∈ (Finset.univ.erase r).erase s,
                  ((if i t = a then 1 else 0) + (if j t = a then 1 else 0)) := by
              rw [edgeDeg_eq_sum]
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
                ← Finset.add_sum_erase (Finset.univ.erase r) _
                  (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩)]
              ring
            have hr1 : 1 ≤ (if i r = a then 1 else 0) + (if j r = a then 1 else 0) := by
              rcases hr with h | h <;> simp [h]
            constructor <;> intro habs <;> simp [habs] at hsum_a <;> omega
          have hne_end : i r ≠ j r := fun heq ↦ by
            have h2 : 2 ≤ edgeDeg i j a := by
              have hsum_a : edgeDeg i j a =
                  ((if i r = a then 1 else 0) + (if j r = a then 1 else 0)) +
                  ∑ t ∈ Finset.univ.erase r,
                    ((if i t = a then 1 else 0) + (if j t = a then 1 else 0)) := by
                rw [edgeDeg_eq_sum]
                exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)).symm
              rcases hr with h | h
              · have hj : j r = a := heq.symm.trans h; simp [h, hj] at hsum_a; omega
              · have hi : i r = a := heq.trans h; simp [hi, h] at hsum_a; omega
            omega
          rcases hr with hi | hj
          · exact ⟨r, j r, (hi ▸ hne_end).symm, by rw [hi, symmUnit_comm], huniq⟩
          · exact ⟨r, i r, hj ▸ hne_end, by rw [hj], huniq⟩
        by_cases hcaseA : ∃ a ∈ L, ∃ r : Fin q, ∃ b ∈ L, b ≠ a ∧
            symmUnit (i r) (j r) = symmUnit b a ∧ ∀ s ≠ r, i s ≠ a ∧ j s ≠ a
        · obtain ⟨a, _, r₀, b, hbL, hba, hr₀_eq, hrest_a⟩ := hcaseA
          obtain ⟨r_b, _, _, _, hrest_b⟩ := hleaf b hbL
          have hr_eq : r_b = r₀ := by
            by_contra hne
            have hb_not := hrest_b r₀ (Ne.symm hne)
            have h0 : symmUnit (i r₀) (j r₀) b a = 0 := by
              rw [symmUnit_eq_single_add, Matrix.add_apply, Matrix.single_apply,
                Matrix.single_apply]
              simp [hb_not.1, hb_not.2]
            rw [hr₀_eq] at h0
            exact (symmUnit_apply_ne_zero_iff b a b a).mpr (Or.inl ⟨rfl, rfl⟩) h0
          subst hr_eq
          refine hIso hba.symm r_b (fun r ↦ symmUnit (i r) (j r)) (hr₀_eq.trans (symmUnit_comm b a))
            fun r hr ↦ ⟨i r, j r, (hrest_a r hr).1, (hrest_b r hr).1, (hrest_a r hr).2,
              (hrest_b r hr).2, rfl⟩
        · have hnbr_in_H : ∀ a : {x // x ∈ L}, ∃ r : Fin q, ∃ v : {x // x ∈ H},
              v.1 ≠ a.1 ∧ symmUnit (i r) (j r) = symmUnit v.1 a.1 ∧
              ∀ s ≠ r, i s ≠ a.1 ∧ j s ≠ a.1 := fun ⟨a, ha⟩ ↦ by
            obtain ⟨r, w, hwa, hreq, huniq⟩ := hleaf a ha
            have hwH : w ∈ H := by
              have hw_in : w ∈ L ∪ H := hLH_union.symm ▸ Finset.mem_univ w
              rcases Finset.mem_union.mp hw_in with hwL | hwH
              · exact False.elim (hcaseA ⟨a, ha, r, w, hwL, hwa, hreq, huniq⟩)
              · exact hwH
            exact ⟨r, ⟨w, hwH⟩, hwa, hreq, huniq⟩
          choose r_leaf v_leaf hv_ne hv_eq hv_uniq using hnbr_in_H
          have hnot_inj : ¬ Function.Injective v_leaf := fun hinj ↦ by
            have hle := Fintype.card_le_of_injective v_leaf hinj
            rw [Fintype.card_coe, Fintype.card_coe] at hle; omega
          obtain ⟨a_sub, b_sub, hv_same, hab_sub⟩ : ∃ x y, v_leaf x = v_leaf y ∧ x ≠ y := by
            simpa [Function.Injective] using hnot_inj
          let a : Fin N := a_sub.1
          let b : Fin N := b_sub.1
          let v : Fin N := (v_leaf a_sub).1
          let r_a : Fin q := r_leaf a_sub
          let r_b : Fin q := r_leaf b_sub
          have hab : a ≠ b := fun h ↦ hab_sub (Subtype.ext h)
          have hva : v ≠ a := hv_ne a_sub
          have hvb : v ≠ b := by
            change (v_leaf a_sub).1 ≠ b_sub.1; rw [hv_same]; exact hv_ne b_sub
          have hra_eq : symmUnit (i r_a) (j r_a) = symmUnit v a := hv_eq a_sub
          have hrb_eq : symmUnit (i r_b) (j r_b) = symmUnit v b := by
            simpa [v, hv_same] using hv_eq b_sub
          have hrab : r_a ≠ r_b := fun h ↦ by
            have hmat : symmUnit v a = symmUnit v b := hra_eq.symm.trans (h ▸ hrb_eq)
            have h1 := (symmUnit_apply_ne_zero_iff v a v a).mpr (Or.inl ⟨rfl, rfl⟩)
            rw [hmat, symmUnit_apply_ne_zero_iff] at h1
            rcases h1 with ⟨_, h2⟩ | ⟨h2, _⟩
            · exact hab h2
            · exact hvb h2
          have hrest_a : ∀ s ≠ r_a, i s ≠ a ∧ j s ≠ a := hv_uniq a_sub
          have hrest_b : ∀ s ≠ r_b, i s ≠ b ∧ j s ≠ b := hv_uniq b_sub
          let G : Fin q → Matrix (Fin N) (Fin N) ℝ := fun r ↦ symmUnit (i r) (j r)
          let G' : Fin q → Matrix (Fin N) (Fin N) ℝ := Function.update G r_b (symmUnit a b)
          have hlie0 := hLie hva G'
          rw [lieDerivMultilin_def] at hlie0
          simp only [AlternatingMap.coe_multilinearMap] at hlie0
          have hterm_ra : Φ (Function.update G' r_a
              ((Matrix.single v a 1 - Matrix.single a v 1) * G' r_a -
                G' r_a * (Matrix.single v a 1 - Matrix.single a v 1))) = 0 := by
            have hGra : G' r_a = symmUnit v a := by
              rw [show G' r_a = G r_a from Function.update_of_ne hrab _ _]; exact hra_eq
            rw [hGra, comm_skew_symmUnit hva]
            simp only [hva, hva.symm, ↓reduceIte, zero_sub, sub_zero]
            rw [show -symmUnit a a + symmUnit v v =
                symmUnit v v + (-1 : ℝ) • symmUnit a a by simp [neg_smul, one_smul]; abel,
              Φ.map_update_add, Φ.map_update_smul, smul_eq_mul]
            have hvv : Φ (Function.update G' r_a (symmUnit v v)) = 0 := by
              refine hIso hab r_b (Function.update G' r_a (symmUnit v v))
                (by simp [G', hrab.symm]) fun r hr ↦ ?_
              by_cases hr1 : r = r_a
              · subst hr1; exact ⟨v, v, hva, hvb, hva, hvb, by simp⟩
              · exact ⟨i r, j r, (hrest_a r hr1).1, (hrest_b r hr).1, (hrest_a r hr1).2,
                  (hrest_b r hr).2, by simp [G', G, hr, hr1]⟩
            have haa : Φ (Function.update G' r_a (symmUnit a a)) = 0 := by
              refine hPair hab hrab (Function.update G' r_a (symmUnit a a))
                (by simp) (by simp [G', hrab.symm]) fun r hr1 hr2 ↦
                  ⟨i r, j r, (hrest_a r hr1).1, (hrest_b r hr2).1, (hrest_a r hr1).2,
                    (hrest_b r hr2).2, by simp [G', G, hr1, hr2]⟩
            rw [hvv, haa]; ring
          have hterm_rb : Φ (Function.update G' r_b
              ((Matrix.single v a 1 - Matrix.single a v 1) * G' r_b -
                G' r_b * (Matrix.single v a 1 - Matrix.single a v 1))) = Φ G := by
            have hGrb : G' r_b = symmUnit a b := Function.update_self r_b _ G
            rw [hGrb, comm_skew_symmUnit hva]
            simp only [hva.symm, hvb.symm, hab.symm, ↓reduceIte, sub_zero, add_zero]
            exact congrArg Φ (funext fun r ↦ by
              by_cases hrr : r = r_b
              · subst hrr; simp [G, hrb_eq]
              · simp [G', hrr])
          have hterm_other : ∀ r : Fin q, r ≠ r_a → r ≠ r_b →
              (i r ≠ v ∧ j r ≠ v →
                Φ (Function.update G' r ((Matrix.single v a 1 - Matrix.single a v 1) * G' r -
                  G' r * (Matrix.single v a 1 - Matrix.single a v 1))) = 0) ∧
              (i r = v ∧ j r = v →
                Φ (Function.update G' r ((Matrix.single v a 1 - Matrix.single a v 1) * G' r -
                  G' r * (Matrix.single v a 1 - Matrix.single a v 1))) = 0) := by
            intro r hr1 hr2
            have hGr : G' r = symmUnit (i r) (j r) := Function.update_of_ne hr2 _ _
            have hia : i r ≠ a := (hrest_a r hr1).1
            have hja : j r ≠ a := (hrest_a r hr1).2
            refine ⟨fun ⟨hiv, hjv⟩ ↦ ?_, fun ⟨hiv, hjv⟩ ↦ ?_⟩
            · rw [hGr, comm_skew_symmUnit hva]
              simp only [hia, hja, hiv, hjv, ↓reduceIte, sub_self, add_zero]
              exact Φ.map_coord_zero r (Function.update_self r 0 G')
            · rw [hGr, hiv, hjv, comm_skew_symmUnit hva]
              simp only [hva, ↓reduceIte, zero_sub]
              rw [show -symmUnit a v + -symmUnit a v = (-2 : ℝ) • G' r_a by
                  rw [show G' r_a = symmUnit v a from
                    (Function.update_of_ne hrab _ _).trans hra_eq, symmUnit_comm v a]
                  ext x y; simp; ring,
                Φ.map_update_smul, smul_eq_mul]
              rw [Φ.map_eq_zero_of_eq (Function.update G' r (G' r_a)) (i := r) (j := r_a)
                (by simp [hr1.symm]) hr1, mul_zero]
          have hdv_ge3 : 3 ≤ edgeDeg i j v := (Finset.mem_filter.mp (v_leaf a_sub).2).2
          have hdv_odd : Odd (edgeDeg i j v) := hall_odd v
          have hv_at_ra : (if i r_a = v then 1 else 0) + (if j r_a = v then 1 else 0) = 1 := by
            have hz := (symmUnit_apply_ne_zero_iff (i r_a) (j r_a) v a).mp
              (by rw [hra_eq]; exact (symmUnit_apply_ne_zero_iff v a v a).mpr (Or.inl ⟨rfl, rfl⟩))
            rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1.symm, h2.symm, hva.symm]
          have hv_at_rb : (if i r_b = v then 1 else 0) + (if j r_b = v then 1 else 0) = 1 := by
            have hz := (symmUnit_apply_ne_zero_iff (i r_b) (j r_b) v b).mp
              (by rw [hrb_eq]; exact (symmUnit_apply_ne_zero_iff v b v b).mpr (Or.inl ⟨rfl, rfl⟩))
            rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1.symm, h2.symm, hvb.symm]
          have hsum_v : edgeDeg i j v = 2 + ∑ r ∈ (Finset.univ.erase r_a).erase r_b,
              ((if i r = v then 1 else 0) + (if j r = v then 1 else 0)) := by
            rw [edgeDeg_eq_sum]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r_a),
              ← Finset.add_sum_erase (Finset.univ.erase r_a) _
                (Finset.mem_erase.mpr ⟨hrab.symm, Finset.mem_univ r_b⟩),
              hv_at_ra, hv_at_rb]
            omega
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r_a),
            ← Finset.add_sum_erase (Finset.univ.erase r_a) _
              (Finset.mem_erase.mpr ⟨hrab.symm, Finset.mem_univ r_b⟩),
            hterm_ra, hterm_rb, zero_add] at hlie0
          by_cases hdv3 : edgeDeg i j v = 3
          · have hsum1 : ∑ r ∈ (Finset.univ.erase r_a).erase r_b,
                ((if i r = v then 1 else 0) + (if j r = v then 1 else 0)) = 1 := by omega
            obtain ⟨r_c, hrc_mem, hrc_ne0⟩ :=
              Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum1]; norm_num)
            have hrc_b : r_c ≠ r_b := (Finset.mem_erase.mp hrc_mem).1
            have hrc_a : r_c ≠ r_a := (Finset.mem_erase.mp (Finset.mem_erase.mp hrc_mem).2).1
            have hrc_eq1 : (if i r_c = v then 1 else 0) + (if j r_c = v then 1 else 0) = 1 ∧
                ∀ r ∈ (Finset.univ.erase r_a).erase r_b, r ≠ r_c → i r ≠ v ∧ j r ≠ v := by
              have hsp := Finset.add_sum_erase _ (fun r ↦ (if i r = v then 1 else 0) +
                (if j r = v then 1 else 0)) hrc_mem
              rw [hsum1] at hsp
              have h1 : (if i r_c = v then 1 else 0) + (if j r_c = v then 1 else 0) = 1 := by omega
              refine ⟨h1, fun r hr hrc ↦ ?_⟩
              have hsum0 : ∑ s ∈ ((Finset.univ.erase r_a).erase r_b).erase r_c,
                  ((if i s = v then 1 else 0) + (if j s = v then 1 else 0)) = 0 := by omega
              have h0 := Finset.sum_eq_zero_iff.mp hsum0 r (Finset.mem_erase.mpr ⟨hrc, hr⟩)
              constructor <;> intro h <;> simp [h] at h0
            rw [Finset.sum_eq_single r_c
              (fun r hr hrc ↦ (hterm_other r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
                (Finset.mem_erase.mp hr).1).1 (hrc_eq1.2 r hr hrc))
              (fun habs ↦ False.elim (habs hrc_mem))] at hlie0
            let w : Fin N := if i r_c = v then j r_c else i r_c
            have hrc_mat : G' r_c = symmUnit v w := by
              dsimp only [G']; rw [Function.update_of_ne hrc_b]
              change symmUnit (i r_c) (j r_c) = symmUnit v w
              by_cases hiv : i r_c = v
              · simp [w, hiv]
              · have hjv : j r_c = v := by by_contra h; simp [hiv, h] at hrc_eq1
                simp [w, hiv, hjv, symmUnit_comm]
            have hwv : w ≠ v := by
              dsimp only [w]; split_ifs with hiv
              · intro h; simp [hiv, h] at hrc_eq1
              · exact hiv
            have hwa : w ≠ a := by
              dsimp only [w]; split_ifs with hiv
              · exact (hrest_a r_c hrc_a).2
              · exact (hrest_a r_c hrc_a).1
            rw [hrc_mat, comm_skew_symmUnit hva] at hlie0
            simp only [hva, hwv, hwa, ↓reduceIte, zero_sub, sub_zero, add_zero] at hlie0
            rw [show -symmUnit a w = (-1 : ℝ) • symmUnit a w by simp, Φ.map_update_smul,
              smul_eq_mul] at hlie0
            let τ : Equiv.Perm (Fin N) := Equiv.swap v a
            have hτ_det : (permMat τ).det = -1 := by
              rw [permMat_det, Equiv.Perm.sign_swap hva]; norm_num
            have hconj_G : (fun r ↦ permMat τ * Function.update G' r_c (symmUnit a w) r *
                (permMat τ)ᵀ) = G := funext fun r ↦ by
              by_cases hr1 : r = r_c
              · subst hr1
                rw [Function.update_self, permMat_conj_symmUnit]
                simp only [τ, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hwv hwa]
                rw [← hrc_mat]; dsimp only [G']; exact Function.update_of_ne hrc_b _ _
              · by_cases hr2 : r = r_b
                · subst hr2
                  rw [Function.update_of_ne hr1]
                  simp only [G', Function.update_self, permMat_conj_symmUnit, τ,
                    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hvb.symm hab.symm]
                  exact hrb_eq.symm
                · by_cases hr3 : r = r_a
                  · subst hr3
                    rw [Function.update_of_ne hr1]
                    simp only [G', Function.update_of_ne hr2, G, hra_eq, permMat_conj_symmUnit, τ,
                      Equiv.swap_apply_left, Equiv.swap_apply_right, symmUnit_comm a v]
                  · have hmem : r ∈ (Finset.univ.erase r_a).erase r_b :=
                      Finset.mem_erase.mpr ⟨hr2, Finset.mem_erase.mpr ⟨hr3, Finset.mem_univ _⟩⟩
                    have hnv := hrc_eq1.2 r hmem hr1
                    have hna := hrest_a r hr3
                    rw [Function.update_of_ne hr1]
                    simp only [G', Function.update_of_ne hr2, G, permMat_conj_symmUnit, τ,
                      Equiv.swap_apply_of_ne_of_ne hnv.1 hna.1,
                      Equiv.swap_apply_of_ne_of_ne hnv.2 hna.2]
            have hanti_τ := hAnti (permMat τ) (permMat_orthog τ)
              (Function.update G' r_c (symmUnit a w))
            rw [hconj_G, hτ_det, neg_one_smul] at hanti_τ
            linarith
          · have hdv_ge5 : 5 ≤ edgeDeg i j v := by obtain ⟨t, ht⟩ := hdv_odd; omega
            have hda1 : edgeDeg i j a = 1 := (Finset.mem_filter.mp a_sub.2).2
            have hsum_zero : ∑ r ∈ (Finset.univ.erase r_a).erase r_b,
                Φ (Function.update G' r
                  ((Matrix.single v a 1 - Matrix.single a v 1) * G' r -
                    G' r * (Matrix.single v a 1 - Matrix.single a v 1))) = 0 := by
              refine Finset.sum_eq_zero fun r hr ↦ ?_
              have hrb' : r ≠ r_b := (Finset.mem_erase.mp hr).1
              have hra' : r ≠ r_a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
              by_cases hnotv : i r ≠ v ∧ j r ≠ v
              · exact (hterm_other r hra' hrb').1 hnotv
              · by_cases hbothv : i r = v ∧ j r = v
                · exact (hterm_other r hra' hrb').2 hbothv
                · let w : Fin N := if i r = v then j r else i r
                  have hr_eq : symmUnit (i r) (j r) = symmUnit v w := by
                    by_cases hiv : i r = v
                    · simp [w, hiv]
                    · have hjv : j r = v := by tauto
                      simp [w, hiv, hjv, symmUnit_comm]
                  have hwv : w ≠ v := by dsimp only [w]; split_ifs with hiv <;> tauto
                  have hwa : w ≠ a := by
                    dsimp only [w]; split_ifs with hiv
                    · exact (hrest_a r hra').2
                    · exact (hrest_a r hra').1
                  have hGr : G' r = symmUnit v w := (Function.update_of_ne hrb' _ _).trans hr_eq
                  rw [hGr, comm_skew_symmUnit hva]
                  simp only [hva, hwv, hwa, ↓reduceIte, zero_sub, sub_zero, add_zero]
                  rw [show -symmUnit a w = (-1 : ℝ) • symmUnit a w by simp,
                    Φ.map_update_smul, smul_eq_mul]
                  let i_new : Fin q → Fin N := fun s ↦
                    if s = r_b then a else if s = r then a else i s
                  let j_new : Fin q → Fin N := fun s ↦
                    if s = r_b then b else if s = r then w else j s
                  have hupd_eq : Function.update G' r (symmUnit a w) =
                      fun s ↦ symmUnit (i_new s) (j_new s) := funext fun s ↦ by
                    by_cases hs1 : s = r
                    · subst hs1; simp [i_new, j_new, hrb']
                    · by_cases hs2 : s = r_b
                      · subst hs2; simp [G', i_new, j_new, hs1]
                      · simp [G', G, i_new, j_new, hs1, hs2]
                  rw [hupd_eq]
                  have hdeg_new := edgeDeg_shift_two hrb' hva hvb hab hrb_eq hr_eq hda1 hdv_ge5
                    i_new j_new (by simp [i_new, j_new]) (by simp [i_new, j_new, hrb'])
                    (fun s hs1 hs2 ↦ ⟨by simp [i_new, hs1, hs2], by simp [j_new, hs1, hs2]⟩)
                  have hE_lt := edgeEnergy_lt_of_shift_two hva hdv_ge5 hda1 hdeg_new
                  rw [ihE (edgeEnergy i_new j_new) (lt_of_lt_of_le hE_lt hE) i_new j_new le_rfl,
                    mul_zero]
            rw [hsum_zero, add_zero] at hlie0
            exact hlie0
      · push Not at hall_odd; obtain ⟨x, hx⟩ := hall_odd
        exact hOddDeg i j x hx

/-- **Stable $\mathrm{O}(N)$-Anti-Invariant Vanishing**: for all $q < N$,
`antiOrthogInvSubmodule N q = ⊥` (`\label{thm:br-oif-anti-vanish}`). -/
theorem antiOrthogInvSubmodule_eq_bot {N q : ℕ} (hq : q < N) :
    antiOrthogInvSubmodule N q = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro ω hω
  let Φ : Matrix (Fin N) (Fin N) ℝ [⋀^Fin q]→ₗ[ℝ] ℝ := ω.compLinearMap (symmCartanProj N)
  have hΦ0 : Φ = 0 := orthog_anti_inv_eq_zero N q hq Φ
    (fun k hk A ↦ by
      simp only [Φ, AlternatingMap.compLinearMap_apply, symmCartanProj_conj_orthog hk]
      exact AlternatingMap.congr_fun (hω k hk) (fun r ↦ symmCartanProj N (A r)))
    (fun A r X ↦ by
      change ω (fun s ↦ symmCartanProj N (Function.update A r Xᵀ s)) =
        ω (fun s ↦ symmCartanProj N (Function.update A r X s))
      exact congrArg ω (funext fun s ↦ by
        by_cases hsr : s = r
        · subst hsr; simp [symmCartanProj_transpose]
        · simp [hsr]))
  ext X
  calc ω X = Φ (fun r ↦ (X r).1) := congrArg ω (funext fun r ↦ (symmCartanProj_coe (X r)).symm)
    _ = 0 := by rw [hΦ0]; rfl

/-! ### 3. Stable $\mathrm{SO}(N)$-Invariant Exhaustion, Even Decomposability, and Sharpness -/

/-- **Exhaustive Orthogonal Trace Generation in the Stable Range ($q < N$)**: every
$\mathrm{SO}(N)$-invariant alternating $q$-form on `compactDualCartanSubmodule N` with $q < N$
lies in `orthogTraceSpan N q` (`\label{thm:br-oif-so-exhaust}`). -/
theorem weylUnitaryInvRealSubmodule_eq_orthogTraceSpan {N q : ℕ} (hq : q < N) :
    weylUnitaryInvRealSubmodule N q = orthogTraceSpan N q := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le q) hq
  rw [weylUnitaryInvRealSubmodule_eq_full_sup_anti hN, antiOrthogInvSubmodule_eq_bot hq,
    sup_bot_eq, fullOrthogInvSubmodule_eq_orthogTraceSpan (le_of_lt hq)]

/-- **Orthogonal Stable Even Decomposability**: for all $m \ge 1$ with $2m < N$, every
$\mathrm{SO}(N)$-invariant $(2m)$-form on `compactDualCartanSubmodule N` is decomposable
(`\label{cor:br-oif-even-decomp}`). -/
theorem weylUnitaryInvRealSubmodule_even_eq_decomp {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N) :
    weylUnitaryInvRealSubmodule N (2 * m) = orthogDecompSubmodule N (2 * m) := by
  refine le_antisymm ?_ (orthogDecompSubmodule_le N (2 * m))
  rw [weylUnitaryInvRealSubmodule_eq_orthogTraceSpan hN]
  exact orthogTraceSpan_even_le_decomp hm

/-- Primitive invariant submodule of $\mathrm{SO}(N)$-invariant $d$-forms modulo decomposable
invariants (`\label{def:br-oif-prim-quot}`). -/
def orthogPrimQuot (N d : ℕ) :
    Submodule ℝ ((compactDualCartanSubmodule N [⋀^Fin d]→ₗ[ℝ] ℝ) ⧸ orthogDecompSubmodule N d) :=
  (weylUnitaryInvRealSubmodule N d).map (orthogDecompSubmodule N d).mkQ

/-- In every positive even degree $2m < N$, `orthogPrimQuot N (2 * m) = ⊥`
(`\label{cor:br-oif-even-decomp}`). -/
theorem orthogPrimQuot_even_eq_bot {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N) :
    orthogPrimQuot N (2 * m) = ⊥ := by
  rw [orthogPrimQuot, weylUnitaryInvRealSubmodule_even_eq_decomp hm hN, eq_bot_iff]
  rintro _ ⟨x, hx, rfl⟩
  rw [Submodule.mem_bot]; exact (Submodule.Quotient.mk_eq_zero _).mpr hx

/-- In every positive even degree $2m < N$, `finrank ℝ (orthogPrimQuot N (2 * m)) = 0`. -/
theorem finrank_orthogPrimQuot_even {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N) :
    Module.finrank ℝ (orthogPrimQuot N (2 * m)) = 0 := by
  have : Subsingleton (orthogPrimQuot N (2 * m)) := by
    rw [orthogPrimQuot_even_eq_bot hm hN]; infer_instance
  exact Module.finrank_zero_of_subsingleton

/-- Low-degree ground witness: for all $N > 3$, `weylUnitaryInvRealSubmodule N 3 = ⊥`. -/
theorem weylUnitaryInvRealSubmodule_three_eq_bot {N : ℕ} (hN : 3 < N) :
    weylUnitaryInvRealSubmodule N 3 = ⊥ := by
  rw [weylUnitaryInvRealSubmodule_eq_orthogTraceSpan hN]
  change Submodule.span ℝ _ = ⊥
  rw [Submodule.span_eq_bot]
  rintro _ ⟨L, hq, hL, rfl⟩
  match L with
  | [] => change 0 = 3 at hq; omega
  | m :: rest =>
    have := (hL m List.mem_cons_self).1
    change (4 * m + 1) + realTraceDeg rest = 3 at hq; omega

/-- Low-degree ground witness: for all $N > 4$, `weylUnitaryInvRealSubmodule N 4 = ⊥`. -/
theorem weylUnitaryInvRealSubmodule_four_eq_bot {N : ℕ} (hN : 4 < N) :
    weylUnitaryInvRealSubmodule N 4 = ⊥ := by
  rw [weylUnitaryInvRealSubmodule_eq_orthogTraceSpan hN]
  exact orthogTraceSpan_even_eq_bot_of_lt_ten (m := 2) (by decide) (by decide)

/-- **Sharpness at $q = N = 2$**: the $\mathrm{SO}(2)$-invariant Euler $2$-form
`weylUnitaryEulerTwoFormReal` forces `antiOrthogInvSubmodule 2 2 ≠ ⊥`, showing that the
stable-range hypothesis $q < N$ in `antiOrthogInvSubmodule_eq_bot` and
`weylUnitaryInvRealSubmodule_eq_orthogTraceSpan` cannot be weakened to $q \le N$
(`\label{prop:br-oif-sharpness}`). -/
theorem antiOrthogInvSubmodule_two_ne_bot : antiOrthogInvSubmodule 2 2 ≠ ⊥ := by
  intro hbot
  let ω := weylUnitaryEulerTwoFormReal.1
  have hmem : ω ∈ weylUnitaryInvRealSubmodule 2 2 := weylUnitaryEulerTwoFormReal.2
  rw [weylUnitaryInvRealSubmodule_eq_full_sup_anti (by decide), hbot, sup_bot_eq,
    fullOrthogInvSubmodule_eq_orthogTraceSpan le_rfl,
    orthogTraceSpan_even_eq_bot_of_lt_ten (m := 1) (by decide) (by decide),
    Submodule.mem_bot] at hmem
  exact weylUnitaryEulerTwoFormReal_ne_zero (Subtype.ext hmem)

end PaperLib.Algebra.KTheory.BorelRegulator.OrthogonalInvariantForms

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachUniversality.Hadamard
public import PaperLib.Analysis.BanachUniversality.Hoeffding
public import PaperLib.Analysis.BanachUniversality.KahaneCotype

/-!
# Davie's Hadamard Block Partition and Sign Selection

Defines the block dimensions `d m = 12 * 2^m` and `M m = 4 * 2^m`, chooses the `1/3` vs `2/3`
index partition `σIdx m : Fin (M m) → Fin (d m)` and `τIdx m : Fin (2 * M m) → Fin (d m)`, and
constructs random coupling signs `θSign m : Fin (2 * M m) → Bool` with small off-diagonal overlap
bounds via `hoeffding_exists`.
-/

@[expose] public section

open scoped BigOperators

namespace NormedSpace

namespace JohnsonSzankowski

/-- Block dimension `d m = 12 * 2^m`. -/
abbrev d (m : ℕ) : ℕ := 12 * 2 ^ m

/-- One-third block size `M m = 4 * 2^m`. -/
abbrev M (m : ℕ) : ℕ := 4 * 2 ^ m

theorem d_pos (m : ℕ) : 0 < d m := by
  dsimp [d]
  positivity

theorem M_pos (m : ℕ) : 0 < M m := by
  dsimp [M]
  positivity

theorem d_eq_mul_three (m : ℕ) : d m = M m * 3 := by
  dsimp [d, M]
  ring

theorem two_mul_M (m : ℕ) : 2 * M m = M (m + 1) := by
  dsimp [M]
  ring

/-- Equivalence between `Fin (M m) × Fin 3` and `Fin (d m)` used to partition block `m` into
`σ_m` and `τ_m`. -/
def tripleEquiv (m : ℕ) : Fin (M m) × Fin 3 ≃ Fin (d m) :=
  finProdFinEquiv.trans (Fin.castOrderIso (d_eq_mul_three m).symm).toEquiv

/-- Equivalence between `Fin (M m) × Fin 2` and `Fin (2 * M m)`. -/
def pairMEquiv (m : ℕ) : Fin (M m) × Fin 2 ≃ Fin (2 * M m) :=
  finProdFinEquiv.trans (Fin.castOrderIso (mul_comm (M m) 2)).toEquiv

/-- Explicit selection of the two elements in `Fin 3` distinct from `i`. -/
def other3 (i : Fin 3) (b : Fin 2) : Fin 3 :=
  if i = 0 then (if b = 0 then 1 else 2)
  else if i = 1 then (if b = 0 then 0 else 2)
  else (if b = 0 then 0 else 1)

theorem other3_ne (i : Fin 3) (b : Fin 2) : other3 i b ≠ i := by
  revert i b
  decide

theorem other3_inj (i : Fin 3) : Function.Injective (other3 i) := by
  intro b1 b2 h
  revert i b1 b2 h
  decide

theorem sum_fin3_split (i : Fin 3) (f : Fin 3 → ℝ) :
    ∑ k : Fin 3, f k = f i + ∑ b : Fin 2, f (other3 i b) := by
  by_cases hi0 : i = 0
  · subst hi0
    simp [Fin.sum_univ_three, Fin.sum_univ_two, other3]
    ring
  · by_cases hi1 : i = 1
    · subst hi1
      simp [Fin.sum_univ_three, Fin.sum_univ_two, other3]
      ring
    · have hi2 : i = 2 := Fin.ext (by omega)
      subst hi2
      simp [Fin.sum_univ_three, Fin.sum_univ_two, other3]
      ring

/-- Off-diagonal Gram bound for `σIdx m`. -/
noncomputable def bound1 (m : ℕ) : ℝ :=
  Real.sqrt (32 / 9 * (M m : ℝ) * Real.log (2 * (d m : ℝ) ^ 2 + 1))

theorem bound1_nonneg (m : ℕ) : 0 ≤ bound1 m :=
  Real.sqrt_nonneg _

theorem exists_cSeq (m : ℕ) :
    ∃ c : Fin (M m) → Fin 3, ∀ x y : Fin (d m), x ≠ y →
      |∑ a : Fin (M m), hadamardMat m (tripleEquiv m (a, c a)) x *
        hadamardMat m (tripleEquiv m (a, c a)) y| ≤ bound1 m := by
  let R : ℕ := d m * d m
  let eR : Fin (d m) × Fin (d m) ≃ Fin R := finProdFinEquiv
  let f : Fin R → Fin (M m) → Fin 3 → ℝ := fun r a i ↦
    let p := eR.symm r
    hadamardMat m (tripleEquiv m (a, i)) p.1 * hadamardMat m (tripleEquiv m (a, i)) p.2
  let h : Fin R → Fin (M m) → Fin 3 → ℝ := fun r a i ↦
    let p := eR.symm r
    if p.1 = p.2 then 0 else f r a i - (1 / 3 : ℝ) * ∑ j : Fin 3, f r a j
  let C : Fin (M m) → ℝ := fun _ ↦ 4 / 3
  have hC : ∀ a, 0 ≤ C a := fun _ ↦ by norm_num
  have hzero : ∀ r a, ∑ i : Fin 3, h r a i = 0 := fun r a ↦ by
    dsimp [h]
    split_ifs with hp
    · simp
    · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
  have hf_abs : ∀ r a i, |f r a i| ≤ 1 := fun r a i ↦ by
    dsimp [f]
    rw [abs_mul, abs_hadamardMat, abs_hadamardMat, mul_one]
  have hbound : ∀ r a i, |h r a i| ≤ C a := fun r a i ↦ by
    dsimp [h, C]
    split_ifs with hp
    · simp; norm_num
    · have hid : f r a i - (1 / 3 : ℝ) * ∑ j : Fin 3, f r a j =
          (1 / 3 : ℝ) * ∑ j : Fin 3, (f r a i - f r a j) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      rw [hid, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      have hdiff : ∀ j : Fin 3, |f r a i - f r a j| ≤ 2 := fun j ↦
        le_trans (abs_sub _ _) (by linarith [hf_abs r a i, hf_abs r a j])
      have hsum_le : |∑ j : Fin 3, (f r a i - f r a j)| ≤ 4 := by
        rw [Fin.sum_univ_three]
        by_cases hi0 : i = 0
        · subst hi0; rw [sub_self, zero_add]
          linarith [abs_add_le (f r a 0 - f r a 1) (f r a 0 - f r a 2), hdiff 1, hdiff 2]
        · by_cases hi1 : i = 1
          · subst hi1; rw [sub_self, add_zero]
            linarith [abs_add_le (f r a 1 - f r a 0) (f r a 1 - f r a 2), hdiff 0, hdiff 2]
          · have hi2 : i = 2 := Fin.ext (by omega)
            subst hi2; rw [sub_self, add_zero]
            linarith [abs_add_le (f r a 2 - f r a 0) (f r a 2 - f r a 1), hdiff 0, hdiff 1]
      linarith
  obtain ⟨c, hc⟩ := hoeffding_exists (by decide : 0 < Fintype.card (Fin 3)) (M m) R h C hC
    hzero hbound
  refine ⟨c, fun x y hxy ↦ ?_⟩
  let r : Fin R := eR (x, y)
  have hr_symm : eR.symm r = (x, y) := eR.symm_apply_apply (x, y)
  have h_ortho : ∑ a : Fin (M m), ∑ j : Fin 3, f r a j = 0 := by
    have htri : ∑ a : Fin (M m), ∑ j : Fin 3, f r a j =
        ∑ γ : Fin (d m), hadamardMat m γ x * hadamardMat m γ y := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (tripleEquiv m)
        (fun p ↦ f r p.1 p.2) (fun γ ↦ hadamardMat m γ x * hadamardMat m γ y) fun p ↦ ?_
      simp [f, hr_symm]
    rw [htri, hadamardMat_col_ortho m x y]
    simp [hxy]
  have heq : ∑ a : Fin (M m), h r a (c a) =
      ∑ a : Fin (M m), hadamardMat m (tripleEquiv m (a, c a)) x *
        hadamardMat m (tripleEquiv m (a, c a)) y := by
    calc ∑ a : Fin (M m), h r a (c a)
        = ∑ a : Fin (M m), (f r a (c a) - (1 / 3 : ℝ) * ∑ j : Fin 3, f r a j) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          dsimp [h]
          rw [hr_symm]
          simp [hxy]
      _ = (∑ a : Fin (M m), f r a (c a)) -
            (1 / 3 : ℝ) * ∑ a : Fin (M m), ∑ j : Fin 3, f r a j := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = ∑ a : Fin (M m), hadamardMat m (tripleEquiv m (a, c a)) x *
            hadamardMat m (tripleEquiv m (a, c a)) y := by
          rw [h_ortho, mul_zero, sub_zero]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [f, hr_symm]
  have hcr := hc r
  rw [heq] at hcr
  refine le_trans hcr (le_of_eq ?_)
  dsimp [bound1, C, R]
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  ring_nf

/-- Chosen `1/3`-block selector `cSeq m : Fin (M m) → Fin 3`. -/
noncomputable def cSeq (m : ℕ) : Fin (M m) → Fin 3 :=
  Classical.choose (exists_cSeq m)

/-- Injection of the `M m` rows of `σ_m` into `Fin (d m)`. -/
noncomputable def σIdx (m : ℕ) (a : Fin (M m)) : Fin (d m) :=
  tripleEquiv m (a, cSeq m a)

/-- Injection of the `2 * M m` rows of `τ_m` into `Fin (d m)`. -/
noncomputable def τIdx (m : ℕ) (j : Fin (2 * M m)) : Fin (d m) :=
  let p := (pairMEquiv m).symm j
  tripleEquiv m (p.1, other3 (cSeq m p.1) p.2)

/-- Bijection `Fin (2 * M m) ≃ Fin (M (m + 1))` identifying `τ_m` with `σ_{m+1}`. -/
def πIdx (m : ℕ) : Fin (2 * M m) ≃ Fin (M (m + 1)) :=
  (Fin.castOrderIso (two_mul_M m)).toEquiv

theorem σIdx_gram_le (m : ℕ) {x y : Fin (d m)} (hxy : x ≠ y) :
    |∑ a : Fin (M m), hadamardMat m (σIdx m a) x * hadamardMat m (σIdx m a) y| ≤ bound1 m :=
  Classical.choose_spec (exists_cSeq m) x y hxy

theorem σIdx_inj (m : ℕ) : Function.Injective (σIdx m) := fun a1 a2 h ↦ by
  have h1 := (tripleEquiv m).injective h
  exact (Prod.ext_iff.mp h1).1

theorem τIdx_inj (m : ℕ) : Function.Injective (τIdx m) := fun j1 j2 h ↦ by
  have h1 := Prod.ext_iff.mp ((tripleEquiv m).injective h)
  have hfst : ((pairMEquiv m).symm j1).1 = ((pairMEquiv m).symm j2).1 := h1.1
  have hsnd : other3 (cSeq m ((pairMEquiv m).symm j1).1) ((pairMEquiv m).symm j1).2 =
      other3 (cSeq m ((pairMEquiv m).symm j1).1) ((pairMEquiv m).symm j2).2 := by
    simpa [hfst] using h1.2
  have hb := other3_inj _ hsnd
  exact (pairMEquiv m).symm.injective (Prod.ext hfst hb)

theorem σIdx_ne_τIdx (m : ℕ) (a : Fin (M m)) (j : Fin (2 * M m)) : σIdx m a ≠ τIdx m j := by
  intro h
  have h1 := Prod.ext_iff.mp ((tripleEquiv m).injective h)
  rw [← h1.1] at h1
  exact other3_ne (cSeq m a) ((pairMEquiv m).symm j).2 h1.2.symm

theorem sum_split_σ_τ (m : ℕ) (g : Fin (d m) → ℝ) :
    ∑ γ : Fin (d m), g γ =
      (∑ a : Fin (M m), g (σIdx m a)) + (∑ j : Fin (2 * M m), g (τIdx m j)) := by
  rw [← Fintype.sum_equiv (tripleEquiv m)
    (fun p ↦ g (tripleEquiv m p)) g (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ a : Fin (M m),
      ∑ k : Fin 3, g (tripleEquiv m (a, k)) =
        g (σIdx m a) + ∑ b : Fin 2, g (tripleEquiv m (a, other3 (cSeq m a) b)) := fun a ↦
    sum_fin3_split (cSeq m a) (fun k ↦ g (tripleEquiv m (a, k)))
  rw [Finset.sum_congr rfl fun a _ ↦ hsplit a, Finset.sum_add_distrib]
  congr 1
  rw [← Fintype.sum_equiv (pairMEquiv m)
    (fun p ↦ g (tripleEquiv m (p.1, other3 (cSeq m p.1) p.2)))
    (fun j ↦ g (τIdx m j)) (fun p ↦ by simp [τIdx])]
  rw [Fintype.sum_prod_type]

/-- Cross-block coupling bound for `θSign m`. -/
noncomputable def bound2 (m : ℕ) : ℝ :=
  Real.sqrt (2 * ((2 * M m : ℕ) : ℝ) * Real.log (2 * (d m * d (m + 1) : ℕ) + 1))

theorem bound2_nonneg (m : ℕ) : 0 ≤ bound2 m :=
  Real.sqrt_nonneg _

theorem exists_θSign (m : ℕ) :
    ∃ θ : Fin (2 * M m) → Bool, ∀ (x : Fin (d m)) (z : Fin (d (m + 1))),
      |∑ j : Fin (2 * M m), boolSign (θ j) * hadamardMat m (τIdx m j) x *
        hadamardMat (m + 1) (σIdx (m + 1) (πIdx m j)) z| ≤ bound2 m := by
  let R : ℕ := d m * d (m + 1)
  let eR : Fin (d m) × Fin (d (m + 1)) ≃ Fin R := finProdFinEquiv
  let h : Fin R → Fin (2 * M m) → Bool → ℝ := fun r j b ↦
    let p := eR.symm r
    boolSign b * hadamardMat m (τIdx m j) p.1 * hadamardMat (m + 1) (σIdx (m + 1) (πIdx m j)) p.2
  let C : Fin (2 * M m) → ℝ := fun _ ↦ 1
  have hC : ∀ j, 0 ≤ C j := fun _ ↦ zero_le_one
  have hzero : ∀ r j, ∑ b : Bool, h r j b = 0 := fun r j ↦ by
    rw [Fintype.sum_bool]
    simp [h, boolSign_true, boolSign_false]
  have hbound : ∀ r j b, |h r j b| ≤ C j := fun r j b ↦ by
    simp [h, C, abs_mul, abs_boolSign, abs_hadamardMat]
  obtain ⟨θ, hθ⟩ := hoeffding_exists (by decide : 0 < Fintype.card Bool) (2 * M m) R h C hC
    hzero hbound
  refine ⟨θ, fun x z ↦ ?_⟩
  let r : Fin R := eR (x, z)
  have hcr := hθ r
  have hr_symm : eR.symm r = (x, z) := eR.symm_apply_apply (x, z)
  have heq : ∑ j : Fin (2 * M m), h r j (θ j) =
      ∑ j : Fin (2 * M m), boolSign (θ j) * hadamardMat m (τIdx m j) x *
        hadamardMat (m + 1) (σIdx (m + 1) (πIdx m j)) z := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [h, hr_symm]
  rw [heq] at hcr
  refine le_trans hcr (le_of_eq ?_)
  dsimp [bound2, C, R]
  congr 1
  simp

/-- Chosen coupling signs `θSign m : Fin (2 * M m) → Bool`. -/
noncomputable def θSign (m : ℕ) : Fin (2 * M m) → Bool :=
  Classical.choose (exists_θSign m)

theorem θSign_sum_le (m : ℕ) (x : Fin (d m)) (z : Fin (d (m + 1))) :
    |∑ j : Fin (2 * M m), boolSign (θSign m j) * hadamardMat m (τIdx m j) x *
      hadamardMat (m + 1) (σIdx (m + 1) (πIdx m j)) z| ≤ bound2 m :=
  Classical.choose_spec (exists_θSign m) x z

@[simp] theorem d_zero : d 0 = 12 := rfl

@[simp] theorem M_zero : M 0 = 4 := rfl

theorem d_def (m : ℕ) : d m = 12 * 2 ^ m := rfl

theorem M_def (m : ℕ) : M m = 4 * 2 ^ m := rfl

theorem bound1_def (k : ℕ) :
    bound1 k = Real.sqrt (32 / 9 * (M k : ℝ) * Real.log (2 * (d k : ℝ) ^ 2 + 1)) := rfl

theorem bound2_def (m : ℕ) :
    bound2 m = Real.sqrt (2 * ((2 * M m : ℕ) : ℝ) *
      Real.log (2 * ((d m * d (m + 1) : ℕ) : ℝ) + 1)) := rfl

end JohnsonSzankowski

end NormedSpace

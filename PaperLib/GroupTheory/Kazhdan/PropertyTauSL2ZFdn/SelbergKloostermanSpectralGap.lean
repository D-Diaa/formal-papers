module

public import PaperLib.GroupTheory.Kazhdan.PropertyTauSL2ZFdn.CongruenceQuotientsExpansion
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic
public import PaperLib.GroupTheory.Kazhdan.PropertyTauSL2ZFdn.SelbergKloostermanSpectralGapCore1

@[expose] public section

namespace PaperLib.GroupTheory.Kazhdan.PropertyTauSL2ZFdn.SelbergKloostermanSpectralGap

open scoped MatrixGroups BigOperators
open PaperLib.GroupTheory.Kazhdan.PropertyTauSL2ZFdn.CongruenceQuotientsExpansion

/-! ### Section 1: Classical Kloosterman Sums, Twisted Multiplicativity, and Fourth-Moment Bound -/

private lemma dirichletEnergy_affineGenSet_ge_dft2D {N : ℕ} [NeZero N]
    (f : ZMod N × ZMod N → ℂ) :
    (N : ℝ) ^ 2 * dirichletEnergy affineGenSet f ≥
      shearEnergy (fun k => ‖dft2D N f k‖) +
      4 * ∑ k : ZMod N × ZMod N,
        if k ≠ 0 ∧ ¬inSmallBox N k then ‖dft2D N f k‖ ^ 2 else 0 := by
  let s1 : AffineSL2Z := ⟨⟨!![1, 1; 0, 1], by decide⟩, (0, 0)⟩
  let s2 : AffineSL2Z := ⟨⟨!![1, -1; 0, 1], by decide⟩, (0, 0)⟩
  let s3 : AffineSL2Z := ⟨⟨!![1, 0; 1, 1], by decide⟩, (0, 0)⟩
  let s4 : AffineSL2Z := ⟨⟨!![1, 0; -1, 1], by decide⟩, (0, 0)⟩
  let t1 : AffineSL2Z := ⟨1, (1, 0)⟩
  let t2 : AffineSL2Z := ⟨1, (-1, 0)⟩
  let t3 : AffineSL2Z := ⟨1, (0, 1)⟩
  let t4 : AffineSL2Z := ⟨1, (0, -1)⟩
  have hs1_inv_eq : s1⁻¹ = s2 := by
    symm; refine eq_inv_of_mul_eq_one_left (AffineSL2Z.ext ?_ rfl)
    change s2.lin * s1.lin = 1
    decide
  have hs3_inv_eq : s3⁻¹ = s4 := by
    symm; refine eq_inv_of_mul_eq_one_left (AffineSL2Z.ext ?_ rfl)
    change s4.lin * s3.lin = 1
    decide
  have ht1_inv_eq : t1⁻¹ = t2 := by
    symm
    refine eq_inv_of_mul_eq_one_left
      (AffineSL2Z.ext (by change (1 : SL(2, ℤ)) * 1 = 1; simp) ?_)
    apply Prod.ext
    · change -1 + ((1 : SL(2, ℤ)).1 0 0 * 1 + (1 : SL(2, ℤ)).1 0 1 * 0) = 0; simp
    · change 0 + ((1 : SL(2, ℤ)).1 1 0 * 1 + (1 : SL(2, ℤ)).1 1 1 * 0) = 0; simp
  have ht3_inv_eq : t3⁻¹ = t4 := by
    symm
    refine eq_inv_of_mul_eq_one_left
      (AffineSL2Z.ext (by change (1 : SL(2, ℤ)) * 1 = 1; simp) ?_)
    apply Prod.ext
    · change 0 + ((1 : SL(2, ℤ)).1 0 0 * 0 + (1 : SL(2, ℤ)).1 0 1 * 1) = 0; simp
    · change -1 + ((1 : SL(2, ℤ)).1 1 0 * 0 + (1 : SL(2, ℤ)).1 1 1 * 1) = 0; simp
  have hset : affineGenSet = {s1, s2, s3, s4, t1, t2, t3, t4} := by
    change {s1, s1⁻¹, s3, s3⁻¹, t1, t1⁻¹, t3, t3⁻¹} = {s1, s2, s3, s4, t1, t2, t3, t4}
    rw [hs1_inv_eq, hs3_inv_eq, ht1_inv_eq, ht3_inv_eq]
  have hsum : dirichletEnergy affineGenSet f =
      (∑ x, ‖f (s1 • x) - f x‖ ^ 2) + (∑ x, ‖f (s2 • x) - f x‖ ^ 2) +
      (∑ x, ‖f (s3 • x) - f x‖ ^ 2) + (∑ x, ‖f (s4 • x) - f x‖ ^ 2) +
      (∑ x, ‖f (t1 • x) - f x‖ ^ 2) + (∑ x, ‖f (t2 • x) - f x‖ ^ 2) +
      (∑ x, ‖f (t3 • x) - f x‖ ^ 2) + (∑ x, ‖f (t4 • x) - f x‖ ^ 2) := by
    unfold dirichletEnergy
    rw [hset]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hpl : ∀ s : AffineSL2Z,
      (N : ℝ) ^ 2 * ∑ x, ‖f (s • x) - f x‖ ^ 2 =
        ∑ k, ‖dft2D N (fun v => f (s • v)) k - dft2D N f k‖ ^ 2 := by
    intro s
    rw [← plancherel_dft2D (fun v => f (s • v) - f v)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dft2D_sub]
  have hs1_inv : ∀ v : ZMod N × ZMod N, s1⁻¹ • v = (v.1 - v.2, v.2) := by
    intro v; rw [hs1_inv_eq]
    apply Prod.ext
    · change ((1 : ℤ) : ZMod N) * v.1 + ((-1 : ℤ) : ZMod N) * v.2 + ((0 : ℤ) : ZMod N) =
        v.1 - v.2
      push_cast; ring
    · change ((0 : ℤ) : ZMod N) * v.1 + ((1 : ℤ) : ZMod N) * v.2 + ((0 : ℤ) : ZMod N) = v.2
      push_cast; ring
  have hs2_inv : ∀ v : ZMod N × ZMod N, s2⁻¹ • v = (v.1 + v.2, v.2) := by
    intro v; rw [← hs1_inv_eq, inv_inv]
    apply Prod.ext
    · change ((1 : ℤ) : ZMod N) * v.1 + ((1 : ℤ) : ZMod N) * v.2 + ((0 : ℤ) : ZMod N) =
        v.1 + v.2
      push_cast; ring
    · change ((0 : ℤ) : ZMod N) * v.1 + ((1 : ℤ) : ZMod N) * v.2 + ((0 : ℤ) : ZMod N) = v.2
      push_cast; ring
  have hs3_inv : ∀ v : ZMod N × ZMod N, s3⁻¹ • v = (v.1, v.2 - v.1) := by
    intro v; rw [hs3_inv_eq]
    apply Prod.ext
    · change ((1 : ℤ) : ZMod N) * v.1 + ((0 : ℤ) : ZMod N) * v.2 + ((0 : ℤ) : ZMod N) = v.1
      push_cast; ring
    · change ((-1 : ℤ) : ZMod N) * v.1 + ((1 : ℤ) : ZMod N) * v.2 + ((0 : ℤ) : ZMod N) =
        v.2 - v.1
      push_cast; ring
  have hs4_inv : ∀ v : ZMod N × ZMod N, s4⁻¹ • v = (v.1, v.2 + v.1) := by
    intro v; rw [← hs3_inv_eq, inv_inv]
    apply Prod.ext
    · change ((1 : ℤ) : ZMod N) * v.1 + ((0 : ℤ) : ZMod N) * v.2 + ((0 : ℤ) : ZMod N) = v.1
      push_cast; ring
    · change ((1 : ℤ) : ZMod N) * v.1 + ((1 : ℤ) : ZMod N) * v.2 + ((0 : ℤ) : ZMod N) =
        v.2 + v.1
      push_cast; ring
  have ht1_inv : ∀ v : ZMod N × ZMod N, t1⁻¹ • v = (v.1 - 1, v.2) := by
    intro v; rw [ht1_inv_eq]
    apply Prod.ext
    · change (((1 : SL(2, ℤ)).1 0 0 : ℤ) : ZMod N) * v.1 +
        (((1 : SL(2, ℤ)).1 0 1 : ℤ) : ZMod N) * v.2 + ((-1 : ℤ) : ZMod N) = v.1 - 1
      simp; ring
    · change (((1 : SL(2, ℤ)).1 1 0 : ℤ) : ZMod N) * v.1 +
        (((1 : SL(2, ℤ)).1 1 1 : ℤ) : ZMod N) * v.2 + ((0 : ℤ) : ZMod N) = v.2
      simp
  have ht2_inv : ∀ v : ZMod N × ZMod N, t2⁻¹ • v = (v.1 + 1, v.2) := by
    intro v; rw [← ht1_inv_eq, inv_inv]
    apply Prod.ext
    · change (((1 : SL(2, ℤ)).1 0 0 : ℤ) : ZMod N) * v.1 +
        (((1 : SL(2, ℤ)).1 0 1 : ℤ) : ZMod N) * v.2 + ((1 : ℤ) : ZMod N) = v.1 + 1
      simp
    · change (((1 : SL(2, ℤ)).1 1 0 : ℤ) : ZMod N) * v.1 +
        (((1 : SL(2, ℤ)).1 1 1 : ℤ) : ZMod N) * v.2 + ((0 : ℤ) : ZMod N) = v.2
      simp
  have ht3_inv : ∀ v : ZMod N × ZMod N, t3⁻¹ • v = (v.1, v.2 - 1) := by
    intro v; rw [ht3_inv_eq]
    apply Prod.ext
    · change (((1 : SL(2, ℤ)).1 0 0 : ℤ) : ZMod N) * v.1 +
        (((1 : SL(2, ℤ)).1 0 1 : ℤ) : ZMod N) * v.2 + ((0 : ℤ) : ZMod N) = v.1
      simp
    · change (((1 : SL(2, ℤ)).1 1 0 : ℤ) : ZMod N) * v.1 +
        (((1 : SL(2, ℤ)).1 1 1 : ℤ) : ZMod N) * v.2 + ((-1 : ℤ) : ZMod N) = v.2 - 1
      simp; ring
  have ht4_inv : ∀ v : ZMod N × ZMod N, t4⁻¹ • v = (v.1, v.2 + 1) := by
    intro v; rw [← ht3_inv_eq, inv_inv]
    apply Prod.ext
    · change (((1 : SL(2, ℤ)).1 0 0 : ℤ) : ZMod N) * v.1 +
        (((1 : SL(2, ℤ)).1 0 1 : ℤ) : ZMod N) * v.2 + ((0 : ℤ) : ZMod N) = v.1
      simp
    · change (((1 : SL(2, ℤ)).1 1 0 : ℤ) : ZMod N) * v.1 +
        (((1 : SL(2, ℤ)).1 1 1 : ℤ) : ZMod N) * v.2 + ((1 : ℤ) : ZMod N) = v.2 + 1
      simp
  have hs1 : ∀ k, dft2D N (fun v => f (s1 • v)) k = dft2D N f (k.1, k.2 - k.1) := by
    intro k; rw [dft2D_smul_eq]; unfold dft2D
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hs1_inv]; congr 2; ring
  have hs2 : ∀ k, dft2D N (fun v => f (s2 • v)) k = dft2D N f (k.1, k.2 + k.1) := by
    intro k; rw [dft2D_smul_eq]; unfold dft2D
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hs2_inv]; congr 2; ring
  have hs3 : ∀ k, dft2D N (fun v => f (s3 • v)) k = dft2D N f (k.1 - k.2, k.2) := by
    intro k; rw [dft2D_smul_eq]; unfold dft2D
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hs3_inv]; congr 2; ring
  have hs4 : ∀ k, dft2D N (fun v => f (s4 • v)) k = dft2D N f (k.1 + k.2, k.2) := by
    intro k; rw [dft2D_smul_eq]; unfold dft2D
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hs4_inv]; congr 2; ring
  have ht1 : ∀ k, dft2D N (fun v => f (t1 • v)) k = addCharExp N k.1 * dft2D N f k := by
    intro k; rw [dft2D_smul_eq]; unfold dft2D; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ht1_inv]
    have : -(k.1 * (v.1 - 1) + k.2 * v.2) = -(k.1 * v.1 + k.2 * v.2) + k.1 := by ring
    rw [this, addCharExp_add]; ring
  have ht2 : ∀ k, dft2D N (fun v => f (t2 • v)) k = addCharExp N (-k.1) * dft2D N f k := by
    intro k; rw [dft2D_smul_eq]; unfold dft2D; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ht2_inv]
    have : -(k.1 * (v.1 + 1) + k.2 * v.2) = -(k.1 * v.1 + k.2 * v.2) + (-k.1) := by ring
    rw [this, addCharExp_add]; ring
  have ht3 : ∀ k, dft2D N (fun v => f (t3 • v)) k = addCharExp N k.2 * dft2D N f k := by
    intro k; rw [dft2D_smul_eq]; unfold dft2D; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ht3_inv]
    have : -(k.1 * v.1 + k.2 * (v.2 - 1)) = -(k.1 * v.1 + k.2 * v.2) + k.2 := by ring
    rw [this, addCharExp_add]; ring
  have ht4 : ∀ k, dft2D N (fun v => f (t4 • v)) k = addCharExp N (-k.2) * dft2D N f k := by
    intro k; rw [dft2D_smul_eq]; unfold dft2D; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ht4_inv]
    have : -(k.1 * v.1 + k.2 * (v.2 + 1)) = -(k.1 * v.1 + k.2 * v.2) + (-k.2) := by ring
    rw [this, addCharExp_add]; ring
  have hnorm_sq : ∀ a b : ℂ, (‖a‖ - ‖b‖) ^ 2 ≤ ‖a - b‖ ^ 2 := by
    intro a b
    have h1 : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
    have h2 : |‖a‖ - ‖b‖| ^ 2 ≤ ‖a - b‖ ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg (‖a‖ - ‖b‖)]) h1
    rwa [sq_abs] at h2
  have hshear : shearEnergy (fun k => ‖dft2D N f k‖) ≤
      (N : ℝ) ^ 2 * ((∑ x, ‖f (s1 • x) - f x‖ ^ 2) + (∑ x, ‖f (s2 • x) - f x‖ ^ 2) +
        (∑ x, ‖f (s3 • x) - f x‖ ^ 2) + (∑ x, ‖f (s4 • x) - f x‖ ^ 2)) := by
    simp only [mul_add, hpl, hs1, hs2, hs3, hs4]
    unfold shearEnergy
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    linarith [hnorm_sq (dft2D N f (k.1, k.2 + k.1)) (dft2D N f k),
      hnorm_sq (dft2D N f (k.1, k.2 - k.1)) (dft2D N f k),
      hnorm_sq (dft2D N f (k.1 + k.2, k.2)) (dft2D N f k),
      hnorm_sq (dft2D N f (k.1 - k.2, k.2)) (dft2D N f k)]
  have htrans : 4 * (∑ k : ZMod N × ZMod N,
        if k ≠ 0 ∧ ¬inSmallBox N k then ‖dft2D N f k‖ ^ 2 else 0) ≤
      (N : ℝ) ^ 2 * ((∑ x, ‖f (t1 • x) - f x‖ ^ 2) + (∑ x, ‖f (t2 • x) - f x‖ ^ 2) +
        (∑ x, ‖f (t3 • x) - f x‖ ^ 2) + (∑ x, ‖f (t4 • x) - f x‖ ^ 2)) := by
    simp only [mul_add, hpl, ht1, ht2, ht3, ht4]
    rw [Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have hrew : ∀ (z : ℂ), ‖z * dft2D N f k - dft2D N f k‖ ^ 2 =
        ‖z - 1‖ ^ 2 * ‖dft2D N f k‖ ^ 2 := by
      intro z
      rw [show z * dft2D N f k - dft2D N f k = (z - 1) * dft2D N f k by ring, norm_mul, mul_pow]
    rw [hrew, hrew, hrew, hrew, norm_addCharExp_neg_sub_one, norm_addCharExp_neg_sub_one]
    split_ifs with hk
    · have hnot : (N : ℤ) ≤ 4 * |balancedRep N k.1| ∨ (N : ℤ) ≤ 4 * |balancedRep N k.2| := by
        rcases hk with ⟨hk0, hnb⟩
        unfold inSmallBox at hnb
        push Not at hnb
        by_cases h1 : 4 * |balancedRep N k.1| < (N : ℤ)
        · right; exact hnb hk0 h1
        · left; omega
      rcases hnot with h1 | h2
      · have hb := norm_addCharExp_sub_one_sq_ge_two k.1 h1
        nlinarith [sq_nonneg ‖dft2D N f k‖, sq_nonneg ‖addCharExp N k.2 - 1‖]
      · have hb := norm_addCharExp_sub_one_sq_ge_two k.2 h2
        nlinarith [sq_nonneg ‖dft2D N f k‖, sq_nonneg ‖addCharExp N k.1 - 1‖]
    · simp only [mul_zero]
      positivity
  rw [hsum]
  linarith


private lemma balancedRep_coe_zmod {N : ℕ} [NeZero N] (x : ZMod N) :
    (balancedRep N x : ZMod N) = x := by
  unfold balancedRep
  split_ifs <;> simp

private lemma balancedRep_eq_zero_iff {N : ℕ} [NeZero N] (x : ZMod N) :
    balancedRep N x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hx := balancedRep_coe_zmod x
    rw [h, Int.cast_zero] at hx
    exact hx.symm
  · rintro rfl
    simp [balancedRep]

private lemma balancedRep_intCast {N : ℕ} (z : ℤ) (hz : 2 * |z| < (N : ℤ)) :
    balancedRep N (z : ZMod N) = z := by
  unfold balancedRep
  by_cases h0 : 0 ≤ z
  · lift z to ℕ using h0
    have hlt : z < N := by
      have : 2 * (z : ℤ) < (N : ℤ) := by simpa using hz
      omega
    have hval : ((z : ℤ) : ZMod N).val = z := by
      rw [Int.cast_natCast, ZMod.val_natCast_of_lt hlt]
    rw [hval]
    have hle : 2 * z ≤ N := by
      have : 2 * (z : ℤ) < (N : ℤ) := by simpa using hz
      omega
    simp [hle]
  · push Not at h0
    have hm_pos : 0 < -z := by omega
    lift (-z) to ℕ using (le_of_lt hm_pos) with m hm
    have hz_eq : z = -(m : ℤ) := by omega
    have h2m : 2 * m < N := by
      have : 2 * |-z| < (N : ℤ) := by simpa [abs_neg] using hz
      rw [← hm] at this
      have : 2 * (m : ℤ) < (N : ℤ) := by simpa using this
      omega
    have hm_pos' : 0 < m := by omega
    have hsub_lt : N - m < N := by omega
    have hcast : (z : ZMod N) = ((N - m : ℕ) : ZMod N) := by
      rw [hz_eq, Int.cast_neg, Int.cast_natCast, Nat.cast_sub (by omega), ZMod.natCast_self,
        zero_sub]
    have hval : (z : ZMod N).val = N - m := by
      rw [hcast, ZMod.val_natCast_of_lt hsub_lt]
    rw [hval]
    have hgt : ¬ (2 * (N - m) ≤ N) := by omega
    simp only [hgt, ↓reduceIte]
    omega

private def quadChild1 {N : ℕ} (k : ZMod N × ZMod N) : ZMod N × ZMod N :=
  if 0 < balancedRep N k.1 * balancedRep N k.2 then (k.1, k.2 + k.1) else (k.1, k.2 - k.1)

private def quadChild2 {N : ℕ} (k : ZMod N × ZMod N) : ZMod N × ZMod N :=
  if 0 < balancedRep N k.1 * balancedRep N k.2 then (k.1 + k.2, k.2) else (k.1 - k.2, k.2)

private lemma quadChild1_props {N : ℕ} [NeZero N] {k : ZMod N × ZMod N}
    (hk : inSmallBox N k) (h1 : k.1 ≠ 0) (h2 : k.2 ≠ 0) :
    |balancedRep N (quadChild1 k).1| < |balancedRep N (quadChild1 k).2| ∧
    (quadChild1 k).1 ≠ 0 ∧ (quadChild1 k).2 ≠ 0 ∧
    (0 < balancedRep N k.1 * balancedRep N k.2 ↔
      0 < balancedRep N (quadChild1 k).1 * balancedRep N (quadChild1 k).2) := by
  unfold quadChild1
  set α := balancedRep N k.1
  set β := balancedRep N k.2
  have hα : α ≠ 0 := by rwa [ne_eq, balancedRep_eq_zero_iff]
  have hβ : β ≠ 0 := by rwa [ne_eq, balancedRep_eq_zero_iff]
  have hαb : 4 * |α| < (N : ℤ) := hk.2.1
  have hβb : 4 * |β| < (N : ℤ) := hk.2.2
  have hαc : (α : ZMod N) = k.1 := balancedRep_coe_zmod k.1
  have hβc : (β : ZMod N) = k.2 := balancedRep_coe_zmod k.2
  by_cases hs : 0 < α * β
  · simp only [hs, ↓reduceIte]
    have hsum : 2 * |β + α| < (N : ℤ) := by
      have := abs_add_le β α
      omega
    have hrep : balancedRep N (k.2 + k.1) = β + α := by
      rw [← hβc, ← hαc, ← Int.cast_add]
      exact balancedRep_intCast (β + α) hsum
    rw [hrep]
    have habs : |α| < |β + α| := by
      rcases lt_or_gt_of_ne hα with hαn | hαp
      · have hβn : β < 0 := by nlinarith
        rw [abs_of_neg hαn, abs_of_neg (by omega)]
        omega
      · have hβp : 0 < β := by nlinarith
        rw [abs_of_pos hαp, abs_of_pos (by omega)]
        omega
    refine ⟨habs, h1, ?_, ?_⟩
    · intro h0
      have := (balancedRep_eq_zero_iff (k.2 + k.1)).mpr h0
      rw [hrep] at this
      rw [this, abs_zero] at habs
      have := abs_nonneg α
      omega
    · exact ⟨fun _ => show 0 < α * (β + α) by nlinarith [sq_nonneg α], fun _ => trivial⟩
  · simp only [hs, ↓reduceIte]
    have hαβ_neg : α * β < 0 := lt_of_le_of_ne (not_lt.mp hs) (mul_ne_zero hα hβ)
    have hdiff : 2 * |β - α| < (N : ℤ) := by
      have := abs_sub β α
      omega
    have hrep : balancedRep N (k.2 - k.1) = β - α := by
      rw [← hβc, ← hαc, ← Int.cast_sub]
      exact balancedRep_intCast (β - α) hdiff
    rw [hrep]
    have habs : |α| < |β - α| := by
      rcases lt_or_gt_of_ne hα with hαn | hαp
      · have hβp : 0 < β := by nlinarith
        rw [abs_of_neg hαn, abs_of_pos (by omega)]
        omega
      · have hβn : β < 0 := by nlinarith
        rw [abs_of_pos hαp, abs_of_neg (by omega)]
        omega
    refine ⟨habs, h1, ?_, ?_⟩
    · intro h0
      have := (balancedRep_eq_zero_iff (k.2 - k.1)).mpr h0
      rw [hrep] at this
      rw [this, abs_zero] at habs
      have := abs_nonneg α
      omega
    · exact ⟨False.elim, fun h => by
        change 0 < α * (β - α) at h
        nlinarith [sq_nonneg α]⟩

private lemma quadChild2_props {N : ℕ} [NeZero N] {k : ZMod N × ZMod N}
    (hk : inSmallBox N k) (h1 : k.1 ≠ 0) (h2 : k.2 ≠ 0) :
    |balancedRep N (quadChild2 k).2| < |balancedRep N (quadChild2 k).1| ∧
    (quadChild2 k).1 ≠ 0 ∧ (quadChild2 k).2 ≠ 0 ∧
    (0 < balancedRep N k.1 * balancedRep N k.2 ↔
      0 < balancedRep N (quadChild2 k).1 * balancedRep N (quadChild2 k).2) := by
  unfold quadChild2
  set α := balancedRep N k.1
  set β := balancedRep N k.2
  have hα : α ≠ 0 := by rwa [ne_eq, balancedRep_eq_zero_iff]
  have hβ : β ≠ 0 := by rwa [ne_eq, balancedRep_eq_zero_iff]
  have hαb : 4 * |α| < (N : ℤ) := hk.2.1
  have hβb : 4 * |β| < (N : ℤ) := hk.2.2
  have hαc : (α : ZMod N) = k.1 := balancedRep_coe_zmod k.1
  have hβc : (β : ZMod N) = k.2 := balancedRep_coe_zmod k.2
  by_cases hs : 0 < α * β
  · simp only [hs, ↓reduceIte]
    have hsum : 2 * |α + β| < (N : ℤ) := by
      have := abs_add_le α β
      omega
    have hrep : balancedRep N (k.1 + k.2) = α + β := by
      rw [← hαc, ← hβc, ← Int.cast_add]
      exact balancedRep_intCast (α + β) hsum
    rw [hrep]
    have habs : |β| < |α + β| := by
      rcases lt_or_gt_of_ne hβ with hβn | hβp
      · have hαn : α < 0 := by nlinarith
        rw [abs_of_neg hβn, abs_of_neg (by omega)]
        omega
      · have hαp : 0 < α := by nlinarith
        rw [abs_of_pos hβp, abs_of_pos (by omega)]
        omega
    refine ⟨habs, ?_, h2, ?_⟩
    · intro h0
      have := (balancedRep_eq_zero_iff (k.1 + k.2)).mpr h0
      rw [hrep] at this
      rw [this, abs_zero] at habs
      have := abs_nonneg β
      omega
    · exact ⟨fun _ => show 0 < (α + β) * β by nlinarith [sq_nonneg β], fun _ => trivial⟩
  · simp only [hs, ↓reduceIte]
    have hαβ_neg : α * β < 0 := lt_of_le_of_ne (not_lt.mp hs) (mul_ne_zero hα hβ)
    have hdiff : 2 * |α - β| < (N : ℤ) := by
      have := abs_sub α β
      omega
    have hrep : balancedRep N (k.1 - k.2) = α - β := by
      rw [← hαc, ← hβc, ← Int.cast_sub]
      exact balancedRep_intCast (α - β) hdiff
    rw [hrep]
    have habs : |β| < |α - β| := by
      rcases lt_or_gt_of_ne hβ with hβn | hβp
      · have hαp : 0 < α := by nlinarith
        rw [abs_of_neg hβn, abs_of_pos (by omega)]
        omega
      · have hαn : α < 0 := by nlinarith
        rw [abs_of_pos hβp, abs_of_neg (by omega)]
        omega
    refine ⟨habs, ?_, h2, ?_⟩
    · intro h0
      have := (balancedRep_eq_zero_iff (k.1 - k.2)).mpr h0
      rw [hrep] at this
      rw [this, abs_zero] at habs
      have := abs_nonneg β
      omega
    · exact ⟨False.elim, fun h => by
        change 0 < (α - β) * β at h
        nlinarith [sq_nonneg β]⟩

private lemma smallBox_l2_le_outer_add_shearEnergy {N : ℕ} [NeZero N]
    (g : ZMod N × ZMod N → ℝ) (hg0 : g 0 = 0) :
    (∑ k : ZMod N × ZMod N, g k ^ 2) ≤
      16 * (∑ k : ZMod N × ZMod N, if k ≠ 0 ∧ ¬inSmallBox N k then g k ^ 2 else 0) +
      32 * shearEnergy g := by
  classical
  let B_out : Finset (ZMod N × ZMod N) :=
    Finset.univ.filter fun k => k ≠ 0 ∧ ¬inSmallBox N k
  let B_quad : Finset (ZMod N × ZMod N) :=
    Finset.univ.filter fun k => inSmallBox N k ∧ k.1 ≠ 0 ∧ k.2 ≠ 0
  let B_x : Finset (ZMod N × ZMod N) :=
    Finset.univ.filter fun k => inSmallBox N k ∧ k.2 = 0
  let B_y : Finset (ZMod N × ZMod N) :=
    Finset.univ.filter fun k => inSmallBox N k ∧ k.1 = 0
  let S_out : ℝ := ∑ k ∈ B_out, g k ^ 2
  let S_quad : ℝ := ∑ k ∈ B_quad, g k ^ 2
  let S_x : ℝ := ∑ k ∈ B_x, g k ^ 2
  let S_y : ℝ := ∑ k ∈ B_y, g k ^ 2
  have hS_out_eq : (∑ k : ZMod N × ZMod N, if k ≠ 0 ∧ ¬inSmallBox N k then g k ^ 2 else 0) =
      S_out := by
    simp only [S_out, B_out, Finset.sum_filter]
  -- Step 1: Partition the total L² sum into S_out + S_quad + S_x + S_y
  have h_split : (∑ k : ZMod N × ZMod N, g k ^ 2) = S_out + S_quad + S_x + S_y := by
    simp only [S_out, S_quad, S_x, S_y, B_out, B_quad, B_x, B_y, Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk0 : k = 0
    · subst hk0
      simp [hg0, inSmallBox]
    · by_cases hbox : inSmallBox N k
      · have h1 : ¬(k ≠ 0 ∧ ¬inSmallBox N k) := fun h => h.2 hbox
        rw [ite_eq_right h1]
        by_cases hk1 : k.1 = 0
        · have hk2 : k.2 ≠ 0 := fun h2 => hk0 (Prod.ext hk1 h2)
          rw [ite_eq_right (fun h => h.2.1 hk1), ite_eq_right (fun h => hk2 h.2),
              ite_eq_left ⟨hbox, hk1⟩]
          ring
        · by_cases hk2 : k.2 = 0
          · rw [ite_eq_right (fun h => h.2.2 hk2), ite_eq_left ⟨hbox, hk2⟩,
              ite_eq_right (fun h => hk1 h.2)]
            ring
          · rw [ite_eq_left ⟨hbox, hk1, hk2⟩, ite_eq_right (fun h => hk2 h.2),
              ite_eq_right (fun h => hk1 h.2)]
            ring
      · rw [ite_eq_left ⟨hk0, hbox⟩, ite_eq_right (fun h => hbox h.1),
          ite_eq_right (fun h => hbox h.1),
          ite_eq_right (fun h => hbox h.1)]
        ring
  -- Step 2: Quadrant bound S_quad ≤ 3 * S_out + 6 * shearEnergy g
  have h_quad : S_quad ≤ 3 * S_out + 6 * shearEnergy g := by
    have h_pt : S_quad ≤ (3 / 4 : ℝ) *
        ((∑ k ∈ B_quad, g (quadChild1 k) ^ 2) + (∑ k ∈ B_quad, g (quadChild2 k) ^ 2)) +
        (3 / 2 : ℝ) * ∑ k ∈ B_quad,
          ((g (quadChild1 k) - g k) ^ 2 + (g (quadChild2 k) - g k) ^ 2) := by
      simp only [S_quad]
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      nlinarith [sq_nonneg ((3 / 2 : ℝ) * g (quadChild1 k) - g k),
        sq_nonneg ((3 / 2 : ℝ) * g (quadChild2 k) - g k)]
    have hinj1 : Set.InjOn (quadChild1 (N := N)) (B_quad : Set (ZMod N × ZMod N)) := by
      intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe, B_quad, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      have hp₁ := quadChild1_props hk₁.1 hk₁.2.1 hk₁.2.2
      have hp₂ := quadChild1_props hk₂.1 hk₂.2.1 hk₂.2.2
      have hsign : (0 < balancedRep N k₁.1 * balancedRep N k₁.2) ↔
          (0 < balancedRep N k₂.1 * balancedRep N k₂.2) := by
        rw [hp₁.2.2.2, heq, ← hp₂.2.2.2]
      unfold quadChild1 at heq
      by_cases hs : 0 < balancedRep N k₁.1 * balancedRep N k₁.2
      · have hs₂ : 0 < balancedRep N k₂.1 * balancedRep N k₂.2 := hsign.mp hs
        simp only [hs, hs₂, ↓reduceIte, Prod.mk.injEq] at heq
        ext
        · exact heq.1
        · rw [heq.1] at heq; exact add_right_cancel heq.2
      · have hs₂ : ¬(0 < balancedRep N k₂.1 * balancedRep N k₂.2) := mt hsign.mpr hs
        simp only [hs, hs₂, ↓reduceIte, Prod.mk.injEq] at heq
        ext
        · exact heq.1
        · rw [heq.1] at heq; exact sub_left_inj.mp heq.2
    have hinj2 : Set.InjOn (quadChild2 (N := N)) (B_quad : Set (ZMod N × ZMod N)) := by
      intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe, B_quad, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      have hp₁ := quadChild2_props hk₁.1 hk₁.2.1 hk₁.2.2
      have hp₂ := quadChild2_props hk₂.1 hk₂.2.1 hk₂.2.2
      have hsign : (0 < balancedRep N k₁.1 * balancedRep N k₁.2) ↔
          (0 < balancedRep N k₂.1 * balancedRep N k₂.2) := by
        rw [hp₁.2.2.2, heq, ← hp₂.2.2.2]
      unfold quadChild2 at heq
      by_cases hs : 0 < balancedRep N k₁.1 * balancedRep N k₁.2
      · have hs₂ : 0 < balancedRep N k₂.1 * balancedRep N k₂.2 := hsign.mp hs
        simp only [hs, hs₂, ↓reduceIte, Prod.mk.injEq] at heq
        ext
        · rw [heq.2] at heq; exact add_right_cancel heq.1
        · exact heq.2
      · have hs₂ : ¬(0 < balancedRep N k₂.1 * balancedRep N k₂.2) := mt hsign.mpr hs
        simp only [hs, hs₂, ↓reduceIte, Prod.mk.injEq] at heq
        ext
        · rw [heq.2] at heq; exact sub_left_inj.mp heq.1
        · exact heq.2
    have hdisj : Disjoint (B_quad.image (quadChild1 (N := N)))
        (B_quad.image (quadChild2 (N := N))) := by
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rcases Finset.mem_image.mp hw₁ with ⟨k₁, hk₁, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨k₂, hk₂, heq⟩
      simp only [B_quad, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      have hp₁ := (quadChild1_props hk₁.1 hk₁.2.1 hk₁.2.2).1
      have hp₂ := (quadChild2_props hk₂.1 hk₂.2.1 hk₂.2.2).1
      rw [heq] at hp₂
      omega
    have hsub : B_quad.image (quadChild1 (N := N)) ∪ B_quad.image (quadChild2 (N := N)) ⊆
        B_quad ∪ B_out := by
      intro w hw
      simp only [Finset.mem_union, Finset.mem_image] at hw
      have hne : w.1 ≠ 0 ∧ w.2 ≠ 0 := by
        rcases hw with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
        · simp only [B_quad, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have hp := quadChild1_props hk.1 hk.2.1 hk.2.2
          exact ⟨hp.2.1, hp.2.2.1⟩
        · simp only [B_quad, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have hp := quadChild2_props hk.1 hk.2.1 hk.2.2
          exact ⟨hp.2.1, hp.2.2.1⟩
      have hw0 : w ≠ 0 := fun h => hne.1 (congrArg Prod.fst h)
      simp only [Finset.mem_union, B_quad, B_out, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hbox : inSmallBox N w
      · exact Or.inl ⟨hbox, hne.1, hne.2⟩
      · exact Or.inr ⟨hw0, hbox⟩
    have h_children_sum : (∑ k ∈ B_quad, g (quadChild1 k) ^ 2) +
        (∑ k ∈ B_quad, g (quadChild2 k) ^ 2) ≤ S_quad + S_out := by
      rw [← Finset.sum_image (f := fun w => g w ^ 2) hinj1,
          ← Finset.sum_image (f := fun w => g w ^ 2) hinj2,
          ← Finset.sum_union hdisj]
      have hdisj_qo : Disjoint B_quad B_out := by
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        simp only [B_quad, B_out, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
        exact hw₂.2 hw₁.1
      rw [show S_quad + S_out = ∑ w ∈ B_quad ∪ B_out, g w ^ 2 from
        (Finset.sum_union hdisj_qo).symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    have h_quad_energy : (∑ k ∈ B_quad,
        ((g (quadChild1 k) - g k) ^ 2 + (g (quadChild2 k) - g k) ^ 2)) ≤ shearEnergy g := by
      unfold shearEnergy
      calc ∑ k ∈ B_quad, ((g (quadChild1 k) - g k) ^ 2 + (g (quadChild2 k) - g k) ^ 2)
          ≤ ∑ k ∈ B_quad, ((g (k.1, k.2 + k.1) - g k) ^ 2 + (g (k.1, k.2 - k.1) - g k) ^ 2 +
              (g (k.1 + k.2, k.2) - g k) ^ 2 + (g (k.1 - k.2, k.2) - g k) ^ 2) := by
            refine Finset.sum_le_sum fun k _ => ?_
            unfold quadChild1 quadChild2
            split_ifs <;> nlinarith [sq_nonneg (g (k.1, k.2 + k.1) - g k),
              sq_nonneg (g (k.1, k.2 - k.1) - g k),
              sq_nonneg (g (k.1 + k.2, k.2) - g k),
              sq_nonneg (g (k.1 - k.2, k.2) - g k)]
        _ ≤ ∑ k : ZMod N × ZMod N,
              ((g (k.1, k.2 + k.1) - g k) ^ 2 + (g (k.1, k.2 - k.1) - g k) ^ 2 +
              (g (k.1 + k.2, k.2) - g k) ^ 2 + (g (k.1 - k.2, k.2) - g k) ^ 2) :=
            Finset.sum_le_univ_sum_of_nonneg fun k => by positivity
    linarith
  -- Step 3: Axes bound S_x + S_y ≤ 4 * S_quad + 2 * shearEnergy g
  have h_axes : S_x + S_y ≤ 4 * S_quad + 2 * shearEnergy g := by
    have h_x : S_x ≤ 2 * S_quad + 2 * ∑ k ∈ B_x, (g (k.1, k.2 + k.1) - g k) ^ 2 := by
      have h_pt : S_x ≤ 2 * (∑ k ∈ B_x, g (k.1, k.2 + k.1) ^ 2) +
          2 * (∑ k ∈ B_x, (g (k.1, k.2 + k.1) - g k) ^ 2) := by
        simp only [S_x]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        nlinarith [sq_nonneg (2 * g (k.1, k.2 + k.1) - g k)]
      have h_img : (∑ k ∈ B_x, g (k.1, k.2 + k.1) ^ 2) ≤ S_quad := by
        have hinj : Set.InjOn (fun k : ZMod N × ZMod N => (k.1, k.2 + k.1))
            (B_x : Set (ZMod N × ZMod N)) := by
          intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_coe, B_x, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext heq.1 (hk₁.2.trans hk₂.2.symm)
        have hsub : B_x.image (fun k : ZMod N × ZMod N => (k.1, k.2 + k.1)) ⊆ B_quad := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨k, hk, rfl⟩
          simp only [B_x, B_quad, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          have hk1 : k.1 ≠ 0 := by
            intro h0; exact hk.1.1 (Prod.ext h0 hk.2)
          rw [hk.2, zero_add]
          exact ⟨⟨fun h => hk1 (congrArg Prod.fst h), hk.1.2.1, hk.1.2.1⟩, hk1, hk1⟩
        rw [← Finset.sum_image (f := fun w => g w ^ 2) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      linarith
    have h_y : S_y ≤ 2 * S_quad + 2 * ∑ k ∈ B_y, (g (k.1 + k.2, k.2) - g k) ^ 2 := by
      have h_pt : S_y ≤ 2 * (∑ k ∈ B_y, g (k.1 + k.2, k.2) ^ 2) +
          2 * (∑ k ∈ B_y, (g (k.1 + k.2, k.2) - g k) ^ 2) := by
        simp only [S_y]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        nlinarith [sq_nonneg (2 * g (k.1 + k.2, k.2) - g k)]
      have h_img : (∑ k ∈ B_y, g (k.1 + k.2, k.2) ^ 2) ≤ S_quad := by
        have hinj : Set.InjOn (fun k : ZMod N × ZMod N => (k.1 + k.2, k.2))
            (B_y : Set (ZMod N × ZMod N)) := by
          intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_coe, B_y, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext (hk₁.2.trans hk₂.2.symm) heq.2
        have hsub : B_y.image (fun k : ZMod N × ZMod N => (k.1 + k.2, k.2)) ⊆ B_quad := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨k, hk, rfl⟩
          simp only [B_y, B_quad, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          have hk2 : k.2 ≠ 0 := by
            intro h0; exact hk.1.1 (Prod.ext hk.2 h0)
          rw [hk.2, zero_add]
          exact ⟨⟨fun h => hk2 (congrArg Prod.fst h), hk.1.2.2, hk.1.2.2⟩, hk2, hk2⟩
        rw [← Finset.sum_image (f := fun w => g w ^ 2) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      linarith
    have h_axes_energy : (∑ k ∈ B_x, (g (k.1, k.2 + k.1) - g k) ^ 2) +
        (∑ k ∈ B_y, (g (k.1 + k.2, k.2) - g k) ^ 2) ≤ shearEnergy g := by
      unfold shearEnergy
      have hdisj_xy : Disjoint B_x B_y := by
        rw [Finset.disjoint_left]
        intro k hkx hky
        simp only [B_x, B_y, Finset.mem_filter, Finset.mem_univ, true_and] at hkx hky
        exact hkx.1.1 (Prod.ext hky.2 hkx.2)
      calc (∑ k ∈ B_x, (g (k.1, k.2 + k.1) - g k) ^ 2) +
            (∑ k ∈ B_y, (g (k.1 + k.2, k.2) - g k) ^ 2)
          ≤ (∑ k ∈ B_x, ((g (k.1, k.2 + k.1) - g k) ^ 2 + (g (k.1, k.2 - k.1) - g k) ^ 2 +
              (g (k.1 + k.2, k.2) - g k) ^ 2 + (g (k.1 - k.2, k.2) - g k) ^ 2)) +
            (∑ k ∈ B_y, ((g (k.1, k.2 + k.1) - g k) ^ 2 + (g (k.1, k.2 - k.1) - g k) ^ 2 +
              (g (k.1 + k.2, k.2) - g k) ^ 2 + (g (k.1 - k.2, k.2) - g k) ^ 2)) := by
            gcongr
            · linarith [sq_nonneg (g (k.1, k.2 - k.1) - g k),
                sq_nonneg (g (k.1 + k.2, k.2) - g k), sq_nonneg (g (k.1 - k.2, k.2) - g k)]
            · linarith [sq_nonneg (g (k.1, k.2 + k.1) - g k),
                sq_nonneg (g (k.1, k.2 - k.1) - g k), sq_nonneg (g (k.1 - k.2, k.2) - g k)]
        _ = ∑ k ∈ B_x ∪ B_y, ((g (k.1, k.2 + k.1) - g k) ^ 2 + (g (k.1, k.2 - k.1) - g k) ^ 2 +
              (g (k.1 + k.2, k.2) - g k) ^ 2 + (g (k.1 - k.2, k.2) - g k) ^ 2) :=
            (Finset.sum_union hdisj_xy).symm
        _ ≤ ∑ k : ZMod N × ZMod N,
              ((g (k.1, k.2 + k.1) - g k) ^ 2 + (g (k.1, k.2 - k.1) - g k) ^ 2 +
              (g (k.1 + k.2, k.2) - g k) ^ 2 + (g (k.1 - k.2, k.2) - g k) ^ 2) :=
            Finset.sum_le_univ_sum_of_nonneg fun k => by positivity
    linarith
  rw [hS_out_eq, h_split]
  linarith

/-- Uniform spectral gap for the affine congruence action of `SL(2, ℤ) ⋉ ℤ²` on `(ℤ/Nℤ)²`
for every positive modulus `N` (Margulis–Gabber–Galil theorem). -/
theorem hasSpectralGap_affineSL2Z_zmod (N : ℕ) [NeZero N] :
    HasSpectralGap (ZMod N × ZMod N) affineGenSet (1 / 64) := by
  refine ⟨by norm_num, fun f hf => ?_⟩
  have hdft0 : dft2D N f 0 = 0 := by
    simp [dft2D, addCharExp_zero, hf]
  have hplanch := plancherel_dft2D f
  have hbox := smallBox_l2_le_outer_add_shearEnergy (fun k => ‖dft2D N f k‖) (by simp [hdft0])
  have hdir := dirichletEnergy_affineGenSet_ge_dft2D f
  have hout : 0 ≤ ∑ k : ZMod N × ZMod N,
      if k ≠ 0 ∧ ¬inSmallBox N k then ‖dft2D N f k‖ ^ 2 else 0 := by
    refine Finset.sum_nonneg fun k _ => ?_
    split_ifs <;> positivity
  have hN : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    positivity
  nlinarith

/-- Uniform edge expansion for the affine congruence action of `SL(2, ℤ) ⋉ ℤ²` on `(ℤ/Nℤ)²`
for every positive modulus `N`. -/
theorem hasEdgeExpansion_affineSL2Z_zmod (N : ℕ) [NeZero N] :
    HasEdgeExpansion (ZMod N × ZMod N) affineGenSet (1 / 128) := by
  have h := hasEdgeExpansion_of_hasSpectralGap (ZMod N × ZMod N) affineGenSet
    isSymmetricSet_affineGenSet (1 / 64) (hasSpectralGap_affineSL2Z_zmod N)
  norm_num at h
  exact h

end PaperLib.GroupTheory.Kazhdan.PropertyTauSL2ZFdn.SelbergKloostermanSpectralGap

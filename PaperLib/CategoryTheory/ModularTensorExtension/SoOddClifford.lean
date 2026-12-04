/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddCommutators

/-!
# Closed-Form Spinor Root Operators and Block-0 Clifford Commutators

This file develops the column-monomial matrix calculus (`monomialMat`), expresses the spinor
Chevalley operators and all type-$B_r$ spinor lowering root vectors `spinorFm`, `spinorFs`,
`spinorFpHat` in closed Jordan--Wigner monomial form, proves weight shifts and intra-block
nilpotency (`IsBlockIOp`), and establishes all Block-0 commutators with $E_k, F_k$ ($1 \le k < r$).
-/

@[expose] public section

namespace CategoryTheory

/-! ### 1. Column-Monomial Matrix Calculus -/

section MonomialMat

variable {R : Type*} [CommRing R] {κ : Type} [DecidableEq κ]

/-- Column-monomial matrix sending each basis vector `x` with `p x` to `c x • e_{f x}`, and `0`
otherwise. -/
def monomialMat (p : κ → Prop) [DecidablePred p] (f : κ → κ) (c : κ → R) : Matrix κ κ R :=
  Matrix.of fun y x ↦ if p x ∧ y = f x then c x else 0

@[simp] lemma monomialMat_apply (p : κ → Prop) [DecidablePred p] (f : κ → κ) (c : κ → R)
    (y x : κ) : monomialMat p f c y x = if p x ∧ y = f x then c x else 0 := rfl

lemma monomialMat_apply_ne_zero {p : κ → Prop} [DecidablePred p] {f : κ → κ} {c : κ → R}
    {y x : κ} (h : monomialMat p f c y x ≠ 0) : p x ∧ y = f x := by
  by_contra hnc
  exact h (by simp [monomialMat_apply, hnc])

lemma monomialMat_mul [Fintype κ] (p₁ : κ → Prop) [DecidablePred p₁] (f₁ : κ → κ) (c₁ : κ → R)
    (p₂ : κ → Prop) [DecidablePred p₂] (f₂ : κ → κ) (c₂ : κ → R) :
    monomialMat p₁ f₁ c₁ * monomialMat p₂ f₂ c₂ =
      monomialMat (fun x ↦ p₂ x ∧ p₁ (f₂ x)) (fun x ↦ f₁ (f₂ x)) (fun x ↦ c₁ (f₂ x) * c₂ x) := by
  ext y x
  simp only [Matrix.mul_apply, monomialMat_apply]
  rw [Finset.sum_eq_single (f₂ x)]
  · by_cases h2 : p₂ x <;> by_cases h1 : p₁ (f₂ x) <;> by_cases hy : y = f₁ (f₂ x) <;>
      simp [h2, h1, hy]
  · intro z _ hz
    by_cases h2 : p₂ x <;> simp [h2, hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma diagonal_mul_monomialMat [Fintype κ] (d : κ → R) (p : κ → Prop) [DecidablePred p]
    (f : κ → κ) (c : κ → R) :
    Matrix.diagonal d * monomialMat p f c = monomialMat p f (fun x ↦ d (f x) * c x) := by
  ext y x
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, monomialMat_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases h : p x ∧ y = f x
  · simp [h]
  · simp [h]

lemma monomialMat_mul_diagonal [Fintype κ] (p : κ → Prop) [DecidablePred p] (f : κ → κ)
    (c : κ → R) (d : κ → R) :
    monomialMat p f c * Matrix.diagonal d = monomialMat p f (fun x ↦ c x * d x) := by
  ext y x
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, monomialMat_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases h : p x ∧ y = f x <;> simp [h]

lemma smul_monomialMat (a : R) (p : κ → Prop) [DecidablePred p] (f : κ → κ) (c : κ → R) :
    a • monomialMat p f c = monomialMat p f (fun x ↦ a * c x) := by
  ext y x
  simp only [Matrix.smul_apply, monomialMat_apply, smul_eq_mul]
  split_ifs <;> simp

lemma neg_monomialMat (p : κ → Prop) [DecidablePred p] (f : κ → κ) (c : κ → R) :
    -monomialMat p f c = monomialMat p f (fun x ↦ -c x) := by
  ext y x
  simp only [Matrix.neg_apply, monomialMat_apply]
  split_ifs <;> simp

lemma monomialMat_eq_zero (p : κ → Prop) [DecidablePred p] (f : κ → κ) (c : κ → R)
    (hc : ∀ x, p x → c x = 0) : monomialMat p f c = 0 := by
  ext y x
  simp only [monomialMat_apply, Matrix.zero_apply]
  split_ifs with h
  · exact hc x h.1
  · rfl

lemma monomialMat_eq_zero_of_false (p : κ → Prop) [DecidablePred p] (f : κ → κ) (c : κ → R)
    (hp : ∀ x, ¬p x) : monomialMat p f c = 0 :=
  monomialMat_eq_zero p f c (fun x hx ↦ (hp x hx).elim)

lemma monomialMat_congr {p₁ p₂ : κ → Prop} [DecidablePred p₁] [DecidablePred p₂]
    {f₁ f₂ : κ → κ} {c₁ c₂ : κ → R}
    (hp : ∀ x, p₁ x ↔ p₂ x) (hf : ∀ x, p₁ x → f₁ x = f₂ x) (hc : ∀ x, p₁ x → c₁ x = c₂ x) :
    monomialMat p₁ f₁ c₁ = monomialMat p₂ f₂ c₂ := by
  ext y x
  simp only [monomialMat_apply]
  by_cases h1 : p₁ x
  · have h2 : p₂ x := (hp x).mp h1
    simp only [h1, h2, true_and, hf x h1, hc x h1]
  · have h2 : ¬p₂ x := fun h ↦ h1 ((hp x).mpr h)
    simp [h1, h2]

lemma monomialMat_map {R' : Type*} [CommRing R'] (φ : R →+* R') (p : κ → Prop) [DecidablePred p]
    (f : κ → κ) (c : κ → R) :
    (monomialMat p f c).map φ = monomialMat p f (fun x ↦ φ (c x)) := by
  ext y x
  simp only [Matrix.map_apply, monomialMat_apply]
  split_ifs <;> simp

lemma monomialMat_sub_same {p₁ p₂ : κ → Prop} [DecidablePred p₁] [DecidablePred p₂]
    {f₁ f₂ : κ → κ} {c₁ c₂ : κ → R}
    (hp : ∀ x, p₁ x ↔ p₂ x) (hf : ∀ x, p₁ x → f₁ x = f₂ x) :
    monomialMat p₁ f₁ c₁ - monomialMat p₂ f₂ c₂ = monomialMat p₁ f₁ (fun x ↦ c₁ x - c₂ x) := by
  ext y x
  simp only [Matrix.sub_apply, monomialMat_apply]
  by_cases h1 : p₁ x
  · have h2 : p₂ x := (hp x).mp h1
    simp only [h1, h2, true_and, hf x h1]
    split_ifs <;> simp
  · have h2 : ¬p₂ x := fun h ↦ h1 ((hp x).mpr h)
    simp [h1, h2]

lemma monomialMat_sub_of_disjoint {p₁ p₂ p : κ → Prop} [DecidablePred p₁] [DecidablePred p₂]
    [DecidablePred p] {f₁ f₂ f : κ → κ} {c₁ c₂ c : κ → R}
    (hdisj : ∀ x, ¬(p₁ x ∧ p₂ x)) (hp : ∀ x, p x ↔ p₁ x ∨ p₂ x)
    (h1 : ∀ x, p₁ x → f₁ x = f x ∧ c₁ x = c x)
    (h2 : ∀ x, p₂ x → f₂ x = f x ∧ -c₂ x = c x) :
    monomialMat p₁ f₁ c₁ - monomialMat p₂ f₂ c₂ = monomialMat p f c := by
  ext y x
  simp only [Matrix.sub_apply, monomialMat_apply]
  by_cases hx1 : p₁ x
  · have hx2 : ¬p₂ x := fun h ↦ hdisj x ⟨hx1, h⟩
    have hx : p x := (hp x).mpr (Or.inl hx1)
    rcases h1 x hx1 with ⟨hf1, hc1⟩
    simp [hx1, hx2, hx, hf1, hc1]
  · by_cases hx2 : p₂ x
    · have hx : p x := (hp x).mpr (Or.inr hx2)
      rcases h2 x hx2 with ⟨hf2, hc2⟩
      simp only [hx1, false_and, ↓reduceIte, hx2, hx, true_and, hf2, zero_sub]
      split_ifs <;> simp [hc2]
    · have hx : ¬p x := fun h ↦ ((hp x).mp h).elim hx1 hx2
      simp [hx1, hx2, hx]

end MonomialMat

/-! ### 2. Spinor Bit Operations, Jordan--Wigner Factors, and Chevalley Monomial Forms -/

section SpinorBits

variable {R : Type*} [CommRing R]

/-- Set bit `i` of `b : Fin r → Bool` to `v` (no-op if `i ≥ r`). -/
def spinorSet (r i : ℕ) (v : Bool) (b : Fin r → Bool) : Fin r → Bool :=
  fun a ↦ if a.1 = i then v else b a

/-- Set bits `i` and `j` of `b : Fin r → Bool` to `vi` and `vj`. -/
def spinorSet2 (r i j : ℕ) (vi vj : Bool) (b : Fin r → Bool) : Fin r → Bool :=
  fun a ↦ if a.1 = i then vi else if a.1 = j then vj else b a

@[simp] lemma spinorSet_apply (r i : ℕ) (v : Bool) (b : Fin r → Bool) (a : Fin r) :
    spinorSet r i v b a = if a.1 = i then v else b a := rfl

@[simp] lemma spinorSet2_apply (r i j : ℕ) (vi vj : Bool) (b : Fin r → Bool) (a : Fin r) :
    spinorSet2 r i j vi vj b a = if a.1 = i then vi else if a.1 = j then vj else b a := rfl

/-- Count of `true` bits of `b : Fin r → Bool` at indices `a` with `lo ≤ a.1 < hi`. -/
def spinorCount (r : ℕ) (b : Fin r → Bool) (lo hi : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin r ↦ lo ≤ a.1 ∧ a.1 < hi ∧ b a = true).card

lemma spinorCount_congr {r : ℕ} {b₁ b₂ : Fin r → Bool} {lo hi : ℕ}
    (h : ∀ a : Fin r, lo ≤ a.1 → a.1 < hi → b₁ a = b₂ a) :
    spinorCount r b₁ lo hi = spinorCount r b₂ lo hi := by
  unfold spinorCount
  congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, ?_⟩
  · rwa [← h a h1 h2]
  · rwa [h a h1 h2]

lemma spinorCount_empty {r : ℕ} (b : Fin r → Bool) {lo hi : ℕ} (h : hi ≤ lo) :
    spinorCount r b lo hi = 0 := by
  unfold spinorCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _; omega

@[simp] lemma spinorCount_self {r : ℕ} (b : Fin r → Bool) (i : ℕ) :
    spinorCount r b i i = 0 :=
  spinorCount_empty b le_rfl

lemma spinorCount_split {r : ℕ} (b : Fin r → Bool) {a m c : ℕ} (ham : a ≤ m) (hmc : m ≤ c) :
    spinorCount r b a c = spinorCount r b a m + spinorCount r b m c := by
  unfold spinorCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hxm : x.1 < m
      · exact Or.inl ⟨h1, hxm, h3⟩
      · exact Or.inr ⟨by omega, h2, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨by omega, by omega, h3⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    omega

lemma spinorCount_unit {r : ℕ} (b : Fin r → Bool) {i : ℕ} (hi : i < r) :
    spinorCount r b i (i + 1) = if b ⟨i, hi⟩ = true then 1 else 0 := by
  unfold spinorCount
  by_cases hb : b ⟨i, hi⟩ = true
  · simp only [hb, ↓reduceIte]
    have hset : (Finset.univ.filter fun a : Fin r ↦ i ≤ a.1 ∧ a.1 < i + 1 ∧ b a = true) =
        {⟨i, hi⟩} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2, _⟩; exact Fin.ext (by dsimp; omega)
      · rintro rfl; exact ⟨le_rfl, Nat.lt_succ_self i, hb⟩
    rw [hset, Finset.card_singleton]
  · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a _ h
    have ha : a = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
    exact hb (ha ▸ h.2.2)

lemma spinorCount_succ_right {r : ℕ} (b : Fin r → Bool) {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < r) :
    spinorCount r b lo (hi + 1) = spinorCount r b lo hi + if b ⟨hi, hhi⟩ = true then 1 else 0 := by
  rw [spinorCount_split b hlo (Nat.le_succ hi), spinorCount_unit b hhi]

lemma spinorCount_last {r lo : ℕ} (b : Fin r → Bool) (hlo : lo < r) :
    spinorCount r b lo r =
      spinorCount r b lo (r - 1) + if b ⟨r - 1, by omega⟩ = true then 1 else 0 := by
  have h := spinorCount_succ_right b (lo := lo) (hi := r - 1) (by omega) (by omega)
  rwa [show r - 1 + 1 = r by omega] at h

lemma spinorCount_succ_left {r : ℕ} (b : Fin r → Bool) {lo hi : ℕ} (hlo : lo < hi) (hlr : lo < r) :
    spinorCount r b lo hi =
      (if b ⟨lo, hlr⟩ = true then 1 else 0) + spinorCount r b (lo + 1) hi := by
  rw [spinorCount_split b (Nat.le_succ lo) hlo, spinorCount_unit b hlr]

lemma spinorCount_set_outside {r : ℕ} (b : Fin r → Bool) {k lo hi : ℕ} (v : Bool)
    (hk : k < lo ∨ hi ≤ k) :
    spinorCount r (spinorSet r k v b) lo hi = spinorCount r b lo hi :=
  spinorCount_congr fun a h1 h2 ↦ by
    simp only [spinorSet_apply]
    split_ifs
    · omega
    · rfl

lemma spinorCount_set_inside {r : ℕ} (b : Fin r → Bool) {k lo hi : ℕ} (v : Bool)
    (h1 : lo ≤ k) (h2 : k < hi) (hkr : k < r) :
    spinorCount r (spinorSet r k v b) lo hi + (if b ⟨k, hkr⟩ = true then 1 else 0) =
      spinorCount r b lo hi + (if v = true then 1 else 0) := by
  rw [spinorCount_split (spinorSet r k v b) h1 (by omega : k ≤ hi),
    spinorCount_split b h1 (by omega : k ≤ hi),
    spinorCount_succ_left (spinorSet r k v b) h2 hkr,
    spinorCount_succ_left b h2 hkr,
    spinorCount_set_outside b v (Or.inr le_rfl),
    spinorCount_set_outside b v (Or.inl (by omega : k < k + 1))]
  simp only [spinorSet_apply, ↓reduceIte]
  omega

lemma spinorCount_set2_outside {r : ℕ} (b : Fin r → Bool) {i j lo hi : ℕ} (vi vj : Bool)
    (hi' : i < lo ∨ hi ≤ i) (hj' : j < lo ∨ hi ≤ j) :
    spinorCount r (spinorSet2 r i j vi vj b) lo hi = spinorCount r b lo hi :=
  spinorCount_congr fun a h1 h2 ↦ by
    simp only [spinorSet2_apply]
    split_ifs
    · omega
    · omega
    · rfl

lemma spinorCount_swap_inside {r : ℕ} (b : Fin r → Bool) {k lo hi : ℕ} (v1 v2 : Bool)
    (h1 : lo ≤ k) (h2 : k + 1 < hi) (hkr : k + 1 < r)
    (hbal : (if v1 = true then 1 else 0) + (if v2 = true then 1 else 0) =
      (if b ⟨k, by omega⟩ = true then 1 else 0) + (if b ⟨k + 1, hkr⟩ = true then 1 else 0)) :
    spinorCount r (spinorSet2 r k (k + 1) v1 v2 b) lo hi = spinorCount r b lo hi := by
  have hlt1 : k < r := by omega
  have hsplit : ∀ f : Fin r → Bool,
      spinorCount r f lo hi = spinorCount r f lo k +
        ((if f ⟨k, hlt1⟩ = true then 1 else 0) + (if f ⟨k + 1, hkr⟩ = true then 1 else 0)) +
        spinorCount r f (k + 1 + 1) hi := by
    intro f
    rw [spinorCount_split f h1 (by omega : k ≤ hi),
      spinorCount_succ_left f (by omega : k < hi) hlt1,
      spinorCount_succ_left f h2 hkr]
    omega
  rw [hsplit, hsplit,
    spinorCount_set2_outside b v1 v2 (Or.inr le_rfl) (Or.inr (by omega)),
    spinorCount_set2_outside b v1 v2 (Or.inl (by omega)) (Or.inl (by omega))]
  simp only [spinorSet2_apply, show ¬(k + 1 = k) by omega, ↓reduceIte]
  omega

/-- Jordan--Wigner sign factor $(-q^2)^n = (-s^4)^n$. -/
def spinorJW (s : Rˣ) (n : ℕ) : R :=
  (-((s ^ 4 : Rˣ) : R)) ^ n

@[simp] lemma spinorJW_zero (s : Rˣ) : spinorJW s 0 = 1 :=
  pow_zero _

lemma spinorJW_succ (s : Rˣ) (n : ℕ) :
    spinorJW s (n + 1) = -((s ^ 4 : Rˣ) : R) * spinorJW s n := by
  simp [spinorJW, pow_succ, mul_comm]

lemma spinorJW_add (s : Rˣ) (m n : ℕ) :
    spinorJW s (m + n) = spinorJW s m * spinorJW s n := by
  simp [spinorJW, pow_add]

lemma spinorJW_map {R' : Type*} [CommRing R'] (φ : R →+* R') (s : Rˣ) (n : ℕ) :
    φ (spinorJW s n) = spinorJW (Units.map φ s) n := by
  simp [spinorJW]

lemma spinorJW_two_mul (s : Rˣ) (n : ℕ) :
    spinorJW s (2 * n) = (((s ^ 4 : Rˣ) : R)) ^ (2 * n) := by
  simp [spinorJW, pow_mul]

lemma neg_inv_s4_mul_spinorJW_succ (s : Rˣ) (n : ℕ) :
    -((s⁻¹ ^ 4 : Rˣ) : R) * spinorJW s (n + 1) = spinorJW s n := by
  rw [spinorJW_succ]
  have hu : ((s⁻¹ ^ 4 : Rˣ) : R) * ((s ^ 4 : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← Units.val_one]; congr 1
    rw [inv_pow, inv_mul_cancel]
  calc -((s⁻¹ ^ 4 : Rˣ) : R) * (-((s ^ 4 : Rˣ) : R) * spinorJW s n)
      = (((s⁻¹ ^ 4 : Rˣ) : R) * ((s ^ 4 : Rˣ) : R)) * spinorJW s n := by ring
    _ = spinorJW s n := by rw [hu, one_mul]

lemma soOddE_spinor_lt {r k : ℕ} (s : Rˣ) (hk : k + 1 < r) :
    soOddE (SoOddQMod.spinor r R s) k =
      monomialMat (fun x : Fin r → Bool ↦ x ⟨k, by omega⟩ = false ∧ x ⟨k + 1, hk⟩ = true)
        (spinorSet2 r k (k + 1) true false) (fun _ ↦ (1 : R)) := by
  rw [soOddE_of_lt _ (by omega : k < r), SoOddQMod.spinor_eOp]
  ext y x
  rw [spinorE_apply_lt r R ⟨k, by omega⟩ hk y x, monomialMat_apply]
  by_cases hx : x ⟨k, by omega⟩ = false ∧ x ⟨k + 1, hk⟩ = true
  · have hswap : spinorSwap r ⟨k, by omega⟩ hk x = spinorSet2 r k (k + 1) true false x := by
      funext a
      rw [spinorSwap_apply, spinorSet2_apply]
      by_cases ha1 : a.1 = k
      · simp only [ha1, true_or, ↓reduceIte]
        rw [(congrArg x (Fin.ext ha1)).trans hx.1]; rfl
      · by_cases ha2 : a.1 = k + 1
        · simp only [ha2, show ¬(k + 1 = k) by omega, or_true, ↓reduceIte]
          rw [(congrArg x (Fin.ext ha2)).trans hx.2]; rfl
        · simp [ha1, ha2]
    simp [hx, hswap]
  · have h1 : ¬(x ⟨k, by omega⟩ = false ∧ x ⟨k + 1, hk⟩ = true ∧
        y = spinorSwap r ⟨k, by omega⟩ hk x) := fun h ↦ hx ⟨h.1, h.2.1⟩
    have h2 : ¬((x ⟨k, by omega⟩ = false ∧ x ⟨k + 1, hk⟩ = true) ∧
        y = spinorSet2 r k (k + 1) true false x) := fun h ↦ hx h.1
    simp [h1, h2]

lemma soOddE_spinor_last {r : ℕ} (s : Rˣ) (hr : 0 < r) :
    soOddE (SoOddQMod.spinor r R s) (r - 1) =
      monomialMat (fun x : Fin r → Bool ↦ x ⟨r - 1, by omega⟩ = false)
        (spinorSet r (r - 1) true) (fun _ ↦ (1 : R)) := by
  rw [soOddE_of_lt _ (by omega : r - 1 < r), SoOddQMod.spinor_eOp]
  ext y x
  rw [spinorE_apply_last r R ⟨r - 1, by omega⟩ (by simp; omega) y x, monomialMat_apply]
  by_cases hx : x ⟨r - 1, by omega⟩ = false
  · have hflip : spinorFlip r ⟨r - 1, by omega⟩ x = spinorSet r (r - 1) true x := by
      funext a
      rw [spinorFlip_apply, spinorSet_apply]
      by_cases ha : a.1 = r - 1
      · have hae : a = ⟨r - 1, by omega⟩ := Fin.ext ha
        simp only [hae, ↓reduceIte, hx]; rfl
      · have hne : a ≠ ⟨r - 1, by omega⟩ := fun h ↦ ha (congrArg Fin.val h)
        simp [ha, hne]
    simp [hx, hflip]
  · simp [hx]

lemma soOddF_spinor_lt {r k : ℕ} (s : Rˣ) (hk : k + 1 < r) :
    soOddF (SoOddQMod.spinor r R s) k =
      monomialMat (fun x : Fin r → Bool ↦ x ⟨k, by omega⟩ = true ∧ x ⟨k + 1, hk⟩ = false)
        (spinorSet2 r k (k + 1) false true) (fun _ ↦ (1 : R)) := by
  rw [soOddF_of_lt _ (by omega : k < r), SoOddQMod.spinor_fOp]
  ext y x
  rw [spinorF_apply_lt r R ⟨k, by omega⟩ hk y x, monomialMat_apply]
  by_cases hx : x ⟨k, by omega⟩ = true ∧ x ⟨k + 1, hk⟩ = false
  · have hswap : spinorSwap r ⟨k, by omega⟩ hk x = spinorSet2 r k (k + 1) false true x := by
      funext a
      rw [spinorSwap_apply, spinorSet2_apply]
      by_cases ha1 : a.1 = k
      · simp only [ha1, true_or, ↓reduceIte]
        rw [(congrArg x (Fin.ext ha1)).trans hx.1]; rfl
      · by_cases ha2 : a.1 = k + 1
        · simp only [ha2, show ¬(k + 1 = k) by omega, or_true, ↓reduceIte]
          rw [(congrArg x (Fin.ext ha2)).trans hx.2]; rfl
        · simp [ha1, ha2]
    simp [hx, hswap]
  · have h1 : ¬(x ⟨k, by omega⟩ = true ∧ x ⟨k + 1, hk⟩ = false ∧
        y = spinorSwap r ⟨k, by omega⟩ hk x) := fun h ↦ hx ⟨h.1, h.2.1⟩
    have h2 : ¬((x ⟨k, by omega⟩ = true ∧ x ⟨k + 1, hk⟩ = false) ∧
        y = spinorSet2 r k (k + 1) false true x) := fun h ↦ hx h.1
    simp [h1, h2]

lemma soOddF_spinor_last {r : ℕ} (s : Rˣ) (hr : 0 < r) :
    soOddF (SoOddQMod.spinor r R s) (r - 1) =
      monomialMat (fun x : Fin r → Bool ↦ x ⟨r - 1, by omega⟩ = true)
        (spinorSet r (r - 1) false) (fun _ ↦ (1 : R)) := by
  rw [soOddF_of_lt _ (by omega : r - 1 < r), SoOddQMod.spinor_fOp]
  ext y x
  rw [spinorF_apply_last r R ⟨r - 1, by omega⟩ (by simp; omega) y x, monomialMat_apply]
  by_cases hx : x ⟨r - 1, by omega⟩ = true
  · have hflip : spinorFlip r ⟨r - 1, by omega⟩ x = spinorSet r (r - 1) false x := by
      funext a
      rw [spinorFlip_apply, spinorSet_apply]
      by_cases ha : a.1 = r - 1
      · have hae : a = ⟨r - 1, by omega⟩ := Fin.ext ha
        simp only [hae, ↓reduceIte, hx]; rfl
      · have hne : a ≠ ⟨r - 1, by omega⟩ := fun h ↦ ha (congrArg Fin.val h)
        simp [ha, hne]
    simp [hx, hflip]
  · simp [hx]

lemma soOddK_spinor_lt {r k : ℕ} (s : Rˣ) (hk : k + 1 < r) :
    soOddK (SoOddQMod.spinor r R s) k =
      Matrix.diagonal fun x : Fin r → Bool ↦
        if x ⟨k, by omega⟩ = x ⟨k + 1, hk⟩ then (1 : R)
        else if x ⟨k, by omega⟩ = true then ((s ^ 4 : Rˣ) : R) else ((s⁻¹ ^ 4 : Rˣ) : R) := by
  rw [soOddK_of_lt _ (by omega : k < r)]
  ext y x
  rw [SoOddQMod.kOp_apply, Matrix.diagonal_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, SoOddQMod.spinor_wt, soOddKExp_apply, hk, ↓reduceDIte, spinorWt_apply]
    cases y ⟨k, by omega⟩ <;> cases y ⟨k + 1, hk⟩ <;> simp only [↓reduceIte, reduceCtorEq]
    · simp
    · congr 1; rw [show (-1 - 1 : ℤ) = -2 by norm_num, zpow_neg]
      change ((s ^ 2) ^ (2 : ℕ))⁻¹ = s⁻¹ ^ 4; rw [← pow_mul, inv_pow]
    · congr 1; change (s ^ 2) ^ (2 : ℕ) = s ^ 4; rw [← pow_mul]
    · simp
  · simp [hyx]

lemma soOddKInv_spinor_lt {r k : ℕ} (s : Rˣ) (hk : k + 1 < r) :
    soOddKInv (SoOddQMod.spinor r R s) k =
      Matrix.diagonal fun x : Fin r → Bool ↦
        if x ⟨k, by omega⟩ = x ⟨k + 1, hk⟩ then (1 : R)
        else if x ⟨k, by omega⟩ = true then ((s⁻¹ ^ 4 : Rˣ) : R) else ((s ^ 4 : Rˣ) : R) := by
  rw [soOddKInv_of_lt _ (by omega : k < r)]
  ext y x
  rw [SoOddQMod.kInvOp_apply, Matrix.diagonal_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, SoOddQMod.spinor_wt, soOddKExp_apply, hk, ↓reduceDIte, spinorWt_apply]
    cases y ⟨k, by omega⟩ <;> cases y ⟨k + 1, hk⟩ <;> simp only [↓reduceIte, reduceCtorEq]
    · simp
    · congr 1; rw [show -(-1 - 1 : ℤ) = 2 by norm_num]
      change (s ^ 2) ^ (2 : ℕ) = s ^ 4; rw [← pow_mul]
    · congr 1; rw [show -(1 - -1 : ℤ) = -2 by norm_num, zpow_neg]
      change ((s ^ 2) ^ (2 : ℕ))⁻¹ = s⁻¹ ^ 4; rw [← pow_mul, inv_pow]
    · simp
  · simp [hyx]

lemma soOddK_spinor_last {r : ℕ} (s : Rˣ) (hr : 0 < r) :
    soOddK (SoOddQMod.spinor r R s) (r - 1) =
      Matrix.diagonal fun x : Fin r → Bool ↦
        if x ⟨r - 1, by omega⟩ = true then ((s ^ 2 : Rˣ) : R) else ((s⁻¹ ^ 2 : Rˣ) : R) := by
  rw [soOddK_of_lt _ (by omega : r - 1 < r)]
  ext y x
  rw [SoOddQMod.kOp_apply, Matrix.diagonal_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, SoOddQMod.spinor_wt, soOddKExp_apply, show ¬(r - 1 + 1 < r) by omega,
      ↓reduceDIte, spinorWt_apply]
    cases y ⟨r - 1, by omega⟩ <;> simp [inv_pow]
  · simp [hyx]

lemma soOddKInv_spinor_last {r : ℕ} (s : Rˣ) (hr : 0 < r) :
    soOddKInv (SoOddQMod.spinor r R s) (r - 1) =
      Matrix.diagonal fun x : Fin r → Bool ↦
        if x ⟨r - 1, by omega⟩ = true then ((s⁻¹ ^ 2 : Rˣ) : R) else ((s ^ 2 : Rˣ) : R) := by
  rw [soOddKInv_of_lt _ (by omega : r - 1 < r)]
  ext y x
  rw [SoOddQMod.kInvOp_apply, Matrix.diagonal_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, SoOddQMod.spinor_wt, soOddKExp_apply, show ¬(r - 1 + 1 < r) by omega,
      ↓reduceDIte, spinorWt_apply]
    cases y ⟨r - 1, by omega⟩ <;> simp [inv_pow]
  · simp [hyx]

end SpinorBits

/-! ### 3. Closed-Form Spinor Root Operators, Weight Shifts, and Intra-Block Nilpotency -/

section SpinorRootOps

/-- Spinor lowering long root operator $F_m(i, j)$ for $i < j < r$ (zero otherwise). -/
def spinorFm (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (i j : ℕ) :
    Matrix (Fin r → Bool) (Fin r → Bool) R :=
  if h : i < j ∧ j < r then
    monomialMat
      (fun x ↦ x ⟨i, Nat.lt_trans h.1 h.2⟩ = true ∧ x ⟨j, h.2⟩ = false)
      (spinorSet2 r i j false true)
      (fun x ↦ spinorJW s (spinorCount r x (i + 1) j))
  else 0

/-- Spinor lowering short root operator $F_s(i)$ for $i < r$ (zero otherwise). -/
def spinorFs (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (i : ℕ) :
    Matrix (Fin r → Bool) (Fin r → Bool) R :=
  if h : i < r then
    monomialMat
      (fun x ↦ x ⟨i, h⟩ = true)
      (spinorSet r i false)
      (fun x ↦ spinorJW s (spinorCount r x (i + 1) r))
  else 0

/-- Rescaled spinor positive-sum lowering root operator $\hat{F}_p(i, j)$ for $i < j < r$. -/
def spinorFpHat (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (i j : ℕ) :
    Matrix (Fin r → Bool) (Fin r → Bool) R :=
  if h : i < j ∧ j < r then
    monomialMat
      (fun x ↦ x ⟨i, Nat.lt_trans h.1 h.2⟩ = true ∧ x ⟨j, h.2⟩ = true)
      (spinorSet2 r i j false false)
      (fun x ↦ spinorJW s (spinorCount r x (i + 1) j + (r - 1 - j)))
  else 0

variable {R : Type*} [CommRing R]

lemma spinorFm_of_lt {r i j : ℕ} (s : Rˣ) (hij : i < j) (hjr : j < r) :
    spinorFm r R s i j =
      monomialMat (fun x ↦ x ⟨i, Nat.lt_trans hij hjr⟩ = true ∧ x ⟨j, hjr⟩ = false)
        (spinorSet2 r i j false true)
        (fun x ↦ spinorJW s (spinorCount r x (i + 1) j)) := by
  have hc : i < j ∧ j < r := ⟨hij, hjr⟩
  simp [spinorFm, hc]

lemma spinorFs_of_lt {r i : ℕ} (s : Rˣ) (hi : i < r) :
    spinorFs r R s i =
      monomialMat (fun x ↦ x ⟨i, hi⟩ = true) (spinorSet r i false)
        (fun x ↦ spinorJW s (spinorCount r x (i + 1) r)) := by
  simp [spinorFs, hi]

lemma spinorFpHat_of_lt {r i j : ℕ} (s : Rˣ) (hij : i < j) (hjr : j < r) :
    spinorFpHat r R s i j =
      monomialMat (fun x ↦ x ⟨i, Nat.lt_trans hij hjr⟩ = true ∧ x ⟨j, hjr⟩ = true)
        (spinorSet2 r i j false false)
        (fun x ↦ spinorJW s (spinorCount r x (i + 1) j + (r - 1 - j))) := by
  have hc : i < j ∧ j < r := ⟨hij, hjr⟩
  simp [spinorFpHat, hc]

lemma spinorFm_succ {r i : ℕ} (s : Rˣ) (hi : i + 1 < r) :
    spinorFm r R s i (i + 1) = soOddF (SoOddQMod.spinor r R s) i := by
  rw [spinorFm_of_lt s (Nat.lt_succ_self i) hi, soOddF_spinor_lt s hi]
  exact monomialMat_congr (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun x _ ↦ by simp)

lemma spinorFs_last {r : ℕ} (s : Rˣ) (hr : 0 < r) :
    spinorFs r R s (r - 1) = soOddF (SoOddQMod.spinor r R s) (r - 1) := by
  rw [spinorFs_of_lt s (by omega), soOddF_spinor_last s hr]
  exact monomialMat_congr (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
    (fun x _ ↦ by rw [spinorCount_empty x (by omega), spinorJW_zero])

lemma spinorFm_map {R' : Type*} [CommRing R'] (φ : R →+* R') (r : ℕ) (s : Rˣ) (i j : ℕ) :
    (spinorFm r R s i j).map φ = spinorFm r R' (Units.map φ s) i j := by
  by_cases h : i < j ∧ j < r
  · rw [spinorFm_of_lt s h.1 h.2, spinorFm_of_lt _ h.1 h.2, monomialMat_map]
    exact monomialMat_congr (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun x _ ↦ spinorJW_map φ s _)
  · simp [spinorFm, h]

lemma spinorFs_map {R' : Type*} [CommRing R'] (φ : R →+* R') (r : ℕ) (s : Rˣ) (i : ℕ) :
    (spinorFs r R s i).map φ = spinorFs r R' (Units.map φ s) i := by
  by_cases h : i < r
  · rw [spinorFs_of_lt s h, spinorFs_of_lt _ h, monomialMat_map]
    exact monomialMat_congr (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun x _ ↦ spinorJW_map φ s _)
  · simp [spinorFs, h]

lemma spinorFpHat_map {R' : Type*} [CommRing R'] (φ : R →+* R') (r : ℕ) (s : Rˣ) (i j : ℕ) :
    (spinorFpHat r R s i j).map φ = spinorFpHat r R' (Units.map φ s) i j := by
  by_cases h : i < j ∧ j < r
  · rw [spinorFpHat_of_lt s h.1 h.2, spinorFpHat_of_lt _ h.1 h.2, monomialMat_map]
    exact monomialMat_congr (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun x _ ↦ spinorJW_map φ s _)
  · simp [spinorFpHat, h]

lemma shiftsWt_spinorFm {r i j : ℕ} (s : Rˣ) (hij : i < j) (hjr : j < r) :
    ShiftsWt (SoOddQMod.spinor r R s) (-soOddRootM r i j) (spinorFm r R s i j) := by
  intro y x hne
  rw [spinorFm_of_lt s hij hjr] at hne
  rcases monomialMat_apply_ne_zero hne with ⟨⟨hxi, hxj⟩, rfl⟩
  funext a
  simp only [SoOddQMod.spinor_wt, Pi.add_apply, Pi.neg_apply, spinorWt_apply, spinorSet2_apply,
    soOddRootM_apply]
  by_cases hai : a.1 = i
  · have hae : a = ⟨i, Nat.lt_trans hij hjr⟩ := Fin.ext hai
    subst hae; simp [hxi, show ¬(i = j) by omega]
  · by_cases haj : a.1 = j
    · have hae : a = ⟨j, hjr⟩ := Fin.ext haj
      subst hae; simp [hxj, show ¬(j = i) by omega]
    · simp [hai, haj]

lemma shiftsWt_spinorFs {r i : ℕ} (s : Rˣ) (hi : i < r) :
    ShiftsWt (SoOddQMod.spinor r R s) (-soOddRootS r i) (spinorFs r R s i) := by
  intro y x hne
  rw [spinorFs_of_lt s hi] at hne
  rcases monomialMat_apply_ne_zero hne with ⟨hxi, rfl⟩
  funext a
  simp only [SoOddQMod.spinor_wt, Pi.add_apply, Pi.neg_apply, spinorWt_apply, spinorSet_apply,
    soOddRootS_apply]
  by_cases hai : a.1 = i
  · have hae : a = ⟨i, hi⟩ := Fin.ext hai
    subst hae; simp [hxi]
  · simp [hai]

lemma shiftsWt_spinorFpHat {r i j : ℕ} (s : Rˣ) (hij : i < j) (hjr : j < r) :
    ShiftsWt (SoOddQMod.spinor r R s) (-soOddRootP r i j) (spinorFpHat r R s i j) := by
  intro y x hne
  rw [spinorFpHat_of_lt s hij hjr] at hne
  rcases monomialMat_apply_ne_zero hne with ⟨⟨hxi, hxj⟩, rfl⟩
  funext a
  simp only [SoOddQMod.spinor_wt, Pi.add_apply, Pi.neg_apply, spinorWt_apply, spinorSet2_apply,
    soOddRootP_apply]
  by_cases hai : a.1 = i
  · have hae : a = ⟨i, Nat.lt_trans hij hjr⟩ := Fin.ext hai
    subst hae; simp [hxi, show ¬(i = j) by omega]
  · by_cases haj : a.1 = j
    · have hae : a = ⟨j, hjr⟩ := Fin.ext haj
      subst hae; simp [hxj, show ¬(j = i) by omega]
    · simp [hai, haj]

/-- Predicate asserting that a spinor matrix maps bit `i` strictly from `true` to `false`. -/
def IsBlockIOp (r i : ℕ) (A : Matrix (Fin r → Bool) (Fin r → Bool) R) : Prop :=
  ∀ y x, A y x ≠ 0 → ∃ hi : i < r, x ⟨i, hi⟩ = true ∧ y ⟨i, hi⟩ = false

lemma isBlockIOp_mul_eq_zero {r i : ℕ} {A B : Matrix (Fin r → Bool) (Fin r → Bool) R}
    (hA : IsBlockIOp r i A) (hB : IsBlockIOp r i B) : A * B = 0 := by
  ext y x
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero; intro z _
  by_contra hnz
  obtain ⟨hi, hz1, _⟩ := hA y z (left_ne_zero_of_mul hnz)
  obtain ⟨_, _, hz0⟩ := hB z x (right_ne_zero_of_mul hnz)
  exact Bool.noConfusion (hz1.symm.trans hz0)

lemma isBlockIOp_zero (r i : ℕ) : IsBlockIOp r i (0 : Matrix (Fin r → Bool) (Fin r → Bool) R) :=
  fun _ _ h ↦ (h rfl).elim

lemma isBlockIOp_add {r i : ℕ} {A B : Matrix (Fin r → Bool) (Fin r → Bool) R}
    (hA : IsBlockIOp r i A) (hB : IsBlockIOp r i B) : IsBlockIOp r i (A + B) := by
  intro y x h
  by_cases ha : A y x ≠ 0
  · exact hA y x ha
  · push Not at ha
    exact hB y x (by simpa [ha] using h)

lemma isBlockIOp_smul {r i : ℕ} (c : R) {A : Matrix (Fin r → Bool) (Fin r → Bool) R}
    (hA : IsBlockIOp r i A) : IsBlockIOp r i (c • A) := by
  intro y x h
  exact hA y x (right_ne_zero_of_mul h)

lemma isBlockIOp_sum {r i : ℕ} {α : Type*} (s : Finset α)
    (f : α → Matrix (Fin r → Bool) (Fin r → Bool) R) (hf : ∀ a ∈ s, IsBlockIOp r i (f a)) :
    IsBlockIOp r i (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBlockIOp_zero (R := R) r i
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isBlockIOp_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

lemma isBlockIOp_spinorFm (r i j : ℕ) (s : Rˣ) : IsBlockIOp r i (spinorFm r R s i j) := by
  by_cases h : i < j ∧ j < r
  · intro y x hne
    rw [spinorFm_of_lt s h.1 h.2] at hne
    rcases monomialMat_apply_ne_zero hne with ⟨⟨hxi, _⟩, rfl⟩
    exact ⟨Nat.lt_trans h.1 h.2, hxi, by simp⟩
  · simp [spinorFm, h, isBlockIOp_zero]

lemma isBlockIOp_spinorFs (r i : ℕ) (s : Rˣ) : IsBlockIOp r i (spinorFs r R s i) := by
  by_cases h : i < r
  · intro y x hne
    rw [spinorFs_of_lt s h] at hne
    rcases monomialMat_apply_ne_zero hne with ⟨hxi, rfl⟩
    exact ⟨h, hxi, by simp⟩
  · simp [spinorFs, h, isBlockIOp_zero]

lemma isBlockIOp_spinorFpHat (r i j : ℕ) (s : Rˣ) : IsBlockIOp r i (spinorFpHat r R s i j) := by
  by_cases h : i < j ∧ j < r
  · intro y x hne
    rw [spinorFpHat_of_lt s h.1 h.2] at hne
    rcases monomialMat_apply_ne_zero hne with ⟨⟨hxi, _⟩, rfl⟩
    exact ⟨Nat.lt_trans h.1 h.2, hxi, by simp⟩
  · simp [spinorFpHat, h, isBlockIOp_zero]

end SpinorRootOps

/-! ### 4. Block-0 Spinor Commutators with $E_k$ and $F_k$ ($1 \le k < r$) -/

section Block0SpinorComm

variable {R : Type*} [CommRing R]

lemma spinorFm0_comm_e_eq {r k : ℕ} (s : Rˣ) (hk1 : 1 ≤ k) (hkr : k + 1 < r) :
    qComm (1 : R) (spinorFm r R s 0 (k + 1)) (soOddE (SoOddQMod.spinor r R s) k) =
      -(spinorFm r R s 0 k * soOddKInv (SoOddQMod.spinor r R s) k) := by
  rw [qComm_def, one_smul, spinorFm_of_lt s (by omega) hkr, spinorFm_of_lt s (by omega) (by omega),
    soOddE_spinor_lt s hkr, soOddKInv_spinor_lt s hkr, monomialMat_mul, monomialMat_mul,
    monomialMat_mul_diagonal, neg_monomialMat]
  refine monomialMat_sub_of_disjoint ?_ ?_ ?_ ?_
  · intro x ⟨⟨⟨_, hx1⟩, _⟩, ⟨⟨_, hx2⟩, _⟩⟩; exact Bool.noConfusion (hx1.symm.trans hx2)
  · intro x
    simp only [spinorSet2_apply, show ¬(0 = k) by omega, show ¬(0 = k + 1) by omega,
      show ¬(k + 1 = k) by omega, show ¬(k = 0) by omega, ↓reduceIte]
    cases hx0 : x ⟨0, by omega⟩ <;> cases hxk : x ⟨k, by omega⟩ <;> cases hxk1 : x ⟨k + 1, hkr⟩ <;>
      simp
  · intro x ⟨⟨hxk, hxk1⟩, hx0, _⟩
    simp only [spinorSet2_apply, show ¬(0 = k) by omega, show ¬(0 = k + 1) by omega,
      ↓reduceIte] at hx0
    refine ⟨?_, ?_⟩
    · funext a; simp only [spinorSet2_apply]
      by_cases h0 : a.1 = 0
      · simp [h0]
      · by_cases hk' : a.1 = k
        · simp [hk']
        · by_cases hk1' : a.1 = k + 1
          · simp only [hk1', show ¬(k + 1 = 0) by omega, show ¬(k + 1 = k) by omega, ↓reduceIte]
            exact ((congrArg x (Fin.ext hk1')).trans hxk1).symm
          · simp [h0, hk', hk1']
    · have hc : spinorCount r (spinorSet2 r k (k + 1) true false x) 1 (k + 1) =
          spinorCount r x 1 k + 1 := by
        rw [spinorCount_succ_right _ hk1 (by omega),
          spinorCount_set2_outside x true false (Or.inr le_rfl) (Or.inr (by omega))]
        simp [spinorSet2_apply]
      rw [hc, spinorJW_succ, mul_one]
      simp [hxk, hxk1]; ring
  · intro x ⟨⟨hx0, hxk1⟩, hxk, _⟩
    simp only [spinorSet2_apply, show ¬(k = 0) by omega, show ¬(k = k + 1) by omega,
      ↓reduceIte] at hxk
    refine ⟨?_, ?_⟩
    · funext a; simp only [spinorSet2_apply]
      by_cases h0 : a.1 = 0
      · simp [h0, show ¬(0 = k) by omega]
      · by_cases hk' : a.1 = k
        · simp [hk', show ¬(k = 0) by omega]
        · by_cases hk1' : a.1 = k + 1
          · simp only [hk1', show ¬(k + 1 = 0) by omega, show ¬(k + 1 = k) by omega, ↓reduceIte]
            exact ((congrArg x (Fin.ext hk1')).trans hxk1).symm
          · simp [h0, hk', hk1']
    · rw [spinorCount_succ_right x hk1 (by omega), hxk]
      simp [hxk1]

lemma spinorFm0_comm_e_ne {r j k : ℕ} (s : Rˣ) (hj1 : 1 ≤ j) (hjr : j < r)
    (hk1 : 1 ≤ k) (hkr : k < r) (hne : k + 1 ≠ j) :
    qComm (1 : R) (spinorFm r R s 0 j) (soOddE (SoOddQMod.spinor r R s) k) = 0 := by
  rw [qComm_def, one_smul, spinorFm_of_lt s (by omega) hjr]
  by_cases hklast : k + 1 < r
  · rw [soOddE_spinor_lt s hklast, monomialMat_mul, monomialMat_mul]
    by_cases hkj : k = j
    · subst hkj
      rw [monomialMat_eq_zero_of_false _ _ _ (fun x h ↦ by
        have h1 := h.2.2; simp [spinorSet2_apply] at h1),
        monomialMat_eq_zero_of_false _ _ _ (fun x h ↦ by
        have h1 := h.2.1; simp [spinorSet2_apply, show ¬(k = 0) by omega] at h1), sub_self]
    · rw [monomialMat_sub_same]
      · refine monomialMat_eq_zero _ _ _ fun x hx ↦ ?_
        rcases hx with ⟨⟨hxk, hxk1⟩, hx0, hxj⟩
        have hc : spinorCount r (spinorSet2 r k (k + 1) true false x) 1 j =
            spinorCount r x 1 j := by
          by_cases hlt : k + 1 < j
          · exact spinorCount_swap_inside x true false hk1 hlt hklast (by simp [hxk, hxk1])
          · exact spinorCount_set2_outside x true false (Or.inr (by omega)) (Or.inr (by omega))
        rw [hc]; ring
      · intro x
        simp only [spinorSet2_apply, show ¬(0 = k) by omega, show ¬(0 = k + 1) by omega,
          show ¬(j = k) by omega, show ¬(j = k + 1) by omega, show ¬(k = 0) by omega,
          show ¬(k = j) by omega, show ¬(k + 1 = 0) by omega, show ¬(k + 1 = j) by omega,
          ↓reduceIte]
        tauto
      · intro x _; funext a; simp only [spinorSet2_apply]
        by_cases h0 : a.1 = 0 <;> by_cases hj' : a.1 = j <;>
          by_cases hk' : a.1 = k <;> by_cases hk1' : a.1 = k + 1 <;> simp_all
  · have hkeq : k = r - 1 := by omega
    subst hkeq
    rw [soOddE_spinor_last s (by omega), monomialMat_mul, monomialMat_mul]
    by_cases hjeq : j = r - 1
    · subst hjeq
      rw [monomialMat_eq_zero_of_false _ _ _ (fun x h ↦ by
        have h1 := h.2.2; simp [spinorSet_apply] at h1),
        monomialMat_eq_zero_of_false _ _ _ (fun x h ↦ by
        have h1 := h.2; simp [spinorSet2_apply, show ¬(r - 1 = 0) by omega] at h1), sub_self]
    · rw [monomialMat_sub_same]
      · refine monomialMat_eq_zero _ _ _ fun x _ ↦ ?_
        rw [spinorCount_set_outside x true (Or.inr (by omega))]; ring
      · intro x
        simp only [spinorSet_apply, spinorSet2_apply, show ¬(0 = r - 1) by omega,
          show ¬(j = r - 1) by omega, show ¬(r - 1 = 0) by omega, show ¬(r - 1 = j) by omega,
          ↓reduceIte]
        tauto
      · intro x _; funext a; simp only [spinorSet_apply, spinorSet2_apply]
        by_cases h0 : a.1 = 0 <;> by_cases hj' : a.1 = j <;>
          by_cases hk' : a.1 = r - 1 <;> simp_all; omega

lemma spinorFs0_comm_e_lt {r k : ℕ} (s : Rˣ) (hk1 : 1 ≤ k) (hkr : k + 1 < r) :
    qComm (1 : R) (spinorFs r R s 0) (soOddE (SoOddQMod.spinor r R s) k) = 0 := by
  rw [qComm_def, one_smul, spinorFs_of_lt s (by omega), soOddE_spinor_lt s hkr,
    monomialMat_mul, monomialMat_mul, monomialMat_sub_same]
  · refine monomialMat_eq_zero _ _ _ fun x hx ↦ ?_
    rw [spinorCount_swap_inside x true false hk1 hkr hkr (by simp [hx.1.1, hx.1.2])]; ring
  · intro x
    simp only [spinorSet_apply, spinorSet2_apply, show ¬(0 = k) by omega,
      show ¬(0 = k + 1) by omega, show ¬(k = 0) by omega, show ¬(k + 1 = 0) by omega, ↓reduceIte]
    tauto
  · intro x _; funext a; simp only [spinorSet_apply, spinorSet2_apply]
    by_cases h0 : a.1 = 0 <;> by_cases hk' : a.1 = k <;>
      by_cases hk1' : a.1 = k + 1 <;> simp_all; omega

lemma spinorFs0_mul_e_last {r : ℕ} (s : Rˣ) (hr : 2 ≤ r) :
    spinorFs r R s 0 * soOddE (SoOddQMod.spinor r R s) (r - 1) =
      -((s ^ 4 : Rˣ) : R) • spinorFm r R s 0 (r - 1) := by
  rw [spinorFs_of_lt s (by omega), soOddE_spinor_last s (by omega),
    spinorFm_of_lt s (by omega) (by omega), monomialMat_mul, smul_monomialMat]
  refine monomialMat_congr ?_ ?_ ?_
  · intro x
    simp only [spinorSet_apply, show ¬(0 = r - 1) by omega, ↓reduceIte]
    tauto
  · intro x _; funext a; simp only [spinorSet_apply, spinorSet2_apply]
  · intro x _
    have hsplit : spinorCount r (spinorSet r (r - 1) true x) 1 r =
        spinorCount r x 1 (r - 1) + 1 := by
      rw [spinorCount_last _ (by omega), spinorCount_set_outside x true (Or.inr le_rfl)]
      simp [spinorSet_apply]
    rw [hsplit, spinorJW_succ, mul_one]

lemma e_last_mul_spinorFs0 {r : ℕ} (s : Rˣ) (hr : 2 ≤ r) :
    soOddE (SoOddQMod.spinor r R s) (r - 1) * spinorFs r R s 0 = spinorFm r R s 0 (r - 1) := by
  rw [spinorFs_of_lt s (by omega), soOddE_spinor_last s (by omega),
    spinorFm_of_lt s (by omega) (by omega), monomialMat_mul]
  refine monomialMat_congr ?_ ?_ ?_
  · intro x; simp [spinorSet_apply, show ¬(r - 1 = 0) by omega]
  · intro x _; funext a; simp only [spinorSet_apply, spinorSet2_apply]
    by_cases h0 : a.1 = 0 <;> by_cases hl : a.1 = r - 1 <;> simp_all; omega
  · intro x hx
    simp only [spinorSet_apply, show ¬(r - 1 = 0) by omega, ↓reduceIte] at hx
    rw [spinorCount_last x (by omega), hx.2]
    simp

lemma spinorFpHat0_comm_e_eq {r k : ℕ} (s : Rˣ) (hk1 : 1 ≤ k) (hkr : k + 1 < r) :
    qComm (1 : R) (spinorFpHat r R s 0 k) (soOddE (SoOddQMod.spinor r R s) k) =
      -(spinorFpHat r R s 0 (k + 1) * soOddKInv (SoOddQMod.spinor r R s) k) := by
  rw [qComm_def, one_smul, spinorFpHat_of_lt s (by omega) (by omega),
    spinorFpHat_of_lt s (by omega) hkr, soOddE_spinor_lt s hkr, soOddKInv_spinor_lt s hkr,
    monomialMat_mul, monomialMat_mul, monomialMat_mul_diagonal, neg_monomialMat]
  refine monomialMat_sub_of_disjoint ?_ ?_ ?_ ?_
  · intro x ⟨⟨⟨hxk1, _⟩, _⟩, ⟨⟨_, hxk2⟩, _⟩⟩; exact Bool.noConfusion (hxk1.symm.trans hxk2)
  · intro x
    simp only [spinorSet2_apply, show ¬(0 = k) by omega, show ¬(0 = k + 1) by omega,
      show ¬(k = 0) by omega, show ¬(k + 1 = 0) by omega, show ¬(k + 1 = k) by omega, ↓reduceIte]
    cases hx0 : x ⟨0, by omega⟩ <;> cases hxk : x ⟨k, by omega⟩ <;> cases hxk1 : x ⟨k + 1, hkr⟩ <;>
      simp
  · intro x ⟨⟨hxk, hxk1⟩, hx0, _⟩
    simp only [spinorSet2_apply, show ¬(0 = k) by omega, show ¬(0 = k + 1) by omega,
      ↓reduceIte] at hx0
    refine ⟨?_, ?_⟩
    · funext a; simp only [spinorSet2_apply]
      by_cases h0 : a.1 = 0
      · simp [h0]
      · by_cases hk' : a.1 = k
        · simp only [hk', show ¬(k = 0) by omega, show ¬(k = k + 1) by omega, ↓reduceIte]
          exact ((congrArg x (Fin.ext hk')).trans hxk).symm
        · by_cases hk1' : a.1 = k + 1
          · simp [hk1']
          · simp [h0, hk', hk1']
    · rw [spinorCount_set2_outside x true false (Or.inr le_rfl) (Or.inr (by omega)),
        spinorCount_succ_right x hk1 (by omega), hxk]
      simp only [hxk1, reduceCtorEq, ↓reduceIte, add_zero, mul_one]
      rw [show spinorCount r x 1 k + (r - 1 - k) = (spinorCount r x 1 k + (r - 1 - (k + 1))) + 1
        by omega, spinorJW_succ]
      ring
  · intro x ⟨⟨hx0, hxk⟩, _, hxk1⟩
    simp only [spinorSet2_apply, show ¬(k + 1 = 0) by omega, show ¬(k + 1 = k) by omega,
      ↓reduceIte] at hxk1
    refine ⟨?_, ?_⟩
    · funext a; simp only [spinorSet2_apply]
      by_cases h0 : a.1 = 0
      · simp [h0, show ¬(0 = k) by omega]
      · by_cases hk' : a.1 = k
        · simp only [hk', show ¬(k = 0) by omega, show ¬(k = k + 1) by omega, ↓reduceIte]
          exact ((congrArg x (Fin.ext hk')).trans hxk).symm
        · by_cases hk1' : a.1 = k + 1
          · simp [hk1']
          · simp [h0, hk', hk1']
    · rw [spinorCount_succ_right x hk1 (by omega), hxk]
      simp only [hxk1, ↓reduceIte, one_mul]
      rw [show spinorCount r x 1 k + 1 + (r - 1 - (k + 1)) = spinorCount r x 1 k + (r - 1 - k)
        by omega]
      ring

lemma spinorFpHat0_comm_e_last {r : ℕ} (s : Rˣ) (hr : 2 ≤ r) :
    qComm (1 : R) (spinorFpHat r R s 0 (r - 1)) (soOddE (SoOddQMod.spinor r R s) (r - 1)) =
      ((s⁻¹ ^ 2 : Rˣ) : R) • (spinorFs r R s 0 * soOddKInv (SoOddQMod.spinor r R s) (r - 1)) := by
  rw [qComm_def, one_smul, spinorFpHat_of_lt s (by omega) (by omega), spinorFs_of_lt s (by omega),
    soOddE_spinor_last s (by omega), soOddKInv_spinor_last s (by omega),
    monomialMat_mul, monomialMat_mul, monomialMat_mul_diagonal, smul_monomialMat]
  have hs2 : ((s⁻¹ ^ 2 : Rˣ) : R) * ((s ^ 2 : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← Units.val_one]; congr 1; rw [inv_pow, inv_mul_cancel]
  have hs4 : ((s⁻¹ ^ 2 : Rˣ) : R) * (-((s ^ 4 : Rˣ) : R) * ((s⁻¹ ^ 2 : Rˣ) : R)) = -1 := by
    have h4 : ((s⁻¹ ^ 2 : Rˣ) : R) * ((s⁻¹ ^ 2 : Rˣ) : R) * ((s ^ 4 : Rˣ) : R) = 1 := by
      rw [← Units.val_mul, ← Units.val_mul, ← Units.val_one]; congr 1
      rw [← pow_add, show (2 : ℕ) + 2 = 4 by rfl, inv_pow, inv_mul_cancel]
    calc ((s⁻¹ ^ 2 : Rˣ) : R) * (-((s ^ 4 : Rˣ) : R) * ((s⁻¹ ^ 2 : Rˣ) : R))
        = -(((s⁻¹ ^ 2 : Rˣ) : R) * ((s⁻¹ ^ 2 : Rˣ) : R) * ((s ^ 4 : Rˣ) : R)) := by ring
      _ = -1 := by rw [h4]
  refine monomialMat_sub_of_disjoint ?_ ?_ ?_ ?_
  · intro x ⟨⟨hx1, _⟩, ⟨⟨_, hx2⟩, _⟩⟩; exact Bool.noConfusion (hx1.symm.trans hx2)
  · intro x
    simp only [spinorSet_apply, spinorSet2_apply, show ¬(0 = r - 1) by omega,
      show ¬(r - 1 = 0) by omega, ↓reduceIte]
    cases hx0 : x ⟨0, by omega⟩ <;> cases hxl : x ⟨r - 1, by omega⟩ <;> simp
  · intro x ⟨hxl, hx0, _⟩
    simp only [spinorSet_apply, show ¬(0 = r - 1) by omega, ↓reduceIte] at hx0
    refine ⟨?_, ?_⟩
    · funext a; simp only [spinorSet_apply, spinorSet2_apply]
      by_cases h0 : a.1 = 0
      · simp [h0]
      · by_cases hl : a.1 = r - 1
        · simp only [hl, show ¬(r - 1 = 0) by omega, ↓reduceIte]
          exact ((congrArg x (Fin.ext hl)).trans hxl).symm
        · simp [h0, hl]
    · rw [spinorCount_set_outside x true (Or.inr le_rfl), spinorCount_last x (by omega), hxl]
      simp only [Nat.sub_self, add_zero, reduceCtorEq, ↓reduceIte, mul_one]
      calc spinorJW s (spinorCount r x 1 (r - 1))
          = (((s⁻¹ ^ 2 : Rˣ) : R) * ((s ^ 2 : Rˣ) : R)) *
              spinorJW s (spinorCount r x 1 (r - 1)) := by rw [hs2, one_mul]
        _ = ((s⁻¹ ^ 2 : Rˣ) : R) *
              (spinorJW s (spinorCount r x 1 (r - 1)) * ((s ^ 2 : Rˣ) : R)) := by ring
  · intro x ⟨⟨hx0, hxl⟩, _⟩
    refine ⟨?_, ?_⟩
    · funext a; simp only [spinorSet_apply, spinorSet2_apply]
      by_cases h0 : a.1 = 0
      · simp [h0, show ¬(0 = r - 1) by omega]
      · by_cases hl : a.1 = r - 1
        · simp only [hl, show ¬(r - 1 = 0) by omega, ↓reduceIte]
          exact ((congrArg x (Fin.ext hl)).trans hxl).symm
        · simp [h0, hl]
    · rw [spinorCount_last x (by omega), hxl]
      simp only [Nat.sub_self, add_zero, ↓reduceIte, one_mul]
      rw [spinorJW_succ]
      calc -spinorJW s (spinorCount r x 1 (r - 1))
          = (-1 : R) * spinorJW s (spinorCount r x 1 (r - 1)) := by ring
        _ = (((s⁻¹ ^ 2 : Rˣ) : R) * (-((s ^ 4 : Rˣ) : R) * ((s⁻¹ ^ 2 : Rˣ) : R))) *
              spinorJW s (spinorCount r x 1 (r - 1)) := by rw [hs4]
        _ = ((s⁻¹ ^ 2 : Rˣ) : R) *
              (-((s ^ 4 : Rˣ) : R) * spinorJW s (spinorCount r x 1 (r - 1)) *
                ((s⁻¹ ^ 2 : Rˣ) : R)) := by ring

lemma spinorFpHat0_comm_e_ne {r j k : ℕ} (s : Rˣ) (hj1 : 1 ≤ j) (hjr : j < r)
    (hk1 : 1 ≤ k) (hkr : k < r) (hne : k ≠ j) :
    qComm (1 : R) (spinorFpHat r R s 0 j) (soOddE (SoOddQMod.spinor r R s) k) = 0 := by
  rw [qComm_def, one_smul, spinorFpHat_of_lt s (by omega) hjr]
  by_cases hklast : k + 1 < r
  · rw [soOddE_spinor_lt s hklast, monomialMat_mul, monomialMat_mul]
    by_cases hkj : k + 1 = j
    · subst hkj
      rw [monomialMat_eq_zero_of_false _ _ _ (fun x h ↦ by
        have h1 := h.2.2; simp [spinorSet2_apply] at h1),
        monomialMat_eq_zero_of_false _ _ _ (fun x h ↦ by
        have h1 := h.2.2; simp [spinorSet2_apply] at h1), sub_self]
    · rw [monomialMat_sub_same]
      · refine monomialMat_eq_zero _ _ _ fun x hx ↦ ?_
        rcases hx with ⟨⟨hxk, hxk1⟩, _⟩
        have hc : spinorCount r (spinorSet2 r k (k + 1) true false x) 1 j =
            spinorCount r x 1 j := by
          by_cases hlt : k + 1 < j
          · exact spinorCount_swap_inside x true false hk1 hlt hklast (by simp [hxk, hxk1])
          · exact spinorCount_set2_outside x true false (Or.inr (by omega)) (Or.inr (by omega))
        rw [hc]; ring
      · intro x
        simp only [spinorSet2_apply, show ¬(0 = k) by omega, show ¬(0 = k + 1) by omega,
          show ¬(j = k) by omega, show ¬(j = k + 1) by omega, show ¬(k = 0) by omega,
          show ¬(k = j) by omega, show ¬(k + 1 = 0) by omega, show ¬(k + 1 = j) by omega,
          ↓reduceIte]
        tauto
      · intro x _; funext a; simp only [spinorSet2_apply]
        by_cases h0 : a.1 = 0 <;> by_cases hj' : a.1 = j <;>
          by_cases hk' : a.1 = k <;> by_cases hk1' : a.1 = k + 1 <;> simp_all
  · have hkeq : k = r - 1 := by omega
    subst hkeq
    rw [soOddE_spinor_last s (by omega), monomialMat_mul, monomialMat_mul, monomialMat_sub_same]
    · refine monomialMat_eq_zero _ _ _ fun x _ ↦ ?_
      rw [spinorCount_set_outside x true (Or.inr (by omega))]; ring
    · intro x
      simp only [spinorSet_apply, spinorSet2_apply, show ¬(0 = r - 1) by omega,
        show ¬(j = r - 1) by omega, show ¬(r - 1 = 0) by omega, show ¬(r - 1 = j) by omega,
        ↓reduceIte]
      tauto
    · intro x _; funext a; simp only [spinorSet_apply, spinorSet2_apply]
      by_cases h0 : a.1 = 0 <;> by_cases hj' : a.1 = j <;>
        by_cases hk' : a.1 = r - 1 <;> simp_all; omega

lemma f_qComm_spinorFm0_eq {r k : ℕ} (s : Rˣ) (hk1 : 1 ≤ k) (hkr : k + 1 < r) :
    qComm ((s ^ 4 : Rˣ) : R) (soOddF (SoOddQMod.spinor r R s) k) (spinorFm r R s 0 k) =
      spinorFm r R s 0 (k + 1) := by
  rw [qComm_def, soOddF_spinor_lt s hkr, spinorFm_of_lt s (by omega) (by omega),
    spinorFm_of_lt s (by omega) hkr, monomialMat_mul, monomialMat_mul, smul_monomialMat]
  refine monomialMat_sub_of_disjoint ?_ ?_ ?_ ?_
  · intro x ⟨⟨⟨_, hxk1⟩, _⟩, ⟨⟨hxk2, _⟩, _⟩⟩; exact Bool.noConfusion (hxk1.symm.trans hxk2)
  · intro x
    simp only [spinorSet2_apply, show ¬(0 = k) by omega, show ¬(0 = k + 1) by omega,
      show ¬(k = 0) by omega, show ¬(k + 1 = 0) by omega, show ¬(k + 1 = k) by omega, ↓reduceIte]
    cases hx0 : x ⟨0, by omega⟩ <;> cases hxk : x ⟨k, by omega⟩ <;> cases hxk1 : x ⟨k + 1, hkr⟩ <;>
      simp
  · intro x ⟨⟨hx0, hxk⟩, _, hxk1⟩
    simp only [spinorSet2_apply, show ¬(k + 1 = 0) by omega, show ¬(k + 1 = k) by omega,
      ↓reduceIte] at hxk1
    refine ⟨?_, ?_⟩
    · funext a; simp only [spinorSet2_apply]
      by_cases h0 : a.1 = 0
      · simp [h0, show ¬(0 = k) by omega]
      · by_cases hk' : a.1 = k
        · simp only [hk', show ¬(k = 0) by omega, show ¬(k = k + 1) by omega, ↓reduceIte]
          exact ((congrArg x (Fin.ext hk')).trans hxk).symm
        · by_cases hk1' : a.1 = k + 1
          · simp [hk1']
          · simp [h0, hk', hk1']
    · rw [spinorCount_succ_right x hk1 (by omega), hxk]; simp
  · intro x ⟨⟨hxk, hxk1⟩, hx0, _⟩
    simp only [spinorSet2_apply, show ¬(0 = k) by omega, show ¬(0 = k + 1) by omega,
      ↓reduceIte] at hx0
    refine ⟨?_, ?_⟩
    · funext a; simp only [spinorSet2_apply]
      by_cases h0 : a.1 = 0
      · simp [h0]
      · by_cases hk' : a.1 = k
        · simp only [hk', show ¬(k = 0) by omega, show ¬(k = k + 1) by omega, ↓reduceIte]
          exact ((congrArg x (Fin.ext hk')).trans hxk).symm
        · by_cases hk1' : a.1 = k + 1
          · simp [hk1']
          · simp [h0, hk', hk1']
    · rw [spinorCount_set2_outside x false true (Or.inr le_rfl) (Or.inr (by omega)),
        spinorCount_succ_right x hk1 (by omega), hxk]
      simp only [↓reduceIte, mul_one]
      rw [spinorJW_succ]; ring

lemma f_qComm_spinorFm0_last {r : ℕ} (s : Rˣ) (hr : 2 ≤ r) :
    qComm ((s ^ 4 : Rˣ) : R) (soOddF (SoOddQMod.spinor r R s) (r - 1))
      (spinorFm r R s 0 (r - 1)) = spinorFs r R s 0 := by
  rw [qComm_def, soOddF_spinor_last s (by omega), spinorFm_of_lt s (by omega) (by omega),
    spinorFs_of_lt s (by omega), monomialMat_mul, monomialMat_mul, smul_monomialMat]
  refine monomialMat_sub_of_disjoint ?_ ?_ ?_ ?_
  · intro x ⟨⟨⟨_, hxl1⟩, _⟩, ⟨hxl2, _⟩⟩; exact Bool.noConfusion (hxl1.symm.trans hxl2)
  · intro x
    simp only [spinorSet_apply, spinorSet2_apply, show ¬(0 = r - 1) by omega,
      show ¬(r - 1 = 0) by omega, ↓reduceIte]
    cases hx0 : x ⟨0, by omega⟩ <;> cases hxl : x ⟨r - 1, by omega⟩ <;> simp
  · intro x ⟨⟨hx0, hxl⟩, _⟩
    refine ⟨?_, ?_⟩
    · funext a; simp only [spinorSet_apply, spinorSet2_apply]
      by_cases h0 : a.1 = 0
      · simp [h0, show ¬(0 = r - 1) by omega]
      · by_cases hl : a.1 = r - 1
        · simp only [hl, show ¬(r - 1 = 0) by omega, ↓reduceIte]
          exact ((congrArg x (Fin.ext hl)).trans hxl).symm
        · simp [h0, hl]
    · rw [spinorCount_last x (by omega), hxl]; simp
  · intro x ⟨hxl, hx0, _⟩
    simp only [spinorSet_apply, show ¬(0 = r - 1) by omega, ↓reduceIte] at hx0
    refine ⟨?_, ?_⟩
    · funext a; simp only [spinorSet_apply, spinorSet2_apply]
      by_cases h0 : a.1 = 0
      · simp [h0]
      · by_cases hl : a.1 = r - 1
        · simp only [hl, show ¬(r - 1 = 0) by omega, ↓reduceIte]
          exact ((congrArg x (Fin.ext hl)).trans hxl).symm
        · simp [h0, hl]
    · rw [spinorCount_set_outside x false (Or.inr le_rfl), spinorCount_last x (by omega), hxl]
      simp only [↓reduceIte, mul_one]
      rw [spinorJW_succ]; ring

lemma spinorFm0_mul_f_pred {r k : ℕ} (s : Rˣ) (hk1 : 1 ≤ k) (hkr : k + 1 < r) :
    spinorFm r R s 0 (k + 1) * soOddF (SoOddQMod.spinor r R s) k = 0 := by
  rw [spinorFm_of_lt s (by omega) hkr, soOddF_spinor_lt s hkr, monomialMat_mul]
  exact monomialMat_eq_zero_of_false _ _ _ fun x h ↦ by
    have h1 := h.2.2; simp [spinorSet2_apply] at h1

lemma f_mul_spinorFm0_pred {r k : ℕ} (s : Rˣ) (hk1 : 1 ≤ k) (hkr : k + 1 < r) :
    soOddF (SoOddQMod.spinor r R s) k * spinorFm r R s 0 (k + 1) = 0 := by
  rw [spinorFm_of_lt s (by omega) hkr, soOddF_spinor_lt s hkr, monomialMat_mul]
  exact monomialMat_eq_zero_of_false _ _ _ fun x h ↦ by
    have h1 := h.2.2; simp [spinorSet2_apply] at h1

lemma spinorFm0_comm_f_ne {r j k : ℕ} (s : Rˣ) (hj1 : 1 ≤ j) (hjr : j < r)
    (hk1 : 1 ≤ k) (hkr : k < r) (hne1 : k ≠ j) (hne2 : k + 1 ≠ j) :
    qComm (1 : R) (spinorFm r R s 0 j) (soOddF (SoOddQMod.spinor r R s) k) = 0 := by
  rw [qComm_def, one_smul, spinorFm_of_lt s (by omega) hjr]
  by_cases hklast : k + 1 < r
  · rw [soOddF_spinor_lt s hklast, monomialMat_mul, monomialMat_mul, monomialMat_sub_same]
    · refine monomialMat_eq_zero _ _ _ fun x hx ↦ ?_
      have hc : spinorCount r (spinorSet2 r k (k + 1) false true x) 1 j = spinorCount r x 1 j := by
        by_cases hlt : k + 1 < j
        · exact spinorCount_swap_inside x false true hk1 hlt hklast (by simp [hx.1.1, hx.1.2])
        · exact spinorCount_set2_outside x false true (Or.inr (by omega)) (Or.inr (by omega))
      rw [hc]; ring
    · intro x
      simp only [spinorSet2_apply, show ¬(0 = k) by omega, show ¬(0 = k + 1) by omega,
        show ¬(j = k) by omega, show ¬(j = k + 1) by omega, show ¬(k = 0) by omega,
        show ¬(k = j) by omega, show ¬(k + 1 = 0) by omega, show ¬(k + 1 = j) by omega, ↓reduceIte]
      tauto
    · intro x _; funext a; simp only [spinorSet2_apply]
      by_cases h0 : a.1 = 0 <;> by_cases hj' : a.1 = j <;>
        by_cases hk' : a.1 = k <;> by_cases hk1' : a.1 = k + 1 <;> simp_all
  · have hkeq : k = r - 1 := by omega
    subst hkeq
    rw [soOddF_spinor_last s (by omega), monomialMat_mul, monomialMat_mul, monomialMat_sub_same]
    · refine monomialMat_eq_zero _ _ _ fun x _ ↦ ?_
      rw [spinorCount_set_outside x false (Or.inr (by omega))]; ring
    · intro x
      simp only [spinorSet_apply, spinorSet2_apply, show ¬(0 = r - 1) by omega,
        show ¬(j = r - 1) by omega, show ¬(r - 1 = 0) by omega, show ¬(r - 1 = j) by omega,
        ↓reduceIte]
      tauto
    · intro x _; funext a; simp only [spinorSet_apply, spinorSet2_apply]
      by_cases h0 : a.1 = 0 <;> by_cases hj' : a.1 = j <;>
        by_cases hk' : a.1 = r - 1 <;> simp_all

lemma spinorFs0_comm_f_lt {r k : ℕ} (s : Rˣ) (hk1 : 1 ≤ k) (hkr : k + 1 < r) :
    qComm (1 : R) (spinorFs r R s 0) (soOddF (SoOddQMod.spinor r R s) k) = 0 := by
  rw [qComm_def, one_smul, spinorFs_of_lt s (by omega), soOddF_spinor_lt s hkr,
    monomialMat_mul, monomialMat_mul, monomialMat_sub_same]
  · refine monomialMat_eq_zero _ _ _ fun x hx ↦ ?_
    rw [spinorCount_swap_inside x false true hk1 hkr hkr (by simp [hx.1.1, hx.1.2])]; ring
  · intro x
    simp only [spinorSet_apply, spinorSet2_apply, show ¬(0 = k) by omega,
      show ¬(0 = k + 1) by omega, show ¬(k = 0) by omega, show ¬(k + 1 = 0) by omega, ↓reduceIte]
    tauto
  · intro x _; funext a; simp only [spinorSet_apply, spinorSet2_apply]
    by_cases h0 : a.1 = 0 <;> by_cases hk' : a.1 = k <;>
      by_cases hk1' : a.1 = k + 1 <;> simp_all

lemma f_last_mul_spinorFs0 {r : ℕ} (s : Rˣ) (hr : 2 ≤ r) :
    soOddF (SoOddQMod.spinor r R s) (r - 1) * spinorFs r R s 0 =
      -((s ^ 4 : Rˣ) : R) • spinorFpHat r R s 0 (r - 1) := by
  rw [soOddF_spinor_last s (by omega), spinorFs_of_lt s (by omega),
    spinorFpHat_of_lt s (by omega) (by omega), monomialMat_mul, smul_monomialMat]
  refine monomialMat_congr ?_ ?_ ?_
  · intro x; simp [spinorSet_apply, show ¬(r - 1 = 0) by omega]
  · intro x _; funext a; simp only [spinorSet_apply, spinorSet2_apply]
    by_cases h0 : a.1 = 0 <;> by_cases hl : a.1 = r - 1 <;> simp_all
  · intro x hx
    simp only [spinorSet_apply, show ¬(r - 1 = 0) by omega, ↓reduceIte] at hx
    rw [spinorCount_last x (by omega), hx.2]
    simp [spinorJW_succ]

lemma spinorFs0_mul_f_last {r : ℕ} (s : Rˣ) (hr : 2 ≤ r) :
    spinorFs r R s 0 * soOddF (SoOddQMod.spinor r R s) (r - 1) = spinorFpHat r R s 0 (r - 1) := by
  rw [soOddF_spinor_last s (by omega), spinorFs_of_lt s (by omega),
    spinorFpHat_of_lt s (by omega) (by omega), monomialMat_mul]
  refine monomialMat_congr ?_ ?_ ?_
  · intro x; simp only [spinorSet_apply, show ¬(0 = r - 1) by omega, ↓reduceIte]; tauto
  · intro x _; funext a; simp only [spinorSet_apply, spinorSet2_apply]
  · intro x _
    rw [spinorCount_last _ (by omega), spinorCount_set_outside x false (Or.inr le_rfl)]
    simp [spinorSet_apply]

lemma f_qComm_spinorFpHat0_eq {r k : ℕ} (s : Rˣ) (hk1 : 1 ≤ k) (hkr : k + 1 < r) :
    qComm ((s ^ 4 : Rˣ) : R) (soOddF (SoOddQMod.spinor r R s) k) (spinorFpHat r R s 0 (k + 1)) =
      spinorFpHat r R s 0 k := by
  rw [qComm_def, soOddF_spinor_lt s hkr, spinorFpHat_of_lt s (by omega) hkr,
    spinorFpHat_of_lt s (by omega) (by omega), monomialMat_mul, monomialMat_mul, smul_monomialMat]
  refine monomialMat_sub_of_disjoint ?_ ?_ ?_ ?_
  · intro x ⟨⟨⟨_, hx1⟩, _⟩, ⟨⟨_, hx2⟩, _⟩⟩; exact Bool.noConfusion (hx1.symm.trans hx2)
  · intro x
    simp only [spinorSet2_apply, show ¬(0 = k) by omega, show ¬(0 = k + 1) by omega,
      show ¬(k = 0) by omega, show ¬(k + 1 = 0) by omega, show ¬(k + 1 = k) by omega, ↓reduceIte]
    cases hx0 : x ⟨0, by omega⟩ <;> cases hxk : x ⟨k, by omega⟩ <;> cases hxk1 : x ⟨k + 1, hkr⟩ <;>
      simp
  · intro x ⟨⟨hx0, hxk1⟩, hxk, _⟩
    simp only [spinorSet2_apply, show ¬(k = 0) by omega, show ¬(k = k + 1) by omega,
      ↓reduceIte] at hxk
    refine ⟨?_, ?_⟩
    · funext a; simp only [spinorSet2_apply]
      by_cases h0 : a.1 = 0
      · simp [h0, show ¬(0 = k) by omega]
      · by_cases hk' : a.1 = k
        · simp [hk', show ¬(k = 0) by omega]
        · by_cases hk1' : a.1 = k + 1
          · simp only [hk1', show ¬(k + 1 = 0) by omega, show ¬(k + 1 = k) by omega, ↓reduceIte]
            exact ((congrArg x (Fin.ext hk1')).trans hxk1).symm
          · simp [h0, hk', hk1']
    · rw [spinorCount_succ_right x hk1 (by omega), hxk, one_mul]
      simp only [zero_add, ↓reduceIte]
      congr 1; omega
  · intro x ⟨⟨hxk, hxk1⟩, hx0, _⟩
    simp only [spinorSet2_apply, show ¬(0 = k) by omega, show ¬(0 = k + 1) by omega,
      ↓reduceIte] at hx0
    refine ⟨?_, ?_⟩
    · funext a; simp only [spinorSet2_apply]
      by_cases h0 : a.1 = 0
      · simp [h0]
      · by_cases hk' : a.1 = k
        · simp [hk']
        · by_cases hk1' : a.1 = k + 1
          · simp only [hk1', show ¬(k + 1 = 0) by omega, show ¬(k + 1 = k) by omega, ↓reduceIte]
            exact ((congrArg x (Fin.ext hk1')).trans hxk1).symm
          · simp [h0, hk', hk1']
    · rw [spinorCount_succ_right _ hk1 (by omega),
        spinorCount_set2_outside x false true (Or.inr le_rfl) (Or.inr (by omega))]
      simp only [spinorSet2_apply, ↓reduceIte, reduceCtorEq, add_zero, mul_one]
      rw [show spinorCount r x 1 k + (r - 1 - k) = (spinorCount r x 1 k + (r - 1 - (k + 1))) + 1
        by omega, spinorJW_succ]
      ring

lemma spinorFpHat0_mul_f_self {r k : ℕ} (s : Rˣ) (hk1 : 1 ≤ k) (hkr : k < r) :
    spinorFpHat r R s 0 k * soOddF (SoOddQMod.spinor r R s) k = 0 := by
  rw [spinorFpHat_of_lt s (by omega) hkr]
  by_cases hklast : k + 1 < r
  · rw [soOddF_spinor_lt s hklast, monomialMat_mul]
    exact monomialMat_eq_zero_of_false _ _ _ fun x h ↦ by
      have h1 := h.2.2; simp [spinorSet2_apply] at h1
  · have hkeq : k = r - 1 := by omega
    subst hkeq
    rw [soOddF_spinor_last s (by omega), monomialMat_mul]
    exact monomialMat_eq_zero_of_false _ _ _ fun x h ↦ by
      have h1 := h.2.2; simp [spinorSet_apply] at h1

lemma f_mul_spinorFpHat0_self {r k : ℕ} (s : Rˣ) (hk1 : 1 ≤ k) (hkr : k < r) :
    soOddF (SoOddQMod.spinor r R s) k * spinorFpHat r R s 0 k = 0 := by
  rw [spinorFpHat_of_lt s (by omega) hkr]
  by_cases hklast : k + 1 < r
  · rw [soOddF_spinor_lt s hklast, monomialMat_mul]
    exact monomialMat_eq_zero_of_false _ _ _ fun x h ↦ by
      have h1 := h.2.1; simp [spinorSet2_apply, show ¬(k = 0) by omega] at h1
  · have hkeq : k = r - 1 := by omega
    subst hkeq
    rw [soOddF_spinor_last s (by omega), monomialMat_mul]
    exact monomialMat_eq_zero_of_false _ _ _ fun x h ↦ by
      have h1 := h.2; simp [spinorSet2_apply, show ¬(r - 1 = 0) by omega] at h1

lemma spinorFpHat0_comm_f_ne {r j k : ℕ} (s : Rˣ) (hj1 : 1 ≤ j) (hjr : j < r)
    (hk1 : 1 ≤ k) (hkr : k < r) (hne1 : k ≠ j) (hne2 : k + 1 ≠ j) :
    qComm (1 : R) (spinorFpHat r R s 0 j) (soOddF (SoOddQMod.spinor r R s) k) = 0 := by
  rw [qComm_def, one_smul, spinorFpHat_of_lt s (by omega) hjr]
  by_cases hklast : k + 1 < r
  · rw [soOddF_spinor_lt s hklast, monomialMat_mul, monomialMat_mul, monomialMat_sub_same]
    · refine monomialMat_eq_zero _ _ _ fun x hx ↦ ?_
      have hc : spinorCount r (spinorSet2 r k (k + 1) false true x) 1 j = spinorCount r x 1 j := by
        by_cases hlt : k + 1 < j
        · exact spinorCount_swap_inside x false true hk1 hlt hklast (by simp [hx.1.1, hx.1.2])
        · exact spinorCount_set2_outside x false true (Or.inr (by omega)) (Or.inr (by omega))
      rw [hc]; ring
    · intro x
      simp only [spinorSet2_apply, show ¬(0 = k) by omega, show ¬(0 = k + 1) by omega,
        show ¬(j = k) by omega, show ¬(j = k + 1) by omega, show ¬(k = 0) by omega,
        show ¬(k = j) by omega, show ¬(k + 1 = 0) by omega, show ¬(k + 1 = j) by omega, ↓reduceIte]
      tauto
    · intro x _; funext a; simp only [spinorSet2_apply]
      by_cases h0 : a.1 = 0 <;> by_cases hj' : a.1 = j <;>
        by_cases hk' : a.1 = k <;> by_cases hk1' : a.1 = k + 1 <;> simp_all
  · have hkeq : k = r - 1 := by omega
    subst hkeq
    rw [soOddF_spinor_last s (by omega), monomialMat_mul, monomialMat_mul, monomialMat_sub_same]
    · refine monomialMat_eq_zero _ _ _ fun x _ ↦ ?_
      rw [spinorCount_set_outside x false (Or.inr (by omega))]; ring
    · intro x
      simp only [spinorSet_apply, spinorSet2_apply, show ¬(0 = r - 1) by omega,
        show ¬(j = r - 1) by omega, show ¬(r - 1 = 0) by omega, show ¬(r - 1 = j) by omega,
        ↓reduceIte]
      tauto
    · intro x _; funext a; simp only [spinorSet_apply, spinorSet2_apply]
      by_cases h0 : a.1 = 0 <;> by_cases hj' : a.1 = j <;>
        by_cases hk' : a.1 = r - 1 <;> simp_all

end Block0SpinorComm

end CategoryTheory

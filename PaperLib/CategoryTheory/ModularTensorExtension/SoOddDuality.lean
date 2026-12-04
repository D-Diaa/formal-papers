/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddTensor

/-!
# Equivariant Spinor Self-Duality and Pivotal Traces

This file constructs:
1. The equivariant self-duality pairing $(\varepsilon_S, \eta_S)$ on the quantum spinor module $S$.
2. Nested self-duality $(\varepsilon_n, \eta_n)$ on $S^{\otimes n}$ with explicit matrix entries,
   zigzag identities, and tensor-addition compatibility.
3. The right-dual mate $f^\vee$ on spinor powers, double-mate naturality for the scalar pivotal
   isomorphism $p_n = ((-1)^{r(r+1)/2})^n \mathrm{id}$, and the pivotal trace formulas
   $\mathrm{tr}^R(f) = \mathrm{tr}(K_{2\rho} f)$ and $\mathrm{tr}^L(f) = \mathrm{tr}(K_{-2\rho} f)$.
-/

@[expose] public section

namespace CategoryTheory

open scoped Kronecker

/-! ### 0. Permutation-Matrix Multiplication Helpers -/

section PermHelpers

private lemma perm_mul_apply {α β γ R : Type*} [Fintype β] [DecidableEq α] [Semiring R]
    (e : β ≃ α) (P : Matrix α β R) (hP : ∀ a b, P a b = if a = e b then 1 else 0)
    (A : Matrix β γ R) (y : α) (x : γ) :
    (P * A) y x = A (e.symm y) x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm y)]
  · simp [hP]
  · intro z _ hz
    have hne : y ≠ e z := fun h ↦ hz (e.symm_apply_eq.mpr h).symm
    simp [hP, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma mul_perm_apply {α β γ R : Type*} [Fintype β] [DecidableEq β] [Semiring R]
    (A : Matrix α β R) (e : γ ≃ β) (P : Matrix β γ R)
    (hP : ∀ b c, P b c = if b = e c then 1 else 0) (y : α) (x : γ) :
    (A * P) y x = A y (e x) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e x)]
  · simp [hP]
  · intro z _ hz; simp [hP, hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma kronecker_id_left_mul_apply {α β γ δ R : Type*} [Fintype α] [Fintype γ]
    [DecidableEq α] [Semiring R] (B : Matrix β γ R) (A : Matrix (α × γ) δ R)
    (y : α × β) (x : δ) :
    (((1 : Matrix α α R) ⊗ₖ B) * A) y x = ∑ k : γ, B y.2 k * A (y.1, k) x := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y.1]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Matrix.kroneckerMap_apply]
  · intro a _ ha
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Matrix.kroneckerMap_apply, Ne.symm ha]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma kronecker_id_right_mul_apply {α β γ δ R : Type*} [Fintype β] [Fintype γ]
    [DecidableEq γ] [Semiring R] (B : Matrix α β R) (A : Matrix (β × γ) δ R)
    (y : α × γ) (x : δ) :
    ((B ⊗ₖ (1 : Matrix γ γ R)) * A) y x = ∑ k : β, B y.1 k * A (k, y.2) x := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single y.2]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Matrix.kroneckerMap_apply]
  · intro c _ hc
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Matrix.kroneckerMap_apply, Ne.symm hc]
  · intro h; exact (h (Finset.mem_univ _)).elim

end PermHelpers

/-! ### 1. Spinor Self-Duality Coefficients and Pairing -/

section SpinorSelfDuality

private lemma spinorNotEquiv_invol (r : ℕ) (b : Fin r → Bool) :
    spinorNotEquiv r (spinorNotEquiv r b) = b :=
  (spinorNotEquiv r).left_inv b

/-- Sign exponent $\sum_{a : b_a = \mathrm{true}} (r - a)$ for the self-duality pairing on $S$. -/
def spinorDualSign (r : ℕ) (b : Fin r → Bool) : ℕ :=
  ∑ a : Fin r, if b a then r - a.1 else 0

/-- $q$-exponent $\sum_{a : b_a = \mathrm{true}} (2r - 2a - 1)$ for the self-duality pairing. -/
def spinorDualQExp (r : ℕ) (b : Fin r → Bool) : ℤ :=
  ∑ a : Fin r, if b a then (2 * (r : ℤ) - 2 * (a.1 : ℤ) - 1) else 0

/-- Self-duality coefficient $\gamma(b) = (-1)^{\mathrm{sign}(b)} q^{\mathrm{qexp}(b)} \in R^\times$
for $b \in \mathrm{Fin}\, r \to \mathrm{Bool}$. -/
def spinorDualCoeff (r : ℕ) {R : Type*} [CommRing R] (s : Rˣ) (b : Fin r → Bool) : Rˣ :=
  (-1 : Rˣ) ^ spinorDualSign r b * (s ^ 2) ^ spinorDualQExp r b

lemma spinorDualCoeff_map (r : ℕ) {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (s : Rˣ) (b : Fin r → Bool) :
    Units.map φ.toMonoidHom (spinorDualCoeff r s b) =
      spinorDualCoeff r (Units.map φ.toMonoidHom s) b := by
  unfold spinorDualCoeff
  ext
  simp [map_pow]

private lemma sum_fin_sub (r : ℕ) :
    ∑ a : Fin r, (r - a.1) = r * (r + 1) / 2 := by
  induction r with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih]
    obtain ⟨k, hk⟩ := (Nat.even_mul_succ_self m).two_dvd
    have h2 : (m + 1) * (m + 1 + 1) = 2 * (k + m + 1) := by nlinarith
    omega

lemma spinorDualSign_add_not (r : ℕ) (b : Fin r → Bool) :
    spinorDualSign r b + spinorDualSign r (spinorNotEquiv r b) = r * (r + 1) / 2 := by
  unfold spinorDualSign
  rw [← Finset.sum_add_distrib, ← sum_fin_sub]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [spinorNotEquiv_apply]
  cases b a <;> simp

lemma spinorDualQExp_sub_not (r : ℕ) (b : Fin r → Bool) :
    spinorDualQExp r b - spinorDualQExp r (spinorNotEquiv r b) =
      soOddWeightDot r (soOddTwoRho r) (spinorWt r b) := by
  unfold spinorDualQExp
  rw [soOddWeightDot_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [soOddTwoRho_def, spinorWt_apply, spinorNotEquiv_apply]
  cases b a <;> simp

/-- Pivotal ratio $\gamma(b) \gamma(\neg b)^{-1} = (-1)^{r(r+1)/2} q^{\langle 2\rho, \mathrm{wt}(b)
\rangle}$. -/
lemma spinorDualCoeff_mul_inv_not (r : ℕ) {R : Type*} [CommRing R] (s : Rˣ) (b : Fin r → Bool) :
    spinorDualCoeff r s b * (spinorDualCoeff r s (spinorNotEquiv r b))⁻¹ =
      (-1 : Rˣ) ^ (r * (r + 1) / 2) *
        (s ^ 2) ^ soOddWeightDot r (soOddTwoRho r) (spinorWt r b) := by
  unfold spinorDualCoeff
  rw [mul_inv_rev, ← spinorDualSign_add_not r b, ← spinorDualQExp_sub_not r b,
    pow_add, zpow_sub]
  have hneg : ((-1 : Rˣ) ^ spinorDualSign r (spinorNotEquiv r b))⁻¹ =
      (-1 : Rˣ) ^ spinorDualSign r (spinorNotEquiv r b) := by
    rw [← inv_pow]; congr 1
  rw [hneg, mul_comm ((s ^ 2) ^ spinorDualQExp r (spinorNotEquiv r b))⁻¹, mul_mul_mul_comm]

private lemma fin_sum_split_adj {M : Type*} [AddCommMonoid M] {r : ℕ} (i : Fin r)
    (hi : i.1 + 1 < r) (f : Fin r → M) :
    ∑ a : Fin r, f a = f i + f ⟨i.1 + 1, hi⟩ +
      ∑ a ∈ (Finset.univ.erase i).erase ⟨i.1 + 1, hi⟩, f a := by
  have hne : (⟨i.1 + 1, hi⟩ : Fin r) ≠ i := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hmem : (⟨i.1 + 1, hi⟩ : Fin r) ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ hmem, add_assoc]

private lemma spinorSwap_eq_other {r : ℕ} (i : Fin r) (hi : i.1 + 1 < r) (b : Fin r → Bool)
    {a : Fin r} (ha : a ∈ (Finset.univ.erase i).erase ⟨i.1 + 1, hi⟩) :
    spinorSwap r i hi b a = b a := by
  have ha1 : a ≠ ⟨i.1 + 1, hi⟩ := (Finset.mem_erase.mp ha).1
  have ha0 : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
  have hneq0 : a.1 ≠ i.1 := fun h ↦ ha0 (Fin.ext h)
  have hneq1 : a.1 ≠ i.1 + 1 := fun h ↦ ha1 (Fin.ext h)
  rw [spinorSwap_apply]; simp [hneq0, hneq1]

private lemma spinorDualCoeff_swap (r : ℕ) {R : Type*} [CommRing R] (s : Rˣ) (i : Fin r)
    (hi : i.1 + 1 < r) (b : Fin r → Bool) (h0 : b i = false) (h1 : b ⟨i.1 + 1, hi⟩ = true) :
    spinorDualCoeff r s (spinorSwap r i hi b) =
      (-1 : Rˣ) * (s ^ 2) ^ (2 : ℤ) * spinorDualCoeff r s b := by
  have hs1 : spinorSwap r i hi b i = true := by rw [spinorSwap_apply]; simp [h0]
  have hs2 : spinorSwap r i hi b ⟨i.1 + 1, hi⟩ = false := by rw [spinorSwap_apply]; simp [h1]
  have hsign : spinorDualSign r (spinorSwap r i hi b) = spinorDualSign r b + 1 := by
    unfold spinorDualSign
    rw [fin_sum_split_adj i hi, fin_sum_split_adj i hi,
      Finset.sum_congr rfl fun a ha ↦ by rw [spinorSwap_eq_other i hi b ha]]
    simp only [hs1, hs2, h0, h1, ↓reduceIte, Bool.false_eq_true]; omega
  have hq : spinorDualQExp r (spinorSwap r i hi b) = spinorDualQExp r b + 2 := by
    unfold spinorDualQExp
    rw [fin_sum_split_adj i hi, fin_sum_split_adj i hi,
      Finset.sum_congr rfl fun a ha ↦ by rw [spinorSwap_eq_other i hi b ha]]
    simp only [hs1, hs2, h0, h1, ↓reduceIte, Bool.false_eq_true, Nat.cast_add, Nat.cast_one]; ring
  unfold spinorDualCoeff
  rw [hsign, hq, pow_succ', zpow_add, mul_comm ((s ^ 2) ^ spinorDualQExp r b), mul_mul_mul_comm]

private lemma spinorDualCoeff_flip (r : ℕ) {R : Type*} [CommRing R] (s : Rˣ) (i : Fin r)
    (hni : ¬i.1 + 1 < r) (b : Fin r → Bool) (h0 : b i = false) :
    spinorDualCoeff r s (spinorFlip r i b) =
      (-1 : Rˣ) * (s ^ 2) ^ (1 : ℤ) * spinorDualCoeff r s b := by
  have hi_eq : i.1 + 1 = r := by omega
  have hfl : spinorFlip r i b i = true := by rw [spinorFlip_apply]; simp [h0]
  have hother : ∀ a ∈ Finset.univ.erase i, spinorFlip r i b a = b a := fun a ha ↦ by
    rw [spinorFlip_apply]; simp [(Finset.mem_erase.mp ha).1]
  have hsign : spinorDualSign r (spinorFlip r i b) = spinorDualSign r b + 1 := by
    unfold spinorDualSign
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      Finset.sum_congr rfl fun a ha ↦ by rw [hother a ha]]
    simp only [hfl, h0, ↓reduceIte, Bool.false_eq_true]; omega
  have hq : spinorDualQExp r (spinorFlip r i b) = spinorDualQExp r b + 1 := by
    unfold spinorDualQExp
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      Finset.sum_congr rfl fun a ha ↦ by rw [hother a ha]]
    simp only [hfl, h0, ↓reduceIte, Bool.false_eq_true]; omega
  unfold spinorDualCoeff
  rw [hsign, hq, pow_succ', zpow_add, mul_comm ((s ^ 2) ^ spinorDualQExp r b), mul_mul_mul_comm]

private lemma spinor_swap_pair_iff (r : ℕ) (i : Fin r) (hi : i.1 + 1 < r) (v0 v1 : Bool)
    (b c : Fin r → Bool) :
    (b i = v0 ∧ b ⟨i.1 + 1, hi⟩ = v1 ∧ spinorNotEquiv r c = spinorSwap r i hi b) ↔
    (c i = v0 ∧ c ⟨i.1 + 1, hi⟩ = v1 ∧ spinorNotEquiv r b = spinorSwap r i hi c) := by
  have hdir : ∀ x y : Fin r → Bool,
      x i = v0 ∧ x ⟨i.1 + 1, hi⟩ = v1 ∧ spinorNotEquiv r y = spinorSwap r i hi x →
      y i = v0 ∧ y ⟨i.1 + 1, hi⟩ = v1 ∧ spinorNotEquiv r x = spinorSwap r i hi y := by
    rintro x y ⟨h0, h1, hsw⟩
    have hy : y = spinorNotEquiv r (spinorSwap r i hi x) := by
      have := congrArg (spinorNotEquiv r) hsw; rwa [spinorNotEquiv_invol] at this
    refine ⟨?_, ?_, ?_⟩
    · rw [hy, spinorNotEquiv_apply, spinorSwap_apply]; simp [h0]
    · rw [hy, spinorNotEquiv_apply, spinorSwap_apply]; simp [h1]
    · rw [hy, ← spinorNot_swap, spinorSwap_invol]
  exact ⟨hdir b c, hdir c b⟩

private lemma spinor_flip_pair_iff (r : ℕ) (i : Fin r) (v0 : Bool) (b c : Fin r → Bool) :
    (b i = v0 ∧ spinorNotEquiv r c = spinorFlip r i b) ↔
    (c i = v0 ∧ spinorNotEquiv r b = spinorFlip r i c) := by
  have hdir : ∀ x y : Fin r → Bool,
      x i = v0 ∧ spinorNotEquiv r y = spinorFlip r i x →
      y i = v0 ∧ spinorNotEquiv r x = spinorFlip r i y := by
    rintro x y ⟨h0, hfl⟩
    have hy : y = spinorNotEquiv r (spinorFlip r i x) := by
      have := congrArg (spinorNotEquiv r) hfl; rwa [spinorNotEquiv_invol] at this
    refine ⟨?_, ?_⟩
    · rw [hy, spinorNotEquiv_apply, spinorFlip_apply]; simp [h0]
    · rw [hy, ← spinorNot_flip, spinorFlip_invol]
  exact ⟨hdir b c, hdir c b⟩

private lemma units_zpow_mul_neg {R : Type*} [CommRing R] (u : Rˣ) (n : ℤ) :
    ((u ^ n : Rˣ) : R) * ((u ^ (-n) : Rˣ) : R) = 1 := by
  rw [← Units.val_mul, ← zpow_add]; simp

private lemma ite_one_eq_one {R : Type*} [Zero R] [One R] {p : Prop} [Decidable p] (h : p) :
    (if p then (1 : R) else 0) = 1 := by
  simp [h]

/-- Equivariant evaluation $\varepsilon_S : S \otimes S \to \mathbf{1}$ sending
$e_b \otimes e_c \mapsto \delta_{c, \neg b} \gamma(b)$. -/
def spinorEps (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) :
    SoOddQHom ((SoOddQMod.spinor r R s).tensor (SoOddQMod.spinor r R s))
      (SoOddQMod.trivial r R s) where
  toMatrix := Matrix.of fun _ p ↦
    if p.2 = spinorNotEquiv r p.1 then (spinorDualCoeff r s p.1 : R) else 0
  wt_eq _ p h := by
    simp only [Matrix.of_apply] at h
    split_ifs at h with hp
    · change 0 = spinorWt r p.1 + spinorWt r p.2
      rw [hp, spinorWt_not, add_neg_cancel]
    · exact (h rfl).elim
  comm_e i := by
    ext u ⟨b, c⟩
    rw [SoOddQMod.trivial_eOp, Matrix.zero_mul, Matrix.zero_apply, Matrix.mul_apply]
    have hent : ∀ p : (Fin r → Bool) × (Fin r → Bool),
        ((SoOddQMod.spinor r R s).tensor (SoOddQMod.spinor r R s)).eOp i p (b, c) =
          spinorE r R i p.1 b * (SoOddQMod.spinor r R s).kOp i p.2 c +
            (if p.1 = b then 1 else 0) * spinorE r R i p.2 c := fun p ↦ by
      rw [SoOddQMod.tensor_eOp_apply]; rfl
    simp_rw [Matrix.of_apply, hent, mul_add]
    rw [Finset.sum_add_distrib]
    have hsum1 : ∑ p : (Fin r → Bool) × (Fin r → Bool),
          (if p.2 = spinorNotEquiv r p.1 then (spinorDualCoeff r s p.1 : R) else 0) *
            (spinorE r R i p.1 b * (SoOddQMod.spinor r R s).kOp i p.2 c) =
        (spinorDualCoeff r s (spinorNotEquiv r c) : R) *
          (spinorE r R i (spinorNotEquiv r c) b *
            (((s ^ 2) ^ soOddKExp r i (spinorWt r c) : Rˣ) : R)) := by
      rw [Finset.sum_eq_single (spinorNotEquiv r c, c)]
      · rw [SoOddQMod.kOp_apply]; simp [spinorNotEquiv_invol]
      · intro p _ hp
        by_cases hpc : p.2 = c
        · have hne : p.2 ≠ spinorNotEquiv r p.1 := fun h ↦ by
            rw [hpc] at h
            have hp1 : spinorNotEquiv r c = p.1 := by
              have h' := congrArg (spinorNotEquiv r) h; rwa [spinorNotEquiv_invol] at h'
            exact hp (Prod.ext hp1.symm hpc)
          simp [hne]
        · rw [SoOddQMod.kOp_apply]; simp [hpc]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsum2 : ∑ p : (Fin r → Bool) × (Fin r → Bool),
          (if p.2 = spinorNotEquiv r p.1 then (spinorDualCoeff r s p.1 : R) else 0) *
            ((if p.1 = b then 1 else 0) * spinorE r R i p.2 c) =
        (spinorDualCoeff r s b : R) * spinorE r R i (spinorNotEquiv r b) c := by
      rw [Finset.sum_eq_single (b, spinorNotEquiv r b)]
      · simp
      · intro p _ hp
        by_cases h1 : p.1 = b
        · have h2 : p.2 ≠ spinorNotEquiv r p.1 := fun h ↦ hp (Prod.ext h1 (by rwa [h1] at h))
          simp [h2]
        · simp [h1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum1, hsum2]
    by_cases hi : i.1 + 1 < r
    · rw [spinorE_apply_lt r R i hi, spinorE_apply_lt r R i hi]
      have hcond := spinor_swap_pair_iff r i hi false true b c
      by_cases hc : b i = false ∧ b ⟨i.1 + 1, hi⟩ = true ∧
          spinorNotEquiv r c = spinorSwap r i hi b
      · have hc2 := hcond.mp hc
        rw [ite_one_eq_one hc, ite_one_eq_one hc2, one_mul, mul_one, hc.2.2,
          spinorDualCoeff_swap r s i hi b hc.1 hc.2.1]
        have hke : soOddKExp r i (spinorWt r c) = -2 := by
          simp only [soOddKExp_apply, hi, ↓reduceDIte, spinorWt_apply, hc2.1, hc2.2.1]; decide
        rw [hke, Units.val_mul, Units.val_mul, Units.val_neg, Units.val_one]
        linear_combination (spinorDualCoeff r s b : R) * (-units_zpow_mul_neg (s ^ 2) 2)
      · have hc2 : ¬(c i = false ∧ c ⟨i.1 + 1, hi⟩ = true ∧
            spinorNotEquiv r b = spinorSwap r i hi c) := fun h ↦ hc (hcond.mpr h)
        simp [hc, hc2]
    · rw [spinorE_apply_last r R i hi, spinorE_apply_last r R i hi]
      have hcond := spinor_flip_pair_iff r i false b c
      by_cases hc : b i = false ∧ spinorNotEquiv r c = spinorFlip r i b
      · have hc2 := hcond.mp hc
        rw [ite_one_eq_one hc, ite_one_eq_one hc2, one_mul, mul_one, hc.2,
          spinorDualCoeff_flip r s i hi b hc.1]
        have hke : soOddKExp r i (spinorWt r c) = -1 := by
          simp only [soOddKExp_apply, hi, ↓reduceDIte, spinorWt_apply, hc2.1]; decide
        rw [hke, Units.val_mul, Units.val_mul, Units.val_neg, Units.val_one]
        linear_combination (spinorDualCoeff r s b : R) * (-units_zpow_mul_neg (s ^ 2) 1)
      · have hc2 : ¬(c i = false ∧ spinorNotEquiv r b = spinorFlip r i c) :=
          fun h ↦ hc (hcond.mpr h)
        simp [hc, hc2]
  comm_f i := by
    ext u ⟨b, c⟩
    rw [SoOddQMod.trivial_fOp, Matrix.zero_mul, Matrix.zero_apply, Matrix.mul_apply]
    have hent : ∀ p : (Fin r → Bool) × (Fin r → Bool),
        ((SoOddQMod.spinor r R s).tensor (SoOddQMod.spinor r R s)).fOp i p (b, c) =
          spinorF r R i p.1 b * (if p.2 = c then 1 else 0) +
            (SoOddQMod.spinor r R s).kInvOp i p.1 b * spinorF r R i p.2 c := fun p ↦ by
      rw [SoOddQMod.tensor_fOp_apply]; rfl
    simp_rw [Matrix.of_apply, hent, mul_add]
    rw [Finset.sum_add_distrib]
    have hsum1 : ∑ p : (Fin r → Bool) × (Fin r → Bool),
          (if p.2 = spinorNotEquiv r p.1 then (spinorDualCoeff r s p.1 : R) else 0) *
            (spinorF r R i p.1 b * (if p.2 = c then 1 else 0)) =
        (spinorDualCoeff r s (spinorNotEquiv r c) : R) *
          spinorF r R i (spinorNotEquiv r c) b := by
      rw [Finset.sum_eq_single (spinorNotEquiv r c, c)]
      · simp [spinorNotEquiv_invol]
      · intro p _ hp
        by_cases hpc : p.2 = c
        · have hne : p.2 ≠ spinorNotEquiv r p.1 := fun h ↦ by
            rw [hpc] at h
            have hp1 : spinorNotEquiv r c = p.1 := by
              have h' := congrArg (spinorNotEquiv r) h; rwa [spinorNotEquiv_invol] at h'
            exact hp (Prod.ext hp1.symm hpc)
          simp [hne]
        · simp [hpc]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsum2 : ∑ p : (Fin r → Bool) × (Fin r → Bool),
          (if p.2 = spinorNotEquiv r p.1 then (spinorDualCoeff r s p.1 : R) else 0) *
            ((SoOddQMod.spinor r R s).kInvOp i p.1 b * spinorF r R i p.2 c) =
        (spinorDualCoeff r s b : R) *
          ((((s ^ 2) ^ (-soOddKExp r i (spinorWt r b)) : Rˣ) : R) *
            spinorF r R i (spinorNotEquiv r b) c) := by
      rw [Finset.sum_eq_single (b, spinorNotEquiv r b)]
      · rw [SoOddQMod.kInvOp_apply]; simp
      · intro p _ hp
        by_cases h1 : p.1 = b
        · have h2 : p.2 ≠ spinorNotEquiv r p.1 := fun h ↦ hp (Prod.ext h1 (by rwa [h1] at h))
          simp [h2]
        · rw [SoOddQMod.kInvOp_apply]; simp [h1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum1, hsum2]
    by_cases hi : i.1 + 1 < r
    · rw [spinorF_apply_lt r R i hi, spinorF_apply_lt r R i hi]
      have hcond := spinor_swap_pair_iff r i hi true false b c
      by_cases hc : b i = true ∧ b ⟨i.1 + 1, hi⟩ = false ∧
          spinorNotEquiv r c = spinorSwap r i hi b
      · have hc2 := hcond.mp hc
        rw [ite_one_eq_one hc, ite_one_eq_one hc2, mul_one, mul_one, hc.2.2]
        have hsw0 : (spinorSwap r i hi b) i = false := by rw [spinorSwap_apply]; simp [hc.1]
        have hsw1 : (spinorSwap r i hi b) ⟨i.1 + 1, hi⟩ = true := by
          rw [spinorSwap_apply]; simp [hc.2.1]
        have hcf := spinorDualCoeff_swap r s i hi (spinorSwap r i hi b) hsw0 hsw1
        rw [spinorSwap_invol] at hcf
        have hke : -soOddKExp r i (spinorWt r b) = -2 := by
          simp only [soOddKExp_apply, hi, ↓reduceDIte, spinorWt_apply, hc.1, hc.2.1]; decide
        rw [hke, hcf, Units.val_mul, Units.val_mul, Units.val_neg, Units.val_one]
        linear_combination (spinorDualCoeff r s (spinorSwap r i hi b) : R) *
          (-units_zpow_mul_neg (s ^ 2) 2)
      · have hc2 : ¬(c i = true ∧ c ⟨i.1 + 1, hi⟩ = false ∧
            spinorNotEquiv r b = spinorSwap r i hi c) := fun h ↦ hc (hcond.mpr h)
        simp [hc, hc2]
    · rw [spinorF_apply_last r R i hi, spinorF_apply_last r R i hi]
      have hcond := spinor_flip_pair_iff r i true b c
      by_cases hc : b i = true ∧ spinorNotEquiv r c = spinorFlip r i b
      · have hc2 := hcond.mp hc
        rw [ite_one_eq_one hc, ite_one_eq_one hc2, mul_one, mul_one, hc.2]
        have hfl0 : (spinorFlip r i b) i = false := by rw [spinorFlip_apply]; simp [hc.1]
        have hcf := spinorDualCoeff_flip r s i hi (spinorFlip r i b) hfl0
        rw [spinorFlip_invol] at hcf
        have hke : -soOddKExp r i (spinorWt r b) = -1 := by
          simp only [soOddKExp_apply, hi, ↓reduceDIte, spinorWt_apply, hc.1]; decide
        rw [hke, hcf, Units.val_mul, Units.val_mul, Units.val_neg, Units.val_one]
        linear_combination (spinorDualCoeff r s (spinorFlip r i b) : R) *
          (-units_zpow_mul_neg (s ^ 2) 1)
      · have hc2 : ¬(c i = true ∧ spinorNotEquiv r b = spinorFlip r i c) :=
          fun h ↦ hc (hcond.mpr h)
        simp [hc, hc2]

@[simp]
lemma spinorEps_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (u : PUnit.{1})
    (p : (Fin r → Bool) × (Fin r → Bool)) :
    (spinorEps r R s).toMatrix u p =
      if p.2 = spinorNotEquiv r p.1 then (spinorDualCoeff r s p.1 : R) else 0 := rfl

private lemma units_inv_mul_three {R : Type*} [CommRing R] (u v w : Rˣ) (hv : v⁻¹ = v) :
    (v * u * w)⁻¹ = v * u⁻¹ * w⁻¹ := by
  rw [mul_inv_rev, mul_inv_rev, hv, mul_comm u⁻¹ v, mul_comm w⁻¹]

/-- Equivariant coevaluation $\eta_S : \mathbf{1} \to S \otimes S$ sending
$1 \mapsto \sum_b \gamma(b)^{-1} e_{\neg b} \otimes e_b$. -/
def spinorEta (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) :
    SoOddQHom (SoOddQMod.trivial r R s)
      ((SoOddQMod.spinor r R s).tensor (SoOddQMod.spinor r R s)) where
  toMatrix := Matrix.of fun p _ ↦
    if p.1 = spinorNotEquiv r p.2 then (((spinorDualCoeff r s p.2)⁻¹ : Rˣ) : R) else 0
  wt_eq p _ h := by
    simp only [Matrix.of_apply] at h
    split_ifs at h with hp
    · change spinorWt r p.1 + spinorWt r p.2 = 0
      rw [hp, spinorWt_not, neg_add_cancel]
    · exact (h rfl).elim
  comm_e i := by
    ext ⟨b, c⟩ u
    rw [SoOddQMod.trivial_eOp, Matrix.mul_zero, Matrix.zero_apply, Matrix.mul_apply]
    symm
    have hent : ∀ p : (Fin r → Bool) × (Fin r → Bool),
        ((SoOddQMod.spinor r R s).tensor (SoOddQMod.spinor r R s)).eOp i (b, c) p =
          spinorE r R i b p.1 * (SoOddQMod.spinor r R s).kOp i c p.2 +
            (if b = p.1 then 1 else 0) * spinorE r R i c p.2 := fun p ↦ by
      rw [SoOddQMod.tensor_eOp_apply]; rfl
    simp_rw [Matrix.of_apply, hent, add_mul]
    rw [Finset.sum_add_distrib]
    have hsum1 : ∑ p : (Fin r → Bool) × (Fin r → Bool),
          (spinorE r R i b p.1 * (SoOddQMod.spinor r R s).kOp i c p.2) *
            (if p.1 = spinorNotEquiv r p.2 then (((spinorDualCoeff r s p.2)⁻¹ : Rˣ) : R) else 0) =
        spinorE r R i b (spinorNotEquiv r c) *
          (((s ^ 2) ^ soOddKExp r i (spinorWt r c) : Rˣ) : R) *
            (((spinorDualCoeff r s c)⁻¹ : Rˣ) : R) := by
      rw [Finset.sum_eq_single (spinorNotEquiv r c, c)]
      · rw [SoOddQMod.kOp_apply]; simp
      · intro p _ hp
        by_cases hpc : c = p.2
        · have hp1 : p.1 ≠ spinorNotEquiv r p.2 := fun h ↦
            hp (Prod.ext (by rwa [← hpc] at h) hpc.symm)
          simp [hp1]
        · rw [SoOddQMod.kOp_apply]; simp [hpc]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsum2 : ∑ p : (Fin r → Bool) × (Fin r → Bool),
          ((if b = p.1 then 1 else 0) * spinorE r R i c p.2) *
            (if p.1 = spinorNotEquiv r p.2 then (((spinorDualCoeff r s p.2)⁻¹ : Rˣ) : R) else 0) =
        spinorE r R i c (spinorNotEquiv r b) *
          (((spinorDualCoeff r s (spinorNotEquiv r b))⁻¹ : Rˣ) : R) := by
      rw [Finset.sum_eq_single (b, spinorNotEquiv r b)]
      · simp [spinorNotEquiv_invol]
      · intro p _ hp
        by_cases h1 : b = p.1
        · have h2 : p.1 ≠ spinorNotEquiv r p.2 := fun h ↦ by
            rw [← h1] at h
            have hp2 : spinorNotEquiv r b = p.2 := by
              have h' := congrArg (spinorNotEquiv r) h; rwa [spinorNotEquiv_invol] at h'
            exact hp (Prod.ext h1.symm hp2.symm)
          simp [h2]
        · simp [h1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum1, hsum2]
    by_cases hi : i.1 + 1 < r
    · rw [spinorE_apply_lt r R i hi, spinorE_apply_lt r R i hi]
      have hcond :
          (spinorNotEquiv r c i = false ∧ spinorNotEquiv r c ⟨i.1 + 1, hi⟩ = true ∧
            b = spinorSwap r i hi (spinorNotEquiv r c)) ↔
          (spinorNotEquiv r b i = false ∧ spinorNotEquiv r b ⟨i.1 + 1, hi⟩ = true ∧
            c = spinorSwap r i hi (spinorNotEquiv r b)) := by
        simpa [spinorNotEquiv_invol] using
          spinor_swap_pair_iff r i hi false true (spinorNotEquiv r c) (spinorNotEquiv r b)
      by_cases hc : spinorNotEquiv r c i = false ∧ spinorNotEquiv r c ⟨i.1 + 1, hi⟩ = true ∧
          b = spinorSwap r i hi (spinorNotEquiv r c)
      · have hc2 := hcond.mp hc
        rw [ite_one_eq_one hc, ite_one_eq_one hc2, one_mul, one_mul]
        have hcf := spinorDualCoeff_swap r s i hi (spinorNotEquiv r b) hc2.1 hc2.2.1
        rw [← hc2.2.2] at hcf
        have hinv : (spinorDualCoeff r s c)⁻¹ =
            (-1 : Rˣ) * (s ^ 2) ^ (-2 : ℤ) * (spinorDualCoeff r s (spinorNotEquiv r b))⁻¹ := by
          rw [hcf, units_inv_mul_three _ _ _ rfl, ← zpow_neg]
        have hke : soOddKExp r i (spinorWt r c) = 2 := by
          have hc0 : c i = true := by simpa [spinorNotEquiv_apply] using hc.1
          have hc1 : c ⟨i.1 + 1, hi⟩ = false := by simpa [spinorNotEquiv_apply] using hc.2.1
          simp only [soOddKExp_apply, hi, ↓reduceDIte, spinorWt_apply, hc0, hc1]; decide
        rw [hke, hinv, Units.val_mul, Units.val_mul, Units.val_neg, Units.val_one]
        linear_combination (((spinorDualCoeff r s (spinorNotEquiv r b))⁻¹ : Rˣ) : R) *
          (-units_zpow_mul_neg (s ^ 2) 2)
      · have hc2 : ¬(spinorNotEquiv r b i = false ∧ spinorNotEquiv r b ⟨i.1 + 1, hi⟩ = true ∧
            c = spinorSwap r i hi (spinorNotEquiv r b)) := fun h ↦ hc (hcond.mpr h)
        simp only [hc, hc2, ↓reduceIte, zero_mul, add_zero]
    · rw [spinorE_apply_last r R i hi, spinorE_apply_last r R i hi]
      have hcond :
          (spinorNotEquiv r c i = false ∧ b = spinorFlip r i (spinorNotEquiv r c)) ↔
          (spinorNotEquiv r b i = false ∧ c = spinorFlip r i (spinorNotEquiv r b)) := by
        simpa [spinorNotEquiv_invol] using
          spinor_flip_pair_iff r i false (spinorNotEquiv r c) (spinorNotEquiv r b)
      by_cases hc : spinorNotEquiv r c i = false ∧ b = spinorFlip r i (spinorNotEquiv r c)
      · have hc2 := hcond.mp hc
        rw [ite_one_eq_one hc, ite_one_eq_one hc2, one_mul, one_mul]
        have hcf := spinorDualCoeff_flip r s i hi (spinorNotEquiv r b) hc2.1
        rw [← hc2.2] at hcf
        have hinv : (spinorDualCoeff r s c)⁻¹ =
            (-1 : Rˣ) * (s ^ 2) ^ (-1 : ℤ) * (spinorDualCoeff r s (spinorNotEquiv r b))⁻¹ := by
          rw [hcf, units_inv_mul_three _ _ _ rfl, ← zpow_neg]
        have hke : soOddKExp r i (spinorWt r c) = 1 := by
          have hc0 : c i = true := by simpa [spinorNotEquiv_apply] using hc.1
          simp only [soOddKExp_apply, hi, ↓reduceDIte, spinorWt_apply, hc0]; decide
        rw [hke, hinv, Units.val_mul, Units.val_mul, Units.val_neg, Units.val_one]
        linear_combination (((spinorDualCoeff r s (spinorNotEquiv r b))⁻¹ : Rˣ) : R) *
          (-units_zpow_mul_neg (s ^ 2) 1)
      · have hc2 : ¬(spinorNotEquiv r b i = false ∧ c = spinorFlip r i (spinorNotEquiv r b)) :=
          fun h ↦ hc (hcond.mpr h)
        simp only [hc, hc2, ↓reduceIte, zero_mul, add_zero]
  comm_f i := by
    ext ⟨b, c⟩ u
    rw [SoOddQMod.trivial_fOp, Matrix.mul_zero, Matrix.zero_apply, Matrix.mul_apply]
    symm
    have hent : ∀ p : (Fin r → Bool) × (Fin r → Bool),
        ((SoOddQMod.spinor r R s).tensor (SoOddQMod.spinor r R s)).fOp i (b, c) p =
          spinorF r R i b p.1 * (if c = p.2 then 1 else 0) +
            (SoOddQMod.spinor r R s).kInvOp i b p.1 * spinorF r R i c p.2 := fun p ↦ by
      rw [SoOddQMod.tensor_fOp_apply]; rfl
    simp_rw [Matrix.of_apply, hent, add_mul]
    rw [Finset.sum_add_distrib]
    have hsum1 : ∑ p : (Fin r → Bool) × (Fin r → Bool),
          (spinorF r R i b p.1 * (if c = p.2 then 1 else 0)) *
            (if p.1 = spinorNotEquiv r p.2 then (((spinorDualCoeff r s p.2)⁻¹ : Rˣ) : R) else 0) =
        spinorF r R i b (spinorNotEquiv r c) * (((spinorDualCoeff r s c)⁻¹ : Rˣ) : R) := by
      rw [Finset.sum_eq_single (spinorNotEquiv r c, c)]
      · simp
      · intro p _ hp
        by_cases hpc : c = p.2
        · have hp1 : p.1 ≠ spinorNotEquiv r p.2 := fun h ↦
            hp (Prod.ext (by rwa [← hpc] at h) hpc.symm)
          simp [hp1]
        · simp [hpc]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsum2 : ∑ p : (Fin r → Bool) × (Fin r → Bool),
          ((SoOddQMod.spinor r R s).kInvOp i b p.1 * spinorF r R i c p.2) *
            (if p.1 = spinorNotEquiv r p.2 then (((spinorDualCoeff r s p.2)⁻¹ : Rˣ) : R) else 0) =
        (((s ^ 2) ^ (-soOddKExp r i (spinorWt r b)) : Rˣ) : R) *
          spinorF r R i c (spinorNotEquiv r b) *
            (((spinorDualCoeff r s (spinorNotEquiv r b))⁻¹ : Rˣ) : R) := by
      rw [Finset.sum_eq_single (b, spinorNotEquiv r b)]
      · rw [SoOddQMod.kInvOp_apply]; simp [spinorNotEquiv_invol]
      · intro p _ hp
        by_cases h1 : b = p.1
        · have h2 : p.1 ≠ spinorNotEquiv r p.2 := fun h ↦ by
            rw [← h1] at h
            have hp2 : spinorNotEquiv r b = p.2 := by
              have h' := congrArg (spinorNotEquiv r) h; rwa [spinorNotEquiv_invol] at h'
            exact hp (Prod.ext h1.symm hp2.symm)
          simp [h2]
        · rw [SoOddQMod.kInvOp_apply]; simp [h1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum1, hsum2]
    by_cases hi : i.1 + 1 < r
    · rw [spinorF_apply_lt r R i hi, spinorF_apply_lt r R i hi]
      have hcond :
          (spinorNotEquiv r c i = true ∧ spinorNotEquiv r c ⟨i.1 + 1, hi⟩ = false ∧
            b = spinorSwap r i hi (spinorNotEquiv r c)) ↔
          (spinorNotEquiv r b i = true ∧ spinorNotEquiv r b ⟨i.1 + 1, hi⟩ = false ∧
            c = spinorSwap r i hi (spinorNotEquiv r b)) := by
        simpa [spinorNotEquiv_invol] using
          spinor_swap_pair_iff r i hi true false (spinorNotEquiv r c) (spinorNotEquiv r b)
      by_cases hc : spinorNotEquiv r c i = true ∧ spinorNotEquiv r c ⟨i.1 + 1, hi⟩ = false ∧
          b = spinorSwap r i hi (spinorNotEquiv r c)
      · have hc2 := hcond.mp hc
        rw [ite_one_eq_one hc, ite_one_eq_one hc2, one_mul, mul_one]
        have hc0 : c i = false := by simpa [spinorNotEquiv_apply] using hc.1
        have hc1 : c ⟨i.1 + 1, hi⟩ = true := by simpa [spinorNotEquiv_apply] using hc.2.1
        have hcf := spinorDualCoeff_swap r s i hi c hc0 hc1
        rw [show spinorSwap r i hi c = spinorNotEquiv r b by rw [hc2.2.2, spinorSwap_invol]] at hcf
        have hinv : (spinorDualCoeff r s (spinorNotEquiv r b))⁻¹ =
            (-1 : Rˣ) * (s ^ 2) ^ (-2 : ℤ) * (spinorDualCoeff r s c)⁻¹ := by
          rw [hcf, units_inv_mul_three _ _ _ rfl, ← zpow_neg]
        have hke : -soOddKExp r i (spinorWt r b) = 2 := by
          have hb0 : b i = false := by simpa [spinorNotEquiv_apply] using hc2.1
          have hb1 : b ⟨i.1 + 1, hi⟩ = true := by simpa [spinorNotEquiv_apply] using hc2.2.1
          simp only [soOddKExp_apply, hi, ↓reduceDIte, spinorWt_apply, hb0, hb1]; decide
        rw [hke, hinv, Units.val_mul, Units.val_mul, Units.val_neg, Units.val_one]
        linear_combination (((spinorDualCoeff r s c)⁻¹ : Rˣ) : R) *
          (-units_zpow_mul_neg (s ^ 2) 2)
      · have hc2 : ¬(spinorNotEquiv r b i = true ∧ spinorNotEquiv r b ⟨i.1 + 1, hi⟩ = false ∧
            c = spinorSwap r i hi (spinorNotEquiv r b)) := fun h ↦ hc (hcond.mpr h)
        simp only [hc, hc2, ↓reduceIte, zero_mul, mul_zero, add_zero]
    · rw [spinorF_apply_last r R i hi, spinorF_apply_last r R i hi]
      have hcond :
          (spinorNotEquiv r c i = true ∧ b = spinorFlip r i (spinorNotEquiv r c)) ↔
          (spinorNotEquiv r b i = true ∧ c = spinorFlip r i (spinorNotEquiv r b)) := by
        simpa [spinorNotEquiv_invol] using
          spinor_flip_pair_iff r i true (spinorNotEquiv r c) (spinorNotEquiv r b)
      by_cases hc : spinorNotEquiv r c i = true ∧ b = spinorFlip r i (spinorNotEquiv r c)
      · have hc2 := hcond.mp hc
        rw [ite_one_eq_one hc, ite_one_eq_one hc2, one_mul, mul_one]
        have hc0 : c i = false := by simpa [spinorNotEquiv_apply] using hc.1
        have hcf := spinorDualCoeff_flip r s i hi c hc0
        rw [show spinorFlip r i c = spinorNotEquiv r b by rw [hc2.2, spinorFlip_invol]] at hcf
        have hinv : (spinorDualCoeff r s (spinorNotEquiv r b))⁻¹ =
            (-1 : Rˣ) * (s ^ 2) ^ (-1 : ℤ) * (spinorDualCoeff r s c)⁻¹ := by
          rw [hcf, units_inv_mul_three _ _ _ rfl, ← zpow_neg]
        have hke : -soOddKExp r i (spinorWt r b) = 1 := by
          have hb0 : b i = false := by simpa [spinorNotEquiv_apply] using hc2.1
          simp only [soOddKExp_apply, hi, ↓reduceDIte, spinorWt_apply, hb0]; decide
        rw [hke, hinv, Units.val_mul, Units.val_mul, Units.val_neg, Units.val_one]
        linear_combination (((spinorDualCoeff r s c)⁻¹ : Rˣ) : R) *
          (-units_zpow_mul_neg (s ^ 2) 1)
      · have hc2 : ¬(spinorNotEquiv r b i = true ∧ c = spinorFlip r i (spinorNotEquiv r b)) :=
          fun h ↦ hc (hcond.mpr h)
        simp only [hc, hc2, ↓reduceIte, zero_mul, mul_zero, add_zero]

@[simp]
lemma spinorEta_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ)
    (p : (Fin r → Bool) × (Fin r → Bool)) (u : PUnit.{1}) :
    (spinorEta r R s).toMatrix p u =
      if p.1 = spinorNotEquiv r p.2 then (((spinorDualCoeff r s p.2)⁻¹ : Rˣ) : R) else 0 := rfl

end SpinorSelfDuality

/-! ### 2. Nested Self-Duality, Mate, and Pivotal Traces on $S^{\otimes n}$ -/

section NestedDuality

/-- Order-reversing bitwise complement on `Fin n → Fin r → Bool` for nested self-duality on
$S^{\otimes n}$. -/
def spinorPowRevNot (n r : ℕ) : (Fin n → Fin r → Bool) ≃ (Fin n → Fin r → Bool) where
  toFun f j a := !(f (Fin.rev j) a)
  invFun f j a := !(f (Fin.rev j) a)
  left_inv f := by ext j a; simp
  right_inv f := by ext j a; simp

@[simp]
lemma spinorPowRevNot_apply (n r : ℕ) (f : Fin n → Fin r → Bool) (j : Fin n) (a : Fin r) :
    spinorPowRevNot n r f j a = !(f (Fin.rev j) a) := rfl

@[simp]
lemma spinorPowRevNot_symm (n r : ℕ) : (spinorPowRevNot n r).symm = spinorPowRevNot n r := rfl

lemma spinorPowRevNot_wt (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ)
    (f : Fin n → Fin r → Bool) :
    (SoOddQMod.spinorPow r R s n).wt (spinorPowRevNot n r f) =
      -(SoOddQMod.spinorPow r R s n).wt f := by
  rw [SoOddQMod.spinorPow_wt, SoOddQMod.spinorPow_wt, ← Finset.sum_neg_distrib]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ spinorWt_not r (f (Fin.rev j))

/-- Nested self-duality coefficient $\gamma_n(f) = \prod_{j=0}^{n-1} \gamma(f_j)$ on
$S^{\otimes n}$. -/
def spinorPowDualCoeff (r : ℕ) {R : Type*} [CommRing R] (s : Rˣ) (n : ℕ)
    (f : Fin n → Fin r → Bool) : Rˣ :=
  ∏ j : Fin n, spinorDualCoeff r s (f j)

lemma spinorPowDualCoeff_map (r : ℕ) {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (s : Rˣ) (n : ℕ) (f : Fin n → Fin r → Bool) :
    Units.map φ.toMonoidHom (spinorPowDualCoeff r s n f) =
      spinorPowDualCoeff r (Units.map φ.toMonoidHom s) n f := by
  unfold spinorPowDualCoeff
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ spinorDualCoeff_map r φ s (f j)

private lemma prod_zpow_eq {ι G : Type*} [CommGroup G] (s : Finset ι) (u : G) (f : ι → ℤ) :
    ∏ i ∈ s, u ^ f i = u ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]

lemma spinorPowDualCoeff_mul_inv_revNot (r : ℕ) {R : Type*} [CommRing R] (s : Rˣ) (n : ℕ)
    (f : Fin n → Fin r → Bool) :
    spinorPowDualCoeff r s n f * (spinorPowDualCoeff r s n (spinorPowRevNot n r f))⁻¹ =
      ((-1 : Rˣ) ^ (r * (r + 1) / 2)) ^ n *
        (s ^ 2) ^ soOddWeightDot r (soOddTwoRho r) ((SoOddQMod.spinorPow r R s n).wt f) := by
  unfold spinorPowDualCoeff
  have hrev : ∏ j : Fin n, spinorDualCoeff r s (spinorPowRevNot n r f j) =
      ∏ j : Fin n, spinorDualCoeff r s (spinorNotEquiv r (f j)) :=
    Fintype.prod_equiv Fin.revPerm _ _ fun _ ↦ rfl
  rw [hrev, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  have hprod : ∏ j : Fin n,
        (spinorDualCoeff r s (f j) * (spinorDualCoeff r s (spinorNotEquiv r (f j)))⁻¹) =
      ∏ j : Fin n, ((-1 : Rˣ) ^ (r * (r + 1) / 2) *
        (s ^ 2) ^ soOddWeightDot r (soOddTwoRho r) (spinorWt r (f j))) :=
    Finset.prod_congr rfl fun j _ ↦ spinorDualCoeff_mul_inv_not r s (f j)
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [SoOddQMod.spinorPow_wt]
  have hdot : soOddWeightDot r (soOddTwoRho r) (∑ j : Fin n, spinorWt r (f j)) =
      ∑ j : Fin n, soOddWeightDot r (soOddTwoRho r) (spinorWt r (f j)) := by
    simp only [soOddWeightDot_apply, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hdot, prod_zpow_eq]

/-- Split $S^{\otimes(n+1)} \xrightarrow{\sim} S^{\otimes n} \otimes S$ at the last factor. -/
def spinorPowSplitRight (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) :
    SoOddQHom (SoOddQMod.spinorPow r R s (n + 1))
      ((SoOddQMod.spinorPow r R s n).tensor (SoOddQMod.spinor r R s)) :=
  (SoOddQHom.tensorHom (SoOddQHom.id _) (spinorPowOneIso r R s)).comp
    (spinorPowAddIsoInv r R s n 1)

/-- Split $S^{\otimes(n+1)} \xrightarrow{\sim} S \otimes S^{\otimes n}$ at the first factor. -/
def spinorPowSplitLeft (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) :
    SoOddQHom (SoOddQMod.spinorPow r R s (n + 1))
      ((SoOddQMod.spinor r R s).tensor (SoOddQMod.spinorPow r R s n)) :=
  (SoOddQHom.tensorHom (spinorPowOneIso r R s) (SoOddQHom.id _)).comp
    ((spinorPowAddIsoInv r R s 1 n).comp (spinorPowCastIso r R s (Nat.add_comm n 1)))

/-- Join $S^{\otimes n} \otimes S \xrightarrow{\sim} S^{\otimes(n+1)}$ at the last factor. -/
def spinorPowJoinRight (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) :
    SoOddQHom ((SoOddQMod.spinorPow r R s n).tensor (SoOddQMod.spinor r R s))
      (SoOddQMod.spinorPow r R s (n + 1)) :=
  (spinorPowAddIso r R s n 1).comp
    (SoOddQHom.tensorHom (SoOddQHom.id _) (spinorPowOneIsoInv r R s))

/-- Join $S \otimes S^{\otimes n} \xrightarrow{\sim} S^{\otimes(n+1)}$ at the first factor. -/
def spinorPowJoinLeft (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) :
    SoOddQHom ((SoOddQMod.spinor r R s).tensor (SoOddQMod.spinorPow r R s n))
      (SoOddQMod.spinorPow r R s (n + 1)) :=
  (spinorPowCastIso r R s (Nat.add_comm 1 n)).comp
    ((spinorPowAddIso r R s 1 n).comp
      (SoOddQHom.tensorHom (spinorPowOneIsoInv r R s) (SoOddQHom.id _)))

private def finConsEquiv (n : ℕ) (α : Type) : (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun f := (f 0, fun j ↦ f j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by ext j; refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp
  right_inv p := by ext j <;> simp

private lemma spinorPowSplitRight_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ)
    (p : (Fin n → Fin r → Bool) × (Fin r → Bool)) (f : Fin (n + 1) → Fin r → Bool) :
    (spinorPowSplitRight r R s n).toMatrix p f =
      if p = finSnocEquiv n (Fin r → Bool) f then 1 else 0 := by
  rcases p with ⟨p1, p2⟩
  simp only [spinorPowSplitRight, SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix,
    SoOddQHom.id_toMatrix]
  rw [mul_perm_apply _ (finAppendEquiv n 1 (Fin r → Bool)).symm _
    (spinorPowAddIsoInv_toMatrix r R s n 1)]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, spinorPowOneIso_toMatrix,
    finAppendEquiv_symm_apply, finSnocEquiv_apply, Prod.mk.injEq]
  have h1 : (fun j : Fin n ↦ f (Fin.castAdd 1 j)) = fun j ↦ f j.castSucc := rfl
  have h2 : f (Fin.natAdd n 0) = f (Fin.last n) := congrArg f (Fin.ext (Nat.add_zero n))
  rw [h1, h2]
  by_cases ha : p1 = fun j ↦ f j.castSucc <;> by_cases hb : p2 = f (Fin.last n) <;> simp [ha, hb]

private lemma spinorPowSplitLeft_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ)
    (p : (Fin r → Bool) × (Fin n → Fin r → Bool)) (f : Fin (n + 1) → Fin r → Bool) :
    (spinorPowSplitLeft r R s n).toMatrix p f =
      if p = finConsEquiv n (Fin r → Bool) f then 1 else 0 := by
  rcases p with ⟨p1, p2⟩
  simp only [spinorPowSplitLeft, SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix,
    SoOddQHom.id_toMatrix]
  rw [← Matrix.mul_assoc,
    mul_perm_apply _ (Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool) (finCongr (Nat.add_comm n 1))) _
      (spinorPowCastIso_toMatrix r R s (Nat.add_comm n 1)),
    mul_perm_apply _ (finAppendEquiv 1 n (Fin r → Bool)).symm _
      (spinorPowAddIsoInv_toMatrix r R s 1 n)]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, spinorPowOneIso_toMatrix,
    finAppendEquiv_symm_apply, Equiv.piCongrLeft'_apply, finCongr_symm, finCongr_apply,
    finConsEquiv, Equiv.coe_fn_mk, Prod.mk.injEq]
  have h0 : f ((Fin.castAdd n 0).cast (Nat.add_comm 1 n)) = f 0 := congrArg f (Fin.ext rfl)
  have h1 : (fun j : Fin n ↦ f ((Fin.natAdd 1 j).cast (Nat.add_comm 1 n))) =
      fun j ↦ f j.succ := by ext j a; congr 2; ext; simp
  rw [h0, h1]
  by_cases ha : p1 = f 0 <;> by_cases hb : p2 = fun j ↦ f j.succ <;> simp [ha, hb]

private lemma spinorPowJoinRight_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ)
    (f : Fin (n + 1) → Fin r → Bool) (p : (Fin n → Fin r → Bool) × (Fin r → Bool)) :
    (spinorPowJoinRight r R s n).toMatrix f p =
      if f = (finSnocEquiv n (Fin r → Bool)).symm p then 1 else 0 := by
  simp only [spinorPowJoinRight, SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix,
    SoOddQHom.id_toMatrix]
  rw [perm_mul_apply (finAppendEquiv n 1 (Fin r → Bool)) _
    (spinorPowAddIso_toMatrix r R s n 1)]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, spinorPowOneIsoInv_toMatrix,
    finAppendEquiv_symm_apply, finSnocEquiv_symm_apply]
  have hca : ∀ k : Fin n, Fin.castAdd 1 k = k.castSucc := fun _ ↦ Fin.ext rfl
  have h1 : (fun j : Fin n ↦ f (Fin.castAdd 1 j)) = p.1 ∧
      (fun j : Fin 1 ↦ f (Fin.natAdd n j)) = (Equiv.funUnique (Fin 1) (Fin r → Bool)).symm p.2 ↔
      f = Fin.snoc p.1 p.2 := by
    constructor
    · rintro ⟨ha, hb⟩
      ext j a
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · have h0 := congrFun (congrFun hb 0) a
        simpa [show Fin.natAdd n 0 = Fin.last n from Fin.ext (Nat.add_zero n)] using h0
      · have hk := congrFun (congrFun ha k) a
        simpa [hca k] using hk
    · intro hf; subst hf
      refine ⟨by ext j a; rw [hca j]; simp [Fin.snoc_castSucc],
        by ext j a; simp [Subsingleton.elim j 0,
          show Fin.natAdd n 0 = Fin.last n from Fin.ext (Nat.add_zero n)]⟩
  by_cases h : f = Fin.snoc p.1 p.2
  · have hm := h1.mpr h
    rw [ite_one_eq_one hm.1, ite_one_eq_one hm.2, mul_one]; simp [h]
  · by_cases ha : (fun j : Fin n ↦ f (Fin.castAdd 1 j)) = p.1
    · have hb : (fun j : Fin 1 ↦ f (Fin.natAdd n j)) ≠
          (Equiv.funUnique (Fin 1) (Fin r → Bool)).symm p.2 := fun hb ↦ h (h1.mp ⟨ha, hb⟩)
      simp only [h, ha, hb, ↓reduceIte, mul_zero]
    · simp only [h, ha, ↓reduceIte, zero_mul]

private lemma spinorPowJoinLeft_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ)
    (f : Fin (n + 1) → Fin r → Bool) (p : (Fin r → Bool) × (Fin n → Fin r → Bool)) :
    (spinorPowJoinLeft r R s n).toMatrix f p =
      if f = (finConsEquiv n (Fin r → Bool)).symm p then 1 else 0 := by
  simp only [spinorPowJoinLeft, SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix,
    SoOddQHom.id_toMatrix]
  rw [perm_mul_apply (Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool) (finCongr (Nat.add_comm 1 n))) _
      (spinorPowCastIso_toMatrix r R s (Nat.add_comm 1 n)),
    perm_mul_apply (finAppendEquiv 1 n (Fin r → Bool)) _
      (spinorPowAddIso_toMatrix r R s 1 n)]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, spinorPowOneIsoInv_toMatrix,
    finAppendEquiv_symm_apply, Equiv.piCongrLeft'_symm_apply, finCongr_apply, finConsEquiv,
    Equiv.coe_fn_symm_mk]
  have h1 : (fun j : Fin 1 ↦ f ((Fin.castAdd n j).cast (Nat.add_comm 1 n))) =
        (Equiv.funUnique (Fin 1) (Fin r → Bool)).symm p.1 ∧
      (fun j : Fin n ↦ f ((Fin.natAdd 1 j).cast (Nat.add_comm 1 n))) = p.2 ↔
      f = Fin.cons p.1 p.2 := by
    constructor
    · rintro ⟨ha, hb⟩
      ext j a
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · have h0 := congrFun (congrFun ha 0) a
        simpa [show (Fin.castAdd n 0).cast (Nat.add_comm 1 n) = (0 : Fin (n + 1)) from
          Fin.ext rfl] using h0
      · have hk := congrFun (congrFun hb k) a
        simpa [show (Fin.natAdd 1 k).cast (Nat.add_comm 1 n) = k.succ by ext; simp] using hk
    · intro hf; subst hf
      refine ⟨by ext j a; simp [Subsingleton.elim j 0,
          show (Fin.castAdd n 0).cast (Nat.add_comm 1 n) = (0 : Fin (n + 1)) from Fin.ext rfl],
        by ext j a; simp [show (Fin.natAdd 1 j).cast (Nat.add_comm 1 n) = j.succ by ext; simp]⟩
  by_cases h : f = Fin.cons p.1 p.2
  · have hm := h1.mpr h
    rw [ite_one_eq_one hm.1, ite_one_eq_one hm.2, mul_one]; simp [h]
  · by_cases ha : (fun j : Fin 1 ↦ f ((Fin.castAdd n j).cast (Nat.add_comm 1 n))) =
        (Equiv.funUnique (Fin 1) (Fin r → Bool)).symm p.1
    · have hb : (fun j : Fin n ↦ f ((Fin.natAdd 1 j).cast (Nat.add_comm 1 n))) ≠ p.2 :=
        fun hb ↦ h (h1.mp ⟨ha, hb⟩)
      simp only [h, ha, hb, ↓reduceIte, mul_zero]
    · simp only [h, ha, ↓reduceIte, zero_mul]

/-- Nested evaluation $\varepsilon_n : S^{\otimes n} \otimes S^{\otimes n} \to \mathbf{1}$. -/
def spinorPowEps (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) :
    (n : ℕ) → SoOddQHom ((SoOddQMod.spinorPow r R s n).tensor (SoOddQMod.spinorPow r R s n))
      (SoOddQMod.trivial r R s)
  | 0 =>
    (SoOddQHom.tensorOneRight (SoOddQMod.trivial r R s)).comp
      (SoOddQHom.tensorHom (spinorPowZeroIso r R s) (spinorPowZeroIso r R s))
  | n + 1 =>
    let S := SoOddQMod.spinor r R s
    let Sn := SoOddQMod.spinorPow r R s n
    let step1 := SoOddQHom.tensorHom (spinorPowSplitRight r R s n) (spinorPowSplitLeft r R s n)
    let step2 := (SoOddQHom.tensorAssoc Sn S (S.tensor Sn)).comp step1
    let step3 := (SoOddQHom.tensorHom (SoOddQHom.id Sn) (SoOddQHom.tensorAssocInv S S Sn)).comp
      step2
    let step4 := (SoOddQHom.tensorHom (SoOddQHom.id Sn)
      (SoOddQHom.tensorHom (spinorEps r R s) (SoOddQHom.id Sn))).comp step3
    let step5 := (SoOddQHom.tensorHom (SoOddQHom.id Sn) (SoOddQHom.tensorOneLeft Sn)).comp step4
    (spinorPowEps r R s n).comp step5

@[simp]
lemma spinorPowEps_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) :
    ∀ (n : ℕ) (u : PUnit.{1}) (p : (Fin n → Fin r → Bool) × (Fin n → Fin r → Bool)),
      (spinorPowEps r R s n).toMatrix u p =
        if p.2 = spinorPowRevNot n r p.1 then (spinorPowDualCoeff r s n p.1 : R) else 0
  | 0, u, ⟨f, g⟩ => by
    have hfg : g = spinorPowRevNot 0 r f := Subsingleton.elim _ _
    simp only [spinorPowEps, SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix]
    rw [Matrix.mul_apply, Finset.sum_eq_single (PUnit.unit, PUnit.unit)]
    · simp [Matrix.kroneckerMap_apply, hfg, spinorPowDualCoeff]
    · intro z _ hz; exact (hz (Subsingleton.elim _ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  | n + 1, u, ⟨f, g⟩ => by
    have ih := spinorPowEps_toMatrix r R s n u
    let fi : Fin n → Fin r → Bool := fun j ↦ f j.castSucc
    let fl : Fin r → Bool := f (Fin.last n)
    let g0 : Fin r → Bool := g 0
    let gt : Fin n → Fin r → Bool := fun j ↦ g j.succ
    simp only [spinorPowEps, SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix,
      SoOddQHom.id_toMatrix]
    have hS : ∀ y x, ((spinorPowSplitRight r R s n).toMatrix ⊗ₖ
          (spinorPowSplitLeft r R s n).toMatrix) y x =
        if y = (Equiv.prodCongr (finSnocEquiv n (Fin r → Bool))
          (finConsEquiv n (Fin r → Bool))) x then 1 else 0 := by
      rintro ⟨y1, y2⟩ ⟨x1, x2⟩
      rw [Matrix.kroneckerMap_apply, spinorPowSplitRight_toMatrix, spinorPowSplitLeft_toMatrix]
      simp only [Equiv.prodCongr_apply, Prod.map_apply, Prod.mk.injEq]
      by_cases h1 : y1 = finSnocEquiv n _ x1 <;> by_cases h2 : y2 = finConsEquiv n _ x2 <;>
        simp only [h1, h2, ↓reduceIte, mul_one, mul_zero, and_self, and_false, false_and]
    have hA : ∀ y x, ((1 : Matrix (Fin n → Fin r → Bool) (Fin n → Fin r → Bool) R) ⊗ₖ
          (SoOddQHom.tensorAssocInv (SoOddQMod.spinor r R s) (SoOddQMod.spinor r R s)
            (SoOddQMod.spinorPow r R s n)).toMatrix) y x =
        if y = (Equiv.prodCongr (Equiv.refl (Fin n → Fin r → Bool))
          (Equiv.prodAssoc _ _ _).symm) x then 1 else 0 := by
      rintro ⟨y1, y2⟩ ⟨x1, x2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, SoOddQHom.tensorAssocInv_toMatrix,
        Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.prodAssoc_symm_apply, Prod.map_apply,
        Prod.mk.injEq]
      by_cases h1 : y1 = x1 <;> by_cases h2 : y2 = ((x2.1, x2.2.1), x2.2.2) <;> simp [h1, h2]
    have hL : ∀ y x, ((1 : Matrix (Fin n → Fin r → Bool) (Fin n → Fin r → Bool) R) ⊗ₖ
          (SoOddQHom.tensorOneLeft (SoOddQMod.spinorPow r R s n)).toMatrix) y x =
        if y = (Equiv.prodCongr (Equiv.refl (Fin n → Fin r → Bool))
          (Equiv.punitProd _)) x then 1 else 0 := by
      rintro ⟨y1, y2⟩ ⟨x1, x2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, SoOddQHom.tensorOneLeft_toMatrix,
        Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.punitProd_apply, Prod.map_apply,
        Prod.mk.injEq]
      by_cases h1 : y1 = x1 <;> by_cases h2 : y2 = x2.2 <;> simp [h1, h2]
    simp only [← Matrix.mul_assoc]
    rw [mul_perm_apply _ _ _ hS,
      mul_perm_apply _ (Equiv.prodAssoc _ _ _) _ (SoOddQHom.tensorAssoc_toMatrix _ _ _),
      mul_perm_apply _ _ _ hA]
    rw [Matrix.mul_apply, Finset.sum_eq_single (fi, (PUnit.unit, gt))]
    · rw [mul_perm_apply _ _ _ hL, ih]
      simp only [Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.prodAssoc_apply,
        Equiv.prodAssoc_symm_apply, Equiv.punitProd_apply, Prod.map_apply, finSnocEquiv_apply,
        finConsEquiv, Equiv.coe_fn_mk, Matrix.kroneckerMap_apply, Matrix.one_apply,
        spinorEps_toMatrix, fi, gt, ↓reduceIte, one_mul, mul_one]
      have hcond : g = spinorPowRevNot (n + 1) r f ↔
          gt = spinorPowRevNot n r fi ∧ g0 = spinorNotEquiv r fl := by
        constructor
        · intro hg
          refine ⟨by ext j a; dsimp only [gt, fi]; rw [hg]; simp [Fin.rev_succ],
            by ext a; dsimp only [g0, fl]; rw [hg]; simp⟩
        · rintro ⟨h1, h2⟩
          ext j a
          refine Fin.cases ?_ (fun k ↦ ?_) j
          · have := congrFun h2 a; simpa [g0, fl] using this
          · have := congrFun (congrFun h1 k) a; simpa [gt, fi, Fin.rev_succ] using this
      change (if gt = spinorPowRevNot n r fi then (spinorPowDualCoeff r s n fi : R) else 0) *
          (if g0 = spinorNotEquiv r fl then (spinorDualCoeff r s fl : R) else 0) = _
      by_cases h1 : gt = spinorPowRevNot n r fi <;> by_cases h2 : g0 = spinorNotEquiv r fl
      · have hg : g = spinorPowRevNot (n + 1) r f := hcond.mpr ⟨h1, h2⟩
        simp only [h1, h2, hg, ↓reduceIte, spinorPowDualCoeff, Fin.prod_univ_castSucc,
          Units.val_mul]; rfl
      · have hg : g ≠ spinorPowRevNot (n + 1) r f := fun h ↦ h2 (hcond.mp h).2
        simp [h1, h2, hg]
      · have hg : g ≠ spinorPowRevNot (n + 1) r f := fun h ↦ h1 (hcond.mp h).1
        simp [h1, h2, hg]
      · have hg : g ≠ spinorPowRevNot (n + 1) r f := fun h ↦ h1 (hcond.mp h).1
        simp [h1, h2, hg]
    · intro z _ hz
      simp only [Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.prodAssoc_apply,
        Equiv.prodAssoc_symm_apply, Prod.map_apply, finSnocEquiv_apply, finConsEquiv,
        Equiv.coe_fn_mk, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases h1 : z.1 = fi
      · have h2 : z.2.2 ≠ gt := fun h ↦
          hz (Prod.ext h1 (Prod.ext (Subsingleton.elim _ _) h))
        dsimp only [gt] at h2
        simp [h2]
      · dsimp only [fi] at h1
        simp [h1]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Nested coevaluation $\eta_n : \mathbf{1} \to S^{\otimes n} \otimes S^{\otimes n}$. -/
def spinorPowEta (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) :
    (n : ℕ) → SoOddQHom (SoOddQMod.trivial r R s)
      ((SoOddQMod.spinorPow r R s n).tensor (SoOddQMod.spinorPow r R s n))
  | 0 =>
    (SoOddQHom.tensorHom (spinorPowZeroIsoInv r R s) (spinorPowZeroIsoInv r R s)).comp
      (SoOddQHom.tensorOneRightInv (SoOddQMod.trivial r R s))
  | n + 1 =>
    let S := SoOddQMod.spinor r R s
    let Sn := SoOddQMod.spinorPow r R s n
    let step1 := (SoOddQHom.tensorHom (SoOddQHom.id Sn) (SoOddQHom.tensorOneLeftInv Sn)).comp
      (spinorPowEta r R s n)
    let step2 := (SoOddQHom.tensorHom (SoOddQHom.id Sn)
      (SoOddQHom.tensorHom (spinorEta r R s) (SoOddQHom.id Sn))).comp step1
    let step3 := (SoOddQHom.tensorHom (SoOddQHom.id Sn) (SoOddQHom.tensorAssoc S S Sn)).comp step2
    let step4 := (SoOddQHom.tensorAssocInv Sn S (S.tensor Sn)).comp step3
    (SoOddQHom.tensorHom (spinorPowJoinRight r R s n) (spinorPowJoinLeft r R s n)).comp step4

@[simp]
lemma spinorPowEta_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) :
    ∀ (n : ℕ) (p : (Fin n → Fin r → Bool) × (Fin n → Fin r → Bool)) (u : PUnit.{1}),
      (spinorPowEta r R s n).toMatrix p u =
        if p.1 = spinorPowRevNot n r p.2 then (((spinorPowDualCoeff r s n p.2)⁻¹ : Rˣ) : R) else 0
  | 0, ⟨f, g⟩, u => by
    have hfg : f = spinorPowRevNot 0 r g := Subsingleton.elim _ _
    simp only [spinorPowEta, SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix]
    rw [Matrix.mul_apply, Finset.sum_eq_single (PUnit.unit, PUnit.unit)]
    · simp [Matrix.kroneckerMap_apply, hfg, spinorPowDualCoeff]
    · intro z _ hz; exact (hz (Subsingleton.elim _ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  | n + 1, ⟨f, g⟩, u => by
    have ih := spinorPowEta_toMatrix r R s n
    let fi : Fin n → Fin r → Bool := fun j ↦ f j.castSucc
    let fl : Fin r → Bool := f (Fin.last n)
    let g0 : Fin r → Bool := g 0
    let gt : Fin n → Fin r → Bool := fun j ↦ g j.succ
    simp only [spinorPowEta, SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix,
      SoOddQHom.id_toMatrix]
    have hJ : ∀ y x, ((spinorPowJoinRight r R s n).toMatrix ⊗ₖ
          (spinorPowJoinLeft r R s n).toMatrix) y x =
        if y = (Equiv.prodCongr (finSnocEquiv n (Fin r → Bool)).symm
          (finConsEquiv n (Fin r → Bool)).symm) x then 1 else 0 := by
      rintro ⟨y1, y2⟩ ⟨x1, x2⟩
      rw [Matrix.kroneckerMap_apply, spinorPowJoinRight_toMatrix, spinorPowJoinLeft_toMatrix]
      simp only [Equiv.prodCongr_apply, Prod.map_apply, Prod.mk.injEq]
      by_cases h1 : y1 = (finSnocEquiv n _).symm x1 <;>
        by_cases h2 : y2 = (finConsEquiv n _).symm x2 <;>
        simp only [h1, h2, ↓reduceIte, mul_one, mul_zero, and_self, and_false, false_and]
    have hA : ∀ y x, ((1 : Matrix (Fin n → Fin r → Bool) (Fin n → Fin r → Bool) R) ⊗ₖ
          (SoOddQHom.tensorAssoc (SoOddQMod.spinor r R s) (SoOddQMod.spinor r R s)
            (SoOddQMod.spinorPow r R s n)).toMatrix) y x =
        if y = (Equiv.prodCongr (Equiv.refl (Fin n → Fin r → Bool))
          (Equiv.prodAssoc _ _ _)) x then 1 else 0 := by
      rintro ⟨y1, y2⟩ ⟨x1, x2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, SoOddQHom.tensorAssoc_toMatrix,
        Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.prodAssoc_apply, Prod.map_apply,
        Prod.mk.injEq]
      by_cases h1 : y1 = x1 <;> by_cases h2 : y2 = (x2.1.1, (x2.1.2, x2.2)) <;> simp [h1, h2]
    have hL : ∀ y x, ((1 : Matrix (Fin n → Fin r → Bool) (Fin n → Fin r → Bool) R) ⊗ₖ
          (SoOddQHom.tensorOneLeftInv (SoOddQMod.spinorPow r R s n)).toMatrix) y x =
        if y = (Equiv.prodCongr (Equiv.refl (Fin n → Fin r → Bool))
          (Equiv.punitProd _).symm) x then 1 else 0 := by
      rintro ⟨y1, y2⟩ ⟨x1, x2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, SoOddQHom.tensorOneLeftInv_toMatrix,
        Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.punitProd_symm_apply, Prod.map_apply,
        Prod.mk.injEq]
      by_cases h1 : y1 = x1 <;> by_cases h2 : y2 = (PUnit.unit, x2) <;> simp [h1, h2]
    rw [perm_mul_apply _ _ hJ,
      perm_mul_apply (Equiv.prodAssoc _ _ _).symm _ (SoOddQHom.tensorAssocInv_toMatrix _ _ _),
      perm_mul_apply _ _ hA]
    rw [kronecker_id_left_mul_apply, Finset.sum_eq_single (PUnit.unit, gt)]
    · rw [perm_mul_apply _ _ hL, ih]
      simp only [Equiv.prodCongr_symm, Equiv.symm_symm, Equiv.refl_symm, Equiv.prodCongr_apply,
        Equiv.refl_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.punitProd_apply,
        Prod.map_apply, finSnocEquiv_apply, finConsEquiv, Equiv.coe_fn_mk,
        Matrix.kroneckerMap_apply, Matrix.one_apply, spinorEta_toMatrix, gt, ↓reduceIte, mul_one]
      have hcond : f = spinorPowRevNot (n + 1) r g ↔
          fl = spinorNotEquiv r g0 ∧ fi = spinorPowRevNot n r gt := by
        constructor
        · intro hf
          refine ⟨by ext a; dsimp only [fl, g0]; rw [hf]; simp,
            by ext j a; dsimp only [fi, gt]; rw [hf]; simp [Fin.rev_castSucc]⟩
        · rintro ⟨h1', h2'⟩
          ext j a
          refine Fin.lastCases ?_ (fun k ↦ ?_) j
          · have := congrFun h1' a; simpa [fl, g0] using this
          · have := congrFun (congrFun h2' k) a; simpa [fi, gt, Fin.rev_castSucc] using this
      change (if fl = spinorNotEquiv r g0 then (((spinorDualCoeff r s g0)⁻¹ : Rˣ) : R) else 0) *
          (if fi = spinorPowRevNot n r gt then (((spinorPowDualCoeff r s n gt)⁻¹ : Rˣ) : R)
            else 0) = _
      by_cases ha : fl = spinorNotEquiv r g0 <;> by_cases hb : fi = spinorPowRevNot n r gt
      · have hf : f = spinorPowRevNot (n + 1) r g := hcond.mpr ⟨ha, hb⟩
        simp only [ha, hb, hf, ↓reduceIte, spinorPowDualCoeff, Fin.prod_univ_succ, mul_inv_rev,
          Units.val_mul]
        rw [mul_comm]
      · have hf : f ≠ spinorPowRevNot (n + 1) r g := fun h ↦ hb (hcond.mp h).2
        simp [ha, hb, hf]
      · have hf : f ≠ spinorPowRevNot (n + 1) r g := fun h ↦ ha (hcond.mp h).1
        simp [ha, hb, hf]
      · have hf : f ≠ spinorPowRevNot (n + 1) r g := fun h ↦ ha (hcond.mp h).1
        simp [ha, hb, hf]
    · intro k _ hk
      simp only [Equiv.prodCongr_symm, Equiv.symm_symm, Equiv.refl_symm, Equiv.prodCongr_apply,
        Equiv.refl_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Prod.map_apply,
        finSnocEquiv_apply, finConsEquiv, Equiv.coe_fn_mk, Matrix.kroneckerMap_apply,
        Matrix.one_apply]
      have hne : gt ≠ k.2 := fun h ↦ hk (Prod.ext (Subsingleton.elim _ _) h.symm)
      dsimp only [gt] at hne
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Right-dual zigzag identity $(\varepsilon_n \otimes \mathrm{id}) \circ \alpha^{-1} \circ
(\mathrm{id} \otimes \eta_n) = \mathrm{id}$ (up to unitors). -/
lemma spinorPow_zigzag_right (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) :
    ((SoOddQHom.tensorOneLeft _).comp
      ((SoOddQHom.tensorHom (spinorPowEps r R s n) (SoOddQHom.id _)).comp
        ((SoOddQHom.tensorAssocInv _ _ _).comp
          ((SoOddQHom.tensorHom (SoOddQHom.id _) (spinorPowEta r R s n)).comp
            (SoOddQHom.tensorOneRightInv (SoOddQMod.spinorPow r R s n)))))) =
      SoOddQHom.id (SoOddQMod.spinorPow r R s n) := by
  ext y x
  simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix]
  rw [perm_mul_apply (Equiv.punitProd _) _
      (SoOddQHom.tensorOneLeft_toMatrix (SoOddQMod.spinorPow r R s n)),
    kronecker_id_right_mul_apply]
  simp only [Equiv.punitProd_symm_apply]
  rw [Finset.sum_eq_single (x, spinorPowRevNot n r x)]
  · rw [perm_mul_apply (Equiv.prodAssoc _ _ _).symm _ (SoOddQHom.tensorAssocInv_toMatrix _ _ _),
      kronecker_id_left_mul_apply, Finset.sum_eq_single PUnit.unit]
    · simp only [Equiv.symm_symm, Equiv.prodAssoc_apply, spinorPowEps_toMatrix,
        spinorPowEta_toMatrix, SoOddQHom.tensorOneRightInv_toMatrix, Matrix.one_apply,
        ↓reduceIte, mul_one]
      have hiff : spinorPowRevNot n r x = spinorPowRevNot n r y ↔ y = x := by
        rw [(spinorPowRevNot n r).injective.eq_iff, eq_comm]
      simp only [hiff]
      by_cases hy : y = x
      · subst hy; simp [← Units.val_mul]
      · simp [hy]
    · intro k _ hk; exact (hk (Subsingleton.elim _ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk
    rw [perm_mul_apply (Equiv.prodAssoc _ _ _).symm _ (SoOddQHom.tensorAssocInv_toMatrix _ _ _),
      kronecker_id_left_mul_apply, Finset.sum_eq_single PUnit.unit]
    · simp only [Equiv.symm_symm, Equiv.prodAssoc_apply, spinorPowEps_toMatrix,
        spinorPowEta_toMatrix, SoOddQHom.tensorOneRightInv_toMatrix]
      by_cases h1 : k.1 = x
      · have h2 : k.2 ≠ spinorPowRevNot n r k.1 := fun h ↦
          hk (Prod.ext h1 (by rwa [h1] at h))
        simp [h2]
      · simp [h1]
    · intro z _ hz; exact (hz (Subsingleton.elim _ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Second zigzag identity $(\mathrm{id} \otimes \varepsilon_n) \circ \alpha \circ
(\eta_n \otimes \mathrm{id}) = \mathrm{id}$ (up to unitors). -/
lemma spinorPow_zigzag_left (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) :
    ((SoOddQHom.tensorOneRight _).comp
      ((SoOddQHom.tensorHom (SoOddQHom.id _) (spinorPowEps r R s n)).comp
        ((SoOddQHom.tensorAssoc _ _ _).comp
          ((SoOddQHom.tensorHom (spinorPowEta r R s n) (SoOddQHom.id _)).comp
            (SoOddQHom.tensorOneLeftInv (SoOddQMod.spinorPow r R s n)))))) =
      SoOddQHom.id (SoOddQMod.spinorPow r R s n) := by
  ext y x
  simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix]
  rw [perm_mul_apply (Equiv.prodPUnit _) _
      (SoOddQHom.tensorOneRight_toMatrix (SoOddQMod.spinorPow r R s n)),
    kronecker_id_left_mul_apply]
  simp only [Equiv.prodPUnit_symm_apply]
  rw [Finset.sum_eq_single (spinorPowRevNot n r x, x)]
  · rw [perm_mul_apply (Equiv.prodAssoc _ _ _) _ (SoOddQHom.tensorAssoc_toMatrix _ _ _),
      kronecker_id_right_mul_apply, Finset.sum_eq_single PUnit.unit]
    · simp only [Equiv.prodAssoc_symm_apply, spinorPowEps_toMatrix, spinorPowEta_toMatrix,
        SoOddQHom.tensorOneLeftInv_toMatrix, Matrix.one_apply,
        show spinorPowRevNot n r (spinorPowRevNot n r x) = x from (spinorPowRevNot n r).left_inv x,
        ↓reduceIte, mul_one]
      by_cases hy : y = x
      · subst hy; simp [← Units.val_mul]
      · simp [hy]
    · intro k _ hk; exact (hk (Subsingleton.elim _ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk
    rw [perm_mul_apply (Equiv.prodAssoc _ _ _) _ (SoOddQHom.tensorAssoc_toMatrix _ _ _),
      kronecker_id_right_mul_apply, Finset.sum_eq_single PUnit.unit]
    · simp only [Equiv.prodAssoc_symm_apply, spinorPowEps_toMatrix, spinorPowEta_toMatrix,
        SoOddQHom.tensorOneLeftInv_toMatrix]
      by_cases h2 : k.2 = x
      · by_cases h1 : k.2 = spinorPowRevNot n r k.1
        · exfalso; apply hk
          have hk1 : k.1 = spinorPowRevNot n r x := by
            rw [← h2, h1]; exact ((spinorPowRevNot n r).left_inv k.1).symm
          exact Prod.ext hk1 h2
        · simp [h1]
      · simp [h2]
    · intro z _ hz; exact (hz (Subsingleton.elim _ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Right-dual mate $f^\vee : S^{\otimes n} \to S^{\otimes m}$ of $f : S^{\otimes m} \to
S^{\otimes n}$. -/
def spinorPowMate {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ} {m n : ℕ}
    (f : SoOddQHom (SoOddQMod.spinorPow r R s m) (SoOddQMod.spinorPow r R s n)) :
    SoOddQHom (SoOddQMod.spinorPow r R s n) (SoOddQMod.spinorPow r R s m) :=
  (SoOddQHom.tensorOneLeft _).comp
    ((SoOddQHom.tensorHom (spinorPowEps r R s n) (SoOddQHom.id _)).comp
      ((SoOddQHom.tensorAssocInv _ _ _).comp
        ((SoOddQHom.tensorHom (SoOddQHom.id _)
          ((SoOddQHom.tensorHom f (SoOddQHom.id _)).comp (spinorPowEta r R s m))).comp
          (SoOddQHom.tensorOneRightInv (SoOddQMod.spinorPow r R s n)))))

@[simp]
lemma spinorPowMate_toMatrix {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ} {m n : ℕ}
    (f : SoOddQHom (SoOddQMod.spinorPow r R s m) (SoOddQMod.spinorPow r R s n))
    (y : Fin m → Fin r → Bool) (x : Fin n → Fin r → Bool) :
    (spinorPowMate f).toMatrix y x =
      (spinorPowDualCoeff r s n x : R) * ((spinorPowDualCoeff r s m y)⁻¹ : Rˣ) *
        f.toMatrix (spinorPowRevNot n r x) (spinorPowRevNot m r y) := by
  simp only [spinorPowMate, SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix,
    SoOddQHom.id_toMatrix]
  rw [perm_mul_apply (Equiv.punitProd _) _
      (SoOddQHom.tensorOneLeft_toMatrix (SoOddQMod.spinorPow r R s m)),
    kronecker_id_right_mul_apply]
  simp only [Equiv.punitProd_symm_apply]
  rw [Finset.sum_eq_single (x, spinorPowRevNot n r x)]
  · rw [perm_mul_apply (Equiv.prodAssoc _ _ _).symm _ (SoOddQHom.tensorAssocInv_toMatrix _ _ _),
      kronecker_id_left_mul_apply, Finset.sum_eq_single PUnit.unit]
    · simp only [Equiv.symm_symm, Equiv.prodAssoc_apply, spinorPowEps_toMatrix,
        SoOddQHom.tensorOneRightInv_toMatrix, ↓reduceIte, mul_one]
      rw [kronecker_id_right_mul_apply, Finset.sum_eq_single (spinorPowRevNot m r y)]
      · simp only [spinorPowEta_toMatrix, ↓reduceIte]; ring
      · intro k _ hk; simp [spinorPowEta_toMatrix, hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro z _ hz; exact (hz (Subsingleton.elim _ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk
    rw [perm_mul_apply (Equiv.prodAssoc _ _ _).symm _ (SoOddQHom.tensorAssocInv_toMatrix _ _ _),
      kronecker_id_left_mul_apply, Finset.sum_eq_single PUnit.unit]
    · simp only [Equiv.symm_symm, Equiv.prodAssoc_apply, spinorPowEps_toMatrix,
        SoOddQHom.tensorOneRightInv_toMatrix]
      by_cases h1 : k.1 = x
      · have h2 : k.2 ≠ spinorPowRevNot n r k.1 := fun h ↦
          hk (Prod.ext h1 (by rwa [h1] at h))
        simp [h2]
      · simp [h1]
    · intro z _ hz; exact (hz (Subsingleton.elim _ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Scalar sign $(-1)^{r(r+1)/2} \in R^\times$ for the pivotal isomorphism on $S$. -/
def spinorPivotalSign (r : ℕ) (R : Type*) [CommRing R] : Rˣ :=
  (-1 : Rˣ) ^ (r * (r + 1) / 2)

@[simp]
lemma spinorPivotalSign_sq (r : ℕ) (R : Type*) [CommRing R] :
    spinorPivotalSign r R ^ 2 = 1 := by
  unfold spinorPivotalSign
  rw [← pow_mul, mul_comm, pow_mul]; simp

private lemma spinorPivotalSign_pow_sq (r : ℕ) (R : Type*) [CommRing R] (n : ℕ) :
    ((spinorPivotalSign r R ^ n : Rˣ) : R) * ((spinorPivotalSign r R ^ n : Rˣ) : R) = 1 := by
  rw [← Units.val_mul, ← pow_add, show n + n = 2 * n by omega, pow_mul,
    spinorPivotalSign_sq, one_pow, Units.val_one]

/-- Scalar pivotal isomorphism $p_n = ((-1)^{r(r+1)/2})^n \mathrm{id} : S^{\otimes n} \to
S^{\otimes n}$. -/
def spinorPowPivotal (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) :
    SoOddQHom (SoOddQMod.spinorPow r R s n) (SoOddQMod.spinorPow r R s n) :=
  SoOddQHom.smul (((spinorPivotalSign r R ^ n : Rˣ) : R))
    (SoOddQHom.id (SoOddQMod.spinorPow r R s n))

@[simp]
lemma spinorPowPivotal_toMatrix (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) :
    (spinorPowPivotal r R s n).toMatrix =
      ((spinorPivotalSign r R ^ n : Rˣ) : R) • (1 : Matrix (Fin n → Fin r → Bool) _ R) := rfl

@[simp]
lemma spinorPowPivotal_comp_self (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) :
    (spinorPowPivotal r R s n).comp (spinorPowPivotal r R s n) =
      SoOddQHom.id (SoOddQMod.spinorPow r R s n) := by
  ext y x
  simp only [SoOddQHom.comp_toMatrix, spinorPowPivotal_toMatrix, SoOddQHom.id_toMatrix,
    Matrix.mul_smul, smul_smul, mul_one, spinorPivotalSign_pow_sq, one_smul]

/-- Naturality of the scalar pivotal isomorphism with respect to the double right-dual mate:
$p_n \circ f = f^{\vee\vee} \circ p_m$. -/
theorem spinorPowPivotal_naturality {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ} {m n : ℕ}
    (f : SoOddQHom (SoOddQMod.spinorPow r R s m) (SoOddQMod.spinorPow r R s n)) :
    (spinorPowPivotal r R s n).comp f =
      (spinorPowMate (spinorPowMate f)).comp (spinorPowPivotal r R s m) := by
  ext y x
  simp only [SoOddQHom.comp_toMatrix, spinorPowPivotal_toMatrix, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, spinorPowMate_toMatrix,
    show spinorPowRevNot n r (spinorPowRevNot n r y) = y from (spinorPowRevNot n r).left_inv y,
    show spinorPowRevNot m r (spinorPowRevNot m r x) = x from (spinorPowRevNot m r).left_inv x]
  by_cases hf : f.toMatrix y x = 0
  · simp [hf]
  · have hwt : (SoOddQMod.spinorPow r R s n).wt y = (SoOddQMod.spinorPow r R s m).wt x :=
      f.wt_eq y x hf
    have hr1 := spinorPowDualCoeff_mul_inv_revNot r s m x
    have hr2 := spinorPowDualCoeff_mul_inv_revNot r s n (spinorPowRevNot n r y)
    rw [show spinorPowRevNot n r (spinorPowRevNot n r y) = y from (spinorPowRevNot n r).left_inv y,
      spinorPowRevNot_wt, soOddWeightDot_neg_right, hwt] at hr2
    have hprod :
        spinorPowDualCoeff r s m x * (spinorPowDualCoeff r s m (spinorPowRevNot m r x))⁻¹ *
        (spinorPowDualCoeff r s n (spinorPowRevNot n r y) * (spinorPowDualCoeff r s n y)⁻¹) =
        spinorPivotalSign r R ^ m * spinorPivotalSign r R ^ n := by
      rw [hr1, hr2]
      unfold spinorPivotalSign
      let e := soOddWeightDot r (soOddTwoRho r) ((SoOddQMod.spinorPow r R s m).wt x)
      have hz : (s ^ 2) ^ e * (s ^ 2) ^ (-e) = 1 := by
        rw [← zpow_add]; simp
      rw [mul_mul_mul_comm, hz, mul_one]
    have hcoeff :
        (spinorPowDualCoeff r s m x : R) * ((spinorPowDualCoeff r s n y)⁻¹ : Rˣ) *
          ((spinorPowDualCoeff r s n (spinorPowRevNot n r y) : R) *
            ((spinorPowDualCoeff r s m (spinorPowRevNot m r x))⁻¹ : Rˣ)) *
          ((spinorPivotalSign r R ^ m : Rˣ) : R) =
        ((spinorPivotalSign r R ^ n : Rˣ) : R) := by
      have hm : (spinorPowDualCoeff r s m x : R) * ((spinorPowDualCoeff r s n y)⁻¹ : Rˣ) *
          ((spinorPowDualCoeff r s n (spinorPowRevNot n r y) : R) *
            ((spinorPowDualCoeff r s m (spinorPowRevNot m r x))⁻¹ : Rˣ)) =
          ((spinorPivotalSign r R ^ m * spinorPivotalSign r R ^ n : Rˣ) : R) := by
        rw [← hprod]; simp only [Units.val_mul]; ring
      rw [hm, Units.val_mul]
      linear_combination ((spinorPivotalSign r R ^ n : Rˣ) : R) * spinorPivotalSign_pow_sq r R m
    calc ((spinorPivotalSign r R ^ n : Rˣ) : R) * f.toMatrix y x
        = ((spinorPowDualCoeff r s m x : R) * ((spinorPowDualCoeff r s n y)⁻¹ : Rˣ) *
            ((spinorPowDualCoeff r s n (spinorPowRevNot n r y) : R) *
              ((spinorPowDualCoeff r s m (spinorPowRevNot m r x))⁻¹ : Rˣ)) *
            ((spinorPivotalSign r R ^ m : Rˣ) : R)) * f.toMatrix y x := by rw [hcoeff]
      _ = _ := by ring

/-- Multiplicativity of the scalar pivotal isomorphism under `spinorPowAddIso`. -/
lemma spinorPowPivotal_add (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a b : ℕ) :
    (spinorPowPivotal r R s (a + b)).comp (spinorPowAddIso r R s a b) =
      (spinorPowAddIso r R s a b).comp
        (SoOddQHom.tensorHom (spinorPowPivotal r R s a) (spinorPowPivotal r R s b)) := by
  ext y x
  simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, spinorPowPivotal_toMatrix,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.kronecker_smul, Matrix.smul_kronecker,
    Matrix.one_kronecker_one, Matrix.mul_one, smul_smul, pow_add, Units.val_mul]
  rw [mul_comm]

/-- Right pivotal trace formula:
$\varepsilon_n \circ ((p_n \circ f) \otimes \mathrm{id}) \circ \eta_n =
\mathrm{tr}(K_{2\rho} f)$. -/
theorem spinorPow_rightTrace_eq {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ} {n : ℕ}
    (f : SoOddQHom (SoOddQMod.spinorPow r R s n) (SoOddQMod.spinorPow r R s n)) :
    ((spinorPowEps r R s n).comp
      ((SoOddQHom.tensorHom ((spinorPowPivotal r R s n).comp f) (SoOddQHom.id _)).comp
        (spinorPowEta r R s n))).toMatrix PUnit.unit PUnit.unit =
      Matrix.trace ((SoOddQMod.spinorPow r R s n).kTwoRhoOp * f.toMatrix) := by
  simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix,
    spinorPowPivotal_toMatrix, Matrix.smul_mul, Matrix.one_mul, Matrix.trace, Matrix.diag]
  rw [Matrix.mul_apply]
  have hinner : ∀ g : (Fin n → Fin r → Bool) × (Fin n → Fin r → Bool),
      (((((spinorPivotalSign r R ^ n : Rˣ) : R) • f.toMatrix) ⊗ₖ
          (1 : Matrix (Fin n → Fin r → Bool) (Fin n → Fin r → Bool) R)) *
        (spinorPowEta r R s n).toMatrix) g PUnit.unit =
      ((spinorPivotalSign r R ^ n : Rˣ) : R) * f.toMatrix g.1 (spinorPowRevNot n r g.2) *
        ((spinorPowDualCoeff r s n g.2)⁻¹ : Rˣ) := fun g ↦ by
    rw [kronecker_id_right_mul_apply, Finset.sum_eq_single (spinorPowRevNot n r g.2)]
    · simp only [Matrix.smul_apply, smul_eq_mul, spinorPowEta_toMatrix, ↓reduceIte]
    · intro k _ hk; simp [spinorPowEta_toMatrix, hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hinner, spinorPowEps_toMatrix]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single (spinorPowRevNot n r a)]
  · rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte,
        show spinorPowRevNot n r (spinorPowRevNot n r a) = a from (spinorPowRevNot n r).left_inv a,
        SoOddQMod.kTwoRhoOp_apply]
      have hr := spinorPowDualCoeff_mul_inv_revNot r s n a
      have hcoef : (spinorPowDualCoeff r s n a : R) *
          ((spinorPowDualCoeff r s n (spinorPowRevNot n r a))⁻¹ : Rˣ) *
          ((spinorPivotalSign r R ^ n : Rˣ) : R) =
          (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
            ((SoOddQMod.spinorPow r R s n).wt a) : Rˣ) : R) := by
        rw [← Units.val_mul, hr, Units.val_mul]
        change ((spinorPivotalSign r R ^ n : Rˣ) : R) *
            (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
              ((SoOddQMod.spinorPow r R s n).wt a) : Rˣ) : R) *
            ((spinorPivotalSign r R ^ n : Rˣ) : R) = _
        linear_combination (((s ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
          ((SoOddQMod.spinorPow r R s n).wt a) : Rˣ) : R) * spinorPivotalSign_pow_sq r R n
      calc (spinorPowDualCoeff r s n a : R) *
            (((spinorPivotalSign r R ^ n : Rˣ) : R) * f.toMatrix a a *
              ((spinorPowDualCoeff r s n (spinorPowRevNot n r a))⁻¹ : Rˣ))
          = ((spinorPowDualCoeff r s n a : R) *
              ((spinorPowDualCoeff r s n (spinorPowRevNot n r a))⁻¹ : Rˣ) *
              ((spinorPivotalSign r R ^ n : Rˣ) : R)) * f.toMatrix a a := by ring
        _ = _ := by rw [hcoef]
    · intro k _ hk; rw [SoOddQMod.kTwoRhoOp_apply]; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro b _ hb; simp [hb]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Left pivotal trace formula:
$\varepsilon_n \circ (\mathrm{id} \otimes (p_n \circ f)) \circ \eta_n =
\mathrm{tr}(K_{-2\rho} f)$. -/
theorem spinorPow_leftTrace_eq {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ} {n : ℕ}
    (f : SoOddQHom (SoOddQMod.spinorPow r R s n) (SoOddQMod.spinorPow r R s n)) :
    ((spinorPowEps r R s n).comp
      ((SoOddQHom.tensorHom (SoOddQHom.id _) ((spinorPowPivotal r R s n).comp f)).comp
        (spinorPowEta r R s n))).toMatrix PUnit.unit PUnit.unit =
      Matrix.trace ((SoOddQMod.spinorPow r R s n).neg.kTwoRhoOp * f.toMatrix) := by
  simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix,
    spinorPowPivotal_toMatrix, Matrix.smul_mul, Matrix.one_mul, Matrix.trace, Matrix.diag]
  rw [Matrix.mul_apply]
  have hinner : ∀ g : (Fin n → Fin r → Bool) × (Fin n → Fin r → Bool),
      (((1 : Matrix (Fin n → Fin r → Bool) (Fin n → Fin r → Bool) R) ⊗ₖ
          (((spinorPivotalSign r R ^ n : Rˣ) : R) • f.toMatrix)) *
        (spinorPowEta r R s n).toMatrix) g PUnit.unit =
      ((spinorPivotalSign r R ^ n : Rˣ) : R) * f.toMatrix g.2 (spinorPowRevNot n r g.1) *
        ((spinorPowDualCoeff r s n (spinorPowRevNot n r g.1))⁻¹ : Rˣ) := fun g ↦ by
    rw [kronecker_id_left_mul_apply, Finset.sum_eq_single (spinorPowRevNot n r g.1)]
    · simp only [Matrix.smul_apply, smul_eq_mul, spinorPowEta_toMatrix,
        show spinorPowRevNot n r (spinorPowRevNot n r g.1) = g.1 from
          (spinorPowRevNot n r).left_inv g.1, ↓reduceIte]
    · intro k _ hk
      have hne : g.1 ≠ spinorPowRevNot n r k := fun h ↦
        hk (by
          have h2 := congrArg (spinorPowRevNot n r) h
          rw [show spinorPowRevNot n r (spinorPowRevNot n r k) = k from
            (spinorPowRevNot n r).left_inv k] at h2
          exact h2.symm)
      simp [spinorPowEta_toMatrix, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hinner, spinorPowEps_toMatrix]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single (spinorPowRevNot n r b)]
  · rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte,
        show spinorPowRevNot n r (spinorPowRevNot n r b) = b from (spinorPowRevNot n r).left_inv b,
        SoOddQMod.kTwoRhoOp_apply, SoOddQMod.neg_wt, soOddWeightDot_neg_right]
      have hr := spinorPowDualCoeff_mul_inv_revNot r s n (spinorPowRevNot n r b)
      rw [show spinorPowRevNot n r (spinorPowRevNot n r b) = b from
        (spinorPowRevNot n r).left_inv b, spinorPowRevNot_wt, soOddWeightDot_neg_right] at hr
      have hcoef : (spinorPowDualCoeff r s n (spinorPowRevNot n r b) : R) *
          ((spinorPowDualCoeff r s n b)⁻¹ : Rˣ) *
          ((spinorPivotalSign r R ^ n : Rˣ) : R) =
          (((s ^ 2) ^ (-soOddWeightDot r (soOddTwoRho r)
            ((SoOddQMod.spinorPow r R s n).wt b)) : Rˣ) : R) := by
        rw [← Units.val_mul, hr, Units.val_mul]
        change ((spinorPivotalSign r R ^ n : Rˣ) : R) *
            (((s ^ 2) ^ (-soOddWeightDot r (soOddTwoRho r)
              ((SoOddQMod.spinorPow r R s n).wt b)) : Rˣ) : R) *
            ((spinorPivotalSign r R ^ n : Rˣ) : R) = _
        linear_combination (((s ^ 2) ^ (-soOddWeightDot r (soOddTwoRho r)
          ((SoOddQMod.spinorPow r R s n).wt b)) : Rˣ) : R) * spinorPivotalSign_pow_sq r R n
      calc (spinorPowDualCoeff r s n (spinorPowRevNot n r b) : R) *
            (((spinorPivotalSign r R ^ n : Rˣ) : R) * f.toMatrix b b *
              ((spinorPowDualCoeff r s n b)⁻¹ : Rˣ))
          = ((spinorPowDualCoeff r s n (spinorPowRevNot n r b) : R) *
              ((spinorPowDualCoeff r s n b)⁻¹ : Rˣ) *
              ((spinorPivotalSign r R ^ n : Rˣ) : R)) * f.toMatrix b b := by ring
        _ = _ := by rw [hcoef]
    · intro k _ hk; rw [SoOddQMod.kTwoRhoOp_apply]; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a _ ha
    have hne : b ≠ spinorPowRevNot n r a := fun h ↦
      ha (by
        have h2 := congrArg (spinorPowRevNot n r) h
        rw [show spinorPowRevNot n r (spinorPowRevNot n r a) = a from
          (spinorPowRevNot n r).left_inv a] at h2
        exact h2.symm)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

end NestedDuality

end CategoryTheory

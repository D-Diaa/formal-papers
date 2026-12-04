module

public import PaperLib.CategoryTheory.Equivalence.OuterAut

import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Hölder's Theorem on Automorphisms of Finite Symmetric Groups

This module formalizes Hölder's theorem for finite symmetric groups: for every finite type `α`
with `Fintype.card α ≠ 6`, every group automorphism of `Equiv.Perm α` preserves transpositions
(`Equiv.Perm.isSwap_map_of_mulAut`) and is given by conjugation by a permutation
(`Equiv.Perm.exists_conj_of_mulAut`). Consequently `MulAut.innerAut (Equiv.Perm α) = ⊤`
(`Equiv.Perm.innerAut_eq_top_of_card_ne_six`) and `MulAut.OutAut (Equiv.Perm α)` is subsingleton
(`Equiv.Perm.outAut_subsingleton_of_card_ne_six`).

We also provide concrete witnesses illustrating nontrivial inner automorphisms on `Fin 7`
(`Equiv.Perm.exists_mulAut_fin_seven_conj_witness`) and the conjugacy-class size collision at
cardinality `6` (`Equiv.Perm.not_isSwap_involution_six_witness`), where both `swap 0 1` and the
triple involution `swap 0 1 * swap 2 3 * swap 4 5` have conjugacy class of size `15`.

## Main declarations

- `Equiv.Perm.isSwap_map_of_mulAut`: every automorphism of `Perm α` (`card α ≠ 6`) preserves
  transpositions.
- `Equiv.Perm.exists_conj_of_mulAut`: every automorphism of `Perm α` (`card α ≠ 6`) is
  conjugation by some `τ : Perm α`.
- `Equiv.Perm.mulAut_mem_innerAut`: membership of every `φ : MulAut (Perm α)` in
  `MulAut.innerAut (Perm α)` when `card α ≠ 6`.
- `Equiv.Perm.innerAut_eq_top_of_card_ne_six`: `MulAut.innerAut (Perm α) = ⊤` when `card α ≠ 6`.
- `Equiv.Perm.outAut_subsingleton_of_card_ne_six`: `Subsingleton (MulAut.OutAut (Perm α))` when
  `card α ≠ 6`.
- `Equiv.Perm.exists_mulAut_fin_seven_conj_witness`: nontrivial automorphism witness on `Fin 7`.
- `Equiv.Perm.not_isSwap_involution_six_witness`: conjugacy-class size `15` witness on `Fin 6`.
-/

public section

open scoped Nat

namespace Equiv.Perm

/-! ### Conjugation, `permCongr`, and Transposition Support Helpers -/

section Helpers

private theorem permCongrHom_swap {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (x y : α) :
    e.permCongrHom (Equiv.swap x y) = Equiv.swap (e x) (e y) := by
  ext z
  simp only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.swap_apply_def,
    Equiv.symm_apply_eq]
  split_ifs <;> simp_all

private theorem isSwap_permCongr_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {σ : Perm α} :
    (e.permCongrHom σ).IsSwap ↔ σ.IsSwap := by
  constructor
  · rintro ⟨a, b, hab, h⟩
    refine ⟨e.symm a, e.symm b, e.symm.injective.ne hab, ?_⟩
    apply e.permCongrHom.injective
    rw [h, permCongrHom_swap, e.apply_symm_apply, e.apply_symm_apply]
  · rintro ⟨x, y, hxy, rfl⟩
    exact ⟨e x, e y, e.injective.ne hxy, permCongrHom_swap e x y⟩

private theorem isSwap_sq_eq_one {α : Type*} [DecidableEq α]
    {σ : Perm α} (hσ : σ.IsSwap) : σ ^ 2 = 1 := by
  rcases hσ with ⟨a, b, _, rfl⟩
  rw [pow_two, Equiv.swap_mul_self]

private theorem isSwap_ne_one {α : Type*} [DecidableEq α]
    {σ : Perm α} (hσ : σ.IsSwap) : σ ≠ 1 :=
  hσ.isCycle.ne_one

private theorem isSwap_eq_swap_of_mem_support {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Perm α} (hσ : σ.IsSwap) {x : α} (hx : x ∈ σ.support) :
    σ = Equiv.swap x (σ x) := by
  rcases hσ with ⟨a, b, _, rfl⟩
  rw [mem_support, Equiv.swap_apply_def] at hx
  split_ifs at hx with hxa hxb
  · subst hxa; simp
  · subst hxb; simp [Equiv.swap_comm]
  · exact absurd rfl hx

private theorem isSwap_ext_support {α : Type*} [Fintype α] [DecidableEq α]
    {σ₁ σ₂ : Perm α} (h₁ : σ₁.IsSwap) (h₂ : σ₂.IsSwap)
    (hsupp : σ₁.support = σ₂.support) : σ₁ = σ₂ := by
  rcases h₁ with ⟨a, b, hab, rfl⟩
  have ha : a ∈ σ₂.support := hsupp ▸ (by simp [hab])
  have hσa : σ₂ a ∈ ({a, b} : Finset α) := by
    rw [← support_swap hab, hsupp, apply_mem_support]
    exact ha
  have hne : σ₂ a ≠ a := mem_support.mp ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at hσa
  have hval : σ₂ a = b := hσa.resolve_left hne
  exact (isSwap_eq_swap_of_mem_support h₂ ha).trans (by rw [hval]) |>.symm

private theorem isSwap_support_nonempty_inter_of_mul_cube {α : Type*} [Fintype α] [DecidableEq α]
    {σ₁ σ₂ : Perm α} (h₁ : σ₁.IsSwap) (h₂ : σ₂.IsSwap)
    (hc : (σ₁ * σ₂) ^ 3 = 1) (hne : σ₁ * σ₂ ≠ 1) :
    ∃ x : α, x ∈ σ₁.support ∧ x ∈ σ₂.support := by
  rw [← Finset.not_disjoint_iff]
  intro hdisj
  have hcomm : Commute σ₁ σ₂ := (disjoint_iff_disjoint_support.mpr hdisj).commute
  have hsq : (σ₁ * σ₂) ^ 2 = 1 := by
    rw [hcomm.mul_pow, isSwap_sq_eq_one h₁, isSwap_sq_eq_one h₂, one_mul]
  apply hne
  calc
    σ₁ * σ₂ = (σ₁ * σ₂) ^ 2 * (σ₁ * σ₂) := by rw [hsq, one_mul]
    _ = (σ₁ * σ₂) ^ 3 := by rw [← pow_succ]
    _ = 1 := hc

private theorem eq_conj_of_eqOn_swap_zero {n : ℕ} [NeZero n]
    (φ : MulAut (Perm (Fin n))) (τ : Perm (Fin n))
    (h0 : ∀ i : Fin n, φ (Equiv.swap 0 i) = τ * Equiv.swap 0 i * τ⁻¹) :
    ∀ σ : Perm (Fin n), φ σ = τ * σ * τ⁻¹ := by
  have hswap : ∀ s : Perm (Fin n), s.IsSwap → φ s = τ * s * τ⁻¹ := by
    rintro _ ⟨a, b, _, rfl⟩
    by_cases ha : a = 0
    · subst ha; exact h0 b
    · by_cases hb : b = 0
      · subst hb; rw [Equiv.swap_comm a 0]; exact h0 a
      · have hdecomp : Equiv.swap a b =
            Equiv.swap 0 a * Equiv.swap 0 b * Equiv.swap 0 a := by
          ext x
          simp only [mul_apply, Equiv.swap_apply_def]
          split_ifs <;> simp_all
        rw [hdecomp, map_mul, map_mul, h0 a, h0 b]
        simp [mul_assoc]
  intro σ
  have hmem : σ ∈ Subgroup.closure {s : Perm (Fin n) | s.IsSwap} := by
    rw [closure_isSwap]; trivial
  refine Subgroup.closure_induction (fun s hs ↦ hswap s hs) (by simp)
    (fun x y _ _ hx hy ↦ ?_) (fun x _ hx ↦ ?_) hmem
  · rw [map_mul, hx, hy]
    simp only [mul_assoc, inv_mul_cancel_left]
  · rw [map_inv, hx]
    simp [mul_assoc]

end Helpers

/-! ### Transposition Preservation via Conjugacy-Class Cardinalities -/

section TranspositionPreservation

private theorem two_pow_mul_factorial_lt_two_mul_sub_two_factorial :
    ∀ k : ℕ, 4 ≤ k → 2 ^ (k - 1) * k ! < (2 * k - 2)!
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, hk => by omega
  | 3, hk => by omega
  | 4, _ => by decide
  | k + 5, _ => by
    have ih := two_pow_mul_factorial_lt_two_mul_sub_two_factorial (k + 4) (by omega)
    have hpow : 2 ^ (k + 4) = 2 * 2 ^ (k + 3) := by rw [pow_succ']
    have hfac1 : (k + 5)! = (k + 5) * (k + 4)! := Nat.factorial_succ (k + 4)
    have hfac2 : (2 * (k + 5) - 2)! =
        (2 * k + 8) * ((2 * k + 7) * (2 * (k + 4) - 2)!) := by
      have heq1 : 2 * (k + 5) - 2 = (2 * k + 7) + 1 := by omega
      have heq2 : 2 * k + 7 = (2 * k + 6) + 1 := by omega
      have heq3 : 2 * (k + 4) - 2 = 2 * k + 6 := by omega
      rw [heq1, Nat.factorial_succ, heq2, Nat.factorial_succ, heq3]
    have hmul_le : (2 * k + 8) * 7 ≤ (2 * k + 8) * (2 * k + 7) :=
      Nat.mul_le_mul_left (2 * k + 8) (by omega)
    have hstep : 2 * (k + 5) < (2 * k + 8) * (2 * k + 7) := by omega
    have hpos : 0 < 2 ^ (k + 3) * (k + 4)! := by positivity
    calc
      2 ^ (k + 5 - 1) * (k + 5)!
          = (2 * (k + 5)) * (2 ^ (k + 3) * (k + 4)!) := by
        rw [show k + 5 - 1 = k + 4 by omega, hpow, hfac1]; ring
      _ < ((2 * k + 8) * (2 * k + 7)) * (2 ^ (k + 3) * (k + 4)!) :=
        Nat.mul_lt_mul_of_pos_right hstep hpos
      _ < ((2 * k + 8) * (2 * k + 7)) * (2 * (k + 4) - 2)! :=
        Nat.mul_lt_mul_of_pos_left ih (by positivity)
      _ = (2 * (k + 5) - 2)! := by rw [hfac2, mul_assoc]

private theorem descFactorial_ne_two_pow_mul_factorial {n k : ℕ}
    (hn : n ≠ 6) (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    (n - 2).descFactorial (2 * k - 2) ≠ 2 ^ (k - 1) * k ! := by
  by_cases hk2 : k = 2
  · subst hk2
    have hdesc : (n - 2).descFactorial (2 * 2 - 2) = (n - 2) * (n - 3) := by
      rw [show 2 * 2 - 2 = 2 by rfl, Nat.descFactorial_succ, Nat.descFactorial_one]
      rw [mul_comm]; rfl
    have hrhs : 2 ^ (2 - 1) * 2 ! = 4 := by decide
    rw [hdesc, hrhs]
    rcases Nat.lt_or_ge n 7 with hn7 | hn7
    · have h45 : n = 4 ∨ n = 5 := by omega
      rcases h45 with rfl | rfl <;> decide
    · have hprod : 5 * 4 ≤ (n - 2) * (n - 3) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
  · by_cases hk3 : k = 3
    · subst hk3
      have hn7 : 7 ≤ n := by omega
      have hrhs : 2 ^ (3 - 1) * 3 ! = 24 := by decide
      have hfive : 24 < (5 : ℕ).descFactorial 4 := by decide
      have hmono : (5 : ℕ).descFactorial 4 ≤ (n - 2).descFactorial 4 :=
        Nat.descFactorial_le 4 (by omega)
      rw [show 2 * 3 - 2 = 4 by rfl, hrhs]
      omega
    · have hk4 : 4 ≤ k := by omega
      have hlt : 2 ^ (k - 1) * k ! < (2 * k - 2)! :=
        two_pow_mul_factorial_lt_two_mul_sub_two_factorial k hk4
      have hself : (2 * k - 2)! = (2 * k - 2).descFactorial (2 * k - 2) :=
        (Nat.descFactorial_self (2 * k - 2)).symm
      have hmono : (2 * k - 2).descFactorial (2 * k - 2) ≤
          (n - 2).descFactorial (2 * k - 2) :=
        Nat.descFactorial_le (2 * k - 2) (by omega)
      omega

private theorem card_isConj_swap_mul {n : ℕ} {s : Perm (Fin n)} (hs : s.IsSwap) :
    Nat.card {h : Perm (Fin n) | IsConj s h} * ((n - 2)! * 2) = n ! := by
  have hcyc : s.cycleType = {2} := isSwap_iff_cycleType.mp hs
  have h := card_isConj_mul_eq s
  simp only [Fintype.card_fin, hcyc, Multiset.sum_singleton, Multiset.prod_singleton,
    Multiset.toFinset_singleton, Finset.prod_singleton, Multiset.count_singleton,
    ite_true, Nat.factorial_one, mul_one] at h
  exact h

private theorem card_isConj_replicate_two_mul {n k : ℕ} (hk : 1 ≤ k)
    {t : Perm (Fin n)} (ht : t.cycleType = Multiset.replicate k 2) :
    Nat.card {h : Perm (Fin n) | IsConj t h} * ((n - 2 * k)! * 2 ^ k * k !) = n ! := by
  have h := card_isConj_mul_eq t
  have hne : k ≠ 0 := by omega
  have hsum : t.cycleType.sum = 2 * k := by
    rw [ht, Multiset.sum_replicate, smul_eq_mul, mul_comm]
  have hprod : t.cycleType.prod = 2 ^ k := by
    rw [ht, Multiset.prod_replicate]
  have htoFinset : t.cycleType.toFinset = {2} := by
    ext x
    simp [ht, hne]
  have hcount : t.cycleType.count 2 = k := by
    rw [ht, Multiset.count_replicate_self]
  rw [Fintype.card_fin, hsum, hprod, htoFinset, Finset.prod_singleton, hcount] at h
  exact h

private theorem isSwap_map_of_mulAut_fin {n : ℕ} (hn : n ≠ 6)
    (φ : MulAut (Perm (Fin n))) {s : Perm (Fin n)} (hs : s.IsSwap) :
    (φ s).IsSwap := by
  let t : Perm (Fin n) := φ s
  have ht2 : t ^ 2 = 1 := by
    rw [show t ^ 2 = φ (s ^ 2) from (map_pow φ s 2).symm, isSwap_sq_eq_one hs, map_one]
  have htne1 : t ≠ 1 := by
    intro h1
    exact isSwap_ne_one hs (φ.injective (h1.trans (map_one φ).symm))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrep : t.cycleType = Multiset.replicate t.cycleType.card 2 :=
    cycleType_of_pow_prime_eq_one ht2
  set k : ℕ := t.cycleType.card
  have hkpos : 1 ≤ k := Nat.succ_le_of_lt (card_cycleType_pos.mpr htne1)
  have hle : 2 * k ≤ n := by
    have hsum_le := sum_cycleType_le t
    rw [hrep, Multiset.sum_replicate, smul_eq_mul, Fintype.card_fin] at hsum_le
    omega
  suffices hk1 : k = 1 by
    rw [isSwap_iff_cycleType, hrep, hk1, Multiset.replicate_one]
  by_contra hk_ne1
  have hk2 : 2 ≤ k := by omega
  have heqv : {h : Perm (Fin n) | IsConj s h} ≃ {h : Perm (Fin n) | IsConj t h} :=
    { toFun := fun ⟨h, hh⟩ ↦ ⟨φ h, by
        obtain ⟨c, rfl⟩ := isConj_iff.mp hh
        exact isConj_iff.mpr ⟨φ c, by simp [t]⟩⟩
      invFun := fun ⟨h, hh⟩ ↦ ⟨φ.symm h, by
        obtain ⟨c, hc⟩ := isConj_iff.mp hh
        refine isConj_iff.mpr ⟨φ.symm c, ?_⟩
        calc
          φ.symm c * s * (φ.symm c)⁻¹ = φ.symm (c * t * c⁻¹) := by simp [t]
          _ = φ.symm h := by rw [hc]⟩
      left_inv := fun ⟨h, _⟩ ↦ Subtype.ext (φ.symm_apply_apply h)
      right_inv := fun ⟨h, _⟩ ↦ Subtype.ext (φ.apply_symm_apply h) }
  have hcard_conj : Nat.card {h : Perm (Fin n) | IsConj s h} =
      Nat.card {h : Perm (Fin n) | IsConj t h} :=
    Nat.card_congr heqv
  have h1 := card_isConj_swap_mul hs
  have h2 := card_isConj_replicate_two_mul hkpos hrep
  have hcpos : 0 < Nat.card {h : Perm (Fin n) | IsConj s h} := by
    have : Nonempty {h : Perm (Fin n) | IsConj s h} := ⟨⟨s, IsConj.refl s⟩⟩
    exact Nat.card_pos
  have heq_rhs : (n - 2)! * 2 = (n - 2 * k)! * 2 ^ k * k ! := by
    apply Nat.eq_of_mul_eq_mul_left hcpos
    rw [h1, hcard_conj, h2]
  have hdesc_fac : (n - 2 * k)! * (n - 2).descFactorial (2 * k - 2) = (n - 2)! := by
    have hsub : (n - 2) - (2 * k - 2) = n - 2 * k := by omega
    simpa [hsub] using Nat.factorial_mul_descFactorial (n := n - 2) (k := 2 * k - 2) (by omega)
  have hpow : 2 ^ k = 2 ^ (k - 1) * 2 := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  have heq_scaled : (n - 2).descFactorial (2 * k - 2) * ((n - 2 * k)! * 2) =
      (2 ^ (k - 1) * k !) * ((n - 2 * k)! * 2) := by
    calc
      (n - 2).descFactorial (2 * k - 2) * ((n - 2 * k)! * 2)
          = ((n - 2 * k)! * (n - 2).descFactorial (2 * k - 2)) * 2 := by ring
      _ = (n - 2)! * 2 := by rw [hdesc_fac]
      _ = (n - 2 * k)! * (2 ^ (k - 1) * 2) * k ! := by rw [heq_rhs, hpow]
      _ = (2 ^ (k - 1) * k !) * ((n - 2 * k)! * 2) := by ring
  have hpos_scale : 0 < (n - 2 * k)! * 2 :=
    Nat.mul_pos (Nat.factorial_pos _) (by decide)
  have heq_final : (n - 2).descFactorial (2 * k - 2) = 2 ^ (k - 1) * k ! :=
    Nat.eq_of_mul_eq_mul_right hpos_scale heq_scaled
  exact descFactorial_ne_two_pow_mul_factorial hn hk2 hle heq_final

end TranspositionPreservation

/-! ### Construction of the Conjugating Permutation -/

section ConjugationFin

private theorem swap_mul_swap_mul_swap_sq_eq_one {α : Type*} [DecidableEq α]
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Equiv.swap a b * Equiv.swap a c * Equiv.swap b c) ^ 2 = 1 := by
  have hprod : Equiv.swap a b * Equiv.swap a c * Equiv.swap b c = Equiv.swap a c := by
    ext x
    simp only [mul_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  rw [hprod, pow_two, Equiv.swap_mul_self]

private theorem fin_four_triple_swap_sq_ne_one :
    (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 0 2 * Equiv.swap 0 3) ^ 2 ≠ 1 := by
  intro h
  have h0 := congrArg (fun p : Perm (Fin 4) ↦ p 0) h
  revert h0
  decide

private theorem exists_star_point_of_ge_four {n : ℕ} [NeZero n] (hn4 : 4 ≤ n)
    (φ : MulAut (Perm (Fin n)))
    (hswap : ∀ {σ : Perm (Fin n)}, σ.IsSwap → (φ σ).IsSwap) :
    ∃ x₀ : Fin n, ∀ i : Fin n, i ≠ 0 → x₀ ∈ (φ (Equiv.swap 0 i)).support := by
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have hi01 : (0 : Fin n) ≠ i₁ := by simp [i₁, Fin.ext_iff]
  have hi02 : (0 : Fin n) ≠ i₂ := by simp [i₂, Fin.ext_iff]
  have hi12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  have hs1 : (φ (Equiv.swap 0 i₁)).IsSwap := hswap (swap_isSwap_iff.mpr hi01)
  have hs2 : (φ (Equiv.swap 0 i₂)).IsSwap := hswap (swap_isSwap_iff.mpr hi02)
  have h3cyc : (Equiv.swap 0 i₁ * Equiv.swap 0 i₂).IsThreeCycle :=
    isThreeCycle_swap_mul_swap_same hi01 hi02 hi12
  have h3pow : (Equiv.swap 0 i₁ * Equiv.swap 0 i₂) ^ 3 = 1 := by
    rw [← h3cyc.orderOf, pow_orderOf_eq_one]
  have hcube : (φ (Equiv.swap 0 i₁) * φ (Equiv.swap 0 i₂)) ^ 3 = 1 := by
    rw [← map_mul, ← map_pow, h3pow, map_one]
  have hmul_ne : φ (Equiv.swap 0 i₁) * φ (Equiv.swap 0 i₂) ≠ 1 := by
    rw [← map_mul]
    intro h
    exact h3cyc.ne_one (φ.injective (h.trans (map_one φ).symm))
  obtain ⟨a, ha1, ha2⟩ := isSwap_support_nonempty_inter_of_mul_cube hs1 hs2 hcube hmul_ne
  let b : Fin n := φ (Equiv.swap 0 i₁) a
  let c : Fin n := φ (Equiv.swap 0 i₂) a
  have hab : a ≠ b := (mem_support.mp ha1).symm
  have hac : a ≠ c := (mem_support.mp ha2).symm
  have hφ1 : φ (Equiv.swap 0 i₁) = Equiv.swap a b :=
    isSwap_eq_swap_of_mem_support hs1 ha1
  have hφ2 : φ (Equiv.swap 0 i₂) = Equiv.swap a c :=
    isSwap_eq_swap_of_mem_support hs2 ha2
  have hbc : b ≠ c := by
    intro hbc_eq
    have hsw : Equiv.swap (0 : Fin n) i₁ = Equiv.swap 0 i₂ :=
      φ.injective (hφ1.trans (by rw [hbc_eq, hφ2]))
    have hev := congrArg (fun p : Perm (Fin n) ↦ p 0) hsw
    simp only [Equiv.swap_apply_left] at hev
    exact hi12 hev
  refine ⟨a, fun i hi0 ↦ ?_⟩
  by_cases hi1 : i = i₁
  · subst hi1; exact ha1
  by_cases hi2 : i = i₂
  · subst hi2; exact ha2
  by_contra hai
  have hsi : (φ (Equiv.swap 0 i)).IsSwap := hswap (swap_isSwap_iff.mpr hi0.symm)
  have h3_1 : (Equiv.swap 0 i₁ * Equiv.swap 0 i).IsThreeCycle :=
    isThreeCycle_swap_mul_swap_same hi01 hi0.symm (Ne.symm hi1)
  have h3_2 : (Equiv.swap 0 i₂ * Equiv.swap 0 i).IsThreeCycle :=
    isThreeCycle_swap_mul_swap_same hi02 hi0.symm (Ne.symm hi2)
  have h3pow1 : (Equiv.swap 0 i₁ * Equiv.swap 0 i) ^ 3 = 1 := by
    rw [← h3_1.orderOf, pow_orderOf_eq_one]
  have h3pow2 : (Equiv.swap 0 i₂ * Equiv.swap 0 i) ^ 3 = 1 := by
    rw [← h3_2.orderOf, pow_orderOf_eq_one]
  have hc1 : (φ (Equiv.swap 0 i₁) * φ (Equiv.swap 0 i)) ^ 3 = 1 := by
    rw [← map_mul, ← map_pow, h3pow1, map_one]
  have hne1 : φ (Equiv.swap 0 i₁) * φ (Equiv.swap 0 i) ≠ 1 := by
    rw [← map_mul]
    intro h
    exact h3_1.ne_one (φ.injective (h.trans (map_one φ).symm))
  have hc2 : (φ (Equiv.swap 0 i₂) * φ (Equiv.swap 0 i)) ^ 3 = 1 := by
    rw [← map_mul, ← map_pow, h3pow2, map_one]
  have hne2 : φ (Equiv.swap 0 i₂) * φ (Equiv.swap 0 i) ≠ 1 := by
    rw [← map_mul]
    intro h
    exact h3_2.ne_one (φ.injective (h.trans (map_one φ).symm))
  obtain ⟨x₁, hx₁1, hx₁i⟩ := isSwap_support_nonempty_inter_of_mul_cube hs1 hsi hc1 hne1
  obtain ⟨x₂, hx₂2, hx₂i⟩ := isSwap_support_nonempty_inter_of_mul_cube hs2 hsi hc2 hne2
  have hsupp1 : (φ (Equiv.swap 0 i₁)).support = {a, b} := by rw [hφ1, support_swap hab]
  have hsupp2 : (φ (Equiv.swap 0 i₂)).support = {a, c} := by rw [hφ2, support_swap hac]
  rw [hsupp1, Finset.mem_insert, Finset.mem_singleton] at hx₁1
  rw [hsupp2, Finset.mem_insert, Finset.mem_singleton] at hx₂2
  have hbi : b ∈ (φ (Equiv.swap 0 i)).support := by
    rcases hx₁1 with rfl | rfl
    · exact absurd hx₁i hai
    · exact hx₁i
  have hci : c ∈ (φ (Equiv.swap 0 i)).support := by
    rcases hx₂2 with rfl | rfl
    · exact absurd hx₂i hai
    · exact hx₂i
  have hsuppi : (φ (Equiv.swap 0 i)).support = {b, c} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hbi
      · rw [Finset.mem_singleton.mp hx']; exact hci
    · rw [card_support_eq_two.mpr hsi, Finset.card_pair hbc]
  have hφi : φ (Equiv.swap 0 i) = Equiv.swap b c :=
    isSwap_ext_support hsi (swap_isSwap_iff.mpr hbc) (by rw [hsuppi, support_swap hbc])
  rcases Nat.eq_or_lt_of_le hn4 with rfl | hn5
  · have hi3 : i = (3 : Fin 4) := by
      fin_cases i
      · exact absurd rfl hi0
      · exact absurd rfl hi1
      · exact absurd rfl hi2
      · rfl
    have hi1' : i₁ = (1 : Fin 4) := rfl
    have hi2' : i₂ = (2 : Fin 4) := rfl
    apply fin_four_triple_swap_sq_ne_one
    apply φ.injective
    rw [map_one, map_pow, map_mul, map_mul, ← hi1', ← hi2', ← hi3, hφ1, hφ2, hφi]
    exact swap_mul_swap_mul_swap_sq_eq_one a b c hab hac hbc
  · let j : Fin n := if i = ⟨3, by omega⟩ then ⟨4, by omega⟩ else ⟨3, by omega⟩
    have hj0 : j ≠ 0 := by
      dsimp [j]; split_ifs <;> simp [Fin.ext_iff]
    have hj1 : j ≠ i₁ := by
      dsimp [j, i₁]; split_ifs <;> simp [Fin.ext_iff]
    have hj2 : j ≠ i₂ := by
      dsimp [j, i₂]; split_ifs <;> simp [Fin.ext_iff]
    have hji : j ≠ i := by
      dsimp [j]; split_ifs with h
      · rw [h]; simp [Fin.ext_iff]
      · exact Ne.symm h
    have hsj : (φ (Equiv.swap 0 j)).IsSwap := hswap (swap_isSwap_iff.mpr hj0.symm)
    have h3_j1 : (Equiv.swap 0 i₁ * Equiv.swap 0 j).IsThreeCycle :=
      isThreeCycle_swap_mul_swap_same hi01 hj0.symm (Ne.symm hj1)
    have h3_j2 : (Equiv.swap 0 i₂ * Equiv.swap 0 j).IsThreeCycle :=
      isThreeCycle_swap_mul_swap_same hi02 hj0.symm (Ne.symm hj2)
    have h3_ji : (Equiv.swap 0 i * Equiv.swap 0 j).IsThreeCycle :=
      isThreeCycle_swap_mul_swap_same hi0.symm hj0.symm (Ne.symm hji)
    have hpj1 : (Equiv.swap 0 i₁ * Equiv.swap 0 j) ^ 3 = 1 := by
      rw [← h3_j1.orderOf, pow_orderOf_eq_one]
    have hpj2 : (Equiv.swap 0 i₂ * Equiv.swap 0 j) ^ 3 = 1 := by
      rw [← h3_j2.orderOf, pow_orderOf_eq_one]
    have hpji : (Equiv.swap 0 i * Equiv.swap 0 j) ^ 3 = 1 := by
      rw [← h3_ji.orderOf, pow_orderOf_eq_one]
    have hcj1 : (φ (Equiv.swap 0 i₁) * φ (Equiv.swap 0 j)) ^ 3 = 1 := by
      rw [← map_mul, ← map_pow, hpj1, map_one]
    have hnej1 : φ (Equiv.swap 0 i₁) * φ (Equiv.swap 0 j) ≠ 1 := by
      rw [← map_mul]
      intro h
      exact h3_j1.ne_one (φ.injective (h.trans (map_one φ).symm))
    have hcj2 : (φ (Equiv.swap 0 i₂) * φ (Equiv.swap 0 j)) ^ 3 = 1 := by
      rw [← map_mul, ← map_pow, hpj2, map_one]
    have hnej2 : φ (Equiv.swap 0 i₂) * φ (Equiv.swap 0 j) ≠ 1 := by
      rw [← map_mul]
      intro h
      exact h3_j2.ne_one (φ.injective (h.trans (map_one φ).symm))
    have hcji : (φ (Equiv.swap 0 i) * φ (Equiv.swap 0 j)) ^ 3 = 1 := by
      rw [← map_mul, ← map_pow, hpji, map_one]
    have hneji : φ (Equiv.swap 0 i) * φ (Equiv.swap 0 j) ≠ 1 := by
      rw [← map_mul]
      intro h
      exact h3_ji.ne_one (φ.injective (h.trans (map_one φ).symm))
    obtain ⟨y₁, hy₁1, hy₁j⟩ := isSwap_support_nonempty_inter_of_mul_cube hs1 hsj hcj1 hnej1
    obtain ⟨y₂, hy₂2, hy₂j⟩ := isSwap_support_nonempty_inter_of_mul_cube hs2 hsj hcj2 hnej2
    obtain ⟨y₃, hy₃i, hy₃j⟩ := isSwap_support_nonempty_inter_of_mul_cube hsi hsj hcji hneji
    rw [hsupp1, Finset.mem_insert, Finset.mem_singleton] at hy₁1
    rw [hsupp2, Finset.mem_insert, Finset.mem_singleton] at hy₂2
    rw [hsuppi, Finset.mem_insert, Finset.mem_singleton] at hy₃i
    by_cases haj : a ∈ (φ (Equiv.swap 0 j)).support
    · rcases hy₃i with rfl | rfl
      · have hsuppj : (φ (Equiv.swap 0 j)).support = {a, b} := by
          apply Eq.symm
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact haj
            · rw [Finset.mem_singleton.mp hx']; exact hy₃j
          · rw [card_support_eq_two.mpr hsj, Finset.card_pair hab]
        have heq_sw : Equiv.swap (0 : Fin n) i₁ = Equiv.swap 0 j := by
          apply φ.injective
          exact isSwap_ext_support hs1 hsj (by rw [hsupp1, hsuppj])
        have hev := congrArg (fun p : Perm (Fin n) ↦ p 0) heq_sw
        simp only [Equiv.swap_apply_left] at hev
        exact hj1 hev.symm
      · have hsuppj : (φ (Equiv.swap 0 j)).support = {a, c} := by
          apply Eq.symm
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact haj
            · rw [Finset.mem_singleton.mp hx']; exact hy₃j
          · rw [card_support_eq_two.mpr hsj, Finset.card_pair hac]
        have heq_sw : Equiv.swap (0 : Fin n) i₂ = Equiv.swap 0 j := by
          apply φ.injective
          exact isSwap_ext_support hs2 hsj (by rw [hsupp2, hsuppj])
        have hev := congrArg (fun p : Perm (Fin n) ↦ p 0) heq_sw
        simp only [Equiv.swap_apply_left] at hev
        exact hj2 hev.symm
    · have hbj : b ∈ (φ (Equiv.swap 0 j)).support := by
        rcases hy₁1 with rfl | rfl
        · exact absurd hy₁j haj
        · exact hy₁j
      have hcj : c ∈ (φ (Equiv.swap 0 j)).support := by
        rcases hy₂2 with rfl | rfl
        · exact absurd hy₂j haj
        · exact hy₂j
      have hsuppj : (φ (Equiv.swap 0 j)).support = {b, c} := by
        apply Eq.symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hbj
          · rw [Finset.mem_singleton.mp hx']; exact hcj
        · rw [card_support_eq_two.mpr hsj, Finset.card_pair hbc]
      have heq_sw : Equiv.swap (0 : Fin n) i = Equiv.swap 0 j := by
        apply φ.injective
        exact isSwap_ext_support hsi hsj (by rw [hsuppi, hsuppj])
      have hev := congrArg (fun p : Perm (Fin n) ↦ p 0) heq_sw
      simp only [Equiv.swap_apply_left] at hev
      exact hji hev.symm

private theorem exists_conj_of_mulAut_fin_ge_four {n : ℕ} [NeZero n] (hn4 : 4 ≤ n)
    (φ : MulAut (Perm (Fin n)))
    (hswap : ∀ {σ : Perm (Fin n)}, σ.IsSwap → (φ σ).IsSwap) :
    ∃ τ : Perm (Fin n), ∀ σ : Perm (Fin n), φ σ = τ * σ * τ⁻¹ := by
  obtain ⟨x₀, hx₀⟩ := exists_star_point_of_ge_four hn4 φ hswap
  let f : Fin n → Fin n := fun i ↦ φ (Equiv.swap 0 i) x₀
  have hf0 : f 0 = x₀ := by
    dsimp [f]; rw [Equiv.swap_self, ← one_def, map_one, one_apply]
  have hswap_eq : ∀ i : Fin n, i ≠ 0 → φ (Equiv.swap 0 i) = Equiv.swap x₀ (f i) :=
    fun i hi ↦ isSwap_eq_swap_of_mem_support (hswap (swap_isSwap_iff.mpr hi.symm)) (hx₀ i hi)
  have hfinj : Function.Injective f := by
    intro i j hij
    by_cases hi : i = 0
    · subst hi
      rw [hf0] at hij
      by_contra hj
      exact mem_support.mp (hx₀ j (Ne.symm hj)) hij.symm
    · by_cases hj : j = 0
      · subst hj
        rw [hf0] at hij
        exact absurd hij (mem_support.mp (hx₀ i hi))
      · have hφeq : φ (Equiv.swap 0 i) = φ (Equiv.swap 0 j) := by
          rw [hswap_eq i hi, hswap_eq j hj, hij]
        have hev := congrArg (fun p : Perm (Fin n) ↦ p 0) (φ.injective hφeq)
        simpa using hev
  let τ : Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨τ, eq_conj_of_eqOn_swap_zero φ τ fun i ↦ ?_⟩
  by_cases hi : i = 0
  · subst hi
    rw [Equiv.swap_self, ← one_def, map_one, mul_one, mul_inv_cancel]
  · rw [← Equiv.swap_apply_apply τ 0 i]
    change φ (Equiv.swap 0 i) = Equiv.swap (f 0) (f i)
    rw [hf0]
    exact hswap_eq i hi

private theorem exists_conj_of_mulAut_fin_three (φ : MulAut (Perm (Fin 3)))
    (hswap : ∀ {σ : Perm (Fin 3)}, σ.IsSwap → (φ σ).IsSwap) :
    ∃ τ : Perm (Fin 3), ∀ σ : Perm (Fin 3), φ σ = τ * σ * τ⁻¹ := by
  have hs1 : (φ (Equiv.swap (0 : Fin 3) 1)).IsSwap := hswap (swap_isSwap_iff.mpr (by decide))
  have hs2 : (φ (Equiv.swap (0 : Fin 3) 2)).IsSwap := hswap (swap_isSwap_iff.mpr (by decide))
  have h3cyc : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2).IsThreeCycle :=
    isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  have h3pow : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2) ^ 3 = 1 :=
    (congrArg ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2) ^ ·) h3cyc.orderOf.symm).trans
      (pow_orderOf_eq_one _)
  have hcube : (φ (Equiv.swap 0 1) * φ (Equiv.swap 0 2)) ^ 3 = 1 := by
    rw [← map_mul, ← map_pow, h3pow, map_one]
  have hmul_ne : φ (Equiv.swap 0 1) * φ (Equiv.swap 0 2) ≠ 1 := by
    rw [← map_mul]
    intro h
    exact h3cyc.ne_one (φ.injective (h.trans (map_one φ).symm))
  obtain ⟨x₀, hx1, hx2⟩ := isSwap_support_nonempty_inter_of_mul_cube hs1 hs2 hcube hmul_ne
  let f : Fin 3 → Fin 3 := fun i ↦ φ (Equiv.swap 0 i) x₀
  have hf0 : f 0 = x₀ := by
    dsimp [f]; rw [Equiv.swap_self, ← one_def, map_one, one_apply]
  have hmem : ∀ i : Fin 3, i ≠ 0 → x₀ ∈ (φ (Equiv.swap 0 i)).support := by
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · exact hx1
    · exact hx2
  have hswap_eq : ∀ i : Fin 3, i ≠ 0 → φ (Equiv.swap 0 i) = Equiv.swap x₀ (f i) := by
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · exact isSwap_eq_swap_of_mem_support hs1 hx1
    · exact isSwap_eq_swap_of_mem_support hs2 hx2
  have hfinj : Function.Injective f := by
    intro i j hij
    by_cases hi : i = 0
    · subst hi
      rw [hf0] at hij
      by_contra hj
      exact mem_support.mp (hmem j (Ne.symm hj)) hij.symm
    · by_cases hj : j = 0
      · subst hj
        rw [hf0] at hij
        exact absurd hij (mem_support.mp (hmem i hi))
      · have hφeq : φ (Equiv.swap 0 i) = φ (Equiv.swap 0 j) := by
          rw [hswap_eq i hi, hswap_eq j hj, hij]
        have hev := congrArg (fun p : Perm (Fin 3) ↦ p 0) (φ.injective hφeq)
        simpa using hev
  let τ : Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨τ, eq_conj_of_eqOn_swap_zero φ τ fun i ↦ ?_⟩
  by_cases hi : i = 0
  · subst hi
    rw [Equiv.swap_self, ← one_def, map_one, mul_one, mul_inv_cancel]
  · rw [← Equiv.swap_apply_apply τ 0 i]
    change φ (Equiv.swap 0 i) = Equiv.swap (f 0) (f i)
    rw [hf0]
    exact hswap_eq i hi

private theorem exists_conj_of_mulAut_fin {n : ℕ} (hn : n ≠ 6)
    (φ : MulAut (Perm (Fin n))) :
    ∃ τ : Perm (Fin n), ∀ σ : Perm (Fin n), φ σ = τ * σ * τ⁻¹ := by
  by_cases hn1 : n ≤ 1
  · refine ⟨1, fun σ ↦ ?_⟩
    have hFin : ∀ x y : Fin n, x = y := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Fin.ext (by omega)
    apply Equiv.ext
    intro x
    exact hFin _ _
  by_cases hn2 : n = 2
  · subst hn2
    refine ⟨1, fun σ ↦ ?_⟩
    have hswap2 : ∀ {s : Perm (Fin 2)}, s.IsSwap → s = Equiv.swap 0 1 := by
      rintro s ⟨a, b, hab, rfl⟩
      fin_cases a <;> fin_cases b <;>
        first | exact absurd rfl hab | rfl | exact Equiv.swap_comm _ _
    have hmem : σ ∈ Subgroup.closure {s : Perm (Fin 2) | s.IsSwap} := by
      rw [closure_isSwap]; trivial
    refine Subgroup.closure_induction (fun s hs ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ ?_) (fun x _ hx ↦ ?_) hmem
    · have hφs : (φ s).IsSwap := isSwap_map_of_mulAut_fin (by decide) φ hs
      rw [hswap2 hφs, hswap2 hs]
      simp
    · rw [map_mul, hx, hy]
      simp only [mul_assoc, inv_mul_cancel_left]
    · rw [map_inv, hx]
      simp
  by_cases hn3 : n = 3
  · subst hn3
    exact exists_conj_of_mulAut_fin_three φ (isSwap_map_of_mulAut_fin (by decide) φ)
  · have hn4 : 4 ≤ n := by omega
    have : NeZero n := ⟨by omega⟩
    exact exists_conj_of_mulAut_fin_ge_four hn4 φ (isSwap_map_of_mulAut_fin hn φ)

end ConjugationFin

/-! ### Public API: Hölder's Theorem and Sharpness Witnesses -/

section PublicAPI

/-- If `α` is a finite type with `Fintype.card α ≠ 6`, then every group automorphism of
`Equiv.Perm α` maps transpositions to transpositions. -/
theorem isSwap_map_of_mulAut {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α ≠ 6) (φ : MulAut (Perm α)) {σ : Perm α}
    (hσ : σ.IsSwap) : (φ σ).IsSwap := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let E : Perm α ≃* Perm (Fin (Fintype.card α)) := e.permCongrHom
  have h1 : (E σ).IsSwap := (isSwap_permCongr_iff e).mpr hσ
  have h2 : ((MulAut.congr E φ) (E σ)).IsSwap :=
    isSwap_map_of_mulAut_fin hcard (MulAut.congr E φ) h1
  have h3 : (E (φ σ)).IsSwap := by simpa [MulAut.congr_apply] using h2
  exact (isSwap_permCongr_iff e).mp h3

/-- **Hölder's theorem** for finite symmetric groups: for every finite type `α` with
`Fintype.card α ≠ 6`, every group automorphism `φ : MulAut (Equiv.Perm α)` is conjugation by
some permutation `τ : Equiv.Perm α`. -/
theorem exists_conj_of_mulAut {α : Type*} [Fintype α]
    (hcard : Fintype.card α ≠ 6) (φ : MulAut (Perm α)) :
    ∃ τ : Perm α, ∀ σ : Perm α, φ σ = τ * σ * τ⁻¹ := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let E : Perm α ≃* Perm (Fin (Fintype.card α)) := e.permCongrHom
  obtain ⟨τ₀, hτ₀⟩ := exists_conj_of_mulAut_fin hcard (MulAut.congr E φ)
  refine ⟨E.symm τ₀, fun σ ↦ E.injective ?_⟩
  calc
    E (φ σ) = (MulAut.congr E φ) (E σ) := by simp [MulAut.congr_apply]
    _ = τ₀ * E σ * τ₀⁻¹ := hτ₀ (E σ)
    _ = E (E.symm τ₀ * σ * (E.symm τ₀)⁻¹) := by simp

/-- If `Fintype.card α ≠ 6`, then every group automorphism of `Equiv.Perm α` lies in the inner
automorphism subgroup `MulAut.innerAut (Equiv.Perm α)`. -/
theorem mulAut_mem_innerAut {α : Type*} [Fintype α]
    (hcard : Fintype.card α ≠ 6) (φ : MulAut (Perm α)) :
    φ ∈ MulAut.innerAut (Perm α) := by
  obtain ⟨τ, hτ⟩ := exists_conj_of_mulAut hcard φ
  exact MulAut.mem_innerAut_iff.mpr ⟨τ, MulEquiv.ext fun σ ↦ (hτ σ).symm⟩

/-- If `Fintype.card α ≠ 6`, then the inner automorphism subgroup of `Equiv.Perm α` is the whole
automorphism group. -/
theorem innerAut_eq_top_of_card_ne_six {α : Type*} [Fintype α]
    (hcard : Fintype.card α ≠ 6) :
    MulAut.innerAut (Perm α) = ⊤ :=
  eq_top_iff.mpr fun φ _ ↦ mulAut_mem_innerAut hcard φ

/-- If `Fintype.card α ≠ 6`, then the outer automorphism group `MulAut.OutAut (Equiv.Perm α)` is
subsingleton. -/
theorem outAut_subsingleton_of_card_ne_six {α : Type*} [Fintype α]
    (hcard : Fintype.card α ≠ 6) :
    Subsingleton (MulAut.OutAut (Perm α)) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨ψ, rfl⟩ := QuotientGroup.mk_surjective y
  rw [(QuotientGroup.eq_one_iff φ).mpr (mulAut_mem_innerAut hcard φ),
    (QuotientGroup.eq_one_iff ψ).mpr (mulAut_mem_innerAut hcard ψ)]

/-- Non-vacuity witness on `Fin 7`: there exists a nontrivial group automorphism of
`Equiv.Perm (Fin 7)`, and every such automorphism is given by conjugation. -/
theorem exists_mulAut_fin_seven_conj_witness :
    ∃ φ : MulAut (Perm (Fin 7)),
      φ ≠ 1 ∧ ∃ τ : Perm (Fin 7), ∀ σ : Perm (Fin 7), φ σ = τ * σ * τ⁻¹ := by
  let φ : MulAut (Perm (Fin 7)) := MulAut.conj (Equiv.swap (0 : Fin 7) 1)
  refine ⟨φ, ?_, exists_conj_of_mulAut (by decide) φ⟩
  intro h1
  have h := congrArg (fun p : Perm (Fin 7) ↦ p 1)
    (DFunLike.congr_fun h1 (Equiv.swap (0 : Fin 7) 2))
  dsimp [φ] at h
  revert h
  decide

/-- Sharpness witness at cardinality `6`: in `Equiv.Perm (Fin 6)`, both `swap 0 1` and the
non-transposition involution `swap 0 1 * swap 2 3 * swap 4 5` have conjugacy class cardinality
`15`, explaining why `n = 6` escapes the conjugacy-class size exclusion. -/
theorem not_isSwap_involution_six_witness :
    let s : Perm (Fin 6) := Equiv.swap 0 1
    let t : Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5
    s.IsSwap ∧ t ^ 2 = 1 ∧ t ≠ 1 ∧ ¬t.IsSwap ∧
      Nat.card {h : Perm (Fin 6) | IsConj s h} =
        Nat.card {h : Perm (Fin 6) | IsConj t h} ∧
      Nat.card {h : Perm (Fin 6) | IsConj t h} = 15 := by
  intro s t
  have hs : s.IsSwap := swap_isSwap_iff.mpr (by decide)
  have ht2 : t ^ 2 = 1 := by
    ext i; fin_cases i <;> decide
  have htne1 : t ≠ 1 := by
    intro h1
    have h0 := congrArg (fun p : Perm (Fin 6) ↦ p 0) h1
    revert h0; decide
  have hdisj12 : Disjoint (Equiv.swap (0 : Fin 6) 1) (Equiv.swap 2 3) :=
    disjoint_swap_swap (by decide)
  have hdisj123 : Disjoint (Equiv.swap (0 : Fin 6) 1 * Equiv.swap 2 3) (Equiv.swap 4 5) := by
    intro x
    fin_cases x <;> decide
  have htcyc : t.cycleType = Multiset.replicate 3 2 := by
    dsimp [t]
    rw [hdisj123.cycleType_mul, hdisj12.cycleType_mul]
    rw [isSwap_iff_cycleType.mp (swap_isSwap_iff.mpr (by decide))]
    rw [isSwap_iff_cycleType.mp (swap_isSwap_iff.mpr (by decide))]
    rw [isSwap_iff_cycleType.mp (swap_isSwap_iff.mpr (by decide))]
    rfl
  have htnotswap : ¬t.IsSwap := by
    rw [isSwap_iff_cycleType, htcyc]
    intro h
    have hc := congrArg Multiset.card h
    simp at hc
  have hcs : Nat.card {h : Perm (Fin 6) | IsConj s h} = 15 := by
    have h := card_isConj_swap_mul hs
    have h4 : (6 - 2)! * 2 = 48 := by decide
    have h6 : (6)! = 720 := by decide
    rw [h4, h6] at h
    omega
  have hct : Nat.card {h : Perm (Fin 6) | IsConj t h} = 15 := by
    have h := card_isConj_replicate_two_mul (by omega) htcyc
    have h48 : (6 - 2 * 3)! * 2 ^ 3 * 3! = 48 := by decide
    have h6 : (6)! = 720 := by decide
    rw [h48, h6] at h
    omega
  exact ⟨hs, ht2, htne1, htnotswap, hcs.trans hct.symm, hct⟩

end PublicAPI

end Equiv.Perm

module

public import PaperLib.Combinatorics.GraphMinor.ThomassenMapSurgery

/-!
# Planar Map Swap Products, Loop Faces, and Cycle Doubling

This module provides multi-transposition orbit-count lemmas and dart-doubling primitives on
combinatorial sphere maps (`Q4CMap`):
- `swapProd` and its splitting/merging orbit-count lemmas;
- `Q4CMap.exists_addLoopFace` (creating a fresh 1-vertex face at any dart);
- `Q4CMap.exists_doubleCycle` (iterated edge doubling along a simple cycle).
-/

@[expose] public section

namespace SimpleGraph

open Equiv MulAction TauCeti

/-! ### 1. Multi-Transposition Products (`swapProd`) -/

section SwapProdHelpers

variable {X : Type*}

/-- Product of `t` transpositions `swap (u 0) (v 0) * ... * swap (u (t-1)) (v (t-1))`. -/
def swapProd [DecidableEq X] {k : ℕ} (u v : Fin k → X) : ∀ t ≤ k, Perm X
  | 0, _ => 1
  | t + 1, ht => swapProd u v t (Nat.le_of_succ_le ht) * Equiv.swap (u ⟨t, ht⟩) (v ⟨t, ht⟩)

theorem swapProd_apply_other [DecidableEq X] {k : ℕ} {u v : Fin k → X}
    (t : ℕ) (ht : t ≤ k) (x : X)
    (hx : ∀ i : Fin k, i.1 < t → x ≠ u i ∧ x ≠ v i) :
    swapProd u v t ht x = x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [swapProd, Perm.mul_apply]
    have ht_lt : t < t + 1 := Nat.lt_succ_self t
    have hne := hx ⟨t, ht⟩ ht_lt
    rw [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2]
    exact ih (Nat.le_of_succ_le ht) (fun i hi ↦ hx i (Nat.lt_succ_of_lt hi))

theorem swapProd_apply_u [DecidableEq X] {k : ℕ} {u v : Fin k → X}
    (hu : Function.Injective u) (hv : Function.Injective v) (huv : ∀ i j, u i ≠ v j)
    (t : ℕ) (ht : t ≤ k) (i : Fin k) (hi : i.1 < t) :
    swapProd u v t ht (u i) = v i := by
  induction t with
  | zero => omega
  | succ t ih =>
    simp only [swapProd, Perm.mul_apply]
    by_cases h : i.1 = t
    · have hi' : i = ⟨t, ht⟩ := Fin.ext h
      subst hi'
      rw [Equiv.swap_apply_left]
      exact swapProd_apply_other t (Nat.le_of_succ_le ht) (v ⟨t, ht⟩) fun j hj ↦
        ⟨(huv j ⟨t, ht⟩).symm, fun heq ↦ by
          have := congrArg Fin.val (hv heq)
          omega⟩
    · have hlt : i.1 < t := by omega
      have hne1 : u i ≠ u ⟨t, ht⟩ := fun heq ↦ h (congrArg Fin.val (hu heq))
      have hne2 : u i ≠ v ⟨t, ht⟩ := huv i ⟨t, ht⟩
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact ih (Nat.le_of_succ_le ht) hlt

theorem swapProd_apply_v [DecidableEq X] {k : ℕ} {u v : Fin k → X}
    (hu : Function.Injective u) (hv : Function.Injective v) (huv : ∀ i j, u i ≠ v j)
    (t : ℕ) (ht : t ≤ k) (i : Fin k) (hi : i.1 < t) :
    swapProd u v t ht (v i) = u i := by
  induction t with
  | zero => omega
  | succ t ih =>
    simp only [swapProd, Perm.mul_apply]
    by_cases h : i.1 = t
    · have hi' : i = ⟨t, ht⟩ := Fin.ext h
      subst hi'
      rw [Equiv.swap_apply_right]
      exact swapProd_apply_other t (Nat.le_of_succ_le ht) (u ⟨t, ht⟩) fun j hj ↦
        ⟨fun heq ↦ by
          have := congrArg Fin.val (hu heq)
          omega, huv ⟨t, ht⟩ j⟩
    · have hlt : i.1 < t := by omega
      have hne1 : v i ≠ u ⟨t, ht⟩ := (huv ⟨t, ht⟩ i).symm
      have hne2 : v i ≠ v ⟨t, ht⟩ := fun heq ↦ h (congrArg Fin.val (hv heq))
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact ih (Nat.le_of_succ_le ht) hlt

/-- Cycle behavior of a single splitting transposition `σ * swap a b` (`σ.SameCycle a b`,
`a ≠ b`). -/
theorem sameCycle_mul_swap_split [Finite X] [DecidableEq X] {σ : Perm X} {a b : X}
    (hab : a ≠ b) (hsc : σ.SameCycle a b) :
    let σ' := σ * Equiv.swap a b
    (∀ x y, ¬ σ.SameCycle x a → (σ'.SameCycle x y ↔ σ.SameCycle x y)) ∧
    (∀ x y, σ'.SameCycle x y → σ.SameCycle x y) ∧
    ¬ σ'.SameCycle a b ∧
    (∀ x, σ.SameCycle x a → σ'.SameCycle x a ∨ σ'.SameCycle x b) := by
  classical
  intro σ'
  have hpow_out : ∀ x, ¬ σ.SameCycle x a → ∀ k : ℕ, (σ' ^ k) x = (σ ^ k) x := by
    intro x hx k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      have hne_a : (σ ^ k) x ≠ a := fun heq ↦ hx ⟨k, by rw [zpow_natCast, heq]⟩
      have hne_b : (σ ^ k) x ≠ b := fun heq ↦
        hx (Perm.SameCycle.trans ⟨k, by rw [zpow_natCast, heq]⟩ hsc.symm)
      change σ (Equiv.swap a b ((σ ^ k) x)) = σ ((σ ^ k) x)
      rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
  have hout : ∀ x y, ¬ σ.SameCycle x a → (σ'.SameCycle x y ↔ σ.SameCycle x y) := by
    intro x y hx
    constructor
    · intro h
      obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      exact ⟨k, by rw [zpow_natCast, ← hpow_out x hx k, hk]⟩
    · intro h
      obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      exact ⟨k, by rw [zpow_natCast, hpow_out x hx k, hk]⟩
  have hstep_in : ∀ z, σ.SameCycle z (σ' z) := fun z ↦ by
    change σ.SameCycle z (σ (Equiv.swap a b z))
    by_cases hza : z = a
    · subst hza; rw [Equiv.swap_apply_left]
      exact hsc.trans ⟨1, by rw [zpow_one]⟩
    · by_cases hzb : z = b
      · subst hzb; rw [Equiv.swap_apply_right]
        exact hsc.symm.trans ⟨1, by rw [zpow_one]⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]
        exact ⟨1, by rw [zpow_one]⟩
  have hle : ∀ x y, σ'.SameCycle x y → σ.SameCycle x y := by
    intro x y h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    have hpow : ∀ t : ℕ, σ.SameCycle x ((σ' ^ t) x) := by
      intro t
      induction t with
      | zero => exact Perm.SameCycle.rfl
      | succ t ih =>
        rw [pow_succ', Perm.mul_apply]
        exact ih.trans (hstep_in _)
    exact hk ▸ hpow k
  have hex_pos : ∀ u v : X, u ≠ v → σ.SameCycle u v → ∃ k : ℕ, 0 < k ∧ (σ ^ k) u = v := by
    intro u v huv h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    refine ⟨k, ?_, hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact (huv hk).elim
    · exact hk_pos
  have horbit_branch : ∀ u v : X, u ≠ v → σ.SameCycle u v →
      ∃ m : ℕ, 0 < m ∧ (σ ^ m) u = v ∧
        (∀ j, 0 < j → j < m → (σ ^ j) u ≠ u ∧ (σ ^ j) u ≠ v) ∧
        (∀ j, 0 < j → j ≤ m → ((σ * Equiv.swap u v) ^ j) v = (σ ^ j) u) := by
    intro u v huv h
    let P : ℕ → Prop := fun k ↦ 0 < k ∧ (σ ^ k) u = v
    let m := Nat.find (hex_pos u v huv h)
    have hm : 0 < m ∧ (σ ^ m) u = v := Nat.find_spec (hex_pos u v huv h)
    have hmin : ∀ j, 0 < j → j < m → (σ ^ j) u ≠ u ∧ (σ ^ j) u ≠ v := by
      intro j hj0 hjm
      constructor
      · intro heq
        have hlt : m - j < m := by omega
        have hpos : 0 < m - j := by omega
        have hpow : (σ ^ (m - j)) u = v := by
          have h1 : (σ ^ (m - j)) ((σ ^ j) u) = v := by
            rw [← Perm.mul_apply, ← pow_add, show m - j + j = m by omega, hm.2]
          rwa [heq] at h1
        exact Nat.find_min (hex_pos u v huv h) hlt ⟨hpos, hpow⟩
      · intro heq
        exact Nat.find_min (hex_pos u v huv h) hjm ⟨hj0, heq⟩
    refine ⟨m, hm.1, hm.2, hmin, ?_⟩
    intro j hj0 hjm
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · simp [Perm.mul_apply]
      · rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih hj_pos (by omega)]
        have hne := hmin j hj_pos (by omega)
        change σ (Equiv.swap u v ((σ ^ j) u)) = σ ((σ ^ j) u)
        rw [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2]
  obtain ⟨m, hm_pos, hm_eq, hm_min, hm_pow⟩ := horbit_branch a b hab hsc
  obtain ⟨n, hn_pos, hn_eq, hn_min, hn_pow⟩ := horbit_branch b a hab.symm hsc.symm
  have hswap_sym : Equiv.swap b a = Equiv.swap a b := Equiv.swap_comm b a
  have hnot_ab : ¬ σ'.SameCycle a b := by
    intro h
    obtain ⟨t, ht⟩ := h.symm.exists_nat_pow_eq
    have hper : (σ' ^ m) b = b := (hm_pow m hm_pos le_rfl).trans hm_eq
    have hmod_pow : ∀ q : ℕ, (σ' ^ (m * q)) b = b := by
      intro q
      induction q with
      | zero => rfl
      | succ q ihq => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hper, ihq]
    have hdiv : t % m + m * (t / m) = t := by rw [add_comm]; exact Nat.div_add_mod t m
    have hrem : (σ' ^ (t % m)) b = a := by
      calc (σ' ^ (t % m)) b
          = (σ' ^ (t % m)) ((σ' ^ (m * (t / m))) b) := by rw [hmod_pow]
        _ = (σ' ^ (t % m + m * (t / m))) b := by rw [← Perm.mul_apply, ← pow_add]
        _ = (σ' ^ t) b := by rw [hdiv]
        _ = a := ht
    have hlt : t % m < m := Nat.mod_lt t hm_pos
    rcases Nat.eq_zero_or_pos (t % m) with h0 | hpos
    · rw [h0] at hrem; exact hab hrem.symm
    · rw [hm_pow (t % m) hpos (le_of_lt hlt)] at hrem
      exact (hm_min (t % m) hpos hlt).1 hrem
  have hcover : ∀ x, σ.SameCycle x a → σ'.SameCycle x a ∨ σ'.SameCycle x b := by
    intro x hx
    have hex : ∃ r : ℕ, (σ ^ r) a = x := hx.symm.exists_nat_pow_eq
    let r := Nat.find hex
    have hr : (σ ^ r) a = x := Nat.find_spec hex
    by_cases hr0 : r = 0
    · left; rw [← hr, hr0]; exact Perm.SameCycle.rfl
    · by_cases hrm : r < m
      · right
        have h1 : (σ' ^ r) b = x := (hm_pow r (by omega) (le_of_lt hrm)).trans hr
        exact Perm.SameCycle.symm ⟨(r : ℤ), by rw [zpow_natCast, h1]⟩
      · have hr' : (σ ^ (r - m)) b = x := by
          rw [← hm_eq, ← Perm.mul_apply, ← pow_add, show r - m + m = r by omega, hr]
        by_cases hrm_eq : r - m = 0
        · right; rw [← hr', hrm_eq]; exact Perm.SameCycle.rfl
        · by_cases hrn : r - m < n
          · left
            have h1 := hn_pow (r - m) (by omega) (le_of_lt hrn)
            rw [hswap_sym] at h1
            exact Perm.SameCycle.symm ⟨((r - m : ℕ) : ℤ), by rw [zpow_natCast, h1.trans hr']⟩
          · exfalso
            have hlt : r - m - n < r := by omega
            have hback : (σ ^ (r - m - n)) a = x := by
              rw [← hn_eq, ← Perm.mul_apply, ← pow_add,
                show r - m - n + n = r - m by omega, hr']
            exact Nat.find_min hex hlt hback
  exact ⟨hout, hle, hnot_ab, hcover⟩

/-- Cycle behavior of a single merging transposition `σ * swap a b` (`¬ σ.SameCycle a b`). -/
theorem sameCycle_mul_swap_merge [Finite X] [DecidableEq X] {σ : Perm X} {a b : X}
    (hnsc : ¬ σ.SameCycle a b) :
    let σ' := σ * Equiv.swap a b
    (∀ x y, ¬ σ.SameCycle x a → ¬ σ.SameCycle x b → (σ'.SameCycle x y ↔ σ.SameCycle x y)) ∧
    σ'.SameCycle a b ∧
    (∀ x, (σ.SameCycle x a ∨ σ.SameCycle x b) → σ'.SameCycle x a) ∧
    (∀ x y, σ'.SameCycle x y →
      σ.SameCycle x y ∨ ((σ.SameCycle x a ∨ σ.SameCycle x b) ∧
        (σ.SameCycle y a ∨ σ.SameCycle y b))) := by
  classical
  intro σ'
  have hpow_out : ∀ x, ¬ σ.SameCycle x a → ¬ σ.SameCycle x b →
      ∀ k : ℕ, (σ' ^ k) x = (σ ^ k) x := by
    intro x hxa hxb k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      have hne_a : (σ ^ k) x ≠ a := fun heq ↦ hxa ⟨k, by rw [zpow_natCast, heq]⟩
      have hne_b : (σ ^ k) x ≠ b := fun heq ↦ hxb ⟨k, by rw [zpow_natCast, heq]⟩
      change σ (Equiv.swap a b ((σ ^ k) x)) = σ ((σ ^ k) x)
      rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
  have hout : ∀ x y, ¬ σ.SameCycle x a → ¬ σ.SameCycle x b →
      (σ'.SameCycle x y ↔ σ.SameCycle x y) := by
    intro x y hxa hxb
    constructor
    · intro h
      obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      exact ⟨k, by rw [zpow_natCast, ← hpow_out x hxa hxb k, hk]⟩
    · intro h
      obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      exact ⟨k, by rw [zpow_natCast, hpow_out x hxa hxb k, hk]⟩
  have hret : ∀ u v : X, ¬ σ.SameCycle u v →
      ∃ m : ℕ, 0 < m ∧ (σ ^ m) u = u ∧
        (∀ j, 0 < j → j < m → (σ ^ j) u ≠ u ∧ (σ ^ j) u ≠ v) ∧
        (∀ j, 0 < j → j ≤ m → ((σ * Equiv.swap u v) ^ j) v = (σ ^ j) u) := by
    intro u v huv
    have hex : ∃ k : ℕ, 0 < k ∧ (σ ^ k) u = u := by
      have hfin := isOfFinOrder_of_finite σ
      refine ⟨orderOf σ, orderOf_pos_iff.mpr hfin, ?_⟩
      rw [pow_orderOf_eq_one]; rfl
    let m := Nat.find hex
    have hm : 0 < m ∧ (σ ^ m) u = u := Nat.find_spec hex
    have hmin : ∀ j, 0 < j → j < m → (σ ^ j) u ≠ u ∧ (σ ^ j) u ≠ v := by
      intro j hj0 hjm
      refine ⟨fun heq ↦ Nat.find_min hex hjm ⟨hj0, heq⟩,
        fun heq ↦ huv ⟨j, by rw [zpow_natCast, heq]⟩⟩
    refine ⟨m, hm.1, hm.2, hmin, ?_⟩
    intro j hj0 hjm
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · simp [Perm.mul_apply]
      · rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih hj_pos (by omega)]
        have hne := hmin j hj_pos (by omega)
        change σ (Equiv.swap u v ((σ ^ j) u)) = σ ((σ ^ j) u)
        rw [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2]
  obtain ⟨m, hm_pos, hm_eq, _, hm_pow⟩ := hret a b hnsc
  obtain ⟨n, hn_pos, hn_eq, _, hn_pow⟩ := hret b a (fun h ↦ hnsc h.symm)
  have hswap_sym : Equiv.swap b a = Equiv.swap a b := Equiv.swap_comm b a
  have hab_sc : σ'.SameCycle a b :=
    Perm.SameCycle.symm ⟨(m : ℤ), by rw [zpow_natCast, hm_pow m hm_pos le_rfl, hm_eq]⟩
  have hin : ∀ x, (σ.SameCycle x a ∨ σ.SameCycle x b) → σ'.SameCycle x a := by
    rintro x (hxa | hxb)
    · obtain ⟨t, ht⟩ := hxa.symm.exists_nat_pow_eq
      have hmod : ∀ q : ℕ, (σ ^ (m * q)) a = a := by
        intro q
        induction q with
        | zero => rfl
        | succ q ihq => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hm_eq, ihq]
      have hdiv : t % m + m * (t / m) = t := by rw [add_comm]; exact Nat.div_add_mod t m
      have hrem : (σ ^ (t % m)) a = x := by
        calc (σ ^ (t % m)) a
            = (σ ^ (t % m)) ((σ ^ (m * (t / m))) a) := by rw [hmod]
          _ = (σ ^ (t % m + m * (t / m))) a := by rw [← Perm.mul_apply, ← pow_add]
          _ = (σ ^ t) a := by rw [hdiv]
          _ = x := ht
      rcases Nat.eq_zero_or_pos (t % m) with h0 | hpos
      · rw [h0] at hrem; rw [← hrem]; exact Perm.SameCycle.rfl
      · have h1 := hm_pow (t % m) hpos (le_of_lt (Nat.mod_lt t hm_pos))
        exact (Perm.SameCycle.symm ⟨((t % m : ℕ) : ℤ), by rw [zpow_natCast, h1.trans hrem]⟩).trans
          hab_sc.symm
    · obtain ⟨t, ht⟩ := hxb.symm.exists_nat_pow_eq
      have hmod : ∀ q : ℕ, (σ ^ (n * q)) b = b := by
        intro q
        induction q with
        | zero => rfl
        | succ q ihq => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hn_eq, ihq]
      have hdiv : t % n + n * (t / n) = t := by rw [add_comm]; exact Nat.div_add_mod t n
      have hrem : (σ ^ (t % n)) b = x := by
        calc (σ ^ (t % n)) b
            = (σ ^ (t % n)) ((σ ^ (n * (t / n))) b) := by rw [hmod]
          _ = (σ ^ (t % n + n * (t / n))) b := by rw [← Perm.mul_apply, ← pow_add]
          _ = (σ ^ t) b := by rw [hdiv]
          _ = x := ht
      rcases Nat.eq_zero_or_pos (t % n) with h0 | hpos
      · rw [h0] at hrem; rw [← hrem]; exact hab_sc.symm
      · have h1 := hn_pow (t % n) hpos (le_of_lt (Nat.mod_lt t hn_pos))
        rw [hswap_sym] at h1
        exact Perm.SameCycle.symm ⟨((t % n : ℕ) : ℤ), by rw [zpow_natCast, h1.trans hrem]⟩
  have hchar : ∀ x y, σ'.SameCycle x y →
      σ.SameCycle x y ∨ ((σ.SameCycle x a ∨ σ.SameCycle x b) ∧
        (σ.SameCycle y a ∨ σ.SameCycle y b)) := by
    intro x y hxy
    by_cases hx : σ.SameCycle x a ∨ σ.SameCycle x b
    · right
      refine ⟨hx, ?_⟩
      by_contra hy
      push Not at hy
      have h1 := (hout y x hy.1 hy.2).mp hxy.symm
      rcases hx with hxa | hxb
      · exact hy.1 (h1.trans hxa)
      · exact hy.2 (h1.trans hxb)
    · push Not at hx
      left
      exact (hout x y hx.1 hx.2).mp hxy
  exact ⟨hout, hab_sc, hin, hchar⟩

/-- Iterated splitting: multiplying `ρ₀` by `swapProd u v t ht` on `t` distinct `ρ₀`-cycles
increases `orbitCount` by `t` and splits each of those `t` cycles into two disjoint cycles. -/
theorem orbitCount_mul_swapProd_split [Finite X] [DecidableEq X] {k : ℕ}
    (ρ₀ : Perm X) (u v : Fin k → X)
    (huv_ne : ∀ i, u i ≠ v i)
    (huv_sc : ∀ i, ρ₀.SameCycle (u i) (v i))
    (hdisj : ∀ i j, i ≠ j → ¬ ρ₀.SameCycle (u i) (u j))
    (t : ℕ) (ht : t ≤ k) :
    let ρ := ρ₀ * swapProd u v t ht
    orbitCount ρ = orbitCount ρ₀ + t ∧
    (∀ x y, (∀ i : Fin k, i.1 < t → ¬ ρ₀.SameCycle x (u i)) →
      (ρ.SameCycle x y ↔ ρ₀.SameCycle x y)) ∧
    (∀ x y, ρ.SameCycle x y → ρ₀.SameCycle x y) ∧
    (∀ i : Fin k, i.1 < t → ¬ ρ.SameCycle (u i) (v i)) ∧
    (∀ i : Fin k, i.1 < t → ∀ x, ρ₀.SameCycle x (u i) →
      ρ.SameCycle x (u i) ∨ ρ.SameCycle x (v i)) := by
  induction t with
  | zero =>
    refine ⟨by simp [swapProd], ?_, ?_, ?_, ?_⟩
    · intro x y _; simp [swapProd]
    · intro x y h; simpa [swapProd] using h
    · intro i hi; omega
    · intro i hi; omega
  | succ t ih =>
    obtain ⟨hcnt, hout, hle, hnot, hcov⟩ := ih (Nat.le_of_succ_le ht)
    let σ := ρ₀ * swapProd u v t (Nat.le_of_succ_le ht)
    let a := u ⟨t, ht⟩
    let b := v ⟨t, ht⟩
    have hρ_eq : ρ₀ * swapProd u v (t + 1) ht = σ * Equiv.swap a b := by
      simp [swapProd, σ, a, b, mul_assoc]
    have ha_out : ∀ i : Fin k, i.1 < t → ¬ ρ₀.SameCycle a (u i) := by
      intro i hi
      exact hdisj ⟨t, ht⟩ i (fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega)
    have hsc_σ : σ.SameCycle a b := (hout a b ha_out).mpr (huv_sc ⟨t, ht⟩)
    obtain ⟨hs_out, hs_le, hs_not, hs_cov⟩ := sameCycle_mul_swap_split (huv_ne ⟨t, ht⟩) hsc_σ
    have hcnt' : orbitCount (σ * Equiv.swap a b) = orbitCount ρ₀ + (t + 1) := by
      rw [orbitCount_mul_swap_of_sameCycle (huv_ne ⟨t, ht⟩) hsc_σ]
      change orbitCount σ = orbitCount ρ₀ + t at hcnt
      omega
    rw [hρ_eq]
    refine ⟨hcnt', ?_, ?_, ?_, ?_⟩
    · intro x y hx
      have hx_t : ¬ ρ₀.SameCycle x a := hx ⟨t, ht⟩ (Nat.lt_succ_self t)
      have hx_prev : ∀ i : Fin k, i.1 < t → ¬ ρ₀.SameCycle x (u i) :=
        fun i hi ↦ hx i (Nat.lt_succ_of_lt hi)
      have hx_σ : ¬ σ.SameCycle x a := by rwa [hout x a hx_prev]
      rw [hs_out x y hx_σ, hout x y hx_prev]
    · intro x y hxy
      exact hle x y (hs_le x y hxy)
    · intro i hi
      by_cases hit : i.1 = t
      · have hi' : i = ⟨t, ht⟩ := Fin.ext hit
        subst hi'; exact hs_not
      · have hlt : i.1 < t := by omega
        have hi_out : ¬ σ.SameCycle (u i) a := by
          intro hsc
          exact ha_out i hlt (hle (u i) a hsc).symm
        rw [hs_out (u i) (v i) hi_out]
        exact hnot i hlt
    · intro i hi x hx
      by_cases hit : i.1 = t
      · have hi' : i = ⟨t, ht⟩ := Fin.ext hit
        subst hi'
        have hx_prev : ∀ j : Fin k, j.1 < t → ¬ ρ₀.SameCycle x (u j) := fun j hj hxj ↦
          ha_out j hj (hx.symm.trans hxj)
        exact hs_cov x ((hout x a hx_prev).mpr hx)
      · have hlt : i.1 < t := by omega
        have hx_out : ¬ σ.SameCycle x a := fun hsc ↦
          ha_out i hlt ((hle x a hsc).symm.trans hx)
        rw [hs_out x (u i) hx_out, hs_out x (v i) hx_out]
        exact hcov i hlt x hx

/-- Iterated merging: multiplying `ρ₀` by `swapProd u v t ht` where `u i` and `v i` lie in
pairwise distinct `ρ₀`-cycles decreases `orbitCount` by `t` and merges each pair `(u i, v i)`. -/
theorem orbitCount_mul_swapProd_merge [Finite X] [DecidableEq X] {k : ℕ}
    (ρ₀ : Perm X) (u v : Fin k → X)
    (hu_disj : ∀ i j, i ≠ j → ¬ ρ₀.SameCycle (u i) (u j))
    (hv_disj : ∀ i j, i ≠ j → ¬ ρ₀.SameCycle (v i) (v j))
    (huv_disj : ∀ i j, ¬ ρ₀.SameCycle (u i) (v j))
    (t : ℕ) (ht : t ≤ k) :
    let ρ := ρ₀ * swapProd u v t ht
    orbitCount ρ + t = orbitCount ρ₀ ∧
    (∀ x y, (∀ i : Fin k, i.1 < t → ¬ ρ₀.SameCycle x (u i) ∧ ¬ ρ₀.SameCycle x (v i)) →
      (ρ.SameCycle x y ↔ ρ₀.SameCycle x y)) ∧
    (∀ i : Fin k, i.1 < t → ∀ x, (ρ₀.SameCycle x (u i) ∨ ρ₀.SameCycle x (v i)) →
      ρ.SameCycle x (u i)) ∧
    (∀ x y, ρ.SameCycle x y →
      ρ₀.SameCycle x y ∨ ∃ i : Fin k, i.1 < t ∧
        (ρ₀.SameCycle x (u i) ∨ ρ₀.SameCycle x (v i)) ∧
        (ρ₀.SameCycle y (u i) ∨ ρ₀.SameCycle y (v i))) := by
  induction t with
  | zero =>
    refine ⟨by simp [swapProd], ?_, ?_, ?_⟩
    · intro x y _; simp [swapProd]
    · intro i hi; omega
    · intro x y h; left; simpa [swapProd] using h
  | succ t ih =>
    obtain ⟨hcnt, hout, hin, hchar⟩ := ih (Nat.le_of_succ_le ht)
    let σ := ρ₀ * swapProd u v t (Nat.le_of_succ_le ht)
    let a := u ⟨t, ht⟩
    let b := v ⟨t, ht⟩
    have hρ_eq : ρ₀ * swapProd u v (t + 1) ht = σ * Equiv.swap a b := by
      simp [swapProd, σ, a, b, mul_assoc]
    have ha_out : ∀ i : Fin k, i.1 < t → ¬ ρ₀.SameCycle a (u i) ∧ ¬ ρ₀.SameCycle a (v i) := by
      intro i hi
      refine ⟨hu_disj ⟨t, ht⟩ i (fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega),
        huv_disj ⟨t, ht⟩ i⟩
    have hb_out : ∀ i : Fin k, i.1 < t → ¬ ρ₀.SameCycle b (u i) ∧ ¬ ρ₀.SameCycle b (v i) := by
      intro i hi
      refine ⟨fun h ↦ huv_disj i ⟨t, ht⟩ h.symm,
        hv_disj ⟨t, ht⟩ i (fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega)⟩
    have hnsc_σ : ¬ σ.SameCycle a b := by
      rw [hout a b ha_out]; exact huv_disj ⟨t, ht⟩ ⟨t, ht⟩
    obtain ⟨hm_out, hm_ab, hm_in, hm_char⟩ := sameCycle_mul_swap_merge hnsc_σ
    have hcnt' : orbitCount (σ * Equiv.swap a b) + (t + 1) = orbitCount ρ₀ := by
      have h1 := orbitCount_mul_swap_add_one_of_not_sameCycle hnsc_σ
      change orbitCount σ + t = orbitCount ρ₀ at hcnt
      omega
    rw [hρ_eq]
    refine ⟨hcnt', ?_, ?_, ?_⟩
    · intro x y hx
      have hx_prev : ∀ i : Fin k, i.1 < t → ¬ ρ₀.SameCycle x (u i) ∧ ¬ ρ₀.SameCycle x (v i) :=
        fun i hi ↦ hx i (Nat.lt_succ_of_lt hi)
      have hx_t := hx ⟨t, ht⟩ (Nat.lt_succ_self t)
      have hxa : ¬ σ.SameCycle x a := (hout x a hx_prev).not.mpr hx_t.1
      have hxb : ¬ σ.SameCycle x b := (hout x b hx_prev).not.mpr hx_t.2
      rw [hm_out x y hxa hxb, hout x y hx_prev]
    · intro i hi x hx
      by_cases hit : i.1 = t
      · have hi' : i = ⟨t, ht⟩ := Fin.ext hit
        subst hi'
        apply hm_in x
        rcases hx with hxa | hxb
        · left; exact ((hout a x ha_out).mpr hxa.symm).symm
        · right; exact ((hout b x hb_out).mpr hxb.symm).symm
      · have hlt : i.1 < t := by omega
        have hxa : ¬ σ.SameCycle x a := fun h ↦ by
          have h1 := (hout a x ha_out).mp h.symm
          rcases hx with hxu | hxv
          · exact (ha_out i hlt).1 (h1.trans hxu)
          · exact (ha_out i hlt).2 (h1.trans hxv)
        have hxb : ¬ σ.SameCycle x b := fun h ↦ by
          have h1 := (hout b x hb_out).mp h.symm
          rcases hx with hxu | hxv
          · exact (hb_out i hlt).1 (h1.trans hxu)
          · exact (hb_out i hlt).2 (h1.trans hxv)
        rw [hm_out x (u i) hxa hxb]
        exact hin i hlt x hx
    · intro x y hxy
      rcases hm_char x y hxy with hσ | ⟨hx_ab, hy_ab⟩
      · rcases hchar x y hσ with h0 | ⟨i, hi, hxi, hyi⟩
        · exact Or.inl h0
        · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hxi, hyi⟩
      · right
        refine ⟨⟨t, ht⟩, Nat.lt_succ_self t, ?_, ?_⟩
        · rcases hx_ab with hxa | hxb
          · left; exact ((hout a x ha_out).mp hxa.symm).symm
          · right; exact ((hout b x hb_out).mp hxb.symm).symm
        · rcases hy_ab with hya | hyb
          · left; exact ((hout a y ha_out).mp hya.symm).symm
          · right; exact ((hout b y hb_out).mp hyb.symm).symm

end SwapProdHelpers

namespace Q4CMap

variable {W : Type*}

/-! ### 2. Adding an Empty 1-Vertex Loop Face (`exists_addLoopFace`) -/

/-- Insert a fresh self-loop `{p, q}` at `x : Fin M.n` whose inner side `p` is a dedicated 1-dart
face with `faceVerts p = {M.vtx x}`, while keeping `toSimpleGraph` identical, preserving every
face vertex set, and leaving every face not containing `x` completely untouched. -/
theorem exists_addLoopFace (M : Q4CMap W) (x : Fin M.n) :
    ∃ (M' : Q4CMap W) (ι : Fin M.n ↪ Fin M'.n) (p : Fin M'.n),
      p ∉ Set.range ι ∧
      (∀ d, M'.vtx (ι d) = M.vtx d) ∧ M'.vtx p = M.vtx x ∧
      M'.facePerm p = p ∧
      M'.faceVerts p = {M.vtx x} ∧
      (∀ d, ¬ M'.facePerm.SameCycle p (ι d)) ∧
      (∀ d, ¬ M.facePerm.SameCycle x d → M'.facePerm (ι d) = ι (M.facePerm d)) ∧
      (∀ d₁ d₂, M'.facePerm.SameCycle (ι d₁) (ι d₂) ↔ M.facePerm.SameCycle d₁ d₂) ∧
      (∀ d, M'.faceVerts (ι d) = M.faceVerts d) ∧
      M'.toSimpleGraph = M.toSimpleGraph := by
  obtain ⟨M₁, ι₁, p₀, hp₀_out, hcov₁, hv₁, hvp₀, hαp₀, hα₁, hρ₁_x, hρ₁_p₀, hρ₁_ne,
    hf₁_x, hf₁_p₀, hf₁_ne⟩ := M.exists_insertDart x
  obtain ⟨M₂, ι₂, q, hq_out, hcov₂, hv₂, hvq, hαq, hα₂, hρ₂_p₀, hρ₂_q, hρ₂_ne,
    hf₂_p₀, hf₂_q, hf₂_ne⟩ := M₁.exists_insertDart p₀
  let ι : Fin M.n ↪ Fin M₂.n := ι₁.trans ι₂
  have hι : ∀ d, ι d = ι₂ (ι₁ d) := fun _ ↦ rfl
  let p : Fin M₂.n := ι₂ p₀
  have hp_out : p ∉ Set.range ι := fun ⟨d, hd⟩ ↦ hp₀_out ⟨d, ι₂.injective hd⟩
  have hq_out' : q ∉ Set.range ι := fun ⟨d, hd⟩ ↦ hq_out ⟨ι₁ d, hd⟩
  have hpq : p ≠ q := fun h ↦ hq_out ⟨p₀, h⟩
  have hι_ne_p : ∀ d, ι d ≠ p := fun d h ↦ hp_out ⟨d, h⟩
  have hι_ne_q : ∀ d, ι d ≠ q := fun d h ↦ hq_out' ⟨d, h⟩
  have hαp₂ : M₂.α p = p := by rw [hα₂, hαp₀]
  have hsc_pq : M₂.facePerm.SameCycle p q := ⟨1, by rw [zpow_one]; exact hf₂_p₀⟩
  let M' := M₂.addChord p q hpq hαp₂ hαq hsc_pq
  let ι' : Fin M.n ↪ Fin M'.n := ι
  let p' : Fin M'.n := p
  let q' : Fin M'.n := q
  have hf'_eq : ∀ d' : Fin M₂.n, M'.facePerm d' = Equiv.swap p q (M₂.facePerm d') := fun d' ↦ by
    change (Equiv.swap p q * M₂.α * M₂.ρ) d' = Equiv.swap p q (M₂.facePerm d')
    rw [mul_assoc]; rfl
  have hfp' : M'.facePerm p' = p' :=
    (hf'_eq p).trans (by rw [hf₂_p₀, Equiv.swap_apply_right])
  have hfx' : M'.facePerm (ι' x) = q' :=
    (hf'_eq (ι x)).trans (by
      rw [hι, hf₂_ne (ι₁ x) (fun h ↦ hp₀_out ⟨x, h⟩), hf₁_x, Equiv.swap_apply_left])
  have hfq' : M'.facePerm q' = ι' (M.facePerm x) :=
    (hf'_eq q).trans (by
      rw [hf₂_q, hf₁_p₀]
      exact Equiv.swap_apply_of_ne_of_ne (hι_ne_p _) (hι_ne_q _))
  have hfne' : ∀ d, d ≠ x → M'.facePerm (ι' d) = ι' (M.facePerm d) := fun d hdx ↦
    (hf'_eq (ι d)).trans (by
      rw [hι, hf₂_ne (ι₁ d) (fun h ↦ hp₀_out ⟨d, h⟩), hf₁_ne d hdx]
      exact Equiv.swap_apply_of_ne_of_ne (hι_ne_p _) (hι_ne_q _))
  have hv' : ∀ d, M'.vtx (ι' d) = M.vtx d := fun d ↦ by
    change M₂.vtx (ι₂ (ι₁ d)) = M.vtx d; rw [hv₂, hv₁]
  have hvp' : M'.vtx p' = M.vtx x := by change M₂.vtx (ι₂ p₀) = M.vtx x; rw [hv₂, hvp₀]
  have hvq' : M'.vtx q' = M.vtx x := by change M₂.vtx q = M.vtx x; rw [hvq, hvp₀]
  have hfp_pow : ∀ k : ℤ, (M'.facePerm ^ k) p' = p' := fun k ↦ by
    induction k using Int.induction_on with
    | zero => rfl
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_one_add, Perm.mul_apply, ih, hfp']
    | pred k ih =>
      rw [show (-↑k - 1 : ℤ) = -1 + (-↑k) by ring, zpow_add, Perm.mul_apply, zpow_neg_one, ih]
      apply M'.facePerm.injective
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hfp']
  have hnot_sc_p : ∀ d, ¬ M'.facePerm.SameCycle p' (ι' d) := by
    rintro d ⟨k, hk⟩
    rw [hfp_pow k] at hk
    exact hι_ne_p d hk.symm
  have hstep_sc : ∀ d : Fin M.n, M'.facePerm.SameCycle (ι' d) (ι' (M.facePerm d)) := fun d ↦ by
    by_cases hdx : d = x
    · subst hdx; exact ⟨2, by rw [zpow_two, Perm.mul_apply, hfx', hfq']⟩
    · exact ⟨1, by rw [zpow_one, hfne' d hdx]⟩
  have hsc_fwd : ∀ d₁ d₂, M.facePerm.SameCycle d₁ d₂ →
      M'.facePerm.SameCycle (ι' d₁) (ι' d₂) := by
    intro d₁ d₂ hsc
    obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    have hpow : ∀ t : ℕ, M'.facePerm.SameCycle (ι' d₁) (ι' ((M.facePerm ^ t) d₁)) := by
      intro t
      induction t with
      | zero => exact Perm.SameCycle.rfl
      | succ t ih =>
        rw [pow_succ', Perm.mul_apply]
        exact ih.trans (hstep_sc _)
    exact hk ▸ hpow k
  have hsc_bwd : ∀ d₁ d₂, M'.facePerm.SameCycle (ι' d₁) (ι' d₂) →
      M.facePerm.SameCycle d₁ d₂ := by
    intro d₁ d₂ hsc
    obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    have hinv : ∀ t : ℕ, ∃ d : Fin M.n, M.facePerm.SameCycle d₁ d ∧
        ((M'.facePerm ^ t) (ι' d₁) = ι' d ∨
          ((M'.facePerm ^ t) (ι' d₁) = q' ∧ d = x)) := by
      intro t
      induction t with
      | zero => exact ⟨d₁, Perm.SameCycle.rfl, Or.inl rfl⟩
      | succ t ih =>
        obtain ⟨d, hd, hcase⟩ := ih
        rw [pow_succ', Perm.mul_apply]
        rcases hcase with heq | ⟨heq, hdx⟩
        · rw [heq]
          by_cases hdx' : d = x
          · exact ⟨x, hdx' ▸ hd, Or.inr ⟨hdx' ▸ hfx', rfl⟩⟩
          · exact ⟨M.facePerm d, hd.trans ⟨1, by rw [zpow_one]⟩, Or.inl (hfne' d hdx')⟩
        · rw [heq]
          exact ⟨M.facePerm x, (hdx ▸ hd).trans ⟨1, by rw [zpow_one]⟩, Or.inl hfq'⟩
    obtain ⟨d, hd, hcase⟩ := hinv k
    rw [hk] at hcase
    rcases hcase with heq | ⟨heq, _⟩
    · exact (ι'.injective heq) ▸ hd
    · exact (hι_ne_q d₂ heq).elim
  refine ⟨M', ι', p', hp_out, hv', hvp', hfp', ?_, hnot_sc_p, ?_, ?_, ?_, ?_⟩
  · ext w
    simp only [mem_faceVerts_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨d', ⟨k, hk⟩, rfl⟩
      rw [hfp_pow k] at hk
      rw [← hk, hvp']
    · rintro rfl
      exact ⟨p', Perm.SameCycle.rfl, hvp'⟩
  · intro d hd
    exact hfne' d (fun h ↦ hd (h ▸ Perm.SameCycle.rfl))
  · intro d₁ d₂
    exact ⟨hsc_bwd d₁ d₂, hsc_fwd d₁ d₂⟩
  · intro d
    ext w
    simp only [mem_faceVerts_iff]
    constructor
    · rintro ⟨d', hsc', rfl⟩
      have hcov : (d' : Fin M₂.n) = p ∨ (d' : Fin M₂.n) = q ∨ ∃ d₀, (d' : Fin M₂.n) = ι d₀ := by
        rcases hcov₂ d' with h | ⟨d₁, h⟩
        · exact Or.inr (Or.inl h)
        · rcases hcov₁ d₁ with rfl | ⟨d₀, rfl⟩
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨d₀, h.symm⟩)
      rcases hcov with h | h | ⟨d₀, h⟩
      · have heq : d' = p' := h
        rw [heq] at hsc'
        exact (hnot_sc_p d hsc'.symm).elim
      · have heq : d' = q' := h
        rw [heq] at hsc' ⊢
        have hsc_x : M'.facePerm.SameCycle (ι' d) (ι' x) :=
          hsc'.trans (Perm.SameCycle.symm ⟨1, by rw [zpow_one, hfx']⟩)
        exact ⟨x, hsc_bwd d x hsc_x, hvq'.symm⟩
      · have heq : d' = ι' d₀ := h
        rw [heq] at hsc' ⊢
        exact ⟨d₀, hsc_bwd d d₀ hsc', (hv' d₀).symm⟩
    · rintro ⟨d₀, hsc, rfl⟩
      exact ⟨ι' d₀, hsc_fwd d d₀ hsc, hv' d₀⟩
  · ext u v
    simp only [toSimpleGraph_adj]
    constructor
    · rintro ⟨hne, d', h1, h2⟩
      have hcov : (d' : Fin M₂.n) = p ∨ (d' : Fin M₂.n) = q ∨ ∃ d₀, (d' : Fin M₂.n) = ι d₀ := by
        rcases hcov₂ d' with h | ⟨d₁, h⟩
        · exact Or.inr (Or.inl h)
        · rcases hcov₁ d₁ with rfl | ⟨d₀, rfl⟩
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨d₀, h.symm⟩)
      rcases hcov with h | h | ⟨d₀, h⟩
      · have heq : d' = p' := h
        rw [heq] at h1 h2
        have hαp' : M'.α p' = q' := by
          change (Equiv.swap p q * M₂.α) p = q; rw [Perm.mul_apply, hαp₂, Equiv.swap_apply_left]
        rw [hvp'] at h1; rw [hαp', hvq'] at h2
        exact (hne (h1.symm.trans h2)).elim
      · have heq : d' = q' := h
        rw [heq] at h1 h2
        have hαq' : M'.α q' = p' := by
          change (Equiv.swap p q * M₂.α) q = p; rw [Perm.mul_apply, hαq, Equiv.swap_apply_right]
        rw [hvq'] at h1; rw [hαq', hvp'] at h2
        exact (hne (h1.symm.trans h2)).elim
      · have heq : d' = ι' d₀ := h
        rw [heq] at h1 h2
        refine ⟨hne, d₀, ?_, ?_⟩
        · rwa [hv'] at h1
        · have hαd : M'.α (ι' d₀) = ι' (M.α d₀) := by
            change (Equiv.swap p q * M₂.α) (ι d₀) = ι (M.α d₀)
            rw [Perm.mul_apply, hι, hα₂, hα₁, ← hι]
            exact Equiv.swap_apply_of_ne_of_ne (hι_ne_p _) (hι_ne_q _)
          rwa [hαd, hv'] at h2
    · rintro ⟨hne, d₀, h1, h2⟩
      refine ⟨hne, ι' d₀, by rw [hv', h1], ?_⟩
      have hαd : M'.α (ι' d₀) = ι' (M.α d₀) := by
        change (Equiv.swap p q * M₂.α) (ι d₀) = ι (M.α d₀)
        rw [Perm.mul_apply, hι, hα₂, hα₁, ← hι]
        exact Equiv.swap_apply_of_ne_of_ne (hι_ne_p _) (hι_ne_q _)
      rw [hαd, hv', h2]

/-! ### 3. Cutting a Planar Map Along a Simple Cycle (`exists_cutCycle`) -/

theorem finRotate_ne_self {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    finRotate k i ≠ i := by
  intro h
  have hval := congrArg Fin.val h
  rw [finRotate_val_eq] at hval
  by_cases h1 : i.1 + 1 < k
  · rw [Nat.mod_eq_of_lt h1] at hval; omega
  · have h2 : i.1 + 1 = k := by omega
    rw [h2, Nat.mod_self] at hval; omega

/-- Iterated edge doubling along a simple `k`-cycle `(a, b)` in `M`. -/
theorem exists_doubleCycle (M : Q4CMap W) {k : ℕ} (hk : 2 ≤ k)
    {C : Fin k → W} (hC : Function.Injective C)
    (a b : Fin k → Fin M.n)
    (hα : ∀ i, M.α (a i) = b (finRotate k i))
    (hvtx_a : ∀ i, M.vtx (a i) = C i)
    (hvtx_b : ∀ i, M.vtx (b i) = C i)
    (t : ℕ) (ht : t ≤ k) :
    ∃ (M_t : Q4CMap W) (ι : Fin M.n ↪ Fin M_t.n) (tr : Fin M.n ↪ Fin M_t.n)
      (p q : ∀ j : Fin k, j.1 < t → Fin M_t.n),
      (∀ j hj, p j hj ∉ Set.range ι ∧ q j hj ∉ Set.range ι) ∧
      (∀ j₁ hj₁ j₂ hj₂, p j₁ hj₁ = p j₂ hj₂ → j₁ = j₂) ∧
      (∀ j₁ hj₁ j₂ hj₂, q j₁ hj₁ = q j₂ hj₂ → j₁ = j₂) ∧
      (∀ j₁ hj₁ j₂ hj₂, p j₁ hj₁ ≠ q j₂ hj₂) ∧
      (∀ d' : Fin M_t.n, d' ∈ Set.range ι ∨
        (∃ j hj, d' = p j hj) ∨ (∃ j hj, d' = q j hj)) ∧
      (∀ d, M_t.vtx (ι d) = M.vtx d) ∧
      (∀ j hj, M_t.vtx (p j hj) = C j ∧ M_t.vtx (q j hj) = C (finRotate k j)) ∧
      (∀ d, M_t.α (ι d) = ι (M.α d)) ∧
      (∀ j hj, M_t.α (p j hj) = q j hj ∧ M_t.α (q j hj) = p j hj) ∧
      (∀ j hj, M_t.ρ (p j hj) = ι (a j) ∧ M_t.ρ (ι (b (finRotate k j))) = q j hj) ∧
      (∀ j hj, M_t.ρ (q j hj) =
        if h : M.ρ (b (finRotate k j)) = a (finRotate k j) ∧ (finRotate k j).1 < t
        then p (finRotate k j) h.2 else ι (M.ρ (b (finRotate k j)))) ∧
      (∀ d, (∀ j : Fin k, j.1 < t → d ≠ b (finRotate k j)) →
        M_t.ρ (ι d) =
          if h : ∃ j : Fin k, j.1 < t ∧ M.ρ d = a j
          then p (Classical.choose h) (Classical.choose_spec h).1 else ι (M.ρ d)) ∧
      (∀ j hj, M_t.facePerm (p j hj) = ι (b (finRotate k j)) ∧
        M_t.facePerm (ι (b (finRotate k j))) = p j hj) ∧
      (∀ d, M_t.vtx (tr d) = M.vtx d) ∧
      (∀ d, M_t.facePerm (tr d) = tr (M.facePerm d)) ∧
      (∀ d j hj, tr d ≠ p j hj ∧ tr d ≠ ι (b (finRotate k j))) ∧
      (∀ j hj, tr (b (finRotate k j)) = q j hj) ∧
      (∀ d, (∀ j : Fin k, j.1 < t → d ≠ b (finRotate k j)) → tr d = ι d) ∧
      M_t.toSimpleGraph = M.toSimpleGraph := by
  classical
  have ha_inj : Function.Injective a := fun i j h ↦
    hC (by rw [← hvtx_a i, ← hvtx_a j, h])
  have hb_inj : Function.Injective b := fun i j h ↦
    hC (by rw [← hvtx_b i, ← hvtx_b j, h])
  induction t with
  | zero =>
    refine ⟨M, Function.Embedding.refl _, Function.Embedding.refl _,
      fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun d' ↦ Or.inl ⟨d', rfl⟩, fun _ ↦ rfl, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun _ ↦ rfl, fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun _ h ↦ (Nat.not_lt_zero _ h).elim, ?_, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ _ ↦ rfl, rfl⟩
    intro d _
    simp only [Nat.not_lt_zero, false_and, exists_false, ↓reduceDIte]
    rfl
  | succ t ih =>
    obtain ⟨M_t, ι_t, tr_t, p_t, q_t, hpq_out, hp_inj, hq_inj, hpq_ne, hcov_t,
      hv_t, hvpq_t, hα_t, hαpq_t, hρpq_t, hρq_t, hρd_t, hfdig_t,
      hvtr_t, hftr_t, htr_av_t, htr_b_t, htr_ne_t, hgr_t⟩ := ih (Nat.le_of_succ_le ht)
    let j₀ : Fin k := ⟨t, ht⟩
    have hα_ne : M_t.α (ι_t (a j₀)) ≠ ι_t (a j₀) := by
      intro heq
      have h1 := congrArg M_t.vtx heq
      rw [hα_t, hv_t, hv_t, hα, hvtx_b, hvtx_a] at h1
      exact finRotate_ne_self hk j₀ (hC h1)
    obtain ⟨M', ι_s, p_new, q_new, tr_s, hp_new_out, hq_new_out, hpq_new, hcov_s,
      hv_s, hvp_new, hvq_new, hαp_new, hαq_new, hα_s, hρp_new, hρb_new, hρ_s_ne,
      hfp_new, hfb_new, htrs_def, hvtr_s, hftr_s, htrs_av, hgr_s⟩ :=
      M_t.exists_doubleEdge (ι_t (a j₀)) hα_ne
    have hα_aj₀ : M_t.α (ι_t (a j₀)) = ι_t (b (finRotate k j₀)) := by rw [hα_t, hα]
    have hρ_pre_ne_b : M_t.ρ⁻¹ (ι_t (a j₀)) ≠ M_t.α (ι_t (a j₀)) := by
      intro heq
      have h1 : M_t.vtx (M_t.ρ⁻¹ (ι_t (a j₀))) = M_t.vtx (M_t.α (ι_t (a j₀))) :=
        congrArg M_t.vtx heq
      have h2 : M_t.vtx (M_t.ρ⁻¹ (ι_t (a j₀))) = C j₀ := by
        rw [← M_t.vtx_rot (M_t.ρ⁻¹ (ι_t (a j₀)))]
        have : M_t.ρ (M_t.ρ⁻¹ (ι_t (a j₀))) = ι_t (a j₀) := by
          rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
        rw [this, hv_t, hvtx_a]
      rw [h2, hα_aj₀, hv_t, hvtx_b] at h1
      exact finRotate_ne_self hk j₀ (hC h1.symm)
    have hρ_pre_eq : M'.ρ (ι_s (M_t.ρ⁻¹ (ι_t (a j₀)))) = p_new := by
      have h1 : M'.facePerm (tr_s (M_t.ρ⁻¹ (ι_t (a j₀)))) =
          tr_s (M_t.facePerm (M_t.ρ⁻¹ (ι_t (a j₀)))) := hftr_s _
      have h2 : M_t.facePerm (M_t.ρ⁻¹ (ι_t (a j₀))) = M_t.α (ι_t (a j₀)) := by
        rw [facePerm_def, Perm.mul_apply]
        congr 1
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
      rw [h2, htrs_def, htrs_def] at h1
      simp only [hρ_pre_ne_b, ↓reduceIte] at h1
      apply M'.α.injective
      change M'.facePerm (ι_s (M_t.ρ⁻¹ (ι_t (a j₀)))) = M'.α p_new
      rw [h1, hαp_new]
    have hρ_qnew_eq : M'.ρ q_new = ι_s (M_t.ρ (M_t.α (ι_t (a j₀)))) := by
      have h1 : M'.facePerm (tr_s (M_t.α (ι_t (a j₀)))) =
          tr_s (M_t.facePerm (M_t.α (ι_t (a j₀)))) := hftr_s _
      have hne_f : M_t.facePerm (M_t.α (ι_t (a j₀))) ≠ M_t.α (ι_t (a j₀)) := by
        intro heq
        apply hρ_pre_ne_b
        apply M_t.ρ.injective
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
        exact M_t.α.injective heq.symm
      rw [htrs_def, htrs_def] at h1
      simp only [hne_f, ↓reduceIte] at h1
      apply M'.α.injective
      change M'.facePerm q_new = M'.α (ι_s (M_t.ρ (M_t.α (ι_t (a j₀)))))
      rw [h1, hα_s]; rfl
    let ι' : Fin M.n ↪ Fin M'.n := ι_t.trans ι_s
    let tr' : Fin M.n ↪ Fin M'.n := tr_t.trans tr_s
    let p' : ∀ j : Fin k, j.1 < t + 1 → Fin M'.n := fun j hj ↦
      if h : j.1 < t then ι_s (p_t j h) else p_new
    let q' : ∀ j : Fin k, j.1 < t + 1 → Fin M'.n := fun j hj ↦
      if h : j.1 < t then ι_s (q_t j h) else q_new
    have hι'_eq : ∀ d, ι' d = ι_s (ι_t d) := fun _ ↦ rfl
    have hj₀_val : j₀.1 = t := rfl
    have hj₀_eq : ∀ j : Fin k, j.1 < t + 1 → ¬ j.1 < t → j = j₀ := fun j hj hnt ↦
      Fin.ext (by omega)
    have hprev_ne_b : ∀ j (hj : j.1 < t), b (finRotate k j) ≠ b (finRotate k j₀) :=
      fun j hj heq ↦ by
      have := congrArg Fin.val ((finRotate k).injective (hb_inj heq))
      omega
    have hprev_ne_pre_p : ∀ j (hj : j.1 < t), p_t j hj ≠ M_t.ρ⁻¹ (ι_t (a j₀)) := fun j hj heq ↦ by
      have h1 : M_t.ρ (p_t j hj) = ι_t (a j₀) := by
        rw [heq, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
      rw [(hρpq_t j hj).1] at h1
      have := congrArg Fin.val (ha_inj (ι_t.injective h1))
      omega
    have hprev_ne_pre_b : ∀ j (hj : j.1 < t),
        ι_t (b (finRotate k j)) ≠ M_t.ρ⁻¹ (ι_t (a j₀)) := fun j hj heq ↦ by
      have h1 : M_t.ρ (ι_t (b (finRotate k j))) = ι_t (a j₀) := by
        rw [heq, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
      rw [(hρpq_t j hj).2] at h1
      exact (hpq_out j hj).2 ⟨a j₀, h1.symm⟩
    refine ⟨M', ι', tr', p', q', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, hgr_s.trans hgr_t⟩
    · intro j hj
      dsimp only [p', q']
      split_ifs with hlt
      · refine ⟨fun ⟨d, hd⟩ ↦ (hpq_out j hlt).1 ⟨d, ι_s.injective hd⟩,
          fun ⟨d, hd⟩ ↦ (hpq_out j hlt).2 ⟨d, ι_s.injective hd⟩⟩
      · refine ⟨fun ⟨d, hd⟩ ↦ hp_new_out ⟨ι_t d, hd⟩,
          fun ⟨d, hd⟩ ↦ hq_new_out ⟨ι_t d, hd⟩⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      dsimp only [p'] at heq
      by_cases h1 : j₁.1 < t <;> by_cases h2 : j₂.1 < t <;> simp only [h1, h2, ↓reduceDIte] at heq
      · exact hp_inj j₁ h1 j₂ h2 (ι_s.injective heq)
      · exact (hp_new_out ⟨p_t j₁ h1, heq⟩).elim
      · exact (hp_new_out ⟨p_t j₂ h2, heq.symm⟩).elim
      · exact (hj₀_eq j₁ hj₁ h1).trans (hj₀_eq j₂ hj₂ h2).symm
    · intro j₁ hj₁ j₂ hj₂ heq
      dsimp only [q'] at heq
      by_cases h1 : j₁.1 < t <;> by_cases h2 : j₂.1 < t <;> simp only [h1, h2, ↓reduceDIte] at heq
      · exact hq_inj j₁ h1 j₂ h2 (ι_s.injective heq)
      · exact (hq_new_out ⟨q_t j₁ h1, heq⟩).elim
      · exact (hq_new_out ⟨q_t j₂ h2, heq.symm⟩).elim
      · exact (hj₀_eq j₁ hj₁ h1).trans (hj₀_eq j₂ hj₂ h2).symm
    · intro j₁ hj₁ j₂ hj₂ heq
      dsimp only [p', q'] at heq
      by_cases h1 : j₁.1 < t <;> by_cases h2 : j₂.1 < t <;> simp only [h1, h2, ↓reduceDIte] at heq
      · exact hpq_ne j₁ h1 j₂ h2 (ι_s.injective heq)
      · exact hq_new_out ⟨p_t j₁ h1, heq⟩
      · exact hp_new_out ⟨q_t j₂ h2, heq.symm⟩
      · exact hpq_new heq
    · intro d'
      rcases hcov_s d' with rfl | rfl | ⟨d_t, rfl⟩
      · exact Or.inr (Or.inl ⟨j₀, Nat.lt_succ_self t, by simp [p', j₀]⟩)
      · exact Or.inr (Or.inr ⟨j₀, Nat.lt_succ_self t, by simp [q', j₀]⟩)
      · rcases hcov_t d_t with ⟨d, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · exact Or.inl ⟨d, rfl⟩
        · exact Or.inr (Or.inl ⟨j, Nat.lt_succ_of_lt hj, by simp [p', hj]⟩)
        · exact Or.inr (Or.inr ⟨j, Nat.lt_succ_of_lt hj, by simp [q', hj]⟩)
    · intro d; rw [hι'_eq, hv_s, hv_t]
    · intro j hj
      dsimp only [p', q']
      split_ifs with hlt
      · rw [hv_s, hv_s]; exact hvpq_t j hlt
      · have heq := hj₀_eq j hj hlt; subst heq
        rw [hvp_new, hvq_new, hα_aj₀, hv_t, hv_t, hvtx_a, hvtx_b]; exact ⟨rfl, rfl⟩
    · intro d; rw [hι'_eq, hα_s, hα_t]; rfl
    · intro j hj
      dsimp only [p', q']
      split_ifs with hlt
      · rw [hα_s, hα_s, (hαpq_t j hlt).1, (hαpq_t j hlt).2]; exact ⟨rfl, rfl⟩
      · exact ⟨hαp_new, hαq_new⟩
    · intro j hj
      dsimp only [p', q']
      split_ifs with hlt
      · constructor
        · rw [hρ_s_ne (p_t j hlt) (hprev_ne_pre_p j hlt)
            (fun h ↦ (hpq_out j hlt).1 ⟨b (finRotate k j₀), (hα_aj₀.symm.trans h.symm)⟩),
            (hρpq_t j hlt).1]; rfl
        · rw [hι'_eq, hρ_s_ne (ι_t (b (finRotate k j))) (hprev_ne_pre_b j hlt)
            (fun h ↦ hprev_ne_b j hlt (ι_t.injective (h.trans hα_aj₀))),
            (hρpq_t j hlt).2]
      · have heq := hj₀_eq j hj hlt; subst heq
        exact ⟨hρp_new, by rw [hι'_eq, ← hα_aj₀]; exact hρb_new⟩
    · intro j hj
      dsimp only [p', q']
      by_cases hlt : j.1 < t <;>
        by_cases hcond : M.ρ (b (finRotate k j)) = a (finRotate k j) ∧ (finRotate k j).1 < t + 1
      · by_cases hcond_lt : (finRotate k j).1 < t
        · simp only [hlt, hcond, hcond_lt, and_self, ↓reduceDIte]
          have hqt_eq : M_t.ρ (q_t j hlt) = p_t (finRotate k j) hcond_lt := by
            rw [hρq_t j hlt]
            simp only [hcond.1, hcond_lt, and_self, ↓reduceDIte]
          have hne_pre : q_t j hlt ≠ M_t.ρ⁻¹ (ι_t (a j₀)) := fun h ↦ by
            have h1 : M_t.ρ (q_t j hlt) = ι_t (a j₀) := by
              rw [h, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
            rw [hqt_eq] at h1
            exact (hpq_out _ hcond_lt).1 ⟨a j₀, h1.symm⟩
          have hne_b : q_t j hlt ≠ M_t.α (ι_t (a j₀)) := fun h ↦
            (hpq_out j hlt).2 ⟨b (finRotate k j₀), hα_aj₀.symm.trans h.symm⟩
          rw [hρ_s_ne (q_t j hlt) hne_pre hne_b, hqt_eq]
        · simp only [hlt, hcond, hcond_lt, and_self, ↓reduceDIte]
          have hrot_eq : finRotate k j = j₀ := hj₀_eq (finRotate k j) hcond.2 hcond_lt
          have hqt_eq : M_t.ρ (q_t j hlt) = ι_t (a j₀) := by
            rw [hρq_t j hlt]
            have hnot : ¬ (M.ρ (b (finRotate k j)) = a (finRotate k j) ∧ (finRotate k j).1 < t) :=
              fun h ↦ hcond_lt h.2
            simp only [hnot, ↓reduceDIte]
            rw [hcond.1, hrot_eq]
          have hpre : q_t j hlt = M_t.ρ⁻¹ (ι_t (a j₀)) := by
            apply M_t.ρ.injective
            rw [hqt_eq, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
          rw [hpre, hρ_pre_eq]
      · simp only [hlt, hcond, ↓reduceDIte]
        have hnot : ¬ (M.ρ (b (finRotate k j)) = a (finRotate k j) ∧ (finRotate k j).1 < t) :=
          fun h ↦ hcond ⟨h.1, Nat.lt_succ_of_lt h.2⟩
        have hqt_eq : M_t.ρ (q_t j hlt) = ι_t (M.ρ (b (finRotate k j))) := by
          rw [hρq_t j hlt]; simp only [hnot, ↓reduceDIte]
        have hne_pre : q_t j hlt ≠ M_t.ρ⁻¹ (ι_t (a j₀)) := fun h ↦ by
          have h1 : M_t.ρ (q_t j hlt) = ι_t (a j₀) := by
            rw [h, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
          rw [hqt_eq] at h1
          have h2 : M.ρ (b (finRotate k j)) = a j₀ := ι_t.injective h1
          have h3 : finRotate k j = j₀ := hC (by
            rw [← hvtx_b (finRotate k j), ← M.vtx_rot (b (finRotate k j)), h2, hvtx_a])
          exact hcond ⟨h3 ▸ h2, by rw [h3]; exact Nat.lt_succ_self t⟩
        have hne_b : q_t j hlt ≠ M_t.α (ι_t (a j₀)) := fun h ↦
          (hpq_out j hlt).2 ⟨b (finRotate k j₀), hα_aj₀.symm.trans h.symm⟩
        rw [hρ_s_ne (q_t j hlt) hne_pre hne_b, hqt_eq]; rfl
      · by_cases hcond_lt : (finRotate k j).1 < t
        · simp only [hlt, hcond, hcond_lt, and_self, ↓reduceDIte]
          have heq := hj₀_eq j hj hlt; subst heq
          rw [hρ_qnew_eq, hα_aj₀]
          have hnb : ∀ i : Fin k, i.1 < t → b (finRotate k j₀) ≠ b (finRotate k i) :=
            fun i hi h ↦ hprev_ne_b i hi h.symm
          rw [hρd_t (b (finRotate k j₀)) hnb]
          have hex : ∃ i : Fin k, i.1 < t ∧ M.ρ (b (finRotate k j₀)) = a i :=
            ⟨finRotate k j₀, hcond_lt, hcond.1⟩
          simp only [hex, ↓reduceDIte]
          have hch : Classical.choose hex = finRotate k j₀ :=
            ha_inj ((Classical.choose_spec hex).2.symm.trans hcond.1)
          simp only [hch]
        · have heq := hj₀_eq j hj hlt; subst heq
          exact (finRotate_ne_self hk j₀ (hj₀_eq (finRotate k j₀) hcond.2 hcond_lt)).elim
      · simp only [hlt, hcond, ↓reduceDIte]
        have heq := hj₀_eq j hj hlt; subst heq
        rw [hρ_qnew_eq, hα_aj₀]
        have hnb : ∀ i : Fin k, i.1 < t → b (finRotate k j₀) ≠ b (finRotate k i) :=
          fun i hi h ↦ hprev_ne_b i hi h.symm
        rw [hρd_t (b (finRotate k j₀)) hnb]
        have hnex : ¬ ∃ i : Fin k, i.1 < t ∧ M.ρ (b (finRotate k j₀)) = a i := by
          rintro ⟨i, hi, heq'⟩
          have hi_eq : i = finRotate k j₀ := hC (by
            rw [← hvtx_a i, ← heq', M.vtx_rot, hvtx_b])
          exact hcond ⟨hi_eq ▸ heq', by rw [← hi_eq]; exact Nat.lt_succ_of_lt hi⟩
        simp only [hnex, ↓reduceDIte]; rfl
    · intro d hd
      have hd_prev : ∀ j : Fin k, j.1 < t → d ≠ b (finRotate k j) :=
        fun j hj ↦ hd j (Nat.lt_succ_of_lt hj)
      have hd_j₀ : d ≠ b (finRotate k j₀) := hd j₀ (Nat.lt_succ_self t)
      have hne_b : ι_t d ≠ M_t.α (ι_t (a j₀)) := fun h ↦
        hd_j₀ (ι_t.injective (h.trans hα_aj₀))
      by_cases h_is_aj₀ : M.ρ d = a j₀
      · have h_nex_prev : ¬ ∃ j : Fin k, j.1 < t ∧ M.ρ d = a j := by
          rintro ⟨j, hj, heq⟩
          have := congrArg Fin.val (ha_inj (h_is_aj₀.symm.trans heq))
          omega
        have hρt_eq : M_t.ρ (ι_t d) = ι_t (a j₀) := by
          rw [hρd_t d hd_prev]
          simp only [h_nex_prev, ↓reduceDIte]
          rw [h_is_aj₀]
        have hpre : ι_t d = M_t.ρ⁻¹ (ι_t (a j₀)) := by
          apply M_t.ρ.injective
          rw [hρt_eq, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
        have hex' : ∃ j : Fin k, j.1 < t + 1 ∧ M.ρ d = a j :=
          ⟨j₀, Nat.lt_succ_self t, h_is_aj₀⟩
        rw [hι'_eq, hpre, hρ_pre_eq]
        simp only [hex', ↓reduceDIte]
        have hch : Classical.choose hex' = j₀ :=
          ha_inj ((Classical.choose_spec hex').2.symm.trans h_is_aj₀)
        have hnot_lt : ¬ (Classical.choose hex').1 < t := by rw [hch]; exact Nat.lt_irrefl t
        simp only [p', hnot_lt, ↓reduceDIte]
      · have hne_pre : ι_t d ≠ M_t.ρ⁻¹ (ι_t (a j₀)) := fun h ↦ by
          have h1 : M_t.ρ (ι_t d) = ι_t (a j₀) := by
            rw [h, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
          rw [hρd_t d hd_prev] at h1
          split_ifs at h1 with hex
          · exact (hpq_out _ (Classical.choose_spec hex).1).1 ⟨a j₀, h1.symm⟩
          · exact h_is_aj₀ (ι_t.injective h1)
        rw [hι'_eq, hρ_s_ne (ι_t d) hne_pre hne_b, hρd_t d hd_prev]
        by_cases hex : ∃ j : Fin k, j.1 < t ∧ M.ρ d = a j
        · have hex' : ∃ j : Fin k, j.1 < t + 1 ∧ M.ρ d = a j := by
            obtain ⟨j, hj, heq⟩ := hex
            exact ⟨j, Nat.lt_succ_of_lt hj, heq⟩
          simp only [hex, hex', ↓reduceDIte]
          have hch : Classical.choose hex' = Classical.choose hex :=
            ha_inj ((Classical.choose_spec hex').2.symm.trans (Classical.choose_spec hex).2)
          have hlt' : (Classical.choose hex).1 < t := (Classical.choose_spec hex).1
          dsimp only [p']
          simp only [hch, hlt', ↓reduceDIte]
        · have hnex' : ¬ ∃ j : Fin k, j.1 < t + 1 ∧ M.ρ d = a j := by
            rintro ⟨j, hj, heq⟩
            by_cases hlt : j.1 < t
            · exact hex ⟨j, hlt, heq⟩
            · exact h_is_aj₀ (heq.trans (congrArg a (hj₀_eq j hj hlt)))
          simp only [hex, hnex', ↓reduceDIte]; rfl
    · intro j hj
      dsimp only [p']
      split_ifs with hlt
      · have hp_ne_b : p_t j hlt ≠ M_t.α (ι_t (a j₀)) := fun h ↦
          (hpq_out j hlt).1 ⟨b (finRotate k j₀), hα_aj₀.symm.trans h.symm⟩
        have hb_ne_b : ι_t (b (finRotate k j)) ≠ M_t.α (ι_t (a j₀)) := fun h ↦
          hprev_ne_b j hlt (ι_t.injective (h.trans hα_aj₀))
        have h1 : tr_s (p_t j hlt) = ι_s (p_t j hlt) := by
          rw [htrs_def]; simp only [hp_ne_b, ↓reduceIte]
        have h2 : tr_s (ι_t (b (finRotate k j))) = ι_s (ι_t (b (finRotate k j))) := by
          rw [htrs_def]; simp only [hb_ne_b, ↓reduceIte]
        constructor
        · rw [← h1, hftr_s, (hfdig_t j hlt).1, h2]; rfl
        · rw [hι'_eq, ← h2, hftr_s, (hfdig_t j hlt).2, h1]
      · have heq := hj₀_eq j hj hlt; subst heq
        rw [hι'_eq, ← hα_aj₀]
        exact ⟨hfp_new, hfb_new⟩
    · intro d; change M'.vtx (tr_s (tr_t d)) = M.vtx d; rw [hvtr_s, hvtr_t]
    · intro d; change M'.facePerm (tr_s (tr_t d)) = tr_s (tr_t (M.facePerm d))
      rw [hftr_s, hftr_t]
    · intro d j hj
      dsimp only [p']
      split_ifs with hlt
      · have hp_ne_b : p_t j hlt ≠ M_t.α (ι_t (a j₀)) := fun h ↦
          (hpq_out j hlt).1 ⟨b (finRotate k j₀), hα_aj₀.symm.trans h.symm⟩
        have hb_ne_b : ι_t (b (finRotate k j)) ≠ M_t.α (ι_t (a j₀)) := fun h ↦
          hprev_ne_b j hlt (ι_t.injective (h.trans hα_aj₀))
        have h1 : tr_s (p_t j hlt) = ι_s (p_t j hlt) := by
          rw [htrs_def]; simp only [hp_ne_b, ↓reduceIte]
        have h2 : tr_s (ι_t (b (finRotate k j))) = ι_s (ι_t (b (finRotate k j))) := by
          rw [htrs_def]; simp only [hb_ne_b, ↓reduceIte]
        refine ⟨fun heq ↦ (htr_av_t d j hlt).1 (tr_s.injective (heq.trans h1.symm)),
          fun heq ↦ (htr_av_t d j hlt).2 (tr_s.injective (heq.trans h2.symm))⟩
      · have heq := hj₀_eq j hj hlt; subst heq
        rw [hι'_eq, ← hα_aj₀]
        exact htrs_av (tr_t d)
    · intro j hj
      change tr_s (tr_t (b (finRotate k j))) = q' j hj
      dsimp only [q']
      split_ifs with hlt
      · rw [htr_b_t j hlt, htrs_def]
        have hne : q_t j hlt ≠ M_t.α (ι_t (a j₀)) := fun h ↦
          (hpq_out j hlt).2 ⟨b (finRotate k j₀), hα_aj₀.symm.trans h.symm⟩
        simp only [hne, ↓reduceIte]
      · have heq := hj₀_eq j hj hlt; subst heq
        rw [htr_ne_t (b (finRotate k j₀)) (fun j' hj' ↦ (hprev_ne_b j' hj').symm),
          htrs_def, hα_aj₀]
        simp only [↓reduceIte]
    · intro d hd
      change tr_s (tr_t d) = ι_s (ι_t d)
      rw [htr_ne_t d (fun j hj ↦ hd j (Nat.lt_succ_of_lt hj)), htrs_def, hα_aj₀]
      have hne : ι_t d ≠ ι_t (b (finRotate k j₀)) := fun h ↦
        hd j₀ (by omega) (ι_t.injective h)
      simp only [hne, ↓reduceIte]


end Q4CMap

end SimpleGraph

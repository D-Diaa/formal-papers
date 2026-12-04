module

public import PaperLib.GroupTheory.Order.Spectrum
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-!
# Automorphism Group and Prime Spectrum of Alternating Groups ($n \ge 7$)

For a finite type $\alpha$, conjugation in $\mathrm{Sym}(\alpha)$ preserves $A_\alpha$ and
induces a group homomorphism
`alternatingGroup.conjPermHom : Equiv.Perm α →* MulAut (alternatingGroup α)`.
This module establishes:

1. **Injectivity and isomorphism for $A_n$**: `alternatingGroup.conjPermHom` is injective when
   `4 ≤ Nat.card α` (`alternatingGroup.conjPermHom_injective`) and an isomorphism
   `alternatingGroup.mulAutEquivPerm` for `Fin n` with `7 ≤ n`.
2. **Prime spectra of $A_n$, $S_n$, and $\mathrm{Aut}(A_n)$**:
   `alternatingGroup.primeSpectrum_eq_primeSpectrum_perm` for `4 ≤ n` and
   `alternatingGroup.primeSpectrum_eq_primeSpectrum_mulAut` for `7 ≤ n`.

## Main declarations

- `alternatingGroup.conjPermHom`
- `alternatingGroup.conjPermHom_injective`
- `alternatingGroup.mulAutEquivPerm`
- `alternatingGroup.primeSpectrum_eq_primeSpectrum_perm`
- `alternatingGroup.primeSpectrum_eq_primeSpectrum_mulAut`
-/

@[expose] public section

namespace alternatingGroup

section ConjPermHom

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Conjugation by permutations in `Equiv.Perm α` acts on `alternatingGroup α` by group
automorphisms. -/
def conjPermHom : Equiv.Perm α →* MulAut (alternatingGroup α) :=
  MulAut.conjNormal

@[simp]
theorem conjPermHom_apply (σ : Equiv.Perm α) (x : alternatingGroup α) :
    ((conjPermHom σ x : alternatingGroup α) : Equiv.Perm α) = σ * (x : Equiv.Perm α) * σ⁻¹ :=
  rfl

/-- For `4 ≤ Nat.card α`, the conjugation action `alternatingGroup.conjPermHom` is injective. -/
theorem conjPermHom_injective (h4 : 4 ≤ Nat.card α) :
    Function.Injective (conjPermHom (α := α)) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  by_contra hne
  have hsupp : σ.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Equiv.Perm.support_eq_empty_iff] at hempty
    exact hne hempty
  obtain ⟨a, ha⟩ := hsupp
  have hba : σ a ≠ a := Equiv.Perm.mem_support.mp ha
  have hcard : 4 ≤ Fintype.card α := Nat.card_eq_fintype_card (α := α) ▸ h4
  have hrest : (({a, σ a} : Finset α)ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl]
    have hle : ({a, σ a} : Finset α).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨c, hc⟩ := hrest
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  have hca : c ≠ a := hc.1
  have hcb : c ≠ σ a := hc.2
  have h3_exists : ∃ d : α, d ≠ a ∧ d ≠ σ a ∧ d ≠ c := by
    have hrest2 : (({a, σ a, c} : Finset α)ᶜ).Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl]
      have hle : ({a, σ a, c} : Finset α).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
      omega
    obtain ⟨d, hd⟩ := hrest2
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    exact ⟨d, hd.1, hd.2.1, hd.2.2⟩
  obtain ⟨d, hda, hdb, hdc⟩ := h3_exists
  let gPerm : Equiv.Perm α := Equiv.swap a c * Equiv.swap a d
  have hg3 : gPerm.IsThreeCycle :=
    Equiv.Perm.isThreeCycle_swap_mul_swap_same hca.symm hda.symm hdc.symm
  let g : alternatingGroup α := ⟨gPerm, hg3.mem_alternatingGroup⟩
  have hfix := congrArg (fun φ : MulAut (alternatingGroup α) ↦ (φ g : Equiv.Perm α)) hσ
  simp only [conjPermHom_apply, MulAut.one_apply] at hfix
  have hcomm : σ * gPerm = gPerm * σ := by
    calc σ * gPerm = (σ * gPerm * σ⁻¹) * σ := by group
      _ = gPerm * σ := by rw [hfix]
  have h1 : σ (gPerm a) = gPerm (σ a) := by
    have := Equiv.Perm.ext_iff.mp hcomm a
    simpa [Equiv.Perm.mul_apply] using this
  have hga : gPerm a = d := by
    simp [gPerm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hda hdc]
  have hgsb : gPerm (σ a) = σ a := by
    simp [gPerm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hba hdb.symm,
      Equiv.swap_apply_of_ne_of_ne hba hcb.symm]
  rw [hga, hgsb] at h1
  exact hda (σ.injective h1)

end ConjPermHom

section MulAutFin

/-- Factorial inequality: for `7 ≤ n` and `2 ≤ k` with `3 * k ≤ n`,
`2 * (n - 3 * k)! * 3 ^ k * k! < 3 * (n - 3)!`. -/
private lemma two_mul_centralizer_lt_three_cycle {n k : ℕ} (hn : 7 ≤ n) (hk : 2 ≤ k)
    (h3k : 3 * k ≤ n) :
    2 * (Nat.factorial (n - 3 * k) * 3 ^ k * Nat.factorial k) < 3 * Nat.factorial (n - 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h3k
  induction k, hk using Nat.le_induction generalizing m with
  | base =>
    have hm1 : 1 ≤ m := by omega
    have hfac : Nat.factorial (3 * 2 + m - 3) = (m + 3) * (m + 2) * (m + 1) * Nat.factorial m := by
      have h1 : 3 * 2 + m - 3 = m + 3 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hsub : 3 * 2 + m - 3 * 2 = m := by omega
    rw [hsub, hfac]
    have hpos : 0 < Nat.factorial m := Nat.factorial_pos m
    have h24 : 24 ≤ (m + 3) * (m + 2) * (m + 1) := by
      have ha : 4 ≤ m + 3 := by omega
      have hb : 3 ≤ m + 2 := by omega
      have hc : 2 ≤ m + 1 := by omega
      calc 24 = 4 * 3 * 2 := by decide
        _ ≤ (m + 3) * (m + 2) * (m + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    have : 2 * (Nat.factorial m * 3 ^ 2 * Nat.factorial 2) = 36 * Nat.factorial m := by
      rw [show Nat.factorial 2 = 2 by decide]; ring
    rw [this]
    nlinarith
  | succ k hk ih =>
    have hsub : 3 * (k + 1) + m - 3 * (k + 1) = m := by omega
    have hfac : Nat.factorial (3 * (k + 1) + m - 3) =
        (3 * k + m) * (3 * k + m - 1) * (3 * k + m - 2) * Nat.factorial (3 * k + m - 3) := by
      have h1 : 3 * (k + 1) + m - 3 = (3 * k + m - 3) + 3 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      have ha : 3 * k + m - 3 + 2 + 1 = 3 * k + m := by omega
      have hb : 3 * k + m - 3 + 1 + 1 = 3 * k + m - 1 := by omega
      have hc : 3 * k + m - 3 + 1 = 3 * k + m - 2 := by omega
      rw [ha, hb, hc]; ring
    by_cases hm0 : m = 0 ∧ k = 2
    · obtain ⟨rfl, rfl⟩ := hm0; decide
    · have hn' : 7 ≤ 3 * k + m := by omega
      have hih := ih (m := m) hn' (Nat.le_add_right (3 * k) m)
      have hsub' : 3 * k + m - 3 * k = m := by omega
      rw [hsub'] at hih
      rw [hsub, hfac]
      have hstep : 3 * (k + 1) ≤ (3 * k + m) * (3 * k + m - 1) * (3 * k + m - 2) := by
        have h1 : 4 ≤ 3 * k + m - 2 := by omega
        have h2 : 5 ≤ 3 * k + m - 1 := by omega
        have h3 : 3 * k ≤ 3 * k + m := by omega
        have hmul1 : 20 ≤ (3 * k + m - 1) * (3 * k + m - 2) := by
          calc 20 = 5 * 4 := by decide
            _ ≤ (3 * k + m - 1) * (3 * k + m - 2) := Nat.mul_le_mul h2 h1
        calc 3 * (k + 1) ≤ (3 * k + m) * 20 := by omega
          _ ≤ (3 * k + m) * ((3 * k + m - 1) * (3 * k + m - 2)) := Nat.mul_le_mul_left _ hmul1
          _ = (3 * k + m) * (3 * k + m - 1) * (3 * k + m - 2) := by ring
      calc 2 * (Nat.factorial m * 3 ^ (k + 1) * Nat.factorial (k + 1))
          = (3 * (k + 1)) * (2 * (Nat.factorial m * 3 ^ k * Nat.factorial k)) := by
            rw [pow_succ, Nat.factorial_succ]; ring
        _ < (3 * (k + 1)) * (3 * Nat.factorial (3 * k + m - 3)) :=
            Nat.mul_lt_mul_of_pos_left hih (by positivity)
        _ ≤ ((3 * k + m) * (3 * k + m - 1) * (3 * k + m - 2)) *
              (3 * Nat.factorial (3 * k + m - 3)) :=
            Nat.mul_le_mul_right _ hstep
        _ = 3 * ((3 * k + m) * (3 * k + m - 1) * (3 * k + m - 2) *
              Nat.factorial (3 * k + m - 3)) := by ring

/-- Centralizer size in `alternatingGroup α` is bounded below by half the centralizer size in
`Equiv.Perm α`, and bounded above by it. -/
private lemma natCard_centralizer_alternating_bounds {α : Type*} [Fintype α] [DecidableEq α]
    (g : alternatingGroup α) :
    Nat.card (Subgroup.centralizer ({(g : Equiv.Perm α)} : Set (Equiv.Perm α))) ≤
      2 * Nat.card (Subgroup.centralizer ({g} : Set (alternatingGroup α))) ∧
    Nat.card (Subgroup.centralizer ({g} : Set (alternatingGroup α))) ≤
      Nat.card (Subgroup.centralizer ({(g : Equiv.Perm α)} : Set (Equiv.Perm α))) := by
  let C := Subgroup.centralizer ({(g : Equiv.Perm α)} : Set (Equiv.Perm α))
  let CA := Subgroup.centralizer ({g} : Set (alternatingGroup α))
  have hCA_eq : Nat.card CA = Nat.card ↥(C ⊓ alternatingGroup α) := by
    refine Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x.1, ?_, x.2⟩
        invFun := fun ⟨y, hyC, hyA⟩ ↦ ⟨⟨y, hyA⟩, ?_⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    · change (x : Equiv.Perm α) ∈ Subgroup.centralizer ({(g : Equiv.Perm α)} : Set (Equiv.Perm α))
      rw [Subgroup.mem_centralizer_iff]
      intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
      exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hx g rfl)
    · change (⟨y, hyA⟩ : alternatingGroup α) ∈ Subgroup.centralizer ({g} : Set (alternatingGroup α))
      rw [Subgroup.mem_centralizer_iff]
      intro z hz; rw [Set.mem_singleton_iff] at hz; rw [hz]
      exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hyC g.1 rfl)
  rw [hCA_eq]
  refine ⟨?_, Subgroup.card_le_of_le inf_le_left⟩
  let K : Subgroup C := (alternatingGroup α).subgroupOf C
  have hcard_K : Nat.card K = Nat.card ↥(C ⊓ alternatingGroup α) := by
    refine Nat.card_congr
      { toFun := fun ⟨⟨x, hxC⟩, hxA⟩ ↦ ⟨x, hxC, hxA⟩
        invFun := fun ⟨x, hxC, hxA⟩ ↦ ⟨⟨x, hxC⟩, hxA⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hmul := K.card_mul_index
  have hidx : K.index ≤ 2 := by
    let φ : C →* ℤˣ := Equiv.Perm.sign.comp C.subtype
    have hker : φ.ker = K := by
      ext ⟨x, hx⟩
      simp only [φ, K, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
        Subgroup.mem_subgroupOf, Equiv.Perm.mem_alternatingGroup]
    have hcard_Q : Nat.card (C ⧸ K) ≤ Nat.card ℤˣ := by
      rw [← hker]
      exact Nat.card_le_card_of_injective _ (QuotientGroup.kerLift_injective φ)
    rw [Subgroup.index_eq_card]
    exact hcard_Q.trans_eq (by rw [Nat.card_eq_fintype_card]; decide)
  rw [← hcard_K, ← hmul, mul_comm 2]
  exact Nat.mul_le_mul_left _ hidx

/-- Every automorphism of `alternatingGroup (Fin n)` ($n \ge 7$) maps $3$-cycles to $3$-cycles. -/
private lemma isThreeCycle_map_of_aut {n : ℕ} (hn : 7 ≤ n)
    (φ : MulAut (alternatingGroup (Fin n))) (g : alternatingGroup (Fin n))
    (hg3 : (g : Equiv.Perm (Fin n)).IsThreeCycle) :
    ((φ g : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)).IsThreeCycle := by
  let x : Equiv.Perm (Fin n) := (φ g : alternatingGroup (Fin n))
  have hx_ord : orderOf x = 3 := by
    have h1 : orderOf (φ g) = orderOf g := MulEquiv.orderOf_eq φ g
    have h2 : orderOf g = 3 := by rw [← Subgroup.orderOf_coe g]; exact hg3.orderOf
    change orderOf ((φ g : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) = 3
    rw [Subgroup.orderOf_coe (φ g)]
    exact h1.trans h2
  have hc_mem : ∀ c ∈ x.cycleType, c = 3 := fun c hc ↦ by
    have hdvd : c ∣ orderOf x := Equiv.Perm.dvd_of_mem_cycleType hc
    rw [hx_ord] at hdvd
    have hc2 : 2 ≤ c := Equiv.Perm.two_le_of_mem_cycleType hc
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with rfl | rfl
    · omega
    · rfl
  let k : ℕ := Multiset.card x.cycleType
  have hk_eq : x.cycleType = Multiset.replicate k 3 :=
    Multiset.eq_replicate_card.mpr hc_mem
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    rw [hk0', Multiset.replicate_zero] at hk_eq
    have hx1 : x = 1 := Equiv.Perm.cycleType_eq_zero.mp hk_eq
    rw [hx1, orderOf_one] at hx_ord; omega
  have h3k_le : 3 * k ≤ n := by
    have hsum : x.cycleType.sum = 3 * k := by
      rw [hk_eq, Multiset.sum_replicate, smul_eq_mul, mul_comm]
    rw [← hsum, Equiv.Perm.sum_cycleType]
    exact (Finset.card_le_univ x.support).trans_eq (Fintype.card_fin n)
  by_cases hk1 : k = 1
  · unfold Equiv.Perm.IsThreeCycle
    rw [hk_eq, hk1]; rfl
  · exfalso
    have hk2 : 2 ≤ k := by omega
    have hcent_eq : Nat.card (Subgroup.centralizer ({φ g} : Set (alternatingGroup (Fin n)))) =
        Nat.card (Subgroup.centralizer ({g} : Set (alternatingGroup (Fin n)))) := by
      refine Nat.card_congr
        { toFun := fun ⟨y, hy⟩ ↦ ⟨φ.symm y, ?_⟩
          invFun := fun ⟨y, hy⟩ ↦ ⟨φ y, ?_⟩
          left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (φ.apply_symm_apply y)
          right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (φ.symm_apply_apply y) }
      · rw [Subgroup.mem_centralizer_iff] at hy ⊢
        intro z hz; rw [Set.mem_singleton_iff] at hz; rw [hz]
        have hcomm := congrArg φ.symm (hy (φ g) (Set.mem_singleton_iff.mpr rfl))
        simpa [map_mul] using hcomm
      · rw [Subgroup.mem_centralizer_iff] at hy ⊢
        intro z hz; rw [Set.mem_singleton_iff] at hz; rw [hz]
        have hcomm := congrArg φ (hy g (Set.mem_singleton_iff.mpr rfl))
        simpa [map_mul] using hcomm
    have hC_g : Nat.card (Subgroup.centralizer
        ({(g : Equiv.Perm (Fin n))} : Set (Equiv.Perm (Fin n)))) =
        3 * Nat.factorial (n - 3) := by
      rw [Equiv.Perm.nat_card_centralizer, Fintype.card_fin, hg3.cycleType]
      simp [mul_comm]
    have hC_x : Nat.card (Subgroup.centralizer ({x} : Set (Equiv.Perm (Fin n)))) =
        Nat.factorial (n - 3 * k) * 3 ^ k * Nat.factorial k := by
      rw [Equiv.Perm.nat_card_centralizer, Fintype.card_fin, hk_eq]
      have htoFinset : (Multiset.replicate k 3).toFinset = {3} := by
        ext c; simp [Nat.ne_of_gt hk_pos]
      rw [Multiset.sum_replicate, Multiset.prod_replicate, htoFinset, Finset.prod_singleton,
        Multiset.count_replicate_self, smul_eq_mul, mul_comm k 3]
    have hlow := (natCard_centralizer_alternating_bounds g).1
    have hhigh := (natCard_centralizer_alternating_bounds (φ g)).2
    have hlt := two_mul_centralizer_lt_three_cycle hn hk2 h3k_le
    rw [hC_g] at hlow
    rw [hC_x] at hhigh
    rw [hcent_eq] at hhigh
    omega

/-- Two $3$-cycles with the same support are equal or mutual inverses. -/
private lemma eq_or_eq_inv_of_support_eq {α : Type*} [Fintype α] [DecidableEq α]
    {c₁ c₂ : Equiv.Perm α} (h₁ : c₁.IsThreeCycle) (h₂ : c₂.IsThreeCycle)
    (hsupp : c₁.support = c₂.support) : c₂ = c₁ ∨ c₂ = c₁⁻¹ := by
  obtain ⟨a, ha⟩ := h₁.isCycle.nonempty_support
  have ha2 : a ∈ c₂.support := hsupp ▸ ha
  have hsupp1 := h₁.support_eq_iff_mem_support.mpr ha
  have hnodup1 := h₁.nodup_iff_mem_support.mpr ha
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup1
  have h1_ne : c₁ a ≠ a := Ne.symm hnodup1.1.1
  have h2_ne : c₁ (c₁ a) ≠ a := Ne.symm hnodup1.1.2
  have h12_ne : c₁ a ≠ c₁ (c₁ a) := hnodup1.2.1
  have hc2_a_mem : c₂ a ∈ c₁.support := hsupp ▸ Equiv.Perm.apply_mem_support.mpr ha2
  have hc2_a_ne : c₂ a ≠ a := Equiv.Perm.mem_support.mp ha2
  have hnodup2 := h₂.nodup_iff_mem_support.mpr ha2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup2
  have h2_ne_a : c₂ (c₂ a) ≠ a := Ne.symm hnodup2.1.2
  have h2_ne_c2a : c₂ (c₂ a) ≠ c₂ a := Ne.symm hnodup2.2.1
  have h3 : c₂ (c₂ a) ∈ c₁.support :=
    hsupp ▸ Equiv.Perm.apply_mem_support.mpr (Equiv.Perm.apply_mem_support.mpr ha2)
  rw [hsupp1, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hc2_a_mem h3
  rcases hc2_a_mem with h | h | h
  · exact absurd h hc2_a_ne
  · left
    have hc2_2 : c₂ (c₂ a) = c₁ (c₁ a) := by
      rcases h3 with h' | h' | h'
      · exact absurd h' h2_ne_a
      · exact absurd (h'.trans h.symm) h2_ne_c2a
      · exact h'
    have heq1 := h₁.eq_swap_mul_swap_iff_mem_support.mpr ha
    have heq2 := h₂.eq_swap_mul_swap_iff_mem_support.mpr ha2
    rw [heq2, heq1, hc2_2, h]
  · right
    have hinv : c₁⁻¹.IsThreeCycle := h₁.inv
    have hc2_2 : c₂ (c₂ a) = c₁ a := by
      rcases h3 with h' | h' | h'
      · exact absurd h' h2_ne_a
      · exact h'
      · exact absurd (h'.trans h.symm) h2_ne_c2a
    have hpow3 : c₁ ^ 3 = 1 := by rw [← h₁.orderOf, pow_orderOf_eq_one]
    have hinv_a : c₁⁻¹ a = c₁ (c₁ a) := by
      have : c₁ * (c₁ * c₁) = 1 := by simpa [pow_succ, mul_assoc] using hpow3
      have h' : c₁⁻¹ = c₁ * c₁ := inv_eq_of_mul_eq_one_right this
      rw [h']; rfl
    have hinv_2 : c₁⁻¹ (c₁⁻¹ a) = c₁ a := by
      rw [hinv_a]; exact Equiv.symm_apply_apply c₁ (c₁ a)
    have ha_inv : a ∈ c₁⁻¹.support := by simpa using ha
    have heq1 := hinv.eq_swap_mul_swap_iff_mem_support.mpr ha_inv
    have heq2 := h₂.eq_swap_mul_swap_iff_mem_support.mpr ha2
    rw [heq2, heq1, hc2_2, h, hinv_2, hinv_a]

/-- The support of `swap a b * swap a c` for distinct `a, b, c` is `{a, b, c}`. -/
private lemma support_swap_mul_swap_same {α : Type*} [Fintype α] [DecidableEq α]
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Equiv.swap a b * Equiv.swap a c).support = {a, b, c} := by
  have h3 : (Equiv.swap a b * Equiv.swap a c).IsThreeCycle :=
    Equiv.Perm.isThreeCycle_swap_mul_swap_same hab hac hbc
  have h1 : (Equiv.swap a b * Equiv.swap a c) a = c := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  have h2 : (Equiv.swap a b * Equiv.swap a c) c = b := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
  have ha : a ∈ (Equiv.swap a b * Equiv.swap a c).support := by
    rw [Equiv.Perm.mem_support, h1]; exact hac.symm
  rw [h3.support_eq_iff_mem_support.mpr ha, h1, h2]
  ext z; simp [or_comm]

/-- Two $3$-cycles have supports intersecting in exactly $2$ elements if and only if either
`c₁ * c₂` or `c₁ * c₂⁻¹` has order $2$. -/
private lemma card_inter_support_eq_two_iff {α : Type*} [Fintype α] [DecidableEq α]
    {c₁ c₂ : Equiv.Perm α} (h₁ : c₁.IsThreeCycle) (h₂ : c₂.IsThreeCycle) :
    (c₁.support ∩ c₂.support).card = 2 ↔ orderOf (c₁ * c₂) = 2 ∨ orderOf (c₁ * c₂⁻¹) = 2 := by
  have hle3 : (c₁.support ∩ c₂.support).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq h₁.card_support
  constructor
  · intro hcard2
    obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp hcard2
    have ha1 : a ∈ c₁.support := (Finset.mem_inter.mp (hab_eq ▸ Finset.mem_insert_self a {b})).1
    have ha2 : a ∈ c₂.support := (Finset.mem_inter.mp (hab_eq ▸ Finset.mem_insert_self a {b})).2
    have hb1 : b ∈ c₁.support := (Finset.mem_inter.mp (hab_eq ▸
      Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
    have hb2 : b ∈ c₂.support := (Finset.mem_inter.mp (hab_eq ▸
      Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
    have hex1 : ∃ x ∈ c₁.support, x ≠ a ∧ x ≠ b := by
      have hpos : 0 < (c₁.support \ {a, b}).card := by
        rw [Finset.card_sdiff, h₁.card_support]
        have hsub : {a, b} ∩ c₁.support = {a, b} := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            and_iff_left_iff_imp]
          rintro (rfl | rfl) <;> assumption
        rw [hsub, Finset.card_pair hab]; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact ⟨x, hx.1, hx.2.1, hx.2.2⟩
    have hex2 : ∃ y ∈ c₂.support, y ≠ a ∧ y ≠ b := by
      have hpos : 0 < (c₂.support \ {a, b}).card := by
        rw [Finset.card_sdiff, h₂.card_support]
        have hsub : {a, b} ∩ c₂.support = {a, b} := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            and_iff_left_iff_imp]
          rintro (rfl | rfl) <;> assumption
        rw [hsub, Finset.card_pair hab]; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      exact ⟨y, hy.1, hy.2.1, hy.2.2⟩
    obtain ⟨x, hx1, hxa, hxb⟩ := hex1
    obtain ⟨y, hy2, hya, hyb⟩ := hex2
    have hxy : x ≠ y := fun h ↦ by
      have hmem : x ∈ c₁.support ∩ c₂.support := Finset.mem_inter.mpr ⟨hx1, h ▸ hy2⟩
      rw [hab_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> contradiction
    have hsupp1 : c₁.support = {a, b, x} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · rw [h₁.card_support, Finset.card_insert_of_notMem (by simp [hab, hxa.symm]),
          Finset.card_pair hxb.symm]
    have hsupp2 : c₂.support = {a, b, y} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · rw [h₂.card_support, Finset.card_insert_of_notMem (by simp [hab, hya.symm]),
          Finset.card_pair hyb.symm]
    let d₁ : Equiv.Perm α := Equiv.swap a b * Equiv.swap a x
    let d₂ : Equiv.Perm α := Equiv.swap a b * Equiv.swap a y
    have hd₁ : d₁.IsThreeCycle := Equiv.Perm.isThreeCycle_swap_mul_swap_same hab hxa.symm hxb.symm
    have hd₂ : d₂.IsThreeCycle := Equiv.Perm.isThreeCycle_swap_mul_swap_same hab hya.symm hyb.symm
    have hd₁_supp : d₁.support = {a, b, x} := support_swap_mul_swap_same hab hxa.symm hxb.symm
    have hd₂_supp : d₂.support = {a, b, y} := support_swap_mul_swap_same hab hya.symm hyb.symm
    have hprod_eq : d₁ * d₂ = Equiv.swap a y * Equiv.swap b x := by
      ext z
      simp only [d₁, d₂, Equiv.Perm.mul_apply]
      by_cases hza : z = a
      · subst hza
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hya hyb,
          Equiv.swap_apply_of_ne_of_ne hya hxy.symm, Equiv.swap_apply_of_ne_of_ne hya hyb,
          Equiv.swap_apply_of_ne_of_ne hab hxa.symm, Equiv.swap_apply_left]
      · by_cases hzb : z = b
        · subst hzb
          rw [Equiv.swap_apply_of_ne_of_ne hab.symm hyb.symm, Equiv.swap_apply_right,
            Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxa hxb,
            Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxa hxy]
        · by_cases hzx : z = x
          · subst hzx
            rw [Equiv.swap_apply_of_ne_of_ne hxa hxy, Equiv.swap_apply_of_ne_of_ne hxa hxb,
              Equiv.swap_apply_right, Equiv.swap_apply_left, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hab.symm hyb.symm]
          · by_cases hzy : z = y
            · subst hzy
              rw [Equiv.swap_apply_right, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne hab.symm hxb.symm, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne hyb hxy.symm, Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne hza hzy, Equiv.swap_apply_of_ne_of_ne hza hzb,
                Equiv.swap_apply_of_ne_of_ne hza hzx, Equiv.swap_apply_of_ne_of_ne hza hzb,
                Equiv.swap_apply_of_ne_of_ne hzb hzx, Equiv.swap_apply_of_ne_of_ne hza hzy]
    have hord_d1_d2 : orderOf (d₁ * d₂) = 2 := by
      rw [hprod_eq]
      have hdisj : Equiv.Perm.Disjoint (Equiv.swap a y) (Equiv.swap b x) := by
        rw [Equiv.Perm.disjoint_iff_disjoint_support, Equiv.Perm.support_swap hya.symm,
          Equiv.Perm.support_swap hxb.symm, Finset.disjoint_left]
        intro z hz1 hz2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
        · exact hab h
        · exact hxa h.symm
        · exact hyb h
        · exact hxy h.symm
      refine orderOf_eq_prime_iff.mpr ⟨?_, fun h1 ↦ ?_⟩
      · rw [hdisj.commute.mul_pow, sq, sq, Equiv.swap_mul_self, Equiv.swap_mul_self, mul_one]
      · have hval := Equiv.Perm.ext_iff.mp h1 a
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hxa.symm,
          Equiv.swap_apply_left, Equiv.Perm.one_apply] at hval
        exact hya hval
    have hord_inv : orderOf (d₁⁻¹ * d₂⁻¹) = 2 := by
      have : d₁⁻¹ * d₂⁻¹ = (d₂ * d₁)⁻¹ := (mul_inv_rev d₂ d₁).symm
      rw [this, orderOf_inv]
      have hconj : d₂ * d₁ = MulAut.conj d₂ (d₁ * d₂) := by
        rw [MulAut.conj_apply, ← mul_assoc d₂ d₁ d₂, mul_inv_cancel_right]
      rw [hconj, MulEquiv.orderOf_eq]
      exact hord_d1_d2
    rcases eq_or_eq_inv_of_support_eq hd₁ h₁ (hd₁_supp.trans hsupp1.symm) with rfl | rfl <;>
    rcases eq_or_eq_inv_of_support_eq hd₂ h₂ (hd₂_supp.trans hsupp2.symm) with rfl | rfl
    · exact Or.inl hord_d1_d2
    · exact Or.inr (by simpa using hord_d1_d2)
    · exact Or.inr hord_inv
    · exact Or.inl (by simpa using hord_inv)
  · intro hord
    have hne3 : (c₁.support ∩ c₂.support).card ≠ 3 := fun h3 ↦ by
      have hsupp : c₁.support = c₂.support := by
        have hle1 : c₁.support ∩ c₂.support = c₁.support :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h3, h₁.card_support])
        have hle2 : c₁.support ∩ c₂.support = c₂.support :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h3, h₂.card_support])
        exact hle1.symm.trans hle2
      rcases eq_or_eq_inv_of_support_eq h₁ h₂ hsupp with rfl | rfl
      · rcases hord with h | h
        · rw [h₁.isThreeCycle_sq.orderOf] at h; omega
        · rw [mul_inv_cancel, orderOf_one] at h; omega
      · rcases hord with h | h
        · rw [mul_inv_cancel, orderOf_one] at h; omega
        · rw [inv_inv, h₁.isThreeCycle_sq.orderOf] at h; omega
    have hne0 : (c₁.support ∩ c₂.support).card ≠ 0 := fun h0 ↦ by
      have hdisj : Equiv.Perm.Disjoint c₁ c₂ := by
        rw [Equiv.Perm.disjoint_iff_disjoint_support, Finset.disjoint_iff_inter_eq_empty]
        exact Finset.card_eq_zero.mp h0
      have hc1_3 : c₁ ^ 3 = 1 := by rw [← h₁.orderOf, pow_orderOf_eq_one]
      have hc2_3 : c₂ ^ 3 = 1 := by rw [← h₂.orderOf, pow_orderOf_eq_one]
      rcases hord with h | h
      · have h3 : (c₁ * c₂) ^ 3 = 1 := by
          rw [hdisj.commute.mul_pow, hc1_3, hc2_3, one_mul]
        have hdvd := orderOf_dvd_of_pow_eq_one h3
        rw [h] at hdvd; omega
      · have hdisj' : Equiv.Perm.Disjoint c₁ c₂⁻¹ := by
          rw [Equiv.Perm.disjoint_iff_disjoint_support, Equiv.Perm.support_inv,
            Finset.disjoint_iff_inter_eq_empty]
          exact Finset.card_eq_zero.mp h0
        have h3 : (c₁ * c₂⁻¹) ^ 3 = 1 := by
          rw [hdisj'.commute.mul_pow, hc1_3, inv_pow, hc2_3, inv_one, one_mul]
        have hdvd := orderOf_dvd_of_pow_eq_one h3
        rw [h] at hdvd; omega
    have hne1 : (c₁.support ∩ c₂.support).card ≠ 1 := fun h1 ↦ by
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
      have ha1 : a ∈ c₁.support := (Finset.mem_inter.mp (ha_eq ▸ Finset.mem_singleton_self a)).1
      have ha2 : a ∈ c₂.support := (Finset.mem_inter.mp (ha_eq ▸ Finset.mem_singleton_self a)).2
      have hnot2 : ∀ c : Equiv.Perm α, c.IsThreeCycle → c.support = c₂.support →
          orderOf (c₁ * c) ≠ 2 := fun c hc hc_supp hord2 ↦ by
        have hac : a ∈ c.support := hc_supp ▸ ha2
        have hnodup := hc.nodup_iff_mem_support.mpr hac
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true] at hnodup
        have hca_ne : c a ≠ a := Ne.symm hnodup.1.1
        have hc2a_ne : c (c a) ≠ a := Ne.symm hnodup.1.2
        have hca_not1 : c a ∉ c₁.support := fun hmem ↦ by
          have : c a ∈ c₁.support ∩ c₂.support :=
            Finset.mem_inter.mpr ⟨hmem, hc_supp ▸ Equiv.Perm.apply_mem_support.mpr hac⟩
          rw [ha_eq, Finset.mem_singleton] at this
          exact hca_ne this
        have hc2a_not1 : c (c a) ∉ c₁.support := fun hmem ↦ by
          have : c (c a) ∈ c₁.support ∩ c₂.support := Finset.mem_inter.mpr
            ⟨hmem, hc_supp ▸
              Equiv.Perm.apply_mem_support.mpr (Equiv.Perm.apply_mem_support.mpr hac)⟩
          rw [ha_eq, Finset.mem_singleton] at this
          exact hc2a_ne this
        have hsq : (c₁ * c) ^ 2 = 1 := by rw [← hord2, pow_orderOf_eq_one]
        have hval := Equiv.Perm.ext_iff.mp hsq a
        rw [sq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          Equiv.Perm.notMem_support.mp hca_not1, Equiv.Perm.notMem_support.mp hc2a_not1,
          Equiv.Perm.one_apply] at hval
        exact hc2a_ne hval
      rcases hord with h | h
      · exact hnot2 c₂ h₂ rfl h
      · exact hnot2 c₂⁻¹ h₂.inv (Equiv.Perm.support_inv c₂) h
    omega

/-- Any $3$-element subset of $\alpha$ is the support of a $3$-cycle in `alternatingGroup α`. -/
private lemma exists_threeCycle_with_support {α : Type*} [Fintype α] [DecidableEq α]
    {s : Finset α} (hs : s.card = 3) :
    ∃ g : alternatingGroup α, (g : Equiv.Perm α).IsThreeCycle ∧ (g : Equiv.Perm α).support = s := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs
  let σ : Equiv.Perm α := Equiv.swap a b * Equiv.swap a c
  have hσ : σ.IsThreeCycle := Equiv.Perm.isThreeCycle_swap_mul_swap_same hab hac hbc
  exact ⟨⟨σ, hσ.mem_alternatingGroup⟩, hσ, support_swap_mul_swap_same hab hac hbc⟩

/-- For `7 ≤ n`, every automorphism `φ` of `alternatingGroup (Fin n)` induces a permutation
`π : Equiv.Perm (Fin n)` such that `(φ g : Perm (Fin n)).support = g.val.support.map π.toEmbedding`
for every $3$-cycle `g`. -/
private lemma exists_perm_map_support {n : ℕ} (hn : 7 ≤ n)
    (φ : MulAut (alternatingGroup (Fin n))) :
    ∃ π : Equiv.Perm (Fin n), ∀ g : alternatingGroup (Fin n),
      (g : Equiv.Perm (Fin n)).IsThreeCycle →
      ((φ g : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)).support =
        (g : Equiv.Perm (Fin n)).support.map π.toEmbedding := by
  have hF_well : ∀ g₁ g₂ : alternatingGroup (Fin n),
      (g₁ : Equiv.Perm (Fin n)).IsThreeCycle → (g₂ : Equiv.Perm (Fin n)).IsThreeCycle →
      (g₁ : Equiv.Perm (Fin n)).support = (g₂ : Equiv.Perm (Fin n)).support →
      ((φ g₁ : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)).support =
        ((φ g₂ : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)).support := by
    intro g₁ g₂ h₁ h₂ hsupp
    rcases eq_or_eq_inv_of_support_eq h₁ h₂ hsupp with heq | heq
    · have : g₂ = g₁ := Subtype.ext heq; rw [this]
    · have : g₂ = g₁⁻¹ := Subtype.ext heq
      rw [this, map_inv, Subgroup.coe_inv, Equiv.Perm.support_inv]
  let S3 := {s : Finset (Fin n) // s.card = 3}
  let Ffun : S3 → S3 := fun s ↦
    let g := (exists_threeCycle_with_support s.2).choose
    ⟨((φ g : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)).support,
      (isThreeCycle_map_of_aut hn φ g
        (exists_threeCycle_with_support s.2).choose_spec.1).card_support⟩
  have hFfun_eq : ∀ (g : alternatingGroup (Fin n)) (hg : (g : Equiv.Perm (Fin n)).IsThreeCycle),
      (Ffun ⟨(g : Equiv.Perm (Fin n)).support, hg.card_support⟩).1 =
        ((φ g : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)).support := fun g hg ↦
    hF_well _ g (exists_threeCycle_with_support hg.card_support).choose_spec.1 hg
      (exists_threeCycle_with_support hg.card_support).choose_spec.2
  have hF_overlap : ∀ s₁ s₂ : S3,
      ((Ffun s₁).1 ∩ (Ffun s₂).1).card = 2 ↔ (s₁.1 ∩ s₂.1).card = 2 := by
    intro s₁ s₂
    obtain ⟨g₁, hg₁, hs₁⟩ := exists_threeCycle_with_support s₁.2
    obtain ⟨g₂, hg₂, hs₂⟩ := exists_threeCycle_with_support s₂.2
    have heq1 : (Ffun s₁).1 = ((φ g₁ : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)).support := by
      have : s₁ = ⟨(g₁ : Equiv.Perm (Fin n)).support, hg₁.card_support⟩ := Subtype.ext hs₁.symm
      rw [this]; exact hFfun_eq g₁ hg₁
    have heq2 : (Ffun s₂).1 = ((φ g₂ : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)).support := by
      have : s₂ = ⟨(g₂ : Equiv.Perm (Fin n)).support, hg₂.card_support⟩ := Subtype.ext hs₂.symm
      rw [this]; exact hFfun_eq g₂ hg₂
    rw [heq1, heq2, ← hs₁, ← hs₂,
      card_inter_support_eq_two_iff (isThreeCycle_map_of_aut hn φ g₁ hg₁)
        (isThreeCycle_map_of_aut hn φ g₂ hg₂),
      card_inter_support_eq_two_iff hg₁ hg₂]
    have hord1 : orderOf (((φ g₁ : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) *
        ((φ g₂ : alternatingGroup (Fin n)) : Equiv.Perm (Fin n))) =
        orderOf ((g₁ : Equiv.Perm (Fin n)) * (g₂ : Equiv.Perm (Fin n))) := by
      rw [← Subgroup.coe_mul, ← Subgroup.coe_mul, ← map_mul,
        Subgroup.orderOf_coe, Subgroup.orderOf_coe, MulEquiv.orderOf_eq]
    have hord2 : orderOf (((φ g₁ : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) *
        ((φ g₂ : alternatingGroup (Fin n)) : Equiv.Perm (Fin n))⁻¹) =
        orderOf ((g₁ : Equiv.Perm (Fin n)) * (g₂ : Equiv.Perm (Fin n))⁻¹) := by
      rw [← Subgroup.coe_inv, ← Subgroup.coe_inv, ← Subgroup.coe_mul, ← Subgroup.coe_mul,
        ← map_inv, ← map_mul, Subgroup.orderOf_coe, Subgroup.orderOf_coe, MulEquiv.orderOf_eq]
    rw [hord1, hord2]
  have hF_inj : Function.Injective Ffun := fun s₁ s₂ hEq ↦ by
    obtain ⟨g₁, hg₁, hs₁⟩ := exists_threeCycle_with_support s₁.2
    obtain ⟨g₂, hg₂, hs₂⟩ := exists_threeCycle_with_support s₂.2
    have hsupp_φ : ((φ g₁ : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)).support =
        ((φ g₂ : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)).support := by
      have h1 : (Ffun s₁).1 = ((φ g₁ : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)).support := by
        have : s₁ = ⟨(g₁ : Equiv.Perm (Fin n)).support, hg₁.card_support⟩ := Subtype.ext hs₁.symm
        rw [this]; exact hFfun_eq g₁ hg₁
      have h2 : (Ffun s₂).1 = ((φ g₂ : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)).support := by
        have : s₂ = ⟨(g₂ : Equiv.Perm (Fin n)).support, hg₂.card_support⟩ := Subtype.ext hs₂.symm
        rw [this]; exact hFfun_eq g₂ hg₂
      rw [← h1, ← h2, hEq]
    rcases eq_or_eq_inv_of_support_eq (isThreeCycle_map_of_aut hn φ g₁ hg₁)
        (isThreeCycle_map_of_aut hn φ g₂ hg₂) hsupp_φ with h | h
    · have : φ g₂ = φ g₁ := Subtype.ext h
      have : g₂ = g₁ := φ.injective this
      exact Subtype.ext (by rw [← hs₁, ← hs₂, this])
    · have : φ g₂ = φ g₁⁻¹ := Subtype.ext (by simpa [map_inv] using h)
      have : g₂ = g₁⁻¹ := φ.injective this
      exact Subtype.ext (by rw [← hs₁, ← hs₂, this, Subgroup.coe_inv, Equiv.Perm.support_inv])
  let S2 := {p : Finset (Fin n) // p.card = 2}
  let pencil : S2 → Finset S3 := fun p ↦ Finset.univ.filter fun s : S3 ↦ p.1 ⊆ s.1
  have hpencil_card : ∀ p : S2, (pencil p).card = n - 2 := fun p ↦ by
    have hbij : (p.1ᶜ : Finset (Fin n)).card = (pencil p).card := by
      refine Finset.card_bij (fun x hx ↦ ⟨insert x p.1,
        by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hx), p.2]⟩) ?_ ?_ ?_
      · intro x _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_insert x p.1⟩
      · intro x₁ hx₁ x₂ hx₂ hEq
        have h1 : x₁ ∉ p.1 := Finset.mem_compl.mp hx₁
        have h2 : x₂ ∉ p.1 := Finset.mem_compl.mp hx₂
        have hval : insert x₁ p.1 = insert x₂ p.1 := congrArg Subtype.val hEq
        have hmem : x₁ ∈ insert x₂ p.1 := hval ▸ Finset.mem_insert_self x₁ p.1
        exact (Finset.mem_insert.mp hmem).resolve_right h1
      · intro s hs
        have hp_sub : p.1 ⊆ s.1 := (Finset.mem_filter.mp hs).2
        have hcard1 : (s.1 \ p.1).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hp_sub, s.2, p.2]
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard1
        have hx_in : x ∈ s.1 \ p.1 := hx_eq ▸ Finset.mem_singleton_self x
        refine ⟨x, Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx_in).2, Subtype.ext ?_⟩
        dsimp only
        rw [← Finset.sdiff_union_of_subset hp_sub, hx_eq, Finset.singleton_union]
    rw [← hbij, Finset.card_compl, Fintype.card_fin, p.2]
  have hpencil_clique : ∀ p : S2, ∀ s₁ ∈ pencil p, ∀ s₂ ∈ pencil p, s₁ ≠ s₂ →
      (s₁.1 ∩ s₂.1).card = 2 := by
    intro p s₁ hs₁ s₂ hs₂ hne
    have hsub : p.1 ⊆ s₁.1 ∩ s₂.1 :=
      Finset.subset_inter (Finset.mem_filter.mp hs₁).2 (Finset.mem_filter.mp hs₂).2
    have hge : 2 ≤ (s₁.1 ∩ s₂.1).card := p.2 ▸ Finset.card_le_card hsub
    have hlt : (s₁.1 ∩ s₂.1).card < 3 := by
      by_contra hge3
      have heq1 : s₁.1 ∩ s₂.1 = s₁.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [s₁.2]; omega)
      have heq2 : s₁.1 ∩ s₂.1 = s₂.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [s₂.2]; omega)
      exact hne (Subtype.ext (heq1.symm.trans heq2))
    omega
  have hclique_pencil : ∀ C : Finset S3, 5 ≤ C.card →
      (∀ s₁ ∈ C, ∀ s₂ ∈ C, s₁ ≠ s₂ → (s₁.1 ∩ s₂.1).card = 2) →
      ∃! p : S2, ∀ s ∈ C, p.1 ⊆ s.1 := by
    intro C hC5 hpair
    obtain ⟨s₁, hs₁, s₂, hs₂, hs12⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
    let p : S2 := ⟨s₁.1 ∩ s₂.1, hpair s₁ hs₁ s₂ hs₂ hs12⟩
    have hall : ∀ s ∈ C, p.1 ⊆ s.1 := by
      by_contra hnot
      push Not at hnot
      obtain ⟨s₃, hs₃, hnot_sub⟩ := hnot
      have hs31 : s₃ ≠ s₁ := fun h ↦ hnot_sub (h ▸ Finset.inter_subset_left)
      have hs32 : s₃ ≠ s₂ := fun h ↦ hnot_sub (h ▸ Finset.inter_subset_right)
      let U : Finset (Fin n) := s₁.1 ∪ s₂.1
      have hU_card : U.card = 4 := by
        have h := Finset.card_union_add_card_inter s₁.1 s₂.1
        rw [s₁.2, s₂.2, hpair s₁ hs₁ s₂ hs₂ hs12] at h
        dsimp [U]; omega
      have hp_inter_s3_le : (s₃.1 ∩ p.1).card ≤ 1 := by
        by_contra hge2
        have heq : s₃.1 ∩ p.1 = p.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [p.2]; omega)
        exact hnot_sub (heq ▸ Finset.inter_subset_left)
      have hs3_sub : s₃.1 ⊆ U := by
        have h1 := Finset.card_union_add_card_inter (s₃.1 ∩ s₁.1) (s₃.1 ∩ s₂.1)
        have hun : (s₃.1 ∩ s₁.1) ∪ (s₃.1 ∩ s₂.1) = s₃.1 ∩ U :=
          (Finset.inter_union_distrib_left _ _ _).symm
        have hin : (s₃.1 ∩ s₁.1) ∩ (s₃.1 ∩ s₂.1) = s₃.1 ∩ p.1 := by ext z; simp [p]; tauto
        rw [hun, hin, hpair s₃ hs₃ s₁ hs₁ hs31, hpair s₃ hs₃ s₂ hs₂ hs32] at h1
        have hge3 : 3 ≤ (s₃.1 ∩ U).card := by omega
        have heq : s₃.1 ∩ U = s₃.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [s₃.2]; omega)
        exact heq ▸ Finset.inter_subset_right
      have hall_sub_U : ∀ s ∈ C, s.1 ⊆ U := fun s hs ↦ by
        by_cases hs1' : s = s₁
        · exact hs1' ▸ Finset.subset_union_left
        by_cases hs2' : s = s₂
        · exact hs2' ▸ Finset.subset_union_right
        by_cases hs3' : s = s₃
        · exact hs3' ▸ hs3_sub
        by_contra hnotU
        have hlt3 : (s.1 ∩ U).card ≤ 2 := by
          by_contra hge3
          have heq : s.1 ∩ U = s.1 :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [s.2]; omega)
          exact hnotU (heq ▸ Finset.inter_subset_right)
        have heq1 : s.1 ∩ s₁.1 = s.1 ∩ U := Finset.eq_of_subset_of_card_le
          (Finset.inter_subset_inter_left Finset.subset_union_left)
          (by rw [hpair s hs s₁ hs₁ hs1']; omega)
        have heq2 : s.1 ∩ s₂.1 = s.1 ∩ U := Finset.eq_of_subset_of_card_le
          (Finset.inter_subset_inter_left Finset.subset_union_right)
          (by rw [hpair s hs s₂ hs₂ hs2']; omega)
        have heq3 : s.1 ∩ s₃.1 = s.1 ∩ U := Finset.eq_of_subset_of_card_le
          (Finset.inter_subset_inter_left hs3_sub)
          (by rw [hpair s hs s₃ hs₃ hs3']; omega)
        have hsub_inter : s.1 ∩ U ⊆ s₃.1 ∩ p.1 := fun z hz ↦ by
          have hz1 : z ∈ s₁.1 := (Finset.mem_inter.mp (heq1.symm ▸ hz)).2
          have hz2 : z ∈ s₂.1 := (Finset.mem_inter.mp (heq2.symm ▸ hz)).2
          have hz3 : z ∈ s₃.1 := (Finset.mem_inter.mp (heq3.symm ▸ hz)).2
          exact Finset.mem_inter.mpr ⟨hz3, Finset.mem_inter.mpr ⟨hz1, hz2⟩⟩
        have h2le1 : 2 ≤ (s₃.1 ∩ p.1).card := by
          calc 2 = (s.1 ∩ s₁.1).card := (hpair s hs s₁ hs₁ hs1').symm
            _ = (s.1 ∩ U).card := congrArg Finset.card heq1
            _ ≤ (s₃.1 ∩ p.1).card := Finset.card_le_card hsub_inter
        omega
      have hcard_le4 : C.card ≤ (U.powersetCard 3).card := by
        have hinj : (C.image (fun s : S3 ↦ s.1)).card = C.card :=
          Finset.card_image_of_injective C Subtype.val_injective
        rw [← hinj]
        refine Finset.card_le_card fun t ht ↦ ?_
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_powersetCard.mpr ⟨hall_sub_U s hs, s.2⟩
      rw [Finset.card_powersetCard, hU_card] at hcard_le4
      norm_num at hcard_le4; omega
    refine ⟨p, hall, fun q hq ↦ ?_⟩
    have hq_sub : q.1 ⊆ p.1 := Finset.subset_inter (hq s₁ hs₁) (hq s₂ hs₂)
    exact Subtype.ext (Finset.eq_of_subset_of_card_le hq_sub (by rw [q.2, p.2]))
  have hG_exists : ∀ p : S2, ∃! q : S2, ∀ s ∈ pencil p, q.1 ⊆ (Ffun s).1 := fun p ↦ by
    let C := (pencil p).image Ffun
    have hC_card : C.card = n - 2 := by
      rw [Finset.card_image_of_injective _ hF_inj, hpencil_card]
    have hC_pair : ∀ t₁ ∈ C, ∀ t₂ ∈ C, t₁ ≠ t₂ → (t₁.1 ∩ t₂.1).card = 2 := by
      intro t₁ ht₁ t₂ ht₂ hne
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp ht₁
      obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp ht₂
      exact (hF_overlap s₁ s₂).mpr (hpencil_clique p s₁ hs₁ s₂ hs₂ fun h ↦ hne (congrArg Ffun h))
    obtain ⟨q, hq, hq_uniq⟩ := hclique_pencil C (by omega) hC_pair
    refine ⟨q, fun s hs ↦ hq (Ffun s) (Finset.mem_image_of_mem Ffun hs), fun q' hq' ↦ hq_uniq q' ?_⟩
    intro t ht; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht; exact hq' s hs
  let Gfun : S2 → S2 := fun p ↦ (hG_exists p).choose
  have hG_spec : ∀ (p : S2) (s : S3), p.1 ⊆ s.1 → (Gfun p).1 ⊆ (Ffun s).1 := fun p s hs ↦
    (hG_exists p).choose_spec.1 s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
  have hG_pencil_eq : ∀ p : S2, (pencil p).image Ffun = pencil (Gfun p) := fun p ↦ by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro t ht; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG_spec p s (Finset.mem_filter.mp hs).2⟩
    · rw [Finset.card_image_of_injective _ hF_inj, hpencil_card, hpencil_card]
  have hG_inj : Function.Injective Gfun := fun p₁ p₂ hEq ↦ by
    have hpen : (pencil p₁).image Ffun = (pencil p₂).image Ffun := by
      rw [hG_pencil_eq, hG_pencil_eq, hEq]
    have hp12 : pencil p₁ = pencil p₂ := by
      ext s; constructor <;> intro hs
      · have hmem : Ffun s ∈ (pencil p₂).image Ffun := hpen ▸ Finset.mem_image_of_mem Ffun hs
        obtain ⟨s', hs', heq⟩ := Finset.mem_image.mp hmem
        exact hF_inj heq ▸ hs'
      · have hmem : Ffun s ∈ (pencil p₁).image Ffun := hpen.symm ▸ Finset.mem_image_of_mem Ffun hs
        obtain ⟨s', hs', heq⟩ := Finset.mem_image.mp hmem
        exact hF_inj heq ▸ hs'
    obtain ⟨q, _, hq_uniq⟩ := hclique_pencil (pencil p₁) (by rw [hpencil_card]; omega)
      (hpencil_clique p₁)
    have h1 := hq_uniq p₁ (fun s hs ↦ (Finset.mem_filter.mp hs).2)
    have h2 := hq_uniq p₂ (fun s hs ↦ by
      have hs' : s ∈ pencil p₂ := hp12 ▸ hs
      exact (Finset.mem_filter.mp hs').2)
    exact h1.trans h2.symm
  have hG_overlap : ∀ p₁ p₂ : S2, p₁ ≠ p₂ →
      (((Gfun p₁).1 ∩ (Gfun p₂).1).card = 1 ↔ (p₁.1 ∩ p₂.1).card = 1) := by
    have hiff : ∀ q₁ q₂ : S2, q₁ ≠ q₂ →
        ((q₁.1 ∩ q₂.1).card = 1 ↔ (pencil q₁ ∩ pencil q₂).Nonempty) := fun q₁ q₂ hne ↦ by
      constructor
      · intro h1
        have hu_card : (q₁.1 ∪ q₂.1).card = 3 := by
          have := Finset.card_union_add_card_inter q₁.1 q₂.1; rw [q₁.2, q₂.2, h1] at this; omega
        refine ⟨⟨q₁.1 ∪ q₂.1, hu_card⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩
      · rintro ⟨s, hs⟩
        have h1 : q₁.1 ⊆ s.1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hs).1).2
        have h2 : q₂.1 ⊆ s.1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hs).2).2
        have hu_le : (q₁.1 ∪ q₂.1).card ≤ 3 :=
          (Finset.card_le_card (Finset.union_subset h1 h2)).trans_eq s.2
        have hlt2 : (q₁.1 ∩ q₂.1).card < 2 := by
          by_contra hge2
          have heq1 : q₁.1 ∩ q₂.1 = q₁.1 :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [q₁.2]; omega)
          have heq2 : q₁.1 ∩ q₂.1 = q₂.1 :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [q₂.2]; omega)
          exact hne (Subtype.ext (heq1.symm.trans heq2))
        have hsum := Finset.card_union_add_card_inter q₁.1 q₂.1
        rw [q₁.2, q₂.2] at hsum; omega
    intro p₁ p₂ hne
    rw [hiff (Gfun p₁) (Gfun p₂) (fun h ↦ hne (hG_inj h)), hiff p₁ p₂ hne,
      ← hG_pencil_eq p₁, ← hG_pencil_eq p₂]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ht).1
      obtain ⟨s₂, hs₂, heq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ht).2
      exact ⟨s₁, Finset.mem_inter.mpr ⟨hs₁, hF_inj heq ▸ hs₂⟩⟩
    · rintro ⟨s, hs⟩
      exact ⟨Ffun s, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem Ffun (Finset.mem_inter.mp hs).1,
        Finset.mem_image_of_mem Ffun (Finset.mem_inter.mp hs).2⟩⟩
  let star : Fin n → Finset S2 := fun a ↦ Finset.univ.filter fun p : S2 ↦ a ∈ p.1
  have hstar_card : ∀ a : Fin n, (star a).card = n - 1 := fun a ↦ by
    have hbij : (({a} : Finset (Fin n))ᶜ).card = (star a).card := by
      refine Finset.card_bij (fun x hx ↦ ⟨{a, x}, Finset.card_pair
        (fun h ↦ Finset.mem_compl.mp hx (Finset.mem_singleton.mpr h.symm))⟩) ?_ ?_ ?_
      · intro x _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self a {x}⟩
      · intro x₁ hx₁ x₂ hx₂ hEq
        have h1 : x₁ ≠ a := fun h ↦ Finset.mem_compl.mp hx₁ (Finset.mem_singleton.mpr h)
        have hval : ({a, x₁} : Finset (Fin n)) = {a, x₂} := congrArg Subtype.val hEq
        have hmem : x₁ ∈ ({a, x₂} : Finset (Fin n)) :=
          hval ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₁)
        exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hmem).resolve_left h1)
      · intro p hp
        have ha : a ∈ p.1 := (Finset.mem_filter.mp hp).2
        have hcard1 : (p.1.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha, p.2]
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard1
        have hx_in : x ∈ p.1.erase a := hx_eq ▸ Finset.mem_singleton_self x
        refine ⟨x, Finset.mem_compl.mpr
          (fun h ↦ (Finset.mem_erase.mp hx_in).1 (Finset.mem_singleton.mp h)), Subtype.ext ?_⟩
        dsimp only
        rw [← Finset.insert_erase ha, hx_eq]
    rw [← hbij, Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
  have hstar_clique : ∀ a : Fin n, ∀ p₁ ∈ star a, ∀ p₂ ∈ star a, p₁ ≠ p₂ →
      (p₁.1 ∩ p₂.1).card = 1 := by
    intro a p₁ hp₁ p₂ hp₂ hne
    have ha_in : a ∈ p₁.1 ∩ p₂.1 :=
      Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2⟩
    have hge1 : 1 ≤ (p₁.1 ∩ p₂.1).card := Finset.card_pos.mpr ⟨a, ha_in⟩
    have hlt2 : (p₁.1 ∩ p₂.1).card < 2 := by
      by_contra hge2
      have heq1 : p₁.1 ∩ p₂.1 = p₁.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [p₁.2]; omega)
      have heq2 : p₁.1 ∩ p₂.1 = p₂.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [p₂.2]; omega)
      exact hne (Subtype.ext (heq1.symm.trans heq2))
    omega
  have hclique_star : ∀ D : Finset S2, 4 ≤ D.card →
      (∀ p₁ ∈ D, ∀ p₂ ∈ D, p₁ ≠ p₂ → (p₁.1 ∩ p₂.1).card = 1) →
      ∃! a : Fin n, ∀ p ∈ D, a ∈ p.1 := by
    intro D hD4 hpair
    obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < D.card)
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp (hpair p₁ hp₁ p₂ hp₂ hp12)
    have ha1 : a ∈ p₁.1 := (Finset.mem_inter.mp (ha_eq ▸ Finset.mem_singleton_self a)).1
    have ha2 : a ∈ p₂.1 := (Finset.mem_inter.mp (ha_eq ▸ Finset.mem_singleton_self a)).2
    have hall : ∀ p ∈ D, a ∈ p.1 := by
      by_contra hnot
      push Not at hnot
      obtain ⟨p₃, hp₃, ha3⟩ := hnot
      have hp31 : p₃ ≠ p₁ := fun h ↦ ha3 (h ▸ ha1)
      have hp32 : p₃ ≠ p₂ := fun h ↦ ha3 (h ▸ ha2)
      let U : Finset (Fin n) := p₁.1 ∪ p₂.1
      have hU_card : U.card = 3 := by
        have h := Finset.card_union_add_card_inter p₁.1 p₂.1
        rw [p₁.2, p₂.2, hpair p₁ hp₁ p₂ hp₂ hp12] at h
        dsimp [U]; omega
      have hdisj3 : (p₃.1 ∩ (p₁.1 ∩ p₂.1)).card = 0 := by
        rw [ha_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rw [Finset.mem_inter, Finset.mem_singleton] at hz
        exact ha3 (hz.2 ▸ hz.1)
      have hp3_sub : p₃.1 ⊆ U := by
        have h1 := Finset.card_union_add_card_inter (p₃.1 ∩ p₁.1) (p₃.1 ∩ p₂.1)
        have hun : (p₃.1 ∩ p₁.1) ∪ (p₃.1 ∩ p₂.1) = p₃.1 ∩ U :=
          (Finset.inter_union_distrib_left _ _ _).symm
        have hin : (p₃.1 ∩ p₁.1) ∩ (p₃.1 ∩ p₂.1) = p₃.1 ∩ (p₁.1 ∩ p₂.1) := by ext z; simp; tauto
        rw [hun, hin, hpair p₃ hp₃ p₁ hp₁ hp31, hpair p₃ hp₃ p₂ hp₂ hp32, hdisj3] at h1
        have heq : p₃.1 ∩ U = p₃.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [p₃.2]; omega)
        exact heq ▸ Finset.inter_subset_right
      have hall_sub : ∀ p ∈ D, p.1 ⊆ U := fun p hp ↦ by
        by_cases hp1' : p = p₁
        · exact hp1' ▸ Finset.subset_union_left
        by_cases hp2' : p = p₂
        · exact hp2' ▸ Finset.subset_union_right
        by_cases hp3' : p = p₃
        · exact hp3' ▸ hp3_sub
        by_contra hnotU
        have hle1 : (p.1 ∩ U).card ≤ 1 := by
          by_contra hge2
          have heq : p.1 ∩ U = p.1 :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [p.2]; omega)
          exact hnotU (heq ▸ Finset.inter_subset_right)
        have heq1 : p.1 ∩ p₁.1 = p.1 ∩ U := Finset.eq_of_subset_of_card_le
          (Finset.inter_subset_inter_left Finset.subset_union_left)
          (by rw [hpair p hp p₁ hp₁ hp1']; omega)
        have heq2 : p.1 ∩ p₂.1 = p.1 ∩ U := Finset.eq_of_subset_of_card_le
          (Finset.inter_subset_inter_left Finset.subset_union_right)
          (by rw [hpair p hp p₂ hp₂ hp2']; omega)
        have heq3 : p.1 ∩ p₃.1 = p.1 ∩ U := Finset.eq_of_subset_of_card_le
          (Finset.inter_subset_inter_left hp3_sub)
          (by rw [hpair p hp p₃ hp₃ hp3']; omega)
        have hposU : 0 < (p.1 ∩ U).card := by rw [← heq1, hpair p hp p₁ hp₁ hp1']; omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hposU
        have hz1 : z ∈ p₁.1 := (Finset.mem_inter.mp (heq1.symm ▸ hz)).2
        have hz2 : z ∈ p₂.1 := (Finset.mem_inter.mp (heq2.symm ▸ hz)).2
        have hz3 : z ∈ p₃.1 := (Finset.mem_inter.mp (heq3.symm ▸ hz)).2
        have hza : z = a := Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_inter.mpr ⟨hz1, hz2⟩)
        exact ha3 (hza ▸ hz3)
      have hcard_le3 : D.card ≤ (U.powersetCard 2).card := by
        have hinj : (D.image (fun p : S2 ↦ p.1)).card = D.card :=
          Finset.card_image_of_injective D Subtype.val_injective
        rw [← hinj]
        refine Finset.card_le_card fun t ht ↦ ?_
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_powersetCard.mpr ⟨hall_sub p hp, p.2⟩
      rw [Finset.card_powersetCard, hU_card] at hcard_le3
      norm_num at hcard_le3; omega
    refine ⟨a, hall, fun b hb ↦ ?_⟩
    exact Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_inter.mpr ⟨hb p₁ hp₁, hb p₂ hp₂⟩)
  have hpi_exists : ∀ a : Fin n, ∃! b : Fin n, ∀ p ∈ star a, b ∈ (Gfun p).1 := fun a ↦ by
    let D := (star a).image Gfun
    have hD_card : D.card = n - 1 := by
      rw [Finset.card_image_of_injective _ hG_inj, hstar_card]
    have hD_pair : ∀ q₁ ∈ D, ∀ q₂ ∈ D, q₁ ≠ q₂ → (q₁.1 ∩ q₂.1).card = 1 := by
      intro q₁ hq₁ q₂ hq₂ hne
      obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hq₁
      obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hq₂
      have hpne : p₁ ≠ p₂ := fun h ↦ hne (congrArg Gfun h)
      exact (hG_overlap p₁ p₂ hpne).mpr (hstar_clique a p₁ hp₁ p₂ hp₂ hpne)
    obtain ⟨b, hb, hb_uniq⟩ := hclique_star D (by omega) hD_pair
    refine ⟨b, fun p hp ↦ hb (Gfun p) (Finset.mem_image_of_mem Gfun hp), fun b' hb' ↦ hb_uniq b' ?_⟩
    intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact hb' p hp
  let πfun : Fin n → Fin n := fun a ↦ (hpi_exists a).choose
  have hπ_spec : ∀ (a : Fin n) (p : S2), a ∈ p.1 → πfun a ∈ (Gfun p).1 := fun a p ha ↦
    (hpi_exists a).choose_spec.1 p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
  have hπ_inj : Function.Injective πfun := fun a₁ a₂ hEq ↦ by
    have hstar_eq : (star a₁).image Gfun = (star a₂).image Gfun := by
      have h1 : (star a₁).image Gfun = star (πfun a₁) := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ_spec a₁ p (Finset.mem_filter.mp hp).2⟩
        · rw [Finset.card_image_of_injective _ hG_inj, hstar_card, hstar_card]
      have h2 : (star a₂).image Gfun = star (πfun a₂) := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ_spec a₂ p (Finset.mem_filter.mp hp).2⟩
        · rw [Finset.card_image_of_injective _ hG_inj, hstar_card, hstar_card]
      rw [h1, h2, hEq]
    have hs12 : star a₁ = star a₂ := by
      ext p; constructor <;> intro hp
      · have hmem : Gfun p ∈ (star a₂).image Gfun := hstar_eq ▸ Finset.mem_image_of_mem Gfun hp
        obtain ⟨p', hp', heq⟩ := Finset.mem_image.mp hmem
        exact hG_inj heq ▸ hp'
      · have hmem : Gfun p ∈ (star a₁).image Gfun := hstar_eq.symm ▸ Finset.mem_image_of_mem Gfun hp
        obtain ⟨p', hp', heq⟩ := Finset.mem_image.mp hmem
        exact hG_inj heq ▸ hp'
    obtain ⟨b, _, hb_uniq⟩ := hclique_star (star a₁) (by rw [hstar_card]; omega) (hstar_clique a₁)
    have h1 := hb_uniq a₁ (fun p hp ↦ (Finset.mem_filter.mp hp).2)
    have h2 := hb_uniq a₂ (fun p hp ↦ by
      have hp' : p ∈ star a₂ := hs12 ▸ hp
      exact (Finset.mem_filter.mp hp').2)
    exact h1.trans h2.symm
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective πfun (Finite.injective_iff_bijective.mp hπ_inj)
  refine ⟨π, fun g hg ↦ ?_⟩
  let s : S3 := ⟨(g : Equiv.Perm (Fin n)).support, hg.card_support⟩
  have hsub : s.1.map π.toEmbedding ⊆ (Ffun s).1 := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hy
    have hpos : 0 < (s.1.erase a).card := by rw [Finset.card_erase_of_mem ha, s.2]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hb_s : b ∈ s.1 := (Finset.mem_erase.mp hb).2
    let p : S2 := ⟨{a, b}, Finset.card_pair hba.symm⟩
    have hp_sub : p.1 ⊆ s.1 := fun z hz ↦ by
      simp only [p, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    exact hG_spec p s hp_sub (hπ_spec a p (Finset.mem_insert_self a {b}))
  have heq : s.1.map π.toEmbedding = (Ffun s).1 :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_map, s.2, (Ffun s).2])
  exact (hFfun_eq g hg).symm.trans heq.symm

/-- For `7 ≤ n`, `alternatingGroup.conjPermHom` is surjective, so every automorphism of
`alternatingGroup (Fin n)` is induced by conjugation by a permutation in `Equiv.Perm (Fin n)`. -/
theorem conjPermHom_surjective {n : ℕ} (hn : 7 ≤ n) :
    Function.Surjective (conjPermHom (α := Fin n)) := by
  intro φ
  obtain ⟨π, hπ⟩ := exists_perm_map_support hn φ
  refine ⟨π, ?_⟩
  let ψ : MulAut (alternatingGroup (Fin n)) := (conjPermHom π)⁻¹ * φ
  suffices hψ : ψ = 1 by
    calc conjPermHom π = conjPermHom π * 1 := (mul_one _).symm
      _ = conjPermHom π * ((conjPermHom π)⁻¹ * φ) := by rw [← hψ]
      _ = φ := by group
  have hψ_supp : ∀ g : alternatingGroup (Fin n), (g : Equiv.Perm (Fin n)).IsThreeCycle →
      ((ψ g : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)).support =
        (g : Equiv.Perm (Fin n)).support := fun g hg ↦ by
    have hconj : ((ψ g : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) =
        π⁻¹ * ((φ g : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) * (π⁻¹)⁻¹ := by
      have hinv : (conjPermHom π)⁻¹ = conjPermHom π⁻¹ := (map_inv (conjPermHom (α := Fin n)) π).symm
      change (((conjPermHom π)⁻¹ (φ g) : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) = _
      rw [hinv, conjPermHom_apply]
    rw [hconj, Equiv.Perm.support_conj, hπ g hg]
    ext z; simp [Equiv.Perm.inv_def]
  have hψ_fix3 : ∀ g : alternatingGroup (Fin n), (g : Equiv.Perm (Fin n)).IsThreeCycle →
      ψ g = g := fun g hg ↦ by
    have hψg3 : ((ψ g : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)).IsThreeCycle :=
      isThreeCycle_map_of_aut hn ψ g hg
    rcases eq_or_eq_inv_of_support_eq hg hψg3 (hψ_supp g hg).symm with heq | heq
    · exact Subtype.ext heq
    · exfalso
      obtain ⟨a, ha⟩ := hg.isCycle.nonempty_support
      have hnodup := hg.nodup_iff_mem_support.mpr ha
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true] at hnodup
      have h1 : g.1 a ≠ a := Ne.symm hnodup.1.1
      have h2 : g.1 (g.1 a) ≠ a := Ne.symm hnodup.1.2
      have h3 : g.1 a ≠ g.1 (g.1 a) := hnodup.2.1
      have hcomp : (g.1.supportᶜ : Finset (Fin n)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin, hg.card_support]; omega
      obtain ⟨d, hd⟩ := hcomp
      have hd_not : d ∉ g.1.support := Finset.mem_compl.mp hd
      have hda : d ≠ a := fun h ↦ hd_not (h ▸ ha)
      have hdga : d ≠ g.1 a := fun h ↦ hd_not (h ▸ Equiv.Perm.apply_mem_support.mpr ha)
      let s : Finset (Fin n) := {a, g.1 a, d}
      have hs_card : s.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h1.symm, hda.symm]),
          Finset.card_pair hdga.symm]
      obtain ⟨h, hh3, hh_supp⟩ := exists_threeCycle_with_support hs_card
      have hconj3 :
          ((g * h * g⁻¹ : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)).IsThreeCycle := by
        unfold Equiv.Perm.IsThreeCycle
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.cycleType_conj]
        exact hh3
      have hsupp_L := hψ_supp (g * h * g⁻¹) hconj3
      have hψ_conj : ((ψ (g * h * g⁻¹) : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) =
          g.1⁻¹ * ((ψ h : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) * (g.1⁻¹)⁻¹ := by
        have hψg_eq : ψ g = g⁻¹ := Subtype.ext heq
        simp only [map_mul, map_inv, hψg_eq, inv_inv, Subgroup.coe_mul, Subgroup.coe_inv]
      rw [hψ_conj, Equiv.Perm.support_conj, hψ_supp h hh3, hh_supp] at hsupp_L
      have hsupp_R : ((g * h * g⁻¹ : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)).support =
          s.map g.1.toEmbedding := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.support_conj, hh_supp]
      rw [hsupp_R] at hsupp_L
      have hmem : g.1 a ∈ s.map g.1.toEmbedding :=
        Finset.mem_map.mpr ⟨a, Finset.mem_insert_self a _, rfl⟩
      rw [← hsupp_L, Finset.mem_map] at hmem
      obtain ⟨u, hu, hu_eq⟩ := hmem
      have hu_val : u = g.1 (g.1 a) := by
        have := congrArg g.1 hu_eq
        simpa using this
      rw [hu_val] at hu
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h' | h' | h'
      · exact h2 h'
      · exact h3 h'.symm
      · exact hd_not (h' ▸ Equiv.Perm.apply_mem_support.mpr (Equiv.Perm.apply_mem_support.mpr ha))
  apply MulEquiv.ext
  intro x
  have hx_mem : x ∈ Subgroup.closure
      {g : alternatingGroup (Fin n) | (g : Equiv.Perm (Fin n)).IsThreeCycle} := by
    rw [alternatingGroup.closure_isThreeCycles_eq_top]; exact Subgroup.mem_top x
  refine Subgroup.closure_induction (fun g hg ↦ hψ_fix3 g hg) (map_one ψ)
    (fun a b _ _ ha hb ↦ by rw [map_mul, ha, hb]; rfl)
    (fun a _ ha ↦ by rw [map_inv, ha]; rfl) hx_mem

/-- For `7 ≤ n`, conjugation gives a group isomorphism
`Equiv.Perm (Fin n) ≃* MulAut (alternatingGroup (Fin n))`. -/
noncomputable def mulAutEquivPerm {n : ℕ} (hn : 7 ≤ n) :
    Equiv.Perm (Fin n) ≃* MulAut (alternatingGroup (Fin n)) :=
  MulEquiv.ofBijective (conjPermHom (α := Fin n))
    ⟨conjPermHom_injective (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega),
      conjPermHom_surjective hn⟩

/-- For `4 ≤ n`, the alternating group $A_n$ and symmetric group $S_n$ have the same prime
spectrum: $\pi(A_n) = \pi(S_n)$. -/
theorem primeSpectrum_eq_primeSpectrum_perm {n : ℕ} (hn : 4 ≤ n) :
    Monoid.primeSpectrum (alternatingGroup (Fin n)) =
      Monoid.primeSpectrum (Equiv.Perm (Fin n)) := by
  ext p
  rw [Group.mem_primeSpectrum_iff_dvd_natCard,
    Group.mem_primeSpectrum_iff_dvd_natCard]
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  have hmul := Subgroup.card_mul_index (alternatingGroup (Fin n))
  have hidx : (alternatingGroup (Fin n)).index = 2 := alternatingGroup.index_eq_two
  rw [hidx] at hmul
  constructor
  · rintro ⟨hp, hdvd⟩
    exact ⟨hp, hmul ▸ dvd_mul_of_dvd_left hdvd 2⟩
  · rintro ⟨hp, hdvd⟩
    refine ⟨hp, ?_⟩
    rw [← hmul] at hdvd
    rcases hp.dvd_mul.mp hdvd with hA | h2
    · exact hA
    · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      subst hp2
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      let i2 : Fin n := ⟨2, by omega⟩
      let i3 : Fin n := ⟨3, by omega⟩
      have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
      have h03 : i0 ≠ i3 := by simp [i0, i3, Fin.ext_iff]
      have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
      have h13 : i1 ≠ i3 := by simp [i1, i3, Fin.ext_iff]
      have h23 : i2 ≠ i3 := by simp [i2, i3, Fin.ext_iff]
      let σ : Equiv.Perm (Fin n) := Equiv.swap i0 i1 * Equiv.swap i2 i3
      have hσ_mem : σ ∈ alternatingGroup (Fin n) := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap h01,
          Equiv.Perm.sign_swap h23]; rfl
      have hdisj : Equiv.Perm.Disjoint (Equiv.swap i0 i1) (Equiv.swap i2 i3) := by
        rw [Equiv.Perm.disjoint_iff_disjoint_support, Equiv.Perm.support_swap h01,
          Equiv.Perm.support_swap h23, Finset.disjoint_left]
        intro z hz1 hz2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
        · exact h02 h
        · exact h03 h
        · exact h12 h
        · exact h13 h
      have hσ_ord : orderOf (⟨σ, hσ_mem⟩ : alternatingGroup (Fin n)) = 2 := by
        refine orderOf_eq_prime_iff.mpr ⟨Subtype.ext ?_, fun h1 ↦ ?_⟩
        · change σ ^ 2 = 1
          rw [hdisj.commute.mul_pow, sq, sq, Equiv.swap_mul_self, Equiv.swap_mul_self, mul_one]
        · have h0 := Equiv.Perm.ext_iff.mp (congrArg Subtype.val h1) i0
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h02 h03,
            Equiv.swap_apply_left, Subgroup.coe_one, Equiv.Perm.one_apply] at h0
          exact h01 h0.symm
      have hdvd2 : orderOf (⟨σ, hσ_mem⟩ : alternatingGroup (Fin n)) ∣
          Nat.card (alternatingGroup (Fin n)) := orderOf_dvd_natCard _
      rwa [hσ_ord] at hdvd2

/-- For `7 ≤ n`, the alternating group $A_n$ and its automorphism group $\mathrm{Aut}(A_n)$ have
the same prime spectrum: $\pi(A_n) = \pi(\mathrm{Aut}(A_n))$. -/
theorem primeSpectrum_eq_primeSpectrum_mulAut {n : ℕ} (hn : 7 ≤ n) :
    Monoid.primeSpectrum (alternatingGroup (Fin n)) =
      Monoid.primeSpectrum (MulAut (alternatingGroup (Fin n))) :=
  (primeSpectrum_eq_primeSpectrum_perm (by omega)).trans
    (mulAutEquivPerm hn).primeSpectrum_eq

end MulAutFin

end alternatingGroup

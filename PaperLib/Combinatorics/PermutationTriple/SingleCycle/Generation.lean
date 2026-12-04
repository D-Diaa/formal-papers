module

public import PaperLib.Combinatorics.PermutationTriple.SingleCycle.Commutator
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import TauCeti.Combinatorics.PermutationTriple.BlockQuotient
import TauCeti.GroupTheory.Perm.Cycle.Power
import TauCeti.GroupTheory.Perm.Jordan

/-!
# Primitivity, Monodromy Generation, and Commutator Normal Closure for Single-Cycle Triples

This module proves the structural group-theoretic theorems for connected genus-zero single-cycle
permutation triples on `TauCeti.PermutationTriple`:

* **Unconditional Hurwitz primitivity (`isPrimitive_of_isSingleCycleOfLengths`)**:
  Every connected genus-zero single-cycle permutation triple (with zero exceptions, including
  `(6; 4, 4, 5)`) has a primitive monodromy action on `Fin d`, proved via `TauCeti` block quotients
  (`blockQuotient` and `ncard_sameCycle_and_mem_mul_minimalPeriod_blockActionHom`).
* **Unconditional 3-cycle existence and Jordan alternating/symmetric dichotomy**:
  Every connected genus-zero single-cycle triple of type `(d; e₁, e₂, e₃)` with
  `¬ (d = 6 ∧ ({e₁, e₂, e₃} : Multiset ℕ) = {4, 4, 5})` satisfies
  `alternatingGroup (Fin d) ≤ t.monodromyGroup`, contains a 3-cycle in `t.monodromyGroup`, and
  obeys the exact dichotomy `t.monodromyGroup = alternatingGroup (Fin d)` when all `eᵢ` are odd
  (unconditionally) and `t.monodromyGroup = ⊤` when at least one `eᵢ` is even.
* **Unconditional normal closure theorem (`iteratedCommutatorNormalClosure_eq_alternatingGroup`)**:
  For every connected genus-zero single-cycle triple of type `(d; e₁, e₂, e₃)` excluding
  `(d = 3 ∧ e₁ = 3)`, `(d = 4 ∧ e₁ = 3)`, and `d = 6 ∧ {e₁, e₂, e₃} = {4, 4, 5}` (under sorted
  `e₁ ≤ e₂ ≤ e₃`, precisely `(d; e₁, e₂, e₃) ∉ {(4; 3, 3, 3), (6; 4, 4, 5)}`), the normal closure of
  `t.iteratedCommutator` in `t.monodromyGroup` equals `alternatingGroup (Fin d)`.

Concrete sharpness witnesses for `(3; 3, 2, 2)`, `(4; 3, 3, 3)`, `(6; 4, 4, 5)`, and an imprimitive
non-single-cycle triple live in
`PaperLib.Combinatorics.PermutationTriple.SingleCycle.Witnesses`.

## Main declarations

* `TauCeti.PermutationTriple.isPrimitive_of_isSingleCycleOfLengths`,
  `TauCeti.PermutationTriple.isPrimitive_singleCycleTriple`: unconditional Hurwitz primitivity.
* `TauCeti.PermutationTriple.alternatingGroup_le_monodromyGroup_of_isSingleCycleOfLengths`,
  `TauCeti.PermutationTriple.alternatingGroup_le_monodromyGroup_of_le`,
  `TauCeti.PermutationTriple.exists_isThreeCycle_mem_monodromyGroup`,
  `TauCeti.PermutationTriple.monodromyGroup_eq_alternatingGroup_of_odd`,
  `TauCeti.PermutationTriple.monodromyGroup_eq_top_of_even`,
  `TauCeti.PermutationTriple.monodromyGroup_dichotomy`: Jordan alternating/symmetric dichotomy.
* `TauCeti.PermutationTriple.iteratedCommutatorNormalClosure`,
  `TauCeti.PermutationTriple.iteratedCommutatorNormalClosure_def`,
  `TauCeti.PermutationTriple.iteratedCommutatorNormalClosure_eq_closure_conjugates`,
  `TauCeti.PermutationTriple.iteratedCommutatorNormalClosure_eq_alternatingGroup`,
  `TauCeti.PermutationTriple.iteratedCommutatorNormalClosure_eq_alternatingGroup_of_le`,
  `TauCeti.PermutationTriple.closure_conjugates_oppositeConvention_eq`,
  `TauCeti.PermutationTriple.closure_conjugates_σinf_σ1_σ0_eq`: normal closure of the iterated
  commutator.
-/

public section

namespace TauCeti

namespace PermutationTriple

open Equiv Equiv.Perm Finset _root_.MulAction Subgroup
open scoped commutatorElement Pointwise

/-! ### Unconditional Hurwitz primitivity -/

section Primitivity

variable {d e₁ e₂ e₃ : ℕ}

/-- On a nontrivial block quotient, a single cycle `σ` in the monodromy group either acts trivially
on the blocks or induces a single cycle whose length multiplied by the block size equals
`σ.support.card`. -/
private theorem blockActionHom_eq_one_or_isCycle {t : PermutationTriple d}
    {m : ℕ} {B : Set (Fin d)} (ht : IsPretransitive t.monodromyGroup (Fin d))
    (hB : IsBlock t.monodromyGroup B) (hBne : B.Nonempty)
    (e : orbit t.monodromyGroup B ≃ Fin m)
    {σ : Perm (Fin d)} (hmem : σ ∈ t.monodromyGroup) (hσ : σ.IsCycle) :
    t.blockActionHom B e ⟨σ, hmem⟩ = 1 ∨
      ((t.blockActionHom B e ⟨σ, hmem⟩).IsCycle ∧
        B.ncard * (t.blockActionHom B e ⟨σ, hmem⟩).support.card = σ.support.card) := by
  set qσ := t.blockActionHom B e ⟨σ, hmem⟩
  by_cases hq1 : qσ = 1
  · exact Or.inl hq1
  · right
    have hmove : ∀ i : Fin m, qσ i ≠ i → ∀ x ∈ (e.symm i : Set (Fin d)), x ∈ σ.support := by
      intro i hi x hx
      rw [mem_support]
      intro hfix
      apply hi
      have hidx : blockIndex ht hB hBne e x = i := (blockIndex_eq_iff e ht hB hBne).mpr hx
      have hsemi := semiconj_blockIndex e ht hB hBne ⟨σ, hmem⟩ x
      change blockIndex ht hB hBne e (σ x) = qσ (blockIndex ht hB hBne e x) at hsemi
      rw [hfix, hidx] at hsemi
      exact hsemi.symm
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin m, qσ i ≠ i := by
      by_contra hall
      push Not at hall
      exact hq1 (Equiv.ext hall)
    have hne_fib : ∀ i : Fin m, (e.symm i : Set (Fin d)).Nonempty := by
      intro i
      obtain ⟨x, hx⟩ := blockIndex_surjective e ht hB hBne i
      exact ⟨x, (blockIndex_eq_iff e ht hB hBne).mp hx⟩
    obtain ⟨x₀, hx₀⟩ := hne_fib i₀
    have hx₀_supp : x₀ ∈ σ.support := hmove i₀ hi₀ x₀ hx₀
    have hq_cycle : qσ.IsCycle := by
      refine ⟨i₀, hi₀, fun j hj => ?_⟩
      obtain ⟨y, hy⟩ := hne_fib j
      have hy_supp : y ∈ σ.support := hmove j hj y hy
      have hsc : σ.SameCycle x₀ y := hσ.sameCycle (mem_support.mp hx₀_supp) (mem_support.mp hy_supp)
      rcases hsc with ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      have hsemi : ∀ (r : ℤ) (z : Fin d), blockIndex ht hB hBne e ((σ ^ r) z) =
          (qσ ^ r) (blockIndex ht hB hBne e z) := by
        intro r
        induction r using Int.induction_on with
        | zero => intro z; simp
        | succ n ih =>
          intro z
          rw [zpow_add_one, Perm.mul_apply, zpow_add_one, Perm.mul_apply, ih]
          exact congrArg (qσ ^ (n : ℤ)) (semiconj_blockIndex e ht hB hBne ⟨σ, hmem⟩ z)
        | pred n ih =>
          intro z
          have hsemi_inv : ∀ w : Fin d, blockIndex ht hB hBne e (σ⁻¹ w) =
              qσ⁻¹ (blockIndex ht hB hBne e w) := fun w => by
            apply qσ.injective
            rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
            have h1 := semiconj_blockIndex e ht hB hBne ⟨σ, hmem⟩ (σ⁻¹ w)
            change blockIndex ht hB hBne e (σ (σ⁻¹ w)) = qσ (blockIndex ht hB hBne e (σ⁻¹ w)) at h1
            rw [← h1, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
          rw [zpow_sub_one, Perm.mul_apply, zpow_sub_one, Perm.mul_apply, ih, hsemi_inv]
      have hsemi_k := hsemi k x₀
      rw [(blockIndex_eq_iff e ht hB hBne).mpr hx₀,
        (blockIndex_eq_iff e ht hB hBne).mpr hy] at hsemi_k
      exact hsemi_k.symm
    refine ⟨hq_cycle, ?_⟩
    have hperiod :=
      ncard_sameCycle_and_mem_mul_minimalPeriod_blockActionHom e ht hB hBne ⟨σ, hmem⟩ x₀
    have hidx0 : blockIndex ht hB hBne e x₀ = i₀ := (blockIndex_eq_iff e ht hB hBne).mpr hx₀
    rw [hidx0] at hperiod
    have hset : {y : Fin d | σ.SameCycle x₀ y ∧ y ∈ (e.symm i₀ : Set (Fin d))} =
        (e.symm i₀ : Set (Fin d)) := by
      ext y
      simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro hy
      exact hσ.sameCycle (mem_support.mp hx₀_supp) (mem_support.mp (hmove i₀ hi₀ y hy))
    have hcard_fib : (e.symm i₀ : Set (Fin d)).ncard = B.ncard := by
      obtain ⟨g, hg⟩ := mem_orbit_iff.mp (e.symm i₀).2
      rw [← hg]
      exact Set.ncard_image_of_injective B g.1.injective
    have hmp_eq : ∀ {k : ℕ} {π : Perm (Fin k)} (hπ : π.IsCycle) {z : Fin k},
        π z ≠ z → Function.minimalPeriod π z = π.support.card := by
      intro k π hπ z hz
      have hdvd1 : Function.minimalPeriod π z ∣ π.support.card := by
        rw [← hπ.orderOf]
        exact Function.IsPeriodicPt.minimalPeriod_dvd (by
          rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, pow_orderOf_eq_one,
            Perm.one_apply])
      have hdvd2 : π.support.card ∣ Function.minimalPeriod π z := by
        rw [← hπ.orderOf]
        exact (hπ.pow_apply_eq_self_iff hz).mp (by
          rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod)
      exact Nat.dvd_antisymm hdvd1 hdvd2
    rw [hset, hcard_fib, hmp_eq hq_cycle hi₀, hmp_eq hσ (mem_support.mp hx₀_supp)] at hperiod
    exact hperiod

/-- **Unconditional Hurwitz primitivity**: every connected genus-zero single-cycle permutation
triple of type `(d; e₁, e₂, e₃)` (with no exceptions, including `(6; 4, 4, 5)`) has a primitive
monodromy action on `Fin d`. -/
theorem isPrimitive_of_isSingleCycleOfLengths {t : PermutationTriple d}
    (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃)
    (hconn : t.IsConnected) (ht : t.IsSingleCycleOfLengths e₁ e₂ e₃) :
    t.IsPrimitive := by
  rw [isPrimitive_iff]
  refine { toIsPretransitive := hconn.isPretransitive, isTrivialBlock_of_isBlock := ?_ }
  intro B hB
  by_contra hnt
  rw [IsTrivialBlock, not_or] at hnt
  rcases hnt with ⟨hnot_sub, hne_univ⟩
  have hBne : B.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hE =>
    hnot_sub (hE ▸ Set.subsingleton_empty)
  have hk_gt : 1 < B.ncard :=
    (Set.one_lt_ncard (Set.toFinite B)).mpr (Set.not_subsingleton_iff.mp hnot_sub)
  have hk_lt : B.ncard < d := by
    have hlt := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hne_univ) (Set.toFinite Set.univ)
    simpa [Set.ncard_univ] using hlt
  let m := Nat.card (orbit t.monodromyGroup B)
  have : Finite (orbit t.monodromyGroup B) := Subtype.finite
  let e : orbit t.monodromyGroup B ≃ Fin m := Finite.equivFin _
  have hkm : B.ncard * m = d := ncard_mul_eq_of_isBlock hconn.isPretransitive hB hBne e
  have hm2 : 2 ≤ m := by
    by_contra hm_lt
    have hm1 : m ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with hm0 | hm1'
    · rw [hm0, mul_zero] at hkm; have := h.three_le_deg; omega
    · rw [hm1', mul_one] at hkm; omega
  set q := t.blockQuotient B e
  have hqconn : q.IsConnected := t.isConnected_blockQuotient B e
  rcases (isSingleCycleOfLengths_iff _ _ _ _).mp ht with ⟨h0c, h0s, h1c, h1s, hic, his⟩
  have hq0 := blockActionHom_eq_one_or_isCycle hconn.isPretransitive hB hBne e
    t.σ0_mem_monodromyGroup h0c
  have hq1 := blockActionHom_eq_one_or_isCycle hconn.isPretransitive hB hBne e
    t.σ1_mem_monodromyGroup h1c
  have hqi := blockActionHom_eq_one_or_isCycle hconn.isPretransitive hB hBne e
    t.σinf_mem_monodromyGroup hic
  rw [← blockQuotient_σ0, h0s] at hq0
  rw [← blockQuotient_σ1, h1s] at hq1
  rw [← blockQuotient_σinf, his] at hqi
  have h1 := h.two_le_e1; have h2 := h.two_le_e2; have h3 := h.two_le_e3
  have hsum := h.sum_eq
  -- If one component of `q` is `1`, the other two generate the transitive group,
  -- forcing both to be full `m`-cycles.
  have h_one_trivial : ∀ (s : PermutationTriple m), s.IsConnected → s.σ0 = 1 →
      s.σ1.support.card = m ∧ s.σinf.support.card = m := by
    intro s hs h0
    have hprod : s.σinf * s.σ1 = 1 := by simpa [h0] using s.product_eq_one
    have hinv : s.σinf = s.σ1⁻¹ := eq_inv_of_mul_eq_one_left hprod
    have hmon : s.monodromyGroup = Subgroup.zpowers s.σ1 := by
      rw [← s.closure_pair_eq_monodromyGroup, h0]
      apply le_antisymm
      · rw [closure_le]; rintro g (rfl | rfl)
        · exact one_mem _
        · exact mem_zpowers _
      · rw [zpowers_le]; exact subset_closure (Set.mem_insert_of_mem _ rfl)
    have hfull : s.σ1.support = Finset.univ := by
      ext x
      simp only [mem_support, mem_univ, iff_true]
      intro hfix
      obtain ⟨y, hy⟩ : ∃ y : Fin m, y ≠ x := by
        by_cases hx : x.val = 0
        · exact ⟨⟨1, by omega⟩, fun heq => by have := congrArg Fin.val heq; simp at this; omega⟩
        · exact ⟨⟨0, by omega⟩, fun heq => by have := congrArg Fin.val heq; simp at this; omega⟩
      obtain ⟨g, hg⟩ := hs.isPretransitive.exists_smul_eq x y
      have hgz : (g : Perm (Fin m)) ∈ Subgroup.zpowers s.σ1 := hmon ▸ g.2
      rcases mem_zpowers_iff.mp hgz with ⟨k, hk⟩
      have hfixk : ∀ r : ℤ, (s.σ1 ^ r) x = x := by
        intro r
        induction r using Int.induction_on with
        | zero => simp
        | succ n ih => rw [zpow_add_one, Perm.mul_apply, hfix, ih]
        | pred n ih =>
          have hfix_inv : s.σ1⁻¹ x = x := by
            apply s.σ1.injective; rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hfix]
          rw [zpow_sub_one, Perm.mul_apply, hfix_inv, ih]
      have : y = x := by rw [← hg]; change (g : Perm (Fin m)) x = x; rw [← hk]; exact hfixk k
      exact hy this
    have hcard1 : s.σ1.support.card = m := by rw [hfull, Finset.card_univ, Fintype.card_fin]
    have hcardi : s.σinf.support.card = m := by rw [hinv, support_inv, hcard1]
    exact ⟨hcard1, hcardi⟩
  rcases hq0 with h0 | ⟨_, h0len⟩
  · have ⟨h1m, him⟩ := h_one_trivial q hqconn h0
    rcases hq1 with h1' | ⟨_, h1len⟩
    · rw [h1', support_one, card_empty] at h1m; omega
    · rcases hqi with hi' | ⟨_, hilen⟩
      · rw [hi', support_one, card_empty] at him; omega
      · rw [h1m, hkm] at h1len; rw [him, hkm] at hilen; omega
  · rcases hq1 with h1' | ⟨_, h1len⟩
    · have ⟨him, h0m⟩ :=
        h_one_trivial q.rot ((isConnected_rot_iff q).mpr hqconn) (by rw [rot_σ0]; exact h1')
      rw [rot_σ1] at him; rw [rot_σinf] at h0m
      rcases hqi with hi' | ⟨_, hilen⟩
      · rw [hi', support_one, card_empty] at him; omega
      · rw [him, hkm] at hilen; rw [h0m, hkm] at h0len; omega
    · rcases hqi with hi' | ⟨_, hilen⟩
      · have ⟨h0m, h1m⟩ := h_one_trivial q.rot.rot
          ((isConnected_rot_iff _).mpr ((isConnected_rot_iff q).mpr hqconn))
          (by rw [rot_σ0, rot_σ1]; exact hi')
        rw [rot_σ1, rot_σinf] at h0m; rw [rot_σinf, rot_σ0] at h1m
        rw [h0m, hkm] at h0len; rw [h1m, hkm] at h1len; omega
      · have hdvd1 : B.ncard ∣ e₁ := ⟨q.σ0.support.card, h0len.symm⟩
        have hdvd2 : B.ncard ∣ e₂ := ⟨q.σ1.support.card, h1len.symm⟩
        have hdvd3 : B.ncard ∣ e₃ := ⟨q.σinf.support.card, hilen.symm⟩
        have hdvd_sum : B.ncard ∣ 2 * d + 1 := by
          rw [← hsum]; exact dvd_add (dvd_add hdvd1 hdvd2) hdvd3
        have hdvd_2d : B.ncard ∣ 2 * d := ⟨2 * m, by
          calc
            2 * d = 2 * (B.ncard * m) := congrArg (2 * ·) hkm.symm
            _ = B.ncard * (2 * m) := by ring⟩
        have hdvd_one : B.ncard ∣ 1 := (Nat.dvd_add_right hdvd_2d).mp hdvd_sum
        have := Nat.le_of_dvd one_pos hdvd_one
        omega

/-- The canonical Liu–Osserman triple `singleCycleTriple d e₁ e₂ e₃ h` is primitive. -/
theorem isPrimitive_singleCycleTriple (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃) :
    (singleCycleTriple d e₁ e₂ e₃ h).IsPrimitive :=
  isPrimitive_of_isSingleCycleOfLengths h (isConnected_singleCycleTriple h)
    (isSingleCycleOfLengths_singleCycleTriple h)

end Primitivity

/-! ### Unconditional 3-cycle existence and Jordan alternating/symmetric dichotomy -/

section MonodromyGeneration

variable {d e₁ e₂ e₃ : ℕ}

/-- A product `swap a b * swap a c` of two overlapping transpositions with `a, b, c` pairwise
distinct is a 3-cycle. -/
private theorem isThreeCycle_swap_mul_swap {α : Type*} [DecidableEq α] [Fintype α]
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (swap a b * swap a c).IsThreeCycle := by
  have h1 : (swap a b * swap a c) a = c := by
    rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hac.symm hbc.symm]
  have h2 : (swap a b * swap a c) c = b := by
    rw [Perm.mul_apply, swap_apply_right, swap_apply_left]
  have h3 : (swap a b * swap a c) b = a := by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hab.symm hbc, swap_apply_right]
  have hsupp : (swap a b * swap a c).support = {a, b, c} := by
    ext x
    simp only [mem_support, mem_insert, mem_singleton]
    constructor
    · intro hx
      by_contra hnot
      push Not at hnot
      apply hx
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne hnot.1 hnot.2.2,
        swap_apply_of_ne_of_ne hnot.1 hnot.2.1]
    · rintro (rfl | rfl | rfl)
      · rw [h1]; exact hac.symm
      · rw [h3]; exact hab
      · rw [h2]; exact hbc
  have hcard : (swap a b * swap a c).support.card = 3 := by
    rw [hsupp, card_insert_of_notMem (by simp [hab, hac]),
      card_insert_of_notMem (by simp [hbc]), card_singleton]
  exact card_support_eq_three_iff.mp hcard

/-- Powers of `s.σinf⁻¹` act by modular addition `+ m mod e₃` on `{0, ..., e₃ - 1}`. -/
private theorem singleCycleTriple_σinf_inv_pow_apply (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃)
    (m : ℕ) (x : Fin d) (hx : x.val < e₃) :
    (((singleCycleTriple d e₁ e₂ e₃ h).σinf⁻¹ ^ m) x).val = (x.val + m) % e₃ := by
  have h3 := h.two_le_e3; have hd3 := h.e3_le_deg
  induction m with
  | zero => simp [Nat.mod_eq_of_lt hx]
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply, singleCycleTriple_σinf_inv_apply]
    set y := ((singleCycleTriple d e₁ e₂ e₃ h).σinf⁻¹ ^ m) x
    have hy : y.val = (x.val + m) % e₃ := ih
    have hylt : y.val < e₃ := by rw [hy]; exact Nat.mod_lt _ (by omega)
    by_cases hlt : y.val < e₃ - 1
    · simp only [hlt, ↓reduceDIte]
      have hsum_lt : (x.val + m) % e₃ + 1 < e₃ := by omega
      have h1 : 1 % e₃ = 1 := Nat.mod_eq_of_lt (by omega)
      calc
        y.val + 1 = ((x.val + m) % e₃ + 1 % e₃) % e₃ := by
          rw [hy, h1, Nat.mod_eq_of_lt hsum_lt]
        _ = (x.val + (m + 1)) % e₃ := by rw [← Nat.add_mod, Nat.add_assoc]
    · have hyeq : y.val = e₃ - 1 := by omega
      simp only [hlt, ↓reduceDIte]
      simp only [hyeq, ↓reduceIte]
      have : (x.val + (m + 1)) % e₃ = 0 := by
        rw [← Nat.add_assoc, Nat.add_mod, ← hy, hyeq, Nat.mod_eq_of_lt (by omega : 1 < e₃)]
        have : e₃ - 1 + 1 = e₃ := by omega
        rw [this, Nat.mod_self]
      exact this.symm

/-- Powers of `s.σinf⁻¹` fix every point `x ≥ e₃`. -/
private theorem singleCycleTriple_σinf_inv_pow_apply_ge (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃)
    (m : ℕ) (x : Fin d) (hx : e₃ ≤ x.val) :
    ((singleCycleTriple d e₁ e₂ e₃ h).σinf⁻¹ ^ m) x = x := by
  have h3 := h.two_le_e3
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply, ih, singleCycleTriple_σinf_inv_apply]
    simp only [show ¬ (x.val < e₃ - 1) by omega, ↓reduceDIte, show x.val ≠ e₃ - 1 by omega,
      ↓reduceIte]

/-- Explicit 3-cycle in `(singleCycleTriple 7 4 5 6 _).monodromyGroup`. -/
private theorem exists_threeCycle_7_4_5_6 (h : IsGenusZeroSingleCycleData 7 4 5 6) :
    ∃ g ∈ (singleCycleTriple 7 4 5 6 h).monodromyGroup, g.IsThreeCycle := by
  set s := singleCycleTriple 7 4 5 6 h
  have h0 : ∀ x : Fin 7, s.σ0 x = (![1, 6, 2, 3, 4, 0, 5] : Fin 7 → Fin 7) x := by
    intro x; fin_cases x <;> simp [s, singleCycleTriple_σ0_apply]
  have h1i : ∀ x : Fin 7, s.σ1⁻¹ x = (![0, 1, 6, 2, 3, 4, 5] : Fin 7 → Fin 7) x := by
    intro x; fin_cases x <;> simp [s, singleCycleTriple_σ1_inv_apply]
  have hi : ∀ x : Fin 7, s.σinf x = (![5, 0, 1, 2, 3, 4, 6] : Fin 7 → Fin 7) x := by
    intro x; fin_cases x <;> simp [s, singleCycleTriple_σinf_apply]
  let w := s.σ1⁻¹ * s.σ0 * s.σ1⁻¹ * s.σ0 * s.σ1⁻¹ * s.σinf * s.σ0
  have hw_mem : w ∈ s.monodromyGroup :=
    mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (inv_mem s.σ1_mem_monodromyGroup)
      s.σ0_mem_monodromyGroup) (inv_mem s.σ1_mem_monodromyGroup)) s.σ0_mem_monodromyGroup)
      (inv_mem s.σ1_mem_monodromyGroup)) s.σinf_mem_monodromyGroup) s.σ0_mem_monodromyGroup
  have hw_eq : w = swap (0 : Fin 7) 2 * swap 0 5 := by
    ext x
    simp only [w, Perm.mul_apply, h0, h1i, hi]
    fin_cases x <;> rfl
  exact ⟨w, hw_mem, hw_eq ▸ isThreeCycle_swap_mul_swap (by decide) (by decide) (by decide)⟩

/-- Explicit 3-cycle in `(singleCycleTriple 7 5 5 5 _).monodromyGroup`. -/
private theorem exists_threeCycle_7_5_5_5 (h : IsGenusZeroSingleCycleData 7 5 5 5) :
    ∃ g ∈ (singleCycleTriple 7 5 5 5 h).monodromyGroup, g.IsThreeCycle := by
  set s := singleCycleTriple 7 5 5 5 h
  have h0 : ∀ x : Fin 7, s.σ0 x = (![1, 6, 2, 3, 0, 4, 5] : Fin 7 → Fin 7) x := by
    intro x; fin_cases x <;> simp [s, singleCycleTriple_σ0_apply]
  have h1i : ∀ x : Fin 7, s.σ1⁻¹ x = (![0, 1, 6, 2, 3, 4, 5] : Fin 7 → Fin 7) x := by
    intro x; fin_cases x <;> simp [s, singleCycleTriple_σ1_inv_apply]
  have hi : ∀ x : Fin 7, s.σinf x = (![4, 0, 1, 2, 3, 5, 6] : Fin 7 → Fin 7) x := by
    intro x; fin_cases x <;> simp [s, singleCycleTriple_σinf_apply]
  let w := s.σ1⁻¹ * s.σ0 * s.σ0 * s.σ0 * s.σinf * s.σ0 * s.σ0
  have hw_mem : w ∈ s.monodromyGroup :=
    mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (inv_mem s.σ1_mem_monodromyGroup)
      s.σ0_mem_monodromyGroup) s.σ0_mem_monodromyGroup) s.σ0_mem_monodromyGroup)
      s.σinf_mem_monodromyGroup) s.σ0_mem_monodromyGroup) s.σ0_mem_monodromyGroup
  have hw_eq : w = swap (2 : Fin 7) 6 * swap 2 3 := by
    ext x
    simp only [w, Perm.mul_apply, h0, h1i, hi]
    fin_cases x <;> rfl
  exact ⟨w, hw_mem, hw_eq ▸ isThreeCycle_swap_mul_swap (by decide) (by decide) (by decide)⟩

/-- Explicit 3-cycle in `(singleCycleTriple 8 4 6 7 _).monodromyGroup`. -/
private theorem exists_threeCycle_8_4_6_7 (h : IsGenusZeroSingleCycleData 8 4 6 7) :
    ∃ g ∈ (singleCycleTriple 8 4 6 7 h).monodromyGroup, g.IsThreeCycle := by
  set s := singleCycleTriple 8 4 6 7 h
  have h0 : ∀ x : Fin 8, s.σ0 x = (![1, 7, 2, 3, 4, 5, 0, 6] : Fin 8 → Fin 8) x := by
    intro x; fin_cases x <;> simp [s, singleCycleTriple_σ0_apply]
  have h1i : ∀ x : Fin 8, s.σ1⁻¹ x = (![0, 1, 7, 2, 3, 4, 5, 6] : Fin 8 → Fin 8) x := by
    intro x; fin_cases x <;> simp [s, singleCycleTriple_σ1_inv_apply]
  have hi : ∀ x : Fin 8, s.σinf x = (![6, 0, 1, 2, 3, 4, 5, 7] : Fin 8 → Fin 8) x := by
    intro x; fin_cases x <;> simp [s, singleCycleTriple_σinf_apply]
  have hii : ∀ x : Fin 8, s.σinf⁻¹ x = (![1, 2, 3, 4, 5, 6, 0, 7] : Fin 8 → Fin 8) x := by
    intro x; fin_cases x <;> simp [s, singleCycleTriple_σinf_inv_apply]
  let w := s.σinf⁻¹ * s.σinf⁻¹ * s.σ1⁻¹ * s.σinf * s.σinf * s.σ0
  have hw_mem : w ∈ s.monodromyGroup :=
    mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (inv_mem s.σinf_mem_monodromyGroup)
      (inv_mem s.σinf_mem_monodromyGroup)) (inv_mem s.σ1_mem_monodromyGroup))
      s.σinf_mem_monodromyGroup) s.σinf_mem_monodromyGroup) s.σ0_mem_monodromyGroup
  have hw_eq : w = swap (4 : Fin 8) 5 * swap 4 7 := by
    ext x
    simp only [w, Perm.mul_apply, h0, h1i, hi, hii]
    fin_cases x <;> rfl
  exact ⟨w, hw_mem, hw_eq ▸ isThreeCycle_swap_mul_swap (by decide) (by decide) (by decide)⟩

/-- Explicit 3-cycle in `(singleCycleTriple 9 6 6 7 _).monodromyGroup`. -/
private theorem exists_threeCycle_9_6_6_7 (h : IsGenusZeroSingleCycleData 9 6 6 7) :
    ∃ g ∈ (singleCycleTriple 9 6 6 7 h).monodromyGroup, g.IsThreeCycle := by
  set s := singleCycleTriple 9 6 6 7 h
  have h0 : ∀ x : Fin 9, s.σ0 x = (![1, 2, 8, 3, 4, 5, 0, 6, 7] : Fin 9 → Fin 9) x := by
    intro x; fin_cases x <;> simp [s, singleCycleTriple_σ0_apply]
  have h1i : ∀ x : Fin 9, s.σ1⁻¹ x = (![0, 1, 2, 8, 3, 4, 5, 6, 7] : Fin 9 → Fin 9) x := by
    intro x; fin_cases x <;> simp [s, singleCycleTriple_σ1_inv_apply]
  have hi : ∀ x : Fin 9, s.σinf x = (![6, 0, 1, 2, 3, 4, 5, 7, 8] : Fin 9 → Fin 9) x := by
    intro x; fin_cases x <;> simp [s, singleCycleTriple_σinf_apply]
  have hii : ∀ x : Fin 9, s.σinf⁻¹ x = (![1, 2, 3, 4, 5, 6, 0, 7, 8] : Fin 9 → Fin 9) x := by
    intro x; fin_cases x <;> simp [s, singleCycleTriple_σinf_inv_apply]
  let w := s.σinf⁻¹ * s.σinf⁻¹ * s.σinf⁻¹ * s.σ1⁻¹ * s.σinf * s.σinf * s.σinf * s.σ0
  have hw_mem : w ∈ s.monodromyGroup :=
    mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem
      (inv_mem s.σinf_mem_monodromyGroup) (inv_mem s.σinf_mem_monodromyGroup))
      (inv_mem s.σinf_mem_monodromyGroup)) (inv_mem s.σ1_mem_monodromyGroup))
      s.σinf_mem_monodromyGroup) s.σinf_mem_monodromyGroup) s.σinf_mem_monodromyGroup)
      s.σ0_mem_monodromyGroup
  have hw_eq : w = swap (2 : Fin 9) 8 * swap 2 7 := by
    ext x
    simp only [w, Perm.mul_apply, h0, h1i, hi, hii]
    fin_cases x <;> rfl
  exact ⟨w, hw_mem, hw_eq ▸ isThreeCycle_swap_mul_swap (by decide) (by decide) (by decide)⟩

/-- Core monodromy generation theorem for the canonical triple with sorted cycle lengths
`e₁ ≤ e₂ ≤ e₃` and `(d; e₁, e₂, e₃) ≠ (6; 4, 4, 5)`. -/
private theorem alternatingGroup_le_monodromyGroup_singleCycleTriple_sorted
    (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃)
    (h12 : e₁ ≤ e₂) (h23 : e₂ ≤ e₃)
    (hne : ¬ (d = 6 ∧ e₁ = 4 ∧ e₂ = 4 ∧ e₃ = 5)) :
    alternatingGroup (Fin d) ≤ (singleCycleTriple d e₁ e₂ e₃ h).monodromyGroup := by
  set s := singleCycleTriple d e₁ e₂ e₃ h
  have hprim : IsPreprimitive s.monodromyGroup (Fin d) :=
    (isPrimitive_iff _).mp (isPrimitive_singleCycleTriple h)
  have hs := isSingleCycleOfLengths_singleCycleTriple h
  rcases (isSingleCycleOfLengths_iff _ _ _ _).mp hs with ⟨h0c, h0s, -, -, -, -⟩
  have hd := h.three_le_deg
  have h1 := h.two_le_e1; have h2 := h.two_le_e2; have h3 := h.two_le_e3
  have hd1 := h.e1_le_deg; have hd2 := h.e2_le_deg; have hd3 := h.e3_le_deg
  have hsum := h.sum_eq
  -- Case 1: `e₁ = 2` (contains a transposition)
  by_cases he1_2 : e₁ = 2
  · have hswap : s.σ0.IsSwap := card_support_eq_two.mp (h0s.trans he1_2)
    rw [subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hprim s.σ0 hswap s.σ0_mem_monodromyGroup]
    exact le_top
  -- Case 2: `e₁ = 3` (contains a 3-cycle)
  by_cases he1_3 : e₁ = 3
  · have h3c : s.σ0.IsThreeCycle := card_support_eq_three_iff.mp (h0s.trans he1_3)
    exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim h3c
      s.σ0_mem_monodromyGroup
  -- Case 3: `e₃ = d` (`⁅s.σ1, s.σinf⁆` is a 3-cycle)
  by_cases he3_d : e₃ = d
  · have hc := singleCycleTriple_comm_σ1_σinf_of_e3_eq_deg h he3_d
    have hcmem : ⁅s.σ1, s.σinf⁆ ∈ s.monodromyGroup := by
      rw [commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem s.σ1_mem_monodromyGroup s.σinf_mem_monodromyGroup)
        (inv_mem s.σ1_mem_monodromyGroup)) (inv_mem s.σinf_mem_monodromyGroup)
    have h3c : ⁅s.σ1, s.σinf⁆.IsThreeCycle := by
      rw [hc]
      exact isThreeCycle_swap_mul_swap
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega)
    exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim h3c hcmem
  -- Now `4 ≤ e₁ ≤ e₂ ≤ e₃ < d`.
  have he1_lt : e₁ < d := by omega
  have he2_lt : e₂ < d := by omega
  have he3_lt : e₃ < d := by omega
  -- Case 4: `8 ≤ e₃` (conjugate the double transposition `c = ⁅s.σ1, s.σinf⁆` by `s.σinf⁻¹ ^ k`
  -- so the two double transpositions share only `e₃`, whose product squared is a 3-cycle).
  by_cases he3_8 : 8 ≤ e₃
  · set c := ⁅s.σ1, s.σinf⁆
    have hcmem : c ∈ s.monodromyGroup := by
      change ⁅s.σ1, s.σinf⁆ ∈ s.monodromyGroup
      rw [commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem s.σ1_mem_monodromyGroup s.σinf_mem_monodromyGroup)
        (inv_mem s.σ1_mem_monodromyGroup)) (inv_mem s.σinf_mem_monodromyGroup)
    set a := d - e₂
    set b := e₃ - 1
    have hab : 0 < a ∧ a < b ∧ b + 1 < d := by omega
    set u : Fin d := ⟨a - 1, by omega⟩
    set v : Fin d := ⟨a, by omega⟩
    set w : Fin d := ⟨b, by omega⟩
    set z : Fin d := ⟨e₃, he3_lt⟩
    have hc : c = swap u v * swap w z := singleCycleTriple_comm_σ1_σinf_of_lt h he1_lt he2_lt he3_lt
    let S' : Finset (Fin e₃) := {⟨a - 1, by omega⟩, ⟨a, by omega⟩, ⟨b, by omega⟩}
    let bad : Finset (Fin e₃) :=
      insert ⟨0, by omega⟩ (S'.offDiag.image fun p => ⟨(p.2.val + e₃ - p.1.val) % e₃,
        Nat.mod_lt _ (by omega)⟩)
    have hS'_card : S'.card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ (by simp))))
    have hoff_card : S'.offDiag.card ≤ 6 := by
      rw [Finset.offDiag_card]
      rcases Nat.le_iff_lt_or_eq.mp hS'_card with hlt | heq
      · have hle2 : S'.card ≤ 2 := by omega
        have : S'.card * S'.card ≤ 4 := Nat.mul_le_mul hle2 hle2
        omega
      · rw [heq]
    have hbad_lt : bad.card < (Finset.univ : Finset (Fin e₃)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      have h1' : bad.card ≤ (S'.offDiag.image fun p =>
          (⟨(p.2.val + e₃ - p.1.val) % e₃, Nat.mod_lt _ (by omega)⟩ : Fin e₃)).card + 1 :=
        card_insert_le _ _
      have h2' := Finset.card_image_le (f := fun p : Fin e₃ × Fin e₃ =>
        (⟨(p.2.val + e₃ - p.1.val) % e₃, Nat.mod_lt _ (by omega)⟩ : Fin e₃)) (s := S'.offDiag)
      omega
    obtain ⟨k, -, hk_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
    have hk0 : k.val ≠ 0 := fun h0 => hk_not_bad (mem_insert.mpr (Or.inl (Fin.ext h0)))
    have hk_disj : ∀ p q : Fin e₃, p ∈ S' → q ∈ S' → (p.val + k.val) % e₃ ≠ q.val := by
      intro p q hp hq heq
      by_cases hpq : p = q
      · subst hpq
        have hlt : k.val < e₃ := k.isLt
        by_cases hsum' : p.val + k.val < e₃
        · rw [Nat.mod_eq_of_lt hsum'] at heq; omega
        · have : (p.val + k.val) % e₃ = p.val + k.val - e₃ := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      · apply hk_not_bad
        refine mem_insert.mpr (Or.inr (mem_image.mpr ⟨(p, q), mem_offDiag.mpr ⟨hp, hq, hpq⟩, ?_⟩))
        apply Fin.ext
        dsimp only
        by_cases hsum' : p.val + k.val < e₃
        · rw [Nat.mod_eq_of_lt hsum'] at heq
          have : q.val + e₃ - p.val = k.val + e₃ := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
        · have hmod' : (p.val + k.val) % e₃ = p.val + k.val - e₃ := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod'] at heq
          have : q.val + e₃ - p.val = k.val := by omega
          rw [this, Nat.mod_eq_of_lt k.isLt]
    set g : Perm (Fin d) := s.σinf⁻¹ ^ k.val
    have hgmem : g ∈ s.monodromyGroup := pow_mem (inv_mem s.σinf_mem_monodromyGroup) k.val
    set c' : Perm (Fin d) := g * c * g⁻¹
    have hc'mem : c' ∈ s.monodromyGroup := mul_mem (mul_mem hgmem hcmem) (inv_mem hgmem)
    have hgz : g z = z := singleCycleTriple_σinf_inv_pow_apply_ge h k.val z (le_refl _)
    have hgu_lt : (g u).val < e₃ := by
      rw [singleCycleTriple_σinf_inv_pow_apply h k.val u (by simp [u]; omega)]
      exact Nat.mod_lt _ (by omega)
    have hgv_lt : (g v).val < e₃ := by
      rw [singleCycleTriple_σinf_inv_pow_apply h k.val v (by simp [v]; omega)]
      exact Nat.mod_lt _ (by omega)
    have hgw_lt : (g w).val < e₃ := by
      rw [singleCycleTriple_σinf_inv_pow_apply h k.val w (by simp [w]; omega)]
      exact Nat.mod_lt _ (by omega)
    have hdisj : ∀ x ∈ ({u, v, w} : Finset (Fin d)), ∀ y ∈ ({u, v, w} : Finset (Fin d)),
        g x ≠ y := by
      intro x hx y hy heq
      have hxv : x.val < e₃ := by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [u, v, w] <;> omega
      have hyv : y.val < e₃ := by
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> simp [u, v, w] <;> omega
      have hxs : (⟨x.val, hxv⟩ : Fin e₃) ∈ S' := by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [S', u, v, w]
      have hys : (⟨y.val, hyv⟩ : Fin e₃) ∈ S' := by
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> simp [S', u, v, w]
      have hval := congrArg Fin.val heq
      rw [singleCycleTriple_σinf_inv_pow_apply h k.val x hxv] at hval
      exact hk_disj ⟨x.val, hxv⟩ ⟨y.val, hyv⟩ hxs hys hval
    have hconj_swap : ∀ p q : Fin d, g * swap p q * g⁻¹ = swap (g p) (g q) := by
      intro p q
      ext y
      rw [Perm.mul_apply, Perm.mul_apply]
      by_cases hp : y = g p
      · subst hp
        rw [show (g⁻¹ : Perm (Fin d)) (g p) = p from g.symm_apply_apply p,
          swap_apply_left, swap_apply_left]
      · by_cases hq : y = g q
        · subst hq
          rw [show (g⁻¹ : Perm (Fin d)) (g q) = q from g.symm_apply_apply q,
            swap_apply_right, swap_apply_right]
        · have hne1 : g⁻¹ y ≠ p := fun heq => hp (by rw [← heq]; exact (g.apply_symm_apply y).symm)
          have hne2 : g⁻¹ y ≠ q := fun heq => hq (by rw [← heq]; exact (g.apply_symm_apply y).symm)
          rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hp hq]
          exact congrArg Fin.val (g.apply_symm_apply y)
    have hc'eq : c' = swap (g u) (g v) * swap (g w) z := by
      have h1' : c' = (g * swap u v * g⁻¹) * (g * swap w z * g⁻¹) := by
        change g * c * g⁻¹ = _
        rw [hc]; group
      rw [h1', hconj_swap, hconj_swap, hgz]
    have huv : u ≠ v := by simp [Fin.ext_iff, u, v]; omega
    have huw : u ≠ w := by simp [Fin.ext_iff, u, w]; omega
    have huz : u ≠ z := by simp [Fin.ext_iff, u, z]; omega
    have hvw : v ≠ w := by simp [Fin.ext_iff, v, w]; omega
    have hvz : v ≠ z := by simp [Fin.ext_iff, v, z]; omega
    have hwz : w ≠ z := by simp [Fin.ext_iff, w, z]; omega
    have hgu_gw : g u ≠ g w := fun heq => huw (g.injective heq)
    have hgv_gw : g v ≠ g w := fun heq => hvw (g.injective heq)
    have hgu_z : g u ≠ z := fun heq => by have := congrArg Fin.val heq; simp [z] at this; omega
    have hgv_z : g v ≠ z := fun heq => by have := congrArg Fin.val heq; simp [z] at this; omega
    have hgw_z : g w ≠ z := fun heq => by have := congrArg Fin.val heq; simp [z] at this; omega
    have hgu_u : g u ≠ u := hdisj u (by simp) u (by simp)
    have hgu_v : g u ≠ v := hdisj u (by simp) v (by simp)
    have hgu_w : g u ≠ w := hdisj u (by simp) w (by simp)
    have hgv_u : g v ≠ u := hdisj v (by simp) u (by simp)
    have hgv_v : g v ≠ v := hdisj v (by simp) v (by simp)
    have hgv_w : g v ≠ w := hdisj v (by simp) w (by simp)
    have hgw_u : g w ≠ u := hdisj w (by simp) u (by simp)
    have hgw_v : g w ≠ v := hdisj w (by simp) v (by simp)
    have hgw_w : g w ≠ w := hdisj w (by simp) w (by simp)
    have happ : ∀ x, (c * c') x =
        swap u v (swap w z (swap (g u) (g v) (swap (g w) z x))) := fun x => by
      rw [hc, hc'eq]; rfl
    have h_u : (c * c') u = v := by
      rw [happ, swap_apply_of_ne_of_ne hgw_u.symm huz, swap_apply_of_ne_of_ne hgu_u.symm hgv_u.symm,
        swap_apply_of_ne_of_ne huw huz, swap_apply_left]
    have h_v : (c * c') v = u := by
      rw [happ, swap_apply_of_ne_of_ne hgw_v.symm hvz, swap_apply_of_ne_of_ne hgu_v.symm hgv_v.symm,
        swap_apply_of_ne_of_ne hvw hvz, swap_apply_right]
    have h_gu : (c * c') (g u) = g v := by
      rw [happ, swap_apply_of_ne_of_ne hgu_gw hgu_z, swap_apply_left,
        swap_apply_of_ne_of_ne hgv_w hgv_z, swap_apply_of_ne_of_ne hgv_u hgv_v]
    have h_gv : (c * c') (g v) = g u := by
      rw [happ, swap_apply_of_ne_of_ne hgv_gw hgv_z, swap_apply_right,
        swap_apply_of_ne_of_ne hgu_w hgu_z, swap_apply_of_ne_of_ne hgu_u hgu_v]
    have h_w : (c * c') w = z := by
      rw [happ, swap_apply_of_ne_of_ne hgw_w.symm hwz, swap_apply_of_ne_of_ne hgu_w.symm hgv_w.symm,
        swap_apply_left, swap_apply_of_ne_of_ne huz.symm hvz.symm]
    have h_gw : (c * c') (g w) = w := by
      rw [happ, swap_apply_left, swap_apply_of_ne_of_ne hgu_z.symm hgv_z.symm,
        swap_apply_right, swap_apply_of_ne_of_ne huw.symm hvw.symm]
    have h_z : (c * c') z = g w := by
      rw [happ, swap_apply_right, swap_apply_of_ne_of_ne hgu_gw.symm hgv_gw.symm,
        swap_apply_of_ne_of_ne hgw_w hgw_z, swap_apply_of_ne_of_ne hgw_u hgw_v]
    have h3eq : (c * c') ^ 2 = swap z (g w) * swap z w := by
      ext x
      rw [pow_two, Perm.mul_apply]
      by_cases h1x : x = u
      · rw [h1x, h_u, h_v, Perm.mul_apply, swap_apply_of_ne_of_ne huz huw,
          swap_apply_of_ne_of_ne huz hgw_u.symm]
      · by_cases h2x : x = v
        · rw [h2x, h_v, h_u, Perm.mul_apply, swap_apply_of_ne_of_ne hvz hvw,
            swap_apply_of_ne_of_ne hvz hgw_v.symm]
        · by_cases h3x : x = g u
          · rw [h3x, h_gu, h_gv, Perm.mul_apply, swap_apply_of_ne_of_ne hgu_z hgu_w,
              swap_apply_of_ne_of_ne hgu_z hgu_gw]
          · by_cases h4x : x = g v
            · rw [h4x, h_gv, h_gu, Perm.mul_apply, swap_apply_of_ne_of_ne hgv_z hgv_w,
                swap_apply_of_ne_of_ne hgv_z hgv_gw]
            · by_cases h5x : x = w
              · rw [h5x, h_w, h_z, Perm.mul_apply, swap_apply_right, swap_apply_left]
              · by_cases h6x : x = g w
                · rw [h6x, h_gw, h_w, Perm.mul_apply, swap_apply_of_ne_of_ne hgw_z hgw_w,
                    swap_apply_right]
                · by_cases h7x : x = z
                  · rw [h7x, h_z, h_gw, Perm.mul_apply, swap_apply_left,
                      swap_apply_of_ne_of_ne hwz hgw_w.symm]
                  · have h_ox : (c * c') x = x := by
                      rw [happ, swap_apply_of_ne_of_ne h6x h7x, swap_apply_of_ne_of_ne h3x h4x,
                        swap_apply_of_ne_of_ne h5x h7x, swap_apply_of_ne_of_ne h1x h2x]
                    rw [h_ox, h_ox, Perm.mul_apply, swap_apply_of_ne_of_ne h7x h5x,
                      swap_apply_of_ne_of_ne h7x h6x]
    have h3c : ((c * c') ^ 2).IsThreeCycle := by
      rw [h3eq]
      exact isThreeCycle_swap_mul_swap hgw_z.symm hwz.symm hgw_w
    exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim h3c
      (pow_mem (mul_mem hcmem hc'mem) 2)
  -- Case 5: `4 ≤ e₁ ≤ e₂ ≤ e₃ ≤ 7`, `e₃ < d`, `(d; e₁, e₂, e₃) ≠ (6; 4, 4, 5)`.
  have he3_vals : e₃ = 5 ∨ e₃ = 6 ∨ e₃ = 7 := by omega
  have hcases :
      (d = 7 ∧ e₁ = 4 ∧ e₂ = 5 ∧ e₃ = 6) ∨
      (d = 7 ∧ e₁ = 5 ∧ e₂ = 5 ∧ e₃ = 5) ∨
      (d = 8 ∧ e₁ = 4 ∧ e₂ = 6 ∧ e₃ = 7) ∨
      (d = 8 ∧ e₁ = 5 ∧ e₂ = 5 ∧ e₃ = 7) ∨
      (d = 8 ∧ e₁ = 5 ∧ e₂ = 6 ∧ e₃ = 6) ∨
      (d = 9 ∧ e₁ = 5 ∧ e₂ = 7 ∧ e₃ = 7) ∨
      (d = 9 ∧ e₁ = 6 ∧ e₂ = 6 ∧ e₃ = 7) ∨
      (d = 10 ∧ e₁ = 7 ∧ e₂ = 7 ∧ e₃ = 7) := by
    rcases he3_vals with rfl | rfl | rfl
    · have : (d = 6 ∧ e₁ = 4 ∧ e₂ = 4) ∨ (d = 7 ∧ e₁ = 5 ∧ e₂ = 5) := by omega
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact absurd ⟨rfl, rfl, rfl, rfl⟩ hne
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    · have : (d = 7 ∧ e₁ = 4 ∧ e₂ = 5) ∨ (d = 8 ∧ e₁ = 5 ∧ e₂ = 6) := by omega
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))
    · have : (d = 8 ∧ e₁ = 4 ∧ e₂ = 6) ∨ (d = 8 ∧ e₁ = 5 ∧ e₂ = 5) ∨
          (d = 9 ∧ e₁ = 5 ∧ e₂ = 7) ∨ (d = 9 ∧ e₁ = 6 ∧ e₂ = 6) ∨
          (d = 10 ∧ e₁ = 7 ∧ e₂ = 7) := by omega
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))))))
  rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨w, hwm, hw3⟩ := exists_threeCycle_7_4_5_6 h
    exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim hw3 hwm
  · obtain ⟨w, hwm, hw3⟩ := exists_threeCycle_7_5_5_5 h
    exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim hw3 hwm
  · obtain ⟨w, hwm, hw3⟩ := exists_threeCycle_8_4_6_7 h
    exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim hw3 hwm
  · exact TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hprim
      (by decide : Nat.Prime 5) (by simp) h0c h0s s.σ0_mem_monodromyGroup
  · exact TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hprim
      (by decide : Nat.Prime 5) (by simp) h0c h0s s.σ0_mem_monodromyGroup
  · exact TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hprim
      (by decide : Nat.Prime 5) (by simp) h0c h0s s.σ0_mem_monodromyGroup
  · obtain ⟨w, hwm, hw3⟩ := exists_threeCycle_9_6_6_7 h
    exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim hw3 hwm
  · exact TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hprim
      (by decide : Nat.Prime 7) (by simp) h0c h0s s.σ0_mem_monodromyGroup

/-- **Unconditional Jordan alternating-group containment**: for every connected genus-zero
single-cycle permutation triple of type `(d; e₁, e₂, e₃)` other than the degree-`6` exceptional
multiset `{4, 4, 5}`, the monodromy group contains `alternatingGroup (Fin d)`. -/
theorem alternatingGroup_le_monodromyGroup_of_isSingleCycleOfLengths {t : PermutationTriple d}
    (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃)
    (hconn : t.IsConnected) (ht : t.IsSingleCycleOfLengths e₁ e₂ e₃)
    (hne : ¬ (d = 6 ∧ ({e₁, e₂, e₃} : Multiset ℕ) = {4, 4, 5})) :
    alternatingGroup (Fin d) ≤ t.monodromyGroup := by
  have hsorted : ∀ (u : PermutationTriple d) (a b c : ℕ),
      IsGenusZeroSingleCycleData d a b c → u.IsConnected → u.IsSingleCycleOfLengths a b c →
      a ≤ b → b ≤ c → ¬ (d = 6 ∧ ({a, b, c} : Multiset ℕ) = {4, 4, 5}) →
      alternatingGroup (Fin d) ≤ u.monodromyGroup := by
    intro u a b c hu huc hut hab hbc hne'
    have hne_tup : ¬ (d = 6 ∧ a = 4 ∧ b = 4 ∧ c = 5) := by
      rintro ⟨rfl, rfl, rfl, rfl⟩; exact hne' ⟨rfl, rfl⟩
    have hle := alternatingGroup_le_monodromyGroup_singleCycleTriple_sorted hu hab hbc hne_tup
    obtain ⟨τ, hτ⟩ := equivalent_iff_exists_smul_eq.mp (equivalent_singleCycleTriple hu huc hut)
    intro g hg
    have hconj_mem : τ * g * τ⁻¹ ∈ alternatingGroup (Fin d) :=
      alternatingGroup.normal.conj_mem g hg τ
    have hmem_s : τ * g * τ⁻¹ ∈ (τ • u).monodromyGroup := by
      rw [hτ]; exact hle hconj_mem
    rw [monodromyGroup_smul] at hmem_s
    rcases mem_map.mp hmem_s with ⟨x, hx, hxeq⟩
    have hgx : g = x := mul_left_cancel (mul_right_cancel hxeq).symm
    exact hgx ▸ hx
  have hstep1 : ∀ (u : PermutationTriple d) (a b c : ℕ),
      IsGenusZeroSingleCycleData d a b c → u.IsConnected → u.IsSingleCycleOfLengths a b c →
      a ≤ b → ¬ (d = 6 ∧ ({a, b, c} : Multiset ℕ) = {4, 4, 5}) →
      alternatingGroup (Fin d) ≤ u.monodromyGroup := by
    intro u a b c hu huc hut hab hne'
    by_cases hbc : b ≤ c
    · exact hsorted u a b c hu huc hut hab hbc hne'
    · by_cases hac : a ≤ c
      · rw [← monodromyGroup_swap1Inf u]
        exact hsorted (swap1Inf u) a c b hu.swap1Inf ((isConnected_swap1Inf_iff u).mpr huc)
          hut.swap1Inf hac (by omega) (by
            rintro ⟨rfl, hms⟩
            exact hne' ⟨rfl, (congrArg (a ::ₘ ·) (Multiset.cons_swap b c 0)).trans hms⟩)
      · rw [← monodromyGroup_rotInv u]
        exact hsorted (rotInv u) c a b hu.rotInv ((isConnected_rotInv_iff u).mpr huc)
          hut.rotInv (by omega) hab (by
            rintro ⟨rfl, hms⟩
            exact hne' ⟨rfl, ((congrArg (a ::ₘ ·) (Multiset.cons_swap b c 0)).trans
              (Multiset.cons_swap a c {b})).trans hms⟩)
  by_cases h12 : e₁ ≤ e₂
  · exact hstep1 t e₁ e₂ e₃ h hconn ht h12 hne
  · rw [← monodromyGroup_swap01 t]
    exact hstep1 (swap01 t) e₂ e₁ e₃ h.swap01 ((isConnected_swap01_iff t).mpr hconn)
      ht.swap01 (by omega) (by
        rintro ⟨rfl, hms⟩; exact hne ⟨rfl, (Multiset.cons_swap e₁ e₂ {e₃}).trans hms⟩)

/-- Sorted-type specialization of `alternatingGroup_le_monodromyGroup_of_isSingleCycleOfLengths`
for `e₁ ≤ e₂ ≤ e₃` and `(d; e₁, e₂, e₃) ≠ (6; 4, 4, 5)`. -/
theorem alternatingGroup_le_monodromyGroup_of_le {t : PermutationTriple d}
    (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃)
    (hconn : t.IsConnected) (ht : t.IsSingleCycleOfLengths e₁ e₂ e₃)
    (h12 : e₁ ≤ e₂) (h23 : e₂ ≤ e₃)
    (hne : ¬ (d = 6 ∧ e₁ = 4 ∧ e₂ = 4 ∧ e₃ = 5)) :
    alternatingGroup (Fin d) ≤ t.monodromyGroup := by
  refine alternatingGroup_le_monodromyGroup_of_isSingleCycleOfLengths h hconn ht ?_
  rintro ⟨rfl, hms⟩
  have hmem : ∀ x, x ∈ ({e₁, e₂, e₃} : Multiset ℕ) ↔ x ∈ ({4, 4, 5} : Multiset ℕ) := by
    intro x; rw [hms]
  have he1_mem : e₁ ∈ ({4, 4, 5} : Multiset ℕ) := (hmem e₁).mp (by simp)
  have he2_mem : e₂ ∈ ({4, 4, 5} : Multiset ℕ) := (hmem e₂).mp (by simp)
  have he3_mem : e₃ ∈ ({4, 4, 5} : Multiset ℕ) := (hmem e₃).mp (by simp)
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at he1_mem
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at he2_mem
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at he3_mem
  have hsum := h.sum_eq
  exact hne ⟨rfl, by omega, by omega, by omega⟩

/-- **Unconditional 3-cycle existence**: every connected genus-zero single-cycle triple other than
type `(6; {4, 4, 5})` contains a 3-cycle in its monodromy group. -/
theorem exists_isThreeCycle_mem_monodromyGroup {t : PermutationTriple d}
    (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃)
    (hconn : t.IsConnected) (ht : t.IsSingleCycleOfLengths e₁ e₂ e₃)
    (hne : ¬ (d = 6 ∧ ({e₁, e₂, e₃} : Multiset ℕ) = {4, 4, 5})) :
    ∃ g ∈ t.monodromyGroup, g.IsThreeCycle := by
  have hd := h.three_le_deg
  have hle := alternatingGroup_le_monodromyGroup_of_isSingleCycleOfLengths h hconn ht hne
  let g : Perm (Fin d) := swap ⟨0, by omega⟩ ⟨1, by omega⟩ * swap ⟨0, by omega⟩ ⟨2, by omega⟩
  have h3 : g.IsThreeCycle :=
    isThreeCycle_swap_mul_swap (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff])
  exact ⟨g, hle h3.mem_alternatingGroup, h3⟩

/-- **Odd-length alternating monodromy (unconditional)**: if all three cycle lengths `e₁, e₂, e₃`
are odd, then `t.monodromyGroup = alternatingGroup (Fin d)`. (No `(6; 4, 4, 5)` hypothesis is
needed since `4` is even.) -/
theorem monodromyGroup_eq_alternatingGroup_of_odd {t : PermutationTriple d}
    (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃)
    (hconn : t.IsConnected) (ht : t.IsSingleCycleOfLengths e₁ e₂ e₃)
    (hodd1 : Odd e₁) (hodd2 : Odd e₂) (hodd3 : Odd e₃) :
    t.monodromyGroup = alternatingGroup (Fin d) := by
  have hne : ¬ (d = 6 ∧ ({e₁, e₂, e₃} : Multiset ℕ) = {4, 4, 5}) := by
    rintro ⟨-, hms⟩
    have h4 : (4 : ℕ) ∈ ({e₁, e₂, e₃} : Multiset ℕ) := by rw [hms]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h4
    rcases h4 with rfl | rfl | rfl
    · exact absurd hodd1 (by decide)
    · exact absurd hodd2 (by decide)
    · exact absurd hodd3 (by decide)
  have hle := alternatingGroup_le_monodromyGroup_of_isSingleCycleOfLengths h hconn ht hne
  apply le_antisymm _ hle
  rcases (isSingleCycleOfLengths_iff _ _ _ _).mp ht with ⟨h0c, h0s, h1c, h1s, -, -⟩
  rw [← t.closure_pair_eq_monodromyGroup, closure_le]
  rintro g (rfl | rfl)
  · rw [SetLike.mem_coe, mem_alternatingGroup, h0c.sign, h0s]
    rcases hodd1 with ⟨k, rfl⟩
    simp [pow_add, pow_mul]
  · rw [SetLike.mem_coe, mem_alternatingGroup, h1c.sign, h1s]
    rcases hodd2 with ⟨k, rfl⟩
    simp [pow_add, pow_mul]

/-- **Even-length symmetric monodromy**: if at least one cycle length `eᵢ` is even and the type is
not `(6; {4, 4, 5})`, then `t.monodromyGroup = ⊤` (the full symmetric group `Perm (Fin d)`). -/
theorem monodromyGroup_eq_top_of_even {t : PermutationTriple d}
    (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃)
    (hconn : t.IsConnected) (ht : t.IsSingleCycleOfLengths e₁ e₂ e₃)
    (heven : Even e₁ ∨ Even e₂ ∨ Even e₃)
    (hne : ¬ (d = 6 ∧ ({e₁, e₂, e₃} : Multiset ℕ) = {4, 4, 5})) :
    t.monodromyGroup = ⊤ := by
  have hle := alternatingGroup_le_monodromyGroup_of_isSingleCycleOfLengths h hconn ht hne
  rcases (isSingleCycleOfLengths_iff _ _ _ _).mp ht with ⟨h0c, h0s, h1c, h1s, hic, his⟩
  have hex_odd_perm : ∃ g ∈ t.monodromyGroup, Perm.sign g = -1 := by
    rcases heven with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨t.σ0, t.σ0_mem_monodromyGroup, ?_⟩
      rw [h0c.sign, h0s, hk, ← two_mul, pow_mul]; simp
    · refine ⟨t.σ1, t.σ1_mem_monodromyGroup, ?_⟩
      rw [h1c.sign, h1s, hk, ← two_mul, pow_mul]; simp
    · refine ⟨t.σinf, t.σinf_mem_monodromyGroup, ?_⟩
      rw [hic.sign, his, hk, ← two_mul, pow_mul]; simp
  obtain ⟨g, hg, hgsign⟩ := hex_odd_perm
  rw [eq_top_iff]
  intro σ _
  rcases Int.units_eq_one_or (Perm.sign σ) with h1 | hm1
  · exact hle (mem_alternatingGroup.mpr h1)
  · have hprod : g⁻¹ * σ ∈ alternatingGroup (Fin d) := by
      rw [mem_alternatingGroup, map_mul, map_inv, hgsign, hm1]; decide
    have := mul_mem hg (hle hprod)
    simpa [mul_assoc] using this

/-- **Jordan alternating/symmetric dichotomy**: for every connected genus-zero single-cycle triple
other than type `(6; {4, 4, 5})`, the monodromy group is either `alternatingGroup (Fin d)` (when
all three cycle lengths are odd) or `⊤` (when at least one cycle length is even). -/
theorem monodromyGroup_dichotomy {t : PermutationTriple d}
    (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃)
    (hconn : t.IsConnected) (ht : t.IsSingleCycleOfLengths e₁ e₂ e₃)
    (hne : ¬ (d = 6 ∧ ({e₁, e₂, e₃} : Multiset ℕ) = {4, 4, 5})) :
    t.monodromyGroup = alternatingGroup (Fin d) ∨ t.monodromyGroup = ⊤ := by
  by_cases heven : Even e₁ ∨ Even e₂ ∨ Even e₃
  · exact Or.inr (monodromyGroup_eq_top_of_even h hconn ht heven hne)
  · push Not at heven
    exact Or.inl (monodromyGroup_eq_alternatingGroup_of_odd h hconn ht
      heven.1 heven.2.1 heven.2.2)

end MonodromyGeneration

/-! ### Normal closure of the iterated commutator -/

section NormalClosure

variable {n d e₁ e₂ e₃ : ℕ}

/-- The normal closure of `t.iteratedCommutator` in `t.monodromyGroup`, viewed as a subgroup of
`Perm (Fin n)`. -/
def iteratedCommutatorNormalClosure (t : PermutationTriple n) : Subgroup (Perm (Fin n)) :=
  (Subgroup.normalClosure
    ({⟨t.iteratedCommutator, t.iteratedCommutator_mem_monodromyGroup⟩} :
      Set t.monodromyGroup)).map t.monodromyGroup.subtype

/-- Definitional unfolding of `iteratedCommutatorNormalClosure`. -/
theorem iteratedCommutatorNormalClosure_def (t : PermutationTriple n) :
    t.iteratedCommutatorNormalClosure =
      (Subgroup.normalClosure
        ({⟨t.iteratedCommutator, t.iteratedCommutator_mem_monodromyGroup⟩} :
          Set t.monodromyGroup)).map t.monodromyGroup.subtype := by
  rfl

/-- `t.iteratedCommutatorNormalClosure` equals the subgroup of `Perm (Fin n)` generated by all
`t.monodromyGroup`-conjugates of `t.iteratedCommutator`. -/
theorem iteratedCommutatorNormalClosure_eq_closure_conjugates (t : PermutationTriple n) :
    t.iteratedCommutatorNormalClosure =
      Subgroup.closure {σ : Perm (Fin n) | ∃ g ∈ t.monodromyGroup,
        σ = g * t.iteratedCommutator * g⁻¹} := by
  rw [iteratedCommutatorNormalClosure, Subgroup.normalClosure, MonoidHom.map_closure]
  congr 1
  ext σ
  simp only [Set.mem_image, Set.mem_ofPred_eq, Subgroup.coe_subtype, Group.mem_conjugatesOfSet_iff,
    Set.mem_singleton_iff, exists_eq_left]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases isConj_iff.mp hx with ⟨g, rfl⟩
    exact ⟨g.1, g.2, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨⟨g, hg⟩ * ⟨t.iteratedCommutator, t.iteratedCommutator_mem_monodromyGroup⟩ *
      ⟨g, hg⟩⁻¹, isConj_iff.mpr ⟨⟨g, hg⟩, rfl⟩, rfl⟩

/-- `t.iteratedCommutator` belongs to `t.iteratedCommutatorNormalClosure`. -/
theorem iteratedCommutator_mem_iteratedCommutatorNormalClosure (t : PermutationTriple n) :
    t.iteratedCommutator ∈ t.iteratedCommutatorNormalClosure := by
  rw [iteratedCommutatorNormalClosure_eq_closure_conjugates]
  exact subset_closure ⟨1, one_mem _, by simp⟩

/-- `t.iteratedCommutatorNormalClosure` is contained in `t.monodromyGroup`. -/
theorem iteratedCommutatorNormalClosure_le_monodromyGroup (t : PermutationTriple n) :
    t.iteratedCommutatorNormalClosure ≤ t.monodromyGroup := by
  rw [iteratedCommutatorNormalClosure_eq_closure_conjugates, closure_le]
  rintro σ ⟨g, hg, rfl⟩
  exact mul_mem (mul_mem hg t.iteratedCommutator_mem_monodromyGroup) (inv_mem hg)

/-- `t.iteratedCommutatorNormalClosure` is always contained in `alternatingGroup (Fin n)`. -/
theorem iteratedCommutatorNormalClosure_le_alternatingGroup (t : PermutationTriple n) :
    t.iteratedCommutatorNormalClosure ≤ alternatingGroup (Fin n) := by
  rw [iteratedCommutatorNormalClosure_eq_closure_conjugates, closure_le]
  rintro σ ⟨g, -, rfl⟩
  exact alternatingGroup.normal.conj_mem _ t.iteratedCommutator_mem_alternatingGroup g

/-- `t.iteratedCommutatorNormalClosure` is closed under conjugation by elements of
`t.monodromyGroup`. -/
theorem conj_mem_iteratedCommutatorNormalClosure {t : PermutationTriple n}
    {g x : Perm (Fin n)} (hg : g ∈ t.monodromyGroup)
    (hx : x ∈ t.iteratedCommutatorNormalClosure) :
    g * x * g⁻¹ ∈ t.iteratedCommutatorNormalClosure := by
  rw [iteratedCommutatorNormalClosure] at hx ⊢
  rcases mem_map.mp hx with ⟨y, hy, rfl⟩
  refine mem_map.mpr ⟨⟨g, hg⟩ * y * ⟨g, hg⟩⁻¹, ?_, rfl⟩
  exact Subgroup.normalClosure_normal.conj_mem y hy ⟨g, hg⟩

/-- Sheet relabeling conjugates `t.iteratedCommutatorNormalClosure`. -/
@[simp] theorem iteratedCommutatorNormalClosure_smul (τ : Perm (Fin n)) (t : PermutationTriple n) :
    (τ • t).iteratedCommutatorNormalClosure =
      t.iteratedCommutatorNormalClosure.map (MulAut.conj τ).toMonoidHom := by
  rw [iteratedCommutatorNormalClosure_eq_closure_conjugates,
    iteratedCommutatorNormalClosure_eq_closure_conjugates, MonoidHom.map_closure]
  congr 1
  ext σ
  simp only [Set.mem_ofPred_eq, Set.mem_image, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    iteratedCommutator_smul, monodromyGroup_smul, Subgroup.mem_map]
  constructor
  · rintro ⟨g, ⟨h, hh, rfl⟩, rfl⟩
    refine ⟨h * t.iteratedCommutator * h⁻¹, ⟨h, hh, rfl⟩, ?_⟩
    group
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    refine ⟨τ * h * τ⁻¹, ⟨h, hh, rfl⟩, ?_⟩
    group

/-- Helper identifying a commutator `⁅a, b⁆ = r` without expanding inverses: it suffices to check
`a * b = r * b * a`. -/
private theorem commutator_eq_of_mul_eq {G : Type*} [Group G] {a b r : G}
    (h : a * b = r * b * a) : ⁅a, b⁆ = r := by
  rw [commutatorElement_def, h]
  group

/-- **Unconditional normal closure theorem**: for any connected genus-zero single-cycle permutation
triple of type `(d; e₁, e₂, e₃)` with `(d, e₁) ≠ (3, 3)`, `(d, e₁) ≠ (4, 3)`, and
`¬ (d = 6 ∧ {e₁, e₂, e₃} = {4, 4, 5})`, the normal closure of `t.iteratedCommutator` in
`t.monodromyGroup` equals `alternatingGroup (Fin d)`. -/
theorem iteratedCommutatorNormalClosure_eq_alternatingGroup {t : PermutationTriple d}
    (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃)
    (hconn : t.IsConnected) (ht : t.IsSingleCycleOfLengths e₁ e₂ e₃)
    (h3 : ¬ (d = 3 ∧ e₁ = 3)) (h4 : ¬ (d = 4 ∧ e₁ = 3))
    (h6 : ¬ (d = 6 ∧ ({e₁, e₂, e₃} : Multiset ℕ) = {4, 4, 5})) :
    t.iteratedCommutatorNormalClosure = alternatingGroup (Fin d) := by
  have hd := h.three_le_deg
  have hle_alt := t.iteratedCommutatorNormalClosure_le_alternatingGroup
  have halt_le_mon := alternatingGroup_le_monodromyGroup_of_isSingleCycleOfLengths h hconn ht h6
  have hne1 : t.iteratedCommutator ≠ 1 :=
    (iteratedCommutator_ne_one_iff h hconn ht).mpr h3
  have hmem_N := t.iteratedCommutator_mem_iteratedCommutatorNormalClosure
  -- Case 1: `d ≥ 5`, where `alternatingGroup (Fin d)` is simple.
  by_cases hd5 : 5 ≤ d
  · let K : Subgroup (alternatingGroup (Fin d)) :=
      t.iteratedCommutatorNormalClosure.comap (alternatingGroup (Fin d)).subtype
    have hKnorm : K.Normal :=
      ⟨fun x hx g => conj_mem_iteratedCommutatorNormalClosure (halt_le_mon g.2) hx⟩
    have hK_ne_bot : K ≠ ⊥ := by
      intro hbot
      have hmemK : (⟨t.iteratedCommutator, t.iteratedCommutator_mem_alternatingGroup⟩ :
          alternatingGroup (Fin d)) ∈ K := hmem_N
      rw [hbot, mem_bot] at hmemK
      exact hne1 (congrArg Subtype.val hmemK)
    have hK_top : K = ⊤ :=
      (alternatingGroup.normal_subgroup_eq_bot_or_eq_top
        (by simpa using hd5)).resolve_left hK_ne_bot
    apply le_antisymm hle_alt
    intro g hg
    have : (⟨g, hg⟩ : alternatingGroup (Fin d)) ∈ K := by rw [hK_top]; trivial
    exact this
  -- Case 2: `d = 3`, where `|A₃| = 3` is prime and `t.iteratedCommutator ≠ 1`.
  by_cases hd3 : d = 3
  · subst hd3
    apply le_antisymm hle_alt
    have hcard_alt : Nat.card (alternatingGroup (Fin 3)) = 3 := by
      rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; decide
    have hdvd : Nat.card t.iteratedCommutatorNormalClosure ∣ 3 := by
      have hdvd' := Subgroup.card_dvd_of_le hle_alt
      rwa [hcard_alt] at hdvd'
    have hgt1 : 1 < Nat.card t.iteratedCommutatorNormalClosure := by
      have : Nontrivial t.iteratedCommutatorNormalClosure :=
        ⟨⟨⟨t.iteratedCommutator, hmem_N⟩, 1, fun heq => hne1 (congrArg Subtype.val heq)⟩⟩
      exact Finite.one_lt_card
    have hcard_N : Nat.card t.iteratedCommutatorNormalClosure = 3 := by
      rcases Nat.prime_three.eq_one_or_self_of_dvd _ hdvd with h1' | h3'
      · omega
      · exact h3'
    have hcard_eq : Nat.card t.iteratedCommutatorNormalClosure =
        Nat.card (alternatingGroup (Fin 3)) := by rw [hcard_N, hcard_alt]
    exact (Subgroup.eq_of_le_of_card_ge hle_alt (by simpa [Nat.card_eq_fintype_card] using
      hcard_eq.ge)).symm.le
  -- Case 3: `d = 4` with `e₁ ≠ 3`.
  have hd4 : d = 4 := by omega
  subst hd4
  obtain ⟨τ, hτ⟩ := equivalent_iff_exists_smul_eq.mp (equivalent_singleCycleTriple h hconn ht)
  suffices hs : (singleCycleTriple 4 e₁ e₂ e₃ h).iteratedCommutatorNormalClosure =
      alternatingGroup (Fin 4) by
    have hmap : (τ • t).iteratedCommutatorNormalClosure = alternatingGroup (Fin 4) := hτ ▸ hs
    rw [iteratedCommutatorNormalClosure_smul] at hmap
    apply le_antisymm hle_alt
    intro g hg
    have hconj : τ * g * τ⁻¹ ∈
        t.iteratedCommutatorNormalClosure.map (MulAut.conj τ).toMonoidHom := by
      rw [hmap]; exact alternatingGroup.normal.conj_mem g hg τ
    rcases mem_map.mp hconj with ⟨x, hx, hxeq⟩
    have hgx : g = x := mul_left_cancel (mul_right_cancel hxeq).symm
    exact hgx ▸ hx
  have h1 := h.two_le_e1; have h2 := h.two_le_e2; have h3' := h.two_le_e3
  have hd1 := h.e1_le_deg; have hd2 := h.e2_le_deg; have hd3' := h.e3_le_deg
  have hsum := h.sum_eq
  have he1_ne3 : e₁ ≠ 3 := fun he => h4 ⟨rfl, he⟩
  have h4cases :
      (e₁ = 2 ∧ e₂ = 3 ∧ e₃ = 4) ∨
      (e₁ = 2 ∧ e₂ = 4 ∧ e₃ = 3) ∨
      (e₁ = 4 ∧ e₂ = 2 ∧ e₃ = 3) ∨
      (e₁ = 4 ∧ e₂ = 3 ∧ e₃ = 2) := by
    omega
  set s := singleCycleTriple 4 e₁ e₂ e₃ h
  have hs_top : s.monodromyGroup = ⊤ := by
    refine monodromyGroup_eq_top_of_even h (isConnected_singleCycleTriple h)
      (isSingleCycleOfLengths_singleCycleTriple h) ?_ (by simp)
    rcases h4cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inl ⟨2, rfl⟩
    · exact Or.inl ⟨2, rfl⟩
  have hs_3cycle : s.iteratedCommutator.IsThreeCycle := by
    rcases h4cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hc := singleCycleTriple_comm_σ1_σinf_of_e3_eq_deg h rfl
      have h0 : ∀ x : Fin 4, s.σ0 x = (![3, 1, 2, 0] : Fin 4 → Fin 4) x := fun x => by
        fin_cases x <;> simp [s, singleCycleTriple_σ0_apply]
      have hcm : ⁅s.σ1, s.σinf⁆ = swap (0 : Fin 4) 1 * swap 0 3 := by rw [hc]; rfl
      have heq : s.iteratedCommutator = swap (0 : Fin 4) 1 * swap 0 3 := by
        rw [iteratedCommutator_def, hcm]
        refine commutator_eq_of_mul_eq ?_
        ext x; simp only [Perm.mul_apply, h0]; fin_cases x <;> rfl
      exact heq ▸ isThreeCycle_swap_mul_swap (by decide) (by decide) (by decide)
    · have hc := singleCycleTriple_comm_σ1_σinf_of_e2_eq_deg h rfl
      have h0 : ∀ x : Fin 4, s.σ0 x = (![0, 1, 3, 2] : Fin 4 → Fin 4) x := fun x => by
        fin_cases x <;> simp [s, singleCycleTriple_σ0_apply]
      have hcm : ⁅s.σ1, s.σinf⁆ = swap (0 : Fin 4) 2 * swap 0 3 := by rw [hc]; rfl
      have heq : s.iteratedCommutator = swap (0 : Fin 4) 2 * swap 0 3 := by
        rw [iteratedCommutator_def, hcm]
        refine commutator_eq_of_mul_eq ?_
        ext x; simp only [Perm.mul_apply, h0]; fin_cases x <;> rfl
      exact heq ▸ isThreeCycle_swap_mul_swap (by decide) (by decide) (by decide)
    · have hc := singleCycleTriple_comm_σ1_σinf_of_e1_eq_deg h rfl
      have h0 : ∀ x : Fin 4, s.σ0 x = (![1, 3, 0, 2] : Fin 4 → Fin 4) x := fun x => by
        fin_cases x <;> simp [s, singleCycleTriple_σ0_apply]
      have hcm : ⁅s.σ1, s.σinf⁆ = swap (1 : Fin 4) 3 * swap 1 2 := by rw [hc]; rfl
      have heq : s.iteratedCommutator = swap (0 : Fin 4) 1 * swap 0 2 := by
        rw [iteratedCommutator_def, hcm]
        refine commutator_eq_of_mul_eq ?_
        ext x; simp only [Perm.mul_apply, h0]; fin_cases x <;> rfl
      exact heq ▸ isThreeCycle_swap_mul_swap (by decide) (by decide) (by decide)
    · have hc := singleCycleTriple_comm_σ1_σinf_of_e1_eq_deg h rfl
      have h0 : ∀ x : Fin 4, s.σ0 x = (![3, 0, 1, 2] : Fin 4 → Fin 4) x := fun x => by
        fin_cases x <;> simp [s, singleCycleTriple_σ0_apply]
      have hcm : ⁅s.σ1, s.σinf⁆ = swap (0 : Fin 4) 2 * swap 0 1 := by rw [hc]; rfl
      have heq : s.iteratedCommutator = swap (0 : Fin 4) 3 * swap 0 2 := by
        rw [iteratedCommutator_def, hcm]
        refine commutator_eq_of_mul_eq ?_
        ext x; simp only [Perm.mul_apply, h0]; fin_cases x <;> rfl
      exact heq ▸ isThreeCycle_swap_mul_swap (by decide) (by decide) (by decide)
  apply le_antisymm s.iteratedCommutatorNormalClosure_le_alternatingGroup
  rw [← Equiv.Perm.closure_three_cycles_eq_alternating, closure_le]
  intro σ hσ
  have hconj : IsConj s.iteratedCommutator σ :=
    isConj_iff_cycleType_eq.mpr (hs_3cycle.trans hσ.symm)
  rcases isConj_iff.mp hconj with ⟨g, rfl⟩
  exact conj_mem_iteratedCommutatorNormalClosure (by rw [hs_top]; trivial)
    s.iteratedCommutator_mem_iteratedCommutatorNormalClosure

/-- **Sorted-type normal closure theorem**: under the standard sorted convention `e₁ ≤ e₂ ≤ e₃`,
the normal closure of `t.iteratedCommutator` in `t.monodromyGroup` equals `alternatingGroup (Fin d)`
for every connected genus-zero single-cycle triple of type `(d; e₁, e₂, e₃) ∉ {(4; 3, 3, 3),
(6; 4, 4, 5)}`. -/
theorem iteratedCommutatorNormalClosure_eq_alternatingGroup_of_le {t : PermutationTriple d}
    (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃)
    (hconn : t.IsConnected) (ht : t.IsSingleCycleOfLengths e₁ e₂ e₃)
    (h12 : e₁ ≤ e₂) (h23 : e₂ ≤ e₃)
    (hne4 : ¬ (d = 4 ∧ e₁ = 3 ∧ e₂ = 3 ∧ e₃ = 3))
    (hne6 : ¬ (d = 6 ∧ e₁ = 4 ∧ e₂ = 4 ∧ e₃ = 5)) :
    t.iteratedCommutatorNormalClosure = alternatingGroup (Fin d) := by
  have hsum := h.sum_eq
  refine iteratedCommutatorNormalClosure_eq_alternatingGroup h hconn ht ?_ ?_ ?_
  · rintro ⟨rfl, rfl⟩; omega
  · rintro ⟨rfl, rfl⟩; exact hne4 ⟨rfl, rfl, by omega, by omega⟩
  · rintro ⟨rfl, hms⟩
    have hmem : ∀ x, x ∈ ({e₁, e₂, e₃} : Multiset ℕ) ↔ x ∈ ({4, 4, 5} : Multiset ℕ) := by
      intro x; rw [hms]
    have he1_mem : e₁ ∈ ({4, 4, 5} : Multiset ℕ) := (hmem e₁).mp (by simp)
    have he2_mem : e₂ ∈ ({4, 4, 5} : Multiset ℕ) := (hmem e₂).mp (by simp)
    have he3_mem : e₃ ∈ ({4, 4, 5} : Multiset ℕ) := (hmem e₃).mp (by simp)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at he1_mem
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at he2_mem
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at he3_mem
    exact hne6 ⟨rfl, by omega, by omega, by omega⟩

/-- **Opposite-convention normal closure**: the subgroup generated by all `t.monodromyGroup`-
conjugates of `⁅t.σ0⁻¹, ⁅t.σ1⁻¹, t.σinf⁻¹⁆⁆` coincides identically with
`t.iteratedCommutatorNormalClosure`. -/
theorem closure_conjugates_oppositeConvention_eq (t : PermutationTriple n) :
    Subgroup.closure {σ : Perm (Fin n) | ∃ g ∈ t.monodromyGroup,
      σ = g * ⁅t.σ0⁻¹, ⁅t.σ1⁻¹, t.σinf⁻¹⁆⁆ * g⁻¹} = t.iteratedCommutatorNormalClosure := by
  rw [iteratedCommutatorNormalClosure_eq_closure_conjugates]
  apply le_antisymm <;> rw [closure_le]
  · rintro σ ⟨g, hg, rfl⟩
    rw [iteratedCommutator_equivOppositeConvention]
    have : g * t.iteratedCommutator⁻¹ * g⁻¹ = (g * t.iteratedCommutator * g⁻¹)⁻¹ := by group
    rw [this]
    exact inv_mem (subset_closure ⟨g, hg, rfl⟩)
  · rintro σ ⟨g, hg, rfl⟩
    have : g * t.iteratedCommutator * g⁻¹ =
        (g * ⁅t.σ0⁻¹, ⁅t.σ1⁻¹, t.σinf⁻¹⁆⁆ * g⁻¹)⁻¹ := by
      rw [iteratedCommutator_equivOppositeConvention]; group
    rw [this]
    exact inv_mem (subset_closure ⟨g, hg, rfl⟩)

/-- **Reversed-order normal closure**: the subgroup generated by all `t.monodromyGroup`-conjugates
of `⁅t.σinf, ⁅t.σ1, t.σ0⁆⁆` equals `t.reverse.iteratedCommutatorNormalClosure`. -/
theorem closure_conjugates_σinf_σ1_σ0_eq (t : PermutationTriple n) :
    Subgroup.closure {σ : Perm (Fin n) | ∃ g ∈ t.monodromyGroup,
      σ = g * ⁅t.σinf, ⁅t.σ1, t.σ0⁆⁆ * g⁻¹} = t.reverse.iteratedCommutatorNormalClosure := by
  simpa only [monodromyGroup_reverse, reverse_σ0, reverse_σ1, reverse_σinf, inv_inv] using
    closure_conjugates_oppositeConvention_eq t.reverse

end NormalClosure

end PermutationTriple

end TauCeti

module

public import PaperLib.Combinatorics.PermutationTriple.SingleCycle.Basic
import TauCeti.GroupTheory.Perm.Cycle.Power

/-!
# Support Intersection and Weak Rigidity of Genus-Zero Single-Cycle Triples

This module proves that any connected genus-zero single-cycle permutation triple of type
`(d; e₁, e₂, e₃)` has a unique common moved sheet across `σ0`, `σ1`, and `σinf`, and is
simultaneously conjugate (`Equivalent`) to the canonical Liu–Osserman generating triple
`singleCycleTriple d e₁ e₂ e₃ h` (Liu–Osserman weak rigidity).

## Main declarations

* `TauCeti.PermutationTriple.support_σ0_union_σ1_eq_univ`,
  `TauCeti.PermutationTriple.support_σ1_union_σinf_eq_univ`,
  `TauCeti.PermutationTriple.support_σ0_union_σinf_eq_univ`: pairwise support covering in any
  connected permutation triple of degree `d ≥ 2`.
* `TauCeti.PermutationTriple.card_support_triple_inter`: the intersection of the three supports
  has cardinality `1`.
* `TauCeti.PermutationTriple.equivalent_singleCycleTriple`,
  `TauCeti.PermutationTriple.equivalent_of_isSingleCycleOfLengths`: simultaneous conjugacy
  (weak rigidity) of connected genus-zero single-cycle triples of given lengths `(e₁, e₂, e₃)`.
-/

public section

namespace TauCeti

namespace PermutationTriple

open Equiv Equiv.Perm Finset

private theorem card_filter_lt (d m : ℕ) (hm : m ≤ d) :
    (Finset.univ.filter (fun x : Fin d => x.val < m)).card = m := by
  let f : Fin m → Fin d := fun i => ⟨i.val, by omega⟩
  have hcard : (Finset.univ : Finset (Fin m)).card =
      (Finset.univ.filter (fun x : Fin d => x.val < m)).card := by
    refine Finset.card_bij (fun i _ => f i) (fun i _ => by simp [f, i.isLt])
      (fun i _ j _ hij => Fin.ext (by simpa [f] using congrArg Fin.val hij)) ?_
    intro x hx
    rw [mem_filter] at hx
    exact ⟨⟨x.val, hx.2⟩, mem_univ _, Fin.ext rfl⟩
  simpa using hcard.symm

/-! ### Support triple intersection and simultaneous conjugacy (weak rigidity) -/

section WeakRigidity

variable {d e₁ e₂ e₃ : ℕ}

/-- In a connected triple of degree `d ≥ 2`, the supports of `σ0` and `σ1` cover `Fin d`. -/
theorem support_σ0_union_σ1_eq_univ {t : PermutationTriple d} (hconn : t.IsConnected)
    (hd : 2 ≤ d) :
    t.σ0.support ∪ t.σ1.support = Finset.univ := by
  ext x
  simp only [mem_union, mem_support, mem_univ, iff_true]
  by_contra hfix
  push Not at hfix
  have hconst : ∀ g ∈ t.monodromyGroup, (g x = x) = (x = x) := fun g hg =>
    t.apply_eq_of_mem_monodromyGroup (f := fun y => y = x)
      (fun y => propext ⟨fun h => t.σ0.injective (h.trans hfix.1.symm), fun h => h ▸ hfix.1⟩)
      (fun y => propext ⟨fun h => t.σ1.injective (h.trans hfix.2.symm), fun h => h ▸ hfix.2⟩)
      hg x
  obtain ⟨y, hy⟩ : ∃ y : Fin d, y ≠ x := by
    by_cases hx : x.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
  obtain ⟨g, hg⟩ := hconn.isPretransitive.exists_smul_eq x y
  have hgx : (g : Perm (Fin d)) x = x := by
    simpa using hconst g.1 g.2
  exact hy (hg.symm.trans hgx)

/-- In a connected triple of degree `d ≥ 2`, the supports of `σ1` and `σinf` cover `Fin d`. -/
theorem support_σ1_union_σinf_eq_univ {t : PermutationTriple d} (hconn : t.IsConnected)
    (hd : 2 ≤ d) :
    t.σ1.support ∪ t.σinf.support = Finset.univ := by
  have hrot : t.rot.IsConnected := (isConnected_rot_iff t).mpr hconn
  simpa [rot_σ0, rot_σ1] using support_σ0_union_σ1_eq_univ hrot hd

/-- In a connected triple of degree `d ≥ 2`, the supports of `σ0` and `σinf` cover `Fin d`. -/
theorem support_σ0_union_σinf_eq_univ {t : PermutationTriple d} (hconn : t.IsConnected)
    (hd : 2 ≤ d) :
    t.σ0.support ∪ t.σinf.support = Finset.univ := by
  have hrot : t.rot.rot.IsConnected :=
    (isConnected_rot_iff _).mpr ((isConnected_rot_iff t).mpr hconn)
  simpa [rot_σ0, rot_σ1, Finset.union_comm] using support_σ0_union_σ1_eq_univ hrot hd

private theorem compl_support_σ0_subset_inter {t : PermutationTriple d}
    (hconn : t.IsConnected) (hd : 2 ≤ d) :
    t.σ0.supportᶜ ⊆ t.σ1.support ∩ t.σinf.support := by
  intro x hx
  rw [mem_compl, mem_support, not_ne_iff] at hx
  have h1 : x ∈ t.σ1.support := by
    have hu := support_σ0_union_σ1_eq_univ hconn hd
    have hmem : x ∈ t.σ0.support ∪ t.σ1.support := by rw [hu]; exact mem_univ x
    rcases mem_union.mp hmem with h0 | h1
    · exact absurd hx (mem_support.mp h0)
    · exact h1
  have hinf : x ∈ t.σinf.support := by
    have hu := support_σ0_union_σinf_eq_univ hconn hd
    have hmem : x ∈ t.σ0.support ∪ t.σinf.support := by rw [hu]; exact mem_univ x
    rcases mem_union.mp hmem with h0 | hinf
    · exact absurd hx (mem_support.mp h0)
    · exact hinf
  exact mem_inter.mpr ⟨h1, hinf⟩

/-- **Support triple intersection**: in any connected genus-zero single-cycle permutation triple,
the intersection of the supports of `σ0`, `σ1`, and `σinf` has cardinality `1`. -/
theorem card_support_triple_inter {t : PermutationTriple d}
    (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃) (hconn : t.IsConnected)
    (ht : t.IsSingleCycleOfLengths e₁ e₂ e₃) :
    (t.σ0.support ∩ t.σ1.support ∩ t.σinf.support).card = 1 := by
  have hd := h.three_le_deg
  have hsum := h.sum_eq
  rcases (isSingleCycleOfLengths_iff _ _ _ _).mp ht with ⟨_, h0s, _, h1s, _, his⟩
  have hunion : t.σ1.support ∪ t.σinf.support = Finset.univ :=
    support_σ1_union_σinf_eq_univ hconn (by omega)
  have hinter_card : (t.σ1.support ∩ t.σinf.support).card = d + 1 - e₁ := by
    have hiu := Finset.card_union_add_card_inter t.σ1.support t.σinf.support
    rw [hunion, Finset.card_univ, Fintype.card_fin, h1s, his] at hiu
    omega
  have hsub : t.σ0.supportᶜ ⊆ t.σ1.support ∩ t.σinf.support :=
    compl_support_σ0_subset_inter hconn (by omega)
  have hsdiff : (t.σ1.support ∩ t.σinf.support) \ t.σ0.supportᶜ =
      t.σ0.support ∩ t.σ1.support ∩ t.σinf.support := by
    ext x; simp [and_left_comm, and_comm]
  rw [← hsdiff, Finset.card_sdiff_of_subset hsub, hinter_card, Finset.card_compl,
    Fintype.card_fin, h0s]
  have := h.e1_le_deg
  omega

private theorem pow_injective_of_isCycle {σ : Perm (Fin d)} (hσ : σ.IsCycle) {x : Fin d}
    (hx : x ∈ σ.support) {i j : ℕ} (hi : i < σ.support.card) (hj : j < σ.support.card)
    (hij : (σ ^ i) x = (σ ^ j) x) : i = j := by
  wlog hle : i ≤ j generalizing i j
  · exact (this hj hi hij.symm (le_of_not_ge hle)).symm
  have hdiff : (σ ^ (j - i)) x = x := by
    have h1 : (σ ^ i) ((σ ^ (j - i)) x) = (σ ^ i) x := by
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle, hij]
    exact (σ ^ i).injective h1
  have hdvd : σ.support.card ∣ j - i := by
    rw [← hσ.orderOf]
    exact (hσ.pow_apply_eq_self_iff (mem_support.mp hx)).mp hdiff
  have hlt : j - i < σ.support.card := by omega
  have hzero : j - i = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  omega

private theorem inv_pow_mem_inter_of_isSingleCycle {t : PermutationTriple d}
    (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃) (hconn : t.IsConnected)
    (ht : t.IsSingleCycleOfLengths e₁ e₂ e₃) {x₀ : Fin d}
    (hx₀ : t.σ0.support ∩ t.σ1.support ∩ t.σinf.support = {x₀}) :
    ∀ k : ℕ, k ≤ d - e₁ →
      (t.σ1⁻¹ ^ k) x₀ ∈ t.σ1.support ∩ t.σinf.support ∧
        (t.σinf ^ k) x₀ = (t.σ1⁻¹ ^ k) x₀ := by
  have hd := h.three_le_deg
  have hsum := h.sum_eq
  have hd1 := h.e1_le_deg; have hd2 := h.e2_le_deg; have hd3 := h.e3_le_deg
  rcases (isSingleCycleOfLengths_iff _ _ _ _).mp ht with ⟨h0c, h0s, h1c, h1s, hic, his⟩
  set I := t.σ1.support ∩ t.σinf.support
  have hx₀I : x₀ ∈ I := by
    have hmem : x₀ ∈ t.σ0.support ∩ t.σ1.support ∩ t.σinf.support := by
      rw [hx₀]; exact mem_singleton_self _
    simp only [mem_inter] at hmem
    exact mem_inter.mpr ⟨hmem.1.2, hmem.2⟩
  have hI_card : I.card = d + 1 - e₁ := by
    have hiu := Finset.card_union_add_card_inter t.σ1.support t.σinf.support
    rw [support_σ1_union_σinf_eq_univ hconn (by omega), Finset.card_univ, Fintype.card_fin,
      h1s, his] at hiu
    change (t.σ1.support ∩ t.σinf.support).card = d + 1 - e₁
    omega
  have hmaps_σ1 : ∀ y ∈ I, y ≠ x₀ → t.σ1 y = t.σinf⁻¹ y ∧ t.σ1 y ∈ I := by
    intro y hy hyne
    have hy12 := mem_inter.mp hy
    have hy0 : y ∉ t.σ0.support := by
      intro hmem
      have : y ∈ t.σ0.support ∩ t.σ1.support ∩ t.σinf.support :=
        mem_inter.mpr ⟨mem_inter.mpr ⟨hmem, hy12.1⟩, hy12.2⟩
      rw [hx₀, mem_singleton] at this
      exact hyne this
    have hfix : t.σ0 y = y := notMem_support.mp hy0
    have hrel : t.σ1 y = t.σinf⁻¹ y := by
      have h1 := congrArg (fun f : Perm (Fin d) => f y) t.σ1_mul_σ0_eq_σinf_inv
      simpa [Perm.mul_apply, hfix] using h1
    refine ⟨hrel, mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact mem_support.mpr fun hfix1 =>
        (mem_support.mp hy12.1) (t.σ1.injective hfix1)
    · rw [hrel]
      exact mem_support.mpr fun hfixi =>
        (mem_support.mp hy12.2)
          (by
            have h1 : t.σinf (t.σinf⁻¹ y) = y := by
              rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
            rw [h1] at hfixi
            have h2 := congrArg t.σinf hfixi
            rwa [h1] at h2)
  have hstep : ∀ y ∈ I, y ≠ x₀ → t.σ1 y ∈ I := fun y hy hne => (hmaps_σ1 y hy hne).2
  have hx₀1 : x₀ ∈ t.σ1.support := (mem_inter.mp hx₀I).1
  have hcyc1_inv : t.σ1⁻¹.IsCycle := h1c.inv
  have hsupp1_inv : t.σ1⁻¹.support.card = e₂ := by rw [support_inv, h1s]
  have hmem_I_iff : ∀ k : ℕ, k ≤ d - e₁ → (t.σ1⁻¹ ^ k) x₀ ∈ I := by
    let S : Finset (Fin e₂) :=
      Finset.univ.filter (fun j : Fin e₂ => (t.σ1⁻¹ ^ j.val) x₀ ∈ I)
    have hScard : S.card = I.card := by
      refine Finset.card_bij (fun j _ => (t.σ1⁻¹ ^ j.val) x₀) ?_ ?_ ?_
      · intro j hj; exact (mem_filter.mp hj).2
      · intro i _ j _ hij
        exact Fin.ext (pow_injective_of_isCycle hcyc1_inv (by rwa [support_inv])
          (by rw [hsupp1_inv]; exact i.isLt) (by rw [hsupp1_inv]; exact j.isLt) hij)
      · intro y hy
        have hy1 : y ∈ t.σ1⁻¹.support := by rw [support_inv]; exact (mem_inter.mp hy).1
        obtain ⟨z, hz⟩ := hcyc1_inv.sameCycle (mem_support.mp (by rwa [support_inv]))
          (mem_support.mp hy1)
        have hord : orderOf t.σ1⁻¹ = e₂ := by rw [hcyc1_inv.orderOf, hsupp1_inv]
        have hpos : 0 < e₂ := by have := h.two_le_e2; omega
        let j : ℕ := (z % (e₂ : ℤ)).toNat
        have hjlt : j < e₂ := by
          have h1 := Int.emod_nonneg z (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hpos))
          have h2 := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hpos)
          omega
        have hjpow : (t.σ1⁻¹ ^ j) x₀ = y := by
          have hz_eq : (t.σ1⁻¹ ^ z) x₀ = (t.σ1⁻¹ ^ (j : ℤ)) x₀ := by
            have h1 : (j : ℤ) = z % (e₂ : ℤ) :=
              Int.toNat_of_nonneg (Int.emod_nonneg z (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hpos)))
            rw [h1, ← hord, zpow_mod_orderOf]
          rw [← zpow_natCast, ← hz_eq, hz]
        exact ⟨⟨j, hjlt⟩, mem_filter.mpr ⟨mem_univ _, hjpow.symm ▸ hy⟩, hjpow⟩
    have hdown : ∀ j : Fin e₂, j ∈ S → ∀ i : Fin e₂, i.val ≤ j.val → i ∈ S := by
      intro j hj i hij
      have haux : ∀ m : ℕ, (hm : m ≤ j.val) → ⟨j.val - m, by omega⟩ ∈ S := by
        intro m
        induction m with
        | zero => intro _; simpa using hj
        | succ m ih =>
          intro hm
          have hprev : ⟨j.val - m, by omega⟩ ∈ S := ih (by omega)
          have hprevI : (t.σ1⁻¹ ^ (j.val - m)) x₀ ∈ I := (mem_filter.mp hprev).2
          have hne : (t.σ1⁻¹ ^ (j.val - m)) x₀ ≠ x₀ := by
            intro heq
            have hzero := pow_injective_of_isCycle hcyc1_inv (by rwa [support_inv])
              (i := j.val - m) (j := 0) (by rw [hsupp1_inv]; omega)
              (by rw [hsupp1_inv]; have := h.two_le_e2; omega) (by simpa using heq)
            omega
          have hnext : t.σ1 ((t.σ1⁻¹ ^ (j.val - m)) x₀) ∈ I := hstep _ hprevI hne
          have hpow : t.σ1 ((t.σ1⁻¹ ^ (j.val - m)) x₀) = (t.σ1⁻¹ ^ (j.val - (m + 1))) x₀ := by
            have hsub : j.val - m = (j.val - (m + 1)) + 1 := by omega
            rw [hsub, pow_succ', Perm.mul_apply, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
          exact mem_filter.mpr ⟨mem_univ _, hpow ▸ hnext⟩
      have := haux (j.val - i.val) (by omega)
      convert this using 1
      ext; dsimp only; omega
    intro k hk
    have hk_lt : k < e₂ := by omega
    by_contra hnot
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin e₂ => j.val < k) := by
      intro j hj
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      by_contra hge
      exact hnot ((mem_filter.mp (hdown j hj ⟨k, hk_lt⟩ (Nat.le_of_not_lt hge))).2)
    have hle := Finset.card_le_card hsub
    rw [hScard, hI_card, card_filter_lt e₂ k (le_of_lt hk_lt)] at hle
    omega
  intro k hk
  refine ⟨hmem_I_iff k hk, ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ d - e₁ := by omega
    have hmem_succ : (t.σ1⁻¹ ^ (k + 1)) x₀ ∈ I := hmem_I_iff (k + 1) hk
    have hne : (t.σ1⁻¹ ^ (k + 1)) x₀ ≠ x₀ := by
      intro heq
      have hzero := pow_injective_of_isCycle hcyc1_inv (by rwa [support_inv])
        (i := k + 1) (j := 0) (by rw [hsupp1_inv]; omega)
        (by rw [hsupp1_inv]; have := h.two_le_e2; omega) (by simpa using heq)
      omega
    have hrel := (hmaps_σ1 _ hmem_succ hne).1
    have hlhs : t.σ1 ((t.σ1⁻¹ ^ (k + 1)) x₀) = (t.σ1⁻¹ ^ k) x₀ := by
      rw [pow_succ', Perm.mul_apply, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    rw [hlhs] at hrel
    rw [pow_succ', Perm.mul_apply, ih hk', hrel, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]

/-- **Liu–Osserman weak rigidity**: every connected genus-zero single-cycle permutation triple of
lengths `(e₁, e₂, e₃)` is simultaneously conjugate (`Equivalent`) to the canonical Liu–Osserman
triple `singleCycleTriple d e₁ e₂ e₃ h`. -/
theorem equivalent_singleCycleTriple {t : PermutationTriple d}
    (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃) (hconn : t.IsConnected)
    (ht : t.IsSingleCycleOfLengths e₁ e₂ e₃) :
    Equivalent t (singleCycleTriple d e₁ e₂ e₃ h) := by
  have hd := h.three_le_deg; have h1 := h.two_le_e1; have h2 := h.two_le_e2; have h3 := h.two_le_e3
  have hd1 := h.e1_le_deg; have hd2 := h.e2_le_deg; have hd3 := h.e3_le_deg
  have hsum := h.sum_eq
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp (card_support_triple_inter h hconn ht)
  have h_arc := inv_pow_mem_inter_of_isSingleCycle h hconn ht hx₀
  rcases (isSingleCycleOfLengths_iff _ _ _ _).mp ht with ⟨h0c, h0s, h1c, h1s, hic, his⟩
  have hx₀_mem : x₀ ∈ t.σ0.support ∩ t.σ1.support ∩ t.σinf.support := by
    rw [hx₀]; exact mem_singleton_self _
  have hx₀1 : x₀ ∈ t.σ1.support := (mem_inter.mp (mem_inter.mp hx₀_mem).1).2
  have hx₀inf : x₀ ∈ t.σinf.support := (mem_inter.mp hx₀_mem).2
  have hord1 : orderOf t.σ1 = e₂ := by rw [h1c.orderOf, h1s]
  have hordinf : orderOf t.σinf = e₃ := by rw [hic.orderOf, his]
  let f : Fin d → Fin d := fun i =>
    if i.val ≤ e₃ - 1 then (t.σinf ^ (e₃ - 1 - i.val)) x₀
    else (t.σ1 ^ (i.val - (e₃ - 1))) x₀
  have hf_mid : ∀ i : Fin d, d - e₂ ≤ i.val → i.val ≤ e₃ - 1 →
      f i = (t.σ1⁻¹ ^ (e₃ - 1 - i.val)) x₀ := by
    intro i hi1 hi2
    simp only [f, hi2, ↓reduceIte]
    exact (h_arc (e₃ - 1 - i.val) (by omega)).2
  have hf_inf_mem : ∀ i : Fin d, i.val ≤ e₃ - 1 → f i ∈ t.σinf.support := by
    intro i hi
    simp only [f, hi, ↓reduceIte]
    refine mem_support.mpr fun hfix => (mem_support.mp hx₀inf) ?_
    apply (t.σinf ^ (e₃ - 1 - i.val)).injective
    rw [← Perm.mul_apply, ← pow_succ, pow_succ', Perm.mul_apply, hfix]
  have hf_1_mem : ∀ i : Fin d, d - e₂ ≤ i.val → f i ∈ t.σ1.support := by
    intro i hi
    by_cases hi2 : i.val ≤ e₃ - 1
    · rw [hf_mid i hi hi2]
      exact (mem_inter.mp (h_arc (e₃ - 1 - i.val) (by omega)).1).1
    · simp only [f, hi2, ↓reduceIte]
      refine mem_support.mpr fun hfix => (mem_support.mp hx₀1) ?_
      apply (t.σ1 ^ (i.val - (e₃ - 1))).injective
      rw [← Perm.mul_apply, ← pow_succ, pow_succ', Perm.mul_apply, hfix]
  have hfinj : Function.Injective f := by
    have hnot_in_inf : ∀ k : Fin d, e₃ - 1 < k.val → f k ∉ t.σinf.support := by
      intro k hk hmem
      have hmemI : f k ∈ t.σ1.support ∩ t.σinf.support :=
        mem_inter.mpr ⟨hf_1_mem k (by omega), hmem⟩
      let arc : Finset (Fin d) :=
        (Finset.range (d + 1 - e₁)).image (fun m => (t.σ1⁻¹ ^ m) x₀)
      have harc_sub : arc ⊆ t.σ1.support ∩ t.σinf.support := by
        intro y hy
        rcases mem_image.mp hy with ⟨m, hm, rfl⟩
        exact (h_arc m (by rw [mem_range] at hm; omega)).1
      have harc_card : arc.card = d + 1 - e₁ := by
        rw [card_image_of_injOn]
        · exact card_range _
        · intro m₁ hm₁ m₂ hm₂ heq
          rw [mem_coe, mem_range] at hm₁ hm₂
          exact pow_injective_of_isCycle h1c.inv (by rwa [support_inv])
            (by rw [support_inv, h1s]; omega) (by rw [support_inv, h1s]; omega) heq
      have hI_card : (t.σ1.support ∩ t.σinf.support).card = d + 1 - e₁ := by
        have hiu := Finset.card_union_add_card_inter t.σ1.support t.σinf.support
        rw [support_σ1_union_σinf_eq_univ hconn (by omega), Finset.card_univ, Fintype.card_fin,
          h1s, his] at hiu
        omega
      have harc_eq : arc = t.σ1.support ∩ t.σinf.support :=
        Finset.eq_of_subset_of_card_le harc_sub (by omega)
      rw [← harc_eq, mem_image] at hmemI
      rcases hmemI with ⟨m, hm, hmeq⟩
      rw [mem_range] at hm
      simp only [f, not_le.mpr hk, ↓reduceIte] at hmeq
      have hpow_eq : (t.σ1 ^ (m + (k.val - (e₃ - 1)))) x₀ = x₀ := by
        calc
          (t.σ1 ^ (m + (k.val - (e₃ - 1)))) x₀
            = (t.σ1 ^ m) ((t.σ1 ^ (k.val - (e₃ - 1))) x₀) := by rw [pow_add, Perm.mul_apply]
          _ = (t.σ1 ^ m) ((t.σ1⁻¹ ^ m) x₀) := by rw [hmeq]
          _ = (t.σ1 ^ m * (t.σ1 ^ m)⁻¹) x₀ := by rw [inv_pow, Perm.mul_apply]
          _ = x₀ := by rw [mul_inv_cancel, Perm.one_apply]
      have hzero := pow_injective_of_isCycle h1c hx₀1 (i := m + (k.val - (e₃ - 1))) (j := 0)
        (by rw [h1s]; omega) (by rw [h1s]; omega) (by simpa using hpow_eq)
      omega
    intro i j hij
    by_cases hi : i.val ≤ e₃ - 1 <;> by_cases hj : j.val ≤ e₃ - 1
    · simp only [f, hi, hj, ↓reduceIte] at hij
      have heq := pow_injective_of_isCycle hic hx₀inf
        (i := e₃ - 1 - i.val) (j := e₃ - 1 - j.val)
        (by rw [his]; omega) (by rw [his]; omega) hij
      exact Fin.ext (by omega)
    · exact absurd (hij ▸ hf_inf_mem i hi) (hnot_in_inf j (Nat.lt_of_not_ge hj))
    · exact absurd (hij.symm ▸ hf_inf_mem j hj) (hnot_in_inf i (Nat.lt_of_not_ge hi))
    · simp only [f, hi, hj, ↓reduceIte] at hij
      have heq := pow_injective_of_isCycle h1c hx₀1
        (i := i.val - (e₃ - 1)) (j := j.val - (e₃ - 1))
        (by rw [h1s]; omega) (by rw [h1s]; omega) hij
      exact Fin.ext (by omega)
  let τ : Perm (Fin d) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hτ_apply : ∀ i : Fin d, τ i = f i := fun _ => rfl
  have hconj : τ • singleCycleTriple d e₁ e₂ e₃ h = t := by
    set s := singleCycleTriple d e₁ e₂ e₃ h
    have hσinf : τ * s.σinf * τ⁻¹ = t.σinf := by
      rw [mul_inv_eq_iff_eq_mul]
      apply Equiv.ext; intro i
      rw [Perm.mul_apply, Perm.mul_apply, hτ_apply, hτ_apply, singleCycleTriple_σinf_apply]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte, f, le_refl, Nat.zero_le, Nat.sub_self, pow_zero,
          Perm.one_apply, Nat.sub_zero]
        rw [← Perm.mul_apply, ← pow_succ']
        have heq : e₃ - 1 + 1 = orderOf t.σinf := by rw [hordinf]; omega
        rw [heq, pow_orderOf_eq_one, Perm.one_apply]
      · by_cases hi : i.val ≤ e₃ - 1
        · simp only [hi0, hi, ↓reduceIte, f, show i.val - 1 ≤ e₃ - 1 by omega]
          have hsub : e₃ - 1 - (i.val - 1) = (e₃ - 1 - i.val) + 1 := by omega
          rw [hsub, pow_succ', Perm.mul_apply]
        · simp only [hi0, hi, ↓reduceIte]
          symm
          apply notMem_support.mp
          intro hmem
          have himg : (Finset.univ.filter (fun k : Fin d => k.val ≤ e₃ - 1)).image f =
              t.σinf.support := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro y hy
              rcases mem_image.mp hy with ⟨k, hk, rfl⟩
              exact hf_inf_mem k (mem_filter.mp hk).2
            · rw [card_image_of_injective _ hfinj, his]
              have hfilt : Finset.univ.filter (fun k : Fin d => k.val ≤ e₃ - 1) =
                  Finset.univ.filter (fun k : Fin d => k.val < e₃) := by
                ext k; simp only [mem_filter, mem_univ, true_and]; omega
              rw [hfilt, card_filter_lt d e₃ hd3]
          rw [← himg, mem_image] at hmem
          rcases hmem with ⟨k, hk, hki⟩
          have heqk := hfinj hki
          rw [← heqk] at hi
          exact hi (mem_filter.mp hk).2
    have hσ1 : τ * s.σ1 * τ⁻¹ = t.σ1 := by
      rw [mul_inv_eq_iff_eq_mul]
      apply Equiv.ext; intro i
      rw [Perm.mul_apply, Perm.mul_apply, hτ_apply, hτ_apply, singleCycleTriple_σ1_apply]
      by_cases hia : i.val < d - e₂
      · simp only [hia, ↓reduceIte]
        symm
        apply notMem_support.mp
        intro hmem
        have himg : (Finset.univ.filter (fun k : Fin d => d - e₂ ≤ k.val)).image f =
            t.σ1.support := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro y hy
            rcases mem_image.mp hy with ⟨k, hk, rfl⟩
            exact hf_1_mem k (mem_filter.mp hk).2
          · rw [card_image_of_injective _ hfinj, h1s]
            have hcomp : Finset.univ.filter (fun k : Fin d => d - e₂ ≤ k.val) =
                (Finset.univ.filter (fun k : Fin d => k.val < d - e₂))ᶜ := by
              ext k; simp [not_lt]
            rw [hcomp, card_compl, card_filter_lt d (d - e₂) (Nat.sub_le _ _), Fintype.card_fin]
            omega
        rw [← himg, mem_image] at hmem
        rcases hmem with ⟨k, hk, hki⟩
        have heqk := hfinj hki
        rw [← heqk] at hia
        exact not_lt_of_ge (mem_filter.mp hk).2 hia
      · simp only [hia, ↓reduceIte]
        by_cases hid : i.val + 1 < d
        · simp only [hid, ↓reduceDIte]
          by_cases hib : i.val < e₃ - 1
          · rw [hf_mid ⟨i.val + 1, hid⟩ (by dsimp only; omega) (by dsimp only; omega),
              hf_mid i (by omega) (by omega)]
            have hsub : e₃ - 1 - i.val = (e₃ - 1 - (i.val + 1)) + 1 := by omega
            dsimp only
            rw [hsub, pow_succ', Perm.mul_apply, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
          · by_cases hib_eq : i.val = e₃ - 1
            · rw [hf_mid i (by omega) (by omega)]
              have hnot : ¬ (i.val + 1 ≤ e₃ - 1) := by omega
              dsimp only [f]
              rw [ite_eq_right_iff.mpr (fun hc => absurd hc hnot)]
              simp only [hib_eq, Nat.sub_self, pow_zero, Perm.one_apply,
                Nat.add_sub_cancel_left, pow_one]
            · simp only [f, show ¬ (i.val + 1 ≤ e₃ - 1) by omega, show ¬ (i.val ≤ e₃ - 1) by omega,
                ↓reduceIte]
              have hsub : i.val + 1 - (e₃ - 1) = (i.val - (e₃ - 1)) + 1 := by omega
              rw [hsub, pow_succ', Perm.mul_apply]
        · simp only [hid, ↓reduceDIte]
          have hi_eq : i.val = d - 1 := by omega
          rw [hf_mid ⟨d - e₂, by omega⟩ (le_refl _) (by dsimp only; omega)]
          by_cases he3d : e₃ = d
          · rw [hf_mid i (by omega) (by omega)]
            have hi' : e₃ - 1 - i.val = 0 := by omega
            dsimp only
            rw [hi', pow_zero, Perm.one_apply, inv_pow, Perm.inv_eq_iff_eq, ← Perm.mul_apply,
              ← pow_succ]
            have heq : e₃ - 1 - (d - e₂) + 1 = orderOf t.σ1 := by rw [hord1]; omega
            rw [heq, pow_orderOf_eq_one, Perm.one_apply]
          · simp only [f, show ¬ (i.val ≤ e₃ - 1) by omega, ↓reduceIte]
            rw [inv_pow, Perm.inv_eq_iff_eq, ← Perm.mul_apply, ← Perm.mul_apply, ← pow_succ,
              ← pow_add]
            have heq : (e₃ - 1 - (d - e₂) + 1) + (i.val - (e₃ - 1)) = orderOf t.σ1 := by
              rw [hord1]; omega
            rw [heq, pow_orderOf_eq_one, Perm.one_apply]
    have hσ0 : τ * s.σ0 * τ⁻¹ = t.σ0 := by
      have h1' : (τ * s.σinf * τ⁻¹) * (τ * s.σ1 * τ⁻¹) * (τ * s.σ0 * τ⁻¹) = 1 := by
        have := congrArg (fun g => τ * g * τ⁻¹) s.product_eq_one
        simpa [mul_assoc] using this
      rw [hσinf, hσ1] at h1'
      calc
        τ * s.σ0 * τ⁻¹ = (t.σinf * t.σ1)⁻¹ :=
          eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using h1')
        _ = t.σ0 :=
          (eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using t.product_eq_one)).symm
    exact ext_of_two hσ0 hσ1
  exact equivalent_iff_exists_smul_eq.mpr ⟨τ⁻¹, by rw [← hconj, inv_smul_smul]⟩

/-- Any two connected genus-zero single-cycle permutation triples of the same lengths
`(e₁, e₂, e₃)` are simultaneously conjugate (`Equivalent`). -/
theorem equivalent_of_isSingleCycleOfLengths {t₁ t₂ : PermutationTriple d}
    (h : IsGenusZeroSingleCycleData d e₁ e₂ e₃)
    (hconn₁ : t₁.IsConnected) (ht₁ : t₁.IsSingleCycleOfLengths e₁ e₂ e₃)
    (hconn₂ : t₂.IsConnected) (ht₂ : t₂.IsSingleCycleOfLengths e₁ e₂ e₃) :
    Equivalent t₁ t₂ := by
  obtain ⟨τ₁, hτ₁⟩ := equivalent_iff_exists_smul_eq.mp (equivalent_singleCycleTriple h hconn₁ ht₁)
  obtain ⟨τ₂, hτ₂⟩ := equivalent_iff_exists_smul_eq.mp (equivalent_singleCycleTriple h hconn₂ ht₂)
  refine equivalent_iff_exists_smul_eq.mpr ⟨τ₂⁻¹ * τ₁, ?_⟩
  rw [mul_smul, hτ₁, ← hτ₂, inv_smul_smul]

end WeakRigidity

end PermutationTriple

end TauCeti

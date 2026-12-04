module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Solvable
public import PaperLib.InformationTheory.Coding.HomomorphismCode

import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Berkovich's Smallest-Index Theorem and Maximum Agreement for Solvable Groups

This module proves textbook results on maximal normal subgroups and smallest-index proper
subgroups of solvable groups, and applies them to characterize the maximum agreement `Λ_{G, H}`
of homomorphism codes when either `G` or `H` is solvable:

- In any solvable group, a normal subgroup is maximal normal iff it has prime index;
- Berkovich's theorem: in any finite solvable group, every proper subgroup of smallest index is
  normal;
- Every prime factor of `[G : K]` (where `K` is the `(G, H)`-irrelevant kernel) is the order of
  an element of `H`;
- If `H` is solvable, then `G / K` is solvable;
- Characterization of `Λ_{G, H}` when `G` or `H` is solvable (and in particular when `G` is
  finite abelian).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.GroupTheory.IsMaximalNormal`: `N` is a proper normal subgroup with no proper normal
  subgroup strictly between `N` and `⊤`.

## Main results

- `PaperLib.GroupTheory.isMaximalNormal_iff_prime_index`: in a solvable group, a normal subgroup
  is maximal normal iff its index is prime.
- `PaperLib.GroupTheory.normal_of_smallest_index_of_isSolvable`: Berkovich's theorem — every
  proper subgroup of smallest index in a finite solvable group is normal.
- `PaperLib.GroupTheory.exists_orderOf_eq_of_prime_dvd_index_irrelevantKernel`: every prime
  divisor of `[G : K]` is realized as the order of an element in `H`.
- `PaperLib.GroupTheory.isSolvable_quotient_irrelevantKernel`: solvability of `H` implies
  solvability of `G ⧸ irrelevantKernel G H`.
- `PaperLib.GroupTheory.homMaxAgreement_eq_of_isSolvable`: exact formula for `Λ_{G, H}` when `G`
  or `H` is solvable.
- `PaperLib.GroupTheory.homMaxAgreement_eq_of_commGroup`: specialization to finite abelian `G`.

## References

- I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics 92, American Mathematical
  Society, 2008.
- A. Guo, "Group homomorphisms as error correcting codes", *Electronic Journal of Combinatorics*
  22(1), P1.4, 2015, Theorem 1.1 and Theorem 5.5.
- L. Babai, T. J. F. Black, and A. Wuu, "List-decoding homomorphism codes with arbitrary
  codomains", arXiv:1806.02969, 2018.
-/

public section

namespace PaperLib.GroupTheory

open PaperLib.Coding

/-! ### Maximal Normal Subgroups and Berkovich's Theorem -/

section Solvable

variable {G : Type*} [Group G]

/-- A normal subgroup `N` of `G` is maximal normal if `N ≠ ⊤` and no proper normal subgroup
strictly contains `N`. -/
@[expose]
def IsMaximalNormal (N : Subgroup G) : Prop :=
  N.Normal ∧ N ≠ ⊤ ∧ ∀ M : Subgroup G, M.Normal → N < M → M = ⊤

/-- In a solvable group, a normal subgroup is maximal normal if and only if it has prime index. -/
theorem isMaximalNormal_iff_prime_index [Group.IsSolvable G] {N : Subgroup G} (hN : N.Normal) :
    IsMaximalNormal N ↔ Nat.Prime N.index := by
  constructor
  · rintro ⟨-, hNtop, hmax⟩
    have hsimple : IsSimpleGroup (G ⧸ N) := by
      have : Nontrivial (G ⧸ N) := by
        by_contra hsub
        rw [not_nontrivial_iff_subsingleton] at hsub
        apply hNtop
        rw [eq_top_iff]
        intro g _
        have h1 : (g : G ⧸ N) = 1 := Subsingleton.elim _ _
        exact (QuotientGroup.eq_one_iff g).mp h1
      refine { eq_bot_or_eq_top_of_normal := fun H hH => ?_ }
      let M : Subgroup G := H.comap (QuotientGroup.mk' N)
      have hMnorm : M.Normal := Subgroup.Normal.comap hH (QuotientGroup.mk' N)
      have hNM : N ≤ M := fun x hx => by
        change (QuotientGroup.mk' N x) ∈ H
        rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
        exact H.one_mem
      rcases hNM.eq_or_lt with hEq | hLt
      · left
        ext q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
        simp only [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        have hx : x ∈ M ↔ x ∈ N := Iff.of_eq (congrArg (x ∈ ·) hEq.symm)
        simpa [M, Subgroup.mem_comap] using hx
      · right
        have hMtop : M = ⊤ := hmax M hMnorm hLt
        rw [eq_top_iff]
        intro q _
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
        have hx : x ∈ M := hMtop ▸ trivial
        exact hx
    have hcomm : ∀ a b : G ⧸ N, a * b = b * a :=
      (IsSimpleGroup.comm_iff_isSolvable (G := G ⧸ N)).mpr inferInstance
    let _ : CommGroup (G ⧸ N) := { (inferInstance : Group (G ⧸ N)) with mul_comm := hcomm }
    have hnt : Nontrivial (G ⧸ N) := inferInstance
    obtain ⟨g, hg⟩ := exists_ne (1 : G ⧸ N)
    have hzp : Subgroup.zpowers g = ⊤ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.zpowers g)).resolve_left
        (fun hbot => hg (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers g)))
    have hfin : Finite (G ⧸ N) := by
      have hord_pos : 0 < orderOf g := by
        by_contra h0
        have hord0 : orderOf g = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
        have hg2_ne : g ^ 2 ≠ 1 := by
          intro h2
          have hdvd := orderOf_dvd_of_pow_eq_one h2
          rw [hord0, zero_dvd_iff] at hdvd
          norm_num at hdvd
        have h2top : Subgroup.zpowers (g ^ 2) = ⊤ :=
          (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.zpowers (g ^ 2))).resolve_left
            (fun hbot => hg2_ne (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers (g ^ 2))))
        have hmem : g ∈ Subgroup.zpowers (g ^ 2) := h2top ▸ trivial
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
        have hpow : g ^ (2 * k - 1) = 1 := by
          have hk' : g ^ (2 * k) = g ^ (1 : ℤ) := by
            simpa [zpow_mul, zpow_two, zpow_one] using hk
          rw [zpow_sub, hk', zpow_one, mul_inv_cancel]
        have hdvd := orderOf_dvd_iff_zpow_eq_one.mpr hpow
        rw [hord0, Int.natCast_zero, zero_dvd_iff] at hdvd
        omega
      have hord_ne : (orderOf g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hord_pos.ne'
      refine Finite.of_surjective (fun n : Fin (orderOf g) => g ^ (n : ℕ)) fun x => ?_
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hzp ▸ Subgroup.mem_top x)
      have hmod_nn : 0 ≤ k % (orderOf g : ℤ) := Int.emod_nonneg k hord_ne
      have hmod_lt : k % (orderOf g : ℤ) < (orderOf g : ℤ) :=
        Int.emod_lt_of_pos k (by exact_mod_cast hord_pos)
      refine ⟨⟨(k % (orderOf g : ℤ)).toNat, by omega⟩, ?_⟩
      dsimp only
      rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nn]
      conv_rhs => rw [← Int.mul_ediv_add_emod k (orderOf g : ℤ), zpow_add, zpow_mul, zpow_natCast,
        pow_orderOf_eq_one, one_zpow, one_mul]
    have := Fintype.ofFinite (G ⧸ N)
    have hcard_prime : Nat.Prime (Nat.card (G ⧸ N)) := by
      have hgt1 : 1 < Nat.card (G ⧸ N) := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.one_lt_card_iff_nontrivial.mpr hnt
      refine Nat.prime_def.mpr ⟨by omega, fun d hd => ?_⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hcard_eq : Nat.card (G ⧸ N) = orderOf g := by
        rw [← Nat.card_zpowers, hzp]
        exact (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
      rw [hcard_eq] at hd
      let H : Subgroup (G ⧸ N) := Subgroup.zpowers (g ^ (orderOf g / d))
      have hHnorm : H.Normal := by
        constructor
        intro n hn x
        obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hzp ▸ Subgroup.mem_top n)
        obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hzp ▸ Subgroup.mem_top x)
        have hcomm : g ^ b * g ^ a * (g ^ b)⁻¹ = g ^ a := by
          rw [← zpow_add, ← zpow_sub]; congr 1; omega
        rw [hcomm]; exact hn
      have hHcard : Nat.card H = d := by
        rw [Nat.card_zpowers, orderOf_pow, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd)]
        exact Nat.eq_of_mul_eq_mul_right (Nat.div_pos (Nat.le_of_dvd (by omega) hd) hd_pos)
          ((Nat.div_mul_cancel (Nat.div_dvd_of_dvd hd)).trans (Nat.mul_div_cancel' hd).symm)
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H with hbot | htop
      · left
        rw [hbot] at hHcard
        simpa using hHcard.symm
      · right
        rw [htop] at hHcard
        have htop_card : Nat.card (⊤ : Subgroup (G ⧸ N)) = Nat.card (G ⧸ N) :=
          Nat.card_congr Subgroup.topEquiv.toEquiv
        rw [htop_card] at hHcard
        exact hHcard.symm
    have hidx : N.index = Nat.card (G ⧸ N) := rfl
    rwa [hidx]
  · intro hprime
    refine ⟨hN, fun htop => hprime.ne_one (Subgroup.index_eq_one.mpr htop), fun M _ hNM => ?_⟩
    have hdvd : M.index ∣ N.index := Subgroup.index_dvd_of_le hNM.le
    rcases (Nat.dvd_prime hprime).mp hdvd with h1 | hEq
    · exact Subgroup.index_eq_one.mp h1
    · exfalso
      have hcard_eq : M.index = N.index := hEq
      have hne : M.index ≠ 0 := hprime.ne_zero |> fun hz => hEq.symm ▸ hz
      have hMle : M ≤ N := by
        -- `N ≤ M` and `M.index = N.index ≠ 0` implies `M = N`.
        have hrel : N.relIndex M = 1 := by
          have hmul := Subgroup.relIndex_mul_index hNM.le
          rw [hcard_eq] at hmul
          exact Nat.eq_of_mul_eq_mul_right (hcard_eq ▸ Nat.pos_of_ne_zero hne) (by simpa using hmul)
        have hsub : M ≤ N := by
          have h1 := Subgroup.relIndex_eq_one.mp hrel
          exact h1
        exact hsub
      exact not_le_of_gt hNM hMle

/-- Helper: every nontrivial finite solvable group has a normal subgroup of prime index. -/
private theorem exists_normal_prime_index_of_isSolvable [Fintype G] [Group.IsSolvable G]
    (hG : 1 < Fintype.card G) :
    ∃ M : Subgroup G, M.Normal ∧ Nat.Prime M.index := by
  classical
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp hG
  have : Finite (Subgroup G) :=
    Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
  have : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let S : Finset (Subgroup G) :=
    Finset.univ.filter (fun N : Subgroup G => N.Normal ∧ N ≠ ⊤)
  have hSne : S.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance,
    bot_ne_top⟩⟩
  obtain ⟨M, hMS, hMmax⟩ := S.exists_max_image (fun N => (N : Set G).ncard) hSne
  obtain ⟨hMnorm, hMtop⟩ := (Finset.mem_filter.mp hMS).2
  refine ⟨M, hMnorm, (isMaximalNormal_iff_prime_index hMnorm).mp ⟨hMnorm, hMtop, fun K hKn hMK =>
    ?_⟩⟩
  by_contra hKtop
  have hKS : K ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKn, hKtop⟩
  have hlt := Set.ncard_lt_ncard hMK (Set.toFinite _)
  exact not_lt_of_ge (hMmax K hKS) hlt

/-- **Berkovich's Theorem**: In a finite solvable group `G`, every proper subgroup of smallest index
is normal. -/
theorem normal_of_smallest_index_of_isSolvable [Finite G] [Group.IsSolvable G] {K : Subgroup G}
    (hK : K ≠ ⊤) (hmin : ∀ M : Subgroup G, M ≠ ⊤ → K.index ≤ M.index) :
    K.Normal := by
  classical
  have : Fintype G := Fintype.ofFinite G
  -- Let `L = K.normalCore` be the normal core of `K`.
  let L : Subgroup G := K.normalCore
  have hLK : L ≤ K := Subgroup.normalCore_le K
  have hLtop : L ≠ ⊤ := fun h => hK (top_le_iff.mp (h ▸ hLK))
  have hG1 : 1 < Fintype.card G := by
    by_contra hle
    have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact hK (Subsingleton.elim K ⊤)
  have hGL_nt : Nontrivial (G ⧸ L) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hLtop
    rw [eq_top_iff]
    intro x _
    exact (QuotientGroup.eq_one_iff x).mp (Subsingleton.elim _ _)
  -- Step 1: `G ⧸ L` has a normal subgroup of prime index `q`, lifting to `M ◁ G` of index `q`.
  have : Fintype (G ⧸ L) := Fintype.ofFinite (G ⧸ L)
  have hGL1 : 1 < Fintype.card (G ⧸ L) := Fintype.one_lt_card_iff_nontrivial.mpr hGL_nt
  obtain ⟨Mbar, hMbar_norm, hMbar_prime⟩ := exists_normal_prime_index_of_isSolvable hGL1
  let M : Subgroup G := Mbar.comap (QuotientGroup.mk' L)
  have hMnorm : M.Normal := Subgroup.Normal.comap hMbar_norm (QuotientGroup.mk' L)
  have hMidx : M.index = Mbar.index :=
    Subgroup.index_comap_of_surjective Mbar (QuotientGroup.mk'_surjective L)
  have hMtop : M ≠ ⊤ := fun h => hMbar_prime.ne_one (hMidx ▸ Subgroup.index_eq_one.mpr h)
  -- Step 2: `K.index ≤ q = M.index`, and `q ∣ |G/L| ∣ K.index!` implies `q ≤ K.index`.
  set q : ℕ := Mbar.index
  have hKq : K.index ≤ q := hMidx ▸ hmin M hMtop
  -- Faithful action of `G ⧸ L` on `G ⧸ K` gives `|G ⧸ L| ∣ K.index!`.
  have hL_ker : L = (MulAction.toPermHom G (G ⧸ K)).ker := Subgroup.normalCore_eq_ker K
  let actHom : (G ⧸ L) →* Equiv.Perm (G ⧸ K) :=
    QuotientGroup.lift L (MulAction.toPermHom G (G ⧸ K)) (fun x hx =>
      MonoidHom.mem_ker.mp (hL_ker ▸ hx))
  have hact_inj : Function.Injective actHom := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro y hy
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective L y
    rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, hL_ker]
    exact MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp hy)
  have hdvd_fact : Nat.card (G ⧸ L) ∣ K.index.factorial := by
    have h1 : Nat.card (G ⧸ L) ∣ Nat.card (Equiv.Perm (G ⧸ K)) := by
      have h := Subgroup.card_subgroup_dvd_card actHom.range
      have he : Nat.card (G ⧸ L) = Nat.card actHom.range :=
        Nat.card_congr (Equiv.ofBijective _ ⟨hact_inj.codRestrict _, fun ⟨y, hy⟩ => by
          obtain ⟨x, rfl⟩ := hy; exact ⟨x, rfl⟩⟩)
      rwa [← he] at h
    have : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K)
    have h2 : Nat.card (Equiv.Perm (G ⧸ K)) = K.index.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card]
      rfl
    exact h2 ▸ h1
  have hq_dvd_GL : q ∣ Nat.card (G ⧸ L) := by
    have hmul := Subgroup.index_mul_card Mbar
    exact ⟨Nat.card Mbar, by rw [← hmul]⟩
  have hq_le_K : q ≤ K.index := by
    have hprime_dvd_fact : ∀ (m : ℕ), q ∣ m.factorial → q ≤ m := by
      intro m
      induction m with
      | zero =>
        intro hdvd
        have h1 : q ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
        have h2 := hMbar_prime.two_le; omega
      | succ m ih =>
        intro hdvd
        rw [Nat.factorial_succ] at hdvd
        rcases hMbar_prime.dvd_mul.mp hdvd with h1 | h2
        · exact Nat.le_of_dvd (Nat.succ_pos m) h1
        · exact (ih h2).trans (Nat.le_succ m)
    exact hprime_dvd_fact K.index (hq_dvd_GL.trans hdvd_fact)
  have hKeq : K.index = q := le_antisymm hKq hq_le_K
  have hKprime : Nat.Prime K.index := hKeq ▸ hMbar_prime
  -- Step 3: Take a minimal nontrivial normal subgroup `Nbar` of `G ⧸ L`.
  have : Finite (Subgroup (G ⧸ L)) :=
    Finite.of_injective (SetLike.coe : Subgroup (G ⧸ L) → Set (G ⧸ L)) SetLike.coe_injective
  have : Fintype (Subgroup (G ⧸ L)) := Fintype.ofFinite (Subgroup (G ⧸ L))
  let Nset : Finset (Subgroup (G ⧸ L)) :=
    Finset.univ.filter (fun H : Subgroup (G ⧸ L) => H.Normal ∧ H ≠ ⊥)
  have hNne : Nset.Nonempty := ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance,
    top_ne_bot⟩⟩
  obtain ⟨Nbar, hNbarS, hNbar_min⟩ := Nset.exists_min_image (fun H => (H : Set (G ⧸ L)).ncard) hNne
  obtain ⟨hNbar_norm, hNbar_bot⟩ := (Finset.mem_filter.mp hNbarS).2
  -- `Nbar` is abelian because `[Nbar, Nbar]` is a strictly smaller normal subgroup of `G ⧸ L`.
  have hNbar_comm : ∀ a ∈ Nbar, ∀ b ∈ Nbar, a * b = b * a := by
    have hcomm_lt : ⁅Nbar, Nbar⁆ < Nbar :=
      Group.IsSolvable.commutator_lt_of_ne_bot hNbar_bot
    have hcomm_norm : (⁅Nbar, Nbar⁆ : Subgroup (G ⧸ L)).Normal := by
      have : Nbar.Normal := hNbar_norm
      exact Subgroup.commutator_normal Nbar Nbar
    have hcomm_bot : (⁅Nbar, Nbar⁆ : Subgroup (G ⧸ L)) = ⊥ := by
      by_contra hne
      have hmem : ⁅Nbar, Nbar⁆ ∈ Nset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomm_norm, hne⟩
      exact not_lt_of_ge (hNbar_min _ hmem) (Set.ncard_lt_ncard hcomm_lt (Set.toFinite _))
    have hcomm : IsMulCommutative Nbar := Subgroup.commutator_self_eq_bot_iff.mp hcomm_bot
    intro a ha b hb
    exact congrArg Subtype.val (hcomm.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
  -- Lift `Nbar` to `N ◁ G` with `L < N`.
  let N : Subgroup G := Nbar.comap (QuotientGroup.mk' L)
  have hNnorm : N.Normal := Subgroup.Normal.comap hNbar_norm (QuotientGroup.mk' L)
  have hLN : L < N := by
    refine lt_of_le_of_ne (fun x hx => by
      change QuotientGroup.mk' L x ∈ Nbar
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
      exact Nbar.one_mem) ?_
    intro hEq
    apply hNbar_bot
    ext y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective L y
    simp only [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    have hx : x ∈ N ↔ x ∈ L := Iff.of_eq (congrArg (x ∈ ·) hEq.symm)
    simpa [N, Subgroup.mem_comap] using hx
  have hN_not_le_K : ¬ N ≤ K := by
    intro hNK
    have hNL : N ≤ L := by
      have h1 := Subgroup.normalCore_mono hNK
      rwa [Subgroup.normalCore_eq_self N] at h1
    exact not_lt_of_ge hNL hLN
  -- Since `K` has prime index `q`, `K` is maximal, so `N ⊔ K = ⊤`.
  have hNK_top : N ⊔ K = ⊤ := by
    have hKlt : K < N ⊔ K := lt_of_le_of_ne le_sup_right (fun hEq =>
      hN_not_le_K (le_sup_left.trans hEq.symm.le))
    have hdvd : (N ⊔ K).index ∣ K.index := Subgroup.index_dvd_of_le hKlt.le
    rcases (Nat.dvd_prime hKprime).mp hdvd with h1 | hEq
    · exact Subgroup.index_eq_one.mp h1
    · exfalso
      have hrel : K.relIndex (N ⊔ K) = 1 := by
        have hmul := Subgroup.relIndex_mul_index hKlt.le
        rw [hEq] at hmul
        exact Nat.eq_of_mul_eq_mul_right hKprime.pos (by simpa using hmul)
      exact not_le_of_gt hKlt (Subgroup.relIndex_eq_one.mp hrel)
  -- `N ⊓ K` is normal in `G` (normalized by `N` since `N/L` is abelian, and by `K` since `N ◁ G`),
  -- hence `N ⊓ K = L`.
  have hNK_inf_norm' : (N ⊓ K).Normal := by
    have hnorm_eq : Subgroup.normalizer ((N ⊓ K : Subgroup G) : Set G) = ⊤ := by
      rw [eq_top_iff, ← hNK_top, sup_le_iff]
      constructor
      · intro z hzN x
        constructor
        · intro hx
          refine ⟨hNnorm.conj_mem x hx.1 z, ?_⟩
          have hcomm_L : z * x * z⁻¹ * x⁻¹ ∈ L := by
            rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply]
            have hc := hNbar_comm _ hzN _ hx.1
            simp only [map_mul, map_inv]
            calc
              QuotientGroup.mk' L z * QuotientGroup.mk' L x * (QuotientGroup.mk' L z)⁻¹ *
                  (QuotientGroup.mk' L x)⁻¹
                = QuotientGroup.mk' L x * QuotientGroup.mk' L z * (QuotientGroup.mk' L z)⁻¹ *
                  (QuotientGroup.mk' L x)⁻¹ := by rw [hc]
              _ = 1 := by group
          simpa [mul_assoc] using K.mul_mem (hLK hcomm_L) hx.2
        · intro hzx
          have h1 : z⁻¹ * (z * x * z⁻¹) * z⁻¹⁻¹ ∈ N ⊓ K := by
            refine ⟨hNnorm.conj_mem _ hzx.1 z⁻¹, ?_⟩
            have hcomm_L : z⁻¹ * (z * x * z⁻¹) * (z⁻¹)⁻¹ * (z * x * z⁻¹)⁻¹ ∈ L := by
              rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply]
              have hc := hNbar_comm _ (Nbar.inv_mem hzN) _ hzx.1
              simp only [map_mul, map_inv]
              calc
                (QuotientGroup.mk' L z)⁻¹ * QuotientGroup.mk' L (z * x * z⁻¹) *
                    ((QuotientGroup.mk' L z)⁻¹)⁻¹ * (QuotientGroup.mk' L (z * x * z⁻¹))⁻¹
                  = QuotientGroup.mk' L (z * x * z⁻¹) * (QuotientGroup.mk' L z)⁻¹ *
                    ((QuotientGroup.mk' L z)⁻¹)⁻¹ * (QuotientGroup.mk' L (z * x * z⁻¹))⁻¹ := by
                      rw [hc]
                _ = 1 := by group
            simpa [mul_assoc] using K.mul_mem (hLK hcomm_L) hzx.2
          simpa [mul_assoc] using h1
      · intro z hzK x
        constructor
        · intro hx
          exact ⟨hNnorm.conj_mem x hx.1 z, K.mul_mem (K.mul_mem hzK hx.2) (K.inv_mem hzK)⟩
        · intro hzx
          have h1 : z⁻¹ * (z * x * z⁻¹) * z ∈ N ⊓ K :=
            ⟨by simpa [mul_assoc] using hNnorm.conj_mem _ hzx.1 z⁻¹,
              K.mul_mem (K.mul_mem (K.inv_mem hzK) hzx.2) hzK⟩
          simpa [mul_assoc] using h1
    exact Subgroup.normalizer_eq_top_iff.mp hnorm_eq
  have hNK_eq_L : N ⊓ K = L := by
    refine le_antisymm ?_ (le_inf hLN.le hLK)
    have h1 := Subgroup.normalCore_mono (inf_le_right : N ⊓ K ≤ K)
    rwa [Subgroup.normalCore_eq_self (N ⊓ K)] at h1
  -- Step 4: `|Nbar| = q` (prime), so `|Aut(Nbar)| = q - 1 < q`.
  have hNbar_card : Nat.card Nbar = q := by
    let e := QuotientGroup.quotientInfEquivProdNormalQuotient K N
    have he := Nat.card_congr e.toEquiv
    rw [sup_comm, hNK_top] at he
    have hL1 : Nat.card (K ⧸ N.subgroupOf K) = L.relIndex K := by
      change (N.subgroupOf K).index = (L.subgroupOf K).index
      congr 1
      ext x
      simp only [Subgroup.mem_subgroupOf, ← hNK_eq_L, Subgroup.mem_inf]
      exact ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩
    have hR1 : Nat.card ((⊤ : Subgroup G) ⧸ N.subgroupOf ⊤) = N.index := by
      change N.relIndex ⊤ = N.index
      exact Subgroup.relIndex_top_right N
    have hKL_eq_N : L.relIndex K = N.index := (hL1.symm.trans he).trans hR1
    have hrel : L.relIndex N = Nat.card Nbar := by
      have hmulN := Subgroup.relIndex_mul_index hLN.le
      have hmulNbar := Subgroup.index_mul_card Nbar
      have hidxN : N.index = Nbar.index :=
        Subgroup.index_comap_of_surjective Nbar (QuotientGroup.mk'_surjective L)
      have hidxL : L.index = Nat.card (G ⧸ L) := rfl
      rw [hidxN, hidxL, ← hmulNbar] at hmulN
      have hpos : 0 < Nbar.index := by
        have := Subgroup.index_mul_card Nbar
        by_contra h0
        have h0' : Nbar.index = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
        rw [h0', zero_mul] at this
        exact Fintype.card_ne_zero (Nat.card_eq_fintype_card.symm.trans this.symm)
      exact Nat.eq_of_mul_eq_mul_right hpos (by linarith)
    have hNidx_pos : 0 < N.index := by
      have := Subgroup.index_mul_card N
      by_contra h0
      have h0' : N.index = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
      rw [h0', zero_mul] at this
      exact Fintype.card_ne_zero (Nat.card_eq_fintype_card.symm.trans this.symm)
    have hrel_eq_K : L.relIndex N = K.index := by
      have h1 := Subgroup.relIndex_mul_index hLK
      have h2 := Subgroup.relIndex_mul_index hLN.le
      rw [hKL_eq_N] at h1
      exact Nat.eq_of_mul_eq_mul_right hNidx_pos (by linarith)
    rw [← hrel, hrel_eq_K, hKeq]
  -- Conjugation action `G ⧸ L →* MulAut Nbar` has kernel `C ⧸ L` of index `< q`, so `C = G`,
  -- hence `Nbar ≤ center (G ⧸ L)`, so `K ⧸ L ◁ (N ⧸ L)(K ⧸ L) = G ⧸ L`, so `K ◁ G`!
  let conjHom : (G ⧸ L) →* MulAut Nbar :=
    { toFun := fun g =>
        { toFun := fun x => ⟨g * x.1 * g⁻¹, hNbar_norm.conj_mem x.1 x.2 g⟩
          invFun := fun x => ⟨g⁻¹ * x.1 * g, by
            simpa using hNbar_norm.conj_mem x.1 x.2 g⁻¹⟩
          left_inv := fun x => by apply Subtype.ext; group
          right_inv := fun x => by apply Subtype.ext; group
          map_mul' := fun x y => by apply Subtype.ext; simp only [Subgroup.coe_mul]; group }
      map_one' := by
        apply MulEquiv.ext; intro x; apply Subtype.ext; simp
      map_mul' := fun g₁ g₂ => by
        apply MulEquiv.ext; intro x; apply Subtype.ext
        simp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, MulAut.mul_apply]; group }
  have : Fact (Nat.Prime q) := ⟨hMbar_prime⟩
  have : IsCyclic Nbar := isCyclic_of_prime_card hNbar_card
  have hAut_card : Nat.card (MulAut Nbar) = q - 1 := by
    rw [IsCyclic.card_mulAut, hNbar_card, Nat.totient_prime hMbar_prime]
  let C : Subgroup G := conjHom.ker.comap (QuotientGroup.mk' L)
  have hC_idx : C.index ≤ q - 1 := by
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective L)]
    have hker_eq : conjHom.ker.index = Nat.card conjHom.range := by
      have e := QuotientGroup.quotientKerEquivRange conjHom
      exact Nat.card_congr e.toEquiv
    rw [hker_eq, ← hAut_card]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective
  have hC_top : C = ⊤ := by
    by_contra hne
    have hle := hmin C hne
    have hqpos : 1 ≤ q := hMbar_prime.one_le
    omega
  have hNbar_central : ∀ g : G ⧸ L, ∀ x ∈ Nbar, g * x * g⁻¹ = x := by
    intro g x hx
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk'_surjective L g
    have hgC : g₀ ∈ C := hC_top ▸ trivial
    have hker : QuotientGroup.mk' L g₀ ∈ conjHom.ker := hgC
    have h1 : conjHom (QuotientGroup.mk' L g₀) ⟨x, hx⟩ = ⟨x, hx⟩ := by
      rw [MonoidHom.mem_ker.mp hker]; rfl
    exact congrArg Subtype.val h1
  -- Every `g ∈ G` lies in `N ⊔ K = ⊤`; since `Nbar` is central in `G ⧸ L`, `N` normalizes `K`
  -- (because `L ≤ K`), and `K` normalizes `K`, so `K` is normal in `G`!
  have hKnorm_eq : Subgroup.normalizer (K : Set G) = ⊤ := by
    rw [eq_top_iff, ← hNK_top, sup_le_iff]
    constructor
    · intro z hzN x
      constructor
      · intro hxK
        have hcomm_L : z * x * z⁻¹ * x⁻¹ ∈ L := by
          rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply]
          simp only [map_mul, map_inv]
          have hc := hNbar_central (QuotientGroup.mk' L x) (QuotientGroup.mk' L z) hzN
          have hc' : QuotientGroup.mk' L z * QuotientGroup.mk' L x =
              QuotientGroup.mk' L x * QuotientGroup.mk' L z := by
            calc
              QuotientGroup.mk' L z * QuotientGroup.mk' L x
                = (QuotientGroup.mk' L x * QuotientGroup.mk' L z * (QuotientGroup.mk' L x)⁻¹) *
                  QuotientGroup.mk' L x := by rw [hc]
              _ = QuotientGroup.mk' L x * QuotientGroup.mk' L z := by group
          calc
            QuotientGroup.mk' L z * QuotientGroup.mk' L x * (QuotientGroup.mk' L z)⁻¹ *
                (QuotientGroup.mk' L x)⁻¹
              = QuotientGroup.mk' L x * QuotientGroup.mk' L z * (QuotientGroup.mk' L z)⁻¹ *
                (QuotientGroup.mk' L x)⁻¹ := by rw [hc']
            _ = 1 := by group
        simpa [mul_assoc] using K.mul_mem (hLK hcomm_L) hxK
      · intro hzxK
        have hcomm_L : z⁻¹ * (z * x * z⁻¹) * z * (z * x * z⁻¹)⁻¹ ∈ L := by
          rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply]
          simp only [map_mul, map_inv]
          have hc := hNbar_central (QuotientGroup.mk' L (z * x * z⁻¹))
            (QuotientGroup.mk' L z) hzN
          have hc' : (QuotientGroup.mk' L z)⁻¹ * QuotientGroup.mk' L (z * x * z⁻¹) =
              QuotientGroup.mk' L (z * x * z⁻¹) * (QuotientGroup.mk' L z)⁻¹ := by
            calc
              (QuotientGroup.mk' L z)⁻¹ * QuotientGroup.mk' L (z * x * z⁻¹)
                = (QuotientGroup.mk' L z)⁻¹ * (QuotientGroup.mk' L (z * x * z⁻¹) *
                    QuotientGroup.mk' L z * (QuotientGroup.mk' L (z * x * z⁻¹))⁻¹) *
                    QuotientGroup.mk' L (z * x * z⁻¹) * (QuotientGroup.mk' L z)⁻¹ := by group
              _ = (QuotientGroup.mk' L z)⁻¹ * QuotientGroup.mk' L z *
                    QuotientGroup.mk' L (z * x * z⁻¹) * (QuotientGroup.mk' L z)⁻¹ := by rw [hc]
              _ = QuotientGroup.mk' L (z * x * z⁻¹) * (QuotientGroup.mk' L z)⁻¹ := by group
          calc
            (QuotientGroup.mk' L z)⁻¹ * QuotientGroup.mk' L (z * x * z⁻¹) * QuotientGroup.mk' L z *
                (QuotientGroup.mk' L (z * x * z⁻¹))⁻¹
              = QuotientGroup.mk' L (z * x * z⁻¹) * (QuotientGroup.mk' L z)⁻¹ *
                QuotientGroup.mk' L z * (QuotientGroup.mk' L (z * x * z⁻¹))⁻¹ := by rw [hc']
            _ = 1 := by group
        have hmem := K.mul_mem (hLK hcomm_L) hzxK
        simpa [mul_assoc] using hmem
    · intro z hzK x
      exact ⟨fun hx => K.mul_mem (K.mul_mem hzK hx) (K.inv_mem hzK),
        fun hzx => by simpa [mul_assoc] using K.mul_mem (K.mul_mem (K.inv_mem hzK) hzx) hzK⟩
  exact Subgroup.normalizer_eq_top_iff.mp hKnorm_eq

end Solvable

/-! ### Maximum Agreement When `G` or `H` Is Solvable -/

section SolvableMaxAgreement

variable {G H : Type*} [Group G] [Group H]

/-- Every prime factor of `[G : K]` (where `K = irrelevantKernel G H`) is the order of an element
of `H`. -/
theorem exists_orderOf_eq_of_prime_dvd_index_irrelevantKernel [Finite G] {p : ℕ}
    (hp : Nat.Prime p) (hdvd : p ∣ (irrelevantKernel G H).index) :
    ∃ h : H, orderOf h = p := by
  have : Fintype G := Fintype.ofFinite G
  let K := irrelevantKernel G H
  have : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K)
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hdvd_card : p ∣ Fintype.card (G ⧸ K) := by
    rw [← Nat.card_eq_fintype_card]; exact hdvd
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card p hdvd_card
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K q
  have hgK : g ∉ K := by
    intro hmem
    have h1 : QuotientGroup.mk' K g = 1 := (QuotientGroup.eq_one_iff g).mpr hmem
    rw [h1, orderOf_one] at hq
    exact hp.ne_one hq.symm
  have hgp : g ^ p ∈ K := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_pow, ← hq]
    exact pow_orderOf_eq_one _
  rw [mem_irrelevantKernel_iff] at hgK
  push Not at hgK
  obtain ⟨φ, hφ⟩ := hgK
  refine ⟨φ g, ?_⟩
  have hpow1 : (φ g) ^ p = 1 := by
    rw [← map_pow]
    exact (mem_irrelevantKernel_iff.mp hgp) φ
  have hdvd_p := orderOf_dvd_of_pow_eq_one hpow1
  rcases (Nat.dvd_prime hp).mp hdvd_p with h1 | hEq
  · exact absurd (orderOf_eq_one_iff.mp h1) hφ
  · exact hEq

/-- If `H` is solvable, then `G ⧸ irrelevantKernel G H` is solvable. -/
theorem isSolvable_quotient_irrelevantKernel [Group.IsSolvable H] :
    Group.IsSolvable (G ⧸ irrelevantKernel G H) := by
  obtain ⟨n, hn⟩ := ‹Group.IsSolvable H›.solvable
  -- Map `G →* ((G →* H) → H)` by evaluation; its kernel is `irrelevantKernel G H`.
  let ψ : G →* ((G →* H) → H) :=
    { toFun := fun g φ => φ g
      map_one' := by funext φ; exact map_one φ
      map_mul' := fun a b => by funext φ; exact map_mul φ a b }
  have hker : ψ.ker = irrelevantKernel G H := by
    ext g
    simp [ψ, MonoidHom.mem_ker, funext_iff, mem_irrelevantKernel_iff]
  -- `((G →* H) → H)` is solvable of derived length at most `n`.
  have hprod_solv : Group.IsSolvable ((G →* H) → H) := by
    refine ⟨⟨n, ?_⟩⟩
    have hle : ∀ k, Subgroup.derivedSeries ((G →* H) → H) k ≤
        Subgroup.pi Set.univ (fun _ : G →* H => Subgroup.derivedSeries H k) := by
      intro k
      induction k with
      | zero =>
        simp only [Subgroup.derivedSeries_zero]
        intro f _; simp [Subgroup.mem_pi]
      | succ k ih =>
        rw [Subgroup.derivedSeries_succ]
        exact (Subgroup.commutator_le_of_le ih ih |> fun _ =>
          (Subgroup.commutator_mono ih ih).trans (Subgroup.commutator_pi_pi_le _ _))
    have hbot : Subgroup.derivedSeries ((G →* H) → H) n ≤ ⊥ := by
      refine (hle n).trans ?_
      intro f hf
      rw [Subgroup.mem_bot]
      funext φ
      have h1 : f φ ∈ Subgroup.derivedSeries H n := hf φ trivial
      rwa [hn, Subgroup.mem_bot] at h1
    exact le_antisymm hbot bot_le
  have hrange_solv : Group.IsSolvable ψ.range := inferInstance
  let e : (G ⧸ irrelevantKernel G H) ≃* ψ.range :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivRange ψ)
  exact Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective

/-- Helper: when `G` is finite solvable, characterizes `Λ_{G, H}`. -/
private theorem homMaxAgreement_eq_of_isSolvable_domain [Fintype G] [Group.IsSolvable G] :
    (∀ p : ℕ, Nat.Prime p →
        (∃ N : Subgroup G, N.Normal ∧ N.index = p) → (∃ h : H, orderOf h = p) → False) ∧
      homMaxAgreement G H = 0 ∧ (∀ φ : G →* H, φ = 1) ∨
    ∃ p : ℕ, Nat.Prime p ∧
      (∃ N : Subgroup G, N.Normal ∧ N.index = p) ∧ (∃ h : H, orderOf h = p) ∧
      (∀ q : ℕ, Nat.Prime q →
        (∃ N : Subgroup G, N.Normal ∧ N.index = q) → (∃ h : H, orderOf h = q) → p ≤ q) ∧
      homMaxAgreement G H = 1 / (p : ℝ) := by
  classical
  let P : ℕ → Prop := fun p =>
    Nat.Prime p ∧ (∃ N : Subgroup G, N.Normal ∧ N.index = p) ∧ (∃ h : H, orderOf h = p)
  by_cases hex : ∃ p, P p
  · right
    let p := Nat.find hex
    have hp : P p := Nat.find_spec hex
    have hp_min : ∀ q, P q → p ≤ q := fun q hq => Nat.find_min' hex hq
    obtain ⟨hp_prime, ⟨N, hNnorm, hNidx⟩, ⟨h, hord⟩⟩ := hp
    refine ⟨p, hp_prime, ⟨N, hNnorm, hNidx⟩, ⟨h, hord⟩,
      fun q hq1 hq2 hq3 => hp_min q ⟨hq1, hq2, hq3⟩, ?_⟩
    -- Lower bound: `Λ_{G, H} ≥ 1 / p`.
    have : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
    have hcard_GN : Nat.card (G ⧸ N) = p := hNidx
    have hcard_zh : Nat.card (Subgroup.zpowers h) = p := by
      rw [Nat.card_zpowers, hord]
    have : Fact (Nat.Prime p) := ⟨hp_prime⟩
    have : IsCyclic (G ⧸ N) := isCyclic_of_prime_card hcard_GN
    have : IsCyclic (Subgroup.zpowers h) := inferInstance
    let e : (G ⧸ N) ≃* Subgroup.zpowers h :=
      mulEquivOfCyclicCardEq (hcard_GN.trans hcard_zh.symm)
    let φ₂ : G →* H := (Subgroup.zpowers h).subtype.comp (e.toMonoidHom.comp (QuotientGroup.mk' N))
    have hker_φ₂ : φ₂.ker = N := by
      ext g
      simp only [φ₂, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
        MulEquiv.coe_toMonoidHom, OneMemClass.coe_eq_one, map_eq_one_iff _ e.injective,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    have hφ₂_ne : (φ₂ : G → H) ≠ (1 : G →* H) := by
      intro hEq
      have hNtop : N = ⊤ := by
        rw [← hker_φ₂, eq_top_iff]
        intro g _
        exact congrFun hEq g
      exact hp_prime.ne_one (hNidx ▸ Subgroup.index_eq_one.mpr hNtop)
    have hge : 1 / (p : ℝ) ≤ homMaxAgreement G H := by
      rw [← codeMaxAgreement_homCode_eq]
      have hagr : agreement (φ₂ : G → H) (1 : G →* H) = 1 / (p : ℝ) := by
        have hEq : equalizer (φ₂ : G → H) (1 : G →* H) = (N : Set G) := by
          rw [← hker_φ₂]; ext g; rfl
        rw [agreement_eq_density_equalizer, hEq, density_subgroup, hNidx]
      rw [← hagr]
      exact agreement_le_codeMaxAgreement ⟨φ₂, rfl⟩ ⟨1, rfl⟩ hφ₂_ne
    -- Upper bound: `Λ_{G, H} ≤ 1 / p`.
    have hle : homMaxAgreement G H ≤ 1 / (p : ℝ) := by
      let K := irrelevantKernel G H
      have hKN : K ≤ N := hker_φ₂ ▸ (iInf_le (fun φ : G →* H => φ.ker) φ₂)
      have : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K)
      have : Finite (Subgroup (G ⧸ K)) :=
        Finite.of_injective (SetLike.coe : Subgroup (G ⧸ K) → Set (G ⧸ K)) SetLike.coe_injective
      have : Fintype (Subgroup (G ⧸ K)) := Fintype.ofFinite (Subgroup (G ⧸ K))
      -- Every proper subgroup of `G ⧸ K` has index `≥ p` by Berkovich + primality.
      have hall_ge : ∀ Lbar : Subgroup (G ⧸ K), Lbar ≠ ⊤ → p ≤ Lbar.index := by
        -- Take a proper subgroup `Lmin` of `G ⧸ K` of smallest index.
        let S : Finset (Subgroup (G ⧸ K)) := Finset.univ.filter (fun M => M ≠ ⊤)
        intro Lbar hLbar
        have hSne : S.Nonempty := ⟨Lbar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLbar⟩⟩
        obtain ⟨Lmin, hLminS, hLmin_le⟩ := S.exists_min_image Subgroup.index hSne
        have hLmin_top : Lmin ≠ ⊤ := (Finset.mem_filter.mp hLminS).2
        have hLmin_norm : Lmin.Normal :=
          normal_of_smallest_index_of_isSolvable hLmin_top (fun M hM =>
            hLmin_le M (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩))
        -- Embed `Lmin` in a maximal normal subgroup `Mbar` of `G ⧸ K`.
        let SN : Finset (Subgroup (G ⧸ K)) :=
          Finset.univ.filter (fun M => M.Normal ∧ M ≠ ⊤ ∧ Lmin ≤ M)
        have hSNne : SN.Nonempty :=
          ⟨Lmin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLmin_norm, hLmin_top, le_rfl⟩⟩
        obtain ⟨Mbar, hMbarS, hMbar_max⟩ := SN.exists_max_image (fun M => (M : Set (G ⧸ K)).ncard)
          hSNne
        obtain ⟨hMbar_norm, hMbar_top, hLmin_Mbar⟩ := (Finset.mem_filter.mp hMbarS).2
        have hMbar_prime : Nat.Prime Mbar.index :=
          (isMaximalNormal_iff_prime_index hMbar_norm).mp
            ⟨hMbar_norm, hMbar_top, fun M hMn hlt => by
              by_contra hMt
              have hmem : M ∈ SN := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMn, hMt,
                hLmin_Mbar.trans hlt.le⟩
              exact not_lt_of_ge (hMbar_max M hmem) (Set.ncard_lt_ncard hlt (Set.toFinite _))⟩
        let M : Subgroup G := Mbar.comap (QuotientGroup.mk' K)
        have hMnorm : M.Normal := Subgroup.Normal.comap hMbar_norm (QuotientGroup.mk' K)
        have hMidx : M.index = Mbar.index :=
          Subgroup.index_comap_of_surjective Mbar (QuotientGroup.mk'_surjective K)
        have hKM : K ≤ M := fun x hx => by
          change QuotientGroup.mk' K x ∈ Mbar
          rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]; exact Mbar.one_mem
        have hMdvd : M.index ∣ K.index := Subgroup.index_dvd_of_le hKM
        obtain ⟨h', hh'⟩ := exists_orderOf_eq_of_prime_dvd_index_irrelevantKernel
          (hMidx ▸ hMbar_prime) hMdvd
        have hp_le_M : p ≤ Mbar.index :=
          hp_min Mbar.index ⟨hMbar_prime, ⟨M, hMnorm, hMidx⟩, ⟨h', hMidx ▸ hh'⟩⟩
        have hMbar_le_Lmin : Mbar.index ≤ Lmin.index :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero (fun h0 => by
            have hmul := Subgroup.index_mul_card Lmin
            rw [h0, zero_mul] at hmul
            exact Fintype.card_ne_zero (Nat.card_eq_fintype_card.symm.trans hmul.symm)))
            (Subgroup.index_dvd_of_le hLmin_Mbar)
        exact hp_le_M.trans (hMbar_le_Lmin.trans
          (hLmin_le Lbar (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLbar⟩)))
      have hΛq : @homMaxAgreement (G ⧸ K) H _ (Fintype.ofFinite _) _ = homMaxAgreement G H :=
        homMaxAgreement_quotient_eq K (le_refl K)
      have hΛq' : homMaxAgreement (G ⧸ K) H = homMaxAgreement G H := by convert hΛq
      rw [← hΛq', ← codeMaxAgreement_homCode_eq]
      refine csSup_le (Set.insert_nonempty 0 _) ?_
      rintro r (rfl | ⟨_, ⟨φ, rfl⟩, _, ⟨ψ, rfl⟩, hne, rfl⟩)
      · positivity
      · have hne' : φ ≠ ψ := fun h => hne (by rw [h])
        obtain ⟨Lbar, hLbar, hagr⟩ := homMaxAgreement_le_max_proper_subgroup_density φ ψ hne'
        dsimp only
        rw [hagr, density_subgroup]
        have hp_le := hall_ge Lbar hLbar
        exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hp_prime.pos) (by exact_mod_cast hp_le)
    exact le_antisymm hle hge
  · left
    have htriv : ∀ φ : G →* H, φ = 1 := by
      intro φ
      by_contra hne
      have hker_top : φ.ker ≠ ⊤ := fun htop =>
        hne (by ext g; exact MonoidHom.mem_ker.mp (htop ▸ trivial))
      have : Finite (Subgroup G) :=
        Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
      have : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
      let S : Finset (Subgroup G) :=
        Finset.univ.filter (fun M => M.Normal ∧ M ≠ ⊤ ∧ φ.ker ≤ M)
      have hSne : S.Nonempty := ⟨φ.ker, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance,
        hker_top, le_rfl⟩⟩
      obtain ⟨M, hMS, hMmax⟩ := S.exists_max_image (fun N => (N : Set G).ncard) hSne
      obtain ⟨hMnorm, hMtop, hkerM⟩ := (Finset.mem_filter.mp hMS).2
      have hMprime : Nat.Prime M.index :=
        (isMaximalNormal_iff_prime_index hMnorm).mp ⟨hMnorm, hMtop, fun L hLn hML => by
          by_contra hLt
          have hmem : L ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLn, hLt,
            hkerM.trans hML.le⟩
          exact not_lt_of_ge (hMmax L hmem) (Set.ncard_lt_ncard hML (Set.toFinite _))⟩
      have hKM : irrelevantKernel G H ≤ M := (iInf_le (fun ψ : G →* H => ψ.ker) φ).trans hkerM
      obtain ⟨h, hh⟩ := exists_orderOf_eq_of_prime_dvd_index_irrelevantKernel hMprime
        (Subgroup.index_dvd_of_le hKM)
      exact hex ⟨M.index, hMprime, ⟨M, hMnorm, rfl⟩, ⟨h, hh⟩⟩
    have h0 : homMaxAgreement G H = 0 := by
      rw [← codeMaxAgreement_homCode_eq]
      exact codeMaxAgreement_eq_zero_of_subsingleton fun a ha b hb => by
        rcases ha with ⟨φ, rfl⟩; rcases hb with ⟨ψ, rfl⟩
        rw [htriv φ, htriv ψ]
    exact ⟨fun p hp h1 h2 => hex ⟨p, hp, h1, h2⟩, h0, htriv⟩

/-- **Theorem (`Λ_{G, H}` when `G` or `H` is solvable)**:
Let `G` be a finite group and `H` a group (possibly infinite) such that at least one of `G` or `H`
is solvable. Then either no prime `p` is both the index of a normal subgroup of `G` and the order
of an element of `H` (in which case `Hom(G, H) = {1}` and `Λ_{G, H} = 0`), or `Λ_{G, H} = 1 / p`
for the smallest such prime `p`. -/
theorem homMaxAgreement_eq_of_isSolvable [Fintype G]
    (hsolv : Group.IsSolvable G ∨ Group.IsSolvable H) :
    (∀ p : ℕ, Nat.Prime p →
        (∃ N : Subgroup G, N.Normal ∧ N.index = p) → (∃ h : H, orderOf h = p) → False) ∧
      homMaxAgreement G H = 0 ∧ (∀ φ : G →* H, φ = 1) ∨
    ∃ p : ℕ, Nat.Prime p ∧
      (∃ N : Subgroup G, N.Normal ∧ N.index = p) ∧ (∃ h : H, orderOf h = p) ∧
      (∀ q : ℕ, Nat.Prime q →
        (∃ N : Subgroup G, N.Normal ∧ N.index = q) → (∃ h : H, orderOf h = q) → p ≤ q) ∧
      homMaxAgreement G H = 1 / (p : ℝ) := by
  rcases hsolv with hG | hH
  · exact homMaxAgreement_eq_of_isSolvable_domain
  · classical
    let K := irrelevantKernel G H
    have : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K)
    have : Group.IsSolvable (G ⧸ K) := isSolvable_quotient_irrelevantKernel
    -- Show the set of primes realizing `(N ◁ G of index p, h ∈ H of order p)` is the same for `G`
    -- and `G ⧸ K`.
    have hprime_iff : ∀ p : ℕ, Nat.Prime p → (∃ h : H, orderOf h = p) →
        ((∃ N : Subgroup G, N.Normal ∧ N.index = p) ↔
          (∃ Nbar : Subgroup (G ⧸ K), Nbar.Normal ∧ Nbar.index = p)) := by
      intro p hp ⟨h, hord⟩
      constructor
      · rintro ⟨N, hNnorm, hNidx⟩
        -- Since `|G/N| = p = |⟨h⟩|`, there is a homomorphism `G →* H` with kernel `N`, so `K ≤ N`.
        have : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
        have : Fact (Nat.Prime p) := ⟨hp⟩
        have : IsCyclic (G ⧸ N) := isCyclic_of_prime_card hNidx
        let e : (G ⧸ N) ≃* Subgroup.zpowers h :=
          mulEquivOfCyclicCardEq (hNidx.trans (by rw [Nat.card_zpowers, hord]))
        let φ : G →* H :=
          (Subgroup.zpowers h).subtype.comp (e.toMonoidHom.comp (QuotientGroup.mk' N))
        have hker : φ.ker = N := by
          ext g
          simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
            MulEquiv.coe_toMonoidHom, OneMemClass.coe_eq_one, map_eq_one_iff _ e.injective,
            QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        have hKN : K ≤ N := hker ▸ iInf_le (fun ψ : G →* H => ψ.ker) φ
        let Nbar : Subgroup (G ⧸ K) := N.map (QuotientGroup.mk' K)
        have hNbar_norm : Nbar.Normal := Subgroup.Normal.map hNnorm (QuotientGroup.mk' K)
          (QuotientGroup.mk'_surjective K)
        have hcomap : Nbar.comap (QuotientGroup.mk' K) = N := by
          ext g
          simp only [Nbar, Subgroup.mem_comap, Subgroup.mem_map, QuotientGroup.mk'_apply]
          constructor
          · rintro ⟨x, hxN, hxEq⟩
            have hdiff : x⁻¹ * g ∈ K := (QuotientGroup.eq.mp hxEq)
            simpa using N.mul_mem hxN (hKN hdiff)
          · intro hg; exact ⟨g, hg, rfl⟩
        have hidx : Nbar.index = p := by
          rw [← Subgroup.index_comap_of_surjective Nbar (QuotientGroup.mk'_surjective K), hcomap,
            hNidx]
        exact ⟨Nbar, hNbar_norm, hidx⟩
      · rintro ⟨Nbar, hNbar_norm, hNbar_idx⟩
        exact ⟨Nbar.comap (QuotientGroup.mk' K),
          Subgroup.Normal.comap hNbar_norm (QuotientGroup.mk' K),
          (Subgroup.index_comap_of_surjective Nbar (QuotientGroup.mk'_surjective K)).trans
            hNbar_idx⟩
    have hΛ : homMaxAgreement (G ⧸ K) H = homMaxAgreement G H := by
      convert homMaxAgreement_quotient_eq K le_rfl
    rcases homMaxAgreement_eq_of_isSolvable_domain (G := G ⧸ K) (H := H) with
      ⟨hnone, h0, htriv⟩ | ⟨p, hp, hNbar, hh, hmin, hval⟩
    · left
      refine ⟨fun p hp hN hh => hnone p hp ((hprime_iff p hp hh).mp hN) hh, hΛ ▸ h0, fun φ => ?_⟩
      let φbar : (G ⧸ K) →* H :=
        QuotientGroup.lift K φ (fun x hx => isIrrelevant_iff.mp le_rfl φ hx)
      have h1 := htriv φbar
      ext g
      change φbar (QuotientGroup.mk' K g) = 1
      rw [h1]
      rfl
    · right
      exact ⟨p, hp, (hprime_iff p hp hh).mpr hNbar, hh,
        fun q hq hN hh' => hmin q hq ((hprime_iff q hq hh').mp hN) hh', hΛ ▸ hval⟩

end SolvableMaxAgreement

/-- Specialization to finite abelian domain `G`: `Λ_{G, H} = 1 / p` for the smallest prime `p`
dividing `|G|` such that `H` has an element of order `p` (or `0` and `Hom(G, H) = {1}` if none). -/
theorem homMaxAgreement_eq_of_commGroup.{u, v} {H : Type v} [Group H] {G : Type u} [CommGroup G]
    [Fintype G] :
    (∀ p : ℕ, Nat.Prime p → p ∣ Fintype.card G → (∃ h : H, orderOf h = p) → False) ∧
      homMaxAgreement G H = 0 ∧ (∀ φ : G →* H, φ = 1) ∨
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ Fintype.card G ∧ (∃ h : H, orderOf h = p) ∧
      (∀ q : ℕ, Nat.Prime q → q ∣ Fintype.card G → (∃ h : H, orderOf h = q) → p ≤ q) ∧
      homMaxAgreement G H = 1 / (p : ℝ) := by
  have hnorm_iff : ∀ p : ℕ, Nat.Prime p →
      ((∃ N : Subgroup G, N.Normal ∧ N.index = p) ↔ p ∣ Fintype.card G) := by
    intro p hp
    constructor
    · rintro ⟨N, -, rfl⟩
      rw [← Nat.card_eq_fintype_card]
      exact Subgroup.index_dvd_card N
    · intro hdvd
      suffices ∀ (A : Type u) [CommGroup A] [Fintype A], p ∣ Fintype.card A →
          ∃ N : Subgroup A, N.index = p by
        obtain ⟨N, hN⟩ := this G hdvd
        exact ⟨N, inferInstance, hN⟩
      intro A _ _
      induction hn : Fintype.card A using Nat.strong_induction_on generalizing A with
      | _ m ih =>
        intro hdvdA
        have : Fact (Nat.Prime p) := ⟨hp⟩
        have hdvd_card : p ∣ Fintype.card A := hn ▸ hdvdA
        obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card p hdvd_card
        let P : Subgroup A := Subgroup.zpowers a
        have hPcard : Fintype.card P = p := by
          rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, ha]
        by_cases hPtop : P = ⊤
        · refine ⟨⊥, ?_⟩
          rw [Subgroup.index_bot, Nat.card_eq_fintype_card]
          have hcardA : Fintype.card A = Fintype.card P := by
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hPtop]
            exact (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
          exact hcardA.trans hPcard
        · have : Fintype (A ⧸ P) := Fintype.ofFinite (A ⧸ P)
          have hmul : Fintype.card (A ⧸ P) * Fintype.card P = Fintype.card A := by
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
              ← Nat.card_eq_fintype_card]
            exact Subgroup.index_mul_card P
          have hlt : Fintype.card (A ⧸ P) < m := by
            rw [← hn, ← hmul, hPcard]
            have hpos : 0 < Fintype.card (A ⧸ P) := Fintype.card_pos
            have hp2 : 2 ≤ p := hp.two_le
            nlinarith
          by_cases hpdvd : p ∣ Fintype.card (A ⧸ P)
          · obtain ⟨Nbar, hNbar⟩ := ih (Fintype.card (A ⧸ P)) hlt (A ⧸ P) rfl hpdvd
            exact ⟨Nbar.comap (QuotientGroup.mk' P),
              (Subgroup.index_comap_of_surjective Nbar (QuotientGroup.mk'_surjective P)).trans
                hNbar⟩
          · let r := Fintype.card (A ⧸ P)
            let powR : A →* A := powMonoidHom r
            have hrange_le : powR.range ≤ P := by
              rintro _ ⟨x, rfl⟩
              rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply]
              change (QuotientGroup.mk' P) (x ^ r) = 1
              rw [map_pow]
              exact pow_card_eq_one
            have hrange_eq : powR.range = P := by
              refine le_antisymm hrange_le ?_
              rw [Subgroup.zpowers_le]
              have hcop : Nat.Coprime r p := (hp.coprime_iff_not_dvd.mpr hpdvd).symm
              refine ⟨a ^ Nat.gcdA r p, ?_⟩
              change (a ^ Nat.gcdA r p) ^ r = a
              rw [← zpow_natCast, ← zpow_mul, mul_comm (Nat.gcdA r p) (r : ℤ)]
              have hbez : (r : ℤ) * Nat.gcdA r p = 1 - (p : ℤ) * Nat.gcdB r p := by
                have hg := Nat.gcd_eq_gcd_ab r p
                rw [hcop.gcd_eq_one, Nat.cast_one] at hg
                linarith
              rw [hbez, zpow_sub, zpow_one, zpow_mul, zpow_natCast, ← ha, pow_orderOf_eq_one,
                one_zpow, inv_one, mul_one]
            refine ⟨powR.ker, ?_⟩
            have e := QuotientGroup.quotientKerEquivRange powR
            have hidx : powR.ker.index = Nat.card powR.range := Nat.card_congr e.toEquiv
            rw [hidx, hrange_eq, Nat.card_eq_fintype_card, hPcard]
  rcases homMaxAgreement_eq_of_isSolvable (G := G) (H := H) (Or.inl inferInstance) with
    ⟨hnone, h0, htriv⟩ | ⟨p, hp, hN, hh, hmin, hval⟩
  · left
    exact ⟨fun p hp hdvd hh => hnone p hp ((hnorm_iff p hp).mpr hdvd) hh, h0, htriv⟩
  · right
    exact ⟨p, hp, (hnorm_iff p hp).mp hN, hh,
      fun q hq hdvd hh' => hmin q hq ((hnorm_iff q hq).mpr hdvd) hh', hval⟩

end PaperLib.GroupTheory

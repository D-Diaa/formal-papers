module

public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Combinatorics.SimpleGraph.Matching

import PaperLib.Combinatorics.SetFamily.SunflowerThreshold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Erdős–Rado Sunflower, König–Egerváry, Crown, and Nemhauser–Trotter Kernels

Formalizes classical combinatorial kernelization theorems under standard Lean axioms:
(1) the Erdős–Rado sunflower kernel for `d`-Hitting Set; (2) the finite bipartite König–Egerváry
theorem proved directly via Hall's marriage theorem; (3) the crown reduction rule and Crown Lemma;
and (4) the Nemhauser–Trotter `2k`-vertex cover kernel via the bipartite double cover.

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.DHittingSetInstance`,
  `PaperLib.Computability.SchaeferHolantKernel.HasHittingSet`,
  `PaperLib.Computability.SchaeferHolantKernel.dHittingSetSunflowerKernel`
- `PaperLib.Computability.SchaeferHolantKernel.IsCrown`,
  `PaperLib.Computability.SchaeferHolantKernel.NemhauserTrotterDecomp`

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.sunflower_hittingSet_kernel`
- `PaperLib.Computability.SchaeferHolantKernel.bipartite_exists_matching_eq_vertexCover`
- `PaperLib.Computability.SchaeferHolantKernel.IsCrown.vertexCover_reduction`
- `PaperLib.Computability.SchaeferHolantKernel.exists_isCrown_of_indep_lt`
- `PaperLib.Computability.SchaeferHolantKernel.nemhauserTrotter_crownVertexCover_twoK`

## References

- P. Erdős and R. Rado, *Intersection theorems for systems of sets*, J. London Math. Soc. **35**
  (1960), 85–90, doi:10.1112/jlms/s1-35.1.85.
- G. L. Nemhauser and L. E. Trotter Jr., *Vertex packings: structural properties and algorithms*,
  Math. Program. **8** (1975), 232–248, doi:10.1007/BF01580444.
- M. Cygan et al., *Parameterized Algorithms*, Springer (2015), Ch. 2, ISBN 978-3-319-21274-6,
  doi:10.1007/978-3-319-21275-3.
-/

public section

namespace PaperLib.Computability.SchaeferHolantKernel

/-! ## Section 1: Erdős–Rado Sunflower Kernel for `d`-Hitting Set -/

/-- An instance of the parameterized `d`-Hitting Set problem over a universe `V`. -/
@[ext]
structure DHittingSetInstance (V : Type*) where
  /-- The finite family of hyperedges to hit. -/
  sets : Finset (Finset V)
  /-- Upper bound on hyperedge cardinality. -/
  d : ℕ
  /-- Budget on hitting-set cardinality. -/
  k : ℕ
  /-- Every hyperedge has cardinality at most `d`. -/
  card_le : ∀ e ∈ sets, e.card ≤ d

/-- A `d`-Hitting Set instance has a hitting set if some `H` of size `≤ inst.k` meets all sets. -/
def HasHittingSet {V : Type*} [DecidableEq V] (inst : DHittingSetInstance V) : Prop :=
  ∃ H : Finset V, H.card ≤ inst.k ∧ ∀ e ∈ inst.sets, (H ∩ e).Nonempty

/-- Definitional unfolding of `HasHittingSet`. -/
theorem hasHittingSet_def {V : Type*} [DecidableEq V] (inst : DHittingSetInstance V) :
    HasHittingSet inst =
      (∃ H : Finset V, H.card ≤ inst.k ∧ ∀ e ∈ inst.sets, (H ∩ e).Nonempty) := by rfl

/-- Characterization of `HasHittingSet`. -/
@[grind =]
theorem hasHittingSet_iff {V : Type*} [DecidableEq V] {inst : DHittingSetInstance V} :
    HasHittingSet inst ↔
      ∃ H : Finset V, H.card ≤ inst.k ∧ ∀ e ∈ inst.sets, (H ∩ e).Nonempty := by rfl

/-- **Erdős–Rado Sunflower Reduction Rule for `d`-Hitting Set**. -/
theorem sunflower_hittingSet_reduction {V : Type*} [DecidableEq V]
    {ℱ 𝒮 : Finset (Finset V)} {C : Finset V} {k : ℕ} (hsub : 𝒮 ⊆ ℱ) (hcard : 𝒮.card = k + 1)
    (hcore : ∀ ⦃A⦄, A ∈ 𝒮 → ∀ ⦃B⦄, B ∈ 𝒮 → A ≠ B → A ∩ B = C) (hCsub : ∀ A ∈ 𝒮, C ⊆ A) :
    (∃ H : Finset V, H.card ≤ k ∧ ∀ e ∈ ℱ, (H ∩ e).Nonempty) ↔
      (∃ H : Finset V, H.card ≤ k ∧ ∀ e ∈ (ℱ \ 𝒮) ∪ {C}, (H ∩ e).Nonempty) := by
  refine ⟨fun ⟨H, hHk, hhit⟩ ↦ ⟨H, hHk, fun e he ↦ ?_⟩,
    fun ⟨H, hHk, hhit⟩ ↦ ⟨H, hHk, fun e he ↦ ?_⟩⟩
  · rcases Finset.mem_union.mp he with he' | heC
    · exact hhit e (Finset.mem_sdiff.mp he').1
    · rw [Finset.mem_singleton.mp heC]; by_contra hdisj
      rw [Finset.not_nonempty_iff_eq_empty] at hdisj
      have hpet : ∀ A : 𝒮, ∃ x ∈ H, x ∈ A.1 \ C := fun A ↦ by
        rcases hhit A.1 (hsub A.2) with ⟨x, hx⟩; rcases Finset.mem_inter.mp hx with ⟨hxH, hxA⟩
        exact ⟨x, hxH, Finset.mem_sdiff.mpr ⟨hxA, fun hxC ↦ by
          have : x ∈ H ∩ C := Finset.mem_inter.mpr ⟨hxH, hxC⟩; simp [hdisj] at this⟩⟩
      choose f hfH hfP using hpet
      have hinj : Function.Injective f := fun A B hAB ↦ by
        by_contra hne
        exact (Finset.mem_sdiff.mp (hfP A)).2 (hcore A.2 B.2 (fun h ↦ hne (Subtype.ext h)) ▸
          Finset.mem_inter.mpr
            ⟨(Finset.mem_sdiff.mp (hfP A)).1, hAB ▸ (Finset.mem_sdiff.mp (hfP B)).1⟩)
      have hle : 𝒮.card ≤ H.card := by
        rw [← Fintype.card_coe, ← Finset.card_univ, ← Finset.card_image_of_injective _ hinj]
        exact Finset.card_le_card fun _ hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨A, _, rfl⟩; exact hfH A
      omega
  · by_cases heS : e ∈ 𝒮
    · rcases hhit C (Finset.mem_union_right _ (Finset.mem_singleton_self C)) with ⟨x, hx⟩
      exact ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
        hCsub e heS (Finset.mem_inter.mp hx).2⟩⟩
    · exact hhit e (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, heS⟩))

private lemma exists_sunflower_of_antichain_card_gt {V : Type*} [DecidableEq V]
    {ℱ : Finset (Finset V)} {d k : ℕ} (hk : 1 ≤ k) (hle : ∀ e ∈ ℱ, e.card ≤ d)
    (hanti : ∀ A ∈ ℱ, ∀ B ∈ ℱ, ¬ (A ⊂ B)) (hcard : (k + 1) ^ d * d.factorial < ℱ.card) :
    ∃ 𝒮 ⊆ ℱ, 𝒮.card = k + 1 ∧ Sunflower.IsProperSunflower (𝒮 : Set (Finset V)) := by
  classical
  let pad : Finset V → Finset (V ⊕ (Finset V × ℕ)) := fun A ↦
    A.image Sum.inl ∪ (Finset.range (d - A.card)).image (fun i ↦ Sum.inr (A, i))
  have hpad_card : ∀ A ∈ ℱ, (pad A).card = d := fun A hA ↦ by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h),
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _
        (fun _ _ h ↦ by injection h with h'; exact (Prod.mk.inj h').2),
      Finset.card_range]
    have := hle A hA; omega
  have hpad_inj : Function.Injective pad := fun A B hAB ↦ by
    ext v; simpa [pad] using show Sum.inl v ∈ pad A ↔ Sum.inl v ∈ pad B by rw [hAB]
  let ℱ' : Finset (Finset (V ⊕ (Finset V × ℕ))) := ℱ.image pad
  have hsz : (ℱ' : Set (Finset (V ⊕ (Finset V × ℕ)))).Sized d := fun _ hX ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hX) with ⟨A, hA, rfl⟩; exact hpad_card A hA
  have hcard' : Finset.sunflowerThreshold d (k + 1) < ℱ'.card := by
    rw [show ℱ'.card = ℱ.card from Finset.card_image_of_injective _ hpad_inj]
    exact lt_of_le_of_lt ((Finset.sunflowerThreshold_le_factorial_mul_pow d (k + 1)).trans
      (Nat.mul_le_mul_right d.factorial (Nat.pow_le_pow_left (Nat.le_succ k) d)))
      (by simpa using hcard)
  rcases Finset.exists_isProperSunflower_of_sunflowerThreshold_lt hsz hcard' with
    ⟨𝒮', h𝒮'sub, h𝒮'card, h𝒮'sf⟩
  rcases Sunflower.isProperSunflower_iff.mp h𝒮'sf with ⟨C', hC'inter, _⟩
  let 𝒮 := ℱ.filter fun A ↦ pad A ∈ 𝒮'
  have h𝒮_img : 𝒮.image pad = 𝒮' := by
    ext X; simp only [𝒮, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨_, ⟨_, hA⟩, h⟩ ↦ h ▸ hA, fun hX ↦ by
      rcases Finset.mem_image.mp (h𝒮'sub hX) with ⟨A, hA, rfl⟩; exact ⟨A, ⟨hA, hX⟩, rfl⟩⟩
  have h𝒮_card : 𝒮.card = k + 1 := by
    rw [← Finset.card_image_of_injective 𝒮 hpad_inj, h𝒮_img, h𝒮'card]
  rcases Finset.one_lt_card.mp (by omega : 1 < 𝒮.card) with ⟨A₀, hA₀, B₀, hB₀, hne₀⟩
  let C₀ : Finset V := A₀ ∩ B₀
  have hC'eq : C' = C₀.image Sum.inl := by
    rw [← hC'inter (Finset.mem_coe.mpr (Finset.mem_filter.mp hA₀).2)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hB₀).2) (fun h ↦ hne₀ (hpad_inj h))]
    ext x; rcases x with v | ⟨W, i⟩
    · simp [pad, C₀]
    · simp only [Finset.mem_inter, pad, Finset.mem_union, Finset.mem_image, reduceCtorEq,
        and_false, exists_false, false_or, Sum.inr.injEq, Prod.mk.injEq]
      exact ⟨fun ⟨⟨_, _, h1, _⟩, ⟨_, _, h2, _⟩⟩ ↦ (hne₀ (h1.trans h2.symm)).elim, False.elim⟩
  refine ⟨𝒮, Finset.filter_subset _ _, h𝒮_card,
    Sunflower.isProperSunflower_iff.mpr ⟨C₀, ?_, ?_⟩⟩
  · intro A hA B hB hne
    have hp : pad A ∩ pad B = C₀.image Sum.inl := hC'eq ▸
      hC'inter (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2)
        (fun h ↦ hne (hpad_inj h))
    ext v
    simpa [pad] using show Sum.inl v ∈ pad A ∩ pad B ↔ Sum.inl v ∈ C₀.image Sum.inl by rw [hp]
  · intro A hA hempty
    rcases Finset.exists_mem_ne (by omega : 1 < 𝒮.card) A with ⟨B, hB, hBA⟩
    have hp : pad A ∩ pad B = C₀.image Sum.inl := hC'eq ▸
      hC'inter (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp hB).2) (fun h ↦ hBA (hpad_inj h).symm)
    have hAB : A ⊆ B := fun v hv ↦ by
      have : Sum.inl v ∈ pad A ∩ pad B := by
        rw [hp]; exact Finset.mem_image_of_mem _ (Finset.sdiff_eq_empty_iff_subset.mp hempty hv)
      simpa [pad] using (Finset.mem_inter.mp this).2
    exact hanti A (Finset.filter_subset _ _ (Finset.mem_coe.mp hA)) B (Finset.filter_subset _ _ hB)
      (lt_of_le_of_ne hAB hBA.symm)

private lemma sf_core_card_and_lt {V : Type*} [DecidableEq V] {inst : DHittingSetInstance V}
    {𝒮 : Finset (Finset V)} {C₀ : Finset V} (h0 : inst.k ≠ 0) (hsub : 𝒮 ⊆ inst.sets)
    (hcard : 𝒮.card = inst.k + 1) (hinter : ∀ ⦃A⦄, A ∈ (𝒮 : Set _) → ∀ ⦃B⦄, B ∈ (𝒮 : Set _) →
      A ≠ B → A ∩ B = C₀) :
    (∀ A ∈ 𝒮, C₀ ⊆ A) ∧ C₀.card ≤ inst.d ∧ ((inst.sets \ 𝒮) ∪ {C₀}).card < inst.sets.card := by
  have h1lt : 1 < 𝒮.card := by omega
  have hCsub : ∀ A ∈ 𝒮, C₀ ⊆ A := fun A hA ↦ by
    rcases Finset.exists_mem_ne h1lt A with ⟨B, hB, hBA⟩
    exact (hinter (Finset.mem_coe.mpr hA) (Finset.mem_coe.mpr hB) hBA.symm) ▸
      Finset.inter_subset_left
  have hCcard : C₀.card ≤ inst.d := by
    rcases Finset.one_lt_card.mp h1lt with ⟨A, hA, _⟩
    exact (Finset.card_le_card (hCsub A hA)).trans (inst.card_le A (hsub hA))
  have hlt : ((inst.sets \ 𝒮) ∪ {C₀}).card < inst.sets.card := by
    have : ((inst.sets \ 𝒮) ∪ {C₀}).card ≤ (inst.sets \ 𝒮).card + 1 :=
      (Finset.card_union_le _ _).trans (by simp)
    have := Finset.card_sdiff_of_subset hsub; have := Finset.card_le_card hsub; omega
  exact ⟨hCsub, hCcard, hlt⟩

/-- Constructive recursive Erdős–Rado sunflower kernelization for `d`-Hitting Set. -/
noncomputable def dHittingSetSunflowerKernel {V : Type*} [DecidableEq V]
    (inst : DHittingSetInstance V) : DHittingSetInstance V := by
  classical
  exact
    if h0 : inst.k = 0 then
      if inst.sets = ∅ then inst
      else ⟨{∅}, inst.d, 0, fun e he ↦ by simp [Finset.mem_singleton.mp he]⟩
    else if hempty : ∅ ∈ inst.sets then
      ⟨{∅}, inst.d, inst.k, fun e he ↦ by simp [Finset.mem_singleton.mp he]⟩
    else if hdom : ∃ A ∈ inst.sets, ∃ B ∈ inst.sets, A ⊂ B then
      dHittingSetSunflowerKernel ⟨inst.sets.erase (Classical.choose (Classical.choose_spec hdom).2),
        inst.d, inst.k, fun e he ↦ inst.card_le e (Finset.mem_of_mem_erase he)⟩
    else if hsf : ∃ 𝒮 ⊆ inst.sets, 𝒮.card = inst.k + 1 ∧
        Sunflower.IsProperSunflower (𝒮 : Set (Finset V)) then
      have h := sf_core_card_and_lt h0 (Classical.choose_spec hsf).1
        (Classical.choose_spec hsf).2.1
        (Classical.choose_spec
          (Sunflower.isProperSunflower_iff.mp (Classical.choose_spec hsf).2.2)).1
      dHittingSetSunflowerKernel ⟨(inst.sets \ Classical.choose hsf) ∪
          {Classical.choose (Sunflower.isProperSunflower_iff.mp (Classical.choose_spec hsf).2.2)},
        inst.d, inst.k, fun e he ↦ by
          rcases Finset.mem_union.mp he with he' | heC
          · exact inst.card_le e (Finset.mem_sdiff.mp he').1
          · exact Finset.mem_singleton.mp heC ▸ h.2.1⟩
    else inst
termination_by inst.sets.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem (Classical.choose_spec (Classical.choose_spec hdom).2).1
  · exact (sf_core_card_and_lt h0 (Classical.choose_spec hsf).1
      (Classical.choose_spec hsf).2.1
      (Classical.choose_spec
        (Sunflower.isProperSunflower_iff.mp (Classical.choose_spec hsf).2.2)).1).2.2

/-- **Erdős–Rado Sunflower Kernel Theorem for `d`-Hitting Set**. -/
theorem sunflower_hittingSet_kernel {V : Type*} [DecidableEq V] (inst : DHittingSetInstance V) :
    let inst' := dHittingSetSunflowerKernel inst
    inst'.d = inst.d ∧ inst'.k = inst.k ∧ (HasHittingSet inst' ↔ HasHittingSet inst) ∧
    inst'.sets.card ≤ (inst.k + 1) ^ inst.d * inst.d.factorial ∧
    (inst'.sets.biUnion id).card ≤ inst.d * ((inst.k + 1) ^ inst.d * inst.d.factorial) := by
  classical
  have hmain : ∀ n (inst : DHittingSetInstance V), inst.sets.card = n →
      let inst' := dHittingSetSunflowerKernel inst
      inst'.d = inst.d ∧ inst'.k = inst.k ∧ (HasHittingSet inst' ↔ HasHittingSet inst) ∧
      inst'.sets.card ≤ (inst.k + 1) ^ inst.d * inst.d.factorial := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro inst hcard; unfold dHittingSetSunflowerKernel; split_ifs with h0 hnil hempty hdom hsf
      · exact ⟨rfl, rfl, Iff.rfl, by simp [hnil]⟩
      · refine ⟨rfl, h0.symm, ⟨fun ⟨_, _, hh⟩ ↦ by rcases hh ∅ (by simp) with ⟨_, hx⟩; simp at hx,
          fun ⟨H, hHk, hh⟩ ↦ by
            have hH0 : H = ∅ := Finset.card_eq_zero.mp (by omega)
            rcases Finset.nonempty_iff_ne_empty.mpr hnil with ⟨e, he⟩
            rcases hh e he with ⟨_, hx⟩; simp [hH0] at hx⟩,
          by simpa [h0] using Nat.succ_le_of_lt (Nat.factorial_pos inst.d)⟩
      · exact ⟨rfl, rfl, ⟨fun ⟨_, _, hh⟩ ↦ by rcases hh ∅ (by simp) with ⟨_, hx⟩; simp at hx,
          fun ⟨_, _, hh⟩ ↦ by rcases hh ∅ hempty with ⟨_, hx⟩; simp at hx⟩,
          by simpa using Nat.succ_le_of_lt (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _))
            (Nat.factorial_pos _))⟩
      · have hA := Classical.choose_spec hdom; have hB := Classical.choose_spec hA.2
        let inst₁ : DHittingSetInstance V := ⟨inst.sets.erase (Classical.choose hA.2), inst.d,
          inst.k, fun e he ↦ inst.card_le e (Finset.mem_of_mem_erase he)⟩
        rcases ih inst₁.sets.card (hcard ▸ Finset.card_erase_lt_of_mem hB.1) inst₁ rfl with
          ⟨hd1, hk1, hhit1, hsz1⟩
        refine ⟨hd1, hk1, hhit1.trans ⟨fun ⟨H, hHk, hh⟩ ↦ ⟨H, hHk, fun e he ↦ ?_⟩,
          fun ⟨H, hHk, hh⟩ ↦ ⟨H, hHk, fun e he ↦ hh e (Finset.mem_of_mem_erase he)⟩⟩, hsz1⟩
        by_cases heB : e = Classical.choose hA.2
        · subst heB; rcases hh (Classical.choose hdom)
            (Finset.mem_erase.mpr ⟨ne_of_lt hB.2, hA.1⟩) with ⟨x, hx⟩
          exact ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
            hB.2.le (Finset.mem_inter.mp hx).2⟩⟩
        · exact hh e (Finset.mem_erase.mpr ⟨heB, he⟩)
      · have h𝒮 := Classical.choose_spec hsf
        have hC := Classical.choose_spec (Sunflower.isProperSunflower_iff.mp h𝒮.2.2)
        have hinfo := sf_core_card_and_lt h0 h𝒮.1 h𝒮.2.1 hC.1
        let inst₁ : DHittingSetInstance V := ⟨(inst.sets \ Classical.choose hsf) ∪
          {Classical.choose (Sunflower.isProperSunflower_iff.mp h𝒮.2.2)}, inst.d, inst.k,
          fun e he ↦ by
            rcases Finset.mem_union.mp he with he' | heC
            · exact inst.card_le e (Finset.mem_sdiff.mp he').1
            · exact Finset.mem_singleton.mp heC ▸ hinfo.2.1⟩
        rcases ih inst₁.sets.card (hcard ▸ hinfo.2.2) inst₁ rfl with ⟨hd1, hk1, hhit1, hsz1⟩
        exact ⟨hd1, hk1, hhit1.trans (sunflower_hittingSet_reduction h𝒮.1 h𝒮.2.1
          (fun _ hA _ hB hne ↦ hC.1 (Finset.mem_coe.mpr hA) (Finset.mem_coe.mpr hB) hne)
          hinfo.1).symm, hsz1⟩
      · refine ⟨rfl, rfl, Iff.rfl, ?_⟩; by_contra hgt; push Not at hdom hgt
        exact hsf (exists_sunflower_of_antichain_card_gt (by omega) inst.card_le hdom hgt)
  rcases hmain inst.sets.card inst rfl with ⟨hd, hk, hhit, hsz⟩
  refine ⟨hd, hk, hhit, hsz, ?_⟩; let inst' := dHittingSetSunflowerKernel inst
  calc (inst'.sets.biUnion id).card ≤ ∑ e ∈ inst'.sets, e.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ inst'.sets, inst.d := Finset.sum_le_sum fun e he ↦ hd ▸ inst'.card_le e he
    _ = inst.d * inst'.sets.card := by simp [Nat.mul_comm]
    _ ≤ inst.d * ((inst.k + 1) ^ inst.d * inst.d.factorial) := Nat.mul_le_mul_left _ hsz

/-- Non-vacuity witness for the Erdős–Rado sunflower `d`-Hitting Set kernel on a 3-edge star. -/
private theorem sunflower_hittingSet_kernel_star_witness :
    let inst : DHittingSetInstance (Fin 4) := ⟨{{0, 1}, {0, 2}, {0, 3}}, 2, 1, by decide⟩
    HasHittingSet inst ∧ HasHittingSet (dHittingSetSunflowerKernel inst) ∧
    (dHittingSetSunflowerKernel inst).sets.card ≤ (1 + 1) ^ 2 * (2 : ℕ).factorial := by
  intro inst; have hhit : HasHittingSet inst := ⟨{0}, by decide, by decide⟩
  rcases sunflower_hittingSet_kernel inst with ⟨_, _, hiff, hsz, _⟩
  exact ⟨hhit, hiff.mpr hhit, hsz⟩

/-! ## Section 2: König–Egerváry, Crown Decomposition, and Nemhauser–Trotter `2k` Kernel -/

private lemma bipartite_hall_side {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L]
    [DecidableEq R] (G : SimpleGraph (L ⊕ R))
    (hbipL : ∀ a b : L, ¬ G.Adj (.inl a) (.inl b)) (hbipR : ∀ a b : R, ¬ G.Adj (.inr a) (.inr b))
    {C : Finset (L ⊕ R)} (hC : G.IsVertexCover (C : Set (L ⊕ R)))
    (hmin : ∀ C' : Finset (L ⊕ R), G.IsVertexCover (C' : Set (L ⊕ R)) → C.card ≤ C'.card) :
    let A : Finset L := Finset.univ.filter fun l ↦ Sum.inl l ∈ C
    let B : Finset R := Finset.univ.filter fun r ↦ Sum.inr r ∈ C
    ∃ f : A → R, Function.Injective f ∧ ∀ a : A, f a ∉ B ∧ G.Adj (.inl a.1) (.inr (f a)) := by
  classical
  intro A B
  let t : A → Finset R := fun a ↦ Finset.univ.filter fun r ↦ r ∉ B ∧ G.Adj (.inl a.1) (.inr r)
  have hHall : ∀ S : Finset A, S.card ≤ (S.biUnion t).card := fun S ↦ by
    let S_L : Finset L := S.image Subtype.val
    let C' : Finset (L ⊕ R) :=
      (C \ S_L.image (Sum.inl : L → L ⊕ R)) ∪ (S.biUnion t).image (Sum.inr : R → L ⊕ R)
    have hC' : G.IsVertexCover (C' : Set (L ⊕ R)) := fun {u v} huv ↦ by
      have handle : ∀ l r, G.Adj (.inl l) (.inr r) → Sum.inl l ∈ C' ∨ Sum.inr r ∈ C' :=
        fun l r hlr ↦ by
          by_cases hrB : r ∈ B
          · exact Or.inr (Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hrB).2, by simp⟩))
          · by_cases hlS : l ∈ S_L
            · rcases Finset.mem_image.mp hlS with ⟨a, haS, rfl⟩
              exact Or.inr (Finset.mem_union_right _ (Finset.mem_image_of_mem _
                (Finset.mem_biUnion.mpr ⟨a, haS, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hrB, hlr⟩⟩)))
            · refine Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, by simp [hlS]⟩))
              rcases hC hlr with h1 | h2
              · exact Finset.mem_coe.mp h1
              · exact (hrB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_coe.mp h2⟩)).elim
      rcases u with l₁ | r₁ <;> rcases v with l₂ | r₂
      · exact (hbipL l₁ l₂ huv).elim
      · simpa [Finset.mem_coe] using handle l₁ r₂ huv
      · simpa [Finset.mem_coe, or_comm] using handle l₂ r₁ huv.symm
      · exact (hbipR r₁ r₂ huv).elim
    have hsub : S_L.image (Sum.inl : L → L ⊕ R) ⊆ C := fun _ hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨_, hl, rfl⟩
      rcases Finset.mem_image.mp hl with ⟨a, _, rfl⟩; exact (Finset.mem_filter.mp a.2).2
    have hle := hmin C' hC'
    have h1 := Finset.card_union_le (C \ S_L.image (Sum.inl : L → L ⊕ R))
      ((S.biUnion t).image (Sum.inr : R → L ⊕ R))
    have h2 : (C \ S_L.image (Sum.inl : L → L ⊕ R)).card = C.card - S.card := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Subtype.val_injective]
    have h3 : ((S.biUnion t).image (Sum.inr : R → L ⊕ R)).card = (S.biUnion t).card :=
      Finset.card_image_of_injective _ Sum.inr_injective
    have h4 : S.card ≤ C.card := by
      rw [← Finset.card_image_of_injective S Subtype.val_injective,
        ← Finset.card_image_of_injective S_L
          (Sum.inl_injective : Function.Injective (Sum.inl : L → L ⊕ R))]
      exact Finset.card_le_card hsub
    dsimp only [C'] at hle; omega
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall with ⟨f, hfinj, hfmem⟩
  exact ⟨f, hfinj, fun a ↦ (Finset.mem_filter.mp (hfmem a)).2⟩

/-- **Finite Bipartite König–Egerváry Theorem** (proved directly via Hall's marriage theorem). -/
theorem bipartite_exists_matching_eq_vertexCover {L R : Type*} [Finite L] [Finite R]
    (G : SimpleGraph (L ⊕ R))
    (hbipL : ∀ a b : L, ¬ G.Adj (.inl a) (.inl b)) (hbipR : ∀ a b : R, ¬ G.Adj (.inr a) (.inr b)) :
    ∃ (C : Finset (L ⊕ R)) (M : G.Subgraph), G.IsVertexCover (C : Set (L ⊕ R)) ∧
      (∀ C' : Finset (L ⊕ R), G.IsVertexCover (C' : Set (L ⊕ R)) → C.card ≤ C'.card) ∧
      M.IsMatching ∧ M.edgeSet.ncard = C.card := by
  classical
  let _ := Fintype.ofFinite L; let _ := Fintype.ofFinite R
  rcases Finset.exists_min_image (Finset.univ.filter fun C : Finset (L ⊕ R) ↦
    G.IsVertexCover (C : Set (L ⊕ R))) Finset.card ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun {v _} _ ↦ Or.inl (Finset.mem_coe.mpr (Finset.mem_univ v))⟩⟩ with
    ⟨C, hCmem, hCmin⟩
  have hC : G.IsVertexCover (C : Set (L ⊕ R)) := (Finset.mem_filter.mp hCmem).2
  have hmin : ∀ C' : Finset (L ⊕ R), G.IsVertexCover (C' : Set (L ⊕ R)) → C.card ≤ C'.card :=
    fun C' hC' ↦ hCmin C' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC'⟩)
  let A : Finset L := Finset.univ.filter fun l ↦ Sum.inl l ∈ C
  let B : Finset R := Finset.univ.filter fun r ↦ Sum.inr r ∈ C
  have hC_card : C.card = A.card + B.card := by
    rw [show C = A.image Sum.inl ∪ B.image Sum.inr by ext x; rcases x with l | r <;> simp [A, B],
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h),
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  rcases bipartite_hall_side G hbipL hbipR hC hmin with ⟨f, hfinj, hf⟩
  let Gswap : SimpleGraph (R ⊕ L) :=
    { Adj := fun x y ↦ G.Adj x.swap y.swap, symm := ⟨fun _ _ h ↦ h.symm⟩,
      loopless := ⟨fun x h ↦ G.loopless.irrefl x.swap h⟩ }
  let Cswap : Finset (R ⊕ L) := C.image Sum.swap
  have hCswap : Gswap.IsVertexCover (Cswap : Set (R ⊕ L)) := fun {x y} hxy ↦
    (hC hxy).imp (fun h ↦ Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨x.swap, Finset.mem_coe.mp h, by cases x <;> rfl⟩)) (fun h ↦ Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨y.swap, Finset.mem_coe.mp h, by cases y <;> rfl⟩))
  have hminSwap : ∀ C' : Finset (R ⊕ L), Gswap.IsVertexCover (C' : Set (R ⊕ L)) →
      Cswap.card ≤ C'.card := fun C' hC' ↦ by
    calc Cswap.card = C.card := Finset.card_image_of_injective _ (Equiv.sumComm L R).injective
      _ ≤ (C'.image Sum.swap).card := hmin _ fun {x y} hxy ↦
          (hC' (show Gswap.Adj x.swap y.swap by simpa [Gswap] using hxy)).imp
            (fun h ↦ Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨x.swap, Finset.mem_coe.mp h, by cases x <;> rfl⟩))
            (fun h ↦ Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨y.swap, Finset.mem_coe.mp h, by cases y <;> rfl⟩))
      _ = C'.card := Finset.card_image_of_injective _ (Equiv.sumComm R L).injective
  rcases bipartite_hall_side Gswap hbipR hbipL hCswap hminSwap with ⟨g₀, hg₀inj, hg₀⟩
  have hBswap : (Finset.univ.filter fun r : R ↦ Sum.inl r ∈ Cswap) = B := by
    ext r; simp [Cswap, B, Finset.mem_image]
  have hAswap : (Finset.univ.filter fun l : L ↦ Sum.inr l ∈ Cswap) = A := by
    ext l; simp [Cswap, A, Finset.mem_image]
  let g : B → L := fun b ↦ g₀ ⟨b.1, hBswap.symm ▸ b.2⟩
  have hginj : Function.Injective g := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (hg₀inj h))
  have hg : ∀ b : B, g b ∉ A ∧ G.Adj (.inl (g b)) (.inr b.1) := fun b ↦
    let hb := hg₀ ⟨b.1, hBswap.symm ▸ b.2⟩; ⟨hAswap ▸ hb.1, hb.2.symm⟩
  let edgeL : A → Sym2 (L ⊕ R) := fun a ↦ s(.inl a.1, .inr (f a))
  let edgeR : B → Sym2 (L ⊕ R) := fun b ↦ s(.inl (g b), .inr b.1)
  let E : Finset (Sym2 (L ⊕ R)) := Finset.univ.image edgeL ∪ Finset.univ.image edgeR
  have hEmem : ∀ {u v}, s(u, v) ∈ E → (∃ a : A, (u = .inl a.1 ∧ v = .inr (f a)) ∨
      (u = .inr (f a) ∧ v = .inl a.1)) ∨
      (∃ b : B, (u = .inl (g b) ∧ v = .inr b.1) ∨ (u = .inr b.1 ∧ v = .inl (g b))) := by
    intro u v h; rcases Finset.mem_union.mp h with hL | hR
    · rcases Finset.mem_image.mp hL with ⟨a, _, heq⟩; exact Or.inl ⟨a, Sym2.eq_iff.mp heq.symm⟩
    · rcases Finset.mem_image.mp hR with ⟨b, _, heq⟩; exact Or.inr ⟨b, Sym2.eq_iff.mp heq.symm⟩
  let M : G.Subgraph :=
    { verts := {u | ∃ v, s(u, v) ∈ E}, Adj := fun u v ↦ s(u, v) ∈ E
      edge_vert := fun h ↦ ⟨_, h⟩, symm := ⟨fun _ _ h ↦ Sym2.eq_swap ▸ h⟩
      adj_sub := fun h ↦ by
        rcases hEmem h with ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
          first | exact (hf a).2 | exact (hf a).2.symm | exact (hg b).2 | exact (hg b).2.symm }
  have hMatch : M.IsMatching := fun u ⟨v, hv⟩ ↦ ⟨v, hv, fun w hw ↦ by
    rcases u with l | r
    · have hL : ∀ z, s(.inl l, z) ∈ E → (∃ a : A, l = a.1 ∧ z = .inr (f a)) ∨
          (∃ b : B, l = g b ∧ z = .inr b.1) := fun z hz ↦ by
        rcases hEmem hz with ⟨a, ⟨h1, h2⟩ | ⟨h1, _⟩⟩ | ⟨b, ⟨h1, h2⟩ | ⟨h1, _⟩⟩ <;>
          first | exact Or.inl ⟨a, Sum.inl.inj h1, h2⟩ | exact Or.inr ⟨b, Sum.inl.inj h1, h2⟩ |
            cases h1
      rcases hL v hv with ⟨a₁, h1, rfl⟩ | ⟨b₁, h1, rfl⟩ <;>
        rcases hL w hw with ⟨a₂, h2, rfl⟩ | ⟨b₂, h2, rfl⟩
      · exact congrArg (fun x : A ↦ Sum.inr (f x)) (Subtype.ext (h1.symm.trans h2)).symm
      · exact ((hg b₂).1 ((h1.symm.trans h2).symm ▸ a₁.2)).elim
      · exact ((hg b₁).1 ((h1.symm.trans h2) ▸ a₂.2)).elim
      · exact congrArg (fun x : B ↦ Sum.inr x.1) (hginj (h1.symm.trans h2)).symm
    · have hR : ∀ z, s(.inr r, z) ∈ E → (∃ a : A, r = f a ∧ z = .inl a.1) ∨
          (∃ b : B, r = b.1 ∧ z = .inl (g b)) := fun z hz ↦ by
        rcases hEmem hz with ⟨a, ⟨h1, _⟩ | ⟨h1, h2⟩⟩ | ⟨b, ⟨h1, _⟩ | ⟨h1, h2⟩⟩ <;>
          first | exact Or.inl ⟨a, Sum.inr.inj h1, h2⟩ | exact Or.inr ⟨b, Sum.inr.inj h1, h2⟩ |
            cases h1
      rcases hR v hv with ⟨a₁, h1, rfl⟩ | ⟨b₁, h1, rfl⟩ <;>
        rcases hR w hw with ⟨a₂, h2, rfl⟩ | ⟨b₂, h2, rfl⟩
      · exact congrArg (fun x : A ↦ Sum.inl x.1) (hfinj (h1.symm.trans h2)).symm
      · exact ((hf a₁).1 ((h1.symm.trans h2) ▸ b₂.2)).elim
      · exact ((hf a₂).1 ((h1.symm.trans h2).symm ▸ b₁.2)).elim
      · exact congrArg (fun x : B ↦ Sum.inl (g x)) (Subtype.ext (h1.symm.trans h2)).symm⟩
  have hinjL : Function.Injective edgeL := fun _ _ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1,
      _⟩ <;> [exact Subtype.ext (Sum.inl.inj h1); cases h1]
  have hinjR : Function.Injective edgeR := fun _ _ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1,
      _⟩ <;> [exact Subtype.ext (Sum.inr.inj h2); cases h1]
  have hdisjE : Disjoint (Finset.univ.image edgeL) (Finset.univ.image edgeR) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨b, _, h⟩
      rcases Sym2.eq_iff.mp h with ⟨hL, _⟩ | ⟨hL, _⟩ <;>
        [exact (hg b).1 (Sum.inl.inj hL ▸ a.2); cases hL]
  refine ⟨C, M, hC, hmin, hMatch, ?_⟩
  rw [show M.edgeSet = (E : Set (Sym2 (L ⊕ R))) by ext e; exact Sym2.ind (fun _ _ ↦ Iff.rfl) e,
    Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisjE,
    Finset.card_image_of_injective _ hinjL, Finset.card_image_of_injective _ hinjR,
    Finset.card_univ, Finset.card_univ, Fintype.card_coe, Fintype.card_coe, hC_card]

/-- A pair `(C, H)` is a **crown** in `G`. -/
def IsCrown {V : Type*} (G : SimpleGraph V) (C H : Finset V) : Prop :=
  C.Nonempty ∧ Disjoint C H ∧ G.IsIndepSet (C : Set V) ∧
  (∀ v ∈ C, ∀ w : V, G.Adj v w → w ∈ H) ∧
  ∃ f : H → C, Function.Injective f ∧ ∀ h : H, G.Adj h.1 (f h).1

/-- Definitional unfolding of `IsCrown`. -/
theorem isCrown_def {V : Type*} (G : SimpleGraph V) (C H : Finset V) :
    IsCrown G C H = (C.Nonempty ∧ Disjoint C H ∧ G.IsIndepSet (C : Set V) ∧
      (∀ v ∈ C, ∀ w : V, G.Adj v w → w ∈ H) ∧
      ∃ f : H → C, Function.Injective f ∧ ∀ h : H, G.Adj h.1 (f h).1) := by rfl

/-- Characterization of `IsCrown`. -/
@[grind =]
theorem isCrown_iff {V : Type*} {G : SimpleGraph V} {C H : Finset V} :
    IsCrown G C H ↔ C.Nonempty ∧ Disjoint C H ∧ G.IsIndepSet (C : Set V) ∧
      (∀ v ∈ C, ∀ w : V, G.Adj v w → w ∈ H) ∧
      ∃ f : H → C, Function.Injective f ∧ ∀ h : H, G.Adj h.1 (f h).1 := by rfl

private lemma vc_reduction_of_matching {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C H : Finset V} (hdisj : Disjoint C H) (hN : ∀ v ∈ C, ∀ w : V, G.Adj v w → w ∈ H)
    {f : H → C} (hfinj : Function.Injective f) (hfadj : ∀ h : H, G.Adj h.1 (f h).1) (k : ℕ) :
    (∃ S : Finset V, S.card ≤ k ∧ G.IsVertexCover (S : Set V)) ↔
      H.card ≤ k ∧ ∃ T : Finset {v : V // v ∉ (C ∪ H : Finset V)},
        T.card ≤ k - H.card ∧
        (G.induce ((C ∪ H : Finset V)ᶜ : Set V)).IsVertexCover (T : Set _) := by
  refine ⟨fun ⟨S, hSk, hS⟩ ↦ ?_, fun ⟨hHk, T, hTk, hT⟩ ↦ ?_⟩
  · have hmatch_le : (H \ S).card ≤ (S ∩ C).card := by
      let g : {h : V // h ∈ H \ S} → V := fun x ↦ (f ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩).1
      have hginj : Function.Injective g := fun _ _ hxy ↦
        Subtype.ext (Subtype.mk.inj (hfinj (Subtype.ext hxy)))
      rw [← Fintype.card_coe, ← Finset.card_univ, ← Finset.card_image_of_injective _ hginj]
      exact Finset.card_le_card fun _ hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
        refine Finset.mem_inter.mpr ⟨?_, (f ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩).2⟩
        rcases hS (hfadj ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩) with hxS | hfxS
        · exact ((Finset.mem_sdiff.mp x.2).2 (Finset.mem_coe.mp hxS)).elim
        · exact Finset.mem_coe.mp hfxS
    have hcard_split : S.card = (S \ (C ∪ H)).card + (S ∩ C).card + (S ∩ H).card := by
      have h1 := Finset.card_sdiff_add_card_inter S (C ∪ H)
      have h2 : (S ∩ (C ∪ H)).card = (S ∩ C).card + (S ∩ H).card := by
        rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint
          (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)]
      omega
    have hH_split : H.card = (H \ S).card + (S ∩ H).card := by
      have := Finset.card_sdiff_add_card_inter H S; rw [Finset.inter_comm] at this; exact this.symm
    let S_rem : Finset V := S \ (C ∪ H)
    let T : Finset {v : V // v ∉ (C ∪ H : Finset V)} := S_rem.attach.map
      ⟨fun x : {v // v ∈ S_rem} ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩,
       fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {v : V // v ∉ (C ∪ H : Finset V)} → V) h)⟩
    refine ⟨by omega, T, by simpa [T, S_rem] using (by omega : (S \ (C ∪ H)).card ≤ k - H.card),
      fun {u v} huv ↦ (hS huv).imp (fun hu ↦ Finset.mem_coe.mpr (Finset.mem_map.mpr
        ⟨⟨u.1, Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hu, u.2⟩⟩, Finset.mem_attach _ _,
          Subtype.ext rfl⟩)) (fun hv ↦ Finset.mem_coe.mpr (Finset.mem_map.mpr
        ⟨⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hv, v.2⟩⟩, Finset.mem_attach _ _,
          Subtype.ext rfl⟩))⟩
  · refine ⟨H ∪ T.image Subtype.val, (Finset.card_union_le _ _).trans
      (by rw [Finset.card_image_of_injective _ Subtype.val_injective]; omega), fun {u v} huv ↦ ?_⟩
    by_cases huH : u ∈ H; · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ huH))
    by_cases hvH : v ∈ H; · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_union_left _ hvH))
    by_cases huC : u ∈ C
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_union_left _ (hN u huC v huv)))
    by_cases hvC : v ∈ C
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ (hN v hvC u huv.symm)))
    have hu' : u ∉ (C ∪ H : Finset V) := by simp [huC, huH]
    have hv' : v ∉ (C ∪ H : Finset V) := by simp [hvC, hvH]
    exact (hT (show (G.induce _).Adj ⟨u, hu'⟩ ⟨v, hv'⟩ from huv)).imp
      (fun h ↦ Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨u, hu'⟩, Finset.mem_coe.mp h, rfl⟩)))
      (fun h ↦ Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨v, hv'⟩, Finset.mem_coe.mp h, rfl⟩)))

/-- **Crown Reduction Rule for Vertex Cover**. -/
theorem IsCrown.vertexCover_reduction {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {C H : Finset V} (hcr : IsCrown G C H) (k : ℕ) :
    (∃ S : Finset V, S.card ≤ k ∧ G.IsVertexCover (S : Set V)) ↔
      H.card ≤ k ∧ ∃ T : Finset {v : V // v ∉ (C ∪ H : Finset V)},
        T.card ≤ k - H.card ∧
        (G.induce ((C ∪ H : Finset V)ᶜ : Set V)).IsVertexCover (T : Set _) := by
  rcases hcr with ⟨_, hdisj, _, hN, _, hfinj, hfadj⟩
  exact vc_reduction_of_matching hdisj hN hfinj hfadj k

/-- **Crown Lemma**: any independent set `I` with `#N_G(I) < #I` contains a crown `(C, H)`. -/
theorem exists_isCrown_of_indep_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hlt : (Finset.univ.filter fun w : V ↦ ∃ v ∈ I, G.Adj v w).card < I.card) :
    ∃ C H : Finset V, C ⊆ I ∧
      H ⊆ Finset.univ.filter (fun w : V ↦ ∃ v ∈ I, G.Adj v w) ∧ IsCrown G C H := by
  classical
  let N : Finset V := Finset.univ.filter fun w : V ↦ ∃ v ∈ I, G.Adj v w
  have hIN : Disjoint I N := Finset.disjoint_left.mpr fun v hvI hvN ↦ by
    rcases (Finset.mem_filter.mp hvN).2 with ⟨u, huI, huv⟩
    by_cases hvu : u = v <;> [exact G.loopless.irrefl v (hvu ▸ huv); exact hI huI hvI hvu huv]
  let B : SimpleGraph (N ⊕ I) :=
    { Adj := fun | .inl w, .inr u => G.Adj w.1 u.1 | .inr u, .inl w => G.Adj u.1 w.1 | _, _ => False
      symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | cases h | exact h.symm⟩
      loopless := ⟨fun x h ↦ by cases x <;> cases h⟩ }
  rcases bipartite_exists_matching_eq_vertexCover B (fun _ _ h ↦ h) (fun _ _ h ↦ h) with
    ⟨K, _, hK, hKmin, _, _⟩
  let K_N : Finset N := Finset.univ.filter fun w : N ↦ Sum.inl w ∈ K
  let K_I : Finset I := Finset.univ.filter fun u : I ↦ Sum.inr u ∈ K
  rcases bipartite_hall_side B (fun _ _ h ↦ h) (fun _ _ h ↦ h) hK hKmin with ⟨f, hfinj, hf⟩
  let C : Finset V := (Finset.univ \ K_I).image Subtype.val
  let H : Finset V := K_N.image Subtype.val
  have hcovN : B.IsVertexCover (((Finset.univ : Finset N).image (Sum.inl : N →
    N ⊕ I)) : Set _) := by
    intro x y hxy; cases x <;> cases y
    · cases hxy
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · cases hxy
  have hK_le : K.card ≤ N.card := (hKmin _ hcovN).trans (by
    rw [Finset.card_image_of_injective _
      (Sum.inl_injective : Function.Injective (Sum.inl : N → N ⊕ I)),
      Finset.card_univ, Fintype.card_coe])
  have hKI_le : K_I.card ≤ K.card := by
    rw [← Finset.card_image_of_injective K_I
      (Sum.inr_injective : Function.Injective (Sum.inr : I → N ⊕ I))]
    exact Finset.card_le_card fun _ hz ↦ by
      rcases Finset.mem_image.mp hz with ⟨_, hu, rfl⟩; exact (Finset.mem_filter.mp hu).2
  have hC_sub : C ⊆ I := fun _ hv ↦ by rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; exact u.2
  have hH_sub : H ⊆ N := fun _ hw ↦ by rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩; exact u.2
  have hC_ne : C.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h0; have hc := congrArg Finset.card h0
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_empty,
      Finset.card_sdiff_of_subset (Finset.subset_univ K_I), Finset.card_univ,
        Fintype.card_coe] at hc
    have : N.card < I.card := hlt; omega
  have hNC : ∀ v ∈ C, ∀ w : V, G.Adj v w → w ∈ H := fun v hv w hvw ↦ by
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    have hwN : w ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.1, u.2, hvw⟩
    rcases hK (show B.Adj (Sum.inl ⟨w, hwN⟩) (Sum.inr u) from hvw.symm) with h1 | h2
    · exact Finset.mem_image.mpr
        ⟨⟨w, hwN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_coe.mp h1⟩, rfl⟩
    · exact ((Finset.mem_sdiff.mp hu).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_coe.mp h2⟩)).elim
  let toKN : H → K_N := fun h ↦ ⟨⟨h.1, hH_sub h.2⟩, by
    rcases Finset.mem_image.mp h.2 with ⟨w, hw, heq⟩
    exact (show w = ⟨h.1, hH_sub h.2⟩ from Subtype.ext heq) ▸ hw⟩
  let f' : H → C := fun h ↦ ⟨(f (toKN h)).1, Finset.mem_image.mpr ⟨f (toKN h),
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hf (toKN h)).1⟩, rfl⟩⟩
  refine ⟨C, H, hC_sub, hH_sub, hC_ne, hIN.mono hC_sub hH_sub,
    fun _ hu _ hv hne ↦ hI (hC_sub hu) (hC_sub hv) hne, hNC, f', fun _ _ heq ↦
      Subtype.ext (congrArg (fun x : K_N ↦ x.1.1) (hfinj (Subtype.ext (Subtype.mk.inj heq)))),
    fun h ↦ (hf (toKN h)).2⟩

/-- A Nemhauser–Trotter partition `(V₀, V₁, Vhalf)` of `V` for a finite graph `G`. -/
@[ext]
structure NemhauserTrotterDecomp {V : Type*} (G : SimpleGraph V) where
  /-- Weight-0 vertices excluded from the kernel. -/
  V₀ : Finset V
  /-- Weight-1 vertices committed to the vertex cover. -/
  V₁ : Finset V
  /-- Weight-1/2 vertices forming the `2k`-kernel core. -/
  Vhalf : Finset V
  /-- Disjointness of `V₀` and `V₁`. -/
  disj_01 : Disjoint V₀ V₁
  /-- Disjointness of `V₀` and `Vhalf`. -/
  disj_0h : Disjoint V₀ Vhalf
  /-- Disjointness of `V₁` and `Vhalf`. -/
  disj_1h : Disjoint V₁ Vhalf
  /-- Partition coverage of `V`. -/
  cover_univ : ∀ v : V, v ∈ V₀ ∨ v ∈ V₁ ∨ v ∈ Vhalf
  /-- Independence of `V₀`. -/
  V₀_indep : G.IsIndepSet (V₀ : Set V)
  /-- Neighborhood containment `N_G(V₀) ⊆ V₁`. -/
  neighbors_V₀_sub_V₁ : ∀ v ∈ V₀, ∀ w : V, G.Adj v w → w ∈ V₁
  /-- Half-integral lower bound `2 * #V₁ + #Vhalf ≤ 2 * #C`. -/
  halfIntegral_le :
    ∀ C : Finset V, G.IsVertexCover (C : Set V) → 2 * V₁.card + Vhalf.card ≤ 2 * C.card
  /-- Matching saturating `V₁` into `V₀`. -/
  matching_V₁_V₀ : ∃ f : V₁ → V₀, Function.Injective f ∧ ∀ v : V₁, G.Adj v.1 (f v).1

private lemma nt_hall_matching {V : Type*} [Finite V] (G : SimpleGraph V)
    {V₀ V₁ Vhalf : Finset V} (hd01 : Disjoint V₀ V₁) (hd0h : Disjoint V₀ Vhalf)
    (hd1h : Disjoint V₁ Vhalf) (hcov : ∀ v : V, v ∈ V₀ ∨ v ∈ V₁ ∨ v ∈ Vhalf)
    (hNV₀ : ∀ v ∈ V₀, ∀ w : V, G.Adj v w → w ∈ V₁)
    (hKmin : ∀ K' : Finset (V ⊕ V),
      G.bipartiteDoubleCover.IsVertexCover (K' : Set (V ⊕ V)) →
      2 * V₁.card + Vhalf.card ≤ K'.card) :
    ∃ f : V₁ → V₀, Function.Injective f ∧ ∀ v : V₁, G.Adj v.1 (f v).1 := by
  classical
  let _ := Fintype.ofFinite V
  let t : V₁ → Finset V₀ := fun v ↦ Finset.univ.filter fun u ↦ G.Adj v.1 u.1
  have hHall : ∀ S : Finset V₁, S.card ≤ (S.biUnion t).card := fun S ↦ by
    let SV : Finset V := S.image Subtype.val; let TV : Finset V := (S.biUnion t).image Subtype.val
    let K' : Finset (V ⊕ V) :=
      ((V₁ \ SV).image Sum.inl) ∪ ((V₁ ∪ Vhalf ∪ TV).image Sum.inr)
    have hK' : G.bipartiteDoubleCover.IsVertexCover (K' : Set (V ⊕ V)) := fun {p q} hpq ↦ by
      have handle : ∀ u w : V, G.Adj u w → Sum.inl u ∈ K' ∨ Sum.inr w ∈ K' := fun u w huw ↦ by
        by_cases hw : w ∈ V₁ ∪ Vhalf ∪ TV
        · exact Or.inr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw))
        · have hw0 : w ∈ V₀ := by
            rcases hcov w with h0 | h1 | hh <;> [exact h0;
              exact (hw (Finset.mem_union_left _ (Finset.mem_union_left _ h1))).elim;
              exact (hw (Finset.mem_union_left _ (Finset.mem_union_right _ hh))).elim]
          have huNotS : u ∉ SV := fun huS ↦ by
            rcases Finset.mem_image.mp huS with ⟨v, hvS, rfl⟩
            exact hw (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨w, hw0⟩,
              Finset.mem_biUnion.mpr ⟨v, hvS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩⟩,
              rfl⟩))
          exact Or.inl (Finset.mem_union_left _ (Finset.mem_image_of_mem _
            (Finset.mem_sdiff.mpr ⟨hNV₀ w hw0 u huw.symm, huNotS⟩)))
      cases p with
      | inl u =>
        cases q with
        | inl _ => exact hpq.elim
        | inr w => exact (handle u w hpq).imp Finset.mem_coe.mpr Finset.mem_coe.mpr
      | inr u =>
        cases q with
        | inl w => exact ((handle w u hpq.symm).imp Finset.mem_coe.mpr Finset.mem_coe.mpr).symm
        | inr _ => exact hpq.elim
    have hSVsub : SV ⊆ V₁ := fun _ hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩; exact v.2
    have hTVsub : TV ⊆ V₀ := fun _ hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩; exact u.2
    have hK'c : K'.card = (V₁.card - S.card) + (V₁.card + Vhalf.card + (S.biUnion t).card) := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h),
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective,
        Finset.card_sdiff_of_subset hSVsub,
        Finset.card_union_of_disjoint
          ((Finset.disjoint_union_left.mpr ⟨hd01.symm, hd0h.symm⟩).mono_right hTVsub),
        Finset.card_union_of_disjoint hd1h, Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_image_of_injective _ Subtype.val_injective]
    have hle := hKmin K' hK'
    have hSc : S.card ≤ V₁.card := by
      rw [← Finset.card_image_of_injective S Subtype.val_injective]
      exact Finset.card_le_card hSVsub
    omega
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall with ⟨f, hfinj, hfmem⟩
  exact ⟨f, hfinj, fun v ↦ (Finset.mem_filter.mp (hfmem v)).2⟩

private lemma nt_vc_iff {V : Type*} (G : SimpleGraph V)
    (D : NemhauserTrotterDecomp G) (k : ℕ) :
    (∃ C : Finset V, C.card ≤ k ∧ G.IsVertexCover (C : Set V)) ↔
      D.V₁.card ≤ k ∧ ∃ S : Finset {v : V // v ∈ D.Vhalf},
        S.card ≤ k - D.V₁.card ∧ (G.induce (D.Vhalf : Set V)).IsVertexCover (S : Set _) := by
  classical
  rcases D.matching_V₁_V₀ with ⟨f, hfinj, hfadj⟩
  have hmem : ∀ v : V, v ∉ (D.V₀ ∪ D.V₁ : Finset V) ↔ v ∈ D.Vhalf := fun v ↦ by
    refine ⟨fun h ↦ by rcases D.cover_univ v with h0 | h1 | hh <;> simp_all, fun hh h01 ↦ ?_⟩
    rcases Finset.mem_union.mp h01 with h0 | h1 <;>
      [exact Finset.disjoint_left.mp D.disj_0h h0 hh; exact Finset.disjoint_left.mp D.disj_1h h1 hh]
  let e : {v : V // v ∉ (D.V₀ ∪ D.V₁ : Finset V)} ≃ {v : V // v ∈ D.Vhalf} :=
    ⟨fun x ↦ ⟨x.1, (hmem x.1).mp x.2⟩, fun x ↦ ⟨x.1, (hmem x.1).mpr x.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [vc_reduction_of_matching D.disj_01 D.neighbors_V₀_sub_V₁ hfinj hfadj k]
  refine and_congr_right fun _ ↦ ⟨fun ⟨T, hTk, hT⟩ ↦ ⟨T.map e.toEmbedding, by simpa using hTk,
      fun {u v} huv ↦ (hT (show (G.induce _).Adj (e.symm u) (e.symm v) from huv)).imp
        (fun h ↦ Finset.mem_coe.mpr (Finset.mem_map.mpr
          ⟨e.symm u, Finset.mem_coe.mp h, e.apply_symm_apply u⟩))
        (fun h ↦ Finset.mem_coe.mpr (Finset.mem_map.mpr
          ⟨e.symm v, Finset.mem_coe.mp h, e.apply_symm_apply v⟩))⟩,
    fun ⟨S, hSk, hS⟩ ↦ ⟨S.map e.symm.toEmbedding, by simpa using hSk,
      fun {u v} huv ↦ (hS (show (G.induce _).Adj (e u) (e v) from huv)).imp
        (fun h ↦ Finset.mem_coe.mpr (Finset.mem_map.mpr
          ⟨e u, Finset.mem_coe.mp h, e.symm_apply_apply u⟩))
        (fun h ↦ Finset.mem_coe.mpr (Finset.mem_map.mpr
          ⟨e v, Finset.mem_coe.mp h, e.symm_apply_apply v⟩))⟩⟩

/-- **Nemhauser–Trotter `2k`-Vertex Cover Kernel Theorem**. -/
theorem nemhauserTrotter_crownVertexCover_twoK {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ D : NemhauserTrotterDecomp G,
      (∀ k : ℕ, (∃ C : Finset V, C.card ≤ k ∧ G.IsVertexCover (C : Set V)) ↔
          D.V₁.card ≤ k ∧ ∃ S : Finset {v : V // v ∈ D.Vhalf},
            S.card ≤ k - D.V₁.card ∧ (G.induce (D.Vhalf : Set V)).IsVertexCover (S : Set _)) ∧
      (∀ k : ℕ, (∃ C : Finset V, C.card ≤ k ∧ G.IsVertexCover (C : Set V)) →
        D.Vhalf.card ≤ 2 * (k - D.V₁.card) ∧ D.Vhalf.card ≤ 2 * k) := by
  classical
  let _ := Fintype.ofFinite V
  rcases bipartite_exists_matching_eq_vertexCover G.bipartiteDoubleCover
      (fun _ _ h ↦ h.elim) (fun _ _ h ↦ h.elim) with ⟨K, _, hK, hKmin, _, _⟩
  let V₀ : Finset V := Finset.univ.filter fun v ↦ Sum.inl v ∉ K ∧ Sum.inr v ∉ K
  let V₁ : Finset V := Finset.univ.filter fun v ↦ Sum.inl v ∈ K ∧ Sum.inr v ∈ K
  let Vhalf : Finset V := Finset.univ.filter fun v ↦ (Sum.inl v ∈ K) ≠ (Sum.inr v ∈ K)
  have hd01 : Disjoint V₀ V₁ := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ h0.1 h1.1
  have hd0h : Disjoint V₀ Vhalf :=
    Finset.disjoint_filter.mpr fun _ _ h0 hh ↦ hh (by simp [h0.1, h0.2])
  have hd1h : Disjoint V₁ Vhalf :=
    Finset.disjoint_filter.mpr fun _ _ h1 hh ↦ hh (by simp [h1.1, h1.2])
  have hcov : ∀ v : V, v ∈ V₀ ∨ v ∈ V₁ ∨ v ∈ Vhalf := fun v ↦ by
    by_cases hf : Sum.inl v ∈ K <;> by_cases ht : Sum.inr v ∈ K <;> simp [V₀, V₁, Vhalf, hf, ht]
  have hKcard : K.card = 2 * V₁.card + Vhalf.card := by
    have hKsum : K.card = ∑ v : V, ((if Sum.inl v ∈ K then 1 else 0) +
        (if Sum.inr v ∈ K then 1 else 0)) := by
      rw [show K.card = ∑ p : V ⊕ V, if p ∈ K then 1 else 0 by simp, Fintype.sum_sum_type,
        ← Finset.sum_add_distrib]
    rw [hKsum, show 2 * V₁.card = ∑ v : V, if v ∈ V₁ then 2 else 0 by simp [Nat.mul_comm],
      show Vhalf.card = ∑ v : V, if v ∈ Vhalf then 1 else 0 by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by
      by_cases hf : Sum.inl v ∈ K <;> by_cases ht : Sum.inr v ∈ K <;> simp [V₁, Vhalf, hf, ht]
  have hV₀_indep : G.IsIndepSet (V₀ : Set V) := fun u hu v hv _ huv ↦ by
    rcases hK (show G.bipartiteDoubleCover.Adj (.inl u) (.inr v) from huv) with h1 | h2
    · exact (Finset.mem_filter.mp hu).2.1 (Finset.mem_coe.mp h1)
    · exact (Finset.mem_filter.mp hv).2.2 (Finset.mem_coe.mp h2)
  have hNV₀ : ∀ v ∈ V₀, ∀ w : V, G.Adj v w → w ∈ V₁ := fun v hv w hvw ↦ by
    have hv0 := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rcases hK (show G.bipartiteDoubleCover.Adj (.inr v) (.inl w) from hvw) with h1 | h2
      · exact (hv0.2 (Finset.mem_coe.mp h1)).elim
      · exact Finset.mem_coe.mp h2
    · rcases hK (show G.bipartiteDoubleCover.Adj (.inl v) (.inr w) from hvw) with h1 | h2
      · exact (hv0.1 (Finset.mem_coe.mp h1)).elim
      · exact Finset.mem_coe.mp h2
  have hhalf_le : ∀ C : Finset V, G.IsVertexCover (C : Set V) →
      2 * V₁.card + Vhalf.card ≤ 2 * C.card := fun C hC ↦ by
    let C₂ : Finset (V ⊕ V) := C.image Sum.inl ∪ C.image Sum.inr
    have hC₂_cov : G.bipartiteDoubleCover.IsVertexCover (C₂ : Set (V ⊕ V)) := by
      intro p q hpq
      cases p with
      | inl u =>
        cases q with
        | inl _ => exact hpq.elim
        | inr w =>
          exact (hC hpq).imp
            (fun h ↦ Finset.mem_coe.mpr (Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_coe.mp h))))
            (fun h ↦ Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_coe.mp h))))
      | inr u =>
        cases q with
        | inl w =>
          exact (hC hpq).imp
            (fun h ↦ Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_coe.mp h))))
            (fun h ↦ Finset.mem_coe.mpr (Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_coe.mp h))))
        | inr _ => exact hpq.elim
    have hC₂_card : C₂.card = 2 * C.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h),
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective, two_mul]
    calc 2 * V₁.card + Vhalf.card = K.card := hKcard.symm
      _ ≤ C₂.card := hKmin C₂ hC₂_cov
      _ = 2 * C.card := hC₂_card
  let D : NemhauserTrotterDecomp G := ⟨V₀, V₁, Vhalf, hd01, hd0h, hd1h, hcov, hV₀_indep, hNV₀,
    hhalf_le, nt_hall_matching G hd01 hd0h hd1h hcov hNV₀ (fun K' hK' ↦ hKcard ▸ hKmin K' hK')⟩
  refine ⟨D, nt_vc_iff G D, fun k ⟨C, hCk, hC⟩ ↦ ?_⟩
  have h2 := D.halfIntegral_le C hC; have h1 := ((nt_vc_iff G D k).mp ⟨C, hCk, hC⟩).1; omega

/-- Non-vacuity witness for crown decomposition and Nemhauser–Trotter on `pathGraph 3`. -/
private theorem crown_nemhauserTrotter_path3_witness :
    IsCrown (SimpleGraph.pathGraph 3) {0, 2} {1} ∧
    ∃ D : NemhauserTrotterDecomp (SimpleGraph.pathGraph 3), D.Vhalf.card ≤ 2 ∧
      (∃ C : Finset (Fin 3), C.card ≤ 1 ∧ (SimpleGraph.pathGraph 3).IsVertexCover (C : Set _)) := by
  have hcr : IsCrown (SimpleGraph.pathGraph 3) {0, 2} {1} :=
    ⟨⟨0, by decide⟩, by decide,
      fun u hu v hv _ huv ↦ by fin_cases u <;> fin_cases v <;> simp_all [SimpleGraph.pathGraph_adj],
      fun v hv w hvw ↦ by fin_cases v <;> fin_cases w <;> simp_all [SimpleGraph.pathGraph_adj],
      fun _ ↦ ⟨0, by decide⟩,
      fun ⟨_, hx⟩ ⟨_, hy⟩ _ ↦ by simp only [Finset.mem_singleton] at hx hy; subst hx hy; rfl,
      fun ⟨_, hx⟩ ↦ by
        simp only [Finset.mem_singleton] at hx; subst hx; simp [SimpleGraph.pathGraph_adj]⟩
  have hvc : ∃ C : Finset (Fin 3), C.card ≤ 1 ∧
      (SimpleGraph.pathGraph 3).IsVertexCover (C : Set _) :=
    ⟨{1}, by decide, fun {u v} huv ↦ by
      fin_cases u <;> fin_cases v <;> simp_all [SimpleGraph.pathGraph_adj]⟩
  rcases nemhauserTrotter_crownVertexCover_twoK (SimpleGraph.pathGraph 3) with ⟨D, _, h2k⟩
  exact ⟨hcr, D, (h2k 1 hvc).2, hvc⟩

end PaperLib.Computability.SchaeferHolantKernel

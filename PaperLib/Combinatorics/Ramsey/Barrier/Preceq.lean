/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Ramsey.Barrier.Uniform

import Mathlib.Order.Lattice.Nat

/-!
# Barrier Comparison Preorder and Uniform-Target Embedding Theorem

Develops the comparison relation `Combinatorics.BarrierPreceq` (`ℬ ⪯ 𝒞` on `M : Set ℕ`) on
families of finite subsets of `ℕ`, proved unconditionally under standard Lean axioms:

1. **Definition and preorder API**: `Combinatorics.BarrierPreceq`, reflexivity
   (`BarrierPreceq.refl`), transitivity on `Set.univ` (`BarrierPreceq.trans_univ`) and on fronts
   (`BarrierPreceq.trans`), restriction to subsets (`BarrierPreceq.restrict`,
   `BarrierPreceq.mono_domain`, `barrierPreceq_restrict_right`), and family monotonicity
   (`BarrierPreceq.mono_left`).
2. **Uniform-target rank comparison theorem**: if `ℬ` is a front (or barrier) on `Set.univ` and `𝒞`
   is a uniform front (or uniform barrier) on `Set.univ` with `rank ℬ Set.univ ≤ α` (equivalently
   `rank ℬ Set.univ ≤ rank 𝒞 Set.univ`), then `BarrierPreceq ℬ 𝒞 Set.univ`
   (`IsFront.preceq_of_rank_le_of_isUniformFront`,
   `IsBarrier.preceq_of_rank_le_of_isUniformBarrier`,
   `IsBarrier.preceq_of_rank_le_rank_of_isUniformBarrier`).
3. **Concrete positive and negative witnesses**: `uniformBarrier Set.univ n ⪯ schreierBarrier` for
   all `n : ℕ` (`barrierPreceq_uniformBarrier_schreierBarrier`), and
   `¬ schreierBarrier ⪯ uniformBarrier Set.univ n` for all `n : ℕ`
   (`not_barrierPreceq_schreierBarrier_uniformBarrier`).

## Main definitions

- `Combinatorics.BarrierPreceq`: the finite-to-one monotone comparison preorder on families of
  finite subsets of `ℕ`.

## Main results

- `Combinatorics.BarrierPreceq.refl`, `Combinatorics.BarrierPreceq.mono_left`,
  `Combinatorics.BarrierPreceq.mono_domain`, `Combinatorics.barrierPreceq_restrict_right`,
  `Combinatorics.BarrierPreceq.restrict`, `Combinatorics.BarrierPreceq.trans_univ`,
  `Combinatorics.BarrierPreceq.trans`: preorder and restriction laws for `BarrierPreceq`.
- `Combinatorics.IsFront.preceq_of_rank_le_of_isUniformFront`,
  `Combinatorics.IsBarrier.preceq_of_rank_le_of_isUniformBarrier`,
  `Combinatorics.IsBarrier.preceq_of_rank_le_rank_of_isUniformBarrier`: uniform-target ordinal rank
  comparison and embedding theorem.
- `Combinatorics.barrierPreceq_uniformBarrier_schreierBarrier`,
  `Combinatorics.not_barrierPreceq_schreierBarrier_uniformBarrier`: strict separation between finite
  uniform barriers and the Schreier barrier.

## References

- P. Pudlák and V. Rödl, "Partition theorems for systems of finite subsets of integers",
  *Discrete Mathematics* 39 (1982), 67–73, `doi:10.1016/0012-365X(82)90041-3`.
- C. St. J. A. Nash-Williams, "On well-quasi-ordering transfinite sequences", *Mathematical
  Proceedings of the Cambridge Philosophical Society* 61 (1965), 33–39,
  `doi:10.1017/S0305004100038603`.
- S. A. Argyros and S. Todorcevic, *Ramsey Methods in Analysis*, Birkhäuser, 2005,
  `doi:10.1007/3-7643-7360-1`.
- S. Todorcevic, *Introduction to Ramsey Spaces*, Princeton University Press, 2010,
  `doi:10.1515/9781400835409`.
-/

public section

namespace Combinatorics

/-! ### 1. Barrier Comparison Preorder -/

section BarrierPreceqAPI

/-- The **barrier comparison preorder** `ℬ ⪯ 𝒞` on `M : Set ℕ`: there exists a monotone,
finite-to-one map `h : ℕ → ℕ` such that every infinite `M' ⊆ M` contains an infinite `N ⊆ M'` on
which `h` is injective and every `c ∈ restrict 𝒞 N` has an initial segment `b ∈ ℬ` inside
`c.image h`. -/
@[expose] def BarrierPreceq (ℬ 𝒞 : Set (Finset ℕ)) (M : Set ℕ) : Prop :=
  ∃ h : ℕ → ℕ, Monotone h ∧ (∀ y : ℕ, (h ⁻¹' {y}).Finite) ∧
    ∀ M' ⊆ M, M'.Infinite → ∃ N ⊆ M', N.Infinite ∧ Set.InjOn h N ∧
      ∀ c ∈ Combinatorics.restrict 𝒞 N, ∃ b ∈ ℬ, IsInitSeg b (c.image h)

/-- Definitional unfolding of `BarrierPreceq`. -/
lemma barrierPreceq_def (ℬ 𝒞 : Set (Finset ℕ)) (M : Set ℕ) :
    BarrierPreceq ℬ 𝒞 M =
      (∃ h : ℕ → ℕ, Monotone h ∧ (∀ y : ℕ, (h ⁻¹' {y}).Finite) ∧
        ∀ M' ⊆ M, M'.Infinite → ∃ N ⊆ M', N.Infinite ∧ Set.InjOn h N ∧
          ∀ c ∈ Combinatorics.restrict 𝒞 N, ∃ b ∈ ℬ, IsInitSeg b (c.image h)) := rfl

/-- Characterization of `BarrierPreceq` in terms of monotone finite-to-one witnesses. -/
lemma barrierPreceq_iff {ℬ 𝒞 : Set (Finset ℕ)} {M : Set ℕ} :
    BarrierPreceq ℬ 𝒞 M ↔
      ∃ h : ℕ → ℕ, Monotone h ∧ (∀ y : ℕ, (h ⁻¹' {y}).Finite) ∧
        ∀ M' ⊆ M, M'.Infinite → ∃ N ⊆ M', N.Infinite ∧ Set.InjOn h N ∧
          ∀ c ∈ Combinatorics.restrict 𝒞 N, ∃ b ∈ ℬ, IsInitSeg b (c.image h) := Iff.rfl

private lemma IsInitSeg.image_of_monotone {b d : Finset ℕ} {h : ℕ → ℕ}
    (hbd : IsInitSeg b d) (hh : Monotone h) : IsInitSeg (b.image h) (d.image h) := by
  refine ⟨Finset.image_subset_image hbd.subset, fun y₁ y₂ hy₁ _ hy hy₂ ↦ ?_⟩
  obtain ⟨x₁, hx₁d, rfl⟩ := Finset.mem_image.mp hy₁
  obtain ⟨x₂, hx₂b, rfl⟩ := Finset.mem_image.mp hy₂
  have hxlt : x₁ < x₂ := lt_of_not_ge fun hle ↦ hy.not_ge (hh hle)
  exact Finset.mem_image_of_mem h (hbd.mem_of_lt hx₁d hx₂b hxlt)

/-- Reflexivity of `BarrierPreceq`. -/
theorem BarrierPreceq.refl (ℬ : Set (Finset ℕ)) (M : Set ℕ) : BarrierPreceq ℬ ℬ M := by
  refine ⟨id, monotone_id, fun y ↦ Set.finite_singleton y, fun M' _ hM' ↦ ?_⟩
  refine ⟨M', Set.Subset.rfl, hM', Set.injOn_id M', fun c hc ↦ ?_⟩
  exact ⟨c, hc.1, by rw [Finset.image_id]; exact isInitSeg_refl c⟩

/-- Monotonicity of `BarrierPreceq` in the left family. -/
theorem BarrierPreceq.mono_left {ℬ ℬ' 𝒞 : Set (Finset ℕ)} {M : Set ℕ}
    (hsub : ℬ ⊆ ℬ') (h : BarrierPreceq ℬ 𝒞 M) : BarrierPreceq ℬ' 𝒞 M := by
  obtain ⟨f, hf_mono, hf_fin, hf⟩ := h
  refine ⟨f, hf_mono, hf_fin, fun M' hM'M hM'inf ↦ ?_⟩
  obtain ⟨N, hNM', hNinf, hNinj, hN⟩ := hf M' hM'M hM'inf
  exact ⟨N, hNM', hNinf, hNinj, fun c hc ↦ let ⟨b, hb, hbc⟩ := hN c hc; ⟨b, hsub hb, hbc⟩⟩

/-- Restricting the target domain `M` to a subset `K ⊆ M` preserves `BarrierPreceq`. -/
theorem BarrierPreceq.mono_domain {ℬ 𝒞 : Set (Finset ℕ)} {M K : Set ℕ}
    (h : BarrierPreceq ℬ 𝒞 M) (hKM : K ⊆ M) : BarrierPreceq ℬ 𝒞 K := by
  obtain ⟨f, hf_mono, hf_fin, hf⟩ := h
  exact ⟨f, hf_mono, hf_fin, fun M' hM'K hM'inf ↦ hf M' (hM'K.trans hKM) hM'inf⟩

/-- Restricting the right-hand family to `K` leaves `BarrierPreceq ℬ · K` unchanged. -/
theorem barrierPreceq_restrict_right {ℬ 𝒞 : Set (Finset ℕ)} {K : Set ℕ} :
    BarrierPreceq ℬ (Combinatorics.restrict 𝒞 K) K ↔ BarrierPreceq ℬ 𝒞 K := by
  have heq : ∀ N ⊆ K, Combinatorics.restrict (Combinatorics.restrict 𝒞 K) N =
      Combinatorics.restrict 𝒞 N := fun N hNK ↦ by
    rw [restrict_restrict, Set.inter_eq_right.mpr hNK]
  constructor <;> rintro ⟨f, hf_mono, hf_fin, hf⟩ <;>
    refine ⟨f, hf_mono, hf_fin, fun M' hM'K hM'inf ↦ ?_⟩ <;>
    obtain ⟨N, hNM', hNinf, hNinj, hN⟩ := hf M' hM'K hM'inf <;>
    refine ⟨N, hNM', hNinf, hNinj, fun c hc ↦ hN c ?_⟩
  · rwa [heq N (hNM'.trans hM'K)]
  · rwa [heq N (hNM'.trans hM'K)] at hc

/-- Restriction permanence for `BarrierPreceq`: `BarrierPreceq ℬ 𝒞 M` implies
`BarrierPreceq ℬ (restrict 𝒞 K) K` whenever `K ⊆ M`. -/
theorem BarrierPreceq.restrict {ℬ 𝒞 : Set (Finset ℕ)} {M K : Set ℕ}
    (h : BarrierPreceq ℬ 𝒞 M) (hKM : K ⊆ M) :
    BarrierPreceq ℬ (Combinatorics.restrict 𝒞 K) K :=
  barrierPreceq_restrict_right.mpr (h.mono_domain hKM)

private lemma compose_preceq_witness {𝒜 ℬ 𝒞 : Set (Finset ℕ)} {M : Set ℕ} {f₁ f₂ : ℕ → ℕ}
    (hf₁_mono : Monotone f₁) (hf₁_fin : ∀ y : ℕ, (f₁ ⁻¹' {y}).Finite)
    (hf₂_mono : Monotone f₂) (hf₂_fin : ∀ y : ℕ, (f₂ ⁻¹' {y}).Finite)
    (hstep : ∀ M' ⊆ M, M'.Infinite → ∃ N₂ ⊆ M', N₂.Infinite ∧ Set.InjOn f₂ N₂ ∧
      (∀ c ∈ Combinatorics.restrict 𝒞 N₂, ∃ b ∈ ℬ, IsInitSeg b (c.image f₂)) ∧
      ∃ K ⊆ f₂ '' N₂, K.Infinite ∧ Set.InjOn f₁ K ∧
        ∀ b ∈ Combinatorics.restrict ℬ K, ∃ a ∈ 𝒜, IsInitSeg a (b.image f₁)) :
    BarrierPreceq 𝒜 𝒞 M := by
  refine ⟨f₁ ∘ f₂, hf₁_mono.comp hf₂_mono, fun y ↦ ?_, fun M' hM'M hM'inf ↦ ?_⟩
  · have heq : (f₁ ∘ f₂) ⁻¹' {y} = ⋃ z ∈ f₁ ⁻¹' {y}, f₂ ⁻¹' {z} := by
      ext x; simp [Set.mem_preimage, Set.mem_iUnion]
    rw [heq]
    exact (hf₁_fin y).biUnion fun z _ ↦ hf₂_fin z
  · obtain ⟨N₂, hN₂M', _, hf₂_inj, hN₂, K, hKim, hKinf, hf₁_inj, hK⟩ :=
      hstep M' hM'M hM'inf
    let N : Set ℕ := N₂ ∩ f₂ ⁻¹' K
    have him : f₂ '' N = K := by
      ext y; constructor
      · rintro ⟨x, ⟨_, hxK⟩, rfl⟩; exact hxK
      · intro hyK; obtain ⟨x, hxN₂, rfl⟩ := hKim hyK; exact ⟨x, ⟨hxN₂, hyK⟩, rfl⟩
    have hNinf : N.Infinite := fun hNfin ↦ hKinf (him ▸ hNfin.image f₂)
    refine ⟨N, Set.inter_subset_left.trans hN₂M', hNinf,
      hf₁_inj.comp (hf₂_inj.mono Set.inter_subset_left) fun x hx ↦ hx.2, fun c hc ↦ ?_⟩
    have hc₂ : c ∈ Combinatorics.restrict 𝒞 N₂ := ⟨hc.1, hc.2.trans Set.inter_subset_left⟩
    obtain ⟨b, hbℬ, hbc⟩ := hN₂ c hc₂
    have hbK : b ∈ Combinatorics.restrict ℬ K := ⟨hbℬ, fun z hz ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hbc.subset (Finset.mem_coe.mp hz))
      exact (hc.2 hx).2⟩
    obtain ⟨a, ha𝒜, hab⟩ := hK b hbK
    refine ⟨a, ha𝒜, hab.trans ?_⟩
    rw [← Finset.image_image]
    exact hbc.image_of_monotone hf₁_mono

/-- Transitivity of `BarrierPreceq` on `Set.univ`. -/
theorem BarrierPreceq.trans_univ {𝒜 ℬ 𝒞 : Set (Finset ℕ)}
    (h𝒜ℬ : BarrierPreceq 𝒜 ℬ Set.univ) (hℬ𝒞 : BarrierPreceq ℬ 𝒞 Set.univ) :
    BarrierPreceq 𝒜 𝒞 Set.univ := by
  obtain ⟨f₁, hf₁_mono, hf₁_fin, hf₁⟩ := h𝒜ℬ
  obtain ⟨f₂, hf₂_mono, hf₂_fin, hf₂⟩ := hℬ𝒞
  refine compose_preceq_witness (ℬ := ℬ) hf₁_mono hf₁_fin hf₂_mono hf₂_fin fun M' _ hM'inf ↦ ?_
  obtain ⟨N₂, hN₂M', hN₂inf, hf₂_inj, hN₂⟩ := hf₂ M' (Set.subset_univ M') hM'inf
  obtain ⟨K, hKim, hKinf, hf₁_inj, hK⟩ :=
    hf₁ (f₂ '' N₂) (Set.subset_univ _) (hN₂inf.image hf₂_inj)
  exact ⟨N₂, hN₂M', hN₂inf, hf₂_inj, hN₂, K, hKim, hKinf, hf₁_inj, hK⟩

/-- Transitivity of `BarrierPreceq` on `M` when `ℬ` and `𝒞` are fronts on `M`. -/
theorem BarrierPreceq.trans {𝒜 ℬ 𝒞 : Set (Finset ℕ)} {M : Set ℕ}
    (h𝒜ℬ : BarrierPreceq 𝒜 ℬ M) (hℬ𝒞 : BarrierPreceq ℬ 𝒞 M)
    (hℬ : IsFront ℬ M) (h𝒞 : IsFront 𝒞 M) : BarrierPreceq 𝒜 𝒞 M := by
  by_cases hMfin : M.Finite
  · refine ⟨id, monotone_id, fun y ↦ Set.finite_singleton y, fun M' hM'M hM'inf ↦ ?_⟩
    exact False.elim (hM'inf (hMfin.subset hM'M))
  · have hMinf : M.Infinite := hMfin
    obtain ⟨f₁, hf₁_mono, hf₁_fin, hf₁⟩ := h𝒜ℬ
    obtain ⟨f₂, hf₂_mono, hf₂_fin, hf₂⟩ := hℬ𝒞
    by_cases h0ℬ : ∅ ∈ ℬ
    · obtain ⟨N₁, _, _, _, hN₁⟩ := hf₁ M Set.Subset.rfl hMinf
      obtain ⟨a, ha𝒜, ha0⟩ := hN₁ ∅ ⟨h0ℬ, by simp⟩
      have ha0' : a = ∅ := isInitSeg_empty_right.mp (by simpa using ha0)
      subst ha0'
      refine ⟨id, monotone_id, fun y ↦ Set.finite_singleton y, fun M' _ hM'inf ↦ ?_⟩
      exact ⟨M', Set.Subset.rfl, hM'inf, Set.injOn_id M', fun _ _ ↦ ⟨∅, ha𝒜, isInitSeg_empty _⟩⟩
    · have h0𝒞 : ∅ ∉ 𝒞 := fun h0𝒞 ↦ by
        obtain ⟨N₂, _, _, _, hN₂⟩ := hf₂ M Set.Subset.rfl hMinf
        obtain ⟨b, hbℬ, hb0⟩ := hN₂ ∅ ⟨h0𝒞, by simp⟩
        exact h0ℬ (isInitSeg_empty_right.mp (by simpa using hb0) ▸ hbℬ)
      refine compose_preceq_witness (ℬ := ℬ)
        hf₁_mono hf₁_fin hf₂_mono hf₂_fin fun M' hM'M hM'inf ↦ ?_
      obtain ⟨N₂, hN₂M', hN₂inf, hf₂_inj, hN₂⟩ := hf₂ M' hM'M hM'inf
      have him_sub : f₂ '' N₂ ⊆ M := by
        rintro _ ⟨x, hxN₂, rfl⟩
        let N'' : Set ℕ := N₂ \ Set.Iio x
        have hN''inf : N''.Infinite := hN₂inf.sdiff (Set.finite_Iio x)
        have hN''sub : N'' ⊆ M := fun y hy ↦ hM'M (hN₂M' hy.1)
        obtain ⟨c, hc𝒞, hcN''⟩ := h𝒞.exists_isSetInitSeg hN''sub hN''inf
        have hc_ne : c.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ h0𝒞 (h ▸ hc𝒞)
        obtain ⟨y₀, hy₀c⟩ := hc_ne
        have hx_le_y₀ : x ≤ y₀ := not_lt.mp (hcN''.subset hy₀c).2
        have hx_c : x ∈ c := (eq_or_lt_of_le hx_le_y₀).elim (· ▸ hy₀c) fun hlt ↦
          hcN''.mem_of_lt ⟨hxN₂, Set.mem_Iio.not.mpr (not_lt.mpr le_rfl)⟩ hy₀c hlt
        have hc₂ : c ∈ Combinatorics.restrict 𝒞 N₂ := ⟨hc𝒞, fun z hz ↦ (hcN''.subset hz).1⟩
        obtain ⟨b, hbℬ, hbc⟩ := hN₂ c hc₂
        have hb_ne : b.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ h0ℬ (h ▸ hbℬ)
        obtain ⟨z, hzb⟩ := hb_ne
        obtain ⟨w, hwc, rfl⟩ := Finset.mem_image.mp (hbc.subset hzb)
        have hfw_ge : f₂ x ≤ f₂ w := hf₂_mono (not_lt.mp (hcN''.subset hwc).2)
        have hfx_b : f₂ x ∈ b := (eq_or_lt_of_le hfw_ge).elim (· ▸ hzb) fun hlt ↦
          hbc.mem_of_lt (Finset.mem_image_of_mem f₂ hx_c) hzb hlt
        exact hℬ.subset_of_mem hbℬ hfx_b
      obtain ⟨K, hKim, hKinf, hf₁_inj, hK⟩ := hf₁ (f₂ '' N₂) him_sub (hN₂inf.image hf₂_inj)
      exact ⟨N₂, hN₂M', hN₂inf, hf₂_inj, hN₂, K, hKim, hKinf, hf₁_inj, hK⟩

end BarrierPreceqAPI

/-! ### 2. Uniform-Target Rank Comparison Theorem -/

section UniformComparison

private lemma isProperInitSeg_insert_of_forall_lt {s : Finset ℕ} {n : ℕ} (h : ∀ a ∈ s, a < n) :
    IsProperInitSeg s (insert n s) :=
  ⟨⟨Finset.subset_insert n s, fun _ _ ha _ hab hb ↦ (Finset.mem_insert.mp ha).elim
    (fun heq ↦ False.elim ((h _ hb).asymm (heq ▸ hab))) id⟩,
    fun heq ↦ (h n (heq ▸ Finset.mem_insert_self n s)).false⟩

private lemma exists_next_bound_single {ℬ 𝒞 : Set (Finset ℕ)} {α : Ordinal.{0}}
    (hℬ : IsFront ℬ Set.univ) (h𝒞 : IsUniformFront α 𝒞 Set.univ) {k m : ℕ}
    {s t : Finset ℕ} (hs_sub : s ⊆ Finset.range m) (hs_tree : s ∈ treeOf 𝒞) (hs_not : s ∉ 𝒞)
    (ht_sub : t ⊆ Finset.range (k + 1)) (ht_tree : t ∈ treeOf ℬ) (ht_not : t ∉ ℬ)
    (hle : frontRank ℬ Set.univ t ≤ frontRank 𝒞 Set.univ s) :
    ∃ N : ℕ, m + 1 ≤ N ∧
      ∀ x ≥ N, frontRank ℬ Set.univ (insert (k + 1) t) ≤ frontRank 𝒞 Set.univ (insert x s) := by
  have hk_tail : k + 1 ∈ tailAfter Set.univ t :=
    mem_tailAfter_iff.mpr ⟨trivial, fun y hy ↦ Finset.mem_range.mp (ht_sub hy)⟩
  have ht_ins_tree : insert (k + 1) t ∈ treeOf ℬ :=
    hℬ.insert_mem_treeOf Set.infinite_univ ht_tree ht_not hk_tail
  have ht_prop : IsProperInitSeg t (insert (k + 1) t) :=
    isProperInitSeg_insert_of_forall_lt fun y hy ↦ Finset.mem_range.mp (ht_sub hy)
  have hlt_β : frontRank ℬ Set.univ (insert (k + 1) t) < frontRank 𝒞 Set.univ s :=
    (hℬ.frontRank_lt_of_isProperInitSeg ht_ins_tree ht_prop).trans_le hle
  have h𝒞_ext : IsUniformFront (frontRank 𝒞 Set.univ s)
      (Combinatorics.extensions 𝒞 s) (tailAfter Set.univ s) := h𝒞.extensions hs_tree
  have hγ_ne : frontRank 𝒞 Set.univ s ≠ 0 :=
    mt (h𝒞.isFront.frontRank_eq_zero_iff_mem hs_tree).mp hs_not
  have h_prep : ∀ x : ℕ, m + 1 ≤ x →
      x ∈ tailAfter Set.univ s ∧ SetLt s {x} ∧ insert x s ∈ treeOf 𝒞 ∧
      frontRank 𝒞 Set.univ (insert x s) =
        rank (Combinatorics.extensions (Combinatorics.extensions 𝒞 s) {x})
          (tailAbove (tailAfter Set.univ s) x) := by
    intro x hxm
    have hx_tail : x ∈ tailAfter Set.univ s := mem_tailAfter_iff.mpr
      ⟨trivial, fun y hy ↦ (Finset.mem_range.mp (hs_sub hy)).trans (Nat.lt_of_succ_le hxm)⟩
    have hlt_sx : SetLt s {x} := fun y hy z hz ↦ by
      rw [Finset.mem_singleton.mp hz]; exact (mem_tailAfter_iff.mp hx_tail).2 y hy
    have hs_ins_tree : insert x s ∈ treeOf 𝒞 :=
      h𝒞.isFront.insert_mem_treeOf Set.infinite_univ hs_tree hs_not hx_tail
    have h_ins_union : s ∪ {x} = insert x s := by
      rw [Finset.union_comm, Finset.singleton_union]
    refine ⟨hx_tail, hlt_sx, hs_ins_tree, ?_⟩
    rw [extensions_extensions 𝒞 hlt_sx, h_ins_union, ← tailAfter_insert Set.univ x s,
      h𝒞.isFront.rank_extensions_eq hs_ins_tree]
  rcases Ordinal.zero_or_succ_or_isSuccLimit (frontRank 𝒞 Set.univ s) with h0 | ⟨δ, hδ⟩ | hlim
  · exact False.elim (hγ_ne h0)
  · refine ⟨m + 1, le_rfl, fun x hxm ↦ ?_⟩
    obtain ⟨hx_tail, _, _, hrk_x⟩ := h_prep x hxm
    rw [← hδ] at h𝒞_ext hlt_β
    have hx_unif := (isUniformFront_succ.mp h𝒞_ext).2.2.2 x hx_tail
    rw [hrk_x, hx_unif.rank_eq]
    exact Order.lt_succ_iff.mp hlt_β
  · obtain ⟨_, _, _, _, hmono, hsup⟩ := (isUniformFront_of_isSuccLimit hlim).mp h𝒞_ext
    rw [← hsup] at hlt_β
    obtain ⟨⟨x₀, hx₀_tail⟩, hx₀_lt⟩ := Ordinal.lt_iSup_iff.mp hlt_β
    refine ⟨max (m + 1) x₀, le_max_left _ _, fun x hx ↦ ?_⟩
    obtain ⟨hx_tail, _, _, hrk_x⟩ := h_prep x ((le_max_left _ _).trans hx)
    have hx₀_le : x₀ ≤ x := (le_max_right _ _).trans hx
    have hle_rk :
        rank (Combinatorics.extensions (Combinatorics.extensions 𝒞 s) {x₀})
          (tailAbove (tailAfter Set.univ s) x₀) ≤
        rank (Combinatorics.extensions (Combinatorics.extensions 𝒞 s) {x})
          (tailAbove (tailAfter Set.univ s) x) :=
      (eq_or_lt_of_le hx₀_le).elim (· ▸ le_rfl) fun hlt ↦ (hmono hx₀_tail hx_tail hlt).le
    exact hx₀_lt.le.trans (hle_rk.trans_eq hrk_x.symm)

private lemma exists_next_bound (ℬ 𝒞 : Set (Finset ℕ)) (α : Ordinal.{0})
    (hℬ : IsFront ℬ Set.univ) (h𝒞 : IsUniformFront α 𝒞 Set.univ) (k m : ℕ) :
    ∃ m' : ℕ, m < m' ∧
      ∀ s ⊆ Finset.range m, s ∈ treeOf 𝒞 → s ∉ 𝒞 →
      ∀ t ⊆ Finset.range (k + 1), t ∈ treeOf ℬ → t ∉ ℬ →
      frontRank ℬ Set.univ t ≤ frontRank 𝒞 Set.univ s →
      ∀ x ≥ m', frontRank ℬ Set.univ (insert (k + 1) t) ≤ frontRank 𝒞 Set.univ (insert x s) := by
  classical
  let P : Finset (Finset ℕ × Finset ℕ) :=
    (Finset.range m).powerset ×ˢ (Finset.range (k + 1)).powerset
  let bound : Finset ℕ × Finset ℕ → ℕ := fun p ↦
    if h : p.1 ⊆ Finset.range m ∧ p.1 ∈ treeOf 𝒞 ∧ p.1 ∉ 𝒞 ∧
        p.2 ⊆ Finset.range (k + 1) ∧ p.2 ∈ treeOf ℬ ∧ p.2 ∉ ℬ ∧
        frontRank ℬ Set.univ p.2 ≤ frontRank 𝒞 Set.univ p.1 then
      Classical.choose (exists_next_bound_single hℬ h𝒞 h.1 h.2.1 h.2.2.1 h.2.2.2.1
        h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2)
    else m + 1
  refine ⟨max (m + 1) (P.sup bound), Nat.lt_of_succ_le (le_max_left _ _), ?_⟩
  intro s hs_sub hs_tree hs_not t ht_sub ht_tree ht_not hle x hx
  have hp : (s, t) ∈ P :=
    Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hs_sub, Finset.mem_powerset.mpr ht_sub⟩
  have hcond : s ⊆ Finset.range m ∧ s ∈ treeOf 𝒞 ∧ s ∉ 𝒞 ∧
      t ⊆ Finset.range (k + 1) ∧ t ∈ treeOf ℬ ∧ t ∉ ℬ ∧
      frontRank ℬ Set.univ t ≤ frontRank 𝒞 Set.univ s :=
    ⟨hs_sub, hs_tree, hs_not, ht_sub, ht_tree, ht_not, hle⟩
  have hspec := Classical.choose_spec
    (exists_next_bound_single hℬ h𝒞 hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
      hcond.2.2.2.2.1 hcond.2.2.2.2.2.1 hcond.2.2.2.2.2.2)
  have hle_bound : bound (s, t) ≤ max (m + 1) (P.sup bound) :=
    (Finset.le_sup (f := bound) hp).trans (le_max_right _ _)
  have heq_b : bound (s, t) = Classical.choose
      (exists_next_bound_single hℬ h𝒞 hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
        hcond.2.2.2.2.1 hcond.2.2.2.2.2.1 hcond.2.2.2.2.2.2) := by
    dsimp only [bound]
    rw [dite_eq_left hcond]
  exact hspec.2 x ((heq_b ▸ hle_bound).trans hx)

/-- If `ℬ` is a front on `Set.univ` and `𝒞` is a uniform front on `Set.univ` with
`rank ℬ Set.univ ≤ α`, then `BarrierPreceq ℬ 𝒞 Set.univ`. -/
theorem IsFront.preceq_of_rank_le_of_isUniformFront {ℬ 𝒞 : Set (Finset ℕ)} {α : Ordinal.{0}}
    (hℬ : IsFront ℬ Set.univ) (h𝒞 : IsUniformFront α 𝒞 Set.univ)
    (hrk : rank ℬ Set.univ ≤ α) : BarrierPreceq ℬ 𝒞 Set.univ := by
  classical
  -- Step 1: Inductively build the strictly increasing threshold sequence `a : ℕ → ℕ`.
  let a : ℕ → ℕ := Nat.rec 0 fun k m ↦
    Classical.choose (exists_next_bound ℬ 𝒞 α hℬ h𝒞 k m)
  have ha_zero : a 0 = 0 := rfl
  have ha_lt_succ : ∀ k, a k < a (k + 1) := fun k ↦
    (Classical.choose_spec (exists_next_bound ℬ 𝒞 α hℬ h𝒞 k (a k))).1
  have ha_prop : ∀ k, ∀ s ⊆ Finset.range (a k), s ∈ treeOf 𝒞 → s ∉ 𝒞 →
      ∀ t ⊆ Finset.range (k + 1), t ∈ treeOf ℬ → t ∉ ℬ →
      frontRank ℬ Set.univ t ≤ frontRank 𝒞 Set.univ s →
      ∀ x ≥ a (k + 1),
        frontRank ℬ Set.univ (insert (k + 1) t) ≤ frontRank 𝒞 Set.univ (insert x s) := fun k ↦
    (Classical.choose_spec (exists_next_bound ℬ 𝒞 α hℬ h𝒞 k (a k))).2
  have ha_strict : StrictMono a := strictMono_nat_of_lt_succ ha_lt_succ
  have ha_ge : ∀ k, k ≤ a k := fun k ↦ by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (ha_lt_succ k))
  -- Step 2: Define the finite-to-one monotone map `h n = sInf {k | n < a (k + 1)}`.
  let h : ℕ → ℕ := fun n ↦ sInf {k : ℕ | n < a (k + 1)}
  have hh_nonempty : ∀ n, {k : ℕ | n < a (k + 1)}.Nonempty := fun n ↦
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (ha_ge (n + 1))⟩
  have hh_upper : ∀ n, n < a (h n + 1) := fun n ↦ Nat.sInf_mem (hh_nonempty n)
  have hh_lower : ∀ n, a (h n) ≤ n := fun n ↦ by
    cases hk : h n with
    | zero => rw [ha_zero]; exact Nat.zero_le n
    | succ m =>
      have hnot : ¬ n < a (m + 1) := by
        intro hlt
        have := Nat.sInf_le (s := {k : ℕ | n < a (k + 1)}) hlt
        change h n ≤ m at this
        omega
      exact not_lt.mp hnot
  have hh_mono : Monotone h := fun n₁ n₂ hn ↦ by
    have hlt : a (h n₁) < a (h n₂ + 1) :=
      lt_of_le_of_lt (hh_lower n₁) (hn.trans_lt (hh_upper n₂))
    exact Nat.lt_succ_iff.mp (ha_strict.lt_iff_lt.mp hlt)
  have hh_fin : ∀ y : ℕ, (h ⁻¹' {y}).Finite := fun y ↦
    (Finset.range (a (y + 1))).finite_toSet.subset fun n hn ↦ by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hn
      simpa [hn] using hh_upper n
  refine ⟨h, hh_mono, hh_fin, fun M' _ hM'inf ↦ ?_⟩
  -- Step 3: Thin `M'` to an infinite subset `N` with `1 ≤ h x` and `h x + 2 ≤ h y` for `x < y`.
  let step : ℕ → ℕ := fun prev ↦ sInf {m ∈ M' | a (h prev + 2) ≤ m}
  have hstep_ne : ∀ prev, {m ∈ M' | a (h prev + 2) ≤ m}.Nonempty := fun prev ↦
    let ⟨m, hmM', hm_not⟩ := (hM'inf.sdiff (Set.finite_Iio (a (h prev + 2)))).nonempty
    ⟨m, hmM', not_lt.mp hm_not⟩
  have h0_ne : {m ∈ M' | a 1 ≤ m}.Nonempty :=
    let ⟨m, hmM', hm_not⟩ := (hM'inf.sdiff (Set.finite_Iio (a 1))).nonempty
    ⟨m, hmM', not_lt.mp hm_not⟩
  let n : ℕ → ℕ := Nat.rec (sInf {m ∈ M' | a 1 ≤ m}) fun _ prev ↦ step prev
  have hn_mem : ∀ j, n j ∈ M' := fun j ↦ by
    cases j with
    | zero => exact (Nat.sInf_mem h0_ne).1
    | succ j => exact (Nat.sInf_mem (hstep_ne (n j))).1
  have hn_a1 : a 1 ≤ n 0 := (Nat.sInf_mem h0_ne).2
  have hn_step : ∀ j, a (h (n j) + 2) ≤ n (j + 1) := fun j ↦
    (Nat.sInf_mem (hstep_ne (n j))).2
  have hn_strict : StrictMono n := strictMono_nat_of_lt_succ fun j ↦ by
    have hlt1 : n j < a (h (n j) + 1) := hh_upper (n j)
    have hlt2 : a (h (n j) + 1) < a (h (n j) + 2) := ha_lt_succ (h (n j) + 1)
    exact (hlt1.trans hlt2).trans_le (hn_step j)
  have h_gap_succ : ∀ j, h (n j) + 2 ≤ h (n (j + 1)) := fun j ↦ by
    have hlt : a (h (n j) + 2) < a (h (n (j + 1)) + 1) :=
      (hn_step j).trans_lt (hh_upper (n (j + 1)))
    exact Nat.lt_succ_iff.mp (ha_strict.lt_iff_lt.mp hlt)
  let N : Set ℕ := Set.range n
  have hN_ge : ∀ x ∈ N, 1 ≤ h x := by
    rintro _ ⟨j, rfl⟩
    have hlt : a 1 < a (h (n j) + 1) :=
      (hn_a1.trans (hn_strict.monotone (Nat.zero_le j))).trans_lt (hh_upper (n j))
    exact Nat.lt_succ_iff.mp (ha_strict.lt_iff_lt.mp hlt)
  have hN_gap : ∀ {x y : ℕ}, x ∈ N → y ∈ N → x < y → h x + 2 ≤ h y := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ hxy
    have hij : i < j := hn_strict.lt_iff_lt.mp hxy
    exact (h_gap_succ i).trans (hh_mono (hn_strict.monotone hij))
  have hN_inj : Set.InjOn h N := fun x hx y hy hxy ↦ by
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact False.elim (by have := hN_gap hx hy hlt; omega)
    · rfl
    · exact False.elim (by have := hN_gap hy hx hgt; omega)
  refine ⟨N, by rintro _ ⟨j, rfl⟩; exact hn_mem j,
    Set.infinite_range_of_injective hn_strict.injective, hN_inj, fun c hc ↦ ?_⟩
  -- Step 4: For each `c ∈ restrict 𝒞 N`, find `b ∈ ℬ` with `b ⊑ c.image h` via rank induction.
  by_cases h0ℬ : ∅ ∈ ℬ
  · exact ⟨∅, h0ℬ, isInitSeg_empty _⟩
  · by_contra hc_no
    obtain ⟨hc𝒞, hcN⟩ := mem_restrict_iff.mp hc
    have hind : ∀ r : ℕ, ∀ s : Finset ℕ, s.card = r → IsInitSeg s c →
        s.image h ∈ treeOf ℬ ∧ s.image h ∉ ℬ ∧
          frontRank ℬ Set.univ (s.image h) ≤ frontRank 𝒞 Set.univ s := by
      intro r
      induction r with
      | zero =>
        intro s hs_card _
        obtain rfl := Finset.card_eq_zero.mp hs_card
        rw [Finset.image_empty]
        refine ⟨hℬ.empty_mem_treeOf Set.infinite_univ, h0ℬ, ?_⟩
        simpa [← rank_def, h𝒞.rank_eq] using hrk
      | succ m ih =>
        intro s hs_card hsc
        have hs_ne : s.Nonempty := Finset.card_pos.mp (hs_card ▸ Nat.succ_pos m)
        let x : ℕ := s.max' hs_ne
        let s' : Finset ℕ := s.erase x
        have hx_s : x ∈ s := Finset.max'_mem s hs_ne
        have hs'_card : s'.card = m := by
          rw [Finset.card_erase_of_mem hx_s, hs_card, Nat.add_sub_cancel]
        have hs's : IsInitSeg s' s := ⟨Finset.erase_subset x s, fun u v hu _ huv hv ↦ by
          have hv_s : v ∈ s := (Finset.mem_erase.mp hv).2
          have hux : u < x := huv.trans_le (Finset.le_max' s v hv_s)
          exact Finset.mem_erase.mpr ⟨hux.ne, hu⟩⟩
        have hs'c : IsInitSeg s' c := hs's.trans hsc
        have hs'_prop : IsProperInitSeg s' c :=
          ⟨hs'c, fun heq ↦ Finset.notMem_erase x s (show x ∈ s' from heq ▸ hsc.subset hx_s)⟩
        have hs'_tree : s' ∈ treeOf 𝒞 := ⟨c, hc𝒞, hs'c⟩
        have hs'_not : s' ∉ 𝒞 := fun hmem ↦
          hs'_prop.ne (h𝒞.isFront.isThin hmem hc𝒞 hs'c)
        obtain ⟨ht_tree, ht_not, hle⟩ := ih s' hs'_card hs'c
        have hxN : x ∈ N := hcN (hsc.subset hx_s)
        have h1_le : 1 ≤ h x := hN_ge x hxN
        let k : ℕ := h x - 1
        have hkx : h x = k + 1 := (Nat.sub_add_cancel h1_le).symm
        have hs'_range : s' ⊆ Finset.range (a k) := fun y hy ↦ by
          have hy_s : y ∈ s := (Finset.mem_erase.mp hy).2
          have hyx : y < x := lt_of_le_of_ne (Finset.le_max' s y hy_s) (Finset.mem_erase.mp hy).1
          have hgap := hN_gap (hcN (hsc.subset hy_s)) hxN hyx
          have hle_k : h y + 1 ≤ k := by omega
          exact Finset.mem_range.mpr
            ((hh_upper y).trans_le (ha_strict.monotone hle_k))
        have ht_range : s'.image h ⊆ Finset.range (k + 1) := fun z hz ↦ by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
          have hy_s : y ∈ s := (Finset.mem_erase.mp hy).2
          have hyx : y < x := lt_of_le_of_ne (Finset.le_max' s y hy_s) (Finset.mem_erase.mp hy).1
          have hgap := hN_gap (hcN (hsc.subset hy_s)) hxN hyx
          exact Finset.mem_range.mpr (by omega)
        have hs_eq : insert x s' = s := Finset.insert_erase hx_s
        have him_eq : insert (k + 1) (s'.image h) = s.image h := by
          rw [← hkx, ← Finset.image_insert, hs_eq]
        have him_tree : s.image h ∈ treeOf ℬ := by
          rw [← him_eq]
          refine hℬ.insert_mem_treeOf Set.infinite_univ ht_tree ht_not ?_
          exact mem_tailAfter_iff.mpr
            ⟨trivial, fun z hz ↦ Finset.mem_range.mp (ht_range hz)⟩
        have him_not : s.image h ∉ ℬ := fun hmem ↦
          hc_no ⟨s.image h, hmem, hsc.image_of_monotone hh_mono⟩
        have hax : a (k + 1) ≤ x := hkx ▸ hh_lower x
        have hle_ins := ha_prop k s' hs'_range hs'_tree hs'_not (s'.image h)
          ht_range ht_tree ht_not hle x hax
        rw [hs_eq, him_eq] at hle_ins
        exact ⟨him_tree, him_not, hle_ins⟩
    obtain ⟨hc_tree, hc_not, hc_rk⟩ := hind c.card c rfl (isInitSeg_refl c)
    have h0_rk : frontRank 𝒞 Set.univ c = 0 :=
      (h𝒞.isFront.frontRank_eq_zero_iff_mem (subset_treeOf 𝒞 hc𝒞)).mpr hc𝒞
    rw [h0_rk, nonpos_iff_eq_zero] at hc_rk
    exact hc_not ((hℬ.frontRank_eq_zero_iff_mem hc_tree).mp hc_rk)

/-- **Uniform-target barrier comparison theorem**: if `ℬ` is a barrier on `Set.univ` and `𝒞` is a
uniform barrier of rank `α` on `Set.univ` with `rank ℬ Set.univ ≤ α`, then
`BarrierPreceq ℬ 𝒞 Set.univ`. -/
theorem IsBarrier.preceq_of_rank_le_of_isUniformBarrier {ℬ 𝒞 : Set (Finset ℕ)} {α : Ordinal.{0}}
    (hℬ : IsBarrier ℬ Set.univ) (h𝒞 : IsUniformBarrier α 𝒞 Set.univ)
    (hrk : rank ℬ Set.univ ≤ α) : BarrierPreceq ℬ 𝒞 Set.univ :=
  hℬ.isFront.preceq_of_rank_le_of_isUniformFront h𝒞.isUniformFront hrk

/-- Rank-comparison corollary: if `ℬ` is a barrier on `Set.univ` and `𝒞` is a uniform barrier on
`Set.univ` with `rank ℬ Set.univ ≤ rank 𝒞 Set.univ`, then `BarrierPreceq ℬ 𝒞 Set.univ`. -/
theorem IsBarrier.preceq_of_rank_le_rank_of_isUniformBarrier {ℬ 𝒞 : Set (Finset ℕ)}
    {α : Ordinal.{0}} (hℬ : IsBarrier ℬ Set.univ) (h𝒞 : IsUniformBarrier α 𝒞 Set.univ)
    (hrk : rank ℬ Set.univ ≤ rank 𝒞 Set.univ) : BarrierPreceq ℬ 𝒞 Set.univ :=
  hℬ.preceq_of_rank_le_of_isUniformBarrier h𝒞 (hrk.trans_eq h𝒞.rank_eq)

end UniformComparison

/-! ### 3. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Every finite-size uniform barrier `uniformBarrier Set.univ n` precedes `schreierBarrier` on
`Set.univ`. -/
theorem barrierPreceq_uniformBarrier_schreierBarrier (n : ℕ) :
    BarrierPreceq (uniformBarrier Set.univ n) schreierBarrier Set.univ :=
  (isBarrier_uniformBarrier Set.univ n).preceq_of_rank_le_of_isUniformBarrier
    isUniformBarrier_schreierBarrier
    (by rw [rank_uniformBarrier Set.infinite_univ n]; exact (Ordinal.natCast_lt_omega0 n).le)

/-- `schreierBarrier` does not precede any finite-size uniform barrier `uniformBarrier Set.univ n`
on `Set.univ`. -/
theorem not_barrierPreceq_schreierBarrier_uniformBarrier (n : ℕ) :
    ¬ BarrierPreceq schreierBarrier (uniformBarrier Set.univ n) Set.univ := by
  rintro ⟨f, hf_mono, _, hf⟩
  obtain ⟨N, _, hNinf, hNinj, hN⟩ := hf Set.univ Set.Subset.rfl Set.infinite_univ
  cases n with
  | zero =>
    obtain ⟨b, hb, hb0⟩ := hN ∅ ⟨⟨by simp, Finset.card_empty⟩, by simp⟩
    rw [Finset.image_empty, isInitSeg_empty_right] at hb0
    rw [hb0] at hb
    obtain ⟨k, hk, _⟩ := mem_schreierBarrier_iff.mp hb
    exact Finset.notMem_empty k hk
  | succ m =>
    have him_inf : (f '' N).Infinite := hNinf.image hNinj
    obtain ⟨_, ⟨x, hxN, rfl⟩, hx_ge⟩ := (him_inf.sdiff (Set.finite_Iio (m + 1))).nonempty
    have hfx_ge : m + 1 ≤ f x := not_lt.mp hx_ge
    obtain ⟨u, hu_tail, hu_card⟩ :=
      exists_isSetInitSeg_card (tailAbove_infinite hNinf x) m
    have hx_not : x ∉ u := fun h ↦ ((mem_tailAbove_iff.mp (hu_tail.subset h)).2).false
    let c : Finset ℕ := insert x u
    have hcN : (c : Set ℕ) ⊆ N := by
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨hxN, hu_tail.subset.trans (tailAbove_subset N x)⟩
    have hc_card : c.card = m + 1 := by rw [Finset.card_insert_of_notMem hx_not, hu_card]
    have hc_mem : c ∈ Combinatorics.restrict (uniformBarrier Set.univ (m + 1)) N :=
      ⟨⟨Set.subset_univ _, hc_card⟩, hcN⟩
    obtain ⟨b, hb, hbc⟩ := hN c hc_mem
    obtain ⟨k, hkb, _, hk_card⟩ := mem_schreierBarrier_iff.mp hb
    obtain ⟨y, hyc, rfl⟩ := Finset.mem_image.mp (hbc.subset hkb)
    have hxy : x ≤ y := (Finset.mem_insert.mp hyc).elim (· ▸ le_rfl) fun hyu ↦
      (mem_tailAbove_iff.mp (hu_tail.subset hyu)).2.le
    have hle1 : m + 2 ≤ b.card := by
      have := hf_mono hxy
      omega
    have hle2 : b.card ≤ m + 1 :=
      (Finset.card_le_card hbc.subset).trans (Finset.card_image_le.trans hc_card.le)
    omega

end Witnesses

end Combinatorics

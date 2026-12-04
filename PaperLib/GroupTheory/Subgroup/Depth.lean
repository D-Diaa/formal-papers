module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Card
public import PaperLib.InformationTheory.Coding.HomomorphismCode

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subgroup Depth, Shallow Random Generation, and Subset Generation

This module defines the depth `depth_G(K)` of a subgroup in a finite group `G` (the maximum length
of a strictly ascending subgroup chain from `K` to `G`), proves the random-generation lemma from
subgroups of bounded depth, and develops the shallow random generation (SRG) and subset-generation
(KLC) properties together with the implication `SRG → KLC`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.GroupTheory.subgroupDepth`: maximum length of a strictly ascending chain from `K` to
  `⊤`.
- `PaperLib.GroupTheory.IsShallowGenerating`: `(k, d)`-shallow random generation of a finite group.
- `PaperLib.GroupTheory.IsSubsetGenerated`: `(k, λ, c)`-subset-generation (KLC) of a finite group.
- `PaperLib.GroupTheory.IsAffineGenerated`: affine `(k, λ, c)`-subset-generation.
- `PaperLib.GroupTheory.IsStartingSet`: a `(G, λ)`-starting set of subgroups.

## Main results

- `PaperLib.GroupTheory.subgroupDepth_lt_of_lt`: strict antitonicity of subgroup depth.
- `PaperLib.GroupTheory.random_elements_density_gt_of_subgroupDepth`: random elements from a
  subset `S` of density `λ + ε` generate a subgroup of density `> λ` with probability at least
  `(ε / (λ + ε)) ^ depth_G(K)`.
- `PaperLib.GroupTheory.isSubsetGenerated_zero`,
  `PaperLib.GroupTheory.isSubsetGenerated_mono_left`,
  `PaperLib.GroupTheory.isSubsetGenerated_mono_right`,
  `PaperLib.GroupTheory.isAffineGenerated_imp_isSubsetGenerated`,
  `PaperLib.GroupTheory.isSubsetGenerated_of_isAffineGenerated_succ`: basic KLC properties.
- `PaperLib.GroupTheory.isSubsetGenerated_of_isShallowGenerating`: `(k, d)`-SRG implies
  `(k + d, λ, 1 + d)`-KLC for all `λ ≥ Λ_G^*`.

## References

- L. Babai, T. J. F. Black, and A. Wuu, "List-decoding homomorphism codes with arbitrary
  codomains", arXiv:1806.02969, 2018.
-/

public section

namespace PaperLib.GroupTheory

open PaperLib.Coding
open scoped BigOperators

/-! ### Subgroup Depth -/

section Depth

variable {G : Type*} [Group G]

/-- The depth `depth_G(K)` of a subgroup `K ≤ G` in a finite group `G`: the maximum length `n` of
a strictly ascending chain `K = M_0 < M_1 < ⋯ < M_n = ⊤`. -/
@[expose]
noncomputable def subgroupDepth (K : Subgroup G) : ℕ :=
  sSup {n : ℕ | ∃ c : Fin (n + 1) → Subgroup G, StrictMono c ∧ c 0 = K ∧ c (Fin.last n) = ⊤}

private theorem chain_length_le_card [Fintype G] {n : ℕ} {c : Fin (n + 1) → Subgroup G}
    (hc : StrictMono c) : n ≤ Fintype.card G := by
  have hle : ∀ i : Fin (n + 1), (i : ℕ) + 1 ≤ (c i : Set G).ncard := by
    intro i
    induction i using Fin.induction with
    | zero =>
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨(1 : G), (c 0).one_mem⟩
    | succ j ih =>
      have hlt : (c j.castSucc : Set G).ncard < (c j.succ : Set G).ncard :=
        Set.ncard_lt_ncard (hc Fin.castSucc_lt_succ) (Set.toFinite _)
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
      omega
  have hlast := hle (Fin.last n)
  have htop : (c (Fin.last n) : Set G).ncard ≤ Fintype.card G :=
    (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp [Set.ncard_univ])
  simp only [Fin.val_last] at hlast
  omega

private theorem chain_set_bddAbove [Finite G] (K : Subgroup G) :
    BddAbove {n : ℕ | ∃ c : Fin (n + 1) → Subgroup G,
      StrictMono c ∧ c 0 = K ∧ c (Fin.last n) = ⊤} := by
  cases nonempty_fintype G
  exact ⟨Fintype.card G, fun _ ⟨_, hc, _, _⟩ => chain_length_le_card hc⟩

private theorem chain_set_nonempty (K : Subgroup G) :
    {n : ℕ | ∃ c : Fin (n + 1) → Subgroup G,
      StrictMono c ∧ c 0 = K ∧ c (Fin.last n) = ⊤}.Nonempty := by
  by_cases hK : K = ⊤
  · refine ⟨0, fun _ => ⊤, fun i j hij => ?_, hK.symm, rfl⟩
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi; subst hj; exact absurd hij (lt_irrefl _)
  · refine ⟨1, ![K, ⊤], ?_, rfl, rfl⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [lt_top_iff_ne_top]

theorem exists_chain_eq_subgroupDepth [Finite G] (K : Subgroup G) :
    ∃ c : Fin (subgroupDepth K + 1) → Subgroup G,
      StrictMono c ∧ c 0 = K ∧ c (Fin.last (subgroupDepth K)) = ⊤ :=
  Nat.sSup_mem (chain_set_nonempty K) (chain_set_bddAbove K)

theorem chain_length_le_subgroupDepth [Finite G] {K : Subgroup G} {n : ℕ}
    {c : Fin (n + 1) → Subgroup G} (hc : StrictMono c) (h0 : c 0 = K)
    (hlast : c (Fin.last n) = ⊤) : n ≤ subgroupDepth K :=
  le_csSup (chain_set_bddAbove K) ⟨c, hc, h0, hlast⟩

@[simp]
theorem subgroupDepth_top : subgroupDepth (⊤ : Subgroup G) = 0 := by
  refine Nat.eq_zero_of_le_zero (csSup_le (chain_set_nonempty ⊤) ?_)
  rintro n ⟨c, hc, h0, hlast⟩
  by_contra hn
  have hpos : (0 : Fin (n + 1)) < Fin.last n := by
    rw [Fin.lt_def, Fin.val_zero, Fin.val_last]
    omega
  have hlt := hc hpos
  rw [h0, hlast] at hlt
  exact lt_irrefl _ hlt

theorem subgroupDepth_eq_zero_iff [Finite G] (K : Subgroup G) :
    subgroupDepth K = 0 ↔ K = ⊤ := by
  constructor
  · intro h0
    by_contra hne
    have h1 : 1 ≤ subgroupDepth K :=
      chain_length_le_subgroupDepth (c := ![K, ⊤])
        (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [lt_top_iff_ne_top]) rfl rfl
    omega
  · rintro rfl
    exact subgroupDepth_top

theorem subgroupDepth_lt_of_lt [Finite G] {K₁ K₂ : Subgroup G} (h : K₁ < K₂) :
    subgroupDepth K₂ < subgroupDepth K₁ := by
  obtain ⟨c, hc, h0, hlast⟩ := exists_chain_eq_subgroupDepth K₂
  let c' : Fin (subgroupDepth K₂ + 1 + 1) → Subgroup G := Fin.cons K₁ c
  have hc' : StrictMono c' := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ j' =>
        simp only [c', Fin.cons_zero, Fin.cons_succ]
        exact lt_of_lt_of_le (h0.symm ▸ h) (hc.monotone (Fin.zero_le j'))
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j' =>
        simp only [c', Fin.cons_succ]
        exact hc (Fin.succ_lt_succ_iff.mp hij)
  have hle : subgroupDepth K₂ + 1 ≤ subgroupDepth K₁ :=
    chain_length_le_subgroupDepth hc' rfl (by simpa [c'] using hlast)
  omega

theorem subgroupDepth_anti [Finite G] {K₁ K₂ : Subgroup G} (h : K₁ ≤ K₂) :
    subgroupDepth K₂ ≤ subgroupDepth K₁ := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (subgroupDepth_lt_of_lt hlt).le

end Depth

/-! ### Random Elements and Subgroup Depth -/

section RandomElements

variable {G : Type*} [Group G] [Fintype G]

private theorem ncard_setOf_eq_card_filter {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    {x : α | P x}.ncard = (Finset.univ.filter P).card := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

/-- Fraction of `d`-tuples in `S^d` generating (together with `K`) a subgroup of density `> λ`.
Proved by induction on `d` following the random-element depth lemma. -/
theorem card_tuples_in_subset_density_gt_ge (K : Subgroup G) (S : Finset G) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hS : lam < density (S : Set G)) {d : ℕ} (hd : subgroupDepth K ≤ d) :
    ({s : Fin d → S |
        lam < density (Subgroup.closure ((K : Set G) ∪ Set.range (fun i => (s i : G))) :
          Set G)}.ncard : ℝ) / ((S.card : ℝ) ^ d) ≥
      ((density (S : Set G) - lam) / density (S : Set G)) ^ d := by
  classical
  simp_rw [ncard_setOf_eq_card_filter]
  have hμS_pos : 0 < density (S : Set G) := lt_of_le_of_lt hlam0 hS
  have hScard_pos : (0 : ℝ) < S.card := by
    by_contra h0
    have h0' : S.card = 0 := by
      have : (S.card : ℝ) ≤ 0 := not_lt.mp h0
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    rw [density_coe, h0', Nat.cast_zero, zero_div] at hμS_pos
    exact lt_irrefl _ hμS_pos
  have hfrac_le : (density (S : Set G) - lam) / density (S : Set G) ≤ 1 := by
    rw [div_le_one hμS_pos]
    linarith
  have hfrac_pos : 0 < (density (S : Set G) - lam) / density (S : Set G) :=
    div_pos (sub_pos.mpr hS) hμS_pos
  induction d generalizing K with
  | zero =>
    have hKtop : K = ⊤ := (subgroupDepth_eq_zero_iff K).mp (Nat.eq_zero_of_le_zero hd)
    have hlam1 : lam < 1 := lt_of_lt_of_le hS (density_le_one _)
    have h1 : ∀ s : Fin 0 → S,
        lam < density (Subgroup.closure ((K : Set G) ∪ Set.range (fun i => (s i : G))) :
          Set G) := by
      intro s
      have htop : Subgroup.closure ((K : Set G) ∪ Set.range (fun i => (s i : G))) = ⊤ := by
        rw [hKtop, eq_top_iff]
        exact fun x _ => Subgroup.subset_closure (Or.inl trivial)
      rw [htop, Subgroup.coe_top, density_univ]
      exact hlam1
    rw [Finset.filter_true_of_mem (fun s _ => h1 s), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
    norm_num
  | succ d ih =>
    by_cases hK : lam < density (K : Set G)
    · have hall : ∀ s : Fin (d + 1) → S,
          lam < density (Subgroup.closure ((K : Set G) ∪ Set.range (fun i => (s i : G))) :
            Set G) := fun s =>
        lt_of_lt_of_le hK (density_mono (Set.subset_union_left.trans Subgroup.subset_closure))
      rw [Finset.filter_true_of_mem (fun s _ => hall s), Finset.card_univ, Fintype.card_fun,
        Fintype.card_coe, Fintype.card_fin, Nat.cast_pow,
        div_self (pow_ne_zero _ hScard_pos.ne')]
      exact pow_le_one₀ hfrac_pos.le hfrac_le
    · push Not at hK
      let T : Finset S := Finset.univ.filter (fun s : S => (s : G) ∉ K)
      have hTcard : (T.card : ℝ) / (S.card : ℝ) ≥
          (density (S : Set G) - lam) / density (S : Set G) := by
        have hdiff : ((S.filter (fun x => x ∉ K)).card : ℝ) ≥ (S.card : ℝ) -
            ((K : Set G).ncard : ℝ) := by
          have hsub : (S.card : ℕ) ≤ (S.filter (fun x => x ∉ K)).card + (K : Set G).ncard := by
            have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => x ∉ K)
            have hleK : (S.filter (fun x => ¬ x ∉ K)).card ≤ (K : Set G).ncard := by
              rw [Set.ncard_eq_toFinset_card']
              exact Finset.card_le_card (fun x hx => by
                simpa using (Finset.mem_filter.mp hx).2)
            omega
          have hsubR : (S.card : ℝ) ≤ ((S.filter (fun x => x ∉ K)).card : ℝ) +
              ((K : Set G).ncard : ℝ) := by exact_mod_cast hsub
          linarith
        have hTeq : T.card = (S.filter (fun x => x ∉ K)).card := by
          refine Finset.card_bij (fun a _ => (a : G)) ?_ ?_ ?_
          · intro a ha
            exact Finset.mem_filter.mpr ⟨a.2, (Finset.mem_filter.mp ha).2⟩
          · intro a₁ _ a₂ _ h; exact Subtype.ext h
          · intro b hb
            exact ⟨⟨b, (Finset.mem_filter.mp hb).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩
        rw [hTeq]
        have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
        have hSdens : (S.card : ℝ) = density (S : Set G) * (Fintype.card G : ℝ) := by
          rw [density_coe, div_mul_cancel₀ _ hGpos.ne']
        have hKdens : ((K : Set G).ncard : ℝ) = density (K : Set G) * (Fintype.card G : ℝ) := by
          rw [density_eq_ncard_div, div_mul_cancel₀ _ hGpos.ne']
        rw [ge_iff_le, div_le_div_iff₀ hμS_pos hScard_pos]
        rw [hSdens]
        have h1 : (density (S : Set G) - lam) * (Fintype.card G : ℝ) ≤
            ((S.filter (fun x => x ∉ K)).card : ℝ) := by
          have : (density (S : Set G) - density (K : Set G)) * (Fintype.card G : ℝ) ≤
              ((S.filter (fun x => x ∉ K)).card : ℝ) := by
            rw [sub_mul, ← hSdens, ← hKdens]
            exact hdiff
          nlinarith [hK, hGpos]
        nlinarith [h1, hμS_pos]
      -- Split `Fin (d + 1) → S` into `(s 0, Fin.tail s)`.
      let good := Finset.univ.filter (fun s : Fin (d + 1) → S =>
        lam < density (Subgroup.closure ((K : Set G) ∪ Set.range (fun i => (s i : G))) : Set G))
      let goodOf : S → Finset (Fin d → S) := fun s₀ =>
        Finset.univ.filter (fun t : Fin d → S =>
          lam < density (Subgroup.closure
            ((Subgroup.closure ((K : Set G) ∪ {(s₀ : G)}) : Set G) ∪
              Set.range (fun i => (t i : G))) : Set G))
      have hcard_ge : ∑ s₀ ∈ T, (goodOf s₀).card ≤ good.card := by
        let e : (Σ _ : S, Fin d → S) → (Fin (d + 1) → S) := fun p => Fin.cons p.1 p.2
        have he_inj : Function.Injective e := by
          rintro ⟨a₁, t₁⟩ ⟨a₂, t₂⟩ h
          have ha : a₁ = a₂ := by
            have := congrFun h 0; simpa [e] using this
          subst ha
          have ht : t₁ = t₂ := by
            funext i; have := congrFun h i.succ; simpa [e] using this
          rw [ht]
        have hsub : (T.sigma goodOf).image e ⊆ good := by
          rintro _ hmem
          obtain ⟨⟨s₀, t⟩, hst, rfl⟩ := Finset.mem_image.mp hmem
          rw [Finset.mem_sigma] at hst
          have hgt := (Finset.mem_filter.mp hst.2).2
          have hcl : Subgroup.closure ((Subgroup.closure ((K : Set G) ∪ {(s₀ : G)}) : Set G) ∪
              Set.range (fun i => (t i : G))) ≤
              Subgroup.closure ((K : Set G) ∪
                Set.range (fun i => ((Fin.cons s₀ t : Fin (d + 1) → S) i : G))) := by
            rw [Subgroup.closure_le]
            rintro x (hx | ⟨i, rfl⟩)
            · have hsub1 : (K : Set G) ∪ {(s₀ : G)} ⊆
                  (K : Set G) ∪ Set.range (fun i => ((Fin.cons s₀ t : Fin (d + 1) → S) i : G)) := by
                rintro y (hy | rfl)
                · exact Or.inl hy
                · exact Or.inr ⟨0, rfl⟩
              exact Subgroup.closure_mono hsub1 hx
            · exact Subgroup.subset_closure (Or.inr ⟨i.succ, rfl⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_lt_of_le hgt (density_mono (SetLike.coe_subset_coe.mpr hcl))⟩
        calc
          ∑ s₀ ∈ T, (goodOf s₀).card = (T.sigma goodOf).card := (Finset.card_sigma _ _).symm
          _ = ((T.sigma goodOf).image e).card := (Finset.card_image_of_injective _ he_inj).symm
          _ ≤ good.card := Finset.card_le_card hsub
      have hih_each : ∀ s₀ ∈ T,
          ((density (S : Set G) - lam) / density (S : Set G)) ^ d * (S.card : ℝ) ^ d ≤
            ((goodOf s₀).card : ℝ) := by
        intro s₀ hs₀
        have hnotmem : (s₀ : G) ∉ K := (Finset.mem_filter.mp hs₀).2
        let K₁ : Subgroup G := Subgroup.closure ((K : Set G) ∪ {(s₀ : G)})
        have hKlt : K < K₁ := by
          refine lt_of_le_of_ne (fun x hx => Subgroup.subset_closure (Or.inl hx)) ?_
          intro hEq
          exact hnotmem (hEq ▸ Subgroup.subset_closure (Or.inr rfl))
        have hdepth1 : subgroupDepth K₁ ≤ d := by
          have := subgroupDepth_lt_of_lt hKlt
          omega
        have h1 := ih K₁ hdepth1
        exact (le_div_iff₀ (pow_pos hScard_pos d)).mp h1
      have hsum_ge :
          (T.card : ℝ) * (((density (S : Set G) - lam) / density (S : Set G)) ^ d *
            (S.card : ℝ) ^ d) ≤ (good.card : ℝ) := by
        calc
          (T.card : ℝ) * (((density (S : Set G) - lam) / density (S : Set G)) ^ d *
              (S.card : ℝ) ^ d)
              = ∑ _s₀ ∈ T, (((density (S : Set G) - lam) / density (S : Set G)) ^ d *
                  (S.card : ℝ) ^ d) := by
                simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ s₀ ∈ T, ((goodOf s₀).card : ℝ) := Finset.sum_le_sum hih_each
          _ ≤ (good.card : ℝ) := by exact_mod_cast hcard_ge
      rw [ge_iff_le, le_div_iff₀ (pow_pos hScard_pos (d + 1))]
      have hTmul : ((density (S : Set G) - lam) / density (S : Set G)) * (S.card : ℝ) ≤
          (T.card : ℝ) := (le_div_iff₀ hScard_pos).mp hTcard
      have hpow : ((density (S : Set G) - lam) / density (S : Set G)) ^ (d + 1) *
          (S.card : ℝ) ^ (d + 1) =
          (((density (S : Set G) - lam) / density (S : Set G)) * (S.card : ℝ)) *
          (((density (S : Set G) - lam) / density (S : Set G)) ^ d * (S.card : ℝ) ^ d) := by
        ring
      rw [hpow]
      exact (mul_le_mul_of_nonneg_right hTmul (by positivity)).trans hsum_ge

/-- Consequence of `card_tuples_in_subset_density_gt_ge` for uniform draws from `G^d`:
the fraction of `d`-tuples in `G^d` lying in `S^d` and generating (with `K`) a subgroup of density
`> λ` is at least `(μ(S) - λ)^d`. -/
theorem card_tuples_in_group_density_gt_ge (K : Subgroup G) (S : Finset G) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hS : lam < density (S : Set G)) {d : ℕ} (hd : subgroupDepth K ≤ d) :
    ({g : Fin d → G |
        (∀ i, g i ∈ S) ∧
        lam < density (Subgroup.closure ((K : Set G) ∪ Set.range g) : Set G)}.ncard : ℝ) /
      ((Fintype.card G : ℝ) ^ d) ≥ (density (S : Set G) - lam) ^ d := by
  classical
  rw [ncard_setOf_eq_card_filter]
  have h1 := card_tuples_in_subset_density_gt_ge K S hlam0 hS hd
  rw [ncard_setOf_eq_card_filter] at h1
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hμS_pos : 0 < density (S : Set G) := lt_of_le_of_lt hlam0 hS
  have hScard_pos : (0 : ℝ) < S.card := by
    have hSdens : (S.card : ℝ) = density (S : Set G) * (Fintype.card G : ℝ) := by
      rw [density_coe, div_mul_cancel₀ _ hGpos.ne']
    nlinarith
  have hbij :
      (Finset.univ.filter (fun s : Fin d → S =>
        lam < density (Subgroup.closure ((K : Set G) ∪ Set.range (fun i => (s i : G))) :
          Set G))).card =
      (Finset.univ.filter (fun g : Fin d → G =>
        (∀ i, g i ∈ S) ∧
        lam < density (Subgroup.closure ((K : Set G) ∪ Set.range g) : Set G))).card := by
    refine Finset.card_bij (fun s _ i => (s i : G)) ?_ ?_ ?_
    · intro s hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (s i).2,
        (Finset.mem_filter.mp hs).2⟩
    · intro s₁ _ s₂ _ h
      funext i
      exact Subtype.ext (congrFun h i)
    · intro g hg
      have hmem := (Finset.mem_filter.mp hg).2
      exact ⟨fun i => ⟨g i, hmem.1 i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.2⟩, rfl⟩
  rw [← hbij]
  have hmul : ((Finset.univ.filter (fun s : Fin d → S =>
        lam < density (Subgroup.closure ((K : Set G) ∪ Set.range (fun i => (s i : G))) :
          Set G))).card : ℝ) ≥
      ((density (S : Set G) - lam) / density (S : Set G)) ^ d * (S.card : ℝ) ^ d :=
    (le_div_iff₀ (pow_pos hScard_pos d)).mp h1
  have hSdens : (S.card : ℝ) = density (S : Set G) * (Fintype.card G : ℝ) := by
    rw [density_coe, div_mul_cancel₀ _ hGpos.ne']
  rw [ge_iff_le, le_div_iff₀ (pow_pos hGpos d)]
  have hsimp : ((density (S : Set G) - lam) / density (S : Set G)) ^ d * (S.card : ℝ) ^ d =
      (density (S : Set G) - lam) ^ d * (Fintype.card G : ℝ) ^ d := by
    rw [hSdens, mul_pow, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hμS_pos.ne']
  linarith

end RandomElements

/-! ### Shallow Random Generation (SRG) and Subset Generation (KLC) -/

section SRG_KLC

/-- A finite group `G` is `(k, d)`-shallow generating if the fraction of `k`-tuples in `G^k`
generating a subgroup of depth `> d` is strictly less than `(Λ_G^*)^k`. -/
@[expose]
def IsShallowGenerating.{u} (G : Type u) [Group G] [Fintype G] (k d : ℕ) : Prop :=
  ((Finset.univ.filter (fun g : Fin k → G =>
      d < subgroupDepth (Subgroup.closure (Set.range g)))).card : ℝ) /
    ((Fintype.card G : ℝ) ^ k) < (minMaxAgreement G) ^ k

theorem isShallowGenerating_iff.{u} {G : Type u} [Group G] [Fintype G] {k d : ℕ} :
    IsShallowGenerating G k d ↔
      ((Finset.univ.filter (fun g : Fin k → G =>
          d < subgroupDepth (Subgroup.closure (Set.range g)))).card : ℝ) /
        ((Fintype.card G : ℝ) ^ k) < (minMaxAgreement G) ^ k :=
  Iff.rfl

/-- A class of finite groups is SRG if there exist uniform `k, d ∈ ℕ` such that every group in
the class is `(k, d)`-shallow generating. -/
@[expose]
def IsSRGClass.{u} {ι : Type*} (G : ι → Σ (A : Type u), Group A × Fintype A) : Prop :=
  ∃ k d : ℕ, ∀ i : ι,
    let _ := (G i).2.1
    let _ := (G i).2.2
    IsShallowGenerating (G i).1 k d

/-- A finite group `G` is `(k, λ, c)`-subset-generated (KLC) if for every subset `S ⊆ G` with
`μ(S) > λ`, a uniform `k`-tuple from `S^k` generates a subgroup of density `> λ` with probability
at least `(1 - λ / μ(S))^c`. -/
@[expose]
def IsSubsetGenerated (G : Type*) [Group G] [Fintype G] (k : ℕ) (lam c : ℝ) : Prop :=
  ∀ S : Finset G, lam < density (S : Set G) →
    ({s : Fin k → S |
        lam < density (Subgroup.closure (Set.range (fun i => (s i : G))) : Set G)}.ncard : ℝ) /
      ((S.card : ℝ) ^ k) ≥ (1 - lam / density (S : Set G)) ^ c

/-- Affine version of subset generation using `affineClosure` instead of `Subgroup.closure`. -/
@[expose]
def IsAffineGenerated (G : Type*) [Group G] [Fintype G] (k : ℕ) (lam c : ℝ) : Prop :=
  ∀ S : Finset G, lam < density (S : Set G) →
    ({s : Fin k → S |
        lam < density (affineClosure (Set.range (fun i => (s i : G))))}.ncard : ℝ) /
      ((S.card : ℝ) ^ k) ≥ (1 - lam / density (S : Set G)) ^ c

/-- A set `S` of subgroups of `G` is a `(G, λ)`-starting set if every subgroup `K ≤ G` of density
`> λ` contains some member of `S`. -/
@[expose]
def IsStartingSet {G : Type*} [Group G] [Fintype G] (S : Set (Subgroup G)) (lam : ℝ) : Prop :=
  ∀ K : Subgroup G, lam < density (K : Set G) → ∃ M ∈ S, M ≤ K

section KLCProps

variable {G : Type*} [Group G] [Fintype G]

/-- Every finite group is `(k, 0, c)`-subset-generated for all `k ≥ 1` and `c ≥ 0`. -/
theorem isSubsetGenerated_zero {k : ℕ} {c : ℝ} : IsSubsetGenerated G k 0 c := by
  classical
  intro S hS
  rw [ncard_setOf_eq_card_filter]
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hScard_pos : (0 : ℝ) < S.card := by
    have hSdens : (S.card : ℝ) = density (S : Set G) * (Fintype.card G : ℝ) := by
      rw [density_coe, div_mul_cancel₀ _ hGpos.ne']
    nlinarith
  have hall : ∀ s : Fin k → S,
      (0 : ℝ) < density (Subgroup.closure (Set.range (fun i => (s i : G))) : Set G) := by
    intro s
    rw [density_eq_ncard_div]
    apply div_pos _ hGpos
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr ⟨(1 : G), Subgroup.one_mem _⟩
  rw [Finset.filter_true_of_mem (fun s _ => hall s), Finset.card_univ, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_fin, Nat.cast_pow, div_self (pow_ne_zero _ hScard_pos.ne')]
  simp [Real.one_rpow]

/-- Subset-generation is monotone in `k` (when `0 ≤ lam`). -/
theorem isSubsetGenerated_mono_left {k k' : ℕ} {lam c : ℝ} (hlam0 : 0 ≤ lam) (hkk' : k ≤ k')
    (h : IsSubsetGenerated G k lam c) : IsSubsetGenerated G k' lam c := by
  classical
  intro S hS
  rw [ncard_setOf_eq_card_filter]
  have hμS_pos : 0 < density (S : Set G) := lt_of_le_of_lt hlam0 hS
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hScard_pos : (0 : ℝ) < S.card := by
    have hSdens : (S.card : ℝ) = density (S : Set G) * (Fintype.card G : ℝ) := by
      rw [density_coe, div_mul_cancel₀ _ hGpos.ne']
    nlinarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkk'
  let goodK := Finset.univ.filter (fun s : Fin k → S =>
    lam < density (Subgroup.closure (Set.range (fun i => (s i : G))) : Set G))
  let goodKm := Finset.univ.filter (fun s : Fin (k + m) → S =>
    lam < density (Subgroup.closure (Set.range (fun i => (s i : G))) : Set G))
  let e : (Fin k → S) × (Fin m → S) → (Fin (k + m) → S) := fun p => Fin.append p.1 p.2
  have he_inj : Function.Injective e := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    ext i
    · have := congrFun heq (Fin.castAdd m i)
      simpa [e, Fin.append_left] using this
    · have := congrFun heq (Fin.natAdd k i)
      simpa [e, Fin.append_right] using this
  have hsub : (goodK ×ˢ (Finset.univ : Finset (Fin m → S))).image e ⊆ goodKm := by
    rintro _ hmem
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hmem
    have ha := (Finset.mem_filter.mp (Finset.mem_product.mp hab).1).2
    have hcl : Subgroup.closure (Set.range (fun i => (a i : G))) ≤
        Subgroup.closure (Set.range (fun i => ((Fin.append a b : Fin (k + m) → S) i : G))) := by
      refine Subgroup.closure_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨Fin.castAdd m i, by simp [Fin.append_left]⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_lt_of_le ha (density_mono (SetLike.coe_subset_coe.mpr hcl))⟩
  have hcard : goodK.card * S.card ^ m ≤ goodKm.card := by
    calc
      goodK.card * S.card ^ m
          = (goodK ×ˢ (Finset.univ : Finset (Fin m → S))).card := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
              Fintype.card_fin]
      _ = ((goodK ×ˢ (Finset.univ : Finset (Fin m → S))).image e).card :=
        (Finset.card_image_of_injective _ he_inj).symm
      _ ≤ goodKm.card := Finset.card_le_card hsub
  have hbase := h S hS
  rw [ncard_setOf_eq_card_filter] at hbase
  have hcardR : (goodK.card : ℝ) * (S.card : ℝ) ^ m ≤ (goodKm.card : ℝ) := by
    exact_mod_cast hcard
  rw [ge_iff_le]
  refine hbase.trans ?_
  have heq : (goodK.card : ℝ) / (S.card : ℝ) ^ k =
      ((goodK.card : ℝ) * (S.card : ℝ) ^ m) / (S.card : ℝ) ^ (k + m) := by
    rw [pow_add, mul_div_mul_right _ _ (pow_ne_zero m hScard_pos.ne')]
  rw [heq]
  exact div_le_div_of_nonneg_right hcardR (by positivity)

/-- Subset-generation is monotone in `c` when `0 ≤ lam`. -/
theorem isSubsetGenerated_mono_right {k : ℕ} {lam c c' : ℝ} (hlam0 : 0 ≤ lam) (hcc' : c ≤ c')
    (h : IsSubsetGenerated G k lam c) : IsSubsetGenerated G k lam c' := by
  intro S hS
  have hμS_pos : 0 < density (S : Set G) := lt_of_le_of_lt hlam0 hS
  have hbase_le : 1 - lam / density (S : Set G) ≤ 1 := by
    have : 0 ≤ lam / density (S : Set G) := div_nonneg hlam0 hμS_pos.le
    linarith
  have hbase_pos : 0 < 1 - lam / density (S : Set G) := by
    rw [sub_pos, div_lt_one hμS_pos]
    exact hS
  exact (Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le hcc').trans (h S hS)

/-- Every `(k, λ, c)`-affine-generated group is `(k, λ, c)`-subset-generated. -/
theorem isAffineGenerated_imp_isSubsetGenerated {k : ℕ} {lam c : ℝ}
    (h : IsAffineGenerated G k lam c) : IsSubsetGenerated G k lam c := by
  classical
  intro S hS
  rw [ncard_setOf_eq_card_filter]
  have hS' := h S hS
  rw [ncard_setOf_eq_card_filter] at hS'
  refine hS'.trans ?_
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun s hs => ?_))
    (by positivity)
  have hgt := (Finset.mem_filter.mp hs).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hgt ?_⟩
  exact density_mono (affineClosure_le Subgroup.subset_closure
    (by simpa using isAffineClosed_leftCoset (1 : G) (Subgroup.closure _)))

/-- Every `(k, λ, c)`-subset-generated group is `(k + 1, λ, c)`-affine-generated
(when `0 ≤ lam`). -/
theorem isAffineGenerated_succ_of_isSubsetGenerated {k : ℕ} {lam c : ℝ} (hlam0 : 0 ≤ lam)
    (h : IsSubsetGenerated G k lam c) : IsAffineGenerated G (k + 1) lam c := by
  classical
  intro S hS
  rw [ncard_setOf_eq_card_filter]
  have hμS_pos : 0 < density (S : Set G) := lt_of_le_of_lt hlam0 hS
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hScard_pos : (0 : ℝ) < S.card := by
    have hSdens : (S.card : ℝ) = density (S : Set G) * (Fintype.card G : ℝ) := by
      rw [density_coe, div_mul_cancel₀ _ hGpos.ne']
    nlinarith
  let goodAff := Finset.univ.filter (fun s : Fin (k + 1) → S =>
    lam < density (affineClosure (Set.range (fun i => (s i : G)))))
  have hper_s0 : ∀ s₀ : S,
      (1 - lam / density (S : Set G)) ^ c * (S.card : ℝ) ^ k ≤
        ((Finset.univ.filter (fun t : Fin k → S =>
          lam < density (affineClosure (Set.range (fun i =>
            ((Fin.cons s₀ t : Fin (k + 1) → S) i : G)))))).card : ℝ) := by
    intro s₀
    let S' : Finset G := S.image (fun x => (s₀ : G)⁻¹ * x)
    have hS'card : S'.card = S.card :=
      Finset.card_image_of_injective S (mul_right_injective (s₀ : G)⁻¹)
    have hS'dens : density (S' : Set G) = density (S : Set G) := by
      rw [density_coe, density_coe, hS'card]
    have hS'gt : lam < density (S' : Set G) := hS'dens ▸ hS
    have hsub := h S' hS'gt
    rw [ncard_setOf_eq_card_filter, hS'dens, hS'card] at hsub
    have hle := (le_div_iff₀ (pow_pos hScard_pos k)).mp hsub
    refine hle.trans ?_
    have hbij :
        (Finset.univ.filter (fun u : Fin k → S' =>
          lam < density (Subgroup.closure (Set.range (fun i => (u i : G))) : Set G))).card ≤
        (Finset.univ.filter (fun t : Fin k → S =>
          lam < density (affineClosure (Set.range (fun i =>
            ((Fin.cons s₀ t : Fin (k + 1) → S) i : G)))))).card := by
      let mapT : (Fin k → S) → (Fin k → S') := fun t i =>
        ⟨(s₀ : G)⁻¹ * (t i : G), Finset.mem_image.mpr ⟨(t i : G), (t i).2, rfl⟩⟩
      have hmapT_bij : Function.Bijective mapT := by
        constructor
        · intro t₁ t₂ heq
          funext i
          apply Subtype.ext
          have := congrArg Subtype.val (congrFun heq i)
          exact mul_left_cancel this
        · intro u
          have hex : ∀ i, ∃ x ∈ S, (s₀ : G)⁻¹ * x = (u i : G) := fun i =>
            Finset.mem_image.mp (u i).2
          choose x hxS hxeq using hex
          refine ⟨fun i => ⟨x i, hxS i⟩, ?_⟩
          funext i
          exact Subtype.ext (hxeq i)
      let invMap := Equiv.ofBijective mapT hmapT_bij
      refine Finset.card_le_card_of_injOn invMap.symm (fun u hu => ?_)
        (fun _ _ _ _ heq => invMap.symm.injective heq)
      have hgt := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hmem0 : (s₀ : G) ∈
          Set.range (fun i => ((Fin.cons s₀ (invMap.symm u) : Fin (k + 1) → S) i : G)) :=
        ⟨0, rfl⟩
      rw [density_affineClosure_of_mem hmem0]
      refine lt_of_lt_of_le hgt (density_mono (Subgroup.closure_mono ?_))
      rintro _ ⟨i, rfl⟩
      have hspec : mapT (invMap.symm u) i = u i := congrFun (invMap.apply_symm_apply u) i
      have hval : (s₀ : G)⁻¹ * (invMap.symm u i : G) = (u i : G) := congrArg Subtype.val hspec
      exact ⟨(invMap.symm u i : G), ⟨i.succ, rfl⟩, hval⟩
    exact_mod_cast hbij
  have hsum :
      (S.card : ℝ) * ((1 - lam / density (S : Set G)) ^ c * (S.card : ℝ) ^ k) ≤
        (goodAff.card : ℝ) := by
    have hsplit : (goodAff.card : ℝ) = ∑ s₀ : S,
        ((Finset.univ.filter (fun t : Fin k → S =>
          lam < density (affineClosure (Set.range (fun i =>
            ((Fin.cons s₀ t : Fin (k + 1) → S) i : G)))))).card : ℝ) := by
      have hcardEq : goodAff.card = ∑ s₀ : S,
          (Finset.univ.filter (fun t : Fin k → S =>
            lam < density (affineClosure (Set.range (fun i =>
              ((Fin.cons s₀ t : Fin (k + 1) → S) i : G)))))).card := by
        let e : (Σ _ : S, Fin k → S) ≃ (Fin (k + 1) → S) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun s => ⟨s 0, Fin.tail s⟩
            left_inv := fun ⟨a, t⟩ => by simp [Fin.tail_cons]
            right_inv := fun s => by simp [Fin.cons_self_tail] }
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => e.symm p) ?_ ?_ ?_
        · intro s hs
          refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ?_⟩⟩
          have hgt := (Finset.mem_filter.mp hs).2
          simpa [e, Fin.cons_self_tail] using hgt
        · intro s₁ _ s₂ _ h; exact e.symm.injective h
        · intro p hp
          refine ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply p⟩
          exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      exact_mod_cast hcardEq
    rw [hsplit]
    calc
      (S.card : ℝ) * ((1 - lam / density (S : Set G)) ^ c * (S.card : ℝ) ^ k)
          = ∑ _s₀ : S, ((1 - lam / density (S : Set G)) ^ c * (S.card : ℝ) ^ k) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s₀ : S, _ := Finset.sum_le_sum fun s₀ _ => hper_s0 s₀
  rw [ge_iff_le, le_div_iff₀ (pow_pos hScard_pos (k + 1))]
  have hpow : (1 - lam / density (S : Set G)) ^ c * (S.card : ℝ) ^ (k + 1) =
      (S.card : ℝ) * ((1 - lam / density (S : Set G)) ^ c * (S.card : ℝ) ^ k) := by ring
  rw [hpow]
  exact hsum

end KLCProps

/-! ### SRG Implies KLC -/

/-- Theorem (SRG implies KLC): if `G` is `(k, d)`-shallow generating, then `G` is
`(k + d, λ, 1 + d)`-subset-generated for every `λ ≥ Λ_G^*` with `λ > 0`. -/
theorem isSubsetGenerated_of_isShallowGenerating.{u} {G : Type u} [Group G] [Fintype G]
    {k d : ℕ} (hSRG : IsShallowGenerating G k d) {lam : ℝ} (hlampos : 0 < lam)
    (hlam : minMaxAgreement G ≤ lam) :
    IsSubsetGenerated G (k + d) lam ((1 + d : ℕ) : ℝ) := by
  classical
  intro S hS
  rw [ncard_setOf_eq_card_filter]
  have hμS_pos : 0 < density (S : Set G) := lt_of_lt_of_le hlampos hS.le
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hScard_pos : (0 : ℝ) < S.card := by
    have hSdens : (S.card : ℝ) = density (S : Set G) * (Fintype.card G : ℝ) := by
      rw [density_coe, div_mul_cancel₀ _ hGpos.ne']
    nlinarith
  have hΛ0 : 0 ≤ minMaxAgreement G := by
    by_cases hG1 : 1 < Fintype.card G
    · exact (minMaxAgreement_pos hG1).le
    · have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hemp :
          {r : ℝ | ∃ (H : Type u) (_ : Group H), homMaxAgreement G H = r ∧ r ≠ 0} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨H, _, hr, hr0⟩
        apply hr0
        rw [← hr, ← codeMaxAgreement_homCode_eq]
        exact codeMaxAgreement_eq_zero_of_subsingleton (fun a ha b hb => by
          rcases ha with ⟨φ, rfl⟩; rcases hb with ⟨ψ, rfl⟩
          funext x
          dsimp only
          rw [Subsingleton.elim x 1, map_one, map_one])
      rw [minMaxAgreement_eq_sInf, hemp, Real.sInf_empty]
  have hbad_lt :
      ((Finset.univ.filter (fun g : Fin k → G =>
        d < subgroupDepth (Subgroup.closure (Set.range g)))).card : ℝ) /
      ((Fintype.card G : ℝ) ^ k) < lam ^ k :=
    lt_of_lt_of_le hSRG (pow_le_pow_left₀ hΛ0 hlam k)
  let shallowS := Finset.univ.filter (fun g : Fin k → S =>
    subgroupDepth (Subgroup.closure (Set.range (fun i => (g i : G)))) ≤ d)
  have hshallow_ge :
      (shallowS.card : ℝ) / ((S.card : ℝ) ^ k) ≥ 1 - lam / density (S : Set G) := by
    let badS := Finset.univ.filter (fun g : Fin k → S =>
      d < subgroupDepth (Subgroup.closure (Set.range (fun i => (g i : G)))))
    let badG := Finset.univ.filter (fun g : Fin k → G =>
      d < subgroupDepth (Subgroup.closure (Set.range g)))
    have hbad_le : badS.card ≤ badG.card := by
      refine Finset.card_le_card_of_injOn (fun g i => (g i : G)) ?_ ?_
      · intro g hg
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩
      · intro g₁ _ g₂ _ heq
        funext i; exact Subtype.ext (congrFun heq i)
    have hpart : shallowS.card + badS.card = S.card ^ k := by
      simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, not_le]
        using Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun g : Fin k → S =>
            subgroupDepth (Subgroup.closure (Set.range (fun i => (g i : G)))) ≤ d)
    have hbadG_lt : (badG.card : ℝ) < lam ^ k * (Fintype.card G : ℝ) ^ k :=
      (div_lt_iff₀ (pow_pos hGpos k)).mp hbad_lt
    have hSdens : (S.card : ℝ) = density (S : Set G) * (Fintype.card G : ℝ) := by
      rw [density_coe, div_mul_cancel₀ _ hGpos.ne']
    have hbadS_lt : (badS.card : ℝ) / ((S.card : ℝ) ^ k) < (lam / density (S : Set G)) ^ k := by
      rw [div_lt_iff₀ (pow_pos hScard_pos k), hSdens, mul_pow, ← mul_assoc, div_pow,
        div_mul_cancel₀ _ (pow_ne_zero k hμS_pos.ne')]
      exact lt_of_le_of_lt (by exact_mod_cast hbad_le) hbadG_lt
    have hpow_le : (lam / density (S : Set G)) ^ k ≤ lam / density (S : Set G) ∨ k = 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact Or.inr rfl
      · left
        have hlt1 : lam / density (S : Set G) < 1 := (div_lt_one hμS_pos).mpr hS
        have hnn : 0 ≤ lam / density (S : Set G) := div_nonneg hlampos.le hμS_pos.le
        exact pow_le_of_le_one hnn hlt1.le (by omega)
    rcases hpow_le with hpow_le | rfl
    · have hsumR : (shallowS.card : ℝ) / (S.card : ℝ) ^ k + (badS.card : ℝ) / (S.card : ℝ) ^ k =
          1 := by
        rw [← add_div, ← Nat.cast_add, hpart, Nat.cast_pow,
          div_self (pow_ne_zero k hScard_pos.ne')]
      linarith
    · -- `k = 0`: `badG.card < 1 * 1 = 1`, so `badG` is empty and `shallowS.card = 1`.
      have hbad0 : badG.card = 0 := by
        have : (badG.card : ℝ) < 1 := by simpa using hbadG_lt
        exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast this)
      have hbadS0 : badS.card = 0 := Nat.eq_zero_of_le_zero (hbad_le.trans (le_of_eq hbad0))
      rw [hbadS0, add_zero, pow_zero] at hpart
      simp only [hpart, Nat.cast_one, pow_zero, div_one, ge_iff_le]
      have : 0 ≤ lam / density (S : Set G) := div_nonneg hlampos.le hμS_pos.le
      linarith
  -- Now combine `shallowS` with `card_tuples_in_subset_density_gt_ge`.
  let goodAll := Finset.univ.filter (fun s : Fin (k + d) → S =>
    lam < density (Subgroup.closure (Set.range (fun i => (s i : G))) : Set G))
  let goodOf : (Fin k → S) → Finset (Fin d → S) := fun g =>
    Finset.univ.filter (fun t : Fin d → S =>
      lam < density (Subgroup.closure
        ((Subgroup.closure (Set.range (fun i => (g i : G))) : Set G) ∪
          Set.range (fun i => (t i : G))) : Set G))
  let e : (Fin k → S) × (Fin d → S) → (Fin (k + d) → S) := fun p => Fin.append p.1 p.2
  have he_inj : Function.Injective e := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    ext i
    · have := congrFun heq (Fin.castAdd d i); simpa [e, Fin.append_left] using this
    · have := congrFun heq (Fin.natAdd k i); simpa [e, Fin.append_right] using this
  have hsub : (shallowS.sigma goodOf).image (fun p => e (p.1, p.2)) ⊆ goodAll := by
    rintro _ hmem
    obtain ⟨⟨g, t⟩, hgt, rfl⟩ := Finset.mem_image.mp hmem
    have ht := (Finset.mem_filter.mp (Finset.mem_sigma.mp hgt).2).2
    have hcl : Subgroup.closure ((Subgroup.closure (Set.range (fun i => (g i : G))) : Set G) ∪
        Set.range (fun i => (t i : G))) ≤
        Subgroup.closure (Set.range (fun i => ((Fin.append g t : Fin (k + d) → S) i : G))) := by
      rw [Subgroup.closure_le]
      rintro x (hx | ⟨i, rfl⟩)
      · refine Subgroup.closure_mono ?_ hx
        rintro _ ⟨i, rfl⟩
        exact ⟨Fin.castAdd d i, by simp [Fin.append_left]⟩
      · exact Subgroup.subset_closure ⟨Fin.natAdd k i, by simp [Fin.append_right]⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_lt_of_le ht (density_mono (SetLike.coe_subset_coe.mpr hcl))⟩
  have hcard_ge : ∑ g ∈ shallowS, (goodOf g).card ≤ goodAll.card := by
    calc
      ∑ g ∈ shallowS, (goodOf g).card = (shallowS.sigma goodOf).card :=
        (Finset.card_sigma _ _).symm
      _ = ((shallowS.sigma goodOf).image (fun p => e (p.1, p.2))).card :=
        (Finset.card_image_of_injective _ (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
          have := he_inj h; cases this; rfl)).symm
      _ ≤ goodAll.card := Finset.card_le_card hsub
  have hih_each : ∀ g ∈ shallowS,
      (1 - lam / density (S : Set G)) ^ d * (S.card : ℝ) ^ d ≤ ((goodOf g).card : ℝ) := by
    intro g hg
    have hdepth := (Finset.mem_filter.mp hg).2
    have h1 := card_tuples_in_subset_density_gt_ge
      (Subgroup.closure (Set.range (fun i => (g i : G)))) S hlampos.le hS hdepth
    rw [ncard_setOf_eq_card_filter] at h1
    have hrew : (density (S : Set G) - lam) / density (S : Set G) =
        1 - lam / density (S : Set G) := by
      field_simp [hμS_pos.ne']
    rw [hrew] at h1
    exact (le_div_iff₀ (pow_pos hScard_pos d)).mp h1
  have hsum_ge :
      (shallowS.card : ℝ) * ((1 - lam / density (S : Set G)) ^ d * (S.card : ℝ) ^ d) ≤
        (goodAll.card : ℝ) := by
    calc
      (shallowS.card : ℝ) * ((1 - lam / density (S : Set G)) ^ d * (S.card : ℝ) ^ d)
          = ∑ _g ∈ shallowS, ((1 - lam / density (S : Set G)) ^ d * (S.card : ℝ) ^ d) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ g ∈ shallowS, ((goodOf g).card : ℝ) := Finset.sum_le_sum hih_each
      _ ≤ (goodAll.card : ℝ) := by exact_mod_cast hcard_ge
  have hsh_mul : (1 - lam / density (S : Set G)) * (S.card : ℝ) ^ k ≤ (shallowS.card : ℝ) :=
    (le_div_iff₀ (pow_pos hScard_pos k)).mp hshallow_ge
  have hbase_pos : 0 < 1 - lam / density (S : Set G) := by
    rw [sub_pos, div_lt_one hμS_pos]
    exact hS
  rw [ge_iff_le, le_div_iff₀ (pow_pos hScard_pos (k + d)), Real.rpow_natCast, pow_add, pow_one,
    pow_add]
  have hrew2 : (1 - lam / density (S : Set G)) * (1 - lam / density (S : Set G)) ^ d *
      ((S.card : ℝ) ^ k * (S.card : ℝ) ^ d) =
      ((1 - lam / density (S : Set G)) * (S.card : ℝ) ^ k) *
      ((1 - lam / density (S : Set G)) ^ d * (S.card : ℝ) ^ d) := by ring
  rw [hrew2]
  exact (mul_le_mul_of_nonneg_right hsh_mul (by positivity)).trans hsum_ge

end SRG_KLC

end PaperLib.GroupTheory

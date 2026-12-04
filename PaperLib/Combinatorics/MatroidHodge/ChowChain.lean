module

public import PaperLib.Combinatorics.MatroidHodge.ChowDivisor

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chain-Gap Combinatorics for Matroid Chow Rings

Provides chain splitting at a flat `G ∈ s` under `chowDivisorMap G`, the unique rank-2 gap
decomposition for chains of length `d - 1` in a rank-`(d + 1)` matroid, and evaluation of any
normalized top-degree functional on `β_N * x_t` and `α_N * x_t`.

## Main declarations
- `Matroid.chain_rk_injOn`: rank is injective on any chain of proper flats.
- `Matroid.chain_split_at`, `Matroid.maximalChain_split`: splitting a chain at `G ∈ s` into chains
  in `M ↾ G` and `M ／ G` under `chowDivisorMap G`.
- `Matroid.chain_sub_one_gap`: unique missing rank `r₀` and rank-2 gap `(L, U)` of a chain of
  cardinality `d - 1`.
- `Matroid.unique_between_of_mem`: unique intermediate flat containing `e ∈ U \ L`.
- `Matroid.eval_beta_and_alpha_mul_chain`: evaluates `f (β_N * x_t)` and `f (α_N * x_t)` for any
  normalized functional `f`.
-/

@[expose] public section

open Set Finset
open scoped TensorProduct

namespace Matroid

section ChainCombinatorics
variable {α : Type*}

/-- Rank is strictly increasing, hence injective, on any chain of proper flats. -/
lemma chain_rk_injOn {M : Matroid α} [RankFinite M] {s : Finset M.ProperFlat}
    (hs : IsChain (· ≤ ·) (s : Set M.ProperFlat)) :
    Set.InjOn (fun F : M.ProperFlat ↦ M.rk (F : Set α)) (s : Set M.ProperFlat) := by
  intro F₁ hF₁ F₂ hF₂ hEq
  rcases hs.total hF₁ hF₂ with hle | hle
  · exact eq_of_le_of_not_lt hle fun hlt ↦ (ProperFlat.rk_lt_rk_of_lt hlt).ne hEq
  · exact (eq_of_le_of_not_lt hle fun hlt ↦ (ProperFlat.rk_lt_rk_of_lt hlt).ne hEq.symm).symm

/-- Splitting a chain `s` of proper flats at `G ∈ s` into chains `s₁` in `M ↾ G` and `s₂` in
`M ／ G`, compatible with `chowDivisorMap G (chowFlagMonomial ℝ M (s.erase G))`. -/
lemma chain_split_at {M : Matroid α} [M.Finite] [M.Loopless] [DecidableEq M.ProperFlat]
    {s : Finset M.ProperFlat} (hs : IsChain (· ≤ ·) (s : Set M.ProperFlat))
    {G : M.ProperFlat} (hGs : G ∈ s) :
    ∃ (s₁ : Finset (M ↾ (G : Set α)).ProperFlat) (s₂ : Finset (M ／ (G : Set α)).ProperFlat),
      IsChain (· ≤ ·) (s₁ : Set (M ↾ (G : Set α)).ProperFlat) ∧
      IsChain (· ≤ ·) (s₂ : Set (M ／ (G : Set α)).ProperFlat) ∧
      s₁.card + s₂.card = s.card - 1 ∧
      (∀ K : (M ↾ (G : Set α)).ProperFlat, K ∈ s₁ ↔ G.restrictEmb K ∈ s) ∧
      (∀ K : (M ／ (G : Set α)).ProperFlat, K ∈ s₂ ↔ G.contractEmb K ∈ s) ∧
      chowDivisorMap G (chowFlagMonomial ℝ M (s.erase G)) =
        chowFlagMonomial ℝ (M ↾ (G : Set α)) s₁ ⊗ₜ[ℝ]
          chowFlagMonomial ℝ (M ／ (G : Set α)) s₂ := by
  classical
  let sL := s.filter (· < G)
  let sR := s.filter (G < ·)
  have hdisj : Disjoint sL sR := Finset.disjoint_left.mpr fun F h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have herase : s.erase G = sL ∪ sR := by
    ext F; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, sL, sR]
    constructor
    · rintro ⟨hFG, hFs⟩
      rcases hs.total hFs hGs with hle | hle
      · exact Or.inl ⟨hFs, lt_of_le_of_ne hle hFG⟩
      · exact Or.inr ⟨hFs, lt_of_le_of_ne hle (Ne.symm hFG)⟩
    · rintro (⟨hFs, hlt⟩ | ⟨hFs, hgt⟩)
      · exact ⟨hlt.ne, hFs⟩
      · exact ⟨hgt.ne', hFs⟩
  let fL : sL → (M ↾ (G : Set α)).ProperFlat :=
    fun F ↦ ProperFlat.restrictOfLt (Finset.mem_filter.mp F.2).2
  let fR : sR → (M ／ (G : Set α)).ProperFlat :=
    fun F ↦ ProperFlat.contractOfGt (Finset.mem_filter.mp F.2).2
  let s₁ : Finset (M ↾ (G : Set α)).ProperFlat := sL.attach.image fL
  let s₂ : Finset (M ／ (G : Set α)).ProperFlat := sR.attach.image fR
  have hinj1 : Function.Injective fL := fun F₁ F₂ h ↦ Subtype.ext <| by
    have h' := congrArg (ProperFlat.restrictEmb G) h
    simpa only [fL, ProperFlat.restrictEmb_restrictOfLt] using h'
  have hinj2 : Function.Injective fR := fun F₁ F₂ h ↦ Subtype.ext <| by
    have h' := congrArg (ProperFlat.contractEmb G) h
    simpa only [fR, ProperFlat.contractEmb_contractOfGt] using h'
  have hch1 : IsChain (· ≤ ·) (s₁ : Set (M ↾ (G : Set α)).ProperFlat) := by
    intro K₁ hK₁ K₂ hK₂ _
    obtain ⟨F₁, _, rfl⟩ := Finset.mem_image.mp hK₁
    obtain ⟨F₂, _, rfl⟩ := Finset.mem_image.mp hK₂
    exact hs.total (Finset.mem_filter.mp F₁.2).1 (Finset.mem_filter.mp F₂.2).1
  have hch2 : IsChain (· ≤ ·) (s₂ : Set (M ／ (G : Set α)).ProperFlat) := by
    intro K₁ hK₁ K₂ hK₂ _
    obtain ⟨F₁, _, rfl⟩ := Finset.mem_image.mp hK₁
    obtain ⟨F₂, _, rfl⟩ := Finset.mem_image.mp hK₂
    rcases hs.total (Finset.mem_filter.mp F₁.2).1 (Finset.mem_filter.mp F₂.2).1 with h | h
    · exact Or.inl (Set.sdiff_subset_sdiff_left h)
    · exact Or.inr (Set.sdiff_subset_sdiff_left h)
  have hcard : s₁.card + s₂.card = s.card - 1 := by
    rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
      Finset.card_attach, Finset.card_attach, ← Finset.card_union_of_disjoint hdisj,
      ← herase, Finset.card_erase_of_mem hGs]
  have hmem1 : ∀ K : (M ↾ (G : Set α)).ProperFlat, K ∈ s₁ ↔ G.restrictEmb K ∈ s := by
    intro K; constructor
    · intro hK; obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hK
      change G.restrictEmb (ProperFlat.restrictOfLt (Finset.mem_filter.mp F.2).2) ∈ s
      rw [ProperFlat.restrictEmb_restrictOfLt]
      exact (Finset.mem_filter.mp F.2).1
    · intro hKs
      exact Finset.mem_image.mpr ⟨⟨G.restrictEmb K,
        Finset.mem_filter.mpr ⟨hKs, G.restrictEmb_lt K⟩⟩, Finset.mem_attach _ _,
        ProperFlat.restrictOfLt_restrictEmb G K⟩
  have hmem2 : ∀ K : (M ／ (G : Set α)).ProperFlat, K ∈ s₂ ↔ G.contractEmb K ∈ s := by
    intro K; constructor
    · intro hK; obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hK
      change G.contractEmb (ProperFlat.contractOfGt (Finset.mem_filter.mp F.2).2) ∈ s
      rw [ProperFlat.contractEmb_contractOfGt]
      exact (Finset.mem_filter.mp F.2).1
    · intro hKs
      exact Finset.mem_image.mpr ⟨⟨G.contractEmb K,
        Finset.mem_filter.mpr ⟨hKs, G.lt_contractEmb K⟩⟩, Finset.mem_attach _ _,
        ProperFlat.contractOfGt_contractEmb G K⟩
  refine ⟨s₁, s₂, hch1, hch2, hcard, hmem1, hmem2, ?_⟩
  rw [herase, chowFlagMonomial_def, Finset.prod_union hdisj, map_mul, map_prod, map_prod]
  have hLprod : ∏ F ∈ sL, chowDivisorMap G (chowFlatClass ℝ M F) =
      chowFlagMonomial ℝ (M ↾ (G : Set α)) s₁ ⊗ₜ[ℝ] 1 := by
    rw [chowFlagMonomial_def, Finset.prod_image (fun _ _ _ _ h ↦ hinj1 h), ← Finset.prod_attach sL]
    have hmap := map_prod (Algebra.TensorProduct.includeLeft
      (R := ℝ) (S := ℝ) (A := ChowRing ℝ (M ↾ (G : Set α))) (B := ChowRing ℝ (M ／ (G : Set α))))
      (fun F : sL ↦ chowFlatClass ℝ (M ↾ (G : Set α)) (fL F)) sL.attach
    simp only [Algebra.TensorProduct.includeLeft_apply] at hmap
    rw [hmap]
    exact Finset.prod_congr rfl fun F _ ↦
      chowDivisorMap_chowFlatClass_of_lt (Finset.mem_filter.mp F.2).2
  have hRprod : ∏ F ∈ sR, chowDivisorMap G (chowFlatClass ℝ M F) =
      1 ⊗ₜ[ℝ] chowFlagMonomial ℝ (M ／ (G : Set α)) s₂ := by
    rw [chowFlagMonomial_def, Finset.prod_image (fun _ _ _ _ h ↦ hinj2 h), ← Finset.prod_attach sR]
    have hmap := map_prod (Algebra.TensorProduct.includeRight
      (R := ℝ) (A := ChowRing ℝ (M ↾ (G : Set α))) (B := ChowRing ℝ (M ／ (G : Set α))))
      (fun F : sR ↦ chowFlatClass ℝ (M ／ (G : Set α)) (fR F)) sR.attach
    simp only [Algebra.TensorProduct.includeRight_apply] at hmap
    rw [hmap]
    exact Finset.prod_congr rfl fun F _ ↦
      chowDivisorMap_chowFlatClass_of_gt (Finset.mem_filter.mp F.2).2
  rw [hLprod, hRprod, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Any chain in a finite loopless matroid of rank `d + 1` has cardinality at most `d`. -/
lemma chain_card_le {M : Matroid α} [RankFinite M] {d : ℕ} (hd : M.rank = d + 1)
    {s : Finset M.ProperFlat} (hs : IsChain (· ≤ ·) (s : Set M.ProperFlat)) :
    s.card ≤ d := by
  classical
  have hsub : s.image (fun F : M.ProperFlat ↦ M.rk (F : Set α)) ⊆ Finset.Icc 1 d := by
    intro r hr; obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hr
    have := F.one_le_rk; have := F.rk_lt_rank
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn (chain_rk_injOn hs), Nat.card_Icc] at hle
  omega

/-- For a maximal chain `s` of length `d` (`M.rank = d + 1`) and `G ∈ s`, the splits `s₁`, `s₂`
are maximal chains in `M ↾ G` and `M ／ G`. -/
lemma maximalChain_split {M : Matroid α} [M.Finite] [M.Loopless] [DecidableEq M.ProperFlat]
    {d : ℕ} (hd : M.rank = d + 1) {s : Finset M.ProperFlat}
    (hs : IsChain (· ≤ ·) (s : Set M.ProperFlat)) (hcard : s.card = d)
    {G : M.ProperFlat} (hGs : G ∈ s) :
    ∃ (s₁ : Finset (M ↾ (G : Set α)).ProperFlat) (s₂ : Finset (M ／ (G : Set α)).ProperFlat),
      IsChain (· ≤ ·) (s₁ : Set (M ↾ (G : Set α)).ProperFlat) ∧
      IsChain (· ≤ ·) (s₂ : Set (M ／ (G : Set α)).ProperFlat) ∧
      s₁.card = M.rk (G : Set α) - 1 ∧
      s₂.card = M.rank - M.rk (G : Set α) - 1 ∧
      chowDivisorMap G (chowFlagMonomial ℝ M (s.erase G)) =
        chowFlagMonomial ℝ (M ↾ (G : Set α)) s₁ ⊗ₜ[ℝ]
          chowFlagMonomial ℝ (M ／ (G : Set α)) s₂ := by
  obtain ⟨s₁, s₂, hch1, hch2, hsum, _, _, hphi⟩ := chain_split_at hs hGs
  have hle1 : s₁.card ≤ M.rk (G : Set α) - 1 :=
    chain_card_le (by rw [restrictProperFlat_rank]; have := G.one_le_rk; omega) hch1
  have hle2 : s₂.card ≤ M.rank - M.rk (G : Set α) - 1 :=
    chain_card_le (by rw [contractProperFlat_rank]; have := G.rk_lt_rank; omega) hch2
  have := G.one_le_rk; have := G.rk_lt_rank
  exact ⟨s₁, s₂, hch1, hch2, by omega, by omega, hphi⟩

/-- Unique rank-2 gap `(r₀, L, U)` of a chain `s` of cardinality `d - 1`
(`M.rank = d + 1`, `d ≥ 1`). -/
lemma chain_sub_one_gap {M : Matroid α} [M.Finite] [M.Loopless] {d : ℕ}
    (hd : M.rank = d + 1) (hd1 : 1 ≤ d) {s : Finset M.ProperFlat}
    (hs : IsChain (· ≤ ·) (s : Set M.ProperFlat)) (hcard : s.card = d - 1) :
    ∃ (r₀ : ℕ) (L U : M.Flat),
      1 ≤ r₀ ∧ r₀ ≤ d ∧ M.rk (L : Set α) = r₀ - 1 ∧ M.rk (U : Set α) = r₀ + 1 ∧ L < U ∧
      (L = ⊥ ↔ r₀ = 1) ∧ (U = ⊤ ↔ r₀ = d) ∧
      (s.image (fun F : M.ProperFlat ↦ M.rk (F : Set α)) = (Finset.Icc 1 d).erase r₀) ∧
      (∀ F ∈ s, (F.carrier ≤ L ∧ M.rk (F : Set α) ≤ r₀ - 1) ∨
        (U ≤ F.carrier ∧ r₀ + 1 ≤ M.rk (F : Set α))) ∧
      (L ≠ ⊥ → ∃ FL ∈ s, FL.carrier = L ∧ chowUpperNeighbor s FL = U ∧
        M.rk (chowLowerNeighbor s FL : Set α) + 1 = M.rk (FL : Set α)) ∧
      (U ≠ ⊤ → ∃ FU ∈ s, FU.carrier = U ∧ chowLowerNeighbor s FU = L ∧
        M.rk (FU : Set α) + 1 = M.rk (chowUpperNeighbor s FU : Set α)) ∧
      (∀ F ∈ s, F.carrier ≠ L → F.carrier ≠ U →
        M.rk (chowLowerNeighbor s F : Set α) + 1 = M.rk (F : Set α) ∧
        M.rk (F : Set α) + 1 = M.rk (chowUpperNeighbor s F : Set α)) ∧
      (∀ G : M.ProperFlat, (G ∉ s ∧ ∀ H ∈ s, H ≤ G ∨ G ≤ H) ↔
        L < G.carrier ∧ G.carrier < U) := by
  classical
  let R := s.image (fun F : M.ProperFlat ↦ M.rk (F : Set α))
  have hRsub : R ⊆ Finset.Icc 1 d := by
    intro r hr; obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hr
    have := F.one_le_rk; have := F.rk_lt_rank
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hRcard : R.card = d - 1 := by
    rw [Finset.card_image_of_injOn (chain_rk_injOn hs), hcard]
  have hdiff_card : (Finset.Icc 1 d \ R).card = 1 := by
    rw [Finset.card_sdiff_of_subset hRsub, Nat.card_Icc, hRcard]; omega
  obtain ⟨r₀, hr₀_eq⟩ := Finset.card_eq_one.mp hdiff_card
  have hr₀_mem : r₀ ∈ Finset.Icc 1 d \ R := hr₀_eq ▸ Finset.mem_singleton_self r₀
  have hr₀_I : 1 ≤ r₀ ∧ r₀ ≤ d := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hr₀_mem).1
  have hr₀_notR : r₀ ∉ R := (Finset.mem_sdiff.mp hr₀_mem).2
  have hR_eq : R = (Finset.Icc 1 d).erase r₀ := by
    refine Finset.eq_of_subset_of_card_le (fun r hr ↦ Finset.mem_erase.mpr
      ⟨fun hEq ↦ hr₀_notR (hEq ▸ hr), hRsub hr⟩) ?_
    rw [hRcard, Finset.card_erase_of_mem (Finset.mem_Icc.mpr hr₀_I), Nat.card_Icc]; omega
  have hex_rk : ∀ r, 1 ≤ r → r ≤ d → r ≠ r₀ → ∃ F ∈ s, M.rk (F : Set α) = r := fun r h1 h2 hne ↦
    Finset.mem_image.mp (show r ∈ R by
      rw [hR_eq]; exact Finset.mem_erase.mpr ⟨hne, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩)
  have huniq_rk : ∀ {F₁ F₂}, F₁ ∈ s → F₂ ∈ s →
      M.rk (F₁ : Set α) = M.rk (F₂ : Set α) → F₁ = F₂ := fun h₁ h₂ heq ↦ chain_rk_injOn hs h₁ h₂ heq
  have hord_rk : ∀ {F₁ F₂}, F₁ ∈ s → F₂ ∈ s →
      (F₁ ≤ F₂ ↔ M.rk (F₁ : Set α) ≤ M.rk (F₂ : Set α)) :=
    fun h₁ h₂ ↦ ⟨fun h ↦ M.rk_mono h, fun hr ↦ (hs.total h₁ h₂).elim id fun hge ↦
      (eq_of_le_of_not_lt hge fun hlt ↦ (ProperFlat.rk_lt_rk_of_lt hlt).not_ge hr).symm.le⟩
  have hlow_step : ∀ F ∈ s, M.rk (F : Set α) ≠ r₀ + 1 →
      M.rk (chowLowerNeighbor s F : Set α) + 1 = M.rk (F : Set α) := by
    intro F hFs hFne
    have hF1 := F.one_le_rk; have hFd := F.rk_lt_rank
    by_cases h1 : M.rk (F : Set α) = 1
    · rcases (chowLowerNeighbor_lt_of_isChain hs F).2 with hbot | ⟨H₀, _, hlt, _⟩
      · rw [hbot, Flat.coe_bot, loops_eq_empty, rk_empty, h1]
      · have := ProperFlat.rk_lt_rk_of_lt hlt; have := H₀.one_le_rk; omega
    · obtain ⟨H, hHs, hHrk⟩ := hex_rk (M.rk (F : Set α) - 1) (by omega) (by omega) (by omega)
      have hHF : H < F := lt_of_le_of_ne ((hord_rk hHs hFs).mpr (by omega)) fun hEq ↦ by
        rw [hEq] at hHrk; omega
      have hlt := grade_strictMono (𝕆 := ℕ) (chowLowerNeighbor_lt_of_isChain hs F).1
      have hle : M.rk (H : Set α) ≤ M.rk (chowLowerNeighbor s F : Set α) :=
        M.rk_mono (le_sSup (s := {K : M.Flat | ∃ H ∈ s, H < F ∧ K = H.carrier})
          ⟨H, hHs, hHF, rfl⟩)
      change M.rk (chowLowerNeighbor s F : Set α) < M.rk (F : Set α) at hlt
      omega
  have hup_step : ∀ F ∈ s, M.rk (F : Set α) ≠ r₀ - 1 →
      M.rk (F : Set α) + 1 = M.rk (chowUpperNeighbor s F : Set α) := by
    intro F hFs hFne
    have hF1 := F.one_le_rk; have hFd := F.rk_lt_rank
    by_cases hFd_eq : M.rk (F : Set α) = d
    · rcases (lt_chowUpperNeighbor_of_isChain hs F).2 with htop | ⟨H₁, _, hlt, _⟩
      · rw [htop, Flat.coe_top, rk_ground, hd, hFd_eq]
      · have := ProperFlat.rk_lt_rk_of_lt hlt; have := H₁.rk_lt_rank; omega
    · obtain ⟨H, hHs, hHrk⟩ := hex_rk (M.rk (F : Set α) + 1) (by omega) (by omega) (by omega)
      have hFH : F < H := lt_of_le_of_ne ((hord_rk hFs hHs).mpr (by omega)) fun hEq ↦ by
        rw [hEq] at hHrk; omega
      have hlt := grade_strictMono (𝕆 := ℕ) (lt_chowUpperNeighbor_of_isChain hs F).1
      have hle : M.rk (chowUpperNeighbor s F : Set α) ≤ M.rk (H : Set α) :=
        M.rk_mono (sInf_le (s := {K : M.Flat | ∃ H ∈ s, F < H ∧ K = H.carrier})
          ⟨H, hHs, hFH, rfl⟩)
      change M.rk (F : Set α) < M.rk (chowUpperNeighbor s F : Set α) at hlt
      omega
  let L : M.Flat := if h : r₀ = 1 then ⊥
    else (hex_rk (r₀ - 1) (by omega) (by omega) (by omega)).choose.carrier
  let U : M.Flat := if h : r₀ = d then ⊤
    else (hex_rk (r₀ + 1) (by omega) (by omega) (by omega)).choose.carrier
  have hL_rk : M.rk (L : Set α) = r₀ - 1 := by
    by_cases h1 : r₀ = 1
    · simp only [L, dite_eq_left h1, Flat.coe_bot, loops_eq_empty, rk_empty]; omega
    · simp only [L, dite_eq_right h1]
      exact (hex_rk (r₀ - 1) (by omega) (by omega) (by omega)).choose_spec.2
  have hU_rk : M.rk (U : Set α) = r₀ + 1 := by
    by_cases hd_eq : r₀ = d
    · simp only [U, dite_eq_left hd_eq, Flat.coe_top, rk_ground, hd, hd_eq]
    · simp only [U, dite_eq_right hd_eq]
      exact (hex_rk (r₀ + 1) (by omega) (by omega) (by omega)).choose_spec.2
  have hL_bot : L = ⊥ ↔ r₀ = 1 := by
    by_cases h1 : r₀ = 1
    · simp [L, h1]
    · simp only [L, dite_eq_right h1, h1, iff_false]
      exact (hex_rk (r₀ - 1) (by omega) (by omega) (by omega)).choose.bot_lt.ne'
  have hU_top : U = ⊤ ↔ r₀ = d := by
    by_cases hd_eq : r₀ = d
    · simp [U, hd_eq]
    · simp only [U, dite_eq_right hd_eq, hd_eq, iff_false]
      exact (hex_rk (r₀ + 1) (by omega) (by omega) (by omega)).choose.lt_top.ne
  have hLU : L < U := by
    by_cases h1 : r₀ = 1
    · rw [hL_bot.mpr h1]; by_contra hle
      have h0 : U = ⊥ := le_bot_iff.mp ((eq_or_lt_of_le (bot_le : (⊥ : M.Flat) ≤ U)).elim
        (fun h ↦ h.symm.le) (fun h ↦ absurd h hle))
      rw [h0, Flat.coe_bot, loops_eq_empty, rk_empty] at hU_rk; omega
    · by_cases hd_eq : r₀ = d
      · rw [hU_top.mpr hd_eq]
        simpa [L, dite_eq_right h1] using
          (hex_rk (r₀ - 1) (by omega) (by omega) (by omega)).choose.lt_top
      · simp only [L, U, dite_eq_right h1, dite_eq_right hd_eq, ProperFlat.carrier_lt_carrier]
        have hFL := (hex_rk (r₀ - 1) (by omega) (by omega) (by omega)).choose_spec
        have hFU := (hex_rk (r₀ + 1) (by omega) (by omega) (by omega)).choose_spec
        exact lt_of_le_of_ne ((hord_rk hFL.1 hFU.1).mpr (by omega)) fun hEq ↦ by
          rw [hEq] at hFL; omega
  have hF_side : ∀ F ∈ s, (F.carrier ≤ L ∧ M.rk (F : Set α) ≤ r₀ - 1) ∨
      (U ≤ F.carrier ∧ r₀ + 1 ≤ M.rk (F : Set α)) := by
    intro F hFs
    have hFne : M.rk (F : Set α) ≠ r₀ := fun hEq ↦ hr₀_notR (Finset.mem_image.mpr ⟨F, hFs, hEq⟩)
    have h1 := F.one_le_rk; have h2 := F.rk_lt_rank
    by_cases hlt : M.rk (F : Set α) < r₀
    · left; have hr1 : r₀ ≠ 1 := by omega
      refine ⟨?_, by omega⟩
      simp only [L, dite_eq_right hr1, ProperFlat.carrier_le_carrier]
      exact (hord_rk hFs (hex_rk (r₀ - 1) (by omega) (by omega) (by omega)).choose_spec.1).mpr
        (by rw [(hex_rk (r₀ - 1) (by omega) (by omega) (by omega)).choose_spec.2]; omega)
    · right; have hrd : r₀ ≠ d := by omega
      refine ⟨?_, by omega⟩
      simp only [U, dite_eq_right hrd, ProperFlat.carrier_le_carrier]
      exact (hord_rk (hex_rk (r₀ + 1) (by omega) (by omega) (by omega)).choose_spec.1 hFs).mpr
        (by rw [(hex_rk (r₀ + 1) (by omega) (by omega) (by omega)).choose_spec.2]; omega)
  have hFL_ex : L ≠ ⊥ → ∃ FL ∈ s, FL.carrier = L ∧ chowUpperNeighbor s FL = U ∧
      M.rk (chowLowerNeighbor s FL : Set α) + 1 = M.rk (FL : Set α) := by
    intro hLb
    have h1 : r₀ ≠ 1 := fun h ↦ hLb (hL_bot.mpr h)
    let FL := (hex_rk (r₀ - 1) (by omega) (by omega) (by omega)).choose
    have hFL : FL ∈ s ∧ M.rk (FL : Set α) = r₀ - 1 :=
      (hex_rk (r₀ - 1) (by omega) (by omega) (by omega)).choose_spec
    refine ⟨FL, hFL.1, by simp [L, dite_eq_right h1, FL], ?_, hlow_step FL hFL.1 (by omega)⟩
    by_cases hd_eq : r₀ = d
    · rw [hU_top.mpr hd_eq]
      rcases (lt_chowUpperNeighbor_of_isChain hs FL).2 with htop | ⟨H₁, hH₁s, hlt, _⟩
      · exact htop
      · have := ProperFlat.rk_lt_rk_of_lt hlt; have := H₁.rk_lt_rank
        have hHne : M.rk (H₁ : Set α) ≠ r₀ := fun h ↦ hr₀_notR (Finset.mem_image.mpr ⟨H₁, hH₁s, h⟩)
        omega
    · let FU := (hex_rk (r₀ + 1) (by omega) (by omega) (by omega)).choose
      have hFU : FU ∈ s ∧ M.rk (FU : Set α) = r₀ + 1 :=
        (hex_rk (r₀ + 1) (by omega) (by omega) (by omega)).choose_spec
      have hFLU : FL < FU := lt_of_le_of_ne ((hord_rk hFL.1 hFU.1).mpr (by omega)) fun hEq ↦ by
        rw [hEq] at hFL; omega
      have hUeq : U = FU.carrier := by simp [U, dite_eq_right hd_eq, FU]
      rw [hUeq]; apply le_antisymm
      · exact sInf_le (s := {K : M.Flat | ∃ H ∈ s, FL < H ∧ K = H.carrier}) ⟨FU, hFU.1, hFLU, rfl⟩
      · refine le_sInf ?_; rintro _ ⟨H, hHs, hFLH, rfl⟩
        have := ProperFlat.rk_lt_rk_of_lt hFLH
        have hHne : M.rk (H : Set α) ≠ r₀ := fun h ↦ hr₀_notR (Finset.mem_image.mpr ⟨H, hHs, h⟩)
        exact ProperFlat.carrier_le_carrier.mpr ((hord_rk hFU.1 hHs).mpr (by omega))
  have hFU_ex : U ≠ ⊤ → ∃ FU ∈ s, FU.carrier = U ∧ chowLowerNeighbor s FU = L ∧
      M.rk (FU : Set α) + 1 = M.rk (chowUpperNeighbor s FU : Set α) := by
    intro hUt
    have hd_eq : r₀ ≠ d := fun h ↦ hUt (hU_top.mpr h)
    let FU := (hex_rk (r₀ + 1) (by omega) (by omega) (by omega)).choose
    have hFU : FU ∈ s ∧ M.rk (FU : Set α) = r₀ + 1 :=
      (hex_rk (r₀ + 1) (by omega) (by omega) (by omega)).choose_spec
    refine ⟨FU, hFU.1, by simp [U, dite_eq_right hd_eq, FU], ?_, hup_step FU hFU.1 (by omega)⟩
    by_cases h1 : r₀ = 1
    · rw [hL_bot.mpr h1]
      rcases (chowLowerNeighbor_lt_of_isChain hs FU).2 with hbot | ⟨H₀, hH₀s, hlt, _⟩
      · exact hbot
      · have := ProperFlat.rk_lt_rk_of_lt hlt; have := H₀.one_le_rk
        have hHne : M.rk (H₀ : Set α) ≠ r₀ := fun h ↦ hr₀_notR (Finset.mem_image.mpr ⟨H₀, hH₀s, h⟩)
        omega
    · let FL := (hex_rk (r₀ - 1) (by omega) (by omega) (by omega)).choose
      have hFL : FL ∈ s ∧ M.rk (FL : Set α) = r₀ - 1 :=
        (hex_rk (r₀ - 1) (by omega) (by omega) (by omega)).choose_spec
      have hFLU : FL < FU := lt_of_le_of_ne ((hord_rk hFL.1 hFU.1).mpr (by omega)) fun hEq ↦ by
        rw [hEq] at hFL; omega
      have hLeq : L = FL.carrier := by simp [L, dite_eq_right h1, FL]
      rw [hLeq]; apply le_antisymm
      · refine sSup_le ?_; rintro _ ⟨H, hHs, hHFU, rfl⟩
        have := ProperFlat.rk_lt_rk_of_lt hHFU
        have hHne : M.rk (H : Set α) ≠ r₀ := fun h ↦ hr₀_notR (Finset.mem_image.mpr ⟨H, hHs, h⟩)
        exact ProperFlat.carrier_le_carrier.mpr ((hord_rk hHs hFL.1).mpr (by omega))
      · exact le_sSup (s := {K : M.Flat | ∃ H ∈ s, H < FU ∧ K = H.carrier}) ⟨FL, hFL.1, hFLU, rfl⟩
  have hother : ∀ F ∈ s, F.carrier ≠ L → F.carrier ≠ U →
      M.rk (chowLowerNeighbor s F : Set α) + 1 = M.rk (F : Set α) ∧
      M.rk (F : Set α) + 1 = M.rk (chowUpperNeighbor s F : Set α) := by
    intro F hFs hFL hFU
    have hF1 := F.one_le_rk; have hFd := F.rk_lt_rank
    have hFneL : M.rk (F : Set α) ≠ r₀ - 1 := fun hEq ↦ hFL (by
      have hr1 : r₀ ≠ 1 := by omega
      simp only [L, dite_eq_right hr1]
      exact congrArg ProperFlat.carrier
        (huniq_rk hFs (hex_rk (r₀ - 1) (by omega) (by omega) (by omega)).choose_spec.1
          (by rw [hEq, (hex_rk (r₀ - 1) (by omega) (by omega) (by omega)).choose_spec.2])))
    have hFneU : M.rk (F : Set α) ≠ r₀ + 1 := fun hEq ↦ hFU (by
      have hrd : r₀ ≠ d := by omega
      simp only [U, dite_eq_right hrd]
      exact congrArg ProperFlat.carrier
        (huniq_rk hFs (hex_rk (r₀ + 1) (by omega) (by omega) (by omega)).choose_spec.1
          (by rw [hEq, (hex_rk (r₀ + 1) (by omega) (by omega) (by omega)).choose_spec.2])))
    exact ⟨hlow_step F hFs hFneU, hup_step F hFs hFneL⟩
  have hcomp_iff : ∀ G : M.ProperFlat,
      (G ∉ s ∧ ∀ H ∈ s, H ≤ G ∨ G ≤ H) ↔ L < G.carrier ∧ G.carrier < U := by
    intro G; constructor
    · rintro ⟨hGs, hcomp⟩
      have hGrk : M.rk (G : Set α) = r₀ := by
        by_contra hne
        obtain ⟨H, hHs, hHrk⟩ := hex_rk (M.rk (G : Set α)) G.one_le_rk
          (by have := G.rk_lt_rank; omega) hne
        rcases hcomp H hHs with hle | hle
        · exact hGs ((eq_of_le_of_not_lt hle fun hlt ↦
            (ProperFlat.rk_lt_rk_of_lt hlt).ne hHrk) ▸ hHs)
        · exact hGs ((eq_of_le_of_not_lt hle fun hlt ↦
            (ProperFlat.rk_lt_rk_of_lt hlt).ne hHrk.symm).symm ▸ hHs)
      constructor
      · by_cases h1 : r₀ = 1
        · rw [hL_bot.mpr h1]; exact G.bot_lt
        · obtain ⟨FL, hFLs, hFLeq, _, _⟩ := hFL_ex (fun h ↦ h1 (hL_bot.mp h))
          rw [← hFLeq, ProperFlat.carrier_lt_carrier]
          rcases hcomp FL hFLs with hle | hle
          · exact lt_of_le_of_ne hle fun hEq ↦ hGs (hEq ▸ hFLs)
          · have h1 : M.rk (G : Set α) ≤ M.rk (FL : Set α) := M.rk_mono hle
            have h2 : M.rk (FL : Set α) = r₀ - 1 := by rw [← ProperFlat.coe_carrier, hFLeq, hL_rk]
            omega
      · by_cases hd_eq : r₀ = d
        · rw [hU_top.mpr hd_eq]; exact G.lt_top
        · obtain ⟨FU, hFUs, hFUeq, _, _⟩ := hFU_ex (fun h ↦ hd_eq (hU_top.mp h))
          rw [← hFUeq, ProperFlat.carrier_lt_carrier]
          rcases hcomp FU hFUs with hle | hle
          · have h1 : M.rk (FU : Set α) ≤ M.rk (G : Set α) := M.rk_mono hle
            have h2 : M.rk (FU : Set α) = r₀ + 1 := by rw [← ProperFlat.coe_carrier, hFUeq, hU_rk]
            omega
          · exact lt_of_le_of_ne hle fun hEq ↦ hGs (hEq ▸ hFUs)
    · rintro ⟨hLG, hGU⟩
      have h1 : M.rk (L : Set α) < M.rk (G : Set α) := grade_strictMono (𝕆 := ℕ) hLG
      have h2 : M.rk (G : Set α) < M.rk (U : Set α) := grade_strictMono (𝕆 := ℕ) hGU
      have hGrk : M.rk (G : Set α) = r₀ := by omega
      refine ⟨fun hGs ↦ hr₀_notR (Finset.mem_image.mpr ⟨G, hGs, hGrk⟩), fun H hHs ↦ ?_⟩
      rcases hF_side H hHs with ⟨hHL, _⟩ | ⟨hUH, _⟩
      · exact Or.inl (ProperFlat.carrier_le_carrier.mp (hHL.trans hLG.le))
      · exact Or.inr (ProperFlat.carrier_le_carrier.mp (hGU.le.trans hUH))
  exact ⟨r₀, L, U, hr₀_I.1, hr₀_I.2, hL_rk, hU_rk, hLU, hL_bot, hU_top, hR_eq, hF_side, hFL_ex,
    hFU_ex, hother, hcomp_iff⟩

/-- For flats `L < U` with `rk U = rk L + 2` and `e ∈ U \ L`, there is a unique flat `G` with
`L < G < U` and `e ∈ G`, namely `Flat.ofClosure M (insert e L)`. -/
lemma unique_between_of_mem {M : Matroid α} [RankFinite M] {L U : M.Flat}
    (hLU : L < U) (hrk : M.rk (U : Set α) = M.rk (L : Set α) + 2) {e : α}
    (he : e ∈ (U : Set α) \ (L : Set α)) :
    let Ge : M.Flat := Flat.ofClosure M (insert e (L : Set α))
    L < Ge ∧ Ge < U ∧ e ∈ (Ge : Set α) ∧
      ∀ G : M.Flat, L < G → G < U → e ∈ (G : Set α) → G = Ge := by
  intro Ge
  have hLGe : L < Ge := by
    change (L : Set α) ⊂ Ge
    refine ssubset_iff_subset_ne.mpr ⟨?_, fun hEq ↦ he.2 ?_⟩
    · exact (subset_insert e _).trans
        (M.subset_closure _ (insert_subset (U.subset_ground he.1) L.subset_ground))
    · rw [hEq]
      exact M.mem_closure_of_mem' (mem_insert e _) (U.subset_ground he.1)
  have hGe_le : Ge ≤ U :=
    Flat.ofClosure_le_iff.mpr (inter_subset_left.trans (insert_subset he.1 hLU.le))
  have hGe_rk : M.rk (Ge : Set α) = M.rk (L : Set α) + 1 := by
    rw [Flat.coe_ofClosure, rk_closure_eq]
    have h1 := M.eRk_insert_eq_add_one (X := (L : Set α))
      ⟨U.subset_ground he.1, by rw [L.closure_coe]; exact he.2⟩
    rwa [← cast_rk_eq (M.isRkFinite_set _), ← cast_rk_eq (M.isRkFinite_set _),
      ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj] at h1
  have hGeU : Ge < U := lt_of_le_of_ne hGe_le fun hEq ↦ by rw [hEq] at hGe_rk; omega
  refine ⟨hLGe, hGeU, M.mem_closure_of_mem' (mem_insert e _) (U.subset_ground he.1),
    fun G hLG hGU heG ↦ ?_⟩
  have hle : Ge ≤ G :=
    Flat.ofClosure_le_iff.mpr (inter_subset_left.trans (insert_subset heG hLG.le))
  have h1 : M.rk (L : Set α) < M.rk (G : Set α) := grade_strictMono (𝕆 := ℕ) hLG
  have h2 : M.rk (G : Set α) < M.rk (U : Set α) := grade_strictMono (𝕆 := ℕ) hGU
  exact (eq_of_le_of_not_lt hle fun hlt ↦ by
    have h3 : M.rk (Ge : Set α) < M.rk (G : Set α) := grade_strictMono (𝕆 := ℕ) hlt
    omega).symm

/-- Evaluation of any normalized top-degree functional `f` on `β_N * x_t` and `α_N * x_t`
for a chain `t` of length `d_N - 1` (`N.rank = d_N + 1`, `d_N ≥ 1`). -/
lemma eval_beta_and_alpha_mul_chain {N : Matroid α} [N.Finite] [N.Loopless] [DecidableEq N.Flat]
    {dN : ℕ} (hdN1 : 1 ≤ dN) (f : ChowRing ℝ N →ₗ[ℝ] ℝ)
    (hchain : ∀ s : Finset N.ProperFlat, IsChain (· ≤ ·) (s : Set N.ProperFlat) →
      s.card = dN → f (chowFlagMonomial ℝ N s) = 1)
    {t : Finset N.ProperFlat} (ht : IsChain (· ≤ ·) (t : Set N.ProperFlat))
    (hcard : t.card = dN - 1) {r₀ : ℕ} {L U : N.Flat}
    (hLr : N.rk (L : Set α) = r₀ - 1) (hUr : N.rk (U : Set α) = r₀ + 1)
    (hr1 : 1 ≤ r₀) (hLU : L < U)
    (hFL_ex : L ≠ ⊥ → ∃ FL ∈ t, FL.carrier = L ∧ chowUpperNeighbor t FL = U ∧
      N.rk (chowLowerNeighbor t FL : Set α) + 1 = N.rk (FL : Set α))
    (hFU_ex : U ≠ ⊤ → ∃ FU ∈ t, FU.carrier = U ∧ chowLowerNeighbor t FU = L ∧
      N.rk (FU : Set α) + 1 = N.rk (chowUpperNeighbor t FU : Set α))
    (hother : ∀ F ∈ t, F.carrier ≠ L → F.carrier ≠ U →
      N.rk (chowLowerNeighbor t F : Set α) + 1 = N.rk (F : Set α) ∧
      N.rk (F : Set α) + 1 = N.rk (chowUpperNeighbor t F : Set α))
    (hcomp_iff : ∀ G : N.ProperFlat, (G ∉ t ∧ ∀ H ∈ t, H ≤ G ∨ G ≤ H) ↔
      L < G.carrier ∧ G.carrier < U) :
    let gapN : ℕ := ({G : N.ProperFlat | L < G.carrier ∧ G.carrier < U} : Set N.ProperFlat).ncard
    f (bergmanBetaClass ℝ N * chowFlagMonomial ℝ N t) = (if U = ⊤ then 1 else 0) ∧
    f (bergmanAlphaClass ℝ N * chowFlagMonomial ℝ N t) =
      (if L = ⊥ then (gapN : ℝ) - 1 else 0) := by
  classical
  let _ := Fintype.ofFinite N.ProperFlat
  let gapSet := Finset.univ.filter fun G : N.ProperFlat ↦ L < G.carrier ∧ G.carrier < U
  have hgap_ncard : ({G : N.ProperFlat | L < G.carrier ∧ G.carrier < U} : Set N.ProperFlat).ncard =
      gapSet.card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext G; simp [gapSet]
  rw [hgap_ncard]
  have hgap_val : ∀ G : N.ProperFlat, L < G.carrier ∧ G.carrier < U →
      f (chowFlagMonomial ℝ N t * chowFlatClass ℝ N G) = 1 := fun G hG ↦ by
    have hGt := (hcomp_iff G).mpr hG
    have hins_ch : IsChain (· ≤ ·) ((insert G t : Finset N.ProperFlat) : Set N.ProperFlat) := by
      rw [Finset.coe_insert]; exact ht.insert fun H hH _ ↦ (hGt.2 H hH).symm
    rw [mul_comm, ← chowFlagMonomial_insert ℝ N hGt.1]
    exact hchain (insert G t) hins_ch
      (by rw [Finset.card_insert_of_notMem hGt.1, hcard]; omega)
  have hval : ∀ F : N.ProperFlat, f (chowFlagMonomial ℝ N t * chowFlatClass ℝ N F) =
      if L < F.carrier ∧ F.carrier < U then 1
      else if F.carrier = L then -((gapSet.card : ℝ) - 1)
      else if F.carrier = U then -1
      else 0 := by
    intro F
    by_cases hgap : L < F.carrier ∧ F.carrier < U
    · rw [ite_eq_left hgap]; exact hgap_val F hgap
    · rw [ite_eq_right hgap]
      by_cases hFt : F ∈ t
      · obtain ⟨a, ha⟩ := exists_of_ssubset
          (show (chowLowerNeighbor t F : Set α) ⊂ F from (chowLowerNeighbor_lt_of_isChain ht F).1)
        obtain ⟨b, hb⟩ := exists_of_ssubset
          (show (F : Set α) ⊂ chowUpperNeighbor t F from (lt_chowUpperNeighbor_of_isChain ht F).1)
        rw [chowFlagMonomial_mul_chowFlatClass_eq ℝ ht hFt ⟨ha.1, ha.2⟩ ⟨hb.1, hb.2⟩,
          map_sub, map_neg, map_sum, map_sum]
        by_cases hFL : F.carrier = L
        · rw [ite_eq_left hFL]
          obtain ⟨FL, _, hFLeq, hFLup, hFLlo⟩ := hFL_ex (hFL ▸ F.bot_lt.ne')
          have hFeq : F = FL := ProperFlat.carrier_injective (hFL.trans hFLeq.symm)
          subst hFeq
          have hlow_empty : (Finset.univ.filter fun G : N.ProperFlat ↦
              chowLowerNeighbor t F < G.carrier ∧ G < F ∧ a ∈ (G : Set α)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro G _ ⟨h1, h2, _⟩
            have h1' : N.rk (chowLowerNeighbor t F : Set α) < N.rk (G : Set α) :=
              grade_strictMono (𝕆 := ℕ) h1
            have := ProperFlat.rk_lt_rk_of_lt h2; omega
          rw [hlow_empty, Finset.sum_empty, neg_zero, zero_sub]
          have hbUL : b ∈ (U : Set α) \ (L : Set α) := by
            rw [← hFLup, ← hFL]; exact ⟨hb.1, hb.2⟩
          obtain ⟨hLGb, hGbU, hbGb, huniq⟩ := unique_between_of_mem hLU (by omega) hbUL
          let Gb : N.ProperFlat := ⟨Flat.ofClosure N (insert b (L : Set α)),
            bot_le.trans_lt hLGb, hGbU.trans_le le_top⟩
          have hGb_mem : Gb ∈ gapSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLGb, hGbU⟩
          have hup_eq : (Finset.univ.filter fun G : N.ProperFlat ↦
              F < G ∧ G.carrier < chowUpperNeighbor t F ∧ b ∉ (G : Set α)) =
              gapSet.erase Gb := by
            ext G
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, gapSet,
              hFLup, ← ProperFlat.carrier_lt_carrier, hFL]
            exact ⟨fun ⟨h1, h2, hbG⟩ ↦ ⟨fun hEq ↦ hbG (hEq ▸ hbGb), h1, h2⟩,
              fun ⟨hne, h1, h2⟩ ↦ ⟨h1, h2, fun hbG ↦
                hne (ProperFlat.carrier_injective (huniq G.carrier h1 h2 hbG))⟩⟩
          rw [hup_eq, Finset.sum_congr rfl fun G hG ↦
            hgap_val G (Finset.mem_filter.mp (Finset.mem_of_mem_erase hG)).2,
            Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hGb_mem,
            Nat.cast_sub (Finset.card_pos.mpr ⟨Gb, hGb_mem⟩), Nat.cast_one]
        · rw [ite_eq_right hFL]
          by_cases hFU : F.carrier = U
          · rw [ite_eq_left hFU]
            obtain ⟨FU, _, hFUeq, hFUlow, hFUhi⟩ := hFU_ex (hFU ▸ F.lt_top.ne)
            have hFeq : F = FU := ProperFlat.carrier_injective (hFU.trans hFUeq.symm)
            subst hFeq
            have hup_empty : (Finset.univ.filter fun G : N.ProperFlat ↦
                F < G ∧ G.carrier < chowUpperNeighbor t F ∧ b ∉ (G : Set α)) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro G _ ⟨h1, h2, _⟩
              have := ProperFlat.rk_lt_rk_of_lt h1
              have h2' : N.rk (G : Set α) < N.rk (chowUpperNeighbor t F : Set α) :=
                grade_strictMono (𝕆 := ℕ) h2
              omega
            rw [hup_empty, Finset.sum_empty, sub_zero]
            have haUL : a ∈ (U : Set α) \ (L : Set α) := by
              rw [← hFUlow, ← hFU]; exact ⟨ha.1, ha.2⟩
            obtain ⟨hLGa, hGaU, haGa, huniq⟩ := unique_between_of_mem hLU (by omega) haUL
            let Ga : N.ProperFlat := ⟨Flat.ofClosure N (insert a (L : Set α)),
              bot_le.trans_lt hLGa, hGaU.trans_le le_top⟩
            have hlow_eq : (Finset.univ.filter fun G : N.ProperFlat ↦
                chowLowerNeighbor t F < G.carrier ∧ G < F ∧ a ∈ (G : Set α)) = {Ga} := by
              ext G
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                hFUlow, ← ProperFlat.carrier_lt_carrier, hFU]
              exact ⟨fun ⟨h1, h2, haG⟩ ↦ ProperFlat.carrier_injective (huniq G.carrier h1 h2 haG),
                fun hEq ↦ hEq ▸ ⟨hLGa, hGaU, haGa⟩⟩
            rw [hlow_eq, Finset.sum_singleton, hgap_val Ga ⟨hLGa, hGaU⟩]
          · rw [ite_eq_right hFU]
            have ⟨hlo, hhi⟩ := hother F hFt hFL hFU
            have h1 : (Finset.univ.filter fun G : N.ProperFlat ↦
                chowLowerNeighbor t F < G.carrier ∧ G < F ∧ a ∈ (G : Set α)) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro G _ ⟨ha1, ha2, _⟩
              have ha1' : N.rk (chowLowerNeighbor t F : Set α) < N.rk (G : Set α) :=
                grade_strictMono (𝕆 := ℕ) ha1
              have := ProperFlat.rk_lt_rk_of_lt ha2; omega
            have h2 : (Finset.univ.filter fun G : N.ProperFlat ↦
                F < G ∧ G.carrier < chowUpperNeighbor t F ∧ b ∉ (G : Set α)) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro G _ ⟨hb1, hb2, _⟩
              have := ProperFlat.rk_lt_rk_of_lt hb1
              have hb2' : N.rk (G : Set α) < N.rk (chowUpperNeighbor t F : Set α) :=
                grade_strictMono (𝕆 := ℕ) hb2
              omega
            rw [h1, h2, Finset.sum_empty, neg_zero, sub_zero]
      · have hFL : F.carrier ≠ L := fun hEq ↦ by
          obtain ⟨FL, hFLs, hFLeq, _, _⟩ := hFL_ex (hEq ▸ F.bot_lt.ne')
          exact hFt (ProperFlat.carrier_injective (hEq.trans hFLeq.symm) ▸ hFLs)
        have hFU : F.carrier ≠ U := fun hEq ↦ by
          obtain ⟨FU, hFUs, hFUeq, _, _⟩ := hFU_ex (hEq ▸ F.lt_top.ne)
          exact hFt (ProperFlat.carrier_injective (hEq.trans hFUeq.symm) ▸ hFUs)
        rw [ite_eq_right hFL, ite_eq_right hFU]
        have hnotcomp : ¬ (∀ H ∈ t, H ≤ F ∨ F ≤ H) := fun hc ↦ hgap ((hcomp_iff F).mp ⟨hFt, hc⟩)
        push Not at hnotcomp
        obtain ⟨H, hHt, h1, h2⟩ := hnotcomp
        have hvan : chowFlagMonomial ℝ N t * chowFlatClass ℝ N F = 0 := by
          rw [chowFlagMonomial_def, ← Finset.insert_erase hHt,
            Finset.prod_insert (Finset.notMem_erase H t), mul_right_comm,
            chowFlatClass_mul_eq_zero_of_areIncomparableFlats ℝ ⟨h1, h2⟩, zero_mul]
        rw [hvan, map_zero]
  obtain ⟨e, heU, heL⟩ := exists_of_ssubset hLU
  have he : e ∈ N.E \ N.loops := mem_sdiff_loops_of_loopless (U.subset_ground heU)
  obtain ⟨hLGe, hGeU, heGe, huniq_e⟩ := unique_between_of_mem hLU (by omega) ⟨heU, heL⟩
  let Ge : N.ProperFlat := ⟨Flat.ofClosure N (insert e (L : Set α)),
    bot_le.trans_lt hLGe, hGeU.trans_le le_top⟩
  have hGe_mem : Ge ∈ gapSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLGe, hGeU⟩
  constructor
  · rw [← chowBetaClass_eq_bergmanBetaClass ℝ he, chowBetaClass_def, chowIncidenceForm_eq_sum,
      map_sum, Finset.sum_mul, map_sum]
    simp_rw [← chowFlatClass_def]
    have hterm : ∀ F : N.ProperFlat, e ∈ (F.carrier : Set α) →
        f (chowFlatClass ℝ N F * chowFlagMonomial ℝ N t) =
          (if F = Ge then (1 : ℝ) else 0) + (if F.carrier = U then -1 else 0) := fun F heF ↦ by
      rw [mul_comm, hval F]
      have hFneL : F.carrier ≠ L := fun hEq ↦ heL (hEq ▸ heF)
      by_cases hgap : L < F.carrier ∧ F.carrier < U
      · have hEq : F = Ge := ProperFlat.carrier_injective (huniq_e F.carrier hgap.1 hgap.2 heF)
        subst hEq
        simp [hgap, hgap.2.ne]
      · have hneGe : F ≠ Ge := fun hEq ↦ hgap (hEq ▸ ⟨hLGe, hGeU⟩)
        by_cases hFU : F.carrier = U <;> simp [hgap, hFneL, hFU, hneGe, hLU.ne']
    rw [Finset.sum_congr rfl fun F hF ↦ hterm F (Finset.mem_filter.mp hF).2,
      Finset.sum_add_distrib]
    have h1 : ∑ F : N.ProperFlat with e ∈ (F.carrier : Set α),
        (if F = Ge then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_ite_eq']
      exact ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ Ge, heGe⟩)
    have h2 : ∑ F : N.ProperFlat with e ∈ (F.carrier : Set α),
        (if F.carrier = U then (-1 : ℝ) else 0) = if U = ⊤ then 0 else -1 := by
      by_cases hUt : U = ⊤
      · rw [ite_eq_left hUt]; exact Finset.sum_eq_zero fun F _ ↦ ite_eq_right (hUt ▸ F.lt_top.ne)
      · rw [ite_eq_right hUt]; obtain ⟨FU, _, hFUeq, _, _⟩ := hFU_ex hUt
        rw [Finset.sum_eq_single FU]
        · simp [hFUeq]
        · intro F _ hne
          exact ite_eq_right fun hEq ↦ hne (ProperFlat.carrier_injective (hEq.trans hFUeq.symm))
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFUeq.symm ▸ heU⟩) hnot
    rw [h1, h2]; split_ifs <;> ring
  · rw [← chowAlphaClass_eq_bergmanAlphaClass ℝ he, chowAlphaClass_def, chowComplForm_eq_sum,
      map_sum, Finset.sum_mul, map_sum]
    simp_rw [← chowFlatClass_def]
    have hterm : ∀ F : N.ProperFlat, e ∉ (F.carrier : Set α) →
        f (chowFlatClass ℝ N F * chowFlagMonomial ℝ N t) =
          (if F ∈ gapSet.erase Ge then (1 : ℝ) else 0) +
            (if F.carrier = L then -((gapSet.card : ℝ) - 1) else 0) := fun F heF ↦ by
      rw [mul_comm, hval F]
      have hFneU : F.carrier ≠ U := fun hEq ↦ heF (hEq.symm ▸ heU)
      by_cases hgap : L < F.carrier ∧ F.carrier < U
      · have hneGe : F ≠ Ge := fun hEq ↦ heF (hEq ▸ heGe)
        have hmem : F ∈ gapSet.erase Ge := Finset.mem_erase.mpr
          ⟨hneGe, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgap⟩⟩
        simp [hgap, hmem, hgap.1.ne']
      · have hnot : F ∉ gapSet.erase Ge := fun hmem ↦
          hgap (Finset.mem_filter.mp (Finset.mem_of_mem_erase hmem)).2
        by_cases hFL : F.carrier = L <;> simp [hgap, hnot, hFL, hFneU]
    rw [Finset.sum_congr rfl fun F hF ↦ hterm F (Finset.mem_filter.mp hF).2,
      Finset.sum_add_distrib]
    have h1 : ∑ F : N.ProperFlat with e ∉ (F.carrier : Set α),
        (if F ∈ gapSet.erase Ge then (1 : ℝ) else 0) = (gapSet.card : ℝ) - 1 := by
      have hsub : gapSet.erase Ge ⊆ Finset.univ.filter (fun F : N.ProperFlat ↦
          e ∉ (F.carrier : Set α)) := by
        intro F hF; obtain ⟨hne, hFG⟩ := Finset.mem_erase.mp hF
        have hgap := (Finset.mem_filter.mp hFG).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heF ↦
          hne (ProperFlat.carrier_injective (huniq_e F.carrier hgap.1 hgap.2 heF))⟩
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
        Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hGe_mem,
        Nat.cast_sub (Finset.card_pos.mpr ⟨Ge, hGe_mem⟩), Nat.cast_one]
    have h2 : ∑ F : N.ProperFlat with e ∉ (F.carrier : Set α),
        (if F.carrier = L then -((gapSet.card : ℝ) - 1) else 0) =
        if L = ⊥ then 0 else -((gapSet.card : ℝ) - 1) := by
      by_cases hLb : L = ⊥
      · rw [ite_eq_left hLb]; exact Finset.sum_eq_zero fun F _ ↦ ite_eq_right (hLb ▸ F.bot_lt.ne')
      · rw [ite_eq_right hLb]; obtain ⟨FL, _, hFLeq, _, _⟩ := hFL_ex hLb
        rw [Finset.sum_eq_single FL]
        · simp [hFLeq]
        · intro F _ hne
          exact ite_eq_right fun hEq ↦ hne (ProperFlat.carrier_injective (hEq.trans hFLeq.symm))
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFLeq.symm ▸ heL⟩) hnot
    rw [h1, h2]; split_ifs <;> ring

end ChainCombinatorics
end Matroid

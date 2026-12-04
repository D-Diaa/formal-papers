module

public import PaperLib.Combinatorics.MatroidHodge.ConormalFan
public import PaperLib.Combinatorics.MatroidHodge.ConormalTutte

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith

/-!
# Star Dimension-Drop Vanishing on Conormal Subdivision Fans

Proves flat-chain intersection rank bounds, quotient-space dimension counting, and
circuit–cocircuit elimination of `Δ₁ = Δ₂ = 0`, establishing
`deg_S(x_w · γ^{S.dim - 1}) = 0` for every non-surviving ray `w` of a resolved conormal
subdivision fan `S`.

## Main declarations
- `Matroid.closureRay`, `Matroid.mem_closureRay_val`, `Matroid.coe_closureRay_val`.
- `Matroid.balancedDeg_rayClass_mul_conormalGamma_pow_eq_zero`.
-/

@[expose] public section

open BigOperators Finset

namespace Matroid

/-! ### 1. Quotient-Space Linear Dependence and Flat-Chain Rank Bounds -/

section FlatChainRank

variable {α : Type} [Finite α] [DecidableEq α]

/-- If vectors `f u : ι → ℝ` (`u ∈ τ`) map into a subspace `U` of `(ι → ℝ) / (ℝ · 1)` with
`finrank U < τ.card`, they satisfy a nontrivial affine-constant linear dependence on `τ`. -/
lemma exists_linDep_of_finrank_lt {V ι : Type} [Finite ι]
    (τ : Finset V) (f : V → ι → ℝ)
    (U : Submodule ℝ ((ι → ℝ) ⧸ Submodule.span ℝ {(fun _ : ι ↦ (1 : ℝ))}))
    (hmem : ∀ u ∈ τ, Submodule.mkQ (Submodule.span ℝ {(fun _ : ι ↦ (1 : ℝ))}) (f u) ∈ U)
    (hlt : Module.finrank ℝ U < τ.card) :
    ∃ (lam : V → ℝ) (C : ℝ), (∃ u ∈ τ, lam u ≠ 0) ∧ ∀ i : ι, ∑ u ∈ τ, lam u * f u i = C := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let S₁ : Submodule ℝ (ι → ℝ) := Submodule.span ℝ {(fun _ : ι ↦ (1 : ℝ))}
  let q := Submodule.mkQ S₁
  let L : (τ → ℝ) →ₗ[ℝ] U :=
    { toFun := fun c ↦ ∑ u : τ, c u • (⟨q (f u.1), hmem u.1 u.2⟩ : U)
      map_add' := fun c₁ c₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank ℝ (τ → ℝ) = τ.card := by
      rw [Module.finrank_pi, Fintype.card_coe]
    have hrng : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ U :=
      Submodule.finrank_le _
    omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hc_ex : ∃ u : τ, c u ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hc_ne (funext hall)
  obtain ⟨u₀, hu₀⟩ := hc_ex
  let lam : V → ℝ := fun u ↦ if h : u ∈ τ then c ⟨u, h⟩ else 0
  have hsum_q : q (∑ u ∈ τ, lam u • f u) = 0 := by
    have hL0 : (L c : (ι → ℝ) ⧸ S₁) = 0 := by
      have hc0 : L c = 0 := LinearMap.mem_ker.mp hc_mem
      rw [hc0]; rfl
    rw [map_sum]
    have hEq : (∑ u ∈ τ, q (lam u • f u)) = (L c : (ι → ℝ) ⧸ S₁) := by
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum,
        Submodule.coe_smul_of_tower]
      rw [← Finset.sum_coe_sort τ]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [lam, u.2, ↓reduceDIte, map_smul]
    rw [hEq, hL0]
  have hmem_span : (∑ u ∈ τ, lam u • f u) ∈ S₁ :=
    (Submodule.Quotient.mk_eq_zero S₁).mp hsum_q
  obtain ⟨C, hC⟩ := Submodule.mem_span_singleton.mp hmem_span
  refine ⟨lam, C, ⟨u₀.1, u₀.2, by simp [lam, u₀.2, hu₀]⟩, fun i ↦ ?_⟩
  have hi := congrFun hC i
  simp only [Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_apply] at hi
  exact hi.symm

omit [DecidableEq α] in
lemma rk_inter_lt_of_ssubset_isFlat {M : Matroid α} {F₁ F₂ S : Set α}
    (hF₁ : M.IsFlat F₁) (hS : S ⊆ M.E) (hsub : F₁ ∩ S ⊂ F₂ ∩ S) :
    M.rk (F₁ ∩ S) < M.rk (F₂ ∩ S) := by
  obtain ⟨b, hb₂, hb₁⟩ := Set.exists_of_ssubset hsub
  have hcl_sub : M.closure (F₁ ∩ S) ⊆ F₁ := by
    calc M.closure (F₁ ∩ S) ⊆ M.closure F₁ := M.closure_subset_closure Set.inter_subset_left
      _ = F₁ := hF₁.closure
  have hb_not_cl : b ∉ M.closure (F₁ ∩ S) := fun hmem ↦ hb₁ ⟨hcl_sub hmem, hb₂.2⟩
  have hcl_ssub : M.closure (F₁ ∩ S) ⊂ M.closure (F₂ ∩ S) :=
    Set.ssubset_iff_subset_ne.mpr
      ⟨M.closure_subset_closure hsub.subset, fun hEq ↦ hb_not_cl
        (hEq ▸ M.mem_closure_of_mem hb₂ (Set.inter_subset_right.trans hS))⟩
  rw [← M.rk_closure_eq (F₁ ∩ S), ← M.rk_closure_eq (F₂ ∩ S)]
  exact rk_lt_rk_of_isFlat_ssubset (M.isFlat_closure _) (M.closure_subset_ground _) hcl_ssub

omit [DecidableEq α] in
lemma rk_inter_lt_rk_of_ssubset_isFlat {M : Matroid α} {F S : Set α}
    (hF : M.IsFlat F) (hS : S ⊆ M.E) (hsub : F ∩ S ⊂ S) :
    M.rk (F ∩ S) < M.rk S := by
  obtain ⟨b, hbS, hbF⟩ := Set.exists_of_ssubset hsub
  have hcl_sub : M.closure (F ∩ S) ⊆ F := by
    calc M.closure (F ∩ S) ⊆ M.closure F := M.closure_subset_closure Set.inter_subset_left
      _ = F := hF.closure
  have hb_not_cl : b ∉ M.closure (F ∩ S) := fun hmem ↦ hbF ⟨hcl_sub hmem, hbS⟩
  have hcl_ssub : M.closure (F ∩ S) ⊂ M.closure S :=
    Set.ssubset_iff_subset_ne.mpr
      ⟨M.closure_subset_closure Set.inter_subset_right, fun hEq ↦ hb_not_cl
        (hEq ▸ M.mem_closure_of_mem hbS hS)⟩
  rw [← M.rk_closure_eq (F ∩ S), ← M.rk_closure_eq S]
  exact rk_lt_rk_of_isFlat_ssubset (M.isFlat_closure _) (M.closure_subset_ground _) hcl_ssub

omit [Finite α] [DecidableEq α] in
lemma exists_min_of_isFlatChain {M : Matroid α} {σ : Finset (BergmanRay M)}
    (hch : IsFlatChain σ) (hne : σ.Nonempty) :
    ∃ Fmin ∈ σ, ∀ F ∈ σ, Fmin.val ⊆ F.val := by
  obtain ⟨Fmin, hFmin, hmin⟩ := σ.exists_min_image (fun F : BergmanRay M ↦ F.val.card) hne
  refine ⟨Fmin, hFmin, fun F hF ↦ ?_⟩
  rcases hch Fmin hFmin F hF with hle | hge
  · exact hle
  · have hEq : F = Fmin := BergmanRay.ext (Finset.eq_of_subset_of_card_le hge (hmin F hF))
    subst hEq; exact Finset.Subset.rfl

omit [DecidableEq α] in
lemma isFlatChain_min_rk_eq_one {M : Matroid α} [M.Loopless] {σ : Finset (BergmanRay M)}
    (hch : IsFlatChain σ) (hcard : σ.card = M.rank - 1) {F : BergmanRay M} (hF : F ∈ σ)
    (hmin : ∀ F' ∈ σ, F.val ⊆ F'.val) :
    M.rk (F.val : Set α) = 1 := by
  classical
  have h1 : 1 ≤ M.rk (F.val : Set α) := F.rk_pos
  have hlt_rk : M.rk (F.val : Set α) < M.rank := F.rk_lt_rank
  have hinj : Set.InjOn (fun F' : BergmanRay M ↦ M.rk (F'.val : Set α)) (σ.erase F : Set _) := by
    intro A hA B hB hEq
    exact isFlatChain_eq_of_rk_eq hch (Finset.mem_of_mem_erase hA) (Finset.mem_of_mem_erase hB) hEq
  have hmaps : Set.MapsTo (fun F' : BergmanRay M ↦ M.rk (F'.val : Set α))
      (σ.erase F : Set _) (Finset.Ico (M.rk (F.val : Set α) + 1) M.rank : Set ℕ) := by
    intro F' hF'
    have hF'σ := Finset.mem_of_mem_erase hF'
    have hne : F' ≠ F := Finset.ne_of_mem_erase hF'
    have hss : (F.val : Set α) ⊂ (F'.val : Set α) :=
      Finset.coe_ssubset.mpr (Finset.ssubset_iff_subset_ne.mpr
        ⟨hmin F' hF'σ, fun hEq ↦ hne (BergmanRay.ext hEq.symm)⟩)
    have hlt := rk_lt_rk_of_isFlat_ssubset F.isFlat F'.subset_ground hss
    simp only [Finset.mem_coe, Finset.mem_Ico]
    exact ⟨by omega, F'.rk_lt_rank⟩
  have hle := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_erase_of_mem hF, hcard, Nat.card_Ico] at hle
  omega

/-- Sharp rank bound and full-flag closure recovery for the traces of a flat chain `σ` on a
subset `S ⊆ M.E` encoded by a `Finset α` `E_w`. -/
lemma flatChain_trace_bounds {M : Matroid α} [M.Loopless] (hr : 2 ≤ M.rank)
    {σ : Finset (BergmanRay M)} (hch : IsFlatChain σ)
    {E_w : Finset α} (hEw_sub : (E_w : Set α) ⊆ M.E) :
    let traces := (σ.image fun F ↦ E_w.filter fun x ↦ x ∈ F.val).filter
      fun A ↦ A.Nonempty ∧ A ≠ E_w
    traces.card ≤ M.rk (E_w : Set α) - 1 ∧
    (traces.card = M.rank - 1 →
      M.rk (E_w : Set α) = M.rank ∧
      σ.card = M.rank - 1 ∧
      ∀ F ∈ σ, ((F.val : Set α) ∩ (E_w : Set α)).Nonempty ∧
        M.closure ((F.val : Set α) ∩ (E_w : Set α)) = (F.val : Set α)) := by
  intro traces
  have htrace_eq : ∀ F : BergmanRay M,
      ((E_w.filter fun x ↦ x ∈ F.val : Finset α) : Set α) = (F.val : Set α) ∩ (E_w : Set α) := by
    intro F; ext x; simp [and_comm]
  have hmem_traces : ∀ A ∈ traces, ∃ F ∈ σ,
      (A : Set α) = (F.val : Set α) ∩ (E_w : Set α) ∧ A.Nonempty ∧ A ≠ E_w := by
    intro A hA
    obtain ⟨himg, hne, hneEw⟩ := Finset.mem_filter.mp hA
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp himg
    exact ⟨F, hF, htrace_eq F, hne, hneEw⟩
  have hinj : Set.InjOn (fun A : Finset α ↦ M.rk (A : Set α)) (traces : Set _) := by
    intro A hA B hB hEq
    dsimp only at hEq
    by_contra hne
    obtain ⟨FA, hFA, hA_eq, _, _⟩ := hmem_traces A hA
    obtain ⟨FB, hFB, hB_eq, _, _⟩ := hmem_traces B hB
    rcases hch FA hFA FB hFB with hsub | hsub
    · have hss : (FA.val : Set α) ∩ (E_w : Set α) ⊂ (FB.val : Set α) ∩ (E_w : Set α) :=
        Set.ssubset_iff_subset_ne.mpr
          ⟨Set.inter_subset_inter_left _ (Finset.coe_subset.mpr hsub),
            fun h ↦ hne (Finset.coe_injective (hA_eq.trans (h.trans hB_eq.symm)))⟩
      have hlt := rk_inter_lt_of_ssubset_isFlat FA.isFlat hEw_sub hss
      rw [← hA_eq, ← hB_eq] at hlt
      omega
    · have hss : (FB.val : Set α) ∩ (E_w : Set α) ⊂ (FA.val : Set α) ∩ (E_w : Set α) :=
        Set.ssubset_iff_subset_ne.mpr
          ⟨Set.inter_subset_inter_left _ (Finset.coe_subset.mpr hsub),
            fun h ↦ hne (Finset.coe_injective (hA_eq.trans (h.symm.trans hB_eq.symm)))⟩
      have hlt := rk_inter_lt_of_ssubset_isFlat FB.isFlat hEw_sub hss
      rw [← hA_eq, ← hB_eq] at hlt
      omega
  have hmaps : Set.MapsTo (fun A : Finset α ↦ M.rk (A : Set α))
      (traces : Set _) (Finset.Ico 1 (M.rk (E_w : Set α)) : Set ℕ) := by
    intro A hA
    obtain ⟨F, _, hA_eq, hne, hneEw⟩ := hmem_traces A hA
    have hA_sub : (A : Set α) ⊆ (E_w : Set α) := hA_eq ▸ Set.inter_subset_right
    have hpos : 1 ≤ M.rk (A : Set α) :=
      one_le_rk_of_nonempty (hA_sub.trans hEw_sub) (Finset.coe_nonempty.mpr hne)
    have hss : (F.val : Set α) ∩ (E_w : Set α) ⊂ (E_w : Set α) :=
      Set.ssubset_iff_subset_ne.mpr
        ⟨Set.inter_subset_right, fun h ↦ hneEw (Finset.coe_injective (hA_eq.trans h))⟩
    have hlt := rk_inter_lt_rk_of_ssubset_isFlat F.isFlat hEw_sub hss
    rw [← hA_eq] at hlt
    simp only [Finset.mem_coe, Finset.mem_Ico]
    exact ⟨hpos, hlt⟩
  have hcard_le : traces.card ≤ M.rk (E_w : Set α) - 1 := by
    simpa [Nat.card_Ico] using Finset.card_le_card_of_injOn _ hmaps hinj
  refine ⟨hcard_le, fun hfull ↦ ?_⟩
  have hrk_Ew : M.rk (E_w : Set α) = M.rank := by
    have hle := M.rk_le_rank (E_w : Set α)
    omega
  have hσ_card : σ.card = M.rank - 1 := by
    have h1 : traces.card ≤ (σ.image fun F ↦ E_w.filter fun x ↦ x ∈ F.val).card :=
      Finset.card_filter_le _ _
    have h2 : (σ.image fun F ↦ E_w.filter fun x ↦ x ∈ F.val).card ≤ σ.card :=
      Finset.card_image_le
    have h3 : σ.card ≤ M.rank - 1 := isFlatChain_card_le hch
    omega
  refine ⟨hrk_Ew, hσ_card, fun F hF ↦ ?_⟩
  have himg_eq : traces = σ.image (fun F' ↦ E_w.filter fun x ↦ x ∈ F'.val) := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    have hle : (σ.image fun F' ↦ E_w.filter fun x ↦ x ∈ F'.val).card ≤ σ.card :=
      Finset.card_image_le
    exact hle.trans (by rw [hσ_card, ← hfull])
  have htr_inj : Set.InjOn (fun F' : BergmanRay M ↦ E_w.filter fun x ↦ x ∈ F'.val) (σ : Set _) := by
    have hcard_img : (σ.image fun F' ↦ E_w.filter fun x ↦ x ∈ F'.val).card = σ.card := by
      rw [← himg_eq, hfull, hσ_card]
    exact Finset.injOn_of_card_image_eq hcard_img
  have hF_in_tr : (E_w.filter fun x ↦ x ∈ F.val) ∈ traces := by
    rw [himg_eq]; exact Finset.mem_image_of_mem _ hF
  have hF_ne : ((F.val : Set α) ∩ (E_w : Set α)).Nonempty := by
    rw [← htrace_eq F]
    exact Finset.coe_nonempty.mpr (Finset.mem_filter.mp hF_in_tr).2.1
  refine ⟨hF_ne, ?_⟩
  let S_lt := σ.filter fun F' ↦ F'.val ⊂ F.val
  let S_gt := σ.filter fun F' ↦ F.val ⊂ F'.val
  have hpart : S_lt.card + 1 + S_gt.card = σ.card := by
    have hdisj1 : Disjoint S_lt S_gt := by
      rw [Finset.disjoint_left]
      intro A hA hB
      have h1 : A.val ⊂ F.val := (Finset.mem_filter.mp hA).2
      have h2 : F.val ⊂ A.val := (Finset.mem_filter.mp hB).2
      exact (lt_trans h1 h2).ne rfl
    have hF_not : F ∉ S_lt ∪ S_gt := by
      simp [S_lt, S_gt]
    have hEq : insert F (S_lt ∪ S_gt) = σ := by
      ext A
      simp only [Finset.mem_insert, Finset.mem_union, S_lt, S_gt, Finset.mem_filter]
      constructor
      · rintro (rfl | ⟨hA, _⟩ | ⟨hA, _⟩) <;> assumption
      · intro hA
        by_cases hAF : A = F
        · exact Or.inl hAF
        · rcases hch A hA F hF with hsub | hsub
          · exact Or.inr (Or.inl ⟨hA, Finset.ssubset_iff_subset_ne.mpr
              ⟨hsub, fun h ↦ hAF (BergmanRay.ext h)⟩⟩)
          · exact Or.inr (Or.inr ⟨hA, Finset.ssubset_iff_subset_ne.mpr
              ⟨hsub, fun h ↦ hAF (BergmanRay.ext h.symm)⟩⟩)
    rw [← hEq, Finset.card_insert_of_notMem hF_not, Finset.card_union_of_disjoint hdisj1]
    omega
  have hSlt_le_rk : S_lt.card ≤ M.rk (F.val : Set α) - 1 := by
    have hinj' : Set.InjOn (fun F' : BergmanRay M ↦ M.rk (F'.val : Set α)) (S_lt : Set _) :=
      fun A hA B hB hEq ↦ isFlatChain_eq_of_rk_eq hch
        (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 hEq
    have hmaps' : Set.MapsTo (fun F' : BergmanRay M ↦ M.rk (F'.val : Set α))
        (S_lt : Set _) (Finset.Ico 1 (M.rk (F.val : Set α)) : Set ℕ) := by
      intro F' hF'
      simp only [Finset.mem_coe, Finset.mem_Ico]
      exact ⟨F'.rk_pos, rk_lt_rk_of_isFlat_ssubset F'.isFlat F.subset_ground
        (Finset.coe_ssubset.mpr (Finset.mem_filter.mp hF').2)⟩
    simpa [Nat.card_Ico] using Finset.card_le_card_of_injOn _ hmaps' hinj'
  have hSgt_le_rk : S_gt.card ≤ M.rank - 1 - M.rk (F.val : Set α) := by
    have hinj' : Set.InjOn (fun F' : BergmanRay M ↦ M.rk (F'.val : Set α)) (S_gt : Set _) :=
      fun A hA B hB hEq ↦ isFlatChain_eq_of_rk_eq hch
        (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 hEq
    have hmaps' : Set.MapsTo (fun F' : BergmanRay M ↦ M.rk (F'.val : Set α))
        (S_gt : Set _) (Finset.Ico (M.rk (F.val : Set α) + 1) M.rank : Set ℕ) := by
      intro F' hF'
      have hlt := rk_lt_rk_of_isFlat_ssubset F.isFlat F'.subset_ground
        (Finset.coe_ssubset.mpr (Finset.mem_filter.mp hF').2)
      simp only [Finset.mem_coe, Finset.mem_Ico]
      exact ⟨by omega, F'.rk_lt_rank⟩
    have h := Finset.card_le_card_of_injOn _ hmaps' hinj'
    rw [Nat.card_Ico] at h
    omega
  have hSlt_eq : S_lt.card = M.rk (F.val : Set α) - 1 := by
    have := F.rk_pos; have := F.rk_lt_rank; omega
  have hSlt_le_inter : S_lt.card ≤ M.rk ((F.val : Set α) ∩ (E_w : Set α)) - 1 := by
    have hinj' : Set.InjOn (fun F' : BergmanRay M ↦ M.rk ((F'.val : Set α) ∩ (E_w : Set α)))
        (S_lt : Set _) := by
      intro A hA B hB hEq
      have hAσ := (Finset.mem_filter.mp hA).1
      have hBσ := (Finset.mem_filter.mp hB).1
      have hA_tr : (E_w.filter fun x ↦ x ∈ A.val) ∈ traces := by
        rw [himg_eq]; exact Finset.mem_image_of_mem _ hAσ
      have hB_tr : (E_w.filter fun x ↦ x ∈ B.val) ∈ traces := by
        rw [himg_eq]; exact Finset.mem_image_of_mem _ hBσ
      have hEq' : M.rk ((E_w.filter fun x ↦ x ∈ A.val : Finset α) : Set α) =
          M.rk ((E_w.filter fun x ↦ x ∈ B.val : Finset α) : Set α) := by
        rw [htrace_eq A, htrace_eq B]; exact hEq
      exact htr_inj hAσ hBσ (hinj hA_tr hB_tr hEq')
    have hmaps' : Set.MapsTo (fun F' : BergmanRay M ↦ M.rk ((F'.val : Set α) ∩ (E_w : Set α)))
        (S_lt : Set _) (Finset.Ico 1 (M.rk ((F.val : Set α) ∩ (E_w : Set α))) : Set ℕ) := by
      intro F' hF'
      have hF'σ := (Finset.mem_filter.mp hF').1
      have hF'ss := (Finset.mem_filter.mp hF').2
      have hF'_tr : (E_w.filter fun x ↦ x ∈ F'.val) ∈ traces := by
        rw [himg_eq]; exact Finset.mem_image_of_mem _ hF'σ
      have hF'_ne : ((F'.val : Set α) ∩ (E_w : Set α)).Nonempty := by
        rw [← htrace_eq F']
        exact Finset.coe_nonempty.mpr (Finset.mem_filter.mp hF'_tr).2.1
      have hpos : 1 ≤ M.rk ((F'.val : Set α) ∩ (E_w : Set α)) :=
        one_le_rk_of_nonempty (Set.inter_subset_right.trans hEw_sub) hF'_ne
      have hss_inter : (F'.val : Set α) ∩ (E_w : Set α) ⊂ (F.val : Set α) ∩ (E_w : Set α) := by
        refine Set.ssubset_iff_subset_ne.mpr
          ⟨Set.inter_subset_inter_left _ (Finset.coe_subset.mpr hF'ss.subset), fun hEq ↦ ?_⟩
        have hEqFin : E_w.filter (fun x ↦ x ∈ F'.val) = E_w.filter (fun x ↦ x ∈ F.val) :=
          Finset.coe_injective (by rw [htrace_eq F', htrace_eq F, hEq])
        exact hF'ss.ne (congrArg BergmanRay.val (htr_inj hF'σ hF hEqFin))
      simp only [Finset.mem_coe, Finset.mem_Ico]
      exact ⟨hpos, rk_inter_lt_of_ssubset_isFlat F'.isFlat hEw_sub hss_inter⟩
    simpa [Nat.card_Ico] using Finset.card_le_card_of_injOn _ hmaps' hinj'
  have hrk_eq : M.rk (M.closure ((F.val : Set α) ∩ (E_w : Set α))) = M.rk (F.val : Set α) := by
    rw [M.rk_closure_eq]
    have hle := M.rk_mono (Set.inter_subset_left (s := (F.val : Set α)) (t := (E_w : Set α)))
    have hposF : 1 ≤ M.rk (F.val : Set α) := F.rk_pos
    have hposI : 1 ≤ M.rk ((F.val : Set α) ∩ (E_w : Set α)) :=
      one_le_rk_of_nonempty (Set.inter_subset_right.trans hEw_sub) hF_ne
    omega
  have hcl_sub : M.closure ((F.val : Set α) ∩ (E_w : Set α)) ⊆ (F.val : Set α) := by
    calc M.closure ((F.val : Set α) ∩ (E_w : Set α))
        ⊆ M.closure (F.val : Set α) := M.closure_subset_closure Set.inter_subset_left
      _ = (F.val : Set α) := F.isFlat.closure
  exact eq_of_isFlat_subset_of_rk_eq (M.isFlat_closure _) F.isFlat hcl_sub hrk_eq

omit [Finite α] in
/-- Constancy of a positive linear combination of flat-chain indicators on `E_w` forces every flat
in the support to meet `E_w` trivially (either empty or all of `E_w`). -/
lemma flatChain_const_sum_trivial {M : Matroid α} {σ : Finset (BergmanRay M)}
    (hch : IsFlatChain σ) (c : BergmanRay M → ℕ) {E_w : Finset α}
    (hconst : ∀ x ∈ E_w, ∀ y ∈ E_w,
      (∑ F ∈ σ, c F * (if x ∈ F.val then 1 else 0)) =
      (∑ F ∈ σ, c F * (if y ∈ F.val then 1 else 0)))
    {F₀ : BergmanRay M} (hF₀ : F₀ ∈ σ) (hc₀ : c F₀ ≠ 0) :
    (E_w.filter fun x ↦ x ∈ F₀.val) = ∅ ∨ (E_w.filter fun x ↦ x ∈ F₀.val) = E_w := by
  by_contra h
  push Not at h
  obtain ⟨x, hx⟩ := h.1
  obtain ⟨hxEw, hxF₀⟩ := Finset.mem_filter.mp hx
  have hex_y : ∃ y ∈ E_w, y ∉ F₀.val := by
    by_contra hall
    push Not at hall
    apply h.2
    ext z
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact hall z
  obtain ⟨y, hyEw, hyF₀⟩ := hex_y
  have hlt : (∑ F ∈ σ, c F * (if y ∈ F.val then 1 else 0)) <
      (∑ F ∈ σ, c F * (if x ∈ F.val then 1 else 0)) := by
    refine Finset.sum_lt_sum (fun F hF ↦ ?_) ⟨F₀, hF₀, ?_⟩
    · rcases hch F hF F₀ hF₀ with hsub | hsub
      · have hyF : y ∉ F.val := fun hy ↦ hyF₀ (hsub hy)
        simp [hyF]
      · have hxF : x ∈ F.val := hsub hxF₀
        simp only [hxF, ↓reduceIte, mul_one]
        split_ifs <;> omega
    · simp only [hyF₀, ↓reduceIte, mul_zero, hxF₀, mul_one]
      omega
  have heq := hconst y hyEw x hxEw
  omega

private lemma finrank_span_image_le {M : Type*} [AddCommGroup M] [Module ℝ M]
    {ι : Type*} (s : Finset ι) (g : ι → M) :
    Module.finrank ℝ (Submodule.span ℝ (g '' (s : Set ι))) ≤ s.card := by
  classical
  let L : (s → ℝ) →ₗ[ℝ] M :=
    { toFun := fun c ↦ ∑ x : s, c x • g x.1
      map_add' := fun c₁ c₂ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hle : Submodule.span ℝ (g '' (s : Set ι)) ≤ LinearMap.range L := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨Pi.single ⟨x, hx⟩ (1 : ℝ), ?_⟩
    simp [L, Pi.single_apply]
  calc Module.finrank ℝ (Submodule.span ℝ (g '' (s : Set ι)))
      ≤ Module.finrank ℝ (LinearMap.range L) := Submodule.finrank_mono hle
    _ ≤ Module.finrank ℝ (s → ℝ) := LinearMap.finrank_range_le L
    _ = s.card := by rw [Module.finrank_pi, Fintype.card_coe]

end FlatChainRank

/-! ### 2. Surviving-Ray Classification and Star Vanishing on Conormal Fans -/

section StarVanishing

variable {α : Type} [Finite α] [DecidableEq α]

omit [DecidableEq α] in
/-- The rank-`1` flat ray `M.closure {e}` in `BergmanRay M` (when `M` is loopless of rank `≥ 2`). -/
noncomputable def closureRay (M : Matroid α) [M.Loopless] (hr : 2 ≤ M.rank)
    {e : α} (he : e ∈ M.E) : BergmanRay M :=
  ⟨(M.ground_finite.subset (M.closure_subset_ground {e})).toFinset,
    by simp [M.isFlat_closure {e}],
    ⟨e, (Set.Finite.mem_toFinset _).mpr (M.mem_closure_self e he)⟩,
    by
      rw [Set.Finite.coe_toFinset]
      refine Set.ssubset_iff_subset_ne.mpr ⟨M.closure_subset_ground {e}, fun hEq ↦ ?_⟩
      have hnl : M.IsNonloop e := (M.isNonloop_iff e).mpr ⟨M.not_isLoop e, he⟩
      have h1 : M.rk (M.closure {e}) = 1 := by
        rw [M.rk_closure_eq, hnl.indep.rk_eq_ncard, Set.ncard_singleton]
      rw [hEq, M.rk_ground] at h1
      omega⟩

omit [DecidableEq α] in
@[simp] lemma mem_closureRay_val (M : Matroid α) [M.Loopless] (hr : 2 ≤ M.rank)
    {e x : α} (he : e ∈ M.E) :
    x ∈ (closureRay M hr he).val ↔ x ∈ M.closure {e} := by
  simp [closureRay]

omit [DecidableEq α] in
lemma coe_closureRay_val (M : Matroid α) [M.Loopless] (hr : 2 ≤ M.rank)
    {e : α} (he : e ∈ M.E) :
    ((closureRay M hr he).val : Set α) = M.closure {e} := by
  ext x; simp [closureRay]

private lemma circuit_cocircuit_contradiction
    {N M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {E E_w : Finset α} (hE : (E : Set α) = N.E)
    (hEw_subE : (E_w : Set α) ⊆ (E : Set α))
    {m : ℕ} (hE₁ : (E : Set α) ⊆ M₁.E) (hE₂ : (E : Set α) ⊆ M₂.E)
    (hM₁_rk : M₁.rank = N.rank - m)
    (hM₁_rest : M₁ ↾ (E : Set α) = N.truncateTo (N.rank - m))
    (hM₂_rest : M₂ ↾ (E : Set α) = N✶)
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    (e : E) (w : V) (m_wNat : ℕ)
    (hEw_def : ∀ x ∈ E_w, subdivZ seq w x = m_wNat)
    (hlt_e : m_wNat < subdivZ seq w e.1)
    (he_not_Ew : e.1 ∉ (E_w : Set α))
    {σ₁ : Finset (BergmanRay M₁)} {σ₂ : Finset (BergmanRay M₂)}
    (hch₁ : IsFlatChain σ₁) (hch₂ : IsFlatChain σ₂)
    (hX_sum : ∀ x : α, subdivX seq w x =
      ∑ F ∈ σ₁, seq.rayCoeff w (Sum.inl F) * (if x ∈ F.val then 1 else 0))
    (hY_sum : ∀ x : α, subdivY seq w x =
      ∑ G ∈ σ₂, seq.rayCoeff w (Sum.inr G) * (if x ∈ G.val then 1 else 0))
    (hrec₁ : ∀ F ∈ σ₁,
      ((F.val : Set α) ∩ (E_w : Set α)).Nonempty ∧
      M₁.closure ((F.val : Set α) ∩ (E_w : Set α)) = (F.val : Set α))
    (hrec₂ : ∀ G ∈ σ₂,
      ((G.val : Set α) ∩ (E_w : Set α)).Nonempty ∧
      M₂.closure ((G.val : Set α) ∩ (E_w : Set α)) = (G.val : Set α)) :
    False := by
  let a : ℕ := subdivX seq w e.1
  let b : ℕ := subdivY seq w e.1
  have hab : m_wNat < a + b := by simpa [a, b, subdivZ_eq_add] using hlt_e
  let S₁e := σ₁.filter fun F ↦ seq.rayCoeff w (Sum.inl F) ≠ 0 ∧ e.1 ∈ F.val
  let S₂e := σ₂.filter fun G ↦ seq.rayCoeff w (Sum.inr G) ≠ 0 ∧ e.1 ∈ G.val
  have hS₁e_of_pos : 0 < a → S₁e.Nonempty := by
    intro hpos
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have ha0 : a = 0 := by
      change subdivX seq w e.1 = 0
      rw [hX_sum]
      refine Finset.sum_eq_zero fun F hF ↦ ?_
      by_cases h1 : seq.rayCoeff w (Sum.inl F) = 0
      · rw [h1, zero_mul]
      · by_cases h2 : e.1 ∈ F.val
        · have hmem : F ∈ S₁e := Finset.mem_filter.mpr ⟨hF, h1, h2⟩
          rw [hemp] at hmem
          exact absurd hmem (Finset.notMem_empty F)
        · simp [h2]
    omega
  have hS₂e_of_pos : 0 < b → S₂e.Nonempty := by
    intro hpos
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hb0 : b = 0 := by
      change subdivY seq w e.1 = 0
      rw [hY_sum]
      refine Finset.sum_eq_zero fun G hG ↦ ?_
      by_cases h1 : seq.rayCoeff w (Sum.inr G) = 0
      · rw [h1, zero_mul]
      · by_cases h2 : e.1 ∈ G.val
        · have hmem : G ∈ S₂e := Finset.mem_filter.mpr ⟨hG, h1, h2⟩
          rw [hemp] at hmem
          exact absurd hmem (Finset.notMem_empty G)
        · simp [h2]
    omega
  have ha_pos : 0 < a := by
    by_contra ha0
    have hS₂e_ne : S₂e.Nonempty := hS₂e_of_pos (by omega)
    have hch₂e : IsFlatChain S₂e := fun A hA B hB ↦
      hch₂ A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1
    obtain ⟨Gmin, hGmin, hGmin_le⟩ := exists_min_of_isFlatChain hch₂e hS₂e_ne
    obtain ⟨x, hxG, hxEw⟩ := (hrec₂ Gmin (Finset.mem_filter.mp hGmin).1).1
    have hle_y : b ≤ subdivY seq w x := by
      change subdivY seq w e.1 ≤ subdivY seq w x
      rw [hY_sum, hY_sum]
      refine Finset.sum_le_sum fun G hG ↦ ?_
      by_cases h1 : seq.rayCoeff w (Sum.inr G) = 0
      · simp [h1]
      · by_cases h2 : e.1 ∈ G.val
        · have hxG' : x ∈ G.val := hGmin_le G (Finset.mem_filter.mpr ⟨hG, h1, h2⟩) hxG
          simp [h2, hxG']
        · simp [h2]
    have hxZ : subdivZ seq w x = m_wNat := hEw_def x hxEw
    rw [subdivZ_eq_add] at hxZ
    omega
  have hb_pos : 0 < b := by
    by_contra hb0
    have hS₁e_ne : S₁e.Nonempty := hS₁e_of_pos (by omega)
    have hch₁e : IsFlatChain S₁e := fun A hA B hB ↦
      hch₁ A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1
    obtain ⟨Fmin, hFmin, hFmin_le⟩ := exists_min_of_isFlatChain hch₁e hS₁e_ne
    obtain ⟨x, hxF, hxEw⟩ := (hrec₁ Fmin (Finset.mem_filter.mp hFmin).1).1
    have hle_x : a ≤ subdivX seq w x := by
      change subdivX seq w e.1 ≤ subdivX seq w x
      rw [hX_sum, hX_sum]
      refine Finset.sum_le_sum fun F hF ↦ ?_
      by_cases h1 : seq.rayCoeff w (Sum.inl F) = 0
      · simp [h1]
      · by_cases h2 : e.1 ∈ F.val
        · have hxF' : x ∈ F.val := hFmin_le F (Finset.mem_filter.mpr ⟨hF, h1, h2⟩) hxF
          simp [h2, hxF']
        · simp [h2]
    have hxZ : subdivZ seq w x = m_wNat := hEw_def x hxEw
    rw [subdivZ_eq_add] at hxZ
    omega
  obtain ⟨Fmin, hFmin, hFmin_le⟩ := exists_min_of_isFlatChain
    (fun A hA B hB ↦ hch₁ A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
    (hS₁e_of_pos ha_pos)
  obtain ⟨Gmin, hGmin, hGmin_le⟩ := exists_min_of_isFlatChain
    (fun A hA B hB ↦ hch₂ A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
    (hS₂e_of_pos hb_pos)
  let A₁ : Set α := {x | x ∈ (E_w : Set α) ∧ a ≤ subdivX seq w x}
  let A₂ : Set α := {x | x ∈ (E_w : Set α) ∧ b ≤ subdivY seq w x}
  have hFmin_sub : (Fmin.val : Set α) ∩ (E_w : Set α) ⊆ A₁ := by
    rintro x ⟨hxF, hxEw⟩
    refine ⟨hxEw, ?_⟩
    change subdivX seq w e.1 ≤ subdivX seq w x
    rw [hX_sum, hX_sum]
    refine Finset.sum_le_sum fun F hF ↦ ?_
    by_cases h1 : seq.rayCoeff w (Sum.inl F) = 0
    · simp [h1]
    · by_cases h2 : e.1 ∈ F.val
      · have hxF' : x ∈ F.val := hFmin_le F (Finset.mem_filter.mpr ⟨hF, h1, h2⟩) hxF
        simp [h2, hxF']
      · simp [h2]
  have hGmin_sub : (Gmin.val : Set α) ∩ (E_w : Set α) ⊆ A₂ := by
    rintro x ⟨hxG, hxEw⟩
    refine ⟨hxEw, ?_⟩
    change subdivY seq w e.1 ≤ subdivY seq w x
    rw [hY_sum, hY_sum]
    refine Finset.sum_le_sum fun G hG ↦ ?_
    by_cases h1 : seq.rayCoeff w (Sum.inr G) = 0
    · simp [h1]
    · by_cases h2 : e.1 ∈ G.val
      · have hxG' : x ∈ G.val := hGmin_le G (Finset.mem_filter.mpr ⟨hG, h1, h2⟩) hxG
        simp [h2, hxG']
      · simp [h2]
  have he_cl₁ : e.1 ∈ N.closure A₁ := by
    let T₁ := (Fmin.val : Set α) ∩ (E_w : Set α)
    have hT₁_subE : T₁ ⊆ (E : Set α) := Set.inter_subset_right.trans hEw_subE
    have hins_subE : insert e.1 T₁ ⊆ (E : Set α) := Set.insert_subset e.2 hT₁_subE
    have hcl_eq := (hrec₁ Fmin (Finset.mem_filter.mp hFmin).1).2
    have he_M₁ : e.1 ∈ M₁.closure T₁ := by
      rw [hcl_eq]; exact (Finset.mem_filter.mp hFmin).2.2
    have hrk_eq₁ : M₁.rk (insert e.1 T₁) = M₁.rk T₁ :=
      (M₁.mem_closure_iff_rk_insert_eq (M₁.isRkFinite_set T₁) (hE₁ e.2)).mp he_M₁
    have hrk_lt : M₁.rk T₁ < N.rank - m := by
      rw [← M₁.rk_closure_eq T₁, hcl_eq, ← hM₁_rk]; exact Fmin.rk_lt_rank
    have htr₁_eq : M₁.rk T₁ = min (N.rk T₁) (N.rank - m) := by
      have h := congrArg (fun M : Matroid α ↦ M.rk T₁) hM₁_rest
      simpa [restrict_rk_eq M₁ hT₁_subE, truncateTo_rk] using h
    have htr₁_ins : M₁.rk (insert e.1 T₁) = min (N.rk (insert e.1 T₁)) (N.rank - m) := by
      have h := congrArg (fun M : Matroid α ↦ M.rk (insert e.1 T₁)) hM₁_rest
      simpa [restrict_rk_eq M₁ hins_subE, truncateTo_rk] using h
    have hrkN_eq : N.rk (insert e.1 T₁) = N.rk T₁ := by omega
    have he_clT₁ : e.1 ∈ N.closure T₁ :=
      (N.mem_closure_iff_rk_insert_eq (N.isRkFinite_set T₁) (hE ▸ e.2)).mpr hrkN_eq
    exact N.closure_subset_closure hFmin_sub he_clT₁
  have he_cl₂ : e.1 ∈ N✶.closure A₂ := by
    let T₂ := (Gmin.val : Set α) ∩ (E_w : Set α)
    have hT₂_subE : T₂ ⊆ (E : Set α) := Set.inter_subset_right.trans hEw_subE
    have hins_subE : insert e.1 T₂ ⊆ (E : Set α) := Set.insert_subset e.2 hT₂_subE
    have hcl_eq := (hrec₂ Gmin (Finset.mem_filter.mp hGmin).1).2
    have he_M₂ : e.1 ∈ M₂.closure T₂ := by
      rw [hcl_eq]; exact (Finset.mem_filter.mp hGmin).2.2
    have hrk_eq₂ : M₂.rk (insert e.1 T₂) = M₂.rk T₂ :=
      (M₂.mem_closure_iff_rk_insert_eq (M₂.isRkFinite_set T₂) (hE₂ e.2)).mp he_M₂
    have htr₂_eq : M₂.rk T₂ = N✶.rk T₂ := by
      have h := congrArg (fun M : Matroid α ↦ M.rk T₂) hM₂_rest
      simpa [restrict_rk_eq M₂ hT₂_subE] using h
    have htr₂_ins : M₂.rk (insert e.1 T₂) = N✶.rk (insert e.1 T₂) := by
      have h := congrArg (fun M : Matroid α ↦ M.rk (insert e.1 T₂)) hM₂_rest
      simpa [restrict_rk_eq M₂ hins_subE] using h
    have hrkN₂_eq : N✶.rk (insert e.1 T₂) = N✶.rk T₂ := by omega
    have he_clT₂ : e.1 ∈ N✶.closure T₂ :=
      (N✶.mem_closure_iff_rk_insert_eq (N✶.isRkFinite_set T₂) (by simp [← hE])).mpr hrkN₂_eq
    exact N✶.closure_subset_closure hGmin_sub he_clT₂
  have he_not_A₁ : e.1 ∉ A₁ := fun h ↦ he_not_Ew h.1
  have he_not_A₂ : e.1 ∉ A₂ := fun h ↦ he_not_Ew h.1
  have hdisj : Disjoint A₁ A₂ := by
    rw [Set.disjoint_left]
    rintro x ⟨hxEw, hx1⟩ ⟨_, hx2⟩
    have hxZ : subdivZ seq w x = m_wNat := hEw_def x hxEw
    rw [subdivZ_eq_add] at hxZ
    omega
  obtain ⟨C, hC_sub, hC, heC⟩ := N.exists_isCircuit_of_mem_closure he_cl₁ he_not_A₁
  obtain ⟨K, hK_sub, hK, heK⟩ := N✶.exists_isCircuit_of_mem_closure he_cl₂ he_not_A₂
  have hinter : C ∩ K = {e.1} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxC, hxK⟩
      rcases hC_sub hxC with rfl | hx1
      · rfl
      · rcases hK_sub hxK with rfl | hx2
        · rfl
        · exact absurd hx2 (Set.disjoint_left.mp hdisj hx1)
    · rintro rfl; exact ⟨heC, heK⟩
  exact hC.inter_isCocircuit_ne_singleton hK hinter

private lemma left_origRay_survives
    {N M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {E : Finset α} (hE : (E : Set α) = N.E)
    {m : ℕ} (hE₁ : (E : Set α) ⊆ M₁.E)
    (hM₁_rest : M₁ ↾ (E : Set α) = N.truncateTo (N.rank - m))
    (hM₂_rk : M₂.rank = N✶.rank)
    (hM₂_rest : M₂ ↾ (E : Set α) = N✶)
    (hr₁ : 2 ≤ M₁.rank) (hM₁_rk : M₁.rank = N.rank - m)
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    (e : E) (w : V) (m_wNat : ℕ) (hlt_e : m_wNat < subdivZ seq w e.1)
    {σ₁ : Finset (BergmanRay M₁)} {σ₂ : Finset (BergmanRay M₂)}
    (hch₁ : IsFlatChain σ₁)
    (hsupp_w : ∀ v₀ : BergmanRay M₁ ⊕ BergmanRay M₂, seq.rayCoeff w v₀ ≠ 0 →
      v₀ ∈ σ₁.map SimplicialFan.inlEmb ∨ v₀ ∈ σ₂.map SimplicialFan.inrEmb)
    (hI₁_card : ((σ₁.image fun F ↦ (E.filter fun x ↦ subdivZ seq w x = m_wNat).filter
      fun x ↦ x ∈ F.val).filter fun A ↦ A.Nonempty ∧
      A ≠ E.filter fun x ↦ subdivZ seq w x = m_wNat).card = M₁.rank - 2)
    (hI₁_sub_sdiff : ((σ₁.image fun F ↦ (E.filter fun x ↦ subdivZ seq w x = m_wNat).filter
      fun x ↦ x ∈ F.val).filter fun A ↦ A.Nonempty ∧
      A ≠ E.filter fun x ↦ subdivZ seq w x = m_wNat) ⊆
      (σ₁ \ (σ₁.filter fun F ↦ seq.rayCoeff w (Sum.inl F) ≠ 0)).image
        (fun F ↦ (E.filter fun x ↦ subdivZ seq w x = m_wNat).filter fun x ↦ x ∈ F.val))
    (hs1 : (σ₁.filter fun F ↦ seq.rayCoeff w (Sum.inl F) ≠ 0).card = 1)
    (hs2 : (σ₂.filter fun G ↦ seq.rayCoeff w (Sum.inr G) ≠ 0).card = 0)
    (hEw_rk₂ : M₂.rk ((E.filter fun x ↦ subdivZ seq w x = m_wNat : Finset α) : Set α) =
      M₂.rank) :
    w = seq.origRay (Sum.inl (closureRay M₁ hr₁ (hE₁ e.2))) ∧
    M₁.closure {e.1} ∩ (E : Set α) = {e.1} := by
  let E_w := E.filter fun x ↦ subdivZ seq w x = m_wNat
  let supp₁ := σ₁.filter fun F ↦ seq.rayCoeff w (Sum.inl F) ≠ 0
  let supp₂ := σ₂.filter fun G ↦ seq.rayCoeff w (Sum.inr G) ≠ 0
  let I₁ := (σ₁.image fun F ↦ E_w.filter fun x ↦ x ∈ F.val).filter fun A ↦ A.Nonempty ∧ A ≠ E_w
  have hs1' : supp₁.card = 1 := hs1
  have hs2' : supp₂.card = 0 := hs2
  obtain ⟨F, hF_eq⟩ := Finset.card_eq_one.mp hs1'
  have hFσ₁ : F ∈ σ₁ := (Finset.mem_filter.mp (hF_eq ▸ Finset.mem_singleton_self F)).1
  have hw_orig : w = seq.origRay (Sum.inl F) := by
    refine seq.eq_origRay_of_unique_support fun u hu ↦ ?_
    rcases hsupp_w u hu with hL | hR
    · obtain ⟨F', hF'σ, rfl⟩ := Finset.mem_map.mp hL
      have hF' : F' ∈ supp₁ := Finset.mem_filter.mpr ⟨hF'σ, hu⟩
      rw [hF_eq, Finset.mem_singleton] at hF'
      exact congrArg Sum.inl hF'
    · obtain ⟨G', hG'σ, rfl⟩ := Finset.mem_map.mp hR
      have hG' : G' ∈ supp₂ := Finset.mem_filter.mpr ⟨hG'σ, hu⟩
      rw [Finset.card_eq_zero.mp hs2'] at hG'
      exact absurd hG' (Finset.notMem_empty G')
  have hZ_F : ∀ x : α, subdivZ seq w x = if x ∈ F.val then 1 else 0 := fun x ↦ by
    rw [subdivZ_eq_add, subdivX_eq_sum_left, subdivY_eq_sum_right, hw_orig]
    simp only [seq.rayCoeff_origRay, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single F]
    · simp
    · intro F' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ F) h
  have hm0 : m_wNat = 0 ∧ e.1 ∈ F.val := by
    have heZ := hZ_F e.1
    split_ifs at heZ with heF
    · exact ⟨by omega, heF⟩
    · omega
  have hEw_eq : (E_w : Set α) = (E : Set α) \ (F.val : Set α) := by
    ext x
    simp only [E_w, Finset.mem_coe, Finset.mem_filter, Set.mem_sdiff, hZ_F, hm0.1]
    split_ifs with hxF <;> simp [hxF]
  have hsub_sdiff : I₁ ⊆ (σ₁ \ supp₁).image (fun F' ↦ E_w.filter fun x ↦ x ∈ F'.val) :=
    hI₁_sub_sdiff
  have hσ₁_card : σ₁.card = M₁.rank - 1 := by
    have h1 : I₁.card ≤ (σ₁ \ supp₁).card :=
      (Finset.card_le_card hsub_sdiff).trans Finset.card_image_le
    have h2 : (σ₁ \ supp₁).card = σ₁.card - supp₁.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have h3 : σ₁.card ≤ M₁.rank - 1 := isFlatChain_card_le hch₁
    have h4 : supp₁.card ≤ σ₁.card := Finset.card_filter_le _ _
    have hI₁' : I₁.card = M₁.rank - 2 := hI₁_card
    omega
  have hI₁_eq_img : I₁ = (σ₁ \ supp₁).image (fun F' ↦ E_w.filter fun x ↦ x ∈ F'.val) := by
    apply Finset.eq_of_subset_of_card_le hsub_sdiff
    have h1 : ((σ₁ \ supp₁).image fun F' ↦ E_w.filter fun x ↦ x ∈ F'.val).card ≤
        (σ₁ \ supp₁).card := Finset.card_image_le
    have h2 : (σ₁ \ supp₁).card = σ₁.card - supp₁.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have hI₁' : I₁.card = M₁.rank - 2 := hI₁_card
    omega
  have hF_min : ∀ F' ∈ σ₁, F.val ⊆ F'.val := by
    intro F' hF'
    rcases hch₁ F hFσ₁ F' hF' with hsub | hsub
    · exact hsub
    · by_cases hEq : F' = F
      · subst hEq; exact Finset.Subset.rfl
      · have hF'sdiff : F' ∈ σ₁ \ supp₁ := Finset.mem_sdiff.mpr
          ⟨hF', by rw [hF_eq, Finset.mem_singleton]; exact hEq⟩
        have hF'tr : (E_w.filter fun x ↦ x ∈ F'.val) ∈ I₁ := by
          rw [hI₁_eq_img]; exact Finset.mem_image_of_mem _ hF'sdiff
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hF'tr).2.1
        obtain ⟨hxEw, hxF'⟩ := Finset.mem_filter.mp hx
        have hx_not_F : x ∉ (F.val : Set α) := by
          have hx' : x ∈ (E_w : Set α) := hxEw
          rw [hEw_eq] at hx'
          exact hx'.2
        exact absurd (hsub hxF') hx_not_F
  have hrkF : M₁.rk (F.val : Set α) = 1 := isFlatChain_min_rk_eq_one hch₁ hσ₁_card hFσ₁ hF_min
  have hF_eq_cl : F = closureRay M₁ hr₁ (hE₁ e.2) := by
    apply BergmanRay.ext
    apply Finset.coe_injective
    rw [coe_closureRay_val]
    have hnl : M₁.IsNonloop e.1 := (M₁.isNonloop_iff e.1).mpr ⟨M₁.not_isLoop e.1, hE₁ e.2⟩
    have hsub_cl : M₁.closure {e.1} ⊆ (F.val : Set α) := by
      calc M₁.closure {e.1} ⊆ M₁.closure (F.val : Set α) :=
            M₁.closure_subset_closure (Set.singleton_subset_iff.mpr hm0.2)
        _ = (F.val : Set α) := F.isFlat.closure
    exact (eq_of_isFlat_subset_of_rk_eq (M₁.isFlat_closure _) F.isFlat hsub_cl
      (by rw [M₁.rk_closure_eq, hnl.indep.rk_eq_ncard, Set.ncard_singleton, hrkF])).symm
  subst hF_eq_cl
  refine ⟨hw_orig, ?_⟩
  let F_E : Set α := M₁.closure {e.1} ∩ (E : Set α)
  have hFE_subN : F_E ⊆ N.E := Set.inter_subset_right.trans (hE.le)
  have hEw_subE : (E_w : Set α) ⊆ (E : Set α) := Finset.coe_subset.mpr (Finset.filter_subset _ _)
  have hEw_N : (E_w : Set α) = N.E \ F_E := by
    rw [hEw_eq, coe_closureRay_val, hE]
    ext x; simp only [F_E, hE, Set.mem_sdiff, Set.mem_inter_iff]; tauto
  have hrk_Nstar : N✶.rk (N.E \ F_E) = N✶.rank := by
    have h := congrArg (fun M : Matroid α ↦ M.rk (E_w : Set α)) hM₂_rest
    rw [restrict_rk_eq M₂ hEw_subE, hEw_rk₂, hM₂_rk, hEw_N] at h
    exact h.symm
  have hnull_FE : N.nullity F_E = 0 := by
    have h := N.dual_corank_eq_nullity_compl (X := N.E \ F_E) Set.sdiff_subset
    rw [Set.sdiff_sdiff_cancel_left hFE_subN, corank_def, hrk_Nstar, Nat.sub_self] at h
    exact h.symm
  have hind_FE : N.Indep F_E :=
    (N.nullity_eq_zero_iff_indep hFE_subN (N.ground_finite.subset hFE_subN)).mp hnull_FE
  have hrk_M₁_FE : M₁.rk F_E ≤ 1 := by
    have hnl : M₁.IsNonloop e.1 := (M₁.isNonloop_iff e.1).mpr ⟨M₁.not_isLoop e.1, hE₁ e.2⟩
    calc M₁.rk F_E ≤ M₁.rk (M₁.closure {e.1}) := M₁.rk_mono Set.inter_subset_left
      _ = 1 := by rw [M₁.rk_closure_eq, hnl.indep.rk_eq_ncard, Set.ncard_singleton]
  have hrk_N_FE : N.rk F_E ≤ 1 := by
    have h := congrArg (fun M : Matroid α ↦ M.rk F_E) hM₁_rest
    rw [restrict_rk_eq M₁ Set.inter_subset_right, truncateTo_rk] at h
    have hle1 : min (N.rk F_E) (N.rank - m) ≤ 1 := h ▸ hrk_M₁_FE
    omega
  have hcard_FE : F_E.ncard ≤ 1 := by rw [← hind_FE.rk_eq_ncard]; exact hrk_N_FE
  have he_FE : e.1 ∈ F_E := ⟨M₁.mem_closure_self e.1 (hE₁ e.2), e.2⟩
  have h1 : ({e.1} : Set α).ncard = 1 := Set.ncard_singleton e.1
  exact (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr he_FE)
    (by omega) (N.ground_finite.subset hFE_subN)).symm

private lemma right_origRay_survives
    {N M₁ M₂ : Matroid α} [N✶.Loopless] [M₁.Loopless] [M₂.Loopless]
    {E : Finset α} (hE : (E : Set α) = N.E)
    {m : ℕ} (hE₂ : (E : Set α) ⊆ M₂.E)
    (hM₁_rk : M₁.rank = N.rank - m)
    (hM₁_rest : M₁ ↾ (E : Set α) = N.truncateTo (N.rank - m))
    (hM₂_rest : M₂ ↾ (E : Set α) = N✶)
    (hr₂ : 2 ≤ M₂.rank)
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    (e : E) (w : V) (m_wNat : ℕ) (hlt_e : m_wNat < subdivZ seq w e.1)
    {σ₁ : Finset (BergmanRay M₁)} {σ₂ : Finset (BergmanRay M₂)}
    (hch₂ : IsFlatChain σ₂)
    (hsupp_w : ∀ v₀ : BergmanRay M₁ ⊕ BergmanRay M₂, seq.rayCoeff w v₀ ≠ 0 →
      v₀ ∈ σ₁.map SimplicialFan.inlEmb ∨ v₀ ∈ σ₂.map SimplicialFan.inrEmb)
    (hI₂_card : ((σ₂.image fun G ↦ (E.filter fun x ↦ subdivZ seq w x = m_wNat).filter
      fun x ↦ x ∈ G.val).filter fun B ↦ B.Nonempty ∧
      B ≠ E.filter fun x ↦ subdivZ seq w x = m_wNat).card = M₂.rank - 2)
    (hI₂_sub_sdiff : ((σ₂.image fun G ↦ (E.filter fun x ↦ subdivZ seq w x = m_wNat).filter
      fun x ↦ x ∈ G.val).filter fun B ↦ B.Nonempty ∧
      B ≠ E.filter fun x ↦ subdivZ seq w x = m_wNat) ⊆
      (σ₂ \ (σ₂.filter fun G ↦ seq.rayCoeff w (Sum.inr G) ≠ 0)).image
        (fun G ↦ (E.filter fun x ↦ subdivZ seq w x = m_wNat).filter fun x ↦ x ∈ G.val))
    (hs1 : (σ₁.filter fun F ↦ seq.rayCoeff w (Sum.inl F) ≠ 0).card = 0)
    (hs2 : (σ₂.filter fun G ↦ seq.rayCoeff w (Sum.inr G) ≠ 0).card = 1)
    (hEw_rk₁ : M₁.rk ((E.filter fun x ↦ subdivZ seq w x = m_wNat : Finset α) : Set α) =
      M₁.rank) :
    w = seq.origRay (Sum.inr (closureRay M₂ hr₂ (hE₂ e.2))) ∧
    (N✶.closure {e.1}).ncard - 1 ≤ m := by
  let E_w := E.filter fun x ↦ subdivZ seq w x = m_wNat
  let supp₁ := σ₁.filter fun F ↦ seq.rayCoeff w (Sum.inl F) ≠ 0
  let supp₂ := σ₂.filter fun G ↦ seq.rayCoeff w (Sum.inr G) ≠ 0
  let I₂ := (σ₂.image fun G ↦ E_w.filter fun x ↦ x ∈ G.val).filter fun B ↦ B.Nonempty ∧ B ≠ E_w
  have hs1' : supp₁.card = 0 := hs1
  have hs2' : supp₂.card = 1 := hs2
  obtain ⟨G, hG_eq⟩ := Finset.card_eq_one.mp hs2'
  have hGσ₂ : G ∈ σ₂ := (Finset.mem_filter.mp (hG_eq ▸ Finset.mem_singleton_self G)).1
  have hw_orig : w = seq.origRay (Sum.inr G) := by
    refine seq.eq_origRay_of_unique_support fun u hu ↦ ?_
    rcases hsupp_w u hu with hL | hR
    · obtain ⟨F', hF'σ, rfl⟩ := Finset.mem_map.mp hL
      have hF' : F' ∈ supp₁ := Finset.mem_filter.mpr ⟨hF'σ, hu⟩
      rw [Finset.card_eq_zero.mp hs1'] at hF'
      exact absurd hF' (Finset.notMem_empty F')
    · obtain ⟨G', hG'σ, rfl⟩ := Finset.mem_map.mp hR
      have hG' : G' ∈ supp₂ := Finset.mem_filter.mpr ⟨hG'σ, hu⟩
      rw [hG_eq, Finset.mem_singleton] at hG'
      exact congrArg Sum.inr hG'
  have hZ_G : ∀ x : α, subdivZ seq w x = if x ∈ G.val then 1 else 0 := fun x ↦ by
    rw [subdivZ_eq_add, subdivX_eq_sum_left, subdivY_eq_sum_right, hw_orig]
    simp only [seq.rayCoeff_origRay, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single G]
    · simp
    · intro G' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ G) h
  have hm0 : m_wNat = 0 ∧ e.1 ∈ G.val := by
    have heZ := hZ_G e.1
    split_ifs at heZ with heG
    · exact ⟨by omega, heG⟩
    · omega
  have hEw_eq : (E_w : Set α) = (E : Set α) \ (G.val : Set α) := by
    ext x
    simp only [E_w, Finset.mem_coe, Finset.mem_filter, Set.mem_sdiff, hZ_G, hm0.1]
    split_ifs with hxG <;> simp [hxG]
  have hsub_sdiff : I₂ ⊆ (σ₂ \ supp₂).image (fun G' ↦ E_w.filter fun x ↦ x ∈ G'.val) :=
    hI₂_sub_sdiff
  have hσ₂_card : σ₂.card = M₂.rank - 1 := by
    have h1 : I₂.card ≤ (σ₂ \ supp₂).card :=
      (Finset.card_le_card hsub_sdiff).trans Finset.card_image_le
    have h2 : (σ₂ \ supp₂).card = σ₂.card - supp₂.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have h3 : σ₂.card ≤ M₂.rank - 1 := isFlatChain_card_le hch₂
    have h4 : supp₂.card ≤ σ₂.card := Finset.card_filter_le _ _
    have hI₂' : I₂.card = M₂.rank - 2 := hI₂_card
    omega
  have hI₂_eq_img : I₂ = (σ₂ \ supp₂).image (fun G' ↦ E_w.filter fun x ↦ x ∈ G'.val) := by
    apply Finset.eq_of_subset_of_card_le hsub_sdiff
    have h1 : ((σ₂ \ supp₂).image fun G' ↦ E_w.filter fun x ↦ x ∈ G'.val).card ≤
        (σ₂ \ supp₂).card := Finset.card_image_le
    have h2 : (σ₂ \ supp₂).card = σ₂.card - supp₂.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have hI₂' : I₂.card = M₂.rank - 2 := hI₂_card
    omega
  have hG_min : ∀ G' ∈ σ₂, G.val ⊆ G'.val := by
    intro G' hG'
    rcases hch₂ G hGσ₂ G' hG' with hsub | hsub
    · exact hsub
    · by_cases hEq : G' = G
      · subst hEq; exact Finset.Subset.rfl
      · have hG'sdiff : G' ∈ σ₂ \ supp₂ := Finset.mem_sdiff.mpr
          ⟨hG', by rw [hG_eq, Finset.mem_singleton]; exact hEq⟩
        have hG'tr : (E_w.filter fun x ↦ x ∈ G'.val) ∈ I₂ := by
          rw [hI₂_eq_img]; exact Finset.mem_image_of_mem _ hG'sdiff
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hG'tr).2.1
        obtain ⟨hxEw, hxG'⟩ := Finset.mem_filter.mp hx
        have hx_not_G : x ∉ (G.val : Set α) := by
          have hx' : x ∈ (E_w : Set α) := hxEw
          rw [hEw_eq] at hx'
          exact hx'.2
        exact absurd (hsub hxG') hx_not_G
  have hrkG : M₂.rk (G.val : Set α) = 1 := isFlatChain_min_rk_eq_one hch₂ hσ₂_card hGσ₂ hG_min
  have hG_eq_cl : G = closureRay M₂ hr₂ (hE₂ e.2) := by
    apply BergmanRay.ext
    apply Finset.coe_injective
    rw [coe_closureRay_val]
    have hnl : M₂.IsNonloop e.1 := (M₂.isNonloop_iff e.1).mpr ⟨M₂.not_isLoop e.1, hE₂ e.2⟩
    have hsub_cl : M₂.closure {e.1} ⊆ (G.val : Set α) := by
      calc M₂.closure {e.1} ⊆ M₂.closure (G.val : Set α) :=
            M₂.closure_subset_closure (Set.singleton_subset_iff.mpr hm0.2)
        _ = (G.val : Set α) := G.isFlat.closure
    exact (eq_of_isFlat_subset_of_rk_eq (M₂.isFlat_closure _) G.isFlat hsub_cl
      (by rw [M₂.rk_closure_eq, hnl.indep.rk_eq_ncard, Set.ncard_singleton, hrkG])).symm
  subst hG_eq_cl
  refine ⟨hw_orig, ?_⟩
  let G_E : Set α := N✶.closure {e.1}
  have hEw_subE : (E_w : Set α) ⊆ (E : Set α) := Finset.coe_subset.mpr (Finset.filter_subset _ _)
  have hGE_eq : M₂.closure {e.1} ∩ (E : Set α) = G_E := by
    ext x
    simp only [Set.mem_inter_iff, G_E]
    constructor
    · rintro ⟨hxM₂, hxE⟩
      have hrk2 : M₂.rk (insert x ({e.1} : Set α)) = M₂.rk ({e.1} : Set α) :=
        (M₂.mem_closure_iff_rk_insert_eq (M₂.isRkFinite_set _) (hE₂ hxE)).mp hxM₂
      have h1 := congrArg (fun M : Matroid α ↦ M.rk (insert x ({e.1} : Set α))) hM₂_rest
      have h2 := congrArg (fun M : Matroid α ↦ M.rk ({e.1} : Set α)) hM₂_rest
      rw [restrict_rk_eq M₂ (Set.insert_subset hxE (Set.singleton_subset_iff.mpr e.2))] at h1
      rw [restrict_rk_eq M₂ (Set.singleton_subset_iff.mpr e.2)] at h2
      exact (N✶.mem_closure_iff_rk_insert_eq (N✶.isRkFinite_set _)
        (by simp [← hE, hxE])).mpr (by omega)
    · intro hxN
      have hxE : x ∈ (E : Set α) := by
        have := N✶.closure_subset_ground {e.1} hxN
        simpa [← hE] using this
      refine ⟨?_, hxE⟩
      have hrkN : N✶.rk (insert x ({e.1} : Set α)) = N✶.rk ({e.1} : Set α) :=
        (N✶.mem_closure_iff_rk_insert_eq (N✶.isRkFinite_set _)
          (by simp [← hE, hxE])).mp hxN
      have h1 := congrArg (fun M : Matroid α ↦ M.rk (insert x ({e.1} : Set α))) hM₂_rest
      have h2 := congrArg (fun M : Matroid α ↦ M.rk ({e.1} : Set α)) hM₂_rest
      rw [restrict_rk_eq M₂ (Set.insert_subset hxE (Set.singleton_subset_iff.mpr e.2))] at h1
      rw [restrict_rk_eq M₂ (Set.singleton_subset_iff.mpr e.2)] at h2
      exact (M₂.mem_closure_iff_rk_insert_eq (M₂.isRkFinite_set _) (hE₂ hxE)).mpr (by omega)
  have hEw_N : (E_w : Set α) = N.E \ G_E := by
    rw [hEw_eq, coe_closureRay_val, ← hGE_eq, hE]
    ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
  have hN_rk_ge : N.rank - m ≤ N.rk (N.E \ G_E) := by
    have h := congrArg (fun M : Matroid α ↦ M.rk (E_w : Set α)) hM₁_rest
    rw [restrict_rk_eq M₁ hEw_subE, hEw_rk₁, hM₁_rk, hEw_N, truncateTo_rk] at h
    omega
  have hwhit := N.dual_rk_add_rank (X := G_E) (by simpa [G_E] using N✶.closure_subset_ground _)
  have hrk_GE : N✶.rk G_E = 1 := by
    have hnl : N✶.IsNonloop e.1 := (N✶.isNonloop_iff e.1).mpr
      ⟨N✶.not_isLoop e.1, by simp [← hE]⟩
    rw [N✶.rk_closure_eq, hnl.indep.rk_eq_ncard, Set.ncard_singleton]
  have hGE_ge1 : 1 ≤ G_E.ncard := by
    have heGE : e.1 ∈ G_E := N✶.mem_closure_self e.1 (by simp [← hE])
    have hfin : G_E.Finite := N.ground_finite.subset (N✶.closure_subset_ground _)
    exact (Set.ncard_pos hfin).mpr ⟨e.1, heGE⟩
  change G_E.ncard - 1 ≤ m
  omega

private lemma nat_case_split {r₁ r₂ i₁ i₂ s₁ s₂ : ℕ}
    (hr₁ : 2 ≤ r₁) (hr₂ : 2 ≤ r₂) (hi₁ : i₁ ≤ r₁ - 1) (hi₂ : i₂ ≤ r₂ - 1)
    (hsum : (r₁ - 1 - i₁) + (r₂ - 1 - i₂) ≤ 1) (hne : ¬(i₁ = r₁ - 1 ∧ i₂ = r₂ - 1))
    (hs₁ : s₁ ≤ r₁ - 1 - i₁) (hs₂ : s₂ ≤ r₂ - 1 - i₂) (hpos : 1 ≤ s₁ + s₂) :
    (s₁ = 1 ∧ s₂ = 0 ∧ i₁ = r₁ - 2 ∧ i₂ = r₂ - 1) ∨
    (s₁ = 0 ∧ s₂ = 1 ∧ i₁ = r₁ - 1 ∧ i₂ = r₂ - 2) := by omega

private lemma nat_finrank_lt {r₁ r₂ i₁ i₂ u₁ u₂ sup inf t : ℕ}
    (hr₁ : 2 ≤ r₁) (hr₂ : 2 ≤ r₂) (hi₁ : i₁ ≤ r₁ - 1) (hi₂ : i₂ ≤ r₂ - 1)
    (hu₁ : u₁ ≤ i₁) (hu₂ : u₂ ≤ i₂) (hsi : sup + inf = u₁ + u₂)
    (ht : t = (r₁ - 1) + (r₂ - 1) - 1)
    (hge : 2 ≤ (r₁ - 1 - i₁) + (r₂ - 1 - i₂) + inf) : sup < t := by omega

private lemma nat_inf_zero_and_sum_le {r₁ r₂ i₁ i₂ inf : ℕ}
    (hi₁ : i₁ ≤ r₁ - 1) (hi₂ : i₂ ≤ r₂ - 1) (hne : ¬(i₁ = r₁ - 1 ∧ i₂ = r₂ - 1))
    (hlt : ¬(2 ≤ (r₁ - 1 - i₁) + (r₂ - 1 - i₂) + inf)) :
    inf = 0 ∧ (r₁ - 1 - i₁) + (r₂ - 1 - i₂) ≤ 1 := by omega

private lemma star_cone_defect_contradiction
    {N M₁ M₂ : Matroid α} [N✶.Loopless] [M₁.Loopless] [M₂.Loopless]
    {E : Finset α} (hE : (E : Set α) = N.E)
    {m : ℕ}
    (hE₁ : (E : Set α) ⊆ M₁.E) (hE₂ : (E : Set α) ⊆ M₂.E)
    (hM₁_rk : M₁.rank = N.rank - m)
    (hM₁_rest : M₁ ↾ (E : Set α) = N.truncateTo (N.rank - m))
    (hM₂_rk : M₂.rank = N✶.rank)
    (hM₂_rest : M₂ ↾ (E : Set α) = N✶)
    (hr₁ : 2 ≤ M₁.rank) (hr₂ : 2 ≤ M₂.rank)
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    (e : E) (w : V) (m_wNat : ℕ) (hlt_e : m_wNat < subdivZ seq w e.1)
    (E_w : Finset α) (hEw_def : E_w = E.filter fun x ↦ subdivZ seq w x = m_wNat)
    {σ₁ : Finset (BergmanRay M₁)} {σ₂ : Finset (BergmanRay M₂)}
    (hch₁ : IsFlatChain σ₁) (hch₂ : IsFlatChain σ₂)
    (I₁ I₂ : Finset (Finset α))
    (hI₁_def : I₁ = (σ₁.image fun F ↦ E_w.filter fun x ↦ x ∈ F.val).filter
      fun A ↦ A.Nonempty ∧ A ≠ E_w)
    (hI₂_def : I₂ = (σ₂.image fun G ↦ E_w.filter fun x ↦ x ∈ G.val).filter
      fun B ↦ B.Nonempty ∧ B ≠ E_w)
    (hsupp_w : ∀ v₀ : BergmanRay M₁ ⊕ BergmanRay M₂, seq.rayCoeff w v₀ ≠ 0 →
      v₀ ∈ σ₁.map SimplicialFan.inlEmb ∨ v₀ ∈ σ₂.map SimplicialFan.inrEmb)
    (hX_sum : ∀ x : α, subdivX seq w x =
      ∑ F ∈ σ₁, seq.rayCoeff w (Sum.inl F) * (if x ∈ F.val then 1 else 0))
    (hY_sum : ∀ x : α, subdivY seq w x =
      ∑ G ∈ σ₂, seq.rayCoeff w (Sum.inr G) * (if x ∈ G.val then 1 else 0))
    (hX_const : ∀ x ∈ E_w, ∀ y ∈ E_w, subdivX seq w x = subdivX seq w y)
    (hY_const : ∀ x ∈ E_w, ∀ y ∈ E_w, subdivY seq w x = subdivY seq w y)
    (hI₁_le : I₁.card ≤ M₁.rank - 1) (hI₂_le : I₂.card ≤ M₂.rank - 1)
    (hsum_le1 : ((M₁.rank - 1) - I₁.card) + ((M₂.rank - 1) - I₂.card) ≤ 1)
    (hnot_both : ¬(I₁.card = M₁.rank - 1 ∧ I₂.card = M₂.rank - 1))
    (hEw_rk₁_of : I₁.card = M₁.rank - 1 → M₁.rk (E_w : Set α) = M₁.rank)
    (hEw_rk₂_of : I₂.card = M₂.rank - 1 → M₂.rk (E_w : Set α) = M₂.rank)
    (hvan :
      (w ≠ seq.origRay (Sum.inl (closureRay M₁ hr₁ (hE₁ e.2))) ∧
       w ≠ seq.origRay (Sum.inr (closureRay M₂ hr₂ (hE₂ e.2)))) ∨
      (w = seq.origRay (Sum.inl (closureRay M₁ hr₁ (hE₁ e.2))) ∧
       M₁.closure {e.1} ∩ (E : Set α) ≠ {e.1}) ∨
      (w = seq.origRay (Sum.inr (closureRay M₂ hr₂ (hE₂ e.2))) ∧
       m < (N✶.closure {e.1}).ncard - 1)) : False := by
  let supp₁ := σ₁.filter fun F ↦ seq.rayCoeff w (Sum.inl F) ≠ 0
  let supp₂ := σ₂.filter fun G ↦ seq.rayCoeff w (Sum.inr G) ≠ 0
  have hsupp₁_triv : ∀ F ∈ supp₁,
      (E_w.filter fun x ↦ x ∈ F.val) = ∅ ∨ (E_w.filter fun x ↦ x ∈ F.val) = E_w := by
    intro F hF
    have hF' := Finset.mem_filter.mp hF
    refine flatChain_const_sum_trivial hch₁ (fun F' ↦ seq.rayCoeff w (Sum.inl F')) ?_ hF'.1 hF'.2
    intro x hx y hy
    rw [← hX_sum x, ← hX_sum y]
    exact hX_const x hx y hy
  have hsupp₂_triv : ∀ G ∈ supp₂,
      (E_w.filter fun x ↦ x ∈ G.val) = ∅ ∨ (E_w.filter fun x ↦ x ∈ G.val) = E_w := by
    intro G hG
    have hG' := Finset.mem_filter.mp hG
    refine flatChain_const_sum_trivial hch₂ (fun G' ↦ seq.rayCoeff w (Sum.inr G')) ?_ hG'.1 hG'.2
    intro x hx y hy
    rw [← hY_sum x, ← hY_sum y]
    exact hY_const x hx y hy
  have hI₁_sub_sdiff : I₁ ⊆ (σ₁ \ supp₁).image (fun F ↦ E_w.filter fun x ↦ x ∈ F.val) := by
    intro A hA
    rw [hI₁_def] at hA
    obtain ⟨himg, hne, hneEw⟩ := Finset.mem_filter.mp hA
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp himg
    refine Finset.mem_image.mpr ⟨F, Finset.mem_sdiff.mpr ⟨hF, fun hFsupp ↦ ?_⟩, rfl⟩
    rcases hsupp₁_triv F hFsupp with h0 | hall
    · exact hne.ne_empty h0
    · exact hneEw hall
  have hI₂_sub_sdiff : I₂ ⊆ (σ₂ \ supp₂).image (fun G ↦ E_w.filter fun x ↦ x ∈ G.val) := by
    intro B hB
    rw [hI₂_def] at hB
    obtain ⟨himg, hne, hneEw⟩ := Finset.mem_filter.mp hB
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp himg
    refine Finset.mem_image.mpr ⟨G, Finset.mem_sdiff.mpr ⟨hG, fun hGsupp ↦ ?_⟩, rfl⟩
    rcases hsupp₂_triv G hGsupp with h0 | hall
    · exact hne.ne_empty h0
    · exact hneEw hall
  have hsupp₁_le : supp₁.card ≤ (M₁.rank - 1) - I₁.card := by
    have h1 : I₁.card ≤ (σ₁ \ supp₁).card :=
      (Finset.card_le_card hI₁_sub_sdiff).trans Finset.card_image_le
    have h2 : (σ₁ \ supp₁).card = σ₁.card - supp₁.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have h3 : σ₁.card ≤ M₁.rank - 1 := isFlatChain_card_le hch₁
    have h4 : supp₁.card ≤ σ₁.card := Finset.card_filter_le _ _
    omega
  have hsupp₂_le : supp₂.card ≤ (M₂.rank - 1) - I₂.card := by
    have h1 : I₂.card ≤ (σ₂ \ supp₂).card :=
      (Finset.card_le_card hI₂_sub_sdiff).trans Finset.card_image_le
    have h2 : (σ₂ \ supp₂).card = σ₂.card - supp₂.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have h3 : σ₂.card ≤ M₂.rank - 1 := isFlatChain_card_le hch₂
    have h4 : supp₂.card ≤ σ₂.card := Finset.card_filter_le _ _
    omega
  have hsupp_pos : 1 ≤ supp₁.card + supp₂.card := by
    obtain ⟨v₀, hv₀⟩ := seq.exists_rayCoeff_pos w
    rcases hsupp_w v₀ (Nat.ne_of_gt hv₀) with hL | hR
    · obtain ⟨F, hFσ, hEq⟩ := Finset.mem_map.mp hL
      have hrc : seq.rayCoeff w (Sum.inl F) ≠ 0 := by
        rw [show Sum.inl F = v₀ from hEq]; exact Nat.ne_of_gt hv₀
      have hpos1 : 0 < supp₁.card := Finset.card_pos.mpr ⟨F, Finset.mem_filter.mpr ⟨hFσ, hrc⟩⟩
      exact Nat.le_add_right_of_le hpos1
    · obtain ⟨G, hGσ, hEq⟩ := Finset.mem_map.mp hR
      have hrc : seq.rayCoeff w (Sum.inr G) ≠ 0 := by
        rw [show Sum.inr G = v₀ from hEq]; exact Nat.ne_of_gt hv₀
      have hpos2 : 0 < supp₂.card := Finset.card_pos.mpr ⟨G, Finset.mem_filter.mpr ⟨hGσ, hrc⟩⟩
      exact Nat.le_add_left_of_le hpos2
  rcases nat_case_split hr₁ hr₂ hI₁_le hI₂_le hsum_le1 hnot_both hsupp₁_le hsupp₂_le hsupp_pos with
    ⟨hs1, hs2, hI₁_eq2, hI₂_eq1⟩ | ⟨hs1, hs2, hI₁_eq1, hI₂_eq2⟩
  · have hEw_rk₂ : M₂.rk (E_w : Set α) = M₂.rank := hEw_rk₂_of hI₂_eq1
    subst hEw_def; subst hI₁_def
    obtain ⟨hw_orig, hFE_eq⟩ := left_origRay_survives hE hE₁ hM₁_rest hM₂_rk hM₂_rest hr₁
      hM₁_rk seq e w m_wNat hlt_e hch₁ hsupp_w hI₁_eq2 hI₁_sub_sdiff hs1 hs2 hEw_rk₂
    rcases hvan with ⟨hne1, _⟩ | ⟨_, hne_fe⟩ | ⟨heq2, _⟩
    · exact hne1 hw_orig
    · exact hne_fe hFE_eq
    · have hsum_eq := seq.origRay_injective (hw_orig.symm.trans heq2)
      cases hsum_eq
  · have hEw_rk₁ : M₁.rk (E_w : Set α) = M₁.rank := hEw_rk₁_of hI₁_eq1
    subst hEw_def; subst hI₂_def
    obtain ⟨hw_orig, hm_ge⟩ := right_origRay_survives hE hE₂ hM₁_rk hM₁_rest hM₂_rest hr₂
      seq e w m_wNat hlt_e hch₂ hsupp_w hI₂_eq2 hI₂_sub_sdiff hs1 hs2 hEw_rk₁
    rcases hvan with ⟨_, hne2⟩ | ⟨heq1, _⟩ | ⟨_, hlt_m⟩
    · exact hne2 hw_orig
    · have hsum_eq := seq.origRay_injective (hw_orig.symm.trans heq1)
      cases hsum_eq
    · omega

omit [Finite α] in
private lemma mem_traceSpan_of_flatSum {M : Matroid α} (E_w : Finset α)
    (σ : Finset (BergmanRay M)) (I : Finset (Finset α))
    (hI : ∀ F ∈ σ, (E_w.filter fun x ↦ x ∈ F.val).Nonempty →
      E_w.filter (fun x ↦ x ∈ F.val) ≠ E_w → E_w.filter (fun x ↦ x ∈ F.val) ∈ I)
    (c : BergmanRay M → ℕ) (f : α → ℕ)
    (hf : ∀ x : α, f x = ∑ F ∈ σ, c F * (if x ∈ F.val then 1 else 0)) :
    Submodule.mkQ (Submodule.span ℝ {(fun _ : E_w ↦ (1 : ℝ))}) (fun i : E_w ↦ (f i.1 : ℝ)) ∈
      Submodule.span ℝ ((fun A ↦ Submodule.mkQ (Submodule.span ℝ {(fun _ : E_w ↦ (1 : ℝ))})
        (fun i : E_w ↦ if i.1 ∈ A then (1 : ℝ) else 0)) '' (I : Set (Finset α))) := by
  let S₁ : Submodule ℝ (E_w → ℝ) := Submodule.span ℝ {(fun _ : E_w ↦ (1 : ℝ))}
  let q := Submodule.mkQ S₁
  let ind : Finset α → (E_w → ℝ) := fun A i ↦ if i.1 ∈ A then 1 else 0
  let U : Submodule ℝ ((E_w → ℝ) ⧸ S₁) :=
    Submodule.span ℝ ((fun A ↦ q (ind A)) '' (I : Set (Finset α)))
  have hq1 : q (fun _ : E_w ↦ (1 : ℝ)) = 0 :=
    (Submodule.Quotient.mk_eq_zero S₁).mpr (Submodule.subset_span rfl)
  have hq_ind : ∀ F ∈ σ, q (fun i : E_w ↦ if i.1 ∈ F.val then (1 : ℝ) else 0) ∈ U := by
    intro F hF
    let A := E_w.filter fun x ↦ x ∈ F.val
    have hvec : (fun i : E_w ↦ if i.1 ∈ F.val then (1 : ℝ) else 0) = ind A := by
      ext i; simp only [ind, A, Finset.mem_filter, i.2, true_and]
    rw [hvec]
    by_cases hA0 : A = ∅
    · have h0 : ind A = 0 := by ext i; simp [ind, hA0]
      rw [h0, map_zero]; exact U.zero_mem
    · by_cases hAall : A = E_w
      · have h1 : ind A = fun _ ↦ (1 : ℝ) := by ext i; simp [ind, hAall, i.2]
        rw [h1, hq1]; exact U.zero_mem
      · exact Submodule.subset_span ⟨A, hI F hF (Finset.nonempty_iff_ne_empty.mpr hA0) hAall, rfl⟩
  have hEq : (fun i : E_w ↦ (f i.1 : ℝ)) =
      ∑ F ∈ σ, (c F : ℝ) • (fun i : E_w ↦ if i.1 ∈ F.val then (1 : ℝ) else 0) := by
    ext i
    rw [hf i.1, Nat.cast_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]; split_ifs <;> simp
  change q (fun i : E_w ↦ (f i.1 : ℝ)) ∈ U
  rw [hEq, map_sum]
  exact U.sum_mem fun F hF ↦ by rw [map_smul]; exact U.smul_mem _ (hq_ind F hF)

omit [Finite α] [DecidableEq α] in
private lemma const_of_inf_finrank_zero (E_w : Finset α)
    (U₁ U₂ : Submodule ℝ ((E_w → ℝ) ⧸ Submodule.span ℝ {(fun _ : E_w ↦ (1 : ℝ))}))
    (hinf0 : Module.finrank ℝ ↥(U₁ ⊓ U₂) = 0)
    (f g : α → ℕ) (m_wNat : ℕ) (hsum : ∀ x ∈ E_w, f x + g x = m_wNat)
    (hf : Submodule.mkQ (Submodule.span ℝ {(fun _ : E_w ↦ (1 : ℝ))})
      (fun i : E_w ↦ (f i.1 : ℝ)) ∈ U₁)
    (hg : Submodule.mkQ (Submodule.span ℝ {(fun _ : E_w ↦ (1 : ℝ))})
      (fun i : E_w ↦ (g i.1 : ℝ)) ∈ U₂) :
    (∀ x ∈ E_w, ∀ y ∈ E_w, f x = f y) ∧ (∀ x ∈ E_w, ∀ y ∈ E_w, g x = g y) := by
  let S₁ : Submodule ℝ (E_w → ℝ) := Submodule.span ℝ {(fun _ : E_w ↦ (1 : ℝ))}
  let q := Submodule.mkQ S₁
  have hq1 : q (fun _ : E_w ↦ (1 : ℝ)) = 0 :=
    (Submodule.Quotient.mk_eq_zero S₁).mpr (Submodule.subset_span rfl)
  have hq_mem : q (fun i : E_w ↦ (f i.1 : ℝ)) ∈ U₁ ⊓ U₂ := by
    refine ⟨hf, ?_⟩
    have hsum_const : (fun i : E_w ↦ (f i.1 : ℝ)) + (fun i : E_w ↦ (g i.1 : ℝ)) =
        (m_wNat : ℝ) • (fun _ : E_w ↦ (1 : ℝ)) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      exact_mod_cast hsum i.1 i.2
    have hq_sum0 : q (fun i : E_w ↦ (f i.1 : ℝ)) + q (fun i : E_w ↦ (g i.1 : ℝ)) = 0 := by
      rw [← map_add, hsum_const, map_smul, hq1, smul_zero]
    rw [eq_neg_of_add_eq_zero_left hq_sum0]
    exact U₂.neg_mem hg
  have hq0 : q (fun i : E_w ↦ (f i.1 : ℝ)) = 0 := by
    rwa [Submodule.finrank_eq_zero.mp hinf0, Submodule.mem_bot] at hq_mem
  obtain ⟨Cx, hCx⟩ := Submodule.mem_span_singleton.mp
    ((Submodule.Quotient.mk_eq_zero S₁).mp hq0)
  have hf_const : ∀ x ∈ E_w, ∀ y ∈ E_w, f x = f y := by
    intro x hx y hy
    have h1 := congrFun hCx ⟨x, hx⟩
    have h2 := congrFun hCx ⟨y, hy⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_one] at h1 h2
    exact_mod_cast (h1.symm.trans h2 : (f x : ℝ) = (f y : ℝ))
  refine ⟨hf_const, fun x hx y hy ↦ ?_⟩
  have hx' := hsum x hx
  have hy' := hsum y hy
  have hf' := hf_const x hx y hy
  omega

private lemma star_cone_linDep_of_submodules
    {N M₁ M₂ : Matroid α} [N✶.Loopless] [M₁.Loopless] [M₂.Loopless]
    {E : Finset α} (hE : (E : Set α) = N.E)
    {m : ℕ}
    (hE₁ : (E : Set α) ⊆ M₁.E) (hE₂ : (E : Set α) ⊆ M₂.E)
    (hM₁_rk : M₁.rank = N.rank - m)
    (hM₁_rest : M₁ ↾ (E : Set α) = N.truncateTo (N.rank - m))
    (hM₂_rk : M₂.rank = N✶.rank)
    (hM₂_rest : M₂ ↾ (E : Set α) = N✶)
    (hr₁ : 2 ≤ M₁.rank) (hr₂ : 2 ≤ M₂.rank)
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    (e : E) (w : V) (m_wNat : ℕ) (hlt_e : m_wNat < subdivZ seq w e.1)
    (E_w : Finset α) (hEw_def : E_w = E.filter fun x ↦ subdivZ seq w x = m_wNat)
    {σ₁ : Finset (BergmanRay M₁)} {σ₂ : Finset (BergmanRay M₂)}
    (hch₁ : IsFlatChain σ₁) (hch₂ : IsFlatChain σ₂)
    (I₁ I₂ : Finset (Finset α))
    (hI₁_def : I₁ = (σ₁.image fun F ↦ E_w.filter fun x ↦ x ∈ F.val).filter
      fun A ↦ A.Nonempty ∧ A ≠ E_w)
    (hI₂_def : I₂ = (σ₂.image fun G ↦ E_w.filter fun x ↦ x ∈ G.val).filter
      fun B ↦ B.Nonempty ∧ B ≠ E_w)
    (hsupp_w : ∀ v₀ : BergmanRay M₁ ⊕ BergmanRay M₂, seq.rayCoeff w v₀ ≠ 0 →
      v₀ ∈ σ₁.map SimplicialFan.inlEmb ∨ v₀ ∈ σ₂.map SimplicialFan.inrEmb)
    (hX_sum : ∀ x : α, subdivX seq w x =
      ∑ F ∈ σ₁, seq.rayCoeff w (Sum.inl F) * (if x ∈ F.val then 1 else 0))
    (hY_sum : ∀ x : α, subdivY seq w x =
      ∑ G ∈ σ₂, seq.rayCoeff w (Sum.inr G) * (if x ∈ G.val then 1 else 0))
    (hvan :
      (w ≠ seq.origRay (Sum.inl (closureRay M₁ hr₁ (hE₁ e.2))) ∧
       w ≠ seq.origRay (Sum.inr (closureRay M₂ hr₂ (hE₂ e.2)))) ∨
      (w = seq.origRay (Sum.inl (closureRay M₁ hr₁ (hE₁ e.2))) ∧
       M₁.closure {e.1} ∩ (E : Set α) ≠ {e.1}) ∨
      (w = seq.origRay (Sum.inr (closureRay M₂ hr₂ (hE₂ e.2))) ∧
       m < (N✶.closure {e.1}).ncard - 1))
    (τ' : Finset (S.StarVert w))
    (hτ'_card : τ'.card = (M₁.rank - 1) + (M₂.rank - 1) - 1)
    (U₁ U₂ : Submodule ℝ ((E_w → ℝ) ⧸ Submodule.span ℝ {(fun _ : E_w ↦ (1 : ℝ))}))
    (hU₁_le : Module.finrank ℝ U₁ ≤ I₁.card) (hU₂_le : Module.finrank ℝ U₂ ≤ I₂.card)
    (hq_Xw : Submodule.mkQ (Submodule.span ℝ {(fun _ : E_w ↦ (1 : ℝ))})
      (fun i : E_w ↦ (subdivX seq w i.1 : ℝ)) ∈ U₁)
    (hq_Yw : Submodule.mkQ (Submodule.span ℝ {(fun _ : E_w ↦ (1 : ℝ))})
      (fun i : E_w ↦ (subdivY seq w i.1 : ℝ)) ∈ U₂)
    (hq_v' : ∀ u ∈ τ', Submodule.mkQ (Submodule.span ℝ {(fun _ : E_w ↦ (1 : ℝ))})
      (fun i : E_w ↦ (subdivZ seq u.1 i.1 : ℝ)) ∈ U₁ ⊔ U₂) :
    ∃ (lam : S.StarVert w → ℝ) (C : ℝ), (∃ u ∈ τ', lam u ≠ 0) ∧
      ∀ i : E_w, ∑ u ∈ τ', lam u * (subdivZ seq u.1 i.1 : ℝ) = C := by
  have hEw_subE : (E_w : Set α) ⊆ (E : Set α) := by
    rw [hEw_def]; exact Finset.coe_subset.mpr (Finset.filter_subset _ _)
  have hEw_val : ∀ x ∈ E_w, subdivZ seq w x = m_wNat := fun x hx ↦ by
    rw [hEw_def] at hx; exact (Finset.mem_filter.mp hx).2
  have he_not_Ew : e.1 ∉ (E_w : Set α) := by
    rw [hEw_def]; simp only [Finset.mem_coe, Finset.mem_filter, e.2, true_and]; omega
  have hlt : Module.finrank ℝ ↥(U₁ ⊔ U₂) < τ'.card := by
    have hsup_inf : Module.finrank ℝ ↥(U₁ ⊔ U₂) + Module.finrank ℝ ↥(U₁ ⊓ U₂) =
        Module.finrank ℝ U₁ + Module.finrank ℝ U₂ :=
      Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
    have htr₁ := flatChain_trace_bounds hr₁ hch₁ (hEw_subE.trans hE₁)
    have htr₂ := flatChain_trace_bounds hr₂ hch₂ (hEw_subE.trans hE₂)
    rw [← hI₁_def] at htr₁
    rw [← hI₂_def] at htr₂
    have hI₁_le : I₁.card ≤ M₁.rank - 1 :=
      htr₁.1.trans (Nat.sub_le_sub_right (M₁.rk_le_rank _) 1)
    have hI₂_le : I₂.card ≤ M₂.rank - 1 :=
      htr₂.1.trans (Nat.sub_le_sub_right (M₂.rk_le_rank _) 1)
    suffices hge2 : 2 ≤ ((M₁.rank - 1) - I₁.card) + ((M₂.rank - 1) - I₂.card) +
        Module.finrank ℝ ↥(U₁ ⊓ U₂) from
      nat_finrank_lt hr₁ hr₂ hI₁_le hI₂_le hU₁_le hU₂_le hsup_inf hτ'_card hge2
    by_contra hlt2
    have hnot_both_zero : ¬(I₁.card = M₁.rank - 1 ∧ I₂.card = M₂.rank - 1) := by
      rintro ⟨h1, h2⟩
      exact circuit_cocircuit_contradiction hE hEw_subE hE₁ hE₂ hM₁_rk hM₁_rest hM₂_rest seq e w
        m_wNat hEw_val hlt_e he_not_Ew hch₁ hch₂ hX_sum hY_sum (htr₁.2 h1).2.2 (htr₂.2 h2).2.2
    obtain ⟨hinf0, hsum_le1⟩ := nat_inf_zero_and_sum_le hI₁_le hI₂_le hnot_both_zero hlt2
    obtain ⟨hX_const, hY_const⟩ := const_of_inf_finrank_zero E_w U₁ U₂ hinf0 (subdivX seq w)
      (subdivY seq w) m_wNat (fun x hx ↦ by rw [← subdivZ_eq_add]; exact hEw_val x hx) hq_Xw hq_Yw
    exact star_cone_defect_contradiction hE hE₁ hE₂ hM₁_rk hM₁_rest hM₂_rk hM₂_rest hr₁ hr₂ seq e w
      m_wNat hlt_e E_w hEw_def hch₁ hch₂ I₁ I₂ hI₁_def hI₂_def hsupp_w hX_sum hY_sum hX_const
      hY_const hI₁_le hI₂_le hsum_le1 hnot_both_zero (fun h ↦ (htr₁.2 h).1)
      (fun h ↦ (htr₂.2 h).1) hvan
  exact exists_linDep_of_finrank_lt (V := S.StarVert w) (ι := E_w)
    τ' (fun (u : S.StarVert w) (i : E_w) ↦ (subdivZ seq u.1 i.1 : ℝ)) (U₁ ⊔ U₂) hq_v' hlt

private lemma star_cone_linDep
    {N M₁ M₂ : Matroid α} [N✶.Loopless] [M₁.Loopless] [M₂.Loopless]
    {E : Finset α} (hE : (E : Set α) = N.E)
    {m : ℕ}
    (hE₁ : (E : Set α) ⊆ M₁.E) (hE₂ : (E : Set α) ⊆ M₂.E)
    (hM₁_rk : M₁.rank = N.rank - m)
    (hM₁_rest : M₁ ↾ (E : Set α) = N.truncateTo (N.rank - m))
    (hM₂_rk : M₂.rank = N✶.rank)
    (hM₂_rest : M₂ ↾ (E : Set α) = N✶)
    (hr₁ : 2 ≤ M₁.rank) (hr₂ : 2 ≤ M₂.rank)
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    (e : E) (w : V) (m_wNat : ℕ) (hlt_e : m_wNat < subdivZ seq w e.1)
    (E_w : Finset α) (hEw_def : E_w = E.filter fun x ↦ subdivZ seq w x = m_wNat)
    (hvan :
      (w ≠ seq.origRay (Sum.inl (closureRay M₁ hr₁ (hE₁ e.2))) ∧
       w ≠ seq.origRay (Sum.inr (closureRay M₂ hr₂ (hE₂ e.2)))) ∨
      (w = seq.origRay (Sum.inl (closureRay M₁ hr₁ (hE₁ e.2))) ∧
       M₁.closure {e.1} ∩ (E : Set α) ≠ {e.1}) ∨
      (w = seq.origRay (Sum.inr (closureRay M₂ hr₂ (hE₂ e.2))) ∧
       m < (N✶.closure {e.1}).ncard - 1))
    (τ' : Finset (S.StarVert w)) (hτ' : τ' ∈ (S.star w).cones)
    (hcard' : τ'.card = (S.star w).dim) :
    ∃ (lam : S.StarVert w → ℝ) (C : ℝ), (∃ u ∈ τ', lam u ≠ 0) ∧
      ∀ i : E_w, ∑ u ∈ τ', lam u * (subdivZ seq u.1 i.1 : ℝ) = C := by
  have hSdim : S.dim = (M₁.rank - 1) + (M₂.rank - 1) := by
    rw [seq.dim_eq, SimplicialFan.prod_dim, bergmanFan_dim, bergmanFan_dim]
  have hτ'_card : τ'.card = (M₁.rank - 1) + (M₂.rank - 1) - 1 := by
    rw [hcard', SimplicialFan.star_dim, hSdim]
  let τ : Finset V := insert w (S.starLift w τ')
  have hτ : τ ∈ S.cones := (SimplicialFan.mem_star_cones_iff S w).mp hτ'
  obtain ⟨σ₀, hσ₀, hsupp⟩ := seq.exists_cone_support hτ
  let σ₁ : Finset (BergmanRay M₁) := SimplicialFan.leftPart σ₀
  let σ₂ : Finset (BergmanRay M₂) := SimplicialFan.rightPart σ₀
  have hσ₀_prod := (SimplicialFan.mem_prod_cones_iff (bergmanFan M₁) (bergmanFan M₂)).mp hσ₀
  have hch₁ : IsFlatChain σ₁ := (mem_bergmanFan_cones_iff M₁).mp hσ₀_prod.1
  have hch₂ : IsFlatChain σ₂ := (mem_bergmanFan_cones_iff M₂).mp hσ₀_prod.2
  let I₁ : Finset (Finset α) := (σ₁.image fun F ↦ E_w.filter fun x ↦ x ∈ F.val).filter
    fun A ↦ A.Nonempty ∧ A ≠ E_w
  let I₂ : Finset (Finset α) := (σ₂.image fun G ↦ E_w.filter fun x ↦ x ∈ G.val).filter
    fun B ↦ B.Nonempty ∧ B ≠ E_w
  have hX_all : ∀ x ∈ τ, ∀ a : α, subdivX seq x a =
      ∑ F ∈ σ₁, seq.rayCoeff x (Sum.inl F) * (if a ∈ F.val then 1 else 0) := by
    intro x hx a
    rw [subdivX_eq_sum_left]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun F _ hF ↦ ?_
    have hrc0 : seq.rayCoeff x (Sum.inl F) = 0 := by
      by_contra hne
      exact hF (SimplicialFan.mem_leftPart.mpr (hsupp x hx (Sum.inl F) hne))
    simp [hrc0]
  have hY_all : ∀ x ∈ τ, ∀ a : α, subdivY seq x a =
      ∑ G ∈ σ₂, seq.rayCoeff x (Sum.inr G) * (if a ∈ G.val then 1 else 0) := by
    intro x hx a
    rw [subdivY_eq_sum_right]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun G _ hG ↦ ?_
    have hrc0 : seq.rayCoeff x (Sum.inr G) = 0 := by
      by_contra hne
      exact hG (SimplicialFan.mem_rightPart.mpr (hsupp x hx (Sum.inr G) hne))
    simp [hrc0]
  let q := Submodule.mkQ (Submodule.span ℝ {(fun _ : E_w ↦ (1 : ℝ))})
  let ind : Finset α → (E_w → ℝ) := fun A i ↦ if i.1 ∈ A then 1 else 0
  let U₁ := Submodule.span ℝ ((fun A ↦ q (ind A)) '' (I₁ : Set (Finset α)))
  let U₂ := Submodule.span ℝ ((fun B ↦ q (ind B)) '' (I₂ : Set (Finset α)))
  have hq_X : ∀ x ∈ τ, q (fun i : E_w ↦ (subdivX seq x i.1 : ℝ)) ∈ U₁ := fun x hx ↦
    mem_traceSpan_of_flatSum E_w σ₁ I₁
      (fun F hF hne hne' ↦ Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hF, hne, hne'⟩)
      (fun F ↦ seq.rayCoeff x (Sum.inl F)) (subdivX seq x) (hX_all x hx)
  have hq_Y : ∀ x ∈ τ, q (fun i : E_w ↦ (subdivY seq x i.1 : ℝ)) ∈ U₂ := fun x hx ↦
    mem_traceSpan_of_flatSum E_w σ₂ I₂
      (fun G hG hne hne' ↦ Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hG, hne, hne'⟩)
      (fun G ↦ seq.rayCoeff x (Sum.inr G)) (subdivY seq x) (hY_all x hx)
  have hq_v' : ∀ u ∈ τ', q (fun i : E_w ↦ (subdivZ seq u.1 i.1 : ℝ)) ∈ U₁ ⊔ U₂ := by
    intro u hu
    have huτ : u.1 ∈ τ :=
      Finset.mem_insert_of_mem ((S.mem_starLift_iff w τ' u.1).mpr ⟨u, hu, rfl⟩)
    have hv_eq : (fun i : E_w ↦ (subdivZ seq u.1 i.1 : ℝ)) =
        (fun i : E_w ↦ (subdivX seq u.1 i.1 : ℝ)) +
        (fun i : E_w ↦ (subdivY seq u.1 i.1 : ℝ)) := by
      ext i; simp only [subdivZ_eq_add, Nat.cast_add, Pi.add_apply]
    rw [hv_eq, map_add]
    exact Submodule.add_mem_sup (hq_X u.1 huτ) (hq_Y u.1 huτ)
  have hwτ : w ∈ τ := Finset.mem_insert_self w _
  have hsupp_w : ∀ v₀ : BergmanRay M₁ ⊕ BergmanRay M₂, seq.rayCoeff w v₀ ≠ 0 →
      v₀ ∈ σ₁.map SimplicialFan.inlEmb ∨ v₀ ∈ σ₂.map SimplicialFan.inrEmb := by
    intro v₀ hv₀
    have hmem := hsupp w hwτ v₀ hv₀
    rcases v₀ with F | G
    · exact Or.inl (Finset.mem_map.mpr ⟨F, SimplicialFan.mem_leftPart.mpr hmem, rfl⟩)
    · exact Or.inr (Finset.mem_map.mpr ⟨G, SimplicialFan.mem_rightPart.mpr hmem, rfl⟩)
  exact star_cone_linDep_of_submodules hE hE₁ hE₂ hM₁_rk hM₁_rest hM₂_rk hM₂_rest hr₁ hr₂ seq e w
    m_wNat hlt_e E_w hEw_def hch₁ hch₂ I₁ I₂ rfl rfl hsupp_w (hX_all w hwτ) (hY_all w hwτ) hvan
    τ' hτ'_card U₁ U₂ (finrank_span_image_le I₁ (fun A ↦ q (ind A)))
    (finrank_span_image_le I₂ (fun B ↦ q (ind B))) (hq_X w hwτ) (hq_Y w hwτ) hq_v'

/-- **Conormal Star Vanishing Theorem**: on any resolved subdivision `S` of
`(bergmanFan M₁) × (bergmanFan M₂)` attached to `(N, m)`, for any ray `w` with `z_w(e) > min_E z_w`,
`deg_S(x_w · γ^{S.dim - 1}) = 0` unless either:
- `w = seq.origRay (inl F₁)` AND `M₁.closure {e} ∩ E = {e}`, OR
- `w = seq.origRay (inr G₁)` AND `|N✶.closure {e}| - 1 ≤ m`. -/
theorem balancedDeg_rayClass_mul_conormalGamma_pow_eq_zero
    {N M₁ M₂ : Matroid α} [N✶.Loopless] [M₁.Loopless] [M₂.Loopless]
    {E : Finset α} (hE : (E : Set α) = N.E)
    {m : ℕ}
    (hE₁ : (E : Set α) ⊆ M₁.E) (hE₂ : (E : Set α) ⊆ M₂.E)
    (hM₁_rk : M₁.rank = N.rank - m)
    (hM₁_rest : M₁ ↾ (E : Set α) = N.truncateTo (N.rank - m))
    (hM₂_rk : M₂.rank = N✶.rank)
    (hM₂_rest : M₂ ↾ (E : Set α) = N✶)
    (hr₁ : 2 ≤ M₁.rank) (hr₂ : 2 ≤ M₂.rank)
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    (hres : ResolvesOn seq E) (e : E) (w : V)
    (hpos : ∃ j : E, subdivZ seq w j.1 < subdivZ seq w e.1)
    (hvan :
      (w ≠ seq.origRay (Sum.inl (closureRay M₁ hr₁ (hE₁ e.2))) ∧
       w ≠ seq.origRay (Sum.inr (closureRay M₂ hr₂ (hE₂ e.2)))) ∨
      (w = seq.origRay (Sum.inl (closureRay M₁ hr₁ (hE₁ e.2))) ∧
       M₁.closure {e.1} ∩ (E : Set α) ≠ {e.1}) ∨
      (w = seq.origRay (Sum.inr (closureRay M₂ hr₂ (hE₂ e.2))) ∧
       m < (N✶.closure {e.1}).ncard - 1)) :
    S.balancedDeg (isBalanced_conormal seq)
      ⟨S.rayClass w * (conormalGamma seq E e).1 ^ (S.dim - 1), by
        have hSdim : S.dim = (M₁.rank - 1) + (M₂.rank - 1) := by
          rw [seq.dim_eq, SimplicialFan.prod_dim, bergmanFan_dim, bergmanFan_dim]
        have h1 := SetLike.GradedMul.mul_mem (S.rayClass_mem_one w)
          (GradedAlgebra.pow_mem_of_mem_one S.piece (conormalGamma seq E e).2 (S.dim - 1))
        rwa [show 1 + (S.dim - 1) = S.dim by omega] at h1⟩ = 0 := by
  let _ : Nonempty E := ⟨e⟩
  rw [S.balancedDeg_rayClass_mul (isBalanced_conormal seq) w
    ⟨(conormalGamma seq E e).1 ^ (S.dim - 1),
      GradedAlgebra.pow_mem_of_mem_one S.piece (conormalGamma seq E e).2 (S.dim - 1)⟩]
  let m_wNat : ℕ := Finset.univ.inf' Finset.univ_nonempty (fun i : E ↦ subdivZ seq w i.1)
  obtain ⟨e₁, _, he₁_inf⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : E ↦ subdivZ seq w i.1)
  have he₁_eq : subdivZ seq w e₁.1 = m_wNat := he₁_inf.symm
  have hm_w_real : Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E w) = (m_wNat : ℝ) := by
    apply le_antisymm
    · calc Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E w)
          ≤ subdivZReal seq E w e₁ := Finset.inf'_le _ (Finset.mem_univ e₁)
        _ = (m_wNat : ℝ) := by rw [subdivZReal_apply, he₁_eq]
    · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
      rw [subdivZReal_apply]
      exact_mod_cast Finset.inf'_le (fun i : E ↦ subdivZ seq w i.1) (Finset.mem_univ i)
  have hlt_e : m_wNat < subdivZ seq w e.1 := by
    obtain ⟨j, hj⟩ := hpos
    exact lt_of_le_of_lt (Finset.inf'_le (fun i : E ↦ subdivZ seq w i.1) (Finset.mem_univ j)) hj
  let E_w : Finset α := E.filter fun x ↦ subdivZ seq w x = m_wNat
  have he₁_w : e₁.1 ∈ E_w := Finset.mem_filter.mpr ⟨e₁.2, he₁_eq⟩
  let e₁w : E_w := ⟨e₁.1, he₁_w⟩
  let _ : Nonempty E_w := ⟨e₁w⟩
  let v' : S.StarVert w → E_w → ℝ := fun u i ↦ (subdivZ seq u.1 i.1 : ℝ)
  have hmin_eq : ∀ u : S.StarVert w,
      Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E u.1) =
        Finset.univ.inf' Finset.univ_nonempty (v' u) := by
    intro u
    apply le_antisymm
    · refine Finset.le_inf' Finset.univ_nonempty (v' u) fun i _ ↦ ?_
      have hiE : i.1 ∈ E := (Finset.mem_filter.mp i.2).1
      simpa only [v', subdivZReal_apply] using
        Finset.inf'_le (subdivZReal seq E u.1) (Finset.mem_univ (⟨i.1, hiE⟩ : E))
    · refine Finset.le_inf' Finset.univ_nonempty (subdivZReal seq E u.1) fun i _ ↦ ?_
      by_cases hi : subdivZ seq w i.1 = m_wNat
      · have hiw : i.1 ∈ E_w := Finset.mem_filter.mpr ⟨i.2, hi⟩
        simpa only [v', subdivZReal_apply] using
          Finset.inf'_le (v' u) (Finset.mem_univ (⟨i.1, hiw⟩ : E_w))
      · have hle_nat : m_wNat ≤ subdivZ seq w i.1 :=
          Finset.inf'_le (fun j : E ↦ subdivZ seq w j.1) (Finset.mem_univ i)
        have hgt : (m_wNat : ℝ) < subdivZReal seq E w i := by
          rw [subdivZReal_apply]; exact_mod_cast lt_of_le_of_ne hle_nat (Ne.symm hi)
        have hnn := hres.compat w u.1 u.2.2 i e₁
        have he₁R : subdivZReal seq E w e₁ = (m_wNat : ℝ) := by rw [subdivZReal_apply, he₁_eq]
        have hle : subdivZReal seq E u.1 e₁ ≤ subdivZReal seq E u.1 i := by nlinarith
        have hinf : Finset.univ.inf' Finset.univ_nonempty (v' u) ≤ subdivZReal seq E u.1 e₁ := by
          simpa only [v', e₁w, subdivZReal_apply] using
            Finset.inf'_le (v' u) (Finset.mem_univ e₁w)
        exact hinf.trans hle
  have hstar_gamma : S.starPull w (conormalGamma seq E e).1 =
      (SimplicialFan.gammaClass (S.star w) v' e₁w).1 := by
    rw [conormalGamma_eq_of_mem seq hE₁ hE₂ e e₁, conormalGamma_val, map_sum]
    have hsub : (∑ x : V, S.starPull w ((subdivZReal seq E x e₁ -
          Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E x)) • S.rayClass x)) =
        ∑ x ∈ (Finset.univ : Finset (S.StarVert w)).map ⟨Subtype.val, Subtype.val_injective⟩,
          S.starPull w ((subdivZReal seq E x e₁ -
            Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E x)) • S.rayClass x) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
      rw [map_smul]
      by_cases hxw : x = w
      · subst hxw
        rw [hm_w_real, subdivZReal_apply, he₁_eq, sub_self, zero_smul]
      · have hnot : ({w, x} : Finset V) ∉ S.cones := fun hcone ↦
          hx (Finset.mem_map.mpr ⟨⟨x, hxw, hcone⟩, Finset.mem_univ _, rfl⟩)
        rw [S.starPull_rayClass_of_notMem w x hxw hnot, smul_zero]
    rw [hsub, Finset.sum_map, SimplicialFan.gammaClass_val]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [Function.Embedding.coeFn_mk]
    rw [map_smul, S.starPull_rayClass_of_mem w u, hmin_eq u]
    rfl
  have harg_eq : (⟨S.starPull w ((conormalGamma seq E e).1 ^ (S.dim - 1)),
      S.starPull_mem_piece w
        (GradedAlgebra.pow_mem_of_mem_one S.piece (conormalGamma seq E e).2 (S.dim - 1))⟩ :
        (S.star w).piece (S.star w).dim) =
      ⟨(SimplicialFan.gammaClass (S.star w) v' e₁w).1 ^ (S.star w).dim,
        GradedAlgebra.pow_mem_of_mem_one (S.star w).piece
          (SimplicialFan.gammaClass (S.star w) v' e₁w).2 (S.star w).dim⟩ := by
    apply Subtype.ext
    change S.starPull w ((conormalGamma seq E e).1 ^ (S.dim - 1)) =
      (SimplicialFan.gammaClass (S.star w) v' e₁w).1 ^ (S.star w).dim
    rw [map_pow, hstar_gamma]; rfl
  rw [harg_eq]
  refine SimplicialFan.balancedDeg_gammaClass_pow_eq_zero_of_dep (S.star w).dim
    (S.star w) ((isBalanced_conormal seq).star w) rfl v' ?_ ?_ ?_ e₁w
  · intro i j
    have hi := Finset.mem_filter.mp i.2
    have hj := Finset.mem_filter.mp j.2
    rw [SimplicialFan.mem_star_linForms_iff]
    refine ⟨fun x ↦ (subdivZ seq x i.1 : ℝ) - (subdivZ seq x j.1 : ℝ),
      subdivZReal_diff_mem_linForms seq hE₁ hE₂ ⟨i.1, hi.1⟩ ⟨j.1, hj.1⟩, ?_, fun _ ↦ rfl⟩
    dsimp only
    rw [hi.2, hj.2, sub_self]
  · intro u₁ u₂ hu₁₂ i j
    have hi := Finset.mem_filter.mp i.2
    have hj := Finset.mem_filter.mp j.2
    have hcone : ({u₁.1, u₂.1} : Finset V) ∈ S.cones := by
      have h1 := (SimplicialFan.mem_star_cones_iff S w).mp hu₁₂
      refine S.down_closed h1 fun z hz ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl
      · exact Or.inr ((S.mem_starLift_iff w _ _).mpr ⟨u₁, by simp, rfl⟩)
      · exact Or.inr ((S.mem_starLift_iff w _ _).mpr ⟨u₂, by simp, rfl⟩)
    exact hres.compat u₁.1 u₂.1 hcone ⟨i.1, hi.1⟩ ⟨j.1, hj.1⟩
  · intro τ' hτ' hcard'
    exact star_cone_linDep hE hE₁ hE₂ hM₁_rk hM₁_rest hM₂_rk hM₂_rest hr₁ hr₂ seq e w m_wNat
      hlt_e E_w rfl hvan τ' hτ' hcard'

end StarVanishing

end Matroid

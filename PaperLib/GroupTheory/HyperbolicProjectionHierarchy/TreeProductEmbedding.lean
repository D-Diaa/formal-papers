module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.VisualCover
public import PaperLib.Topology.MetricSpace.QuasiIsometry

/-!
# Weighted Laminar Closure and Tree-Product Embedding for Tight-Geodesic Graphs

This module completes the Bell–Fujiwara–Buyalo tree-product embedding theorem for graphs
admitting Bowditch tight geodesics (`SimpleGraph.HasTightGeodesics`):

1. **Laminar closure**: for a fixed color class of multi-scale separated bounded-diameter covers
   at geometric scales `γ ^ k`, merges intersecting clusters across scales `≥ k` to produce a
   laminar, same-scale-disjoint family of diameter `≤ 2 * D * γ ^ k` containing every raw cluster.
2. **Weighted ultrametric trees and Lipschitz / coarse lower bounds**
   (`SimpleGraph.exists_treeProductData_of_hasColoredCovers`,
   `SimpleGraph.HasTightGeodesics.exists_treeProductData`): assigns continuous edge weights
   `w ∈ [0, 1]` to laminar clusters, builds `m` rooted real trees via `Metric.UltrametricTree`,
   and proves that the diagonal map `V → ∏_{c : Fin m} T_c` is a quasi-isometric embedding.

## Main declarations

- `SimpleGraph.exists_treeProductData_of_hasColoredCovers`: constructs `m` rooted metric trees
  and a quasi-isometric embedding from any uniform multi-scale `m`-colored cover of the visual
  chain metric.
- `SimpleGraph.HasTightGeodesics.exists_treeProductData`: proved under standard Lean axioms,
  Bell–Fujiwara–Buyalo
  tree-product embedding data for every simple graph admitting Bowditch tight geodesics.
-/

@[expose] public section

open Set

namespace SimpleGraph

universe u

section LaminarClosure

/-- Multi-scale separated bounded-diameter covering data for a single color class at geometric
scales `γ ^ k` (`k : ℕ`). -/
private structure ColorCoverData {V : Type u} (ρ : V → V → ℝ) where
  D : ℝ
  lam : ℝ
  γ : ℝ
  hD : 1 ≤ D
  hlam : 0 < lam
  hγ_pos : 0 < γ
  hγ_quarter : γ ≤ 1 / 4
  hγ_sep : γ ≤ lam / (10 * D)
  U : ℕ → Set (Set V)
  hU_diam : ∀ k W, W ∈ U k → W.Nonempty ∧ ∀ a ∈ W, ∀ b ∈ W, ρ a b ≤ D * γ ^ k
  hU_sep : ∀ k W₁, W₁ ∈ U k → ∀ W₂, W₂ ∈ U k → W₁ ≠ W₂ →
    ∀ a ∈ W₁, ∀ b ∈ W₂, lam * γ ^ k ≤ ρ a b

namespace ColorCoverData

variable {V : Type u} {ρ : V → V → ℝ}

/-- A finite chain of clusters of scales `≥ k` in `C.U` with consecutive intersections nonempty.
-/
private def ValidChain (C : ColorCoverData ρ) (k n : ℕ) (f : ℕ → ℕ × Set V) : Prop :=
  (∀ i ≤ n, k ≤ (f i).1 ∧ (f i).2 ∈ C.U (f i).1) ∧
  (∀ i < n, ((f i).2 ∩ (f (i + 1)).2).Nonempty)

private lemma validChain_mono (C : ColorCoverData ρ) {k₁ k₂ n : ℕ} {f : ℕ → ℕ × Set V}
    (hk : k₁ ≤ k₂) (h : C.ValidChain k₂ n f) : C.ValidChain k₁ n f :=
  ⟨fun i hi ↦ ⟨hk.trans (h.1 i hi).1, (h.1 i hi).2⟩, h.2⟩

private lemma validChain_sub (C : ColorCoverData ρ) {k n a b : ℕ} {f : ℕ → ℕ × Set V}
    (h : C.ValidChain k n f) (hab : a ≤ b) (hbn : b ≤ n) :
    C.ValidChain k (b - a) (fun i ↦ f (a + i)) := by
  refine ⟨fun i hi ↦ h.1 (a + i) (by omega), fun i hi ↦ ?_⟩
  have h1 := h.2 (a + i) (by omega)
  simpa only [Nat.add_assoc] using h1

private lemma validChain_rev (C : ColorCoverData ρ) {k n : ℕ} {f : ℕ → ℕ × Set V}
    (h : C.ValidChain k n f) : C.ValidChain k n (fun i ↦ f (n - i)) := by
  refine ⟨fun i hi ↦ h.1 (n - i) (Nat.sub_le n i), fun i hi ↦ ?_⟩
  have hstep := h.2 (n - (i + 1)) (by omega)
  have heq : n - (i + 1) + 1 = n - i := by omega
  rw [heq] at hstep
  obtain ⟨z, hz1, hz2⟩ := hstep
  exact ⟨z, hz2, hz1⟩

private lemma validChain_append (C : ColorCoverData ρ) {k n₁ n₂ : ℕ}
    {f₁ f₂ : ℕ → ℕ × Set V}
    (h₁ : C.ValidChain k n₁ f₁) (h₂ : C.ValidChain k n₂ f₂)
    (hlink : ((f₁ n₁).2 ∩ (f₂ 0).2).Nonempty) :
    C.ValidChain k (n₁ + 1 + n₂)
      (fun i ↦ if i ≤ n₁ then f₁ i else f₂ (i - (n₁ + 1))) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hi1 : i ≤ n₁
    · simp only [hi1, ↓reduceIte]; exact h₁.1 i hi1
    · simp only [hi1, ↓reduceIte]; exact h₂.1 (i - (n₁ + 1)) (by omega)
  · by_cases hi1 : i < n₁
    · have h1 : i ≤ n₁ := Nat.le_of_lt hi1
      have h2 : i + 1 ≤ n₁ := hi1
      simp only [h1, h2, ↓reduceIte]
      exact h₁.2 i hi1
    · by_cases hieq : i = n₁
      · rw [hieq]
        simp only [le_refl, ↓reduceIte, show ¬ n₁ + 1 ≤ n₁ by omega, Nat.sub_self]
        exact hlink
      · have h1 : ¬ i ≤ n₁ := by omega
        have h2 : ¬ i + 1 ≤ n₁ := by omega
        simp only [h1, h2, ↓reduceIte]
        have hsub : i + 1 - (n₁ + 1) = i - (n₁ + 1) + 1 := by omega
        rw [hsub]
        exact h₂.2 (i - (n₁ + 1)) (by omega)

private lemma eq_of_inter_nonempty (C : ColorCoverData ρ) (hself : ∀ x, ρ x x = 0) {k : ℕ}
    {W₁ W₂ : Set V} (h₁ : W₁ ∈ C.U k) (h₂ : W₂ ∈ C.U k)
    (hne : (W₁ ∩ W₂).Nonempty) : W₁ = W₂ := by
  by_contra hne_set
  obtain ⟨z, hz1, hz2⟩ := hne
  have hsep := C.hU_sep k W₁ h₁ W₂ h₂ hne_set z hz1 z hz2
  rw [hself z] at hsep
  have hpos : 0 < C.lam * C.γ ^ k := mul_pos C.hlam (pow_pos C.hγ_pos k)
  linarith

/-- Simultaneous induction on the scale spread `d`: along any valid chain of scales in
`[k, k + d]`, all scale-`k` clusters coincide and the union of all clusters has `ρ`-diameter at
most `2 * C.D * C.γ ^ k`. -/
private lemma validChain_diam_and_same (C : ColorCoverData ρ)
    (hself : ∀ x, ρ x x = 0)
    (hcomm : ∀ x y, ρ x y = ρ y x)
    (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z) :
    ∀ (d k n : ℕ) (f : ℕ → ℕ × Set V),
      C.ValidChain k n f → (∀ i ≤ n, (f i).1 ≤ k + d) →
      (∀ i ≤ n, ∀ j ≤ n, (f i).1 = k → (f j).1 = k → (f i).2 = (f j).2) ∧
      (∀ i ≤ n, ∀ j ≤ n, ∀ a ∈ (f i).2, ∀ b ∈ (f j).2,
        ρ a b ≤ 2 * C.D * C.γ ^ k) := by
  intro d
  induction d with
  | zero =>
    intro k n f hch hle
    have hscale : ∀ i ≤ n, (f i).1 = k := fun i hi ↦
      le_antisymm (by simpa using hle i hi) (hch.1 i hi).1
    have hsame0 : ∀ i ≤ n, (f i).2 = (f 0).2 := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        have hprev : (f i).2 = (f 0).2 := ih (by omega)
        have hiU : (f i).2 ∈ C.U k := hscale i (by omega) ▸ (hch.1 i (by omega)).2
        have hi1U : (f (i + 1)).2 ∈ C.U k := hscale (i + 1) hi ▸ (hch.1 (i + 1) hi).2
        have heq := C.eq_of_inter_nonempty hself hiU hi1U (hch.2 i (by omega))
        exact heq.symm.trans hprev
    refine ⟨fun i hi j hj _ _ ↦ (hsame0 i hi).trans (hsame0 j hj).symm, ?_⟩
    intro i hi j hj a ha b hb
    rw [hsame0 i hi] at ha
    rw [hsame0 j hj] at hb
    have h0U : (f 0).2 ∈ C.U k := hscale 0 (Nat.zero_le n) ▸ (hch.1 0 (Nat.zero_le n)).2
    have hd := (C.hU_diam k (f 0).2 h0U).2 a ha b hb
    have hpos : 0 ≤ C.D * C.γ ^ k := by
      have := C.hD; have := C.hγ_pos; positivity
    linarith
  | succ d ih =>
    intro k n f hch hle
    classical
    let S : Finset ℕ := (Finset.range (n + 1)).filter (fun i ↦ (f i).1 = k)
    have hmemS : ∀ i, i ∈ S ↔ i ≤ n ∧ (f i).1 = k := fun i ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    by_cases hSne : S.Nonempty
    · have hgap_lt : 2 * C.D * C.γ ^ (k + 1) < C.lam * C.γ ^ k := by
        have hpow : C.γ ^ (k + 1) = C.γ ^ k * C.γ := pow_succ C.γ k
        have hDpos : 0 < C.D := lt_of_lt_of_le zero_lt_one C.hD
        have h2Dg : 2 * C.D * C.γ < C.lam := by
          have h10 : 10 * C.D * C.γ ≤ C.lam := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 10 * C.D)).mp C.hγ_sep
            linarith
          have hpos : 0 < C.D * C.γ := mul_pos hDpos C.hγ_pos
          linarith
        have hgk : 0 < C.γ ^ k := pow_pos C.hγ_pos k
        rw [hpow]
        nlinarith
      have hadj : ∀ i₁ i₂, i₁ ∈ S → i₂ ∈ S → i₁ < i₂ →
          (∀ t, i₁ < t → t < i₂ → t ∉ S) → (f i₁).2 = (f i₂).2 := by
        intro i₁ i₂ hi₁ hi₂ hlt hno
        have hi₁' := (hmemS i₁).mp hi₁
        have hi₂' := (hmemS i₂).mp hi₂
        have hU₁ : (f i₁).2 ∈ C.U k := hi₁'.2 ▸ (hch.1 i₁ hi₁'.1).2
        have hU₂ : (f i₂).2 ∈ C.U k := hi₂'.2 ▸ (hch.1 i₂ hi₂'.1).2
        by_cases hconsec : i₁ + 1 = i₂
        · subst hconsec
          exact C.eq_of_inter_nonempty hself hU₁ hU₂ (hch.2 i₁ (by omega))
        · have hsub_le : i₁ + 1 ≤ i₂ - 1 := by omega
          let g : ℕ → ℕ × Set V := fun t ↦ f (i₁ + 1 + t)
          let m' : ℕ := i₂ - 1 - (i₁ + 1)
          have hg_ch : C.ValidChain (k + 1) m' g := by
            have hbase := C.validChain_sub hch hsub_le (by omega)
            refine ⟨fun t ht ↦ ?_, hbase.2⟩
            have ht_idx : i₁ + 1 + t ≤ n := by omega
            have hge := (hch.1 (i₁ + 1 + t) ht_idx).1
            have hne_k : (f (i₁ + 1 + t)).1 ≠ k := fun heq ↦
              hno (i₁ + 1 + t) (by omega) (by omega) ((hmemS _).mpr ⟨ht_idx, heq⟩)
            exact ⟨by dsimp only [g]; omega, (hch.1 (i₁ + 1 + t) ht_idx).2⟩
          have hg_le : ∀ t ≤ m', (g t).1 ≤ (k + 1) + d := fun t ht ↦ by
            have := hle (i₁ + 1 + t) (by omega); dsimp only [g]; omega
          have hgdiam := (ih (k + 1) m' g hg_ch hg_le).2
          obtain ⟨z₁, hz₁_1, hz₁_g⟩ := hch.2 i₁ (by omega)
          obtain ⟨z₂, hz₂_g, hz₂_2⟩ := hch.2 (i₂ - 1) (by omega)
          have hz₂_2' : z₂ ∈ (f i₂).2 := by
            have : i₂ - 1 + 1 = i₂ := by omega
            rwa [this] at hz₂_2
          have hz₂_gm : z₂ ∈ (g m').2 := by
            have : i₁ + 1 + m' = i₂ - 1 := by omega
            simpa only [g, this] using hz₂_g
          have hρ12 : ρ z₁ z₂ ≤ 2 * C.D * C.γ ^ (k + 1) :=
            hgdiam 0 (Nat.zero_le m') m' le_rfl z₁ (by simpa [g] using hz₁_g) z₂ hz₂_gm
          by_contra hne_set
          have hsep :=
            C.hU_sep k (f i₁).2 hU₁ (f i₂).2 hU₂ hne_set z₁ hz₁_1 z₂ hz₂_2'
          linarith
      have hsame_lt : ∀ gap : ℕ, ∀ i₁ i₂,
          i₁ ∈ S → i₂ ∈ S → i₁ ≤ i₂ → i₂ - i₁ ≤ gap →
          (f i₁).2 = (f i₂).2 := by
        intro gap
        induction gap with
        | zero =>
          intro i₁ i₂ _ _ hle12 hdiff
          have : i₁ = i₂ := by omega
          rw [this]
        | succ gap ihg =>
          intro i₁ i₂ hi₁ hi₂ hle12 hdiff
          by_cases heq : i₁ = i₂
          · rw [heq]
          · let mid := S.filter (fun t ↦ i₁ < t ∧ t < i₂)
            by_cases hmid : mid.Nonempty
            · obtain ⟨t, ht⟩ := hmid
              have ht' := Finset.mem_filter.mp ht
              exact (ihg i₁ t hi₁ ht'.1 (by omega) (by omega)).trans
                (ihg t i₂ ht'.1 hi₂ (by omega) (by omega))
            · refine hadj i₁ i₂ hi₁ hi₂ (by omega) fun t ht1 ht2 htS ↦ hmid ⟨t, ?_⟩
              exact Finset.mem_filter.mpr ⟨htS, ht1, ht2⟩
      have hsame : ∀ i ≤ n, ∀ j ≤ n, (f i).1 = k → (f j).1 = k → (f i).2 = (f j).2 := by
        intro i hi j hj hik hjk
        have hiS : i ∈ S := (hmemS i).mpr ⟨hi, hik⟩
        have hjS : j ∈ S := (hmemS j).mpr ⟨hj, hjk⟩
        by_cases hij : i ≤ j
        · exact hsame_lt (j - i) i j hiS hjS hij le_rfl
        · exact (hsame_lt (i - j) j i hjS hiS (by omega) le_rfl).symm
      obtain ⟨i₀, hi₀S⟩ := hSne
      have hSne' : S.Nonempty := ⟨i₀, hi₀S⟩
      have hi₀' := (hmemS i₀).mp hi₀S
      let W₀ : Set V := (f i₀).2
      have hW₀_U : W₀ ∈ C.U k := hi₀'.2 ▸ (hch.1 i₀ hi₀'.1).2
      have hnear : ∀ i ≤ n, ∀ a ∈ (f i).2,
          ∃ x ∈ W₀, ρ a x ≤ 2 * C.D * C.γ ^ (k + 1) := by
        intro i hi a ha
        by_cases hiS : i ∈ S
        · have heq : (f i).2 = W₀ := hsame i hi i₀ hi₀'.1 ((hmemS i).mp hiS).2 hi₀'.2
          refine ⟨a, heq ▸ ha, ?_⟩
          rw [hself a]
          have := C.hD; have := C.hγ_pos; positivity
        · let leftS := S.filter (fun s ↦ s < i)
          by_cases hleft : leftS.Nonempty
          · let s₁ := leftS.max' hleft
            have hs₁_mem := Finset.mem_filter.mp (Finset.max'_mem leftS hleft)
            have hs₁_S : s₁ ∈ S := hs₁_mem.1
            have hs₁_lt : s₁ < i := hs₁_mem.2
            have hs₁_eq : (f s₁).2 = W₀ :=
              hsame s₁ ((hmemS s₁).mp hs₁_S).1 i₀ hi₀'.1
                ((hmemS s₁).mp hs₁_S).2 hi₀'.2
            let g : ℕ → ℕ × Set V := fun t ↦ f (s₁ + 1 + t)
            let m' : ℕ := i - (s₁ + 1)
            have hg_ch : C.ValidChain (k + 1) m' g := by
              have hbase := C.validChain_sub hch (by omega : s₁ + 1 ≤ i) hi
              refine ⟨fun t ht ↦ ?_, hbase.2⟩
              have ht_idx : s₁ + 1 + t ≤ n := by omega
              have hge := (hch.1 (s₁ + 1 + t) ht_idx).1
              have hne_k : (f (s₁ + 1 + t)).1 ≠ k := by
                intro heq
                by_cases hti : s₁ + 1 + t = i
                · exact hiS ((hmemS i).mpr ⟨hi, hti ▸ heq⟩)
                · have hlt_i : s₁ + 1 + t < i := by omega
                  have hmem_l : s₁ + 1 + t ∈ leftS :=
                    Finset.mem_filter.mpr ⟨(hmemS _).mpr ⟨ht_idx, heq⟩, hlt_i⟩
                  have := Finset.le_max' leftS _ hmem_l
                  omega
              exact ⟨by dsimp only [g]; omega, (hch.1 (s₁ + 1 + t) ht_idx).2⟩
            have hg_le : ∀ t ≤ m', (g t).1 ≤ (k + 1) + d := fun t ht ↦ by
              have := hle (s₁ + 1 + t) (by omega); dsimp only [g]; omega
            have hgdiam := (ih (k + 1) m' g hg_ch hg_le).2
            obtain ⟨x, hxW, hxg⟩ := hch.2 s₁ (by omega)
            refine ⟨x, hs₁_eq ▸ hxW, ?_⟩
            have ha' : a ∈ (g m').2 := by
              have : s₁ + 1 + m' = i := by omega
              simpa only [g, this] using ha
            exact hgdiam m' le_rfl 0 (Nat.zero_le m') a ha' x (by simpa [g] using hxg)
          · let s₂ := S.min' hSne'
            have hs₂_S : s₂ ∈ S := Finset.min'_mem S hSne'
            have hi_lt_s₂ : i < s₂ := by
              by_contra hge
              have hle2 : s₂ ≤ i := by omega
              by_cases heq2 : s₂ = i
              · exact hiS (heq2 ▸ hs₂_S)
              · exact hleft ⟨s₂, Finset.mem_filter.mpr ⟨hs₂_S, by omega⟩⟩
            have hs₂_eq : (f s₂).2 = W₀ :=
              hsame s₂ ((hmemS s₂).mp hs₂_S).1 i₀ hi₀'.1
                ((hmemS s₂).mp hs₂_S).2 hi₀'.2
            let g : ℕ → ℕ × Set V := fun t ↦ f (i + t)
            let m' : ℕ := s₂ - 1 - i
            have hg_ch : C.ValidChain (k + 1) m' g := by
              have hbase := C.validChain_sub hch (by omega : i ≤ s₂ - 1)
                (by have := ((hmemS s₂).mp hs₂_S).1; omega)
              refine ⟨fun t ht ↦ ?_, hbase.2⟩
              have ht_idx : i + t ≤ n := by have := ((hmemS s₂).mp hs₂_S).1; omega
              have hge := (hch.1 (i + t) ht_idx).1
              have hne_k : (f (i + t)).1 ≠ k := by
                intro heq
                have hmem_s : i + t ∈ S := (hmemS _).mpr ⟨ht_idx, heq⟩
                have := Finset.min'_le S _ hmem_s
                omega
              exact ⟨by dsimp only [g]; omega, (hch.1 (i + t) ht_idx).2⟩
            have hg_le : ∀ t ≤ m', (g t).1 ≤ (k + 1) + d := fun t ht ↦ by
              have := hle (i + t) (by have := ((hmemS s₂).mp hs₂_S).1; omega)
              dsimp only [g]; omega
            have hgdiam := (ih (k + 1) m' g hg_ch hg_le).2
            obtain ⟨x, hxg, hxW⟩ :=
              hch.2 (s₂ - 1) (by have := ((hmemS s₂).mp hs₂_S).1; omega)
            have hxW' : x ∈ W₀ := by
              have : s₂ - 1 + 1 = s₂ := by omega
              rw [this, hs₂_eq] at hxW
              exact hxW
            have hxg' : x ∈ (g m').2 := by
              have : i + m' = s₂ - 1 := by omega
              simpa only [g, this] using hxg
            refine ⟨x, hxW',
              hgdiam 0 (Nat.zero_le m') m' le_rfl a (by simpa [g] using ha) x hxg'⟩
      refine ⟨hsame, fun i hi j hj a ha b hb ↦ ?_⟩
      obtain ⟨x₁, hx₁W, hax₁⟩ := hnear i hi a ha
      obtain ⟨x₂, hx₂W, hbx₂⟩ := hnear j hj b hb
      have hx₁₂ : ρ x₁ x₂ ≤ C.D * C.γ ^ k :=
        (C.hU_diam k W₀ hW₀_U).2 x₁ hx₁W x₂ hx₂W
      have htri1 := htri a x₁ b
      have htri2 := htri x₁ x₂ b
      have hsym : ρ x₂ b = ρ b x₂ := hcomm x₂ b
      have hpow : C.γ ^ (k + 1) = C.γ ^ k * C.γ := pow_succ C.γ k
      have hgk : 0 ≤ C.D * C.γ ^ k := by have := C.hD; have := C.hγ_pos; positivity
      have h4g : 4 * C.D * C.γ ^ (k + 1) ≤ C.D * C.γ ^ k := by
        rw [hpow]; nlinarith [C.hγ_quarter]
      linarith
    · have hch' : C.ValidChain (k + 1) n f := by
        refine ⟨fun i hi ↦ ?_, hch.2⟩
        have hge := (hch.1 i hi).1
        have hne_k : (f i).1 ≠ k := fun heq ↦ hSne ⟨i, (hmemS i).mpr ⟨hi, heq⟩⟩
        exact ⟨by omega, (hch.1 i hi).2⟩
      have hle' : ∀ i ≤ n, (f i).1 ≤ (k + 1) + d := fun i hi ↦ by
        have := hle i hi; omega
      have hdiam := (ih (k + 1) n f hch' hle').2
      refine ⟨fun i hi _ _ hik _ ↦ absurd ⟨i, (hmemS i).mpr ⟨hi, hik⟩⟩ hSne, ?_⟩
      intro i hi j hj a ha b hb
      have h1 := hdiam i hi j hj a ha b hb
      have hpow : C.γ ^ (k + 1) ≤ C.γ ^ k := by
        rw [pow_succ]; nlinarith [pow_nonneg C.hγ_pos.le k, C.hγ_quarter]
      have hD0 : 0 ≤ 2 * C.D := by linarith [C.hD]
      exact h1.trans (mul_le_mul_of_nonneg_left hpow hD0)

/-- The laminar closure of a raw cluster `W₀ ∈ C.U k` along chains of scales `≥ k`. -/
private def closure (C : ColorCoverData ρ) (k : ℕ) (W₀ : Set V) : Set V :=
  { z : V | ∃ n f, C.ValidChain k n f ∧ f 0 = (k, W₀) ∧ z ∈ (f n).2 }

/-- The family of laminar clusters at scale `k`. -/
private def laminar (C : ColorCoverData ρ) (k : ℕ) : Set (Set V) :=
  { W : Set V | ∃ W₀ ∈ C.U k, W = C.closure k W₀ }

private lemma subset_closure (C : ColorCoverData ρ) {k : ℕ} {W₀ : Set V}
    (hW₀ : W₀ ∈ C.U k) : W₀ ⊆ C.closure k W₀ := fun _ hz ↦
  ⟨0, fun _ ↦ (k, W₀),
    ⟨fun _ _ ↦ ⟨le_rfl, hW₀⟩, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩, rfl, hz⟩

private lemma chain_max_bound {k n : ℕ} {f : ℕ → ℕ × Set V} :
    ∃ d : ℕ, ∀ i ≤ n, (f i).1 ≤ k + d := by
  let M : ℕ := (Finset.range (n + 1)).sup (fun i ↦ (f i).1)
  refine ⟨M, fun i hi ↦ ?_⟩
  have hle : (f i).1 ≤ M := Finset.le_sup (f := fun j ↦ (f j).1)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  omega

/-- Lemma 1: Every laminar cluster at scale `k` has `ρ`-diameter at most `2 * C.D * C.γ ^ k`. -/
private lemma closure_diam (C : ColorCoverData ρ) (hself : ∀ x, ρ x x = 0)
    (hcomm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    {k : ℕ} {W₀ : Set V} (hW₀ : W₀ ∈ C.U k)
    {a b : V} (ha : a ∈ C.closure k W₀) (hb : b ∈ C.closure k W₀) :
    ρ a b ≤ 2 * C.D * C.γ ^ k := by
  obtain ⟨n₁, f₁, hch₁, hf₁0, ha_mem⟩ := ha
  obtain ⟨n₂, f₂, hch₂, hf₂0, hb_mem⟩ := hb
  obtain ⟨w₀, hw₀⟩ := (C.hU_diam k W₀ hW₀).1
  have hlink : ((f₁ (n₁ - n₁)).2 ∩ (f₂ 0).2).Nonempty := by
    rw [Nat.sub_self, hf₁0, hf₂0]
    exact ⟨w₀, hw₀, hw₀⟩
  let g := fun i ↦ if i ≤ n₁ then f₁ (n₁ - i) else f₂ (i - (n₁ + 1))
  have hg_ch : C.ValidChain k (n₁ + 1 + n₂) g :=
    C.validChain_append (C.validChain_rev hch₁) hch₂ hlink
  obtain ⟨d, hd⟩ := chain_max_bound (k := k) (n := n₁ + 1 + n₂) (f := g)
  have hdiam := (C.validChain_diam_and_same hself hcomm htri d k (n₁ + 1 + n₂) g hg_ch hd).2
  have ha_g0 : a ∈ (g 0).2 := by simp [g, ha_mem]
  have hb_gn : b ∈ (g (n₁ + 1 + n₂)).2 := by
    simp only [g, show ¬ n₁ + 1 + n₂ ≤ n₁ by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    exact hb_mem
  exact hdiam 0 (Nat.zero_le _) (n₁ + 1 + n₂) le_rfl a ha_g0 b hb_gn

/-- Lemma 2: Intersecting laminar closures at the same scale `k` must arise from the same raw
cluster. -/
private lemma closure_eq_of_inter_nonempty (C : ColorCoverData ρ) (hself : ∀ x, ρ x x = 0)
    (hcomm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    {k : ℕ} {W₁ W₂ : Set V}
    (hne : (C.closure k W₁ ∩ C.closure k W₂).Nonempty) : W₁ = W₂ := by
  obtain ⟨z, hz_cl1, hz_cl2⟩ := hne
  obtain ⟨n₁, f₁, hch₁, hf₁0, hz₁⟩ := hz_cl1
  obtain ⟨n₂, f₂, hch₂, hf₂0, hz₂⟩ := hz_cl2
  have hlink : ((f₁ n₁).2 ∩ (f₂ (n₂ - 0)).2).Nonempty := by
    rw [Nat.sub_zero]; exact ⟨z, hz₁, hz₂⟩
  let g := fun i ↦ if i ≤ n₁ then f₁ i else f₂ (n₂ - (i - (n₁ + 1)))
  have hg_ch : C.ValidChain k (n₁ + 1 + n₂) g :=
    C.validChain_append hch₁ (C.validChain_rev hch₂) hlink
  obtain ⟨d, hd⟩ := chain_max_bound (k := k) (n := n₁ + 1 + n₂) (f := g)
  have hsame := (C.validChain_diam_and_same hself hcomm htri d k (n₁ + 1 + n₂) g hg_ch hd).1
  have hg0 : g 0 = (k, W₁) := by simp [g, hf₁0]
  have hgn : g (n₁ + 1 + n₂) = (k, W₂) := by
    simp only [g, show ¬ n₁ + 1 + n₂ ≤ n₁ by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, Nat.sub_self, hf₂0]
  have h0k : (g 0).1 = k := by rw [hg0]
  have hnk : (g (n₁ + 1 + n₂)).1 = k := by rw [hgn]
  have heq := hsame 0 (Nat.zero_le _) (n₁ + 1 + n₂) le_rfl h0k hnk
  simpa only [hg0, hgn] using heq

/-- Lemma 3 (Laminarity): If `j ≤ k` and a scale-`k` laminar closure intersects a scale-`j`
laminar closure, then the scale-`k` closure is contained in the scale-`j` closure. -/
private lemma closure_subset_of_le (C : ColorCoverData ρ) {j k : ℕ} (hjk : j ≤ k)
    {W₀ U₀ : Set V} (hU₀ : U₀ ∈ C.U k)
    (hne : (C.closure k U₀ ∩ C.closure j W₀).Nonempty) :
    C.closure k U₀ ⊆ C.closure j W₀ := by
  obtain ⟨y, hy_cl1, hy_cl0⟩ := hne
  obtain ⟨n₁, f₁, hch₁, hf₁0, hy₁⟩ := hy_cl1
  obtain ⟨n₀, f₀, hch₀, hf₀0, hy₀⟩ := hy_cl0
  intro z ⟨n₂, f₂, hch₂, hf₂0, hz₂⟩
  obtain ⟨u₀, hu₀⟩ := (C.hU_diam k U₀ hU₀).1
  have hch₁' : C.ValidChain j n₁ f₁ := C.validChain_mono hjk hch₁
  have hch₂' : C.ValidChain j n₂ f₂ := C.validChain_mono hjk hch₂
  have hlink1 : ((f₀ n₀).2 ∩ (f₁ (n₁ - 0)).2).Nonempty := by
    rw [Nat.sub_zero]; exact ⟨y, hy₀, hy₁⟩
  let g₁ := fun i ↦ if i ≤ n₀ then f₀ i else f₁ (n₁ - (i - (n₀ + 1)))
  have hg₁_ch : C.ValidChain j (n₀ + 1 + n₁) g₁ :=
    C.validChain_append hch₀ (C.validChain_rev hch₁') hlink1
  have hg₁_end : g₁ (n₀ + 1 + n₁) = (k, U₀) := by
    simp only [g₁, show ¬ n₀ + 1 + n₁ ≤ n₀ by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, Nat.sub_self, hf₁0]
  have hlink2 : ((g₁ (n₀ + 1 + n₁)).2 ∩ (f₂ 0).2).Nonempty := by
    rw [hg₁_end, hf₂0]; exact ⟨u₀, hu₀, hu₀⟩
  let g := fun i ↦ if i ≤ n₀ + 1 + n₁ then g₁ i else f₂ (i - (n₀ + 1 + n₁ + 1))
  refine ⟨n₀ + 1 + n₁ + 1 + n₂, g, C.validChain_append hg₁_ch hch₂' hlink2, ?_, ?_⟩
  · simp [g, g₁, hf₀0]
  · simp only [g, show ¬ n₀ + 1 + n₁ + 1 + n₂ ≤ n₀ + 1 + n₁ by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]
    exact hz₂

/-- Lemma 4 (Core containment): If `j ≤ k` and a raw scale-`k` cluster `U₀ ∈ C.U k` intersects
a scale-`j` laminar closure `C.closure j W₀`, then `U₀ ⊆ C.closure j W₀`. -/
private lemma core_subset_of_inter_nonempty (C : ColorCoverData ρ) {j k : ℕ} (hjk : j ≤ k)
    {W₀ U₀ : Set V} (hU₀ : U₀ ∈ C.U k) (hne : (U₀ ∩ C.closure j W₀).Nonempty) :
    U₀ ⊆ C.closure j W₀ := by
  obtain ⟨z, hz1, hz2⟩ := hne
  exact (C.subset_closure hU₀).trans
    (C.closure_subset_of_le hjk hU₀ ⟨z, C.subset_closure hU₀ hz1, hz2⟩)

end ColorCoverData

/-- Finite geometric series tail bound for reversed exponents `γ ^ (b - k)` on `k ∈ [a, b]`. -/
private lemma sum_Ico_pow_sub_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (a b : ℕ) :
    ∑ k ∈ Finset.Ico a (b + 1), γ ^ (b - k) ≤ 1 / (1 - γ) := by
  have hbij : ∑ k ∈ Finset.Ico a (b + 1), γ ^ (b - k) =
      ∑ j ∈ Finset.range (b + 1 - a), γ ^ j := by
    refine Finset.sum_nbij' (fun k ↦ b - k) (fun j ↦ b - j) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_range]; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Ico]; omega
    · intro k hk
      rw [Finset.mem_Ico] at hk; omega
    · intro j hj
      rw [Finset.mem_range] at hj; omega
    · intro _ _; rfl
  rw [hbij, geom_sum_eq (ne_of_lt hγ1)]
  have h1g : 0 < 1 - γ := by linarith
  have hpow0 : 0 ≤ γ ^ (b + 1 - a) := pow_nonneg hγ0 _
  have heq : (γ ^ (b + 1 - a) - 1) / (γ - 1) = (1 - γ ^ (b + 1 - a)) / (1 - γ) := by
    have hne : γ - 1 ≠ 0 := by linarith
    have hne' : 1 - γ ≠ 0 := by linarith
    field_simp; ring
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith) h1g.le

end LaminarClosure

section TreeProductConstruction

/-- Given a connected Gromov `δG`-hyperbolic graph `(V, G)` with basepoint `o` whose visual chain
metric `visualDist hconn δG o` admits uniform multi-scale `m`-colored covers, constructs `m`
rooted real trees (`Metric.UltrametricTree`) in `Type u` and a quasi-isometric embedding of
`(V, G.dist)` into their `ℓ^∞` product. -/
theorem exists_treeProductData_of_hasColoredCovers {V : Type u} {G : SimpleGraph V}
    (hconn : G.Connected) (o : V) {δG m : ℕ} {D lam lam' : ℝ}
    (hHyp : @Metric.IsGromovHyperbolicWith (δG : ℝ) V hconn.metricSpace.toPseudoMetricSpace)
    (hCov : HasColoredCovers (visualDist hconn δG o) m D lam lam') :
    ∃ (L C : ℝ) (T : Fin m → Type u) (instT : ∀ j, MetricSpace (T j)),
      (∀ j, Nonempty (T j)) ∧
      (∀ j, @TauCeti.IsGeodesicSpace (T j) (instT j).toPseudoMetricSpace) ∧
      (∀ j, @Metric.IsGromovHyperbolicWith 0 (T j) (instT j).toPseudoMetricSpace) ∧
      ∃ f : V → ∀ j : Fin m, T j,
        @Metric.IsQuasiIsometricEmbedding V (∀ j : Fin m, T j)
          hconn.metricSpace.toPseudoMetricSpace
          (@pseudoMetricSpacePi (Fin m) T _ fun j ↦ (instT j).toPseudoMetricSpace) L C f := by
  classical
  let _ : MetricSpace V := hconn.metricSpace
  have hdist_eq : ∀ a b : V, Dist.dist a b = (G.dist a b : ℝ) := fun _ _ ↦ rfl
  let ρ : V → V → ℝ := visualDist hconn δG o
  have hρ_nonneg : ∀ a b, 0 ≤ ρ a b := visualDist_nonneg hconn δG o
  have hρ_self : ∀ a, ρ a a = 0 := visualDist_self hconn δG o
  have hρ_comm : ∀ a b, ρ a b = ρ b a := visualDist_comm hconn δG o
  have hρ_tri : ∀ a b c, ρ a c ≤ ρ a b + ρ b c := visualDist_triangle hconn δG o
  let A : ℕ := visualScale δG
  have hA_ge : 1 ≤ A := Nat.succ_le_of_lt (visualScale_pos δG)
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hCov.D_ge_one
  have hlam_pos : 0 < lam := hCov.lam_pos
  have hlam'_pos : 0 < lam' := hCov.lam'_pos
  let B : ℝ := max 4 (max (10 * D / lam) (max (4 * D / lam') (4 * D)))
  let L : ℕ := max 2 (Nat.ceil B)
  have hL_ge : 2 ≤ L := le_max_left 2 _
  have hB_le_L : B ≤ (L : ℝ) :=
    (Nat.le_ceil B).trans (by exact_mod_cast le_max_right 2 (Nat.ceil B))
  have hL_lt_pow : (L : ℝ) < (2 : ℝ) ^ L := by
    have hnat : L < 2 ^ L := Nat.lt_two_pow_self
    exact_mod_cast hnat
  have hB_lt_pow : B < (2 : ℝ) ^ L := lt_of_le_of_lt hB_le_L hL_lt_pow
  let γ : ℝ := (1 / 2 : ℝ) ^ L
  have hγ_pos : 0 < γ := by simp only [γ]; positivity
  have hγ_inv : γ = ((2 : ℝ) ^ L)⁻¹ := by simp only [γ, one_div, inv_pow]
  have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_max_left 4 _)
  have hγ_le_invB : γ ≤ B⁻¹ := by
    rw [hγ_inv]
    exact inv_anti₀ hB_pos hB_lt_pow.le
  have hγ_quarter : γ ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ B := le_max_left 4 _
    exact hγ_le_invB.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) h4)
  have hγ_lt_one : γ < 1 := lt_of_le_of_lt hγ_quarter (by norm_num)
  have hγ_sep : γ ≤ lam / (10 * D) := by
    have h1 : 10 * D / lam ≤ B := (le_max_left _ _).trans (le_max_right 4 _)
    have hpos : 0 < 10 * D / lam := by positivity
    calc γ ≤ B⁻¹ := hγ_le_invB
      _ ≤ (10 * D / lam)⁻¹ := inv_anti₀ hpos h1
      _ = lam / (10 * D) := inv_div _ _
  have hγ_leb : γ ≤ lam' / (4 * D) := by
    have h1 : 4 * D / lam' ≤ B :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right 4 _))
    have hpos : 0 < 4 * D / lam' := by positivity
    calc γ ≤ B⁻¹ := hγ_le_invB
      _ ≤ (4 * D / lam')⁻¹ := inv_anti₀ hpos h1
      _ = lam' / (4 * D) := inv_div _ _
  have hγ_diam : γ ≤ 1 / (4 * D) := by
    have h1 : 4 * D ≤ B :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right 4 _))
    have hpos : 0 < 4 * D := by positivity
    calc γ ≤ B⁻¹ := hγ_le_invB
      _ ≤ (4 * D)⁻¹ := inv_anti₀ hpos h1
      _ = 1 / (4 * D) := (one_div _).symm
  have hγ_pow_pos : ∀ k : ℕ, 0 < γ ^ k := fun k ↦ pow_pos hγ_pos k
  have hγ_pow_le_one : ∀ k : ℕ, γ ^ k ≤ 1 :=
    fun k ↦ pow_le_one₀ hγ_pos.le hγ_lt_one.le
  have hγ_pow_anti : ∀ {j k : ℕ}, j ≤ k → γ ^ k ≤ γ ^ j := fun hjk ↦
    pow_le_pow_of_le_one hγ_pos.le hγ_lt_one.le hjk
  let AL : ℕ := A * L
  have hAL_ge : 1 ≤ AL := by simp only [AL]; nlinarith
  have hAL_pos : (0 : ℝ) < (AL : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow_γ : ∀ k : ℕ,
      (2 : ℝ) ^ (-((AL * k : ℕ) : ℝ) / (A : ℝ)) = γ ^ k := by
    intro k
    have hexp : -((AL * k : ℕ) : ℝ) / (A : ℝ) = -((L * k : ℕ) : ℝ) := by
      simp only [AL, Nat.cast_mul]
      field_simp [hA_pos.ne']
    rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    simp only [γ, one_div, inv_pow, ← pow_mul]
  let Uraw : ℕ → Fin m → Set (Set V) := fun k ↦
    Classical.choose (hCov.exists_cover (γ ^ k) (hγ_pow_pos k) (hγ_pow_le_one k))
  have hUraw_spec : ∀ k,
      (∀ c W, W ∈ Uraw k c →
        W.Nonempty ∧ ∀ a ∈ W, ∀ b ∈ W, ρ a b ≤ D * γ ^ k) ∧
      (∀ c W₁, W₁ ∈ Uraw k c → ∀ W₂, W₂ ∈ Uraw k c → W₁ ≠ W₂ →
        ∀ a ∈ W₁, ∀ b ∈ W₂, lam * γ ^ k ≤ ρ a b) ∧
      (∀ x : V, ∃ c W, W ∈ Uraw k c ∧
        ∀ z : V, ρ x z < lam' * γ ^ k → z ∈ W) := fun k ↦
    Classical.choose_spec (hCov.exists_cover (γ ^ k) (hγ_pow_pos k) (hγ_pow_le_one k))
  let Cdat : Fin m → ColorCoverData ρ := fun c ↦
    { D := D, lam := lam, γ := γ, hD := hCov.D_ge_one, hlam := hlam_pos, hγ_pos := hγ_pos,
      hγ_quarter := hγ_quarter, hγ_sep := hγ_sep, U := fun k ↦ Uraw k c,
      hU_diam := fun k W hW ↦ (hUraw_spec k).1 c W hW,
      hU_sep := fun k W₁ h₁ W₂ h₂ hne ↦ (hUraw_spec k).2.1 c W₁ h₁ W₂ h₂ hne }
  let lamF : Fin m → ℕ → Set (Set V) := fun c k ↦ (Cdat c).laminar k
  have hlam_diam : ∀ c k W, W ∈ lamF c k →
      ∀ a ∈ W, ∀ b ∈ W, ρ a b ≤ 2 * D * γ ^ k := by
    intro c k W ⟨W₀, hW₀, hW⟩ a ha b hb
    subst hW
    exact (Cdat c).closure_diam hρ_self hρ_comm hρ_tri hW₀ ha hb
  have hlam_disj : ∀ c k W₁ W₂, W₁ ∈ lamF c k → W₂ ∈ lamF c k →
      (W₁ ∩ W₂).Nonempty → W₁ = W₂ := by
    intro c k W₁ W₂ ⟨U₁, _, h₁⟩ ⟨U₂, _, h₂⟩ hne
    subst h₁; subst h₂
    rw [(Cdat c).closure_eq_of_inter_nonempty hρ_self hρ_comm hρ_tri hne]
  have hlam_sub : ∀ c j k W' W, j ≤ k → W' ∈ lamF c j → W ∈ lamF c k →
      (W ∩ W').Nonempty → W ⊆ W' := by
    intro c j k W' W hjk ⟨W₀, _, hW'⟩ ⟨U₀, hU₀, hW⟩ hne
    subst hW'; subst hW
    exact (Cdat c).closure_subset_of_le hjk hU₀ hne
  have hlam_core : ∀ c j k W' U₀, j ≤ k → W' ∈ lamF c j → U₀ ∈ Uraw k c →
      (U₀ ∩ W').Nonempty → U₀ ⊆ W' := by
    intro c j k W' U₀ hjk ⟨W₀, _, hW'⟩ hU₀ hne
    subst hW'
    exact (Cdat c).core_subset_of_inter_nonempty hjk hU₀ hne
  let wSet : Fin m → ℕ → Set V → Set ℝ := fun c k W ↦
    {(1 : ℝ)} ∪ { r : ℝ | ∃ (j : ℕ) (W' : Set V) (z y : V),
      j < k ∧ W' ∈ lamF c j ∧ W ⊆ W' ∧ z ∈ W ∧ y ∉ W' ∧
      r = min 1 (2 * ρ z y / (lam' * γ ^ k)) }
  let w : Fin m → ℕ → Set V → ℝ := fun c k W ↦ sInf (wSet c k W)
  have hw_bdd : ∀ c k W, BddBelow (wSet c k W) := by
    intro c k W
    refine ⟨0, ?_⟩
    rintro r (rfl | ⟨j, W', z, y, -, -, -, -, -, rfl⟩)
    · norm_num
    · exact le_min zero_le_one (div_nonneg (by linarith [hρ_nonneg z y])
        (mul_pos hlam'_pos (hγ_pow_pos k)).le)
  have hw_nonneg : ∀ c k W, 0 ≤ w c k W := fun c k W ↦
    le_csInf ⟨1, Or.inl rfl⟩ (hw_bdd c k W).choose_spec |> fun _ ↦
      le_csInf ⟨1, Or.inl rfl⟩ (by
        rintro r (rfl | ⟨j, W', z, y, -, -, -, -, -, rfl⟩)
        · norm_num
        · exact le_min zero_le_one (div_nonneg (by linarith [hρ_nonneg z y])
            (mul_pos hlam'_pos (hγ_pow_pos k)).le))
  have hw_le_one : ∀ c k W, w c k W ≤ 1 := fun c k W ↦
    csInf_le (hw_bdd c k W) (Or.inl rfl)
  have hw_le_ratio : ∀ {c k W j W' z y}, j < k → W' ∈ lamF c j → W ⊆ W' →
      z ∈ W → y ∉ W' → w c k W ≤ 2 * ρ z y / (lam' * γ ^ k) := by
    intro c k W j W' z y hjk hW' hsub hz hy
    have hmem : min 1 (2 * ρ z y / (lam' * γ ^ k)) ∈ wSet c k W :=
      Or.inr ⟨j, W', z, y, hjk, hW', hsub, hz, hy, rfl⟩
    exact (csInf_le (hw_bdd c k W) hmem).trans (min_le_right _ _)
  have hw_eq_one : ∀ {c k W},
      (∀ j W' z y, j < k → W' ∈ lamF c j → W ⊆ W' → z ∈ W → y ∉ W' →
        (1 / 2 : ℝ) * lam' * γ ^ k ≤ ρ z y) → w c k W = 1 := by
    intro c k W hall
    refine le_antisymm (hw_le_one c k W) (le_csInf ⟨1, Or.inl rfl⟩ ?_)
    rintro r (rfl | ⟨j, W', z, y, hjk, hW', hsub, hz, hy, rfl⟩)
    · exact le_rfl
    · refine le_min le_rfl ?_
      have hden : 0 < lam' * γ ^ k := mul_pos hlam'_pos (hγ_pow_pos k)
      rw [one_le_div hden]
      linarith [hall j W' z y hjk hW' hsub hz hy]
  let t : V → ℕ := fun x ↦ G.dist o x / AL
  have ht_mul_le : ∀ x : V, AL * t x ≤ G.dist o x := fun x ↦ Nat.mul_div_le (G.dist o x) AL
  have ht_lt_mul : ∀ x : V, G.dist o x < AL * (t x + 1) := fun x ↦ by
    have h := Nat.lt_mul_div_succ (G.dist o x) (by omega : 0 < AL)
    simpa only [t, Nat.mul_comm] using h
  let hasCl : Fin m → ℕ → V → Prop := fun c k x ↦ ∃ W ∈ lamF c k, x ∈ W
  let wt : Fin m → ℕ → V → ℝ :=
    fun c k x ↦ if h : hasCl c k x then w c k h.choose else 0
  have hwt_eq : ∀ {c k x W}, W ∈ lamF c k → x ∈ W → wt c k x = w c k W := by
    intro c k x W hW hx
    have hcl : hasCl c k x := ⟨W, hW, hx⟩
    simp only [wt, hcl, ↓reduceDIte]
    have heq : hcl.choose = W :=
      hlam_disj c k hcl.choose W hcl.choose_spec.1 hW ⟨x, hcl.choose_spec.2, hx⟩
    rw [heq]
  have hwt_zero : ∀ {c k x}, ¬ hasCl c k x → wt c k x = 0 := fun h ↦ by
    simp only [wt, h, ↓reduceDIte]
  have hwt_nonneg : ∀ c k x, 0 ≤ wt c k x := fun c k x ↦ by
    by_cases h : hasCl c k x
    · simp only [wt, h, ↓reduceDIte]; exact hw_nonneg c k _
    · simp only [wt, h, ↓reduceDIte]; exact le_rfl
  have hwt_le_one : ∀ c k x, wt c k x ≤ 1 := fun c k x ↦ by
    by_cases h : hasCl c k x
    · simp only [wt, h, ↓reduceDIte]; exact hw_le_one c k _
    · simp only [wt, h, ↓reduceDIte]; exact zero_le_one
  let sameAt : Fin m → ℕ → V → V → Prop := fun c k x y ↦
    k ≤ t x ∧ k ≤ t y ∧ ∀ W ∈ lamF c k, x ∈ W ↔ y ∈ W
  have hsame_symm : ∀ c k x y, sameAt c k x y ↔ sameAt c k y x := fun c k x y ↦
    ⟨fun ⟨hx, hy, h⟩ ↦ ⟨hy, hx, fun W hW ↦ (h W hW).symm⟩,
     fun ⟨hy, hx, h⟩ ↦ ⟨hx, hy, fun W hW ↦ (h W hW).symm⟩⟩
  have hsame_trans : ∀ c k x y z, sameAt c k x y → sameAt c k y z → sameAt c k x z :=
    fun c k x y z hxy hyz ↦
      ⟨hxy.1, hyz.2.1, fun W hW ↦ (hxy.2.2 W hW).trans (hyz.2.2 W hW)⟩
  have hwt_eq_of_same : ∀ {c k x y}, sameAt c k x y → wt c k x = wt c k y := by
    intro c k x y hxy
    by_cases hx : hasCl c k x
    · obtain ⟨W, hW, hxW⟩ := hx
      have hyW : y ∈ W := (hxy.2.2 W hW).mp hxW
      rw [hwt_eq hW hxW, hwt_eq hW hyW]
    · have hy : ¬ hasCl c k y := fun ⟨W, hW, hyW⟩ ↦ hx ⟨W, hW, (hxy.2.2 W hW).mpr hyW⟩
      rw [hwt_zero hx, hwt_zero hy]
  have hex_not_same : ∀ c x y, ∃ k, ¬ sameAt c k x y := fun c x y ↦
    ⟨t x + 1, fun h ↦ by have := h.1; omega⟩
  let K : Fin m → V → V → ℕ := fun c x y ↦ Nat.find (hex_not_same c x y)
  have hK_le_left : ∀ c x y, K c x y ≤ t x + 1 := fun c x y ↦
    Nat.find_min' (hex_not_same c x y) (fun h ↦ by have := h.1; omega)
  have hK_le_right : ∀ c x y, K c x y ≤ t y + 1 := fun c x y ↦
    Nat.find_min' (hex_not_same c x y) (fun h ↦ by have := h.2.1; omega)
  have hK_comm : ∀ c x y, K c x y = K c y x := fun c x y ↦ by
    refine le_antisymm ?_ ?_
    · exact Nat.find_min' (hex_not_same c x y)
        (mt (hsame_symm c _ x y).mp (Nat.find_spec (hex_not_same c y x)))
    · exact Nat.find_min' (hex_not_same c y x)
        (mt (hsame_symm c _ y x).mp (Nat.find_spec (hex_not_same c x y)))
  have hK_self : ∀ c x, K c x x = t x + 1 := fun c x ↦ by
    refine le_antisymm (hK_le_left c x x) ?_
    by_contra hlt
    have hle : K c x x ≤ t x := by omega
    exact Nat.find_spec (hex_not_same c x x) ⟨hle, hle, fun _ _ ↦ Iff.rfl⟩
  have hsame_of_lt_K : ∀ {c k x y}, k < K c x y → sameAt c k x y := fun {c _ x y} hk ↦
    not_not.mp (Nat.find_min (hex_not_same c x y) hk)
  have hnot_same_K : ∀ c x y, ¬ sameAt c (K c x y) x y := fun c x y ↦
    Nat.find_spec (hex_not_same c x y)
  have hmin_K_le : ∀ c x y z, min (K c x y) (K c y z) ≤ K c x z := by
    intro c x y z
    by_contra hlt
    have hlt1 : K c x z < K c x y := lt_of_lt_of_le (not_le.mp hlt) (min_le_left _ _)
    have hlt2 : K c x z < K c y z := lt_of_lt_of_le (not_le.mp hlt) (min_le_right _ _)
    exact hnot_same_K c x z
      (hsame_trans c _ x y z (hsame_of_lt_K hlt1) (hsame_of_lt_K hlt2))
  let treeData : Fin m → Metric.UltrametricOverlap V := fun c ↦
    { depth := fun x ↦ ∑ k ∈ Finset.range (t x + 1), wt c k x
      overlap := fun x y ↦ ∑ k ∈ Finset.range (K c x y), wt c k x
      overlap_nonneg := fun x y ↦ Finset.sum_nonneg fun k _ ↦ hwt_nonneg c k x
      overlap_comm := fun x y ↦ by
        rw [hK_comm c x y]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k < K c x y := by rw [hK_comm c x y]; exact Finset.mem_range.mp hk
        exact hwt_eq_of_same (hsame_of_lt_K hlt)
      overlap_self := fun x ↦ by simp only [hK_self c x]
      overlap_le_left := fun x y ↦
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hK_le_left c x y))
          fun k _ _ ↦ hwt_nonneg c k x
      min_le_overlap := fun x y z ↦ by
        have hmin := hmin_K_le c x y z
        rcases le_total (K c x y) (K c y z) with hle | hle
        · rw [min_eq_left hle] at hmin
          exact (min_le_left _ _).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmin)
              fun k _ _ ↦ hwt_nonneg c k x)
        · rw [min_eq_right hle] at hmin
          have heq : ∑ k ∈ Finset.range (K c y z), wt c k y =
              ∑ k ∈ Finset.range (K c y z), wt c k x := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hlt : k < K c x y := lt_of_lt_of_le (Finset.mem_range.mp hk) hle
            exact (hwt_eq_of_same (hsame_of_lt_K hlt)).symm
          exact (min_le_right _ _).trans (by
            rw [heq]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmin)
              fun k _ _ ↦ hwt_nonneg c k x) }
  let T : Fin m → Type u := fun c ↦ Metric.UltrametricTree (treeData c)
  let instT : ∀ c, MetricSpace (T c) := fun c ↦ Metric.UltrametricTree.metricSpace (treeData c)
  let f : V → ∀ c : Fin m, T c := fun x c ↦ Metric.UltrametricTree.embed (treeData c) x
  have hdist_coord : ∀ c x y,
      @Dist.dist (T c) (instT c).toDist (f x c) (f y c) =
        (∑ k ∈ Finset.Ico (K c x y) (t x + 1), wt c k x) +
        (∑ k ∈ Finset.Ico (K c x y) (t y + 1), wt c k y) := by
    intro c x y
    rw [Metric.UltrametricTree.dist_embed (treeData c) x y]
    have hx_split : (treeData c).depth x =
        (treeData c).overlap x y + ∑ k ∈ Finset.Ico (K c x y) (t x + 1), wt c k x :=
      (Finset.sum_range_add_sum_Ico (fun k ↦ wt c k x) (hK_le_left c x y)).symm
    have hy_split : (treeData c).depth y =
        (treeData c).overlap y x + ∑ k ∈ Finset.Ico (K c x y) (t y + 1), wt c k y := by
      have h1 := (Finset.sum_range_add_sum_Ico (fun k ↦ wt c k y) (hK_le_right c x y)).symm
      simpa only [treeData, hK_comm c y x] using h1
    have hcomm_ov : (treeData c).overlap y x = (treeData c).overlap x y :=
      (treeData c).overlap_comm y x
    linarith
  -- Step A: Lipschitz upper bound on graph edges and walk induction
  let L_edge : ℝ := 2 + 8 / (lam' * (1 - γ))
  have h1γ_pos : 0 < 1 - γ := by linarith
  have hL_edge_ge : 1 ≤ L_edge := by
    have : 0 ≤ 8 / (lam' * (1 - γ)) := by positivity
    simp only [L_edge]; linarith
  have hρ_adj : ∀ {x y : V}, G.Adj x y → ρ x y ≤ 2 * γ ^ (t x) := by
    intro x y hadj
    have hdxy : G.dist x y ≤ 1 :=
      (G.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)).trans (by simp)
    have htri : G.dist o x ≤ G.dist o y + G.dist x y := by
      have h := dist_triangle o y x
      rw [hdist_eq, hdist_eq, hdist_eq, SimpleGraph.dist_comm (u := y) (v := x)] at h
      exact_mod_cast h
    have hgp : ((AL * t x : ℕ) : ℝ) - 1 ≤ Metric.gromovProduct o x y := by
      rw [Metric.gromovProduct_eq, hdist_eq, hdist_eq, hdist_eq]
      have htx_le : ((AL * t x : ℕ) : ℝ) ≤ (G.dist o x : ℝ) := by exact_mod_cast ht_mul_le x
      have hd1 : (G.dist x y : ℝ) ≤ 1 := by exact_mod_cast hdxy
      have htr : (G.dist o x : ℝ) ≤ (G.dist o y : ℝ) + (G.dist x y : ℝ) := by
        exact_mod_cast htri
      linarith
    have h1 := visualDist_le_rpow hconn δG o x y
    have h2 : (2 : ℝ) ^ (-(Metric.gromovProduct o x y) / (A : ℝ)) ≤
        (2 : ℝ) ^ ((1 - ((AL * t x : ℕ) : ℝ)) / (A : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      exact div_le_div_of_nonneg_right (by linarith) hA_pos.le
    have hsplit : (2 : ℝ) ^ ((1 - ((AL * t x : ℕ) : ℝ)) / (A : ℝ)) =
        (2 : ℝ) ^ ((1 : ℝ) / (A : ℝ)) *
          (2 : ℝ) ^ (-((AL * t x : ℕ) : ℝ) / (A : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1; ring
    have h2A : (2 : ℝ) ^ ((1 : ℝ) / (A : ℝ)) ≤ 2 := by
      calc (2 : ℝ) ^ ((1 : ℝ) / (A : ℝ))
          ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (div_le_one_of_le₀ (by exact_mod_cast hA_ge) hA_pos.le)
        _ = 2 := Real.rpow_one 2
    calc ρ x y
        ≤ (2 : ℝ) ^ (-(Metric.gromovProduct o x y) / (A : ℝ)) := h1
      _ ≤ (2 : ℝ) ^ ((1 - ((AL * t x : ℕ) : ℝ)) / (A : ℝ)) := h2
      _ = (2 : ℝ) ^ ((1 : ℝ) / (A : ℝ)) * γ ^ (t x) := by rw [hsplit, hrpow_γ (t x)]
      _ ≤ 2 * γ ^ (t x) := mul_le_mul_of_nonneg_right h2A (hγ_pow_pos (t x)).le
  have hsum_adj_side : ∀ {c : Fin m} {x y : V} {k₀ : ℕ} {W₀ : Set V},
      G.Adj x y → k₀ ≤ t x → W₀ ∈ lamF c k₀ → x ∈ W₀ → y ∉ W₀ →
      ∑ k ∈ Finset.Ico k₀ (t x + 1), wt c k x ≤ 1 + 4 / (lam' * (1 - γ)) := by
    intro c x y k₀ W₀ hadj hk₀ hW₀ hxW hyW
    have hsplit : ∑ k ∈ Finset.Ico k₀ (t x + 1), wt c k x =
        wt c k₀ x + ∑ k ∈ Finset.Ico (k₀ + 1) (t x + 1), wt c k x :=
      Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    rw [hsplit]
    have htail : ∑ k ∈ Finset.Ico (k₀ + 1) (t x + 1), wt c k x ≤
        (4 / lam') * ∑ k ∈ Finset.Ico (k₀ + 1) (t x + 1), γ ^ (t x - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      by_cases hcl : hasCl c k x
      · obtain ⟨W, hW, hxW'⟩ := hcl
        rw [hwt_eq hW hxW']
        have hsubW : W ⊆ W₀ := hlam_sub c k₀ k W₀ W (by omega) hW₀ hW ⟨x, hxW', hxW⟩
        have hrat := hw_le_ratio (by omega : k₀ < k) hW₀ hsubW hxW' hyW
        have hρ := hρ_adj hadj
        have hpow_eq : γ ^ (t x) = γ ^ k * γ ^ (t x - k) := by
          rw [← pow_add]; congr 1; omega
        have hden : 0 < lam' * γ ^ k := mul_pos hlam'_pos (hγ_pow_pos k)
        calc w c k W
            ≤ 2 * ρ x y / (lam' * γ ^ k) := hrat
          _ ≤ 2 * (2 * γ ^ (t x)) / (lam' * γ ^ k) :=
              div_le_div_of_nonneg_right (by linarith) hden.le
          _ = 4 / lam' * γ ^ (t x - k) := by
              rw [hpow_eq]
              have hgk : γ ^ k ≠ 0 := (hγ_pow_pos k).ne'
              have hlp : lam' ≠ 0 := hlam'_pos.ne'
              field_simp; ring
      · rw [hwt_zero hcl]
        positivity
    have hgeom := sum_Ico_pow_sub_le hγ_pos.le hγ_lt_one (k₀ + 1) (t x)
    have htail2 : (4 / lam') * ∑ k ∈ Finset.Ico (k₀ + 1) (t x + 1), γ ^ (t x - k) ≤
        4 / (lam' * (1 - γ)) := by
      calc (4 / lam') * ∑ k ∈ Finset.Ico (k₀ + 1) (t x + 1), γ ^ (t x - k)
          ≤ (4 / lam') * (1 / (1 - γ)) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 4 / (lam' * (1 - γ)) := by rw [div_mul_div_comm, mul_one]
    linarith [hwt_le_one c k₀ x]
  have hsum_adj_other : ∀ {c : Fin m} {x y : V} {k₀ : ℕ} {W₀ : Set V},
      G.Adj x y → k₀ ≤ t y → W₀ ∈ lamF c k₀ → x ∈ W₀ → y ∉ W₀ →
      ∑ k ∈ Finset.Ico k₀ (t y + 1), wt c k y ≤ 1 + 4 / (lam' * (1 - γ)) := by
    intro c x y k₀ W₀ hadj hk₀ hW₀ hxW hyW
    let Ty : Finset ℕ := (Finset.Ico k₀ (t y + 1)).filter (fun k ↦ hasCl c k y)
    by_cases hTy : Ty.Nonempty
    · let k₁ : ℕ := Ty.min' hTy
      have hk₁_mem := Finset.mem_filter.mp (Finset.min'_mem Ty hTy)
      have hk₁_ico := Finset.mem_Ico.mp hk₁_mem.1
      obtain ⟨W₁, hW₁, hyW₁⟩ := hk₁_mem.2
      have hx_not_W₁ : x ∉ W₁ := by
        intro hxW₁
        have hsub1 : W₁ ⊆ W₀ :=
          hlam_sub c k₀ k₁ W₀ W₁ hk₁_ico.1 hW₀ hW₁ ⟨x, hxW₁, hxW⟩
        exact hyW (hsub1 hyW₁)
      have hzero_pref : ∑ k ∈ Finset.Ico k₀ k₁, wt c k y = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        refine hwt_zero fun hcl ↦ ?_
        have hmem_k : k ∈ Ty :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk.1, by omega⟩, hcl⟩
        have := Finset.min'_le Ty k hmem_k
        omega
      have hsplit : ∑ k ∈ Finset.Ico k₀ (t y + 1), wt c k y =
          (∑ k ∈ Finset.Ico k₀ k₁, wt c k y) +
          (∑ k ∈ Finset.Ico k₁ (t y + 1), wt c k y) :=
        (Finset.sum_Ico_consecutive (fun k ↦ wt c k y) hk₁_ico.1 (by omega)).symm
      rw [hsplit, hzero_pref, zero_add]
      exact hsum_adj_side hadj.symm (by omega) hW₁ hyW₁ hx_not_W₁
    · have hzero : ∑ k ∈ Finset.Ico k₀ (t y + 1), wt c k y = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ hwt_zero fun hcl ↦
          hTy ⟨k, Finset.mem_filter.mpr ⟨hk, hcl⟩⟩
      rw [hzero]; positivity
  have hcoord_adj : ∀ c {x y : V}, G.Adj x y →
      @Dist.dist (T c) (instT c).toDist (f x c) (f y c) ≤ L_edge := by
    intro c x y hadj
    rw [hdist_coord c x y]
    have hdxy : G.dist x y ≤ 1 :=
      (G.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)).trans (by simp)
    have htx_le : t x ≤ t y + 1 := by
      have htri : G.dist o x ≤ G.dist o y + 1 := by
        have h := dist_triangle o y x
        rw [hdist_eq, hdist_eq, hdist_eq, SimpleGraph.dist_comm (u := y) (v := x)] at h
        have h1 : G.dist o x ≤ G.dist o y + G.dist x y := by exact_mod_cast h
        omega
      have h1 : AL * t x ≤ G.dist o x := ht_mul_le x
      have h2 : G.dist o y < AL * (t y + 1) := ht_lt_mul y
      have h3 : AL * t x < AL * (t y + 2) := by nlinarith
      have h4 : t x < t y + 2 := Nat.lt_of_mul_lt_mul_left h3
      omega
    have hty_le : t y ≤ t x + 1 := by
      have htri : G.dist o y ≤ G.dist o x + 1 := by
        have h := dist_triangle o x y
        rw [hdist_eq, hdist_eq, hdist_eq] at h
        have h1 : G.dist o y ≤ G.dist o x + G.dist x y := by exact_mod_cast h
        omega
      have h1 : AL * t y ≤ G.dist o y := ht_mul_le y
      have h2 : G.dist o x < AL * (t x + 1) := ht_lt_mul x
      have h3 : AL * t y < AL * (t x + 2) := by nlinarith
      have h4 : t y < t x + 2 := Nat.lt_of_mul_lt_mul_left h3
      omega
    by_cases hKx : K c x y ≤ t x
    · by_cases hKy : K c x y ≤ t y
      · have hnot := hnot_same_K c x y
        have hdiff : ∃ W₀ ∈ lamF c (K c x y),
            (x ∈ W₀ ∧ y ∉ W₀) ∨ (y ∈ W₀ ∧ x ∉ W₀) := by
          by_contra hall
          push Not at hall
          refine hnot ⟨hKx, hKy, fun W hW ↦ ⟨fun hxW ↦ ?_, fun hyW ↦ ?_⟩⟩
          · exact (hall W hW).1 hxW
          · exact (hall W hW).2 hyW
        obtain ⟨W₀, hW₀, ⟨hxW, hyW⟩ | ⟨hyW, hxW⟩⟩ := hdiff
        · have hx_bd := hsum_adj_side hadj hKx hW₀ hxW hyW
          have hy_bd := hsum_adj_other hadj hKy hW₀ hxW hyW
          have h8 : 4 / (lam' * (1 - γ)) + 4 / (lam' * (1 - γ)) = 8 / (lam' * (1 - γ)) := by ring
          simp only [L_edge]; linarith
        · have hy_bd := hsum_adj_side hadj.symm hKy hW₀ hyW hxW
          have hx_bd := hsum_adj_other hadj.symm hKx hW₀ hyW hxW
          have h8 : 4 / (lam' * (1 - γ)) + 4 / (lam' * (1 - γ)) = 8 / (lam' * (1 - γ)) := by ring
          simp only [L_edge]; linarith
      · have hK_eq : K c x y = t y + 1 := by have := hK_le_right c x y; omega
        have hy0 : ∑ k ∈ Finset.Ico (K c x y) (t y + 1), wt c k y = 0 := by
          rw [hK_eq, Finset.Ico_self, Finset.sum_empty]
        have hx1 : ∑ k ∈ Finset.Ico (K c x y) (t x + 1), wt c k x ≤ 1 := by
          have htx_eq : t x = t y + 1 := by omega
          rw [hK_eq, htx_eq, Nat.Ico_succ_singleton, Finset.sum_singleton]
          exact hwt_le_one c (t y + 1) x
        have hpos : 0 ≤ 8 / (lam' * (1 - γ)) := by positivity
        simp only [L_edge]; linarith
    · have hK_eq : K c x y = t x + 1 := by have := hK_le_left c x y; omega
      have hx0 : ∑ k ∈ Finset.Ico (K c x y) (t x + 1), wt c k x = 0 := by
        rw [hK_eq, Finset.Ico_self, Finset.sum_empty]
      have hy1 : ∑ k ∈ Finset.Ico (K c x y) (t y + 1), wt c k y ≤ 1 := by
        by_cases hty_eq : t y = t x + 1
        · rw [hK_eq, hty_eq, Nat.Ico_succ_singleton, Finset.sum_singleton]
          exact hwt_le_one c (t x + 1) y
        · have hle : t y + 1 ≤ K c x y := by omega
          rw [Finset.Ico_eq_empty_of_le hle, Finset.sum_empty]; exact zero_le_one
      have hpos : 0 ≤ 8 / (lam' * (1 - γ)) := by positivity
      simp only [L_edge]; linarith
  have hcoord_walk : ∀ (c : Fin m) {x y : V} (p : G.Walk x y),
      @Dist.dist (T c) (instT c).toDist (f x c) (f y c) ≤ L_edge * (p.length : ℝ) := by
    intro c x y p
    let _ : MetricSpace (T c) := instT c
    induction p with
    | nil => simp
    | @cons u v w hadj rest ih =>
      have htri := dist_triangle (f u c) (f v c) (f w c)
      have hedge := hcoord_adj c hadj
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  have hcoord_lip : ∀ c x y,
      @Dist.dist (T c) (instT c).toDist (f x c) (f y c) ≤ L_edge * (G.dist x y : ℝ) := by
    intro c x y
    obtain ⟨p, hp⟩ := hconn.exists_isGeodesic x y
    have h := hcoord_walk c p
    rwa [hp] at h
  -- Step B: Coarse lower bound on the sum over all colors
  have hsum_lower : ∀ x y : V,
      (G.dist x y : ℝ) / (AL : ℝ) - 2 * (m : ℝ) - 4 ≤
        ∑ c : Fin m, @Dist.dist (T c) (instT c).toDist (f x c) (f y c) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      have hnn : 0 ≤ ∑ c : Fin m, @Dist.dist (T c) (instT c).toDist (f x c) (f x c) :=
        Finset.sum_nonneg fun c _ ↦ by
          let _ : MetricSpace (T c) := instT c
          exact dist_nonneg
      rw [SimpleGraph.dist_self, Nat.cast_zero, zero_div]
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    · let g : ℕ := Nat.floor (Metric.gromovProduct o x y / (AL : ℝ))
      have hgp0 : 0 ≤ Metric.gromovProduct o x y := Metric.gromovProduct_nonneg o x y
      have hg_le : (g : ℝ) ≤ Metric.gromovProduct o x y / (AL : ℝ) :=
        Nat.floor_le (div_nonneg hgp0 hAL_pos.le)
      have hlt_g1 : Metric.gromovProduct o x y / (AL : ℝ) < (g : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hgp_lt : Metric.gromovProduct o x y < ((AL * (g + 1) : ℕ) : ℝ) := by
        have h1 : Metric.gromovProduct o x y < (AL : ℝ) * ((g : ℝ) + 1) := by
          linarith [(div_lt_iff₀ hAL_pos).mp hlt_g1]
        simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using h1
      have hρ_gt : (1 / 2 : ℝ) * γ ^ (g + 1) < ρ x y := by
        have hpow_lt : (2 : ℝ) ^ (-((AL * (g + 1) : ℕ) : ℝ) / (A : ℝ)) <
            (2 : ℝ) ^ (-(Metric.gromovProduct o x y) / (A : ℝ)) := by
          refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
          exact div_lt_div_of_pos_right (by linarith) hA_pos
        rw [hrpow_γ (g + 1)] at hpow_lt
        have hhalf := half_rpow_le_visualDist_of_ne hconn hHyp o hxy
        linarith
      let k₀ : ℕ := g + 2
      have hno_both : ∀ c k W, k₀ ≤ k → W ∈ lamF c k → x ∈ W → y ∉ W := by
        intro c k W hk hW hxW hyW
        have hdiam := hlam_diam c k W hW x hxW y hyW
        have hgk : γ ^ k ≤ γ ^ (g + 2) := hγ_pow_anti hk
        have h2Dg : 2 * D * γ ≤ 1 / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * D)).mp hγ_diam
          linarith
        have hpow2 : γ ^ (g + 2) = γ ^ (g + 1) * γ := pow_succ γ (g + 1)
        have hbound : 2 * D * γ ^ k ≤ (1 / 2 : ℝ) * γ ^ (g + 1) := by
          calc 2 * D * γ ^ k
              ≤ 2 * D * γ ^ (g + 2) := mul_le_mul_of_nonneg_left hgk (by positivity)
            _ = (2 * D * γ) * γ ^ (g + 1) := by rw [hpow2]; ring
            _ ≤ (1 / 2 : ℝ) * γ ^ (g + 1) :=
                mul_le_mul_of_nonneg_right h2Dg (hγ_pow_pos (g + 1)).le
        linarith
      have hside : ∀ (u v : V),
          (∀ c k W, k₀ ≤ k → W ∈ lamF c k → u ∈ W → v ∉ W) →
          ∀ c : Fin m,
            let Su : Finset ℕ := (Finset.Ico k₀ (t u + 1)).filter
              (fun k ↦ ∃ U₀ ∈ Uraw k c, ∀ z, ρ u z < lam' * γ ^ k → z ∈ U₀)
            (Su.card : ℝ) - 1 ≤ ∑ k ∈ Finset.Ico (K c u v) (t u + 1), wt c k u := by
        intro u v hsep_uv c Su
        by_cases hcard : Su.card ≤ 1
        · have hle0 : (Su.card : ℝ) - 1 ≤ 0 := by
            have : (Su.card : ℝ) ≤ 1 := by exact_mod_cast hcard
            linarith
          exact hle0.trans (Finset.sum_nonneg fun k _ ↦ hwt_nonneg c k u)
        · have hSu_ne : Su.Nonempty := Finset.card_pos.mp (by omega)
          have hmemSu_cl : ∀ k ∈ Su, hasCl c k u := by
            intro k hk
            obtain ⟨U₀, hU₀, hball⟩ := (Finset.mem_filter.mp hk).2
            have huU₀ : u ∈ U₀ :=
              hball u (by rw [hρ_self]; exact mul_pos hlam'_pos (hγ_pow_pos k))
            exact ⟨(Cdat c).closure k U₀, ⟨U₀, hU₀, rfl⟩,
              (Cdat c).subset_closure hU₀ huU₀⟩
          have hK_le_Su : ∀ k ∈ Su, K c u v ≤ k := by
            intro k hk
            have hk_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
            obtain ⟨W, hW, huW⟩ := hmemSu_cl k hk
            have hvW : v ∉ W := hsep_uv c k W hk_ico.1 hW huW
            exact Nat.find_min' (hex_not_same c u v)
              (fun hsame ↦ hvW ((hsame.2.2 W hW).mp huW))
          let kmax : ℕ := Su.max' hSu_ne
          have hkmax_mem : kmax ∈ Su := Finset.max'_mem Su hSu_ne
          have hkmax_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hkmax_mem).1
          let S' : Finset ℕ := Su.erase kmax
          have hS'_card : S'.card = Su.card - 1 := Finset.card_erase_of_mem hkmax_mem
          let nextSet : ℕ → Finset ℕ := fun k ↦
            (Finset.Ico (k + 1) (t u + 1)).filter (fun r ↦ hasCl c r u)
          have hnext_ne : ∀ k ∈ S', (nextSet k).Nonempty := by
            intro k hk
            have hk_Su : k ∈ Su := Finset.mem_of_mem_erase hk
            have hk_ne : k ≠ kmax := (Finset.mem_erase.mp hk).1
            have hk_le : k ≤ kmax := Finset.le_max' Su k hk_Su
            refine ⟨kmax, Finset.mem_filter.mpr
              ⟨Finset.mem_Ico.mpr ⟨by omega, hkmax_ico.2⟩, hmemSu_cl kmax hkmax_mem⟩⟩
          let nxt : ℕ → ℕ := fun k ↦
            if h : (nextSet k).Nonempty then (nextSet k).min' h else 0
          have hnxt_mem : ∀ k ∈ S', nxt k ∈ nextSet k := fun k hk ↦ by
            simp only [nxt, hnext_ne k hk, ↓reduceDIte]
            exact Finset.min'_mem _ _
          have hnxt_min : ∀ k ∈ S', ∀ r ∈ nextSet k, nxt k ≤ r := fun k hk r hr ↦ by
            simp only [nxt, hnext_ne k hk, ↓reduceDIte]
            exact Finset.min'_le _ r hr
          have hnxt_ico : ∀ k ∈ S', nxt k ∈ Finset.Ico (K c u v) (t u + 1) := by
            intro k hk
            have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp (hnxt_mem k hk)).1
            have h2 := hK_le_Su k (Finset.mem_of_mem_erase hk)
            exact Finset.mem_Ico.mpr ⟨by omega, h1.2⟩
          have hnxt_inj : Set.InjOn nxt (S' : Set ℕ) := by
            intro k₁ hk₁ k₂ hk₂ heq
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hk₂_ico := Finset.mem_Ico.mp
                (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk₂)).1
              have hk₂_in : k₂ ∈ nextSet k₁ := Finset.mem_filter.mpr
                ⟨Finset.mem_Ico.mpr ⟨by omega, hk₂_ico.2⟩,
                  hmemSu_cl k₂ (Finset.mem_of_mem_erase hk₂)⟩
              have hle1 : nxt k₁ ≤ k₂ := hnxt_min k₁ hk₁ k₂ hk₂_in
              have hgt2 : k₂ + 1 ≤ nxt k₂ :=
                (Finset.mem_Ico.mp (Finset.mem_filter.mp (hnxt_mem k₂ hk₂)).1).1
              omega
            · have hk₁_ico := Finset.mem_Ico.mp
                (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk₁)).1
              have hk₁_in : k₁ ∈ nextSet k₂ := Finset.mem_filter.mpr
                ⟨Finset.mem_Ico.mpr ⟨by omega, hk₁_ico.2⟩,
                  hmemSu_cl k₁ (Finset.mem_of_mem_erase hk₁)⟩
              have hle2 : nxt k₂ ≤ k₁ := hnxt_min k₂ hk₂ k₁ hk₁_in
              have hgt1 : k₁ + 1 ≤ nxt k₁ :=
                (Finset.mem_Ico.mp (Finset.mem_filter.mp (hnxt_mem k₁ hk₁)).1).1
              omega
          have hnxt_wt : ∀ k ∈ S', wt c (nxt k) u = 1 := by
            intro k hk
            have hk_Su : k ∈ Su := Finset.mem_of_mem_erase hk
            obtain ⟨U₀, hU₀, hball⟩ := (Finset.mem_filter.mp hk_Su).2
            have hmem_n := Finset.mem_filter.mp (hnxt_mem k hk)
            have hn_ico := Finset.mem_Ico.mp hmem_n.1
            obtain ⟨W, hW, huW⟩ := hmem_n.2
            rw [hwt_eq hW huW]
            refine hw_eq_one fun j W' z y hj_lt hW' hsub hzW hyW' ↦ ?_
            have hj_le_k : j ≤ k := by
              by_contra hgt
              have hj_in : j ∈ nextSet k := Finset.mem_filter.mpr
                ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ⟨W', hW', hsub huW⟩⟩
              have := hnxt_min k hk j hj_in
              omega
            have huU₀ : u ∈ U₀ :=
              hball u (by rw [hρ_self]; exact mul_pos hlam'_pos (hγ_pow_pos k))
            have hU₀_sub : U₀ ⊆ W' :=
              hlam_core c j k W' U₀ hj_le_k hW' hU₀ ⟨u, huU₀, hsub huW⟩
            have hρ_uy : lam' * γ ^ k ≤ ρ u y := by
              by_contra hlt; push Not at hlt
              exact hyW' (hU₀_sub (hball y hlt))
            have hρ_uz : ρ u z ≤ (1 / 2 : ℝ) * lam' * γ ^ k := by
              have hd := hlam_diam c (nxt k) W hW u huW z hzW
              have hgk : γ ^ (nxt k) ≤ γ ^ (k + 1) := hγ_pow_anti hn_ico.1
              have h2Dg : 2 * D * γ ≤ (1 / 2 : ℝ) * lam' := by
                have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * D)).mp hγ_leb
                linarith
              calc ρ u z
                  ≤ 2 * D * γ ^ (nxt k) := hd
                _ ≤ 2 * D * γ ^ (k + 1) := mul_le_mul_of_nonneg_left hgk (by positivity)
                _ = (2 * D * γ) * γ ^ k := by rw [pow_succ]; ring
                _ ≤ (1 / 2 : ℝ) * lam' * γ ^ k :=
                    mul_le_mul_of_nonneg_right h2Dg (hγ_pow_pos k).le
            have htri := hρ_tri u z y
            have hγ_mono : γ ^ (nxt k) ≤ γ ^ k := hγ_pow_anti (by omega)
            have hlam_mono : (1 / 2 : ℝ) * lam' * γ ^ (nxt k) ≤
                (1 / 2 : ℝ) * lam' * γ ^ k :=
              mul_le_mul_of_nonneg_left hγ_mono (by positivity)
            linarith
          have himg_sub : S'.image nxt ⊆ Finset.Ico (K c u v) (t u + 1) := by
            intro r hr
            rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
            exact hnxt_ico k hk
          have hsum_img : ∑ r ∈ S'.image nxt, wt c r u = (S'.card : ℝ) := by
            rw [Finset.sum_image (fun a ha b hb h ↦ hnxt_inj ha hb h)]
            calc ∑ k ∈ S', wt c (nxt k) u
                = ∑ _k ∈ S', (1 : ℝ) := Finset.sum_congr rfl fun k hk ↦ hnxt_wt k hk
              _ = (S'.card : ℝ) := by simp
          have hcard_cast : (S'.card : ℝ) = (Su.card : ℝ) - 1 := by
            rw [hS'_card, Nat.cast_sub (by omega : 1 ≤ Su.card), Nat.cast_one]
          calc (Su.card : ℝ) - 1
              = (S'.card : ℝ) := hcard_cast.symm
            _ = ∑ r ∈ S'.image nxt, wt c r u := hsum_img.symm
            _ ≤ ∑ k ∈ Finset.Ico (K c u v) (t u + 1), wt c k u :=
                Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun k _ _ ↦ hwt_nonneg c k u
      have hno_both_yx : ∀ c k W, k₀ ≤ k → W ∈ lamF c k → y ∈ W → x ∉ W :=
        fun c k W hk hW hyW hxW ↦ hno_both c k W hk hW hxW hyW
      let Sx : Fin m → Finset ℕ := fun c ↦ (Finset.Ico k₀ (t x + 1)).filter
        (fun k ↦ ∃ U₀ ∈ Uraw k c, ∀ z, ρ x z < lam' * γ ^ k → z ∈ U₀)
      let Sy : Fin m → Finset ℕ := fun c ↦ (Finset.Ico k₀ (t y + 1)).filter
        (fun k ↦ ∃ U₀ ∈ Uraw k c, ∀ z, ρ y z < lam' * γ ^ k → z ∈ U₀)
      have hcov_x : Finset.Ico k₀ (t x + 1) ⊆ Finset.univ.biUnion Sx := by
        intro k hk
        obtain ⟨c, U₀, hU₀, hball⟩ := (hUraw_spec k).2.2 x
        exact Finset.mem_biUnion.mpr
          ⟨c, Finset.mem_univ c, Finset.mem_filter.mpr ⟨hk, U₀, hU₀, hball⟩⟩
      have hcov_y : Finset.Ico k₀ (t y + 1) ⊆ Finset.univ.biUnion Sy := by
        intro k hk
        obtain ⟨c, U₀, hU₀, hball⟩ := (hUraw_spec k).2.2 y
        exact Finset.mem_biUnion.mpr
          ⟨c, Finset.mem_univ c, Finset.mem_filter.mpr ⟨hk, U₀, hU₀, hball⟩⟩
      have hcard_x : ((Finset.Ico k₀ (t x + 1)).card : ℝ) ≤
          ∑ c : Fin m, ((Sx c).card : ℝ) := by
        have hnat : (Finset.Ico k₀ (t x + 1)).card ≤ ∑ c : Fin m, (Sx c).card :=
          (Finset.card_le_card hcov_x).trans Finset.card_biUnion_le
        exact_mod_cast hnat
      have hcard_y : ((Finset.Ico k₀ (t y + 1)).card : ℝ) ≤
          ∑ c : Fin m, ((Sy c).card : ℝ) := by
        have hnat : (Finset.Ico k₀ (t y + 1)).card ≤ ∑ c : Fin m, (Sy c).card :=
          (Finset.card_le_card hcov_y).trans Finset.card_biUnion_le
        exact_mod_cast hnat
      have hico_sub : ∀ n : ℕ,
          (n : ℝ) - (g : ℝ) - 1 ≤ ((Finset.Ico k₀ (n + 1)).card : ℝ) := by
        intro n
        rw [Nat.card_Ico]
        by_cases hle : k₀ ≤ n + 1
        · rw [Nat.cast_sub hle]
          simp only [k₀, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; linarith
        · have hlt : n + 1 < k₀ := Nat.lt_of_not_le hle
          have hreal : (n : ℝ) + 1 < (g : ℝ) + 2 := by
            have : n + 1 < g + 2 := hlt; exact_mod_cast this
          have hnn : (0 : ℝ) ≤ ((n + 1 - k₀ : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
      have hdx_lt : (G.dist o x : ℝ) / (AL : ℝ) < (t x : ℝ) + 1 := by
        rw [div_lt_iff₀ hAL_pos]
        have h := ht_lt_mul x
        have hcast : (G.dist o x : ℝ) < (AL : ℝ) * ((t x : ℝ) + 1) := by exact_mod_cast h
        linarith
      have hdy_lt : (G.dist o y : ℝ) / (AL : ℝ) < (t y : ℝ) + 1 := by
        rw [div_lt_iff₀ hAL_pos]
        have h := ht_lt_mul y
        have hcast : (G.dist o y : ℝ) < (AL : ℝ) * ((t y : ℝ) + 1) := by exact_mod_cast h
        linarith
      have hdxy_eq : (G.dist x y : ℝ) =
          (G.dist o x : ℝ) + (G.dist o y : ℝ) - 2 * Metric.gromovProduct o x y := by
        rw [Metric.gromovProduct_eq, hdist_eq, hdist_eq, hdist_eq]; ring
      have hdxy_div : (G.dist x y : ℝ) / (AL : ℝ) - 4 ≤
          ((Finset.Ico k₀ (t x + 1)).card : ℝ) + ((Finset.Ico k₀ (t y + 1)).card : ℝ) := by
        have h1 := hico_sub (t x)
        have h2 := hico_sub (t y)
        have hdiv : (G.dist x y : ℝ) / (AL : ℝ) =
            (G.dist o x : ℝ) / (AL : ℝ) + (G.dist o y : ℝ) / (AL : ℝ) -
              2 * (Metric.gromovProduct o x y / (AL : ℝ)) := by
          rw [hdxy_eq]; ring
        linarith
      have hsum_ge : ∑ c : Fin m, (((Sx c).card : ℝ) - 1 + (((Sy c).card : ℝ) - 1)) ≤
          ∑ c : Fin m, @Dist.dist (T c) (instT c).toDist (f x c) (f y c) := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [hdist_coord c x y]
        have hx' := hside x y hno_both c
        have hy' := hside y x hno_both_yx c
        rw [hK_comm c y x] at hy'
        exact add_le_add hx' hy'
      have hsum_lhs : ∑ c : Fin m, (((Sx c).card : ℝ) - 1 + (((Sy c).card : ℝ) - 1)) =
          (∑ c : Fin m, ((Sx c).card : ℝ)) + (∑ c : Fin m, ((Sy c).card : ℝ)) -
            2 * (m : ℝ) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        ring
      linarith
  -- Step C: Assemble the quasi-isometric embedding into the `ℓ^∞` product
  let _ : ∀ c : Fin m, MetricSpace (T c) := instT
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hCov.m_pos
  let L_fin : ℝ := max 1 (max L_edge ((m : ℝ) * (AL : ℝ)))
  let C_fin : ℝ := (2 * (m : ℝ) + 4) / (m : ℝ)
  have hL_ge_1 : 1 ≤ L_fin := le_max_left 1 _
  have hL_ge_edge : L_edge ≤ L_fin := (le_max_left _ _).trans (le_max_right 1 _)
  have hL_ge_mAL : (m : ℝ) * (AL : ℝ) ≤ L_fin := (le_max_right _ _).trans (le_max_right 1 _)
  have hC_nonneg : 0 ≤ C_fin := by simp only [C_fin]; positivity
  refine ⟨L_fin, C_fin, T, instT,
    fun c ↦ @Metric.UltrametricTree.nonempty V (treeData c) ⟨o⟩,
    fun c ↦ Metric.UltrametricTree.isGeodesicSpace (treeData c),
    fun c ↦ @Metric.UltrametricTree.isGromovHyperbolicWith_zero V (treeData c) ⟨o⟩,
    f, hL_ge_1, hC_nonneg, fun x y ↦ ?_⟩
  constructor
  · have hpi_sum : ∑ c : Fin m, @Dist.dist (T c) (instT c).toDist (f x c) (f y c) ≤
        (m : ℝ) * Dist.dist (f x) (f y) := by
      calc ∑ c : Fin m, @Dist.dist (T c) (instT c).toDist (f x c) (f y c)
          ≤ ∑ _c : Fin m, Dist.dist (f x) (f y) :=
            Finset.sum_le_sum fun c _ ↦ dist_le_pi_dist (f x) (f y) c
        _ = (m : ℝ) * Dist.dist (f x) (f y) := by simp
    have hlow := hsum_lower x y
    have hmAL_pos : 0 < (m : ℝ) * (AL : ℝ) := mul_pos hm_pos hAL_pos
    have hinv_le : L_fin⁻¹ ≤ ((m : ℝ) * (AL : ℝ))⁻¹ := inv_anti₀ hmAL_pos hL_ge_mAL
    have hdx_nn : (0 : ℝ) ≤ (G.dist x y : ℝ) := Nat.cast_nonneg _
    have hterm1 : L_fin⁻¹ * (G.dist x y : ℝ) ≤
        ((m : ℝ) * (AL : ℝ))⁻¹ * (G.dist x y : ℝ) :=
      mul_le_mul_of_nonneg_right hinv_le hdx_nn
    have hdiv_eq : ((m : ℝ) * (AL : ℝ))⁻¹ * (G.dist x y : ℝ) - C_fin =
        ((G.dist x y : ℝ) / (AL : ℝ) - 2 * (m : ℝ) - 4) / (m : ℝ) := by
      simp only [C_fin]
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hAL_ne : (AL : ℝ) ≠ 0 := hAL_pos.ne'
      field_simp; ring
    have hdiv_le : ((G.dist x y : ℝ) / (AL : ℝ) - 2 * (m : ℝ) - 4) / (m : ℝ) ≤
        Dist.dist (f x) (f y) := by
      rw [div_le_iff₀ hm_pos]
      linarith
    rw [hdist_eq]
    linarith
  · have hnn : 0 ≤ L_fin * Dist.dist x y + C_fin := by
      rw [hdist_eq]
      have : (0 : ℝ) ≤ (G.dist x y : ℝ) := Nat.cast_nonneg _
      nlinarith
    refine (dist_pi_le_iff hnn).mpr fun c ↦ ?_
    have h1 := hcoord_lip c x y
    have hdx_nn : (0 : ℝ) ≤ (G.dist x y : ℝ) := Nat.cast_nonneg _
    rw [hdist_eq]
    nlinarith

/-- Under standard Lean axioms, tree-product embedding data for every simple graph admitting
Bowditch tight
geodesics: produces `m > 0` nonempty geodesic Gromov `0`-hyperbolic metric spaces in `Type u`
and an `(L, C)`-quasi-isometric embedding of `(V, G.dist)` into their `ℓ^∞` product. -/
theorem HasTightGeodesics.exists_treeProductData
    {V : Type u} {G : SimpleGraph V} (hG : G.HasTightGeodesics) :
    ∃ (m : ℕ) (L C : ℝ) (T : Fin m → Type u) (instT : ∀ j, MetricSpace (T j)),
      0 < m ∧ (∀ j, Nonempty (T j)) ∧
      (∀ j, @TauCeti.IsGeodesicSpace (T j) (instT j).toPseudoMetricSpace) ∧
      (∀ j, @Metric.IsGromovHyperbolicWith 0 (T j) (instT j).toPseudoMetricSpace) ∧
      ∃ f : V → ∀ j : Fin m, T j,
        @Metric.IsQuasiIsometricEmbedding V (∀ j : Fin m, T j)
          hG.connected.metricSpace.toPseudoMetricSpace
          (@pseudoMetricSpacePi (Fin m) T _ fun j ↦ (instT j).toPseudoMetricSpace) L C f := by
  obtain ⟨Tfam, δ, k₀, N, hT⟩ := hG
  obtain ⟨o⟩ := hT.1.nonempty
  obtain ⟨δG, m, D, lam, lam', hHyp, hCov⟩ :=
    exists_hasColoredCovers_of_isTightGeodesicFamily hT o
  obtain ⟨L, C, T, instT, hne, hgeo, hhyp, f, hf⟩ :=
    exists_treeProductData_of_hasColoredCovers hT.1 o hHyp hCov
  exact ⟨m, L, C, T, instT, hCov.m_pos, hne, hgeo, hhyp, f, hf⟩

end TreeProductConstruction

end SimpleGraph

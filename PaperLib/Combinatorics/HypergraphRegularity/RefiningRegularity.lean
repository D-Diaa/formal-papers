module

public import PaperLib.Combinatorics.HypergraphRegularity.RefiningBase

/-!
# Inductive Step of Refining Hypergraph Regularity

This module proves the inductive step `refiningRL_of_partitionRAL`: for every `m ≥ 2`, the
Partition Regular Approximation Lemma `PartitionRAL m` implies the Refining Hypergraph Regularity
Lemma `RefiningRL (m + 1)`. The proof uses backward energy-increment induction on
`colorEnergy`, Venn witness refinement (`exists_venn_refinement`), aligned slicing
(`exists_polyad_aligned_slicing`), top-level extension (`extendTop`), shadow lifting
(`card_bad_extensions_le`), and `rawEnergy_boost_of_partial_refines_irregular`.

## Main declarations

- `refiningRL_of_partitionRAL`: `2 ≤ m → PartitionRAL m → RefiningRL (m + 1)`.
-/

open Finset
open scoped symmDiff

namespace TauCeti

open PartitePartitionFamily

/-! ### Helper 1a: Per-Polyad Aligned Slicing -/

private theorem exists_polyad_aligned_slice_one
    {V : Type*} [Fintype V] [DecidableEq V]
    {m o s_Z L : ℕ} {a₀ aP₁ : ℕ → ℕ}
    {δ η_start μ_next μ_target ε_Z ε_H c_lo C_hi : ℝ}
    (hm : 2 ≤ m) (ho : m + 1 ≤ o) (hsZ_pos : 1 ≤ s_Z) (hL_pos : 1 ≤ L)
    (ha0m_pos : 1 ≤ a₀ m) (ha0m_le : a₀ m ≤ o) (hm1_le_n : m + 1 ≤ Fintype.card V)
    (hδ : 0 < δ) (hμnext0 : 0 < μ_next) (hμt_le1 : μ_target ≤ 1)
    (hεZ_pos : 0 < ε_Z) (hεH_pos : 0 < ε_H) (hclo_pos : 0 < c_lo) (hChi_pos : 0 < C_hi)
    (hL_bound : ((s_Z + o : ℕ) : ℝ) / (L : ℝ) ≤ δ ^ 4 / (128 * ((m + 1 : ℕ) : ℝ)))
    (hμ_le_εH : μ_next ≤ ε_H) (hμ_le_ratio : μ_next ≤ ε_H * (c_lo / C_hi))
    (hε_cell_le_μ : 3 * (ε_H + 4 * (s_Z : ℝ) * ε_Z) ≤ μ_target)
    (hε_cell_lt_invM : 3 * (ε_H + 4 * (s_Z : ℝ) * ε_Z) < 1 / ((a₀ m * L : ℕ) : ℝ))
    (hεH_le_δ : ε_H ≤ δ ^ 4 / (512 * ((m + 1 : ℕ) : ℝ) * (o : ℝ)))
    (hεZ_le_δ : ε_Z ≤ δ ^ 4 / (512 * ((m + 1 : ℕ) : ℝ) * (4 * (s_Z : ℝ) + 1)))
    (P₀ : PartitePartitionFamily (m + 1) a₀ V)
    (P₁ : PartitePartitionFamily m aP₁ V)
    (Z Z' : Fin s_Z → Finset (Finset V))
    (hex : P₀.IsExactEquitable η_start μ_next)
    (hP₁_ref : P₁.Refines (P₀.truncate hm))
    (hZ'_disj : Pairwise fun i j ↦ Disjoint (Z' i) (Z' j))
    (hZ'_cov : univ.biUnion Z' = (univ : Finset V).powersetCard m)
    (hZ'_reg : ∀ i : Fin s_Z, P₁.IsPerfectlyRegular ε_Z (Z' i))
    (hZ_refP0 : ∀ i : Fin s_Z,
      (∃ C ∈ P₀.parts m, Z i ⊆ C) ∨
        Z i ⊆ (univ : Finset V).powersetCard m \ crossEdgesOf P₀.cluster m)
    (hZ'_pres : ∀ i : Fin s_Z,
      (∀ C ∈ P₀.parts m, Z i ⊆ C → Z' i ⊆ C) ∧
        (Z i ⊆ (univ : Finset V).powersetCard m \ crossEdgesOf P₀.cluster m →
          Z' i ⊆ (univ : Finset V).powersetCard m \ crossEdgesOf P₀.cluster m))
    (φ₀ : P₀.Labelling)
    (hK0_hi : ∀ Phat' ∈ P₀.polyads (m - 1),
      (#(crossCliquesOf P₀.cluster (m - 1) m Phat') : ℝ) ≤ C_hi * (Fintype.card V : ℝ) ^ m)
    (φ₁ : (P₁.revectorExt (a₀ m * L)).Labelling)
    (hcb1_ne : ∀ (j : ℕ) (hj : j ∈ Icc 1 (m - 1)),
      φ₁.nonemptyAddresses j (mem_Icc.mp hj).2 = univ)
    (x : AddressSpace (extendVec aP₁ m (a₀ m * L)) m (m - 1))
    (hK1_lo_x : c_lo * (Fintype.card V : ℝ) ^ m ≤
      (#(crossCliquesOf (P₁.revectorExt (a₀ m * L)).cluster (m - 1) m (φ₁.topPolyad x)) : ℝ))
    (hcard_x : (1 : ℝ) + ((a₀ m * L + 1 : ℕ) : ℝ) + (#(φ₁.topPolyad x) : ℝ) <
      (3 / 2 : ℝ) * (min ε_Z ε_H) ^ 3 *
        (#(crossCliquesOf (P₁.revectorExt (a₀ m * L)).cluster (m - 1) m (φ₁.topPolyad x)) : ℝ)) :
    ∃ (part : Fin (a₀ m * L) → Finset (Finset V)) (lbl : Fin (a₀ m * L) → Fin s_Z),
      (∀ c, (part c).Nonempty) ∧
      (Pairwise fun c₁ c₂ ↦ Disjoint (part c₁) (part c₂)) ∧
      univ.biUnion part =
        crossCliquesOf (P₁.revectorExt (a₀ m * L)).cluster (m - 1) m (φ₁.topPolyad x) ∧
      (∀ c : Fin (a₀ m * L), IsPolyadRegular (P₁.revectorExt (a₀ m * L)).finpartition m
        (3 * (ε_H + 4 * (s_Z : ℝ) * ε_Z)) (1 / ((a₀ m * L : ℕ) : ℝ)) 1
        (part c) (φ₁.topPolyad x)) ∧
      (∀ c : Fin (a₀ m * L), (∃ D ∈ P₀.parts m, part c ⊆ D) ∨
        part c ⊆ crossEdgesOf (P₁.revectorExt (a₀ m * L)).cluster m \
          crossEdgesOf P₀.cluster m) ∧
      (#((univ : Finset (Fin (a₀ m * L))).biUnion fun c ↦ part c \ Z' (lbl c)) : ℝ) ≤
        (δ ^ 4 / (64 * ((m + 1 : ℕ) : ℝ))) *
          (#(crossCliquesOf (P₁.revectorExt (a₀ m * L)).cluster (m - 1) m
            (φ₁.topPolyad x)) : ℝ) := by
  classical
  let M : ℕ := a₀ m * L
  let P₁e : PartitePartitionFamily m (extendVec aP₁ m M) V := P₁.revectorExt M
  have hM_pos : 1 ≤ M := Nat.mul_pos ha0m_pos hL_pos
  set Qhat := φ₁.topPolyad x
  set K₁ := crossCliquesOf P₁e.cluster (m - 1) m Qhat
  have hsub : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
  have hm1 : m - 1 ∈ Icc 1 (m - 1) := mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hm1_0 : m - 1 ∈ Icc 1 (m + 1 - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hmI0 : m ∈ Icc 2 (m + 1 - 1) := mem_Icc.mpr ⟨hm, by omega⟩
  have hQmem_e : Qhat ∈ P₁e.polyads (m - 1) := by
    simp only [Qhat, φ₁.topPolyad_def x]
    have hne_addr : x.castEll hsub.symm ∈ φ₁.nonemptyAddresses (m - 1) le_rfl := by
      rw [hcb1_ne (m - 1) hm1]; exact mem_univ _
    exact mem_coe.mp ((φ₁.polyadOfAddress_bijOn hm1).mapsTo (mem_coe.mpr hne_addr))
  have hK1eq : polyadSupportedCliques P₁e.finpartition m Qhat = K₁ :=
    P₁e.polyadSupportedCliques_finpartition m Qhat
  have hK1pos : 0 < #K₁ := by
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
    have hposR : (0 : ℝ) < (#K₁ : ℝ) :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < c_lo * (Fintype.card V : ℝ) ^ m) hK1_lo_x
    exact Nat.cast_pos.mp hposR
  have hZ'reg_Q : ∀ c : Fin s_Z, ∃ d_c ∈ Set.Icc (0 : ℝ) 1,
      IsPolyadRegular P₁e.finpartition m ε_Z d_c 1 (Z' c) Qhat := fun c ↦
    P₁e.isPerfectlyRegular_iff.mp (P₁.revectorExt_isPerfectlyRegular (hZ'_reg c) M) Qhat hQmem_e
  let d_Z : Fin s_Z → ℝ := fun c ↦ (hZ'reg_Q c).choose
  have hdZ0 : ∀ c : Fin s_Z, 0 ≤ d_Z c := fun c ↦ (hZ'reg_Q c).choose_spec.1.1
  have hregZ : ∀ c : Fin s_Z, IsPolyadRegular P₁e.finpartition m ε_Z (d_Z c) 1 (Z' c) Qhat :=
    fun c ↦ (hZ'reg_Q c).choose_spec.2
  by_cases hhit : (K₁ ∩ crossEdgesOf P₀.cluster m).Nonempty
  · -- Case A: `K₁ ⊆ K_{P₀}(Phat')`.
    have hK1_mem_bl : K₁ ∈ P₁e.polyadBlocks := mem_image_of_mem _ hQmem_e
    obtain ⟨B₀, hB₀, hK1_sub_B₀⟩ :=
      P₁e.polyadBlocks_refines_of_refines (P₁.revectorExt_refines hP₁_ref M) hK1_mem_bl
        (by simpa only [P₀.truncate_cluster hm] using hhit)
    rcases mem_image.mp hB₀ with ⟨Phat', hPhat'_tr, rfl⟩
    have hPhat' : Phat' ∈ P₀.polyads (m - 1) := by
      rwa [P₀.truncate_polyads hm hm1] at hPhat'_tr
    have hQsubP' : Qhat ⊆ Phat' :=
      (P₁.revectorExt_refines hP₁_ref M).polyad_subset_of_crossCliques_subset hm1
        hQmem_e hPhat'_tr (by simpa only [hsub] using hK1_sub_B₀)
    obtain ⟨x₀, hx₀, hPhat'_eq⟩ := (φ₀.polyadOfAddress_bijOn hm1_0).surjOn (mem_coe.mpr hPhat')
    let D_of (i : Fin (a₀ m)) : Finset (Finset V) := φ₀.cellOfAddress (m - 1) x₀ i.1
    have hbijC := φ₀.cellOfAddress_bijOn (j := m - 1) (by omega) (by omega)
    have hD_mem : ∀ i : Fin (a₀ m), D_of i ∈ P₀.parts m := fun i ↦ by
      have hi' : (x₀, i.1) ∈ (φ₀.nonemptyAddresses (m - 1) (by omega) : Set _) ×ˢ
          (range (a₀ (m - 1 + 1)) : Set ℕ) :=
        ⟨hx₀, mem_coe.mpr (mem_range.mpr (by dsimp only; rw [hsub]; exact i.2))⟩
      simpa only [D_of, hsub] using mem_coe.mp (hbijC.mapsTo hi')
    have hD_cov : univ.biUnion D_of = crossCliquesOf P₀.cluster (m - 1) m Phat' := by
      have href := φ₀.cellOfAddress_refines_polyadOfAddress (j := m - 1) (by omega) (by omega) x₀
      rw [hPhat'_eq, hsub] at href
      rw [← href]; ext e; simp only [mem_biUnion, mem_univ, true_and, mem_range, D_of]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨b, hb, heb⟩ ↦ ⟨⟨b, hb⟩, heb⟩⟩
    have hD_sub : ∀ i : Fin (a₀ m), D_of i ⊆ crossCliquesOf P₀.cluster (m - 1) m Phat' := fun i ↦
      hD_cov ▸ subset_biUnion_of_mem D_of (mem_univ i)
    have hD_disj : Pairwise fun i₁ i₂ : Fin (a₀ m) ↦ Disjoint (D_of i₁) (D_of i₂) :=
      fun i₁ i₂ hne ↦ by
        have hDne : D_of i₁ ≠ D_of i₂ := fun heq ↦ by
          have h1 : (x₀, i₁.1) ∈ (φ₀.nonemptyAddresses (m - 1) (by omega) : Set _) ×ˢ
              (range (a₀ (m - 1 + 1)) : Set ℕ) :=
            ⟨hx₀, mem_coe.mpr (mem_range.mpr (by dsimp only; rw [hsub]; exact i₁.2))⟩
          have h2 : (x₀, i₂.1) ∈ (φ₀.nonemptyAddresses (m - 1) (by omega) : Set _) ×ˢ
              (range (a₀ (m - 1 + 1)) : Set ℕ) :=
            ⟨hx₀, mem_coe.mpr (mem_range.mpr (by dsimp only; rw [hsub]; exact i₂.2))⟩
          exact hne (Fin.ext (congrArg Prod.snd (hbijC.injOn h1 h2 heq)))
        exact P₀.parts_disjoint m hmI0 (hD_mem i₁) (hD_mem i₂) hDne
    let B_of (i : Fin (a₀ m)) : Finset (Fin s_Z) :=
      univ.filter fun c ↦ (Z c).Nonempty ∧ Z c ⊆ D_of i
    have hB_disj : (Set.univ : Set (Fin (a₀ m))).PairwiseDisjoint B_of := fun i₁ _ i₂ _ hne ↦ by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro c hc₁ hc₂
      obtain ⟨f, hf⟩ := (mem_filter.mp hc₁).2.1
      exact Finset.disjoint_left.mp (hD_disj hne)
        ((mem_filter.mp hc₁).2.2 hf) ((mem_filter.mp hc₂).2.2 hf)
    have hB_cov : ∀ i : Fin (a₀ m), (B_of i).biUnion (fun c ↦ Z' c ∩ K₁) = D_of i ∩ K₁ :=
      fun i ↦ by
        have hDcross : D_of i ⊆ crossEdgesOf P₀.cluster m :=
          P₀.parts_cover m hmI0 ▸ subset_biUnion_of_mem id (hD_mem i)
        ext e; simp only [mem_biUnion, mem_inter, B_of, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨c, ⟨_, hcD⟩, heZ', heK⟩
          exact ⟨(hZ'_pres c).1 (D_of i) (hD_mem i) hcD heZ', heK⟩
        · rintro ⟨heD, heK⟩
          have hepow : e ∈ (univ : Finset V).powersetCard m :=
            mem_powersetCard.mpr ⟨subset_univ _, (mem_crossEdgesOf.mp (hDcross heD)).1⟩
          rcases mem_biUnion.mp (hZ'_cov.symm ▸ hepow) with ⟨c, _, heZ'⟩
          have hcne : (Z c).Nonempty := by
            by_contra hemp
            have hZ0 : Z c = ∅ := not_nonempty_iff_eq_empty.mp hemp
            exact (mem_sdiff.mp ((hZ'_pres c).2 (hZ0 ▸ empty_subset _) heZ')).2 (hDcross heD)
          rcases hZ_refP0 c with ⟨D', hD', hcD'⟩ | hcout
          · have hD'eq : D' = D_of i := by
              by_contra hne
              exact Finset.disjoint_left.mp
                (P₀.parts_disjoint m hmI0 hD' (hD_mem i) hne)
                ((hZ'_pres c).1 D' hD' hcD' heZ') heD
            exact ⟨c, ⟨hcne, hD'eq ▸ hcD'⟩, heZ', heK⟩
          · exact absurd (hDcross heD) (mem_sdiff.mp ((hZ'_pres c).2 hcout heZ')).2
    have hD_slice : ∀ i : Fin (a₀ m),
        ∃ (p : Fin L → Finset (Finset V)) (l : Fin L → Fin s_Z),
          (Pairwise fun a b ↦ Disjoint (p a) (p b)) ∧
          univ.biUnion p = D_of i ∩ K₁ ∧
          (∀ j : Fin L, IsPolyadRegular P₁e.finpartition m
            (3 * (ε_H + 4 * (#(B_of i) : ℝ) * ε_Z)) (1 / (M : ℝ)) 1 (p j) Qhat) ∧
          (#((univ : Finset (Fin L)).biUnion fun j ↦ p j \ Z' (l j)) : ℝ) ≤
            (((#(B_of i) : ℝ) + 1) * (1 / (M : ℝ)) +
              2 * (ε_H + 4 * (#(B_of i) : ℝ) * ε_Z)) * (#K₁ : ℝ) := fun i ↦ by
      have hregD0 : IsPolyadRegular P₀.finpartition m μ_next (1 / (a₀ m : ℝ)) 1 (D_of i) Phat' :=
        (P₀.isExactEquitable_iff.mp hex).2.2 m hmI0 Phat' hPhat' (D_of i) (hD_mem i) (hD_sub i)
      have hratio : μ_next * (#(polyadSupportedCliques P₀.finpartition m Phat') : ℝ) ≤
          ε_H * (#(polyadSupportedCliques P₁e.finpartition m Qhat) : ℝ) := by
        rw [P₀.polyadSupportedCliques_finpartition m Phat', hK1eq]
        have h1 := hK0_hi Phat' hPhat'
        have h3 : μ_next * C_hi ≤ ε_H * c_lo := by
          have := mul_le_mul_of_nonneg_right hμ_le_ratio hChi_pos.le
          rwa [mul_div_assoc', div_mul_cancel₀ _ hChi_pos.ne'] at this
        have hmul : μ_next * (C_hi * (Fintype.card V : ℝ) ^ m) ≤
            ε_H * (c_lo * (Fintype.card V : ℝ) ^ m) := by
          calc μ_next * (C_hi * (Fintype.card V : ℝ) ^ m)
              = (μ_next * C_hi) * (Fintype.card V : ℝ) ^ m := by ring
            _ ≤ (ε_H * c_lo) * (Fintype.card V : ℝ) ^ m :=
                mul_le_mul_of_nonneg_right h3 (by positivity)
            _ = ε_H * (c_lo * (Fintype.card V : ℝ) ^ m) := by ring
        have ha := mul_le_mul_of_nonneg_left h1 hμnext0.le
        have hb' := mul_le_mul_of_nonneg_left hK1_lo_x hεH_pos.le
        linarith
      have htr_fin : (P₀.truncate hm).finpartition = P₀.finpartition :=
        Finpartition.ext (by simp [PartitePartitionFamily.finpartition_parts])
      have hregD : IsPolyadRegular P₁e.finpartition m ε_H (1 / (a₀ m : ℝ)) 1 (D_of i) Qhat :=
        isPolyadRegular_of_subpolyad (htr_fin ▸ (P₁.revectorExt_refines hP₁_ref M).finpartition_le)
          hQsubP' (by
            rw [hK1eq, P₀.polyadSupportedCliques_finpartition m Phat']
            simpa only [P₀.truncate_cluster hm] using hK1_sub_B₀)
          hregD0 hμ_le_εH hratio
      have hBcard_le : (#(B_of i) : ℝ) ≤ (s_Z : ℝ) := by
        exact_mod_cast (card_le_univ (B_of i)).trans (by simp)
      have hε_tot : ε_H + 4 * (#(B_of i) : ℝ) * ε_Z ≤ 1 := by
        have : 4 * (#(B_of i) : ℝ) * ε_Z ≤ 4 * (s_Z : ℝ) * ε_Z :=
          mul_le_mul_of_nonneg_right (by linarith) hεZ_pos.le
        linarith
      have hcard_D : (1 : ℝ) + ((L + 1 : ℕ) : ℝ) + (#Qhat : ℝ) <
          (3 / 2 : ℝ) * (min ε_Z (ε_H + 4 * (#(B_of i) : ℝ) * ε_Z)) ^ 3 *
            (#(polyadSupportedCliques P₁e.finpartition m Qhat) : ℝ) := by
        rw [hK1eq]
        have hL_le_M : ((L + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
          exact_mod_cast
            Nat.add_le_add_right (le_mul_of_one_le_left (Nat.zero_le L) ha0m_pos) 1
        have hnn : 0 ≤ 4 * (#(B_of i) : ℝ) * ε_Z := by positivity
        have hmin_le : min ε_Z ε_H ≤ min ε_Z (ε_H + 4 * (#(B_of i) : ℝ) * ε_Z) :=
          min_le_min_left _ (by linarith)
        have hcube := pow_le_pow_left₀ (lt_min hεZ_pos hεH_pos).le hmin_le 3
        have hRHS : (3 / 2 : ℝ) * (min ε_Z ε_H) ^ 3 * (#K₁ : ℝ) ≤
            (3 / 2 : ℝ) * (min ε_Z (ε_H + 4 * (#(B_of i) : ℝ) * ε_Z)) ^ 3 * (#K₁ : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcube (by norm_num))
            (Nat.cast_nonneg _)
        linarith [hcard_x]
      obtain ⟨p, l, hp_disj, hp_cov, hp_reg, hp_imp⟩ :=
        exists_polyad_aligned_slicing hsZ_pos hL_pos hεH_pos hεZ_pos hε_tot
          (by positivity : (0 : ℝ) < 1 / (a₀ m : ℝ)) (fun c _ ↦ hdZ0 c) hregD
          (fun c₁ _ c₂ _ hne ↦ hZ'_disj hne)
          (by rw [hK1eq]; exact hB_cov i)
          (fun c _ ↦ hregZ c) hcard_D
      have hdivM : (1 / (a₀ m : ℝ)) / (L : ℝ) = 1 / (M : ℝ) := by
        simp only [M, Nat.cast_mul, div_div]
      rw [hK1eq] at hp_cov hp_imp; rw [hdivM] at hp_reg hp_imp
      exact ⟨p, l, hp_disj, hp_cov, hp_reg, hp_imp⟩
    let eM : Fin M ≃ Fin (a₀ m) × Fin L := finProdFinEquiv.symm
    let p_of (i : Fin (a₀ m)) := (hD_slice i).choose
    let l_of (i : Fin (a₀ m)) := (hD_slice i).choose_spec.choose
    let part : Fin M → Finset (Finset V) := fun c ↦ p_of (eM c).1 (eM c).2
    let lbl : Fin M → Fin s_Z := fun c ↦ l_of (eM c).1 (eM c).2
    have hpart_reg : ∀ c : Fin M, IsPolyadRegular P₁e.finpartition m
        (3 * (ε_H + 4 * (s_Z : ℝ) * ε_Z)) (1 / (M : ℝ)) 1 (part c) Qhat := fun c ↦ by
      have hreg := (hD_slice (eM c).1).choose_spec.choose_spec.2.2.1 (eM c).2
      have hBcard : (#(B_of (eM c).1) : ℝ) ≤ (s_Z : ℝ) := by
        exact_mod_cast (card_le_univ (B_of (eM c).1)).trans (by simp)
      exact hreg.mono_delta (by nlinarith)
    refine ⟨part, lbl, ?_, ?_, ?_, hpart_reg, ?_, ?_⟩
    · intro c
      have hε1 : 3 * (ε_H + 4 * (s_Z : ℝ) * ε_Z) ≤ 1 := hε_cell_le_μ.trans hμt_le1
      have habs := (hpart_reg c).abs_density_sub_le (hK1eq.symm ▸ card_pos.mp hK1pos) hε1
      rw [hK1eq] at habs
      have hlo := (abs_le.mp habs).1
      have hpos_d : (0 : ℝ) < (#(part c ∩ K₁) : ℝ) / (#K₁ : ℝ) := by linarith
      have hpos_c : 0 < #(part c ∩ K₁) := by
        by_contra h0; push Not at h0
        rw [show #(part c ∩ K₁) = 0 by omega, Nat.cast_zero, zero_div] at hpos_d
        exact lt_irrefl 0 hpos_d
      exact (card_pos.mp hpos_c).mono inter_subset_left
    · intro c₁ c₂ hne
      have hpair_ne : eM c₁ ≠ eM c₂ := fun h ↦ hne (eM.injective h)
      by_cases hfst : (eM c₁).1 = (eM c₂).1
      · have hsnd : (eM c₁).2 ≠ (eM c₂).2 := fun h ↦ hpair_ne (Prod.ext hfst h)
        simp only [part, hfst]
        exact (hD_slice (eM c₂).1).choose_spec.choose_spec.1 hsnd
      · have hsub1 : part c₁ ⊆ D_of (eM c₁).1 :=
          (subset_biUnion_of_mem (p_of (eM c₁).1) (mem_univ (eM c₁).2)).trans
            ((hD_slice (eM c₁).1).choose_spec.choose_spec.2.1.subset.trans inter_subset_left)
        have hsub2 : part c₂ ⊆ D_of (eM c₂).1 :=
          (subset_biUnion_of_mem (p_of (eM c₂).1) (mem_univ (eM c₂).2)).trans
            ((hD_slice (eM c₂).1).choose_spec.choose_spec.2.1.subset.trans inter_subset_left)
        exact (hD_disj hfst).mono hsub1 hsub2
    · ext e; simp only [mem_biUnion, mem_univ, true_and, part]
      constructor
      · rintro ⟨c, he⟩
        have hsub := (hD_slice (eM c).1).choose_spec.choose_spec.2.1
        exact (mem_inter.mp (hsub ▸ mem_biUnion.mpr ⟨(eM c).2, mem_univ _, he⟩)).2
      · intro heK
        have heB₀ : e ∈ crossCliquesOf P₀.cluster (m - 1) m Phat' := by
          simpa only [P₀.truncate_cluster hm] using hK1_sub_B₀ heK
        rw [← hD_cov] at heB₀
        rcases mem_biUnion.mp heB₀ with ⟨i, _, heD⟩
        have heDi : e ∈ D_of i ∩ K₁ := mem_inter.mpr ⟨heD, heK⟩
        rw [← (hD_slice i).choose_spec.choose_spec.2.1] at heDi
        rcases mem_biUnion.mp heDi with ⟨j, _, hej⟩
        exact ⟨eM.symm (i, j), by simpa [part] using hej⟩
    · intro c
      refine Or.inl ⟨D_of (eM c).1, hD_mem (eM c).1, ?_⟩
      exact (subset_biUnion_of_mem (p_of (eM c).1) (mem_univ (eM c).2)).trans
        ((hD_slice (eM c).1).choose_spec.choose_spec.2.1.subset.trans inter_subset_left)
    · have hbi_eq : ((univ : Finset (Fin M)).biUnion fun c ↦ part c \ Z' (lbl c)) =
          (univ : Finset (Fin (a₀ m))).biUnion fun i ↦
            (univ : Finset (Fin L)).biUnion fun j ↦ p_of i j \ Z' (l_of i j) := by
        ext e; simp only [mem_biUnion, mem_univ, true_and, part, lbl]
        exact ⟨fun ⟨c, he⟩ ↦ ⟨(eM c).1, (eM c).2, he⟩,
          fun ⟨i, j, he⟩ ↦ ⟨eM.symm (i, j), by simpa using he⟩⟩
      rw [hbi_eq]
      have hcard_le : (#((univ : Finset (Fin (a₀ m))).biUnion fun i ↦
            (univ : Finset (Fin L)).biUnion fun j ↦ p_of i j \ Z' (l_of i j)) : ℝ) ≤
          ∑ i : Fin (a₀ m), (#((univ : Finset (Fin L)).biUnion fun j ↦
            p_of i j \ Z' (l_of i j)) : ℝ) := by exact_mod_cast card_biUnion_le
      have hsum_B : (∑ i : Fin (a₀ m), (#(B_of i) : ℝ)) ≤ (s_Z : ℝ) := by
        have hcard_u : (∑ i : Fin (a₀ m), #(B_of i)) = #(univ.biUnion B_of) :=
          (card_biUnion (fun i₁ _ i₂ _ hne ↦ hB_disj (Set.mem_univ i₁) (Set.mem_univ i₂) hne)).symm
        exact_mod_cast hcard_u.le.trans ((card_le_univ _).trans (by simp))
      have hsum_le : (∑ i : Fin (a₀ m), (#((univ : Finset (Fin L)).biUnion fun j ↦
            p_of i j \ Z' (l_of i j)) : ℝ)) ≤
          (((s_Z : ℝ) + (a₀ m : ℝ)) * (1 / (M : ℝ)) +
            2 * (a₀ m : ℝ) * ε_H + 8 * (s_Z : ℝ) * ε_Z) * (#K₁ : ℝ) := by
        have h1 := sum_le_sum fun i (_ : i ∈ univ) ↦
          (hD_slice i).choose_spec.choose_spec.2.2.2
        calc ∑ i : Fin (a₀ m), (#((univ : Finset (Fin L)).biUnion fun j ↦
                p_of i j \ Z' (l_of i j)) : ℝ)
            ≤ ∑ i : Fin (a₀ m), (((#(B_of i) : ℝ) + 1) * (1 / (M : ℝ)) +
                2 * (ε_H + 4 * (#(B_of i) : ℝ) * ε_Z)) * (#K₁ : ℝ) := h1
          _ = ((∑ i : Fin (a₀ m), (#(B_of i) : ℝ) + (a₀ m : ℝ)) * (1 / (M : ℝ)) +
                2 * (a₀ m : ℝ) * ε_H +
                8 * (∑ i : Fin (a₀ m), (#(B_of i) : ℝ)) * ε_Z) * (#K₁ : ℝ) := by
              rw [← sum_mul]; congr 1
              simp only [add_mul, mul_add, sum_add_distrib, ← sum_mul, ← mul_sum,
                sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
              ring
          _ ≤ (((s_Z : ℝ) + (a₀ m : ℝ)) * (1 / (M : ℝ)) +
                2 * (a₀ m : ℝ) * ε_H + 8 * (s_Z : ℝ) * ε_Z) * (#K₁ : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
              have := mul_le_mul_of_nonneg_right hsum_B (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
              have := mul_le_mul_of_nonneg_right hsum_B (by positivity : (0 : ℝ) ≤ 8 * ε_Z)
              linarith
      have hcoef : ((s_Z : ℝ) + (a₀ m : ℝ)) * (1 / (M : ℝ)) +
          2 * (a₀ m : ℝ) * ε_H + 8 * (s_Z : ℝ) * ε_Z ≤ δ ^ 4 / (64 * ((m + 1 : ℕ) : ℝ)) := by
        have ha0mR : (a₀ m : ℝ) ≤ (o : ℝ) := by exact_mod_cast ha0m_le
        have hterm1 : ((s_Z : ℝ) + (a₀ m : ℝ)) * (1 / (M : ℝ)) ≤
            δ ^ 4 / (128 * ((m + 1 : ℕ) : ℝ)) := by
          have hMge : (L : ℝ) ≤ (M : ℝ) := by
            exact_mod_cast le_mul_of_one_le_left (Nat.zero_le L) ha0m_pos
          have hinv : 1 / (M : ℝ) ≤ 1 / (L : ℝ) :=
            one_div_le_one_div_of_le (Nat.cast_pos.mpr hL_pos) hMge
          have hnum : (s_Z : ℝ) + (a₀ m : ℝ) ≤ ((s_Z + o : ℕ) : ℝ) := by push_cast; linarith
          calc ((s_Z : ℝ) + (a₀ m : ℝ)) * (1 / (M : ℝ))
              ≤ ((s_Z + o : ℕ) : ℝ) * (1 / (L : ℝ)) :=
                mul_le_mul hnum hinv (by positivity) (by positivity)
            _ = ((s_Z + o : ℕ) : ℝ) / (L : ℝ) := by ring
            _ ≤ δ ^ 4 / (128 * ((m + 1 : ℕ) : ℝ)) := hL_bound
        have hterm2 : 2 * (a₀ m : ℝ) * ε_H ≤ δ ^ 4 / (256 * ((m + 1 : ℕ) : ℝ)) := by
          have ho_pos : (0 : ℝ) < (o : ℝ) := Nat.cast_pos.mpr (by omega)
          calc 2 * (a₀ m : ℝ) * ε_H
              ≤ 2 * (o : ℝ) * (δ ^ 4 / (512 * ((m + 1 : ℕ) : ℝ) * (o : ℝ))) :=
                mul_le_mul (by linarith) hεH_le_δ hεH_pos.le (by positivity)
            _ = δ ^ 4 / (256 * ((m + 1 : ℕ) : ℝ)) := by field_simp [ho_pos.ne']; ring
        have hterm3 : 8 * (s_Z : ℝ) * ε_Z ≤ δ ^ 4 / (256 * ((m + 1 : ℕ) : ℝ)) := by
          have hden : (0 : ℝ) < 512 * ((m + 1 : ℕ) : ℝ) * (4 * (s_Z : ℝ) + 1) := by positivity
          calc 8 * (s_Z : ℝ) * ε_Z
              ≤ 2 * (4 * (s_Z : ℝ) + 1) *
                  (δ ^ 4 / (512 * ((m + 1 : ℕ) : ℝ) * (4 * (s_Z : ℝ) + 1))) :=
                mul_le_mul (by linarith) hεZ_le_δ hεZ_pos.le (by positivity)
            _ = δ ^ 4 / (256 * ((m + 1 : ℕ) : ℝ)) := by field_simp [hden.ne']; ring
        have hadd : δ ^ 4 / (128 * ((m + 1 : ℕ) : ℝ)) + δ ^ 4 / (256 * ((m + 1 : ℕ) : ℝ)) +
            δ ^ 4 / (256 * ((m + 1 : ℕ) : ℝ)) = δ ^ 4 / (64 * ((m + 1 : ℕ) : ℝ)) := by ring
        linarith
      exact hcard_le.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)))
  · -- Case B: `K₁` is disjoint from `crossEdgesOf P₀.cluster m`.
    have hK1_out : K₁ ⊆ crossEdgesOf P₁e.cluster m \ crossEdgesOf P₀.cluster m := fun e he ↦
      mem_sdiff.mpr ⟨(mem_crossCliquesOf.mp he).1, fun h0 ↦ hhit ⟨e, mem_inter.mpr ⟨he, h0⟩⟩⟩
    let B_out : Finset (Fin s_Z) :=
      univ.filter fun c ↦ Z c ⊆ (univ : Finset V).powersetCard m \ crossEdgesOf P₀.cluster m
    have hBout_cov : B_out.biUnion (fun c ↦ Z' c ∩ K₁) =
        ((univ : Finset V).powersetCard m) ∩ K₁ := by
      ext e; simp only [mem_biUnion, mem_inter, B_out, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨c, hc, heZ', heK⟩
        exact ⟨(mem_sdiff.mp ((hZ'_pres c).2 hc heZ')).1, heK⟩
      · rintro ⟨hepow, heK⟩
        rcases mem_biUnion.mp (hZ'_cov.symm ▸ hepow) with ⟨c, _, heZ'⟩
        rcases hZ_refP0 c with ⟨D, hD, hcD⟩ | hcout
        · have heD : e ∈ D := (hZ'_pres c).1 D hD hcD heZ'
          have hDcross : D ⊆ crossEdgesOf P₀.cluster m :=
            P₀.parts_cover m hmI0 ▸ subset_biUnion_of_mem id hD
          exact absurd (hDcross heD) (mem_sdiff.mp (hK1_out heK)).2
        · exact ⟨c, hcout, heZ', heK⟩
    have hBcard_le : (#B_out : ℝ) ≤ (s_Z : ℝ) := by
      exact_mod_cast (card_le_univ B_out).trans (by simp)
    have hε_tot : ε_H + 4 * (#B_out : ℝ) * ε_Z ≤ 1 := by
      have : 4 * (#B_out : ℝ) * ε_Z ≤ 4 * (s_Z : ℝ) * ε_Z :=
        mul_le_mul_of_nonneg_right (by linarith) hεZ_pos.le
      linarith
    have hcard_B : (1 : ℝ) + ((M + 1 : ℕ) : ℝ) + (#Qhat : ℝ) <
        (3 / 2 : ℝ) * (min ε_Z (ε_H + 4 * (#B_out : ℝ) * ε_Z)) ^ 3 *
          (#(polyadSupportedCliques P₁e.finpartition m Qhat) : ℝ) := by
      rw [hK1eq]
      have hnn : 0 ≤ 4 * (#B_out : ℝ) * ε_Z := by positivity
      have hmin_le : min ε_Z ε_H ≤ min ε_Z (ε_H + 4 * (#B_out : ℝ) * ε_Z) :=
        min_le_min_left _ (by linarith)
      have hcube := pow_le_pow_left₀ (lt_min hεZ_pos hεH_pos).le hmin_le 3
      have hRHS : (3 / 2 : ℝ) * (min ε_Z ε_H) ^ 3 * (#K₁ : ℝ) ≤
          (3 / 2 : ℝ) * (min ε_Z (ε_H + 4 * (#B_out : ℝ) * ε_Z)) ^ 3 * (#K₁ : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcube (by norm_num))
          (Nat.cast_nonneg _)
      linarith [hcard_x]
    obtain ⟨part, lbl, hp_disj, hp_cov, hp_reg, hp_imp⟩ :=
      exists_polyad_aligned_slicing hsZ_pos hM_pos hεH_pos hεZ_pos hε_tot
        one_pos (fun c _ ↦ hdZ0 c)
        (isPolyadRegular_complete hεH_pos.le Qhat)
        (fun c₁ _ c₂ _ hne ↦ hZ'_disj hne)
        (by rw [hK1eq]; exact hBout_cov)
        (fun c _ ↦ hregZ c) hcard_B
    have hK1_sub_pow : K₁ ⊆ (univ : Finset V).powersetCard m := fun e he ↦
      mem_powersetCard.mpr ⟨subset_univ _, (mem_crossEdgesOf.mp (mem_crossCliquesOf.mp he).1).1⟩
    rw [hK1eq, inter_eq_right.mpr hK1_sub_pow] at hp_cov; rw [hK1eq] at hp_imp
    have hpart_reg : ∀ c : Fin M, IsPolyadRegular P₁e.finpartition m
        (3 * (ε_H + 4 * (s_Z : ℝ) * ε_Z)) (1 / (M : ℝ)) 1 (part c) Qhat :=
      fun c ↦ (hp_reg c).mono_delta (by nlinarith)
    refine ⟨part, lbl, ?_, hp_disj, hp_cov, hpart_reg, ?_, ?_⟩
    · intro c
      have hε1 : 3 * (ε_H + 4 * (s_Z : ℝ) * ε_Z) ≤ 1 := hε_cell_le_μ.trans hμt_le1
      have habs := (hpart_reg c).abs_density_sub_le (hK1eq.symm ▸ card_pos.mp hK1pos) hε1
      rw [hK1eq] at habs
      have hlo := (abs_le.mp habs).1
      have hpos_d : (0 : ℝ) < (#(part c ∩ K₁) : ℝ) / (#K₁ : ℝ) := by linarith
      have hpos_c : 0 < #(part c ∩ K₁) := by
        by_contra h0; push Not at h0
        rw [show #(part c ∩ K₁) = 0 by omega, Nat.cast_zero, zero_div] at hpos_d
        exact lt_irrefl 0 hpos_d
      exact (card_pos.mp hpos_c).mono inter_subset_left
    · intro c
      exact Or.inr ((subset_biUnion_of_mem part (mem_univ c)).trans (hp_cov.subset.trans hK1_out))
    · refine hp_imp.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      have hMge : (L : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast le_mul_of_one_le_left (Nat.zero_le L) ha0m_pos
      have hinv : 1 / (M : ℝ) ≤ 1 / (L : ℝ) :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr hL_pos) hMge
      have hterm1 : ((#B_out : ℝ) + 1) * (1 / (M : ℝ)) ≤ δ ^ 4 / (128 * ((m + 1 : ℕ) : ℝ)) := by
        have hnum : (#B_out : ℝ) + 1 ≤ ((s_Z + o : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ (o : ℝ) := by exact_mod_cast (by omega : 1 ≤ o)
          push_cast; linarith
        calc ((#B_out : ℝ) + 1) * (1 / (M : ℝ))
            ≤ ((s_Z + o : ℕ) : ℝ) * (1 / (L : ℝ)) :=
              mul_le_mul hnum hinv (by positivity) (by positivity)
          _ = ((s_Z + o : ℕ) : ℝ) / (L : ℝ) := by ring
          _ ≤ δ ^ 4 / (128 * ((m + 1 : ℕ) : ℝ)) := hL_bound
      have hterm2 : 2 * ε_H ≤ δ ^ 4 / (256 * ((m + 1 : ℕ) : ℝ)) := by
        have ho1 : (1 : ℝ) ≤ (o : ℝ) := by exact_mod_cast (by omega : 1 ≤ o)
        have hdiv : δ ^ 4 / (512 * ((m + 1 : ℕ) : ℝ) * (o : ℝ)) ≤
            δ ^ 4 / (512 * ((m + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        have heq : 2 * (δ ^ 4 / (512 * ((m + 1 : ℕ) : ℝ))) =
            δ ^ 4 / (256 * ((m + 1 : ℕ) : ℝ)) := by ring
        linarith
      have hterm3 : 8 * (#B_out : ℝ) * ε_Z ≤ δ ^ 4 / (256 * ((m + 1 : ℕ) : ℝ)) := by
        have hden : (0 : ℝ) < 512 * ((m + 1 : ℕ) : ℝ) * (4 * (s_Z : ℝ) + 1) := by positivity
        calc 8 * (#B_out : ℝ) * ε_Z
            ≤ 2 * (4 * (s_Z : ℝ) + 1) *
                (δ ^ 4 / (512 * ((m + 1 : ℕ) : ℝ) * (4 * (s_Z : ℝ) + 1))) :=
              mul_le_mul (by linarith) hεZ_le_δ hεZ_pos.le (by positivity)
          _ = δ ^ 4 / (256 * ((m + 1 : ℕ) : ℝ)) := by field_simp [hden.ne']; ring
      have hadd : δ ^ 4 / (128 * ((m + 1 : ℕ) : ℝ)) + δ ^ 4 / (256 * ((m + 1 : ℕ) : ℝ)) +
          δ ^ 4 / (256 * ((m + 1 : ℕ) : ℝ)) = δ ^ 4 / (64 * ((m + 1 : ℕ) : ℝ)) := by ring
      linarith

/-! ### Helper 1b: Aligned Top-Level Extension of `P₁` -/

private theorem exists_aligned_extension_of_partitionRAL
    {V : Type*} [Fintype V] [DecidableEq V]
    {m o s_Z L T_next T_hi : ℕ} {a₀ aP₁ : ℕ → ℕ}
    {δ η_start μ_next μ_target ε_Z ε_H c_lo C_hi : ℝ}
    (hm : 2 ≤ m) (ho : m + 1 ≤ o) (hsZ_pos : 1 ≤ s_Z) (hL_pos : 1 ≤ L)
    (hTnext_ge : m + 1 ≤ T_next) (hTnext_le_Thi : T_next ≤ T_hi)
    (hTnext_ge_oL : o * L ≤ T_next) (h4Thi_le_n : 4 * T_hi ≤ Fintype.card V)
    (hδ : 0 < δ) (hμnext0 : 0 < μ_next) (hμt_le1 : μ_target ≤ 1)
    (hεZ_pos : 0 < ε_Z) (hεH_pos : 0 < ε_H) (hclo_pos : 0 < c_lo) (hChi_pos : 0 < C_hi)
    (hclo_eq : c_lo = (1 / 2 : ℝ) * (1 / (2 * (T_hi : ℝ))) ^ m * (1 / (T_hi : ℝ)) ^ (2 ^ m))
    (hChi_eq : C_hi = (3 / 2 : ℝ) * (2 : ℝ) ^ m)
    (hL_bound : ((s_Z + o : ℕ) : ℝ) / (L : ℝ) ≤ δ ^ 4 / (128 * ((m + 1 : ℕ) : ℝ)))
    (hμ_le_εH : μ_next ≤ ε_H) (hμ_le_ratio : μ_next ≤ ε_H * (c_lo / C_hi))
    (hε_cell_le_μ : 3 * (ε_H + 4 * (s_Z : ℝ) * ε_Z) ≤ μ_target)
    (hε_cell_lt_inv : 3 * (ε_H + 4 * (s_Z : ℝ) * ε_Z) < 1 / ((o * L : ℕ) : ℝ))
    (hεZ_le_μ : ε_Z ≤ μ_target)
    (hεH_le_δ : ε_H ≤ δ ^ 4 / (512 * ((m + 1 : ℕ) : ℝ) * (o : ℝ)))
    (hεZ_le_δ : ε_Z ≤ δ ^ 4 / (512 * ((m + 1 : ℕ) : ℝ) * (4 * (s_Z : ℝ) + 1)))
    (hcard_n : ((o * L + 3 : ℕ) : ℝ) <
      (3 / 2 : ℝ) * (min ε_Z ε_H) ^ 3 * c_lo * (Fintype.card V : ℝ))
    (P₀ : PartitePartitionFamily (m + 1) a₀ V)
    (P₁ : PartitePartitionFamily m aP₁ V)
    (Z Z' : Fin s_Z → Finset (Finset V))
    (hex : P₀.IsExactEquitable η_start μ_next) (hb : P₀.IsBounded o)
    (hP₁_ex : P₁.IsExactEquitable η_start ε_Z) (hP₁_bd : P₁.IsBounded T_next)
    (hP₁_dvd : ∀ j ∈ Icc 1 (m - 1), a₀ j ∣ aP₁ j)
    (hP₁_ref : P₁.Refines (P₀.truncate hm))
    (hZ'_disj : Pairwise fun i j ↦ Disjoint (Z' i) (Z' j))
    (hZ'_cov : univ.biUnion Z' = (univ : Finset V).powersetCard m)
    (hZ'_reg : ∀ i : Fin s_Z, P₁.IsPerfectlyRegular ε_Z (Z' i))
    (hZ_refP0 : ∀ i : Fin s_Z,
      (∃ C ∈ P₀.parts m, Z i ⊆ C) ∨
        Z i ⊆ (univ : Finset V).powersetCard m \ crossEdgesOf P₀.cluster m)
    (hZ'_pres : ∀ i : Fin s_Z,
      (∀ C ∈ P₀.parts m, Z i ⊆ C → Z' i ⊆ C) ∧
        (Z i ⊆ (univ : Finset V).powersetCard m \ crossEdgesOf P₀.cluster m →
          Z' i ⊆ (univ : Finset V).powersetCard m \ crossEdgesOf P₀.cluster m))
    (φ₀ : P₀.Labelling)
    (hcb0 : ∀ j ∈ Icc 1 (m + 1 - 1), ∀ x : AddressSpace a₀ (j + 1) j,
      (#(crossCliquesOf P₀.cluster j (j + 1) (φ₀.polyadOfAddress j x)) : ℝ) ≤
        (3 / 2 : ℝ) * (2 * (Fintype.card V : ℝ) / (a₀ 1 : ℝ)) ^ (j + 1))
    (φ₁ : (P₁.revectorExt (a₀ m * L)).Labelling)
    (hcb1_ne : ∀ (j : ℕ) (hj : j ∈ Icc 1 (m - 1)),
      φ₁.nonemptyAddresses j (mem_Icc.mp hj).2 = univ)
    (hcb1_lo : ∀ j ∈ Icc 1 (m - 1),
      ∀ x : AddressSpace (extendVec aP₁ m (a₀ m * L)) (j + 1) j,
        (1 / 2 : ℝ) * ((Fintype.card V : ℝ) / (2 * (T_next : ℝ))) ^ (j + 1) *
          (1 / (T_next : ℝ)) ^ (2 ^ (j + 1)) ≤
          (#(crossCliquesOf (P₁.revectorExt (a₀ m * L)).cluster j (j + 1)
            (φ₁.polyadOfAddress j x)) : ℝ)) :
    ∃ (P_next : PartitePartitionFamily (m + 1) (extendVec aP₁ m (a₀ m * L)) V)
      (Impure_m : Finset (Finset V)),
      P_next.IsExactEquitable η_start μ_target ∧
      P_next.IsBounded T_next ∧
      P_next.Refines P₀ ∧
      (∀ j ∈ Icc 1 m, a₀ j ∣ extendVec aP₁ m (a₀ m * L) j) ∧
      Impure_m ⊆ (univ : Finset V).powersetCard m ∧
      (#Impure_m : ℝ) ≤ (δ ^ 4 / (64 * ((m + 1 : ℕ) : ℝ))) * ((Fintype.card V).choose m : ℝ) ∧
      (∀ D ∈ P_next.parts m, ∃ c : Fin s_Z, D \ Z' c ⊆ Impure_m) := by
  classical
  let M : ℕ := a₀ m * L
  let P₁e : PartitePartitionFamily m (extendVec aP₁ m M) V := P₁.revectorExt M
  have ha0m_pos : 1 ≤ a₀ m := by
    have hmI : m ∈ Icc 1 (m + 1 - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
    have h := ((P₀.toCanon_isCanonVec hb).1 m hmI).1
    rwa [canonVec_of_mem a₀ hmI] at h
  have ha0m_le : a₀ m ≤ o := P₀.isBounded_iff.mp hb m (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hM_pos : 1 ≤ M := Nat.mul_pos ha0m_pos hL_pos
  have hM_le_oL : M ≤ o * L := Nat.mul_le_mul_right L ha0m_le
  have hm1_le_n : m + 1 ≤ Fintype.card V := by omega
  have hε_cell_lt_invM : 3 * (ε_H + 4 * (s_Z : ℝ) * ε_Z) < 1 / (M : ℝ) := by
    have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hM_leR : (M : ℝ) ≤ ((o * L : ℕ) : ℝ) := by exact_mod_cast hM_le_oL
    exact hε_cell_lt_inv.trans_le (one_div_le_one_div_of_le hM_posR hM_leR)
  have hK1_lo : ∀ x : AddressSpace (extendVec aP₁ m M) m (m - 1),
      c_lo * (Fintype.card V : ℝ) ^ m ≤
        (#(crossCliquesOf P₁e.cluster (m - 1) m (φ₁.topPolyad x)) : ℝ) := fun x ↦ by
    have hsub : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
    have hlo := hcb1_lo (m - 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩) (x.castEll hsub.symm)
    rw [← φ₁.topPolyad_def x, hsub] at hlo
    have hTle : (T_next : ℝ) ≤ (T_hi : ℝ) := by exact_mod_cast hTnext_le_Thi
    have hTpos : (0 : ℝ) < (T_next : ℝ) := Nat.cast_pos.mpr (by omega)
    have hThi_pos : (0 : ℝ) < (T_hi : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (1 / (T_hi : ℝ)) ≤ (1 / (T_next : ℝ)) :=
      one_div_le_one_div_of_le hTpos hTle
    have h3 : (Fintype.card V : ℝ) / (2 * (T_hi : ℝ)) ≤
        (Fintype.card V : ℝ) / (2 * (T_next : ℝ)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
    have hpow1 := pow_le_pow_left₀ (by positivity : 0 ≤ (Fintype.card V : ℝ) / (2 * (T_hi : ℝ)))
      h3 m
    have hpow2 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / (T_hi : ℝ)) h2 (2 ^ m)
    have hrew : c_lo * (Fintype.card V : ℝ) ^ m =
        (1 / 2 : ℝ) * ((Fintype.card V : ℝ) / (2 * (T_hi : ℝ))) ^ m *
          (1 / (T_hi : ℝ)) ^ (2 ^ m) := by
      rw [hclo_eq]; simp only [div_eq_mul_inv, mul_pow, inv_pow]; ring
    rw [hrew]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (by norm_num)) hpow2
      (by positivity) (by positivity)).trans hlo
  have hK0_hi : ∀ Phat' ∈ P₀.polyads (m - 1),
      (#(crossCliquesOf P₀.cluster (m - 1) m Phat') : ℝ) ≤
        C_hi * (Fintype.card V : ℝ) ^ m := fun Phat' hPhat' ↦ by
    have hsub : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
    have hm1 : m - 1 ∈ Icc 1 (m + 1 - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
    rcases (P₀.mem_polyads_iff hm1).mp hPhat' with ⟨J, hJ, rfl⟩
    have hx := hcb0 (m - 1) hm1 (φ₀.addressOfSet (m - 1) (mem_Icc.mp hm1).2 J hJ)
    rw [φ₀.polyadOfAddress_addressOfSet hm1 hJ, hsub] at hx
    have ha1ge1 : (1 : ℝ) ≤ (a₀ 1 : ℝ) := by
      exact_mod_cast (by have := P₀.k_le_a1; omega : 1 ≤ a₀ 1)
    have hdiv : 2 * (Fintype.card V : ℝ) / (a₀ 1 : ℝ) ≤ 2 * (Fintype.card V : ℝ) :=
      div_le_self (by positivity) ha1ge1
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (Fintype.card V : ℝ) / (a₀ 1 : ℝ))
      hdiv m
    have hrew : C_hi * (Fintype.card V : ℝ) ^ m =
        (3 / 2 : ℝ) * (2 * (Fintype.card V : ℝ)) ^ m := by rw [hChi_eq, mul_pow]; ring
    rw [hrew]
    exact hx.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
  have hcard_slicing : ∀ x : AddressSpace (extendVec aP₁ m M) m (m - 1),
      (1 : ℝ) + ((M + 1 : ℕ) : ℝ) + (#(φ₁.topPolyad x) : ℝ) <
        (3 / 2 : ℝ) * (min ε_Z ε_H) ^ 3 *
          (#(crossCliquesOf P₁e.cluster (m - 1) m (φ₁.topPolyad x)) : ℝ) := fun x ↦ by
    have hsub : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
    have hm1 : m - 1 ∈ Icc 1 (m - 1) := mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hQmem : φ₁.topPolyad x ∈ P₁e.polyads (m - 1) := by
      rw [φ₁.topPolyad_def x]
      have hne_addr : x.castEll hsub.symm ∈ φ₁.nonemptyAddresses (m - 1) le_rfl := by
        rw [hcb1_ne (m - 1) hm1]; exact mem_univ _
      exact mem_coe.mp ((φ₁.polyadOfAddress_bijOn hm1).mapsTo (mem_coe.mpr hne_addr))
    have hQcard : (#(φ₁.topPolyad x) : ℝ) ≤ (Fintype.card V : ℝ) ^ (m - 1) := by
      exact_mod_cast P₁e.card_polyad_le_pow hm1 hQmem
    have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
    have hn_pow1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ (m - 1) := one_le_pow₀ hn1
    have hLHS : (1 : ℝ) + ((M + 1 : ℕ) : ℝ) + (#(φ₁.topPolyad x) : ℝ) ≤
        ((o * L + 3 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (m - 1) := by
      have hMoL : ((M + 1 : ℕ) : ℝ) ≤ ((o * L + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hM_le_oL 1
      have hstep1 : (1 : ℝ) + ((M + 1 : ℕ) : ℝ) ≤
          ((o * L + 2 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (m - 1) := by
        have h1 : (1 : ℝ) + ((M + 1 : ℕ) : ℝ) ≤ ((o * L + 2 : ℕ) : ℝ) := by
          push_cast at hMoL ⊢; linarith
        exact h1.trans (le_mul_of_one_le_right (by positivity) hn_pow1)
      have hcast : ((o * L + 3 : ℕ) : ℝ) = ((o * L + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast, add_mul, one_mul]; linarith
    have hpow_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ (m - 1) := by positivity
    have hpow_eq : (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ (m - 1) =
        (Fintype.card V : ℝ) ^ m := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    have hmin_pos : 0 < min ε_Z ε_H := lt_min hεZ_pos hεH_pos
    have hstrict : ((o * L + 3 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (m - 1) <
        (3 / 2 : ℝ) * (min ε_Z ε_H) ^ 3 * (c_lo * (Fintype.card V : ℝ) ^ m) := by
      have := mul_lt_mul_of_pos_right hcard_n hpow_pos
      calc ((o * L + 3 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (m - 1)
          < (3 / 2 : ℝ) * (min ε_Z ε_H) ^ 3 * c_lo * (Fintype.card V : ℝ) *
              (Fintype.card V : ℝ) ^ (m - 1) := this
        _ = (3 / 2 : ℝ) * (min ε_Z ε_H) ^ 3 *
              (c_lo * ((Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ (m - 1))) := by ring
        _ = (3 / 2 : ℝ) * (min ε_Z ε_H) ^ 3 * (c_lo * (Fintype.card V : ℝ) ^ m) := by rw [hpow_eq]
    have hRHS : (3 / 2 : ℝ) * (min ε_Z ε_H) ^ 3 * (c_lo * (Fintype.card V : ℝ) ^ m) ≤
        (3 / 2 : ℝ) * (min ε_Z ε_H) ^ 3 *
          (#(crossCliquesOf P₁e.cluster (m - 1) m (φ₁.topPolyad x)) : ℝ) :=
      mul_le_mul_of_nonneg_left (hK1_lo x) (by positivity)
    linarith
  have hslice_x := fun x ↦ exists_polyad_aligned_slice_one hm ho hsZ_pos hL_pos ha0m_pos ha0m_le
    hm1_le_n hδ hμnext0 hμt_le1 hεZ_pos hεH_pos hclo_pos hChi_pos hL_bound hμ_le_εH hμ_le_ratio
    hε_cell_le_μ hε_cell_lt_invM hεH_le_δ hεZ_le_δ P₀ P₁ Z Z' hex hP₁_ref hZ'_disj hZ'_cov
    hZ'_reg hZ_refP0 hZ'_pres φ₀ hK0_hi φ₁ hcb1_ne x (hK1_lo x) (hcard_slicing x)
  -- Extend `P₁e` to `P_next : PartitePartitionFamily (m + 1) (extendVec aP₁ m M) V`.
  have hext_m : extendVec aP₁ m M m = M := extendVec_self aP₁ hm M
  let topCell (x : AddressSpace (extendVec aP₁ m M) m (m - 1))
      (c : Fin (extendVec aP₁ m M m)) : Finset (Finset V) :=
    (hslice_x x).choose (c.cast hext_m)
  let topLbl (x : AddressSpace (extendVec aP₁ m M) m (m - 1))
      (c : Fin (extendVec aP₁ m M m)) : Fin s_Z :=
    (hslice_x x).choose_spec.choose (c.cast hext_m)
  have hm1_le_b1 : m + 1 ≤ extendVec aP₁ m M 1 := by
    have h1 : m + 1 ≤ a₀ 1 := P₀.k_le_a1
    have h2 : a₀ 1 ∣ aP₁ 1 := hP₁_dvd 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hpos : 0 < aP₁ 1 := by have := P₁.k_le_a1; omega
    exact h1.trans (Nat.le_of_dvd hpos h2)
  obtain ⟨P_next, hPn_cl, hPn_parts_lo, hPn_poly_lo, hPn_parts_hi_ex, _, hPn_top_match⟩ :=
    P₁e.extendTop φ₁ hm1_le_b1 hcb1_ne topCell
      (fun x c ↦ (hslice_x x).choose_spec.choose_spec.1 (c.cast hext_m))
      (fun x c₁ c₂ hne ↦ (hslice_x x).choose_spec.choose_spec.2.1
        (fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h))))
      (fun x ↦ by
        have hcov := (hslice_x x).choose_spec.choose_spec.2.2.1
        rw [← hcov]; ext e; simp only [mem_biUnion, mem_univ, true_and, topCell]
        exact ⟨fun ⟨c, hc⟩ ↦ ⟨c.cast hext_m, hc⟩,
          fun ⟨c, hc⟩ ↦ ⟨c.cast hext_m.symm, by simpa using hc⟩⟩)
  have hPn_fin : P_next.finpartition = P₁e.finpartition :=
    Finpartition.ext (by simp [PartitePartitionFamily.finpartition_parts, hPn_cl])
  have hPn_ex : P_next.IsExactEquitable η_start μ_target := by
    have hP1e_ex := (P₁e.isExactEquitable_iff).mp (P₁.revectorExt_isExactEquitable hP₁_ex M)
    refine P_next.isExactEquitable_iff.mpr
      ⟨hP1e_ex.1, fun s' ↦ hPn_cl ▸ hP1e_ex.2.1 s', fun j hj Phat hPhat C hC hCsub ↦ ?_⟩
    by_cases hjm : j ≤ m - 1
    · have hj' : j ∈ Icc 2 (m - 1) := mem_Icc.mpr ⟨(mem_Icc.mp hj).1, hjm⟩
      have hj1 : j - 1 ∈ Icc 1 (m - 1) :=
        mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega, by omega⟩
      rw [hPn_parts_lo j hj'] at hC; rw [hPn_poly_lo (j - 1) hj1] at hPhat; rw [hPn_fin]
      exact (hP1e_ex.2.2 j hj' Phat hPhat C hC (hPn_cl ▸ hCsub)).mono_delta hεZ_le_μ
    · obtain rfl : j = m := by have := (mem_Icc.mp hj).2; omega
      obtain ⟨x, c, rfl, rfl⟩ := hPn_top_match Phat hPhat C hC hCsub
      rw [hPn_fin, hext_m]
      exact ((hslice_x x).choose_spec.choose_spec.2.2.2.1 (c.cast hext_m)).mono_delta hε_cell_le_μ
  have hPn_bd : P_next.IsBounded T_next := by
    refine P_next.isBounded_iff.mpr fun j hj ↦ ?_
    by_cases hjm : j ≤ m - 1
    · have hj' : j ∈ Icc 1 (m - 1) := mem_Icc.mpr ⟨(mem_Icc.mp hj).1, hjm⟩
      rw [extendVec_of_ne aP₁ (by omega) M]
      exact P₁.isBounded_iff.mp hP₁_bd j hj'
    · obtain rfl : j = m := by have := (mem_Icc.mp hj).2; omega
      rw [hext_m]; exact hM_le_oL.trans hTnext_ge_oL
  have hPn_ref : P_next.Refines P₀ := by
    have hP1r := (P₁e.refines_iff).mp (P₁.revectorExt_refines hP₁_ref M)
    refine P_next.refines_iff.mpr ⟨?_, fun j hj C hC ↦ ?_⟩
    · rw [hPn_cl]; simpa only [P₀.truncate_cluster hm] using hP1r.1
    · by_cases hjm : j ≤ m - 1
      · have hj' : j ∈ Icc 2 (m - 1) := mem_Icc.mpr ⟨(mem_Icc.mp hj).1, hjm⟩
        rw [hPn_cl]; rw [hPn_parts_lo j hj'] at hC
        simpa only [P₀.truncate_cluster hm, P₀.truncate_parts hm] using hP1r.2 j hj' C hC
      · obtain rfl : j = m := by have := (mem_Icc.mp hj).2; omega
        obtain ⟨x, c, rfl⟩ := hPn_parts_hi_ex C hC
        rw [hPn_cl]
        exact (hslice_x x).choose_spec.choose_spec.2.2.2.2.1 (c.cast hext_m)
  have hPn_dvd : ∀ j ∈ Icc 1 m, a₀ j ∣ extendVec aP₁ m M j := fun j hj ↦ by
    by_cases hjm : j ≤ m - 1
    · rw [extendVec_of_ne aP₁ (by omega) M]
      exact hP₁_dvd j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, hjm⟩)
    · have hjeq : j = m := by have := (mem_Icc.mp hj).2; omega
      rw [hjeq, hext_m]; exact dvd_mul_right (a₀ m) L
  let Impure_m : Finset (Finset V) :=
    (univ : Finset (AddressSpace (extendVec aP₁ m M) m (m - 1))).biUnion fun x ↦
      (univ : Finset (Fin (extendVec aP₁ m M m))).biUnion fun c ↦
        topCell x c \ Z' (topLbl x c)
  have hImp_sub : Impure_m ⊆ (univ : Finset V).powersetCard m :=
    biUnion_subset.mpr fun x _ ↦ biUnion_subset.mpr fun c _ f hf ↦ by
      have hcov := (hslice_x x).choose_spec.choose_spec.2.2.1
      have hfK : f ∈ crossCliquesOf P₁e.cluster (m - 1) m (φ₁.topPolyad x) :=
        hcov ▸ mem_biUnion.mpr ⟨c.cast hext_m, mem_univ _, (mem_sdiff.mp hf).1⟩
      exact mem_powersetCard.mpr
        ⟨subset_univ _, (mem_crossEdgesOf.mp (mem_crossCliquesOf.mp hfK).1).1⟩
  have hImp_card : (#Impure_m : ℝ) ≤
      (δ ^ 4 / (64 * ((m + 1 : ℕ) : ℝ))) * ((Fintype.card V).choose m : ℝ) := by
    have hsub : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
    have hm1 : m - 1 ∈ Icc 1 (m - 1) := mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hdisj_K : (Set.univ : Set (AddressSpace (extendVec aP₁ m M) m (m - 1))).PairwiseDisjoint
        (fun x ↦ crossCliquesOf P₁e.cluster (m - 1) m (φ₁.topPolyad x)) := by
      intro x₁ _ x₂ _ hne
      have hbij := φ₁.polyadOfAddress_bijOn hm1
      have hx₁ : x₁.castEll hsub.symm ∈ φ₁.nonemptyAddresses (m - 1) le_rfl := by
        rw [hcb1_ne (m - 1) hm1]; exact mem_univ _
      have hx₂ : x₂.castEll hsub.symm ∈ φ₁.nonemptyAddresses (m - 1) le_rfl := by
        rw [hcb1_ne (m - 1) hm1]; exact mem_univ _
      have hPne : φ₁.topPolyad x₁ ≠ φ₁.topPolyad x₂ := fun heq ↦ hne (by
        rw [φ₁.topPolyad_def, φ₁.topPolyad_def] at heq
        have := hbij.injOn (mem_coe.mpr hx₁) (mem_coe.mpr hx₂) heq
        simpa [AddressSpace.castEll_castEll] using congrArg (AddressSpace.castEll hsub) this)
      exact P₁e.polyads_crossCliques_disjoint (mem_Icc.mpr ⟨hm, le_rfl⟩)
        (by rw [φ₁.topPolyad_def]; exact mem_coe.mp (hbij.mapsTo (mem_coe.mpr hx₁)))
        (by rw [φ₁.topPolyad_def]; exact mem_coe.mp (hbij.mapsTo (mem_coe.mpr hx₂))) hPne
    have hsum_K : (∑ x : AddressSpace (extendVec aP₁ m M) m (m - 1),
        (#(crossCliquesOf P₁e.cluster (m - 1) m (φ₁.topPolyad x)) : ℝ)) ≤
        ((Fintype.card V).choose m : ℝ) := by
      have hbi_sub : ((univ : Finset (AddressSpace (extendVec aP₁ m M) m (m - 1))).biUnion
          fun x ↦ crossCliquesOf P₁e.cluster (m - 1) m (φ₁.topPolyad x)) ⊆
          (univ : Finset V).powersetCard m :=
        biUnion_subset.mpr fun x _ f hf ↦ mem_powersetCard.mpr
          ⟨subset_univ _, (mem_crossEdgesOf.mp (mem_crossCliquesOf.mp hf).1).1⟩
      have hcard_bi : (∑ x : AddressSpace (extendVec aP₁ m M) m (m - 1),
          #(crossCliquesOf P₁e.cluster (m - 1) m (φ₁.topPolyad x))) =
          #((univ : Finset (AddressSpace (extendVec aP₁ m M) m (m - 1))).biUnion
            fun x ↦ crossCliquesOf P₁e.cluster (m - 1) m (φ₁.topPolyad x)) :=
        (card_biUnion (fun x₁ _ x₂ _ hne ↦ hdisj_K (Set.mem_univ x₁) (Set.mem_univ x₂) hne)).symm
      have hnat : (∑ x : AddressSpace (extendVec aP₁ m M) m (m - 1),
          #(crossCliquesOf P₁e.cluster (m - 1) m (φ₁.topPolyad x))) ≤
          (Fintype.card V).choose m := by
        rw [hcard_bi]; simpa [card_powersetCard, card_univ] using card_le_card hbi_sub
      exact_mod_cast hnat
    have hstep1 : (#Impure_m : ℝ) ≤ ∑ x : AddressSpace (extendVec aP₁ m M) m (m - 1),
        (#((univ : Finset (Fin (extendVec aP₁ m M m))).biUnion
          fun c ↦ topCell x c \ Z' (topLbl x c)) : ℝ) := by exact_mod_cast card_biUnion_le
    have hstep2 : ∀ x : AddressSpace (extendVec aP₁ m M) m (m - 1),
        (#((univ : Finset (Fin (extendVec aP₁ m M m))).biUnion
          fun c ↦ topCell x c \ Z' (topLbl x c)) : ℝ) ≤
        (δ ^ 4 / (64 * ((m + 1 : ℕ) : ℝ))) *
          (#(crossCliquesOf P₁e.cluster (m - 1) m (φ₁.topPolyad x)) : ℝ) := fun x ↦ by
      have heq_bi : ((univ : Finset (Fin (extendVec aP₁ m M m))).biUnion
          fun c ↦ topCell x c \ Z' (topLbl x c)) =
          ((univ : Finset (Fin M)).biUnion
            fun c ↦ (hslice_x x).choose c \ Z' ((hslice_x x).choose_spec.choose c)) := by
        ext f; simp only [mem_biUnion, mem_univ, true_and, topCell, topLbl]
        exact ⟨fun ⟨c, hf⟩ ↦ ⟨c.cast hext_m, hf⟩,
          fun ⟨c, hf⟩ ↦ ⟨c.cast hext_m.symm, by simpa using hf⟩⟩
      rw [heq_bi]; exact (hslice_x x).choose_spec.choose_spec.2.2.2.2.2
    calc (#Impure_m : ℝ)
        ≤ ∑ x, (#((univ : Finset (Fin (extendVec aP₁ m M m))).biUnion
            fun c ↦ topCell x c \ Z' (topLbl x c)) : ℝ) := hstep1
      _ ≤ ∑ x, (δ ^ 4 / (64 * ((m + 1 : ℕ) : ℝ))) *
            (#(crossCliquesOf P₁e.cluster (m - 1) m (φ₁.topPolyad x)) : ℝ) :=
          sum_le_sum fun x _ ↦ hstep2 x
      _ = (δ ^ 4 / (64 * ((m + 1 : ℕ) : ℝ))) *
            ∑ x, (#(crossCliquesOf P₁e.cluster (m - 1) m (φ₁.topPolyad x)) : ℝ) := by rw [mul_sum]
      _ ≤ (δ ^ 4 / (64 * ((m + 1 : ℕ) : ℝ))) * ((Fintype.card V).choose m : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_K (by positivity)
  refine ⟨P_next, Impure_m, hPn_ex, hPn_bd, hPn_ref, hPn_dvd, hImp_sub, hImp_card, fun D hD ↦ ?_⟩
  obtain ⟨xD, cD, rfl⟩ := hPn_parts_hi_ex D hD
  refine ⟨topLbl xD cD,
    (subset_biUnion_of_mem (fun c ↦ topCell xD c \ Z' (topLbl xD c)) (mem_univ cD)).trans
      (subset_biUnion_of_mem (fun x ↦ (univ : Finset _).biUnion
        fun c ↦ topCell x c \ Z' (topLbl x c)) (mem_univ xD))⟩

/-! ### Helper 2: Energy Boost from Aligned Extension -/

private theorem energy_boost_of_aligned_extension
    {V : Type*} [Fintype V] [DecidableEq V]
    {m s s_Z r : ℕ} {a₀ a_next : ℕ → ℕ} {δ η_start μ_next : ℝ}
    (hm : 2 ≤ m) (hδ : 0 < δ)
    (hηs_le_δ : ((m + 1 : ℕ) : ℝ) ^ 2 * η_start ≤ δ ^ 4 / 32)
    (P₀ : PartitePartitionFamily (m + 1) a₀ V)
    (P_next : PartitePartitionFamily (m + 1) a_next V)
    (χ : Finset V → Fin s)
    (badPolyads : Finset (Finset (Finset V)))
    (hbad_mem : ∀ Phat, Phat ∈ badPolyads ↔ Phat ∈ P₀.polyads m ∧
      ¬ ∀ b : Fin s, IsPolyadSelfRegular P₀.finpartition (m + 1) δ 1
        ((crossCliquesOf P₀.cluster m (m + 1) Phat).filter fun e ↦ χ e = b) Phat)
    (hwit_ex : ∀ Phat ∈ badPolyads,
      ∃ (b₀ : Fin s) (W_p : Finset (Finset V)),
        W_p ⊆ Phat ∧
        let B := crossCliquesOf P₀.cluster m (m + 1) Phat
        let U := crossCliquesOf P₀.cluster m (m + 1) W_p
        U ⊆ B ∧ δ * (#B : ℝ) ≤ (#U : ℝ) ∧
          δ ≤ |colorDensity χ U b₀ - colorDensity χ B b₀|)
    (W : Finset (Finset (Finset V)))
    (hW_mem : ∀ Phat (hP : Phat ∈ badPolyads), (hwit_ex Phat hP).choose_spec.choose ∈ W)
    (Z Z' : Fin s_Z → Finset (Finset V)) (Impure_m : Finset (Finset V))
    (hZ_cov : univ.biUnion Z = (univ : Finset V).powersetCard m)
    (hZ'_cov : univ.biUnion Z' = (univ : Finset V).powersetCard m)
    (hZ_refW : ∀ i : Fin s_Z, ∀ w ∈ W, Z i ⊆ w ∨ Disjoint (Z i) w)
    (hZ'_diff : (∑ i : Fin s_Z, (#(Z' i ∆ Z i) : ℝ)) ≤
      (δ ^ 4 / (64 * ((m + 1 : ℕ) : ℝ))) * ((Fintype.card V).choose m : ℝ))
    (hImp_sub : Impure_m ⊆ (univ : Finset V).powersetCard m)
    (hImp_card : (#Impure_m : ℝ) ≤
      (δ ^ 4 / (64 * ((m + 1 : ℕ) : ℝ))) * ((Fintype.card V).choose m : ℝ))
    (hD_lbl : ∀ D ∈ P_next.parts m, ∃ c : Fin s_Z, D \ Z' c ⊆ Impure_m)
    (hex : P₀.IsExactEquitable η_start μ_next)
    (hPn_ref : P_next.Refines P₀)
    (ha1_le3 : 3 * a₀ 1 ≤ Fintype.card V) (h2m1 : 2 * (m + 1) ≤ Fintype.card V)
    (hreg0 : δ * ((Fintype.card V).choose (m + 1) : ℝ) < (#(P₀.irregularPolyadEdges δ χ) : ℝ))
    (henergy : 1 - ((r + 1 : ℕ) : ℝ) * (δ ^ 4 / 4) <
      colorEnergy ((univ : Finset V).powersetCard (m + 1)) χ P₀.polyadBlocks) :
    1 - (r : ℝ) * (δ ^ 4 / 4) <
      colorEnergy ((univ : Finset V).powersetCard (m + 1)) χ P_next.polyadBlocks := by
  classical
  let Edited_m : Finset (Finset V) := (univ : Finset (Fin s_Z)).biUnion fun c ↦ Z' c ∆ Z c
  let Bad_m : Finset (Finset V) := Edited_m ∪ Impure_m
  have hBad_sub_pow : Bad_m ⊆ (univ : Finset V).powersetCard m := by
    refine union_subset (biUnion_subset.mpr fun c _ f hf ↦ ?_) hImp_sub
    have hZsub : Z c ⊆ (univ : Finset V).powersetCard m :=
      hZ_cov ▸ subset_biUnion_of_mem Z (mem_univ c)
    have hZ'sub : Z' c ⊆ (univ : Finset V).powersetCard m :=
      hZ'_cov ▸ subset_biUnion_of_mem Z' (mem_univ c)
    rcases mem_symmDiff.mp hf with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hZ'sub h1
    · exact hZsub h1
  have hBad_card : (#Bad_m : ℝ) ≤
      (δ ^ 4 / (32 * ((m + 1 : ℕ) : ℝ))) * ((Fintype.card V).choose m : ℝ) := by
    have h1 : (#Bad_m : ℝ) ≤ (#Edited_m : ℝ) + (#Impure_m : ℝ) := by
      exact_mod_cast card_union_le Edited_m Impure_m
    have h2 : (#Edited_m : ℝ) ≤ ∑ c : Fin s_Z, (#(Z' c ∆ Z c) : ℝ) := by
      exact_mod_cast card_biUnion_le
    have hadd : (δ ^ 4 / (64 * ((m + 1 : ℕ) : ℝ))) * ((Fintype.card V).choose m : ℝ) +
        (δ ^ 4 / (64 * ((m + 1 : ℕ) : ℝ))) * ((Fintype.card V).choose m : ℝ) =
        (δ ^ 4 / (32 * ((m + 1 : ℕ) : ℝ))) * ((Fintype.card V).choose m : ℝ) := by ring
    linarith
  set Ω : Finset (Finset V) := (univ : Finset V).powersetCard (m + 1)
  set Ω_good : Finset (Finset V) :=
    (crossEdgesOf P₀.cluster (m + 1)).filter fun e ↦ ∀ f ∈ e.powersetCard m, f ∉ Bad_m
  have hΩ_sdiff : (#(Ω \ Ω_good) : ℝ) ≤
      (δ ^ 4 / 16) * ((Fintype.card V).choose (m + 1) : ℝ) := by
    let BadExt : Finset (Finset V) := Ω.filter fun e ↦ ∃ f ∈ e.powersetCard m, f ∈ Bad_m
    have hsub_u : Ω \ Ω_good ⊆ (Ω \ crossEdgesOf P₀.cluster (m + 1)) ∪ BadExt := by
      intro e he
      rcases mem_sdiff.mp he with ⟨heΩ, henot⟩
      by_cases hcr : e ∈ crossEdgesOf P₀.cluster (m + 1)
      · refine mem_union_right _ (mem_filter.mpr ⟨heΩ, ?_⟩)
        by_contra hall; push Not at hall
        exact henot (mem_filter.mpr ⟨hcr, hall⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨heΩ, hcr⟩)
    have hcard_u : (#(Ω \ Ω_good) : ℝ) ≤
        (#(Ω \ crossEdgesOf P₀.cluster (m + 1)) : ℝ) + (#BadExt : ℝ) := by
      exact_mod_cast (card_le_card hsub_u).trans (card_union_le _ _)
    have hnoncross : (#(Ω \ crossEdgesOf P₀.cluster (m + 1)) : ℝ) ≤
        (δ ^ 4 / 32) * ((Fintype.card V).choose (m + 1) : ℝ) :=
      (hex.card_sdiff_crossEdgesOf_le ha1_le3).trans
        (mul_le_mul_of_nonneg_right hηs_le_δ (Nat.cast_nonneg _))
    have hbadext : (#BadExt : ℝ) ≤ (δ ^ 4 / 32) * ((Fintype.card V).choose (m + 1) : ℝ) := by
      have hcm_pos : (0 : ℝ) < ((Fintype.card V).choose m : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hlift : (#BadExt : ℝ) * ((Fintype.card V).choose m : ℝ) ≤
          ((m + 1 : ℕ) : ℝ) * (#Bad_m : ℝ) * ((Fintype.card V).choose (m + 1) : ℝ) :=
        card_bad_extensions_le Bad_m hBad_sub_pow
      have hmul : (#BadExt : ℝ) * ((Fintype.card V).choose m : ℝ) ≤
          ((δ ^ 4 / 32) * ((Fintype.card V).choose (m + 1) : ℝ)) *
            ((Fintype.card V).choose m : ℝ) := by
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        calc (#BadExt : ℝ) * ((Fintype.card V).choose m : ℝ)
            ≤ ((m + 1 : ℕ) : ℝ) * (#Bad_m : ℝ) * ((Fintype.card V).choose (m + 1) : ℝ) := hlift
          _ ≤ ((m + 1 : ℕ) : ℝ) *
                ((δ ^ 4 / (32 * ((m + 1 : ℕ) : ℝ))) * ((Fintype.card V).choose m : ℝ)) *
                ((Fintype.card V).choose (m + 1) : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBad_card hm1_pos.le)
                (Nat.cast_nonneg _)
          _ = ((δ ^ 4 / 32) * ((Fintype.card V).choose (m + 1) : ℝ)) *
                ((Fintype.card V).choose m : ℝ) := by field_simp [hm1_pos.ne']
      exact le_of_mul_le_mul_right hmul hcm_pos
    linarith
  let P_bad : Finset (Finset (Finset V)) :=
    badPolyads.image (crossCliquesOf P₀.cluster m (m + 1))
  have hbad_sub : badPolyads ⊆ P₀.polyads m := fun Phat hP ↦ (hbad_mem Phat).mp hP |>.1
  have hbad_sum : (∑ B ∈ P_bad, (#B : ℝ)) = (#(P₀.irregularPolyadEdges δ χ) : ℝ) := by
    have hbi_eq : P_bad.biUnion id = P₀.irregularPolyadEdges δ χ := by
      ext e
      simp only [P_bad, mem_biUnion, mem_image, hbad_mem, id,
        P₀.mem_irregularPolyadEdges, Nat.add_sub_cancel]
      exact ⟨fun ⟨_, ⟨Phat, ⟨hPhat, hnot⟩, rfl⟩, he⟩ ↦ ⟨Phat, hPhat, hnot, he⟩,
        fun ⟨Phat, hPhat, hnot, he⟩ ↦ ⟨_, ⟨Phat, ⟨hPhat, hnot⟩, rfl⟩, he⟩⟩
    have hdisj_bad : (P_bad : Set (Finset (Finset V))).PairwiseDisjoint id :=
      P₀.polyadBlocks_pairwiseDisjoint.subset (Finset.coe_subset.mpr
        (by simpa only [P₀.polyadBlocks_def, Nat.add_sub_cancel] using image_subset_image hbad_sub))
    rw [← hbi_eq, card_biUnion (fun B₁ h₁ B₂ h₂ hne ↦ hdisj_bad h₁ h₂ hne)]
    simp only [Nat.cast_sum, id]
  have hboost := rawEnergy_boost_of_partial_refines_irregular (Ω := Ω) (Ω_good := Ω_good)
    χ P₀.polyadBlocks_pairwiseDisjoint P_next.polyadBlocks_pairwiseDisjoint
    P₀.polyadBlocks_subset P_next.polyadBlocks_subset
    (by rw [P_next.polyadBlocks_biUnion]
        exact (filter_subset _ _).trans (hPn_ref.crossEdgesOf_subset (m + 1)))
    (by simpa only [P₀.polyadBlocks_def, Nat.add_sub_cancel] using image_subset_image hbad_sub)
    (fun C hC hne ↦ by
      obtain ⟨B, hB, hCB⟩ := P_next.polyadBlocks_refines_of_refines hPn_ref hC
        (hne.mono (inter_subset_inter_left (filter_subset _ _)))
      exact ⟨B, hB, inter_subset_left.trans hCB⟩)
    hδ.le
    (fun B hB ↦ by
      rcases mem_image.mp hB with ⟨Phat, hPhat, rfl⟩
      set b₀ := (hwit_ex Phat hPhat).choose
      set W_p := (hwit_ex Phat hPhat).choose_spec.choose
      have hspec_w := (hwit_ex Phat hPhat).choose_spec.choose_spec
      have hWp_in_W : W_p ∈ W := hW_mem Phat hPhat
      refine ⟨crossCliquesOf P₀.cluster m (m + 1) W_p, hspec_w.2.1, b₀,
        hspec_w.2.2.1, hspec_w.2.2.2, fun C hC _ hCB ↦ ?_⟩
      simp only [P_next.polyadBlocks_def, Nat.add_sub_cancel] at hC
      rcases mem_image.mp hC with ⟨Qhat_n, hQhat_n, rfl⟩
      by_cases hmeet : ∃ e₁ ∈ crossCliquesOf P_next.cluster m (m + 1) Qhat_n ∩ Ω_good,
          e₁ ∈ crossCliquesOf P₀.cluster m (m + 1) W_p
      · refine Or.inl fun e₂ he₂ ↦ ?_
        obtain ⟨e₁, he₁, he₁U⟩ := hmeet
        refine mem_crossCliquesOf.mpr ⟨(mem_crossCliquesOf.mp (hCB he₂)).1, fun f₂ hf₂ ↦ ?_⟩
        have hmIcc : m ∈ Icc 1 (m + 1 - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
        have hf₂Q : f₂ ∈ Qhat_n := (mem_crossCliquesOf.mp (mem_inter.mp he₂).1).2 hf₂
        have hQeq : Qhat_n = (e₁.powersetCard m).biUnion (P_next.cellOfEdge m) := by
          have h1 := P_next.polyadOfSet_eq_of_mem_crossCliques hmIcc hQhat_n
            (mem_inter.mp he₁).1
          rw [← h1]
          exact P_next.polyadOfSet_eq_biUnion_cellOfEdge (by omega) (by omega)
            (mem_crossCliquesOf.mp (mem_inter.mp he₁).1).1
        rw [hQeq] at hf₂Q
        rcases mem_biUnion.mp hf₂Q with ⟨f₁, hf₁, hf₂D⟩
        set D := P_next.cellOfEdge m f₁
        have hf₁cr : f₁ ∈ crossEdgesOf P_next.cluster m :=
          (mem_powersetCard.mp hf₁).2 ▸ P_next.subset_mem_crossEdgesOf
            (mem_crossCliquesOf.mp (mem_inter.mp he₁).1).1 (mem_powersetCard.mp hf₁).1
        have hDspec := P_next.cellOfEdge_mem (mem_Icc.mpr ⟨hm, by omega⟩) hf₁cr
        obtain ⟨lblD, hsub_imp⟩ := hD_lbl D hDspec.1
        have hf₁_nb : f₁ ∉ Bad_m := (mem_filter.mp (mem_inter.mp he₁).2).2 f₁ hf₁
        have hf₂_nb : f₂ ∉ Bad_m := (mem_filter.mp (mem_inter.mp he₂).2).2 f₂ hf₂
        have hf₁Z' : f₁ ∈ Z' lblD := by
          by_contra hnot
          exact hf₁_nb (subset_union_right (hsub_imp (mem_sdiff.mpr ⟨hDspec.2, hnot⟩)))
        have hf₂Z' : f₂ ∈ Z' lblD := by
          by_contra hnot
          exact hf₂_nb (subset_union_right (hsub_imp (mem_sdiff.mpr ⟨hf₂D, hnot⟩)))
        have hsub_ed : Z' lblD ∆ Z lblD ⊆ Bad_m :=
          (subset_biUnion_of_mem (fun c ↦ Z' c ∆ Z c) (mem_univ lblD)).trans subset_union_left
        have hf₁Z : f₁ ∈ Z lblD := by
          by_contra hnot; exact hf₁_nb (hsub_ed (mem_symmDiff.mpr (Or.inl ⟨hf₁Z', hnot⟩)))
        have hf₂Z : f₂ ∈ Z lblD := by
          by_contra hnot; exact hf₂_nb (hsub_ed (mem_symmDiff.mpr (Or.inl ⟨hf₂Z', hnot⟩)))
        have hf₁W : f₁ ∈ W_p := (mem_crossCliquesOf.mp he₁U).2 hf₁
        rcases hZ_refW lblD W_p hWp_in_W with hZW | hZdisj
        · exact hZW hf₂Z
        · exact absurd hf₁W (Finset.disjoint_left.mp hZdisj hf₁Z)
      · push Not at hmeet
        exact Or.inr (Finset.disjoint_left.mpr hmeet))
  have hΩ_card : (#Ω : ℝ) = ((Fintype.card V).choose (m + 1) : ℝ) := by
    simp [Ω, card_powersetCard, card_univ]
  have hΩ_pos : (0 : ℝ) < (#Ω : ℝ) := by
    rw [hΩ_card]; exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [colorEnergy_def] at henergy ⊢
  have h1 : rawEnergy χ P₀.polyadBlocks + δ ^ 4 * (#Ω : ℝ) <
      rawEnergy χ P_next.polyadBlocks + (δ ^ 4 / 8) * (#Ω : ℝ) := by
    have hbad_gt : δ ^ 4 * (#Ω : ℝ) < δ ^ 3 * (∑ B ∈ P_bad, (#B : ℝ)) := by
      rw [hbad_sum, hΩ_card]
      have hδ3 : 0 < δ ^ 3 := by positivity
      have := mul_lt_mul_of_pos_left hreg0 hδ3
      calc δ ^ 4 * ((Fintype.card V).choose (m + 1) : ℝ)
          = δ ^ 3 * (δ * ((Fintype.card V).choose (m + 1) : ℝ)) := by ring
        _ < δ ^ 3 * (#(P₀.irregularPolyadEdges δ χ) : ℝ) := this
    rw [← hΩ_card] at hΩ_sdiff
    linarith
  have hdiv := div_lt_div_of_pos_right h1 hΩ_pos
  rw [add_div, add_div, mul_div_cancel_right₀ _ hΩ_pos.ne',
    mul_div_cancel_right₀ _ hΩ_pos.ne'] at hdiv
  have hr_cast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
  rw [hr_cast] at henergy
  have hδ4_pos : 0 < δ ^ 4 := by positivity
  linarith

/-! ### Main Inductive Step -/

public section

/-- For `m ≥ 2`, the Partition Regular Approximation Lemma `PartitionRAL m` implies the Refining
Hypergraph Regularity Lemma `RefiningRL (m + 1)` via backward energy-increment induction. -/
theorem refiningRL_of_partitionRAL.{u} {m : ℕ} (hm : 2 ≤ m) (hRAL : PartitionRAL.{u} m) :
    RefiningRL.{u} (m + 1) := by
  classical
  intro _ o_orig s ho_orig hs η δ hη hδ hδ1 ε hε
  let η_start : ℝ := min η (δ ^ 4 / (32 * ((m + 1 : ℕ) : ℝ) ^ 2))
  have hηs_pos : 0 < η_start := lt_min hη (by positivity)
  have hηs_le_η : η_start ≤ η := min_le_left _ _
  have hηs_le_δ : ((m + 1 : ℕ) : ℝ) ^ 2 * η_start ≤ δ ^ 4 / 32 := by
    have h1 : η_start ≤ δ ^ 4 / (32 * ((m + 1 : ℕ) : ℝ) ^ 2) := min_le_right _ _
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
    calc ((m + 1 : ℕ) : ℝ) ^ 2 * η_start
        ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * (δ ^ 4 / (32 * ((m + 1 : ℕ) : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 hm1_pos.le
      _ = δ ^ 4 / 32 := by field_simp [hm1_pos.ne']
  -- Backward energy-increment proposition `StepProp r`.
  let StepProp (r : ℕ) : Prop :=
    ∀ {o : ℕ}, m + 1 ≤ o →
      ∃ (μ : ℝ) (t n₀ : ℕ), 0 < μ ∧ μ ≤ 1 ∧ o ≤ t ∧
        ∀ (V : Type u) [Fintype V] [DecidableEq V] {a₀ : ℕ → ℕ}
          (P₀ : PartitePartitionFamily (m + 1) a₀ V)
          (χ : Finset V → Fin s),
          n₀ ≤ Fintype.card V →
          P₀.IsExactEquitable η_start μ →
          P₀.IsBounded o →
          1 - (r : ℝ) * (δ ^ 4 / 4) <
            colorEnergy ((univ : Finset V).powersetCard (m + 1)) χ P₀.polyadBlocks →
          ∃ (a : ℕ → ℕ) (P : PartitePartitionFamily (m + 1) a V),
            P.IsExactEquitable η (ε a) ∧
            P.IsBounded t ∧
            IsCanonVec (m + 1) t a ∧
            P.Refines P₀ ∧
            (∀ j ∈ Icc 1 m, a₀ j ∣ a j) ∧
            (#(P.irregularPolyadEdges δ χ) : ℝ) ≤ δ * ((Fintype.card V).choose (m + 1) : ℝ)
  have hStep : ∀ r : ℕ, StepProp r := by
    intro r
    induction r with
    | zero =>
      intro o _
      refine ⟨1, o, m + 1, one_pos, le_rfl, le_rfl, fun V _ _ a₀ P₀ χ _ _ _ henergy ↦ ?_⟩
      have hle1 : colorEnergy ((univ : Finset V).powersetCard (m + 1)) χ P₀.polyadBlocks ≤ 1 :=
        colorEnergy_le_one χ P₀.polyadBlocks_pairwiseDisjoint P₀.polyadBlocks_subset
      simp only [Nat.cast_zero, zero_mul, sub_zero] at henergy
      linarith
    | succ r ih =>
      intro o ho
      let N_parts : ℕ := o ^ (2 ^ m)
      let N_poly : ℕ := o ^ (2 ^ (m + 1) - 1)
      let s_Z : ℕ := (N_parts + 1) * 2 ^ N_poly
      have hsZ_pos : 1 ≤ s_Z := Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ (by omega))
      let L : ℕ := Nat.ceil (128 * ((m + 1 : ℕ) : ℝ) * ((s_Z + o : ℕ) : ℝ) / δ ^ 4) + 1
      have hL_pos : 1 ≤ L := by omega
      have hL_bound : ((s_Z + o : ℕ) : ℝ) / (L : ℝ) ≤ δ ^ 4 / (128 * ((m + 1 : ℕ) : ℝ)) := by
        have hLge : 128 * ((m + 1 : ℕ) : ℝ) * ((s_Z + o : ℕ) : ℝ) / δ ^ 4 ≤ (L : ℝ) := by
          have h1 := Nat.le_ceil (128 * ((m + 1 : ℕ) : ℝ) * ((s_Z + o : ℕ) : ℝ) / δ ^ 4)
          have hLcast : (L : ℝ) =
              (Nat.ceil (128 * ((m + 1 : ℕ) : ℝ) * ((s_Z + o : ℕ) : ℝ) / δ ^ 4) : ℝ) + 1 := by
            simp only [L, Nat.cast_add, Nat.cast_one]
          linarith
        have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
        have hden : (0 : ℝ) < 128 * ((m + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff₀ hLposR hden]
        have hδ4 : (0 : ℝ) < δ ^ 4 := by positivity
        have := mul_le_mul_of_nonneg_left hLge hδ4.le
        rw [mul_div_cancel₀ _ hδ4.ne'] at this
        linarith
      -- Invoke `ih` at `T_next a` for every vector `a` BEFORE calling `hRAL`.
      let T_next (a : ℕ → ℕ) : ℕ := max (m + 1) (max (o * L) ((Icc 1 (m - 1)).sup a))
      have hTnext_ge : ∀ a, m + 1 ≤ T_next a := fun a ↦ le_max_left _ _
      let μ_ih (a : ℕ → ℕ) : ℝ := (ih (hTnext_ge a)).choose
      let t_ih (a : ℕ → ℕ) : ℕ := (ih (hTnext_ge a)).choose_spec.choose
      let n_ih (a : ℕ → ℕ) : ℕ := (ih (hTnext_ge a)).choose_spec.choose_spec.choose
      have hih_spec : ∀ a, 0 < μ_ih a ∧ μ_ih a ≤ 1 ∧ T_next a ≤ t_ih a := fun a ↦ by
        have hs' := (ih (hTnext_ge a)).choose_spec.choose_spec.choose_spec
        exact ⟨hs'.1, hs'.2.1, hs'.2.2.1⟩
      let ε_cb (a : ℕ → ℕ) : ℝ :=
        (exists_polyad_card_bounds.{u} hm
          (le_trans (by omega : m ≤ m + 1) (hTnext_ge a))).choose
      have hεcb_pos : ∀ a, 0 < ε_cb a := fun a ↦
        (exists_polyad_card_bounds.{u} hm
          (le_trans (by omega : m ≤ m + 1) (hTnext_ge a))).choose_spec.1
      let ε_Z (a : ℕ → ℕ) : ℝ :=
        min (min (μ_ih a / (24 * (s_Z : ℝ) + 12))
          (min (δ ^ 4 / (512 * ((m + 1 : ℕ) : ℝ) * (4 * (s_Z : ℝ) + 1)))
            (1 / (24 * ((o * L : ℕ) : ℝ) * (4 * (s_Z : ℝ) + 1)))))
          (min (ε_cb a) (1 / (4 * (s_Z : ℝ) + 4)))
      have hεZ_ok : ∀ a, 0 < ε_Z a ∧ ε_Z a ≤ 1 := fun a ↦ by
        have hμp := (hih_spec a).1
        have hcb := hεcb_pos a
        have hoL : (0 : ℝ) < ((o * L : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hL_pos)
        refine ⟨lt_min (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
          (lt_min hcb (by positivity)), ?_⟩
        exact (min_le_right _ _).trans ((min_le_right _ _).trans
          ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) s_Z])))
      let ν_Z : ℝ := δ ^ 4 / (64 * ((m + 1 : ℕ) : ℝ))
      have hνZ_pos : 0 < ν_Z := by positivity
      obtain ⟨μ_Z, t_Z, n_Z, hμZ0, _, hotZ, hRAL_run⟩ :=
        hRAL hm ho hsZ_pos hηs_pos hνZ_pos ε_Z hεZ_ok
      have htZ_pos : 1 ≤ t_Z := by omega
      obtain ⟨μ_min, hμmin0, _, hμmin_le⟩ := exists_min_canonVec (k := m) htZ_pos μ_ih
        (fun a _ ↦ (hih_spec a).1)
      obtain ⟨εZ_min, hεZmin0, _, hεZmin_le⟩ := exists_min_canonVec (k := m) htZ_pos ε_Z
        (fun a _ ↦ (hεZ_ok a).1)
      obtain ⟨t_max, _, htmax_ge⟩ := exists_max_canonVec (k := m) (T := t_Z) t_ih
      obtain ⟨n_max, _, hnmax_ge⟩ := exists_max_canonVec (k := m) (T := t_Z) n_ih
      obtain ⟨ε_o_min, hεomin0, _, hεomin_le⟩ := exists_min_canonVec (k := m + 1) (by omega : 1 ≤ o)
        ε (fun a _ ↦ (hε a).1)
      obtain ⟨ε_cb0, hεcb0_pos, _, hcb0_run⟩ :=
        exists_polyad_card_bounds.{u} (k := m + 1) (t := o) (by omega) ho
      let ε_H_target : ℝ :=
        min (min (μ_min / 6) (δ ^ 4 / (512 * ((m + 1 : ℕ) : ℝ) * (o : ℝ))))
          (min (1 / (12 * ((o * L : ℕ) : ℝ))) (1 / 4))
      have hεH_pos : 0 < ε_H_target := by
        have ho_pos : (0 : ℝ) < (o : ℝ) := Nat.cast_pos.mpr (by omega)
        have hoL : (0 : ℝ) < ((o * L : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hL_pos)
        exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by norm_num))
      let T_hi : ℕ := max (m + 1) (max t_Z (o * L))
      have hThi_pos : (0 : ℝ) < (T_hi : ℝ) := Nat.cast_pos.mpr (by omega)
      let c_lo : ℝ := (1 / 2 : ℝ) * (1 / (2 * (T_hi : ℝ))) ^ m * (1 / (T_hi : ℝ)) ^ (2 ^ m)
      have hclo_pos : 0 < c_lo := by positivity
      let C_hi : ℝ := (3 / 2 : ℝ) * (2 : ℝ) ^ m
      have hChi_pos : 0 < C_hi := by positivity
      let μ_next : ℝ :=
        min (min μ_Z (min ε_o_min ε_cb0)) (min ε_H_target (ε_H_target * (c_lo / C_hi)))
      have hμnext0 : 0 < μ_next :=
        lt_min (lt_min hμZ0 (lt_min hεomin0 hεcb0_pos)) (lt_min hεH_pos (by positivity))
      have hμnext1 : μ_next ≤ 1 :=
        (min_le_right _ _).trans ((min_le_left _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))))
      let ε_sl_min : ℝ := min εZ_min ε_H_target
      have hεsl_pos : 0 < ε_sl_min := lt_min hεZmin0 hεH_pos
      let n_slicing : ℕ :=
        Nat.ceil (((o * L + 3 : ℕ) : ℝ) / ((3 / 2 : ℝ) * ε_sl_min ^ 3 * c_lo)) + 1
      let n_next : ℕ :=
        max (max (max n_Z n_max) (max (4 * T_hi) (2 * (m + 1)))) n_slicing
      refine ⟨μ_next, max o t_max, n_next, hμnext0, hμnext1, le_max_left _ _,
        fun V _ _ a₀ P₀ χ hn hex hb henergy ↦ ?_⟩
      -- Case 1: `P₀` is already `δ`-regular.
      by_cases hreg0 : (#(P₀.irregularPolyadEdges δ χ) : ℝ) ≤
          δ * ((Fintype.card V).choose (m + 1) : ℝ)
      · have hcanon0 : IsCanonVec (m + 1) o (canonVec (m + 1) a₀) := P₀.toCanon_isCanonVec hb
        have hμ_le_ε : μ_next ≤ ε (canonVec (m + 1) a₀) :=
          (min_le_left _ _).trans ((min_le_right _ _).trans
            ((min_le_left _ _).trans (hεomin_le _ hcanon0)))
        have hrefl0 : P₀.Refines P₀ :=
          P₀.refines_iff.mpr ⟨fun A hA ↦ Or.inl ⟨A, hA, subset_rfl⟩,
            fun _ _ C hC ↦ Or.inl ⟨C, hC, subset_rfl⟩⟩
        refine ⟨canonVec (m + 1) a₀, P₀.toCanon,
          (P₀.toCanon_isExactEquitable hex).mono hηs_le_η hμ_le_ε,
          P₀.toCanon.isBounded_iff.mpr fun j hj ↦
            (P₀.toCanon.isBounded_iff.mp (P₀.toCanon_isBounded hb) j hj).trans (le_max_left _ _),
          hcanon0.mono (le_max_left _ _), P₀.toCanon_refines hrefl0,
          fun j hj ↦ by rw [canonVec_of_mem a₀ (by simpa only [Nat.add_sub_cancel] using hj)], ?_⟩
        have hirr_eq : P₀.toCanon.irregularPolyadEdges δ χ = P₀.irregularPolyadEdges δ χ := by
          ext e
          simp only [mem_irregularPolyadEdges, P₀.toCanon_cluster,
            P₀.toCanon_finpartition, P₀.toCanon_polyads (mem_Icc.mpr ⟨by omega, le_rfl⟩)]
          rfl
        rwa [hirr_eq]
      -- Case 2: `P₀` has `> δ * C(|V|, m + 1)` irregular edges.
      push Not at hreg0
      have hμ_le_Z : μ_next ≤ μ_Z := (min_le_left _ _).trans (min_le_left _ _)
      have hμ_le_cb0 : μ_next ≤ ε_cb0 :=
        (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hμ_le_εH : μ_next ≤ ε_H_target := (min_le_right _ _).trans (min_le_left _ _)
      have hμ_le_ratio : μ_next ≤ ε_H_target * (c_lo / C_hi) :=
        (min_le_right _ _).trans (min_le_right _ _)
      let badPolyads : Finset (Finset (Finset V)) :=
        (P₀.polyads m).filter fun Phat ↦
          ¬ ∀ b : Fin s, IsPolyadSelfRegular P₀.finpartition (m + 1) δ 1
              ((crossCliquesOf P₀.cluster m (m + 1) Phat).filter fun e ↦ χ e = b) Phat
      have hwit_ex : ∀ Phat ∈ badPolyads,
          ∃ (b₀ : Fin s) (W_p : Finset (Finset V)),
            W_p ⊆ Phat ∧
            let B := crossCliquesOf P₀.cluster m (m + 1) Phat
            let U := crossCliquesOf P₀.cluster m (m + 1) W_p
            U ⊆ B ∧ δ * (#B : ℝ) ≤ (#U : ℝ) ∧
              δ ≤ |colorDensity χ U b₀ - colorDensity χ B b₀| := fun Phat hP ↦ by
        have hnot := (mem_filter.mp hP).2
        have hnot' : ¬ ∀ b : Fin s, IsPolyadSelfRegular P₀.finpartition (m + 1) δ 1
            ((polyadSupportedCliques P₀.finpartition (m + 1) Phat).filter fun e ↦ χ e = b)
              Phat := by
          simpa only [P₀.polyadSupportedCliques_finpartition (m + 1) Phat, Nat.add_sub_cancel]
            using hnot
        obtain ⟨b₀, Qw, hQw, hUB, hbig, hdev⟩ := exists_witness_of_not_selfRegular hnot'
        have hUeq : (univ : Finset (Fin 1)).biUnion
            (fun i ↦ polyadSupportedCliques P₀.finpartition (m + 1) (Qw i)) =
            crossCliquesOf P₀.cluster m (m + 1) (Qw 0) := by
          ext e; simp [P₀.polyadSupportedCliques_finpartition (m + 1) (Qw 0)]
        have hPeq : polyadSupportedCliques P₀.finpartition (m + 1) Phat =
            crossCliquesOf P₀.cluster m (m + 1) Phat := by
          simpa only [Nat.add_sub_cancel] using P₀.polyadSupportedCliques_finpartition (m + 1) Phat
        rw [hUeq, hPeq] at hUB hbig hdev
        exact ⟨b₀, Qw 0, hQw 0, hUB, hbig, hdev⟩
      let witOf (Phat : Finset (Finset V)) : Finset (Finset V) :=
        if h : Phat ∈ badPolyads then (hwit_ex Phat h).choose_spec.choose else ∅
      let W : Finset (Finset (Finset V)) := badPolyads.image witOf
      have hNp_bd : #(P₀.parts m) ≤ N_parts :=
        P₀.card_parts_le_of_bounded hb (mem_Icc.mpr ⟨hm, by omega⟩)
      have hNw_bd : #W ≤ N_poly :=
        card_image_le.trans ((card_le_card (filter_subset _ _)).trans
          ((P₀.card_polyads_le_of_bounded hb (mem_Icc.mpr ⟨by omega, by omega⟩)).1.trans
            (P₀.card_polyads_le_of_bounded hb (mem_Icc.mpr ⟨by omega, by omega⟩)).2))
      obtain ⟨Z, hZ_disj, hZ_cov, hZ_refP0, hZ_refW⟩ :=
        exists_venn_refinement hm P₀ W hNp_bd hNw_bd
      obtain ⟨aP₁, P₁, Z', hP₁_ex, hP₁_bd, hP₁_canon, hP₁_dvd, hP₁_ref,
          hZ'_disj, hZ'_cov, hZ'_reg, hZ'_diff, hZ'_pres⟩ :=
        hRAL_run V P₀ Z
          ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hn)))
          (hex.inv_a1.mono le_rfl hμ_le_Z) hb hZ_disj hZ_cov hZ_refP0
      obtain ⟨φ₀⟩ := P₀.exists_labelling
      obtain ⟨φ₁⟩ := (P₁.revectorExt (a₀ m * L)).exists_labelling
      have hTnext_le_Thi : T_next aP₁ ≤ T_hi := by
        simp only [T_next, T_hi]
        refine max_le (le_max_left _ _) (max_le ((le_max_right _ _).trans (le_max_right _ _)) ?_)
        refine Finset.sup_le fun j hj ↦ ?_
        exact (hP₁_canon.1 j hj).2.trans ((le_max_left _ _).trans (le_max_right _ _))
      have h4Thi_le_n : 4 * T_hi ≤ Fintype.card V :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
      have hcb0 := hcb0_run V P₀ φ₀ hμnext0.le hμ_le_cb0
        ((Nat.mul_le_mul_left 4 (hotZ.trans ((le_max_left _ _).trans (le_max_right _ _)))).trans
          h4Thi_le_n) hb hex
      have hcb1_spec :=
        (PartitePartitionFamily.exists_polyad_card_bounds.{u} hm
          (le_trans (by omega : m ≤ m + 1) (hTnext_ge aP₁))).choose_spec.2.2
      have hP₁_bd_Tnext : P₁.IsBounded (T_next aP₁) :=
        P₁.isBounded_iff.mpr fun j hj ↦ (le_sup (f := aP₁) hj).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      have hcb1 := hcb1_spec V (P₁.revectorExt (a₀ m * L)) φ₁ (hεZ_ok aP₁).1.le
        ((min_le_right _ _).trans (min_le_left _ _))
        ((Nat.mul_le_mul_left 4 hTnext_le_Thi).trans h4Thi_le_n)
        (P₁.revectorExt_isBounded hP₁_bd_Tnext _) (P₁.revectorExt_isExactEquitable hP₁_ex _)
      have hε_cell_le_μ : 3 * (ε_H_target + 4 * (s_Z : ℝ) * ε_Z aP₁) ≤ μ_ih aP₁ := by
        have h1 : ε_H_target ≤ μ_ih aP₁ / 6 :=
          (min_le_left _ _).trans ((min_le_left _ _).trans
            (div_le_div_of_nonneg_right (hμmin_le aP₁ hP₁_canon) (by norm_num)))
        have h2 : ε_Z aP₁ ≤ μ_ih aP₁ / (24 * (s_Z : ℝ) + 12) :=
          (min_le_left _ _).trans (min_le_left _ _)
        have hden : (0 : ℝ) < 24 * (s_Z : ℝ) + 12 := by positivity
        have h2' : 4 * (s_Z : ℝ) * ε_Z aP₁ ≤ μ_ih aP₁ / 6 := by
          calc 4 * (s_Z : ℝ) * ε_Z aP₁
              ≤ (4 * (s_Z : ℝ) + 2) * (μ_ih aP₁ / (24 * (s_Z : ℝ) + 12)) :=
                mul_le_mul (by linarith) h2 (hεZ_ok aP₁).1.le (by positivity)
            _ = μ_ih aP₁ / 6 := by field_simp [hden.ne']; ring
        linarith
      have hε_cell_lt_inv :
          3 * (ε_H_target + 4 * (s_Z : ℝ) * ε_Z aP₁) < 1 / ((o * L : ℕ) : ℝ) := by
        have hoL : (0 : ℝ) < ((o * L : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hL_pos)
        have h1 : ε_H_target ≤ 1 / (12 * ((o * L : ℕ) : ℝ)) :=
          (min_le_right _ _).trans (min_le_left _ _)
        have h2 : ε_Z aP₁ ≤ 1 / (24 * ((o * L : ℕ) : ℝ) * (4 * (s_Z : ℝ) + 1)) :=
          (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        have hden : (0 : ℝ) < 24 * ((o * L : ℕ) : ℝ) * (4 * (s_Z : ℝ) + 1) := by positivity
        have h3 : 4 * (s_Z : ℝ) * ε_Z aP₁ ≤ 1 / (24 * ((o * L : ℕ) : ℝ)) := by
          calc 4 * (s_Z : ℝ) * ε_Z aP₁
              ≤ (4 * (s_Z : ℝ) + 1) * (1 / (24 * ((o * L : ℕ) : ℝ) * (4 * (s_Z : ℝ) + 1))) :=
                mul_le_mul (by linarith) h2 (hεZ_ok aP₁).1.le (by positivity)
            _ = 1 / (24 * ((o * L : ℕ) : ℝ)) := by field_simp [hden.ne']
        have hlt : 3 / (8 * ((o * L : ℕ) : ℝ)) < 1 / ((o * L : ℕ) : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) hoL]; linarith
        have hsum : 3 * (1 / (12 * ((o * L : ℕ) : ℝ)) + 1 / (24 * ((o * L : ℕ) : ℝ))) =
            3 / (8 * ((o * L : ℕ) : ℝ)) := by ring
        linarith
      have hcard_n : ((o * L + 3 : ℕ) : ℝ) <
          (3 / 2 : ℝ) * (min (ε_Z aP₁) ε_H_target) ^ 3 * c_lo * (Fintype.card V : ℝ) := by
        have hden_pos : 0 < (3 / 2 : ℝ) * ε_sl_min ^ 3 * c_lo := by positivity
        have hn_gt : ((o * L + 3 : ℕ) : ℝ) / ((3 / 2 : ℝ) * ε_sl_min ^ 3 * c_lo) <
            (Fintype.card V : ℝ) := by
          have h1 : (n_slicing : ℝ) ≤ (Fintype.card V : ℝ) := by
            exact_mod_cast (le_max_right _ _).trans hn
          have h2 := Nat.le_ceil (((o * L + 3 : ℕ) : ℝ) / ((3 / 2 : ℝ) * ε_sl_min ^ 3 * c_lo))
          have hns : (n_slicing : ℝ) =
              (Nat.ceil (((o * L + 3 : ℕ) : ℝ) / ((3 / 2 : ℝ) * ε_sl_min ^ 3 * c_lo)) : ℝ) + 1 := by
            simp only [n_slicing, Nat.cast_add, Nat.cast_one]
          linarith
        rw [div_lt_iff₀ hden_pos] at hn_gt
        have hε_sl_le : ε_sl_min ≤ min (ε_Z aP₁) ε_H_target :=
          le_min ((min_le_left _ _).trans (hεZmin_le _ hP₁_canon)) (min_le_right _ _)
        have hcube : ε_sl_min ^ 3 ≤ (min (ε_Z aP₁) ε_H_target) ^ 3 :=
          pow_le_pow_left₀ hεsl_pos.le hε_sl_le 3
        have hRHS : (3 / 2 : ℝ) * ε_sl_min ^ 3 * c_lo * (Fintype.card V : ℝ) ≤
            (3 / 2 : ℝ) * (min (ε_Z aP₁) ε_H_target) ^ 3 * c_lo * (Fintype.card V : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcube (by norm_num)) hclo_pos.le)
            (Nat.cast_nonneg _)
        linarith
      obtain ⟨P_next, Impure_m, hPn_ex, hPn_bd, hPn_ref, hPn_dvd, hImp_sub, hImp_card, hD_lbl⟩ :=
        exists_aligned_extension_of_partitionRAL hm ho hsZ_pos hL_pos (hTnext_ge aP₁) hTnext_le_Thi
          ((le_max_left _ _).trans (le_max_right _ _)) h4Thi_le_n hδ hμnext0 (hih_spec aP₁).2.1
          (hεZ_ok aP₁).1 hεH_pos hclo_pos hChi_pos rfl rfl hL_bound hμ_le_εH hμ_le_ratio
          hε_cell_le_μ hε_cell_lt_inv
          (((min_le_left _ _).trans (min_le_left _ _)).trans
            (div_le_self (hih_spec aP₁).1.le (by linarith [Nat.cast_nonneg (α := ℝ) s_Z])))
          ((min_le_left _ _).trans (min_le_right _ _))
          ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          hcard_n P₀ P₁ Z Z' hex hb hP₁_ex hP₁_bd_Tnext hP₁_dvd hP₁_ref
          hZ'_disj hZ'_cov hZ'_reg hZ_refP0 hZ'_pres φ₀ (fun j hj x ↦ (hcb0.2 j hj x).2)
          φ₁ hcb1.1 (fun j hj x ↦ (hcb1.2 j hj x).1)
      have ha1_le3 : 3 * a₀ 1 ≤ Fintype.card V := by
        have h1 : a₀ 1 ≤ T_hi :=
          (P₀.isBounded_iff.mp hb 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)).trans
            (hotZ.trans ((le_max_left _ _).trans (le_max_right _ _)))
        omega
      have h2m1 : 2 * (m + 1) ≤ Fintype.card V :=
        (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
      have henergy_next := energy_boost_of_aligned_extension hm hδ hηs_le_δ P₀ P_next χ
        badPolyads (fun Phat ↦ by simp only [badPolyads, mem_filter]) hwit_ex W
        (fun Phat hPhat ↦ mem_image.mpr ⟨Phat, hPhat, by simp [witOf, hPhat]⟩)
        Z Z' Impure_m hZ_cov hZ'_cov hZ_refW hZ'_diff hImp_sub hImp_card hD_lbl
        hex hPn_ref ha1_le3 h2m1 hreg0 henergy
      have hih_run := (ih (hTnext_ge aP₁)).choose_spec.choose_spec.choose_spec.2.2.2
      have hn_ih_le : n_ih aP₁ ≤ Fintype.card V :=
        (hnmax_ge aP₁ hP₁_canon).trans
          ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hn)))
      obtain ⟨a_fin, P_fin, hPf_ex, hPf_bd, hPf_canon, hPf_ref, hPf_dvd, hPf_irr⟩ :=
        hih_run V P_next χ hn_ih_le hPn_ex hPn_bd henergy_next
      have ht_le : t_ih aP₁ ≤ max o t_max := (htmax_ge aP₁ hP₁_canon).trans (le_max_right _ _)
      exact ⟨a_fin, P_fin, hPf_ex,
        P_fin.isBounded_iff.mpr fun j hj ↦ (P_fin.isBounded_iff.mp hPf_bd j hj).trans ht_le,
        hPf_canon.mono ht_le, hPf_ref.trans hPn_ref,
        fun j hj ↦ dvd_trans (hPn_dvd j hj) (hPf_dvd j hj), hPf_irr⟩
  -- Wrap `hStep R_max` with one initial refinement to raise `a₀ 1 ≥ η_start⁻¹`.
  let R_max : ℕ := Nat.ceil (4 / δ ^ 4) + 1
  let L_init : ℕ := max 1 (Nat.ceil (1 / η_start))
  have hLinit_pos : 1 ≤ L_init := le_max_left _ _
  have hLinit_ge : 1 ≤ η_start * (L_init : ℝ) := by
    have h1 : 1 / η_start ≤ (L_init : ℝ) :=
      (Nat.le_ceil (1 / η_start)).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (1 / η_start)))
    have := mul_le_mul_of_nonneg_left h1 hηs_pos.le
    rwa [mul_one_div_cancel hηs_pos.ne'] at this
  have ho_init : m + 1 ≤ o_orig * L_init :=
    ho_orig.trans (le_mul_of_one_le_right (Nat.zero_le _) hLinit_pos)
  obtain ⟨μ_R, t_R, n_R, hμR0, hμR1, hotR, hR_run⟩ := hStep R_max ho_init
  obtain ⟨ε_ref, hεref0, hεref1, href_all⟩ :=
    PartitePartitionFamily.exists_exactEquitable_refinement.{u} (k := m + 1)
      (t := o_orig * L_init) (by omega) ho_init
  let μ_orig : ℝ := min ε_ref (μ_R ^ 3)
  have hμorig0 : 0 < μ_orig := lt_min hεref0 (by positivity)
  have hμorig1 : μ_orig ≤ 1 := (min_le_left _ _).trans hεref1
  obtain ⟨n_ref, href_run⟩ := href_all hμorig0 (min_le_left _ _)
  refine ⟨μ_orig, t_R, max n_ref n_R, hμorig0, hμorig1,
    (le_mul_of_one_le_right (Nat.zero_le _) hLinit_pos).trans hotR,
    fun V _ _ a₀ P₀ χ hn hex hb ↦ ?_⟩
  let b_init : ℕ → ℕ := fun i ↦ if i = 1 then a₀ 1 * L_init else a₀ i
  obtain ⟨P_init, hinit_ex, hinit_ref⟩ := href_run V P₀ ((le_max_left _ _).trans hn) hex
    (b := b_init) (fun i hi ↦ by
      have hai_pos : 1 ≤ a₀ i := by
        have h := ((P₀.toCanon_isCanonVec hb).1 i hi).1
        rwa [canonVec_of_mem a₀ hi] at h
      have hai_le : a₀ i ≤ o_orig := P₀.isBounded_iff.mp hb i hi
      by_cases hi1 : i = 1
      · subst hi1; simp only [b_init, ↓reduceIte]
        exact ⟨mem_Icc.mpr ⟨Nat.mul_pos hai_pos hLinit_pos, Nat.mul_le_mul_right L_init hai_le⟩,
          dvd_mul_right _ _⟩
      · simp only [b_init, hi1, ↓reduceIte]
        exact ⟨mem_Icc.mpr ⟨hai_pos,
            hai_le.trans (le_mul_of_one_le_right (Nat.zero_le _) hLinit_pos)⟩,
          dvd_refl _⟩)
  have hμ_rpow : μ_orig ^ (1 / 3 : ℝ) ≤ μ_R := by
    have h1 : μ_orig ^ (1 / 3 : ℝ) ≤ (μ_R ^ 3) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hμorig0.le (min_le_right _ _) (by norm_num)
    have h2 : (μ_R ^ 3) ^ (1 / 3 : ℝ) = μ_R := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hμR0.le]; norm_num
    linarith
  have hinit_ex' : P_init.IsExactEquitable η_start μ_R := by
    have h' := P_init.isExactEquitable_iff.mp (hinit_ex.mono le_rfl hμ_rpow)
    refine P_init.isExactEquitable_iff.mpr ⟨?_, h'.2.1, h'.2.2⟩
    simp only [b_init, ↓reduceIte, Nat.cast_mul]
    have ha1_1 : (1 : ℝ) ≤ (a₀ 1 : ℝ) := by exact_mod_cast (by have := P₀.k_le_a1; omega : 1 ≤ a₀ 1)
    have hle : (L_init : ℝ) ≤ (a₀ 1 : ℝ) * (L_init : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) ha1_1
    exact hLinit_ge.trans (mul_le_mul_of_nonneg_left hle hηs_pos.le)
  have hinit_bd : P_init.IsBounded (o_orig * L_init) := by
    refine P_init.isBounded_iff.mpr fun i hi ↦ ?_
    have hai_le : a₀ i ≤ o_orig := P₀.isBounded_iff.mp hb i hi
    by_cases hi1 : i = 1
    · subst hi1; simp only [b_init, ↓reduceIte]; exact Nat.mul_le_mul_right L_init hai_le
    · simp only [b_init, hi1, ↓reduceIte]
      exact hai_le.trans (le_mul_of_one_le_right (Nat.zero_le _) hLinit_pos)
  have henergy_neg : 1 - (R_max : ℝ) * (δ ^ 4 / 4) <
      colorEnergy ((univ : Finset V).powersetCard (m + 1)) χ P_init.polyadBlocks := by
    have h0 : 0 ≤ colorEnergy ((univ : Finset V).powersetCard (m + 1)) χ P_init.polyadBlocks :=
      colorEnergy_nonneg _ _ _
    have hRgt : 4 / δ ^ 4 < (R_max : ℝ) := by
      have := Nat.le_ceil (4 / δ ^ 4)
      have hRc : (R_max : ℝ) = (Nat.ceil (4 / δ ^ 4) : ℝ) + 1 := by
        simp only [R_max, Nat.cast_add, Nat.cast_one]
      linarith
    have hδ4 : 0 < δ ^ 4 := by positivity
    have hmul : 1 < (R_max : ℝ) * (δ ^ 4 / 4) := by
      have := mul_lt_mul_of_pos_right hRgt (by positivity : 0 < δ ^ 4 / 4)
      have heq : 4 / δ ^ 4 * (δ ^ 4 / 4) = 1 := by field_simp [hδ4.ne']
      linarith
    linarith
  obtain ⟨a_fin, P_fin, hPf_ex, hPf_bd, hPf_canon, hPf_ref, hPf_dvd, hPf_irr⟩ :=
    hR_run V P_init χ ((le_max_right _ _).trans hn) hinit_ex' hinit_bd henergy_neg
  refine ⟨a_fin, P_fin, hPf_ex, hPf_bd, hPf_canon, hPf_ref.trans hinit_ref, fun j hj ↦ ?_, hPf_irr⟩
  have hd1 : a₀ j ∣ b_init j := by
    by_cases hj1 : j = 1
    · subst hj1; simp only [b_init, ↓reduceIte]; exact dvd_mul_right _ _
    · simp only [b_init, hj1, ↓reduceIte]; exact dvd_refl _
  exact dvd_trans hd1 (hPf_dvd j (by simpa only [Nat.add_sub_cancel] using hj))

end

end TauCeti

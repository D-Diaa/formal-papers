module

public import PaperLib.Combinatorics.PlanarIncidence.RichLines

import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Beck's Theorem in the Euclidean Plane

Proves both the bipartite Beck theorem (for point pencils `AffineSubspace.planarPencilLines` and
division-guarded non-vertical slopes) and Beck's two-extremes dichotomy theorem for finite point
sets in `EuclideanSpace ℝ (Fin 2)` under standard Lean axioms, building on the Szemerédi–Trotter
$t$-rich lines upper bound `AffineSubspace.card_planarRichPairLines_le`, together with parabola
non-vacuity and collinear sharpness witnesses.

## Main declarations

- **Explicit Beck constants**: `AffineSubspace.bipartiteBeckConst`,
  `AffineSubspace.bipartiteBeckConst_def`, `AffineSubspace.bipartiteBeckConst_pos`,
  `AffineSubspace.beckConst`, `AffineSubspace.beckConst_def`, `AffineSubspace.beckConst_pos`.
- **Bipartite Beck theorems**: `AffineSubspace.exists_card_planarPencilLines_ge_bipartiteBeck`,
  `AffineSubspace.exists_card_slopes_ge_bipartiteBeck`.
- **Beck's two-extremes dichotomy**: `AffineSubspace.exists_line_or_planarPencilLines_ge_beck`.
- **Non-vacuity and sharpness witnesses**:
  `AffineSubspace.exists_parabola_bipartiteBeck_witness`,
  `AffineSubspace.exists_collinear_counterexample_bipartiteBeck`.
-/

public section

namespace AffineSubspace

open scoped RealInnerProductSpace

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Explicit Constants and Dyadic Shell Bounds -/

section BeckTheorems

private lemma finrank_direction_line_of_ne {p q : E2} (hpq : p ≠ q) :
    Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair]; exact finrank_span_singleton (vsub_ne_zero.mpr hpq)

private lemma exists_line_mem_of_point (p : E2) :
    ∃ ℓ : AffineSubspace ℝ E2, Module.finrank ℝ ℓ.direction = 1 ∧ p ∈ ℓ := by
  let e₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun (congrArg WithLp.ofLp h) 0
  have hpq : p ≠ p + e₀ := fun h ↦ he₀ (by simpa using congrArg (fun x ↦ x - p) h.symm)
  exact ⟨line[ℝ, p, p + e₀], finrank_direction_line_of_ne hpq, left_mem_affineSpan_pair ℝ p _⟩

private lemma forall_card_filter_line_le_iff_forall_collinear_le
    [∀ ℓ : AffineSubspace ℝ E2, DecidablePred (· ∈ ℓ)] (S : Finset E2) (M : ℝ) :
    (∀ ℓ : AffineSubspace ℝ E2,
      Module.finrank ℝ ℓ.direction = 1 → ((S.filter (· ∈ ℓ)).card : ℝ) ≤ M) ↔
    (∀ T ⊆ S, Collinear ℝ (T : Set E2) → (T.card : ℝ) ≤ M) := by
  rw [← forall_pointLineIncidences_singleton_le_iff_forall_collinear_le]
  congr! 3 with ℓ _; rw [pointLineIncidences_singleton_right]

/-- Explicit constant $c_{\mathrm{bip}} = 2^{-19}$ in the bipartite Beck theorem. -/
noncomputable def bipartiteBeckConst : ℝ := 1 / 2 ^ 19

/-- Definitional expansion of `AffineSubspace.bipartiteBeckConst`. -/
theorem bipartiteBeckConst_def : bipartiteBeckConst = 1 / 2 ^ 19 := by rfl

/-- Positivity of `AffineSubspace.bipartiteBeckConst`. -/
theorem bipartiteBeckConst_pos : 0 < bipartiteBeckConst := by
  rw [bipartiteBeckConst_def]; positivity

/-- Explicit constant $c_{\mathrm{Beck}} = c_{\mathrm{bip}} / 3 = (3 \cdot 2^{19})^{-1}$ in Beck's
two-extremes dichotomy theorem. -/
noncomputable def beckConst : ℝ := bipartiteBeckConst / 3

/-- Definitional expansion of `AffineSubspace.beckConst`. -/
theorem beckConst_def : beckConst = bipartiteBeckConst / 3 := by rfl

/-- Positivity of `AffineSubspace.beckConst`. -/
theorem beckConst_pos : 0 < beckConst := by
  rw [beckConst_def]; exact div_pos bipartiteBeckConst_pos (by norm_num)

private lemma sum_biUnion_le_nat {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℕ) : ∑ y ∈ s.biUnion t, f y ≤ ∑ x ∈ s, ∑ y ∈ t x, f y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s'.biUnion t) (f := f); omega

private lemma sum_union_le_real {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  linarith [Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f),
    Finset.sum_nonneg (s := s₁ ∩ s₂) fun x _ ↦ hf x]

private lemma sum_inv_two_pow_Icc_le (k₀ J : ℕ) :
    ∑ k ∈ Finset.Icc k₀ J, (1 : ℝ) / (2 : ℝ) ^ k ≤ 2 / (2 : ℝ) ^ k₀ := by
  by_cases hk : k₀ ≤ J
  · rw [← Finset.Ico_succ_right_eq_Icc, show Order.succ J = J + 1 from rfl,
      Finset.sum_Ico_eq_sum_range]
    have hrew : ∑ i ∈ Finset.range (J + 1 - k₀), (1 : ℝ) / (2 : ℝ) ^ (k₀ + i) =
        (1 / (2 : ℝ) ^ k₀) * ∑ i ∈ Finset.range (J + 1 - k₀), ((1 / 2 : ℝ) ^ i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [pow_add, one_div_pow, one_div_mul_one_div]
    have hg := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (J + 1 - k₀); norm_num at hg
    have hgeom : ∑ i ∈ Finset.range (J + 1 - k₀), ((1 / 2 : ℝ) ^ i) ≤ 2 := by
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (J + 1 - k₀) by positivity]
    rw [hrew]
    linarith [mul_le_mul_of_nonneg_left hgeom (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k₀),
      show (1 / (2 : ℝ) ^ k₀) * 2 = 2 / (2 : ℝ) ^ k₀ by ring]
  · rw [Finset.Icc_eq_empty hk, Finset.sum_empty]; positivity

private lemma sum_two_pow_range_le (m : ℕ) :
    ∑ k ∈ Finset.range m, (2 : ℝ) ^ k ≤ (2 : ℝ) ^ m := by
  have hg := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) m; norm_num at hg; linarith

private lemma card_badPairs_bipartiteBeck_le [∀ ℓ : AffineSubspace ℝ E2, DecidablePred (· ∈ ℓ)]
    {P' Q' : Finset E2} {N : ℕ} (hN_large : 2 ^ 18 ≤ N) (hdisj' : Disjoint P' Q')
    (hP'_card : P'.card = N) (hQ'_card : Q'.card = N)
    (hcol_line : ∀ ℓ : AffineSubspace ℝ E2,
      Module.finrank ℝ ℓ.direction = 1 → ((Q'.filter (· ∈ ℓ)).card : ℝ) ≤ (N : ℝ) / 2 ^ 18) :
    (((P' ×ˢ Q').filter fun pq ↦
      2 ^ 17 ≤ ((P' ∪ Q').filter (· ∈ line[ℝ, pq.1, pq.2])).card).card : ℝ) ≤
        (N : ℝ) ^ 2 / 2 := by
  let _ : DecidableEq (AffineSubspace ℝ E2) := Classical.decEq _
  let S := P' ∪ Q'
  have hS_card : S.card = 2 * N := by
    rw [Finset.card_union_of_disjoint hdisj', hP'_card, hQ'_card]; omega
  set J : ℕ := Nat.log 2 (2 * N)
  have hJ_ge : 19 ≤ J := Nat.le_log_of_pow_le Nat.one_lt_two (by omega : 2 ^ 19 ≤ 2 * N)
  have hpowJ_le : 2 ^ J ≤ 2 * N := Nat.pow_log_le_self 2 (by omega)
  let shell : ℕ → Finset (AffineSubspace ℝ E2) := fun k ↦ (planarPairLines S).filter fun ℓ ↦
    2 ^ k ≤ (S.filter (· ∈ ℓ)).card ∧ (S.filter (· ∈ ℓ)).card < 2 ^ (k + 1)
  set badPairs :=
    (P' ×ˢ Q').filter fun pq ↦ 2 ^ 17 ≤ (S.filter (· ∈ line[ℝ, pq.1, pq.2])).card
  have hbad_le_sum : badPairs.card ≤
      ∑ k ∈ Finset.Icc 17 J,
        ∑ ℓ ∈ shell k, (P'.filter (· ∈ ℓ)).card * (Q'.filter (· ∈ ℓ)).card := by
    let U := (Finset.Icc 17 J).biUnion shell
    have hbad_sub :
        badPairs ⊆ U.biUnion fun ℓ ↦ (P'.filter (· ∈ ℓ)) ×ˢ (Q'.filter (· ∈ ℓ)) := by
      intro ⟨p, q⟩ hpq
      obtain ⟨hpq_mem, hK_le⟩ := Finset.mem_filter.mp hpq
      obtain ⟨hpP, hqQ⟩ := Finset.mem_product.mp hpq_mem
      have hpq_ne : p ≠ q := fun h ↦ Finset.disjoint_left.mp hdisj' hpP (h ▸ hqQ)
      set ℓ := line[ℝ, p, q]
      have hℓ_sp : ℓ ∈ planarPairLines S := mem_planarPairLines_iff.mpr
        ⟨p, Finset.mem_union_left _ hpP, q, Finset.mem_union_right _ hqQ, hpq_ne, rfl⟩
      set m := (S.filter (· ∈ ℓ)).card
      have hℓ_U : ℓ ∈ U := Finset.mem_biUnion.mpr ⟨Nat.log 2 m, Finset.mem_Icc.mpr
        ⟨Nat.le_log_of_pow_le Nat.one_lt_two hK_le,
          Nat.log_mono_right ((Finset.card_filter_le _ _).trans hS_card.le)⟩,
        Finset.mem_filter.mpr ⟨hℓ_sp, Nat.pow_log_le_self 2 (by omega),
          Nat.lt_pow_succ_log_self Nat.one_lt_two m⟩⟩
      exact Finset.mem_biUnion.mpr ⟨ℓ, hℓ_U, Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hpP, left_mem_affineSpan_pair ℝ p q⟩,
         Finset.mem_filter.mpr ⟨hqQ, right_mem_affineSpan_pair ℝ p q⟩⟩⟩
    exact (Finset.card_le_card hbad_sub).trans <| Finset.card_biUnion_le.trans <|
      (Finset.sum_congr rfl fun _ _ ↦ Finset.card_product _ _).le.trans
        (sum_biUnion_le_nat _ _ _)
  set c₀ : ℝ := 1 / 2 ^ 18
  have hc₀_val : c₀ = 1 / 2 ^ 18 := rfl
  have hshell_bound : ∀ k ∈ Finset.Icc 17 J,
      ((∑ ℓ ∈ shell k, (P'.filter (· ∈ ℓ)).card * (Q'.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
        16384 * (N : ℝ) ^ 2 * ((1 : ℝ) / (2 : ℝ) ^ k) +
          min (32 * (N : ℝ) * (2 : ℝ) ^ k) (64 * c₀ * (N : ℝ) ^ 2) := fun k hk ↦ by
    have h2k_ge : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 17)
      (Nat.pow_le_pow_right (by decide) (Finset.mem_Icc.mp hk).1)
    have hshell_sub : shell k ⊆ planarRichPairLines S (2 ^ k) := fun ℓ hℓ ↦
      mem_planarRichPairLines_iff.mpr ⟨(Finset.mem_filter.mp hℓ).1,
        (pointLineIncidences_singleton_right S ℓ).symm ▸ (Finset.mem_filter.mp hℓ).2.1⟩
    have hrich := card_planarRichPairLines_le S h2k_ge
    rw [hS_card, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat,
      ← pow_mul, mul_comm k 3] at hrich
    have hcard_shell : ((shell k).card : ℝ) ≤
        16384 * (N : ℝ) ^ 2 / (2 : ℝ) ^ (3 * k) + 32 * (N : ℝ) / (2 : ℝ) ^ k := by
      have hle_rich : ((shell k).card : ℝ) ≤ ((planarRichPairLines S (2 ^ k)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hshell_sub
      linarith [show 4096 * (2 * (N : ℝ)) ^ 2 / (2 : ℝ) ^ (3 * k) +
        16 * (2 * (N : ℝ)) / (2 : ℝ) ^ k =
        16384 * (N : ℝ) ^ 2 / (2 : ℝ) ^ (3 * k) + 32 * (N : ℝ) / (2 : ℝ) ^ k by ring]
    set M_k : ℝ := min ((2 : ℝ) ^ (2 * k)) (2 * (2 : ℝ) ^ k * c₀ * (N : ℝ))
    have hterm : ∀ ℓ ∈ shell k,
        (((P'.filter (· ∈ ℓ)).card * (Q'.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤ M_k :=
      fun ℓ hℓ ↦ by
        obtain ⟨hℓ_sp, _, hlt_2k⟩ := Finset.mem_filter.mp hℓ
        set a := (P'.filter (· ∈ ℓ)).card; set b := (Q'.filter (· ∈ ℓ)).card
        have hab_eq : a + b = (S.filter (· ∈ ℓ)).card := by
          rw [Finset.filter_union (· ∈ ℓ) P' Q', Finset.card_union_of_disjoint
            (hdisj'.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        have hab_le : (a : ℝ) + (b : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
          exact_mod_cast (show a + b ≤ 2 * 2 ^ k by rw [← hab_eq, pow_succ'] at hlt_2k; omega)
        have ha_le : (a : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
          linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
        have hb_le : (b : ℝ) ≤ c₀ * (N : ℝ) := by
          simpa [hc₀_val, div_eq_inv_mul, mul_comm] using
            hcol_line ℓ (finrank_direction_of_mem_planarPairLines hℓ_sp)
        rw [Nat.cast_mul, le_min_iff]; refine ⟨?_, ?_⟩
        · have hpow_sq : (2 * (2 : ℝ) ^ k) ^ 2 = 4 * (2 : ℝ) ^ (2 * k) := by
            rw [mul_pow, ← pow_mul, mul_comm k 2]; ring
          linarith [sq_nonneg ((a : ℝ) - (b : ℝ)), pow_le_pow_left₀ (by positivity) hab_le 2,
            show ((a : ℝ) + (b : ℝ)) ^ 2 - 4 * ((a : ℝ) * (b : ℝ)) =
              ((a : ℝ) - (b : ℝ)) ^ 2 by ring]
        · linarith [mul_le_mul ha_le hb_le (Nat.cast_nonneg b) (by positivity),
            show (2 * (2 : ℝ) ^ k) * (c₀ * (N : ℝ)) = 2 * (2 : ℝ) ^ k * c₀ * (N : ℝ) by ring]
    have hsum_shell :
        ((∑ ℓ ∈ shell k, (P'.filter (· ∈ ℓ)).card * (Q'.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
          ((shell k).card : ℝ) * M_k := by
      rw [Nat.cast_sum, ← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ hterm
    have hprod_le : ((shell k).card : ℝ) * M_k ≤
        (16384 * (N : ℝ) ^ 2 / (2 : ℝ) ^ (3 * k) + 32 * (N : ℝ) / (2 : ℝ) ^ k) * M_k :=
      mul_le_mul_of_nonneg_right hcard_shell (le_min (by positivity) (by positivity))
    have h1_part : (16384 * (N : ℝ) ^ 2 / (2 : ℝ) ^ (3 * k)) * M_k ≤
        16384 * (N : ℝ) ^ 2 * ((1 : ℝ) / (2 : ℝ) ^ k) :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (by
        rw [show (2 : ℝ) ^ (3 * k) = (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ k by
          rw [← pow_add]; congr 1; omega]; field_simp)
    have h2_part : (32 * (N : ℝ) / (2 : ℝ) ^ k) * M_k ≤
        min (32 * (N : ℝ) * (2 : ℝ) ^ k) (64 * c₀ * (N : ℝ) ^ 2) :=
      le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (by
          rw [show (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k by
            rw [← pow_add]; congr 1; omega]; field_simp))
        ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
          (by field_simp; ring))
    linarith
  have hsum_first :
      ∑ k ∈ Finset.Icc 17 J, 16384 * (N : ℝ) ^ 2 * ((1 : ℝ) / (2 : ℝ) ^ k) ≤
        (N : ℝ) ^ 2 / 4 := by
    rw [← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left (sum_inv_two_pow_Icc_le 17 J)
      (by positivity : 0 ≤ 16384 * (N : ℝ) ^ 2),
      show 16384 * (N : ℝ) ^ 2 * (2 / (2 : ℝ) ^ 17) = (N : ℝ) ^ 2 / 4 by ring]
  have hsub_idx : Finset.Icc 17 J ⊆ Finset.range (J - 18) ∪ Finset.Icc (J - 18) J :=
    fun k hk ↦
      if hlt : k < J - 18 then Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
      else Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hk).2⟩)
  have hpow_J18 : (2 : ℝ) ^ (J - 18) ≤ 2 * c₀ * (N : ℝ) := by
    have hnat : 2 ^ (J - 18) * 2 ^ 18 ≤ 2 * N := by
      rw [← pow_add, show J - 18 + 18 = J by omega]; exact hpowJ_le
    rw [hc₀_val]
    linarith [show (2 : ℝ) ^ (J - 18) * (2 : ℝ) ^ 18 ≤ 2 * N by exact_mod_cast hnat]
  have hsum_second :
      ∑ k ∈ Finset.Icc 17 J, min (32 * (N : ℝ) * (2 : ℝ) ^ k) (64 * c₀ * (N : ℝ) ^ 2) ≤
        (N : ℝ) ^ 2 / 4 := by
    let g : ℕ → ℝ := fun k ↦ min (32 * (N : ℝ) * (2 : ℝ) ^ k) (64 * c₀ * (N : ℝ) ^ 2)
    have hg_nn : ∀ k, 0 ≤ g k := fun _ ↦ le_min (by positivity) (by positivity)
    have hlow : ∑ k ∈ Finset.range (J - 18), g k ≤ 64 * c₀ * (N : ℝ) ^ 2 :=
      (Finset.sum_le_sum fun _ _ ↦ min_le_left _ _).trans <| by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left ((sum_two_pow_range_le _).trans hpow_J18)
          (by positivity)).trans_eq (by ring)
    have hhigh : ∑ k ∈ Finset.Icc (J - 18) J, g k ≤ 1216 * c₀ * (N : ℝ) ^ 2 :=
      (Finset.sum_le_sum fun _ _ ↦ min_le_right _ _).trans_eq <| by
        rw [Finset.sum_const, show (Finset.Icc (J - 18) J).card = 19 by rw [Nat.card_Icc]; omega]
        norm_num; ring
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_idx fun k _ _ ↦ hg_nn k).trans <|
      (sum_union_le_real _ _ hg_nn).trans <| (add_le_add hlow hhigh).trans <| by
        rw [hc₀_val]; nlinarith [sq_nonneg (N : ℝ)]
  have h1 : (badPairs.card : ℝ) ≤ ∑ k ∈ Finset.Icc 17 J,
      ((∑ ℓ ∈ shell k, (P'.filter (· ∈ ℓ)).card * (Q'.filter (· ∈ ℓ)).card : ℕ) : ℝ) := by
    exact_mod_cast hbad_le_sum
  have h2 := Finset.sum_le_sum hshell_bound
  rw [Finset.sum_add_distrib] at h2; linarith

/-! ### 2. Bipartite Beck and Two-Extremes Dichotomy Theorems -/

private theorem exists_card_planarPencilLines_ge_two_mul_bipartiteBeck (P Q : Finset E2) {N : ℕ}
    (hN : 1 ≤ N) (hdisj : Disjoint P Q) (hP : N ≤ P.card) (hQ : N ≤ Q.card)
    (hcol : ∀ T ⊆ Q, Collinear ℝ (T : Set E2) →
      (T.card : ℝ) ≤ 2 * bipartiteBeckConst * (N : ℝ)) :
    ∃ p ∈ P, 2 * bipartiteBeckConst * (N : ℝ) ≤ ((planarPencilLines p Q).card : ℝ) := by
  classical
  have hc₀_eq : 2 * bipartiteBeckConst * (N : ℝ) = (N : ℝ) / 2 ^ 18 := by
    rw [bipartiteBeckConst_def]; ring
  obtain ⟨P', hP'P, hP'_card⟩ := Finset.exists_subset_card_eq hP
  obtain ⟨Q', hQ'Q, hQ'_card⟩ := Finset.exists_subset_card_eq hQ
  have hdisj' : Disjoint P' Q' := hdisj.mono hP'P hQ'Q
  obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (by omega : 0 < Q'.card)
  have h1_le_cN : 1 ≤ (N : ℝ) / 2 ^ 18 := by
    rw [← hc₀_eq]
    simpa using hcol {q₀} (Finset.singleton_subset_iff.mpr (hQ'Q hq₀))
      (by simpa using collinear_singleton ℝ q₀)
  have hN_large : 2 ^ 18 ≤ N := by exact_mod_cast (show (2 : ℝ) ^ 18 ≤ (N : ℝ) by linarith)
  have hcol_line : ∀ ℓ : AffineSubspace ℝ E2,
      Module.finrank ℝ ℓ.direction = 1 → ((Q'.filter (· ∈ ℓ)).card : ℝ) ≤ (N : ℝ) / 2 ^ 18 :=
    (forall_card_filter_line_le_iff_forall_collinear_le Q' ((N : ℝ) / 2 ^ 18)).mpr
      fun T hTQ' hTcol ↦ hc₀_eq ▸ hcol T (hTQ'.trans hQ'Q) hTcol
  let S := P' ∪ Q'; set K : ℕ := 2 ^ 17
  let goodPairs := (P' ×ˢ Q').filter fun pq ↦ (S.filter (· ∈ line[ℝ, pq.1, pq.2])).card < K
  let badPairs := (P' ×ˢ Q').filter fun pq ↦ K ≤ (S.filter (· ∈ line[ℝ, pq.1, pq.2])).card
  have hpart_card : goodPairs.card + badPairs.card = N ^ 2 := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := P' ×ˢ Q')
      (fun pq ↦ (S.filter (· ∈ line[ℝ, pq.1, pq.2])).card < K)
    have hbad_eq : badPairs =
        (P' ×ˢ Q').filter (fun pq ↦ ¬ (S.filter (· ∈ line[ℝ, pq.1, pq.2])).card < K) := by
      ext pq; simp [badPairs]
    rw [hbad_eq, hsplit, Finset.card_product, hP'_card, hQ'_card, sq]
  have hbad_real : (badPairs.card : ℝ) ≤ (N : ℝ) ^ 2 / 2 :=
    card_badPairs_bipartiteBeck_le hN_large hdisj' hP'_card hQ'_card hcol_line
  have hpart_real : (goodPairs.card : ℝ) + (badPairs.card : ℝ) = (N : ℝ) ^ 2 := by
    exact_mod_cast hpart_card
  let goodFiber : E2 → Finset E2 :=
    fun p ↦ Q'.filter fun q ↦ (S.filter (· ∈ line[ℝ, p, q])).card < K
  have hgood_sum : (goodPairs.card : ℝ) = ∑ p ∈ P', ((goodFiber p).card : ℝ) := by
    exact_mod_cast (show goodPairs.card = ∑ p ∈ P', (goodFiber p).card by
      rw [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm)
  have hex_p : ∃ p ∈ P', (N : ℝ) / 2 ≤ ((goodFiber p).card : ℝ) := by
    by_contra hall; push Not at hall
    have hsum_lt := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) hall
    rw [← hgood_sum, Finset.sum_const, hP'_card, nsmul_eq_mul] at hsum_lt; nlinarith
  obtain ⟨p, hpP', hp_good⟩ := hex_p; set Qp := goodFiber p
  have hQp_le_mul : Qp.card ≤ (planarPencilLines p Q').card * K := by
    have hcov : Qp ⊆ (planarPencilLines p Q').biUnion fun ℓ ↦ Qp.filter (· ∈ ℓ) := fun q hq ↦ by
      have hqQ' := (Finset.mem_filter.mp hq).1
      exact Finset.mem_biUnion.mpr ⟨line[ℝ, p, q], mem_planarPencilLines_iff.mpr
        ⟨q, hqQ', fun h ↦ Finset.disjoint_left.mp hdisj' hpP' (h ▸ hqQ'), rfl⟩,
        Finset.mem_filter.mpr ⟨hq, right_mem_affineSpan_pair ℝ p q⟩⟩
    refine (Finset.card_le_card hcov).trans <| Finset.card_biUnion_le.trans ?_
    rw [← smul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun ℓ hℓ_mem ↦ ?_
    rcases (Qp.filter (· ∈ ℓ)).eq_empty_or_nonempty with hemp | ⟨q₁, hq₁⟩
    · rw [hemp, Finset.card_empty]; exact Nat.zero_le K
    · obtain ⟨hq₁_Qp, hq₁_ℓ⟩ := Finset.mem_filter.mp hq₁
      obtain ⟨hq₁_Q', hq₁_K⟩ := Finset.mem_filter.mp hq₁_Qp
      have hpq₁ : p ≠ q₁ := fun h ↦ Finset.disjoint_left.mp hdisj' hpP' (h ▸ hq₁_Q')
      obtain ⟨q₀_ℓ, _, _, hℓ_eq⟩ := mem_planarPencilLines_iff.mp hℓ_mem
      have hline_eq := eq_of_mem_of_finrank_direction_eq_one (finrank_direction_line_of_ne hpq₁)
        (finrank_direction_of_mem_planarPencilLines hℓ_mem) hpq₁
        (left_mem_affineSpan_pair ℝ p q₁) (right_mem_affineSpan_pair ℝ p q₁)
        (hℓ_eq ▸ left_mem_affineSpan_pair ℝ p q₀_ℓ) hq₁_ℓ
      refine (Finset.card_le_card fun _ hx ↦ ?_).trans hq₁_K.le
      obtain ⟨hx_Qp, hx_ℓ⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_filter.mp hx_Qp).1, hline_eq ▸ hx_ℓ⟩
  have hQp_real : (Qp.card : ℝ) ≤ ((planarPencilLines p Q').card : ℝ) * (2 : ℝ) ^ 17 := by
    rw [← show (K : ℝ) = (2 : ℝ) ^ 17 by norm_num [K]]; exact_mod_cast hQp_le_mul
  have hmono : ((planarPencilLines p Q').card : ℝ) ≤ ((planarPencilLines p Q).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (planarPencilLines_mono p hQ'Q)
  exact ⟨p, hP'P hpP', by rw [hc₀_eq]; linarith⟩

/-- **Bipartite Beck Theorem for Point Pencils**: if `P, Q ⊆ EuclideanSpace ℝ (Fin 2)` are
disjoint finite sets of size at least `N ≥ 1` and every collinear subset of `Q` has cardinality at
most `bipartiteBeckConst * N`, then some point `p ∈ P` spans at least `bipartiteBeckConst * N`
distinct affine lines with `Q`. -/
theorem exists_card_planarPencilLines_ge_bipartiteBeck
    (P Q : Finset (EuclideanSpace ℝ (Fin 2))) {N : ℕ} (hN : 1 ≤ N)
    (hdisj : Disjoint P Q) (hP : N ≤ P.card) (hQ : N ≤ Q.card)
    (hcol : ∀ T ⊆ Q, Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) →
      (T.card : ℝ) ≤ bipartiteBeckConst * (N : ℝ)) :
    ∃ p ∈ P, bipartiteBeckConst * (N : ℝ) ≤ ((planarPencilLines p Q).card : ℝ) := by
  have hcN_nn : 0 ≤ bipartiteBeckConst * (N : ℝ) :=
    mul_nonneg bipartiteBeckConst_pos.le (Nat.cast_nonneg N)
  obtain ⟨p, hp, hge⟩ := exists_card_planarPencilLines_ge_two_mul_bipartiteBeck P Q hN hdisj hP hQ
    fun T hT hTc ↦ (hcol T hT hTc).trans (by linarith)
  exact ⟨p, hp, le_trans (by linarith) hge⟩

/-- **Bipartite Beck Theorem for Non-Vertical Slopes**: under the same hypotheses as
`exists_card_planarPencilLines_ge_bipartiteBeck`, some point `p ∈ P` determines at least
`bipartiteBeckConst * N` distinct guarded non-vertical slopes `(p 1 - q 1) / (p 0 - q 0)` with
points `q ∈ Q` satisfying `p 0 ≠ q 0`. -/
theorem exists_card_slopes_ge_bipartiteBeck
    (P Q : Finset (EuclideanSpace ℝ (Fin 2))) {N : ℕ} (hN : 1 ≤ N)
    (hdisj : Disjoint P Q) (hP : N ≤ P.card) (hQ : N ≤ Q.card)
    (hcol : ∀ T ⊆ Q, Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) →
      (T.card : ℝ) ≤ bipartiteBeckConst * (N : ℝ)) :
    ∃ p ∈ P, bipartiteBeckConst * (N : ℝ) ≤
      (((Q.filter fun q ↦ p 0 ≠ q 0).image fun q ↦ (p 1 - q 1) / (p 0 - q 0)).card : ℝ) := by
  obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
  have h1_le : 1 ≤ bipartiteBeckConst * (N : ℝ) := by
    simpa using hcol {q₀} (Finset.singleton_subset_iff.mpr hq₀)
      (by simpa using collinear_singleton ℝ q₀)
  obtain ⟨p, hp, hge⟩ := exists_card_planarPencilLines_ge_two_mul_bipartiteBeck P Q hN hdisj hP hQ
    fun T hT hTc ↦ (hcol T hT hTc).trans (by linarith)
  exact ⟨p, hp, by linarith [(show ((planarPencilLines p Q).card : ℝ) ≤
    (((Q.filter fun q ↦ p 0 ≠ q 0).image fun q ↦ (p 1 - q 1) / (p 0 - q 0)).card : ℝ) + 1 by
      exact_mod_cast card_planarPencilLines_le_card_slopes_add_one p Q)]⟩

/-- **Beck's Two-Extremes Dichotomy Theorem**: for every finite point set
`S ⊆ EuclideanSpace ℝ (Fin 2)`, either some affine line `ℓ` contains at least `beckConst * S.card`
points of `S`, or some `p ∈ S` spans at least `beckConst * S.card` lines in
`planarPencilLines p S`. -/
theorem exists_line_or_planarPencilLines_ge_beck (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    (∃ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), Module.finrank ℝ ℓ.direction = 1 ∧
      beckConst * (S.card : ℝ) ≤ (pointLineIncidences S {ℓ} : ℝ)) ∨
    (∃ p ∈ S, beckConst * (S.card : ℝ) ≤ ((planarPencilLines p S).card : ℝ)) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · obtain ⟨ℓ₀, hℓ₀, -⟩ := exists_line_mem_of_point 0; exact Or.inl ⟨ℓ₀, hℓ₀, by simp⟩
  · by_cases hsmall : beckConst * (S.card : ℝ) ≤ 1
    · obtain ⟨ℓ, hℓ, hp₀ℓ⟩ := exists_line_mem_of_point p₀
      exact Or.inl ⟨ℓ, hℓ, hsmall.trans (by exact_mod_cast (show 1 ≤ pointLineIncidences S {ℓ} by
        rw [pointLineIncidences_singleton_right]
        exact Finset.card_pos.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, hp₀ℓ⟩⟩))⟩
    · push Not at hsmall
      by_cases hline : ∃ ℓ : AffineSubspace ℝ E2, Module.finrank ℝ ℓ.direction = 1 ∧
          beckConst * (S.card : ℝ) ≤ (pointLineIncidences S {ℓ} : ℝ)
      · exact Or.inl hline
      · push Not at hline
        have hScard_ge2 : 2 ≤ S.card := by
          exact_mod_cast (show (2 : ℝ) ≤ S.card by
            rw [beckConst_def, bipartiteBeckConst_def] at hsmall; linarith)
        set N := S.card / 2
        have hbeck_le_bip : beckConst * (S.card : ℝ) ≤ bipartiteBeckConst * (N : ℝ) := by
          rw [beckConst_def]
          nlinarith [bipartiteBeckConst_pos,
            show (S.card : ℝ) ≤ 3 * N by exact_mod_cast (by omega)]
        have hcol_S := (forall_pointLineIncidences_singleton_le_iff_forall_collinear_le S _).mp
          fun ℓ hℓ ↦ (hline ℓ hℓ).le.trans hbeck_le_bip
        obtain ⟨P, hPS, hP_card⟩ := Finset.exists_subset_card_eq (by omega : N ≤ S.card)
        obtain ⟨Q, hQ_sdiff, hQ_card⟩ := Finset.exists_subset_card_eq
          (show N ≤ (S \ P).card by rw [Finset.card_sdiff_of_subset hPS, hP_card]; omega)
        have hQS : Q ⊆ S := hQ_sdiff.trans Finset.sdiff_subset
        obtain ⟨p, hpP, hp_ge⟩ := exists_card_planarPencilLines_ge_bipartiteBeck P Q (by omega)
          (Finset.disjoint_left.mpr fun _ hxP hxQ ↦ (Finset.mem_sdiff.mp (hQ_sdiff hxQ)).2 hxP)
          hP_card.ge hQ_card.ge fun T hTQ hTc ↦ hcol_S T (hTQ.trans hQS) hTc
        exact Or.inr ⟨p, hPS hpP, hbeck_le_bip.trans
          (hp_ge.trans (by exact_mod_cast Finset.card_le_card (planarPencilLines_mono p hQS)))⟩

end BeckTheorems

/-! ### 3. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

private lemma disjoint_and_card_image_range_Ico {emb : ℕ → E2} (hemb : Function.Injective emb)
    (N : ℕ) : Disjoint ((Finset.range N).image emb) ((Finset.Ico N (2 * N)).image emb) ∧
      ((Finset.range N).image emb).card = N ∧ ((Finset.Ico N (2 * N)).image emb).card = N := by
  refine ⟨Finset.disjoint_left.mpr fun _ hxP hxQ ↦ ?_,
    by rw [Finset.card_image_of_injective _ hemb, Finset.card_range],
    by rw [Finset.card_image_of_injective _ hemb, Nat.card_Ico]; omega⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxP; obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hxQ
  have := hemb heq; have := Finset.mem_range.mp ha; have := (Finset.mem_Ico.mp hb).1; omega

private noncomputable def parabolaPt (x : ℝ) : E2 :=
  EuclideanSpace.single 0 x + EuclideanSpace.single 1 (x ^ 2)

private lemma parabolaPt_injective : Function.Injective parabolaPt := fun _ _ h ↦ by
  simpa [parabolaPt] using congrArg (· 0) h

private lemma card_collinear_parabola_le_two {T : Finset E2} (hpar : ∀ p ∈ T, p 1 = (p 0) ^ 2)
    (hcol : Collinear ℝ (T : Set E2)) : T.card ≤ 2 := by
  by_contra hgt; push Not at hgt
  obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  obtain ⟨p₃, hp₃_mem⟩ := Finset.card_pos.mp (show 0 < ((T.erase p₁).erase p₂).card by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp₁₂.symm, hp₂⟩),
      Finset.card_erase_of_mem hp₁]; omega)
  have hp₃ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp₃_mem)
  have hx_ne : ∀ {a b : E2}, a ∈ T → b ∈ T → a ≠ b → a 0 ≠ b 0 := fun ha hb hab heq ↦ hab <| by
    ext i; fin_cases i
    · simpa [Fin.zero_eta] using heq
    · simp only [Fin.mk_one, Fin.isValue]; rw [hpar _ ha, hpar _ hb, heq]
  have hvsub : p₃ -ᵥ p₁ ∈ vectorSpan ℝ ({p₁, p₂} : Set E2) := by
    rw [← direction_affineSpan]
    exact vsub_mem_direction (hcol.mem_affineSpan_of_mem_of_ne hp₁ hp₂ hp₃ hp₁₂)
      (left_mem_affineSpan_pair ℝ p₁ p₂)
  rw [vectorSpan_pair, Submodule.mem_span_singleton] at hvsub; obtain ⟨r, hr⟩ := hvsub
  have hr0 : r * (p₁ 0 - p₂ 0) = p₃ 0 - p₁ 0 := congrArg (· 0) hr
  have hr1 : r * (p₁ 1 - p₂ 1) = p₃ 1 - p₁ 1 := congrArg (· 1) hr
  rw [hpar _ hp₁, hpar _ hp₂, hpar _ hp₃] at hr1
  exact mul_ne_zero (sub_ne_zero.mpr (hx_ne hp₃ hp₁
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp₃_mem))))
    (sub_ne_zero.mpr (hx_ne hp₃ hp₂ (Finset.ne_of_mem_erase hp₃_mem)))
    (by linear_combination (p₁ 0 + p₂ 0) * hr0 - hr1)

/-- **Parabola non-vacuity witness for Bipartite Beck**: disjoint sets `P, Q` of size `N ≥ 1` on
`{(x, x^2)}` satisfy the anti-collinearity hypothesis of Bipartite Beck and realize at least
`2 ≤ bipartiteBeckConst * N` distinct guarded slopes from some `p ∈ P`. -/
theorem exists_parabola_bipartiteBeck_witness :
    ∃ (P Q : Finset (EuclideanSpace ℝ (Fin 2))) (N : ℕ),
      1 ≤ N ∧ Disjoint P Q ∧ P.card = N ∧ Q.card = N ∧ (∀ p ∈ P ∪ Q, p 1 = (p 0) ^ 2) ∧
      (∀ T ⊆ Q, Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) →
        (T.card : ℝ) ≤ bipartiteBeckConst * (N : ℝ)) ∧
      (∃ p ∈ P, 2 ≤
        (((Q.filter fun q ↦ p 0 ≠ q 0).image fun q ↦ (p 1 - q 1) / (p 0 - q 0)).card : ℝ)) := by
  let N : ℕ := 2 ^ 20
  have hN : 1 ≤ N := by decide
  have h2_eq : bipartiteBeckConst * (N : ℝ) = 2 := by
    rw [bipartiteBeckConst_def, show (N : ℝ) = 2 ^ 20 by norm_num]; norm_num
  let emb : ℕ → E2 := fun k ↦ parabolaPt (k : ℝ)
  obtain ⟨hdisj, hP_card, hQ_card⟩ :=
    disjoint_and_card_image_range_Ico (parabolaPt_injective.comp Nat.cast_injective) N
  let P := (Finset.range N).image emb; let Q := (Finset.Ico N (2 * N)).image emb
  have hpar : ∀ p ∈ P ∪ Q, p 1 = (p 0) ^ 2 := fun p hp ↦ by
    rcases Finset.mem_union.mp hp with hp' | hp' <;>
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp'; simp [emb, parabolaPt]
  have hcol_Q :
      ∀ T ⊆ Q, Collinear ℝ (T : Set E2) → (T.card : ℝ) ≤ bipartiteBeckConst * (N : ℝ) :=
    fun T hTQ hcol ↦ h2_eq ▸ by
      exact_mod_cast card_collinear_parabola_le_two
        (fun p hp ↦ hpar p (Finset.mem_union_right _ (hTQ hp))) hcol
  obtain ⟨p, hpP, hp_slopes⟩ :=
    exists_card_slopes_ge_bipartiteBeck P Q hN hdisj hP_card.ge hQ_card.ge hcol_Q
  exact ⟨P, Q, N, hN, hdisj, hP_card, hQ_card, hpar, hcol_Q, ⟨p, hpP, h2_eq ▸ hp_slopes⟩⟩

/-- **Necessity of the collinearity bound in Bipartite Beck**: for every `N ≥ 1`, disjoint sets
`P, Q` of size `N` on a horizontal line span only `1` affine line and `1` guarded slope from any
`p ∈ P`. -/
theorem exists_collinear_counterexample_bipartiteBeck {N : ℕ} (hN : 1 ≤ N) :
    ∃ P Q : Finset (EuclideanSpace ℝ (Fin 2)), Disjoint P Q ∧ P.card = N ∧ Q.card = N ∧
      Collinear ℝ ((P ∪ Q : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ p ∈ P, (planarPencilLines p Q).card = 1 ∧
        ((Q.filter fun q ↦ p 0 ≠ q 0).image fun q ↦ (p 1 - q 1) / (p 0 - q 0)).card = 1) := by
  let emb : ℕ → E2 := fun k ↦ EuclideanSpace.single 0 (k : ℝ)
  have hemb_inj : Function.Injective emb := fun a b h ↦
    Nat.cast_injective (by simpa [emb] using congrArg (· 0) h : (a : ℝ) = b)
  obtain ⟨hdisj, hP_card, hQ_card⟩ := disjoint_and_card_image_range_Ico hemb_inj N
  let P := (Finset.range N).image emb; let Q := (Finset.Ico N (2 * N)).image emb
  let e₁ : E2 := EuclideanSpace.single 1 (1 : ℝ)
  have he₁ : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congrFun (congrArg WithLp.ofLp h) 1
  let ℓ₀ := innerEqLine e₁ 0
  have hℓ₀_dim : Module.finrank ℝ ℓ₀.direction = 1 := finrank_direction_innerEqLine he₁ 0
  have hemb_mem : ∀ k : ℕ, emb k ∈ ℓ₀ := fun k ↦ by
    rw [mem_innerEqLine_iff, EuclideanSpace.inner_single_left]; simp [emb]
  let S₀ : Finset E2 := P ∪ Q
  have hPQ_mem : ∀ x ∈ S₀, x ∈ ℓ₀ := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hx' | hx' <;>
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx'; exact hemb_mem k
  have hvec : vectorSpan ℝ (S₀ : Set E2) ≤ ℓ₀.direction := by
    rw [← direction_affineSpan]; exact direction_le (affineSpan_le.mpr fun x hx ↦ hPQ_mem x hx)
  have : FiniteDimensional ℝ ℓ₀.direction := Module.finite_of_finrank_pos (by omega)
  have hcol_PQ : Collinear ℝ (S₀ : Set E2) :=
    collinear_iff_finrank_le_one.mpr ((Submodule.finrank_mono hvec).trans hℓ₀_dim.le)
  refine ⟨P, Q, hdisj, hP_card, hQ_card, hcol_PQ, fun p hpP ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpP
  have ha_lt : a < N := Finset.mem_range.mp ha
  have hN_mem : emb N ∈ Q := Finset.mem_image_of_mem emb (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  have hsp_eq : planarPencilLines (emb a) Q = {ℓ₀} := by
    ext ℓ; rw [mem_planarPencilLines_iff, Finset.mem_singleton]
    refine ⟨fun ⟨q, hqQ, hqp, h⟩ ↦ h ▸ eq_of_mem_of_finrank_direction_eq_one
        (finrank_direction_line_of_ne hqp.symm) hℓ₀_dim hqp.symm
        (left_mem_affineSpan_pair ℝ _ _) (right_mem_affineSpan_pair ℝ _ _)
        (hemb_mem a) (hPQ_mem q (Finset.mem_union_right _ hqQ)), fun h ↦ ?_⟩
    have hne : emb N ≠ emb a := fun heq ↦ by have := hemb_inj heq; omega
    exact ⟨emb N, hN_mem, hne, h ▸ eq_of_mem_of_finrank_direction_eq_one
      (finrank_direction_line_of_ne hne.symm) hℓ₀_dim hne.symm (left_mem_affineSpan_pair ℝ _ _)
      (right_mem_affineSpan_pair ℝ _ _) (hemb_mem a) (hemb_mem N)⟩
  have hsl_eq : ((Q.filter fun q ↦ (emb a) 0 ≠ q 0).image
      fun q ↦ ((emb a) 1 - q 1) / ((emb a) 0 - q 0)) = {0} := by
    ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨q, ⟨hqQ, _⟩, hm⟩ ↦ ?_, fun hm ↦ ⟨emb N, ⟨hN_mem, fun h0 ↦ ha_lt.ne <|
        Nat.cast_injective (R := ℝ) <| by simpa [emb] using h0⟩, by simpa [emb] using hm.symm⟩⟩
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hqQ; simpa [emb] using hm.symm
  rw [hsp_eq, hsl_eq, Finset.card_singleton, Finset.card_singleton]; exact ⟨rfl, rfl⟩

end Witnesses

end AffineSubspace

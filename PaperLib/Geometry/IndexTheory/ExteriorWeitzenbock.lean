/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.ExteriorHodge
public import PaperLib.Geometry.IndexTheory.SkewClifford

/-!
# Exterior Hodge Star, `so(n)` Action, and Algebraic Weitzenböck Curvature

Algebraic exterior and Clifford identities used to derive the Weitzenböck–Lichnerowicz formula
in a local orthonormal frame on an oriented `4k`-dimensional Riemannian manifold:

- `TauCeti.hodgeStarExt`: full-degree Hodge star `⋆(e_S) = (-1)^{invCount S Sᶜ} e_{Sᶜ}` on
  `ExteriorSpace n`, agreeing with `Orientation.formHodgeStar` in every degree `r + l = n`.
- `TauCeti.hodgeStarExt_extWedge_hodgeStarExt`: `⋆ (ε_i (⋆ v)) = ι_i v` in dimension `4 * k`.
- `TauCeti.soAction`: the `so(n)` derivation action `∑_{p, q} A_{p q} ε_p ι_q` on
  `ExteriorSpace n`, its commutation with `hodgeStarExt` and `cliffL`, and its Lie bracket.
- `TauCeti.curvClifford_preserves_degree`: purely algebraic degree preservation of the
  Weitzenböck curvature endomorphism `(1/2) ∑_{i, j} c_i c_j soAction(R_{ij})` via first Bianchi
  and Ricci symmetry.
- `TauCeti.inner_extWedge_formToExt`: pairing `ε_q e_T` with `formToExt e (r + 1) α`.
-/

public section

noncomputable section

open Module Finset
open scoped InnerProductSpace Matrix

namespace TauCeti

/-! ### 1. Basis expansion and `cliffL` helper -/

/-- Expansion of any vector `v : ExteriorSpace n` in the orthonormal basis `extBasis`. -/
theorem exteriorSpace_eq_sum_extBasis {n : ℕ} (v : ExteriorSpace n) :
    v = ∑ S : Finset (Fin n), v S • extBasis S := by
  ext T
  conv_rhs => rw [← inner_extBasis_left]
  rw [inner_sum]
  simp [real_inner_smul_right, inner_extBasis]

/-- `cliffL i` equals `extWedge i - extContract i`. -/
theorem cliffL_eq_sub {n : ℕ} (i : Fin n) :
    cliffL i = extWedge i - extContract i := by
  apply LinearMap.ext
  intro v
  have hbasis : ∀ S : Finset (Fin n),
      cliffL i (extBasis S) = (extWedge i - extContract i) (extBasis S) := by
    intro S
    rw [LinearMap.sub_apply, cliffL_extBasis, extWedge_extBasis, extContract_extBasis]
    by_cases hi : i ∈ S
    · have hsd : symmDiff S {i} = S.erase i := by
        ext x
        simp only [mem_symmDiff, mem_singleton, mem_erase]
        by_cases hxi : x = i
        · subst hxi; simp [hi]
        · simp [hxi]
      simp only [hi, not_true_eq_false, ↓reduceIte, hsd, zero_sub, mul_neg_one, neg_smul]
    · have hsd : symmDiff S {i} = insert i S := by
        ext x
        simp only [mem_symmDiff, mem_singleton, mem_insert]
        by_cases hxi : x = i
        · subst hxi; simp [hi]
        · simp [hxi]
      simp only [hi, not_false_eq_true, ↓reduceIte, hsd, sub_zero, mul_one]
  rw [exteriorSpace_eq_sum_extBasis v, map_sum, map_sum]
  exact sum_congr rfl fun S _ ↦ by rw [map_smul, map_smul, hbasis S]

/-! ### 2. Full-degree Hodge star on `ExteriorSpace n` -/

/-- The Hodge star endomorphism on `ExteriorSpace n` across all form degrees simultaneously:
`⋆(e_S) = (-1)^{invCount S Sᶜ} e_{Sᶜ}`. -/
def hodgeStarExt (n : ℕ) : Module.End ℝ (ExteriorSpace n) where
  toFun v := WithLp.toLp 2 fun T ↦ (-1 : ℝ) ^ invCount Tᶜ T * v Tᶜ
  map_add' v w := by ext T; simp [mul_add]
  map_smul' c v := by ext T; simp [mul_left_comm]

@[simp]
theorem hodgeStarExt_extBasis {n : ℕ} (S : Finset (Fin n)) :
    hodgeStarExt n (extBasis S) = (-1 : ℝ) ^ invCount S Sᶜ • extBasis Sᶜ := by
  ext T
  simp only [hodgeStarExt, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul,
    extBasis_apply]
  by_cases hT : T = Sᶜ
  · subst hT; simp
  · have hTc : S ≠ Tᶜ := fun h ↦ hT (by rw [h, compl_compl])
    have hST : Sᶜ ≠ T := Ne.symm hT
    simp [hTc, hST]

/-- On `ExteriorSpace (4 * k)`, `hodgeStarExt (4 * k)` agrees on each degree `|S|` with a sign
times `cliffLProd Finset.univ`. -/
theorem hodgeStarExt_eq_cliffLProd_univ {k : ℕ} (S : Finset (Fin (4 * k))) :
    hodgeStarExt (4 * k) (extBasis S) =
      (-1 : ℝ) ^ (S.card * (S.card - 1) / 2) • cliffLProd Finset.univ (extBasis S) := by
  rw [hodgeStarExt_extBasis, cliffLProd_univ_extBasis, prod_koszulSign_eq_neg_one_pow, smul_smul]
  congr 1
  have hpart : ((S ×ˢ Sᶜ).filter fun p ↦ p.1 < p.2).card + invCount S Sᶜ = S.card * Sᶜ.card := by
    rw [invCount_def, ← card_union_of_disjoint]
    · have hunion : ((S ×ˢ Sᶜ).filter fun p ↦ p.1 < p.2) ∪
          ((S ×ˢ Sᶜ).filter fun p ↦ p.2 < p.1) = S ×ˢ Sᶜ := by
        ext ⟨a, b⟩
        simp only [mem_union, mem_filter, mem_product]
        refine ⟨fun h ↦ h.elim And.left And.left, fun h ↦ ?_⟩
        have hne : a ≠ b := fun heq ↦ (mem_compl.mp h.2) (heq ▸ h.1)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hgt⟩
      rw [hunion, card_product]
    · rw [disjoint_left]
      intro p hp1 hp2
      exact lt_asymm (mem_filter.mp hp1).2 (mem_filter.mp hp2).2
  rw [← pow_add, ← pow_add]
  have heven : Even (invCount S Sᶜ +
      (S.card * (S.card - 1) / 2 +
        (S.card + (S.card * (S.card - 1) / 2 + ((S ×ˢ Sᶜ).filter fun p ↦ p.1 < p.2).card)))) := by
    have h1 : invCount S Sᶜ +
        (S.card * (S.card - 1) / 2 +
          (S.card + (S.card * (S.card - 1) / 2 + ((S ×ˢ Sᶜ).filter fun p ↦ p.1 < p.2).card))) =
        2 * (S.card * (S.card - 1) / 2) + (S.card * Sᶜ.card + S.card) := by omega
    rw [h1]
    refine Even.add ⟨_, by ring⟩ ?_
    have hle : S.card ≤ 4 * k := by simpa using card_le_univ S
    have h2 : S.card * Sᶜ.card + S.card = S.card * (4 * k) - S.card * (S.card - 1) := by
      rw [card_compl, Fintype.card_fin]
      refine Nat.eq_sub_of_add_eq ?_
      cases hS : S.card with
      | zero => simp
      | succ m =>
        have hle' : m + 1 ≤ 4 * k := hS ▸ hle
        rw [Nat.add_sub_cancel]
        zify [hle']; ring
    have hev1 : Even (S.card * (4 * k)) := ⟨S.card * (2 * k), by ring⟩
    have hev2 : Even (S.card * (S.card - 1)) := Nat.even_mul_pred_self S.card
    have hle2 : S.card * (S.card - 1) ≤ S.card * (4 * k) :=
      Nat.mul_le_mul_left _ (Nat.le_trans (Nat.sub_le _ _) hle)
    rw [h2]
    exact (Nat.even_sub hle2).mpr (iff_of_true hev1 hev2)
  exact neg_one_pow_congr (Nat.even_add.mp heven)

/-- On `ExteriorSpace (4 * k)`, `hodgeStarExt` squares to `(-1)^|S|` on `extBasis S`. -/
theorem hodgeStarExt_hodgeStarExt_extBasis {k : ℕ} (S : Finset (Fin (4 * k))) :
    hodgeStarExt (4 * k) (hodgeStarExt (4 * k) (extBasis S)) =
      (-1 : ℝ) ^ S.card • extBasis S := by
  rw [hodgeStarExt_extBasis, map_smul, hodgeStarExt_extBasis, smul_smul, compl_compl, ← pow_add]
  congr 1
  have hsum : invCount S Sᶜ + invCount Sᶜ S = S.card * Sᶜ.card := by
    rw [invCount_def, invCount_def]
    have hbij : ((Sᶜ ×ˢ S).filter fun p ↦ p.2 < p.1).card =
        ((S ×ˢ Sᶜ).filter fun p ↦ p.1 < p.2).card :=
      card_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ by
          obtain ⟨hmem, hlt⟩ := mem_filter.mp hp
          obtain ⟨h1, h2⟩ := mem_product.mp hmem
          exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hlt⟩)
        (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun q hq ↦ by
          obtain ⟨hmem, hlt⟩ := mem_filter.mp hq
          obtain ⟨h1, h2⟩ := mem_product.mp hmem
          exact ⟨(q.2, q.1), mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩)
    rw [hbij, ← card_union_of_disjoint]
    · have hunion : ((S ×ˢ Sᶜ).filter fun p ↦ p.2 < p.1) ∪
          ((S ×ˢ Sᶜ).filter fun p ↦ p.1 < p.2) = S ×ˢ Sᶜ := by
        ext ⟨a, b⟩
        simp only [mem_union, mem_filter, mem_product]
        refine ⟨fun h ↦ h.elim And.left And.left, fun h ↦ ?_⟩
        have hne : a ≠ b := fun heq ↦ (mem_compl.mp h.2) (heq ▸ h.1)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨h, hlt⟩
        · exact Or.inl ⟨h, hgt⟩
      rw [hunion, card_product]
    · rw [disjoint_left]
      intro p hp1 hp2
      exact lt_asymm (mem_filter.mp hp1).2 (mem_filter.mp hp2).2
  rw [hsum]
  have hle : S.card ≤ 4 * k := by simpa using card_le_univ S
  have hev : Even (S.card * Sᶜ.card + S.card) := by
    rw [card_compl, Fintype.card_fin]
    have h2 : S.card * (4 * k - S.card) + S.card = S.card * (4 * k) - S.card * (S.card - 1) := by
      refine Nat.eq_sub_of_add_eq ?_
      cases hS : S.card with
      | zero => simp
      | succ m =>
        have hle' : m + 1 ≤ 4 * k := hS ▸ hle
        rw [Nat.add_sub_cancel]
        zify [hle']; ring
    rw [h2]
    have hle2 : S.card * (S.card - 1) ≤ S.card * (4 * k) :=
      Nat.mul_le_mul_left _ (Nat.le_trans (Nat.sub_le _ _) hle)
    exact (Nat.even_sub hle2).mpr
      (iff_of_true ⟨S.card * (2 * k), by ring⟩ (Nat.even_mul_pred_self S.card))
  exact neg_one_pow_congr (Nat.even_add.mp hev)

/-- Intertwining of `hodgeStarExt` with `extWedge` and `extContract`:
`⋆ (ε_i e_S) = (-1)^|S| ι_i (⋆ e_S)`. -/
theorem hodgeStarExt_extWedge_extBasis {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    hodgeStarExt n (extWedge i (extBasis S)) =
      (-1 : ℝ) ^ S.card • extContract i (hodgeStarExt n (extBasis S)) := by
  rw [extWedge_extBasis, hodgeStarExt_extBasis, map_smul, extContract_extBasis]
  by_cases hi : i ∈ S
  · have hi' : i ∉ Sᶜ := by simp [hi]
    simp only [hi, not_true_eq_false, ↓reduceIte, hi', map_zero, smul_zero]
  · have hi' : i ∈ Sᶜ := by simp [hi]
    have hcompl : (insert i S)ᶜ = Sᶜ.erase i := by
      ext j; simp [mem_erase]
    simp only [hi, not_false_eq_true, ↓reduceIte, hi', map_smul, hodgeStarExt_extBasis,
      smul_smul, hcompl]
    congr 1
    rw [koszulSign_def, koszulSign_def, ← pow_add, ← pow_add, ← pow_add]
    have hS_split : (S.filter (· < i)).card + (S.filter (i < ·)).card = S.card := by
      rw [← card_union_of_disjoint]
      · have hunion : (S.filter (· < i)) ∪ (S.filter (i < ·)) = S := by
          ext j
          simp only [mem_union, mem_filter]
          refine ⟨fun h ↦ h.elim And.left And.left, fun hj ↦ ?_⟩
          have hne : j ≠ i := fun heq ↦ hi (heq ▸ hj)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨hj, hlt⟩
          · exact Or.inr ⟨hj, hgt⟩
        rw [hunion]
      · rw [disjoint_left]; intro j hj1 hj2
        exact lt_asymm (mem_filter.mp hj1).2 (mem_filter.mp hj2).2
    have hinv_rel : invCount (insert i S) (Sᶜ.erase i) + (S.filter (i < ·)).card =
        invCount S Sᶜ + ((Sᶜ.erase i).filter (· < i)).card := by
      rw [invCount_def, invCount_def]
      have hLHS : ((insert i S ×ˢ Sᶜ.erase i).filter fun p ↦ p.2 < p.1).card =
          ((S ×ˢ Sᶜ.erase i).filter fun p ↦ p.2 < p.1).card +
            ((Sᶜ.erase i).filter (· < i)).card := by
        have hdisj : Disjoint ((S ×ˢ Sᶜ.erase i).filter fun p ↦ p.2 < p.1)
            (({i} ×ˢ Sᶜ.erase i).filter fun p ↦ p.2 < p.1) := by
          rw [disjoint_left]; intro p hp1 hp2
          have h1 := (mem_product.mp (mem_filter.mp hp1).1).1
          have h2 := mem_singleton.mp (mem_product.mp (mem_filter.mp hp2).1).1
          exact hi (h2 ▸ h1)
        have hunion : ((insert i S ×ˢ Sᶜ.erase i).filter fun p ↦ p.2 < p.1) =
            ((S ×ˢ Sᶜ.erase i).filter fun p ↦ p.2 < p.1) ∪
              (({i} ×ˢ Sᶜ.erase i).filter fun p ↦ p.2 < p.1) := by
          ext ⟨a, b⟩
          simp only [mem_filter, mem_product, mem_insert, mem_union, mem_singleton]
          tauto
        rw [hunion, card_union_of_disjoint hdisj]
        congr 1
        refine card_bij (fun p _ ↦ p.2)
          (fun p hp ↦ by
            obtain ⟨hmem, hlt⟩ := mem_filter.mp hp
            obtain ⟨h1, h2⟩ := mem_product.mp hmem
            rw [mem_singleton.mp h1] at hlt
            exact mem_filter.mpr ⟨h2, hlt⟩)
          (fun p₁ hp1 p₂ hp2 h ↦ Prod.ext
            ((mem_singleton.mp (mem_product.mp (mem_filter.mp hp1).1).1).trans
              (mem_singleton.mp (mem_product.mp (mem_filter.mp hp2).1).1).symm) h)
          (fun b hb ↦ ⟨(i, b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_singleton_self i,
            (mem_filter.mp hb).1⟩, (mem_filter.mp hb).2⟩, rfl⟩)
      have hRHS : ((S ×ˢ Sᶜ).filter fun p ↦ p.2 < p.1).card =
          ((S ×ˢ Sᶜ.erase i).filter fun p ↦ p.2 < p.1).card +
            (S.filter (i < ·)).card := by
        have hdisj : Disjoint ((S ×ˢ Sᶜ.erase i).filter fun p ↦ p.2 < p.1)
            ((S ×ˢ {i}).filter fun p ↦ p.2 < p.1) := by
          rw [disjoint_left]; intro p hp1 hp2
          have h1 := (mem_erase.mp (mem_product.mp (mem_filter.mp hp1).1).2).1
          have h2 := mem_singleton.mp (mem_product.mp (mem_filter.mp hp2).1).2
          exact h1 h2
        have hunion : ((S ×ˢ Sᶜ).filter fun p ↦ p.2 < p.1) =
            ((S ×ˢ Sᶜ.erase i).filter fun p ↦ p.2 < p.1) ∪
              ((S ×ˢ {i}).filter fun p ↦ p.2 < p.1) := by
          ext ⟨a, b⟩
          simp only [mem_filter, mem_product, mem_union, mem_erase, mem_singleton]
          refine ⟨fun ⟨⟨ha, hb⟩, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
          · by_cases hbi : b = i
            · exact Or.inr ⟨⟨ha, hbi⟩, hlt⟩
            · exact Or.inl ⟨⟨ha, hbi, hb⟩, hlt⟩
          · rcases h with ⟨⟨ha, _, hb⟩, hlt⟩ | ⟨⟨ha, rfl⟩, hlt⟩
            · exact ⟨⟨ha, hb⟩, hlt⟩
            · exact ⟨⟨ha, hi'⟩, hlt⟩
        rw [hunion, card_union_of_disjoint hdisj]
        congr 1
        refine card_bij (fun p _ ↦ p.1)
          (fun p hp ↦ by
            obtain ⟨hmem, hlt⟩ := mem_filter.mp hp
            obtain ⟨h1, h2⟩ := mem_product.mp hmem
            rw [mem_singleton.mp h2] at hlt
            exact mem_filter.mpr ⟨h1, hlt⟩)
          (fun p₁ hp1 p₂ hp2 h ↦ Prod.ext h
            ((mem_singleton.mp (mem_product.mp (mem_filter.mp hp1).1).2).trans
              (mem_singleton.mp (mem_product.mp (mem_filter.mp hp2).1).2).symm))
          (fun a ha ↦ ⟨(a, i), mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp ha).1,
            mem_singleton_self i⟩, (mem_filter.mp ha).2⟩, rfl⟩)
      omega
    have hcer : (Sᶜ.filter (· < i)).card = ((Sᶜ.erase i).filter (· < i)).card := by
      congr 1; ext j; simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨hj, hlt⟩ ↦ ⟨⟨ne_of_lt hlt, hj⟩, hlt⟩, fun ⟨⟨_, hj⟩, hlt⟩ ↦ ⟨hj, hlt⟩⟩
    have hev : Even ((S.filter (· < i)).card + invCount (insert i S) (Sᶜ.erase i) +
        (S.card + (invCount S Sᶜ + (Sᶜ.filter (· < i)).card))) := by
      rw [hcer]
      refine ⟨(S.filter (· < i)).card + invCount S Sᶜ + ((Sᶜ.erase i).filter (· < i)).card, ?_⟩
      omega
    exact neg_one_pow_congr (Nat.even_add.mp hev)

/-- In dimension `4 * k`, `⋆ (ε_i (⋆ v)) = ι_i v` for every `v : ExteriorSpace (4 * k)`. -/
theorem hodgeStarExt_extWedge_hodgeStarExt {k : ℕ} (i : Fin (4 * k)) (v : ExteriorSpace (4 * k)) :
    hodgeStarExt (4 * k) (extWedge i (hodgeStarExt (4 * k) v)) = extContract i v := by
  have hbasis : ∀ S : Finset (Fin (4 * k)),
      hodgeStarExt (4 * k) (extWedge i (hodgeStarExt (4 * k) (extBasis S))) =
        extContract i (extBasis S) := by
    intro S
    calc hodgeStarExt (4 * k) (extWedge i (hodgeStarExt (4 * k) (extBasis S)))
        = (-1 : ℝ) ^ invCount S Sᶜ • hodgeStarExt (4 * k) (extWedge i (extBasis Sᶜ)) := by
            rw [hodgeStarExt_extBasis, map_smul, map_smul]
      _ = (-1 : ℝ) ^ invCount S Sᶜ •
            ((-1 : ℝ) ^ Sᶜ.card • extContract i (hodgeStarExt (4 * k) (extBasis Sᶜ))) := by
            rw [hodgeStarExt_extWedge_extBasis]
      _ = (-1 : ℝ) ^ Sᶜ.card •
            extContract i (hodgeStarExt (4 * k) ((-1 : ℝ) ^ invCount S Sᶜ • extBasis Sᶜ)) := by
            rw [map_smul, map_smul, smul_comm]
      _ = (-1 : ℝ) ^ Sᶜ.card •
            extContract i (hodgeStarExt (4 * k) (hodgeStarExt (4 * k) (extBasis S))) := by
            rw [← hodgeStarExt_extBasis]
      _ = (-1 : ℝ) ^ (Sᶜ.card + S.card) • extContract i (extBasis S) := by
            rw [hodgeStarExt_hodgeStarExt_extBasis, map_smul, smul_smul, ← pow_add]
      _ = extContract i (extBasis S) := by
            have hcard : Sᶜ.card + S.card = 4 * k := by
              rw [card_compl, Fintype.card_fin]
              exact Nat.sub_add_cancel (by simpa using card_le_univ S)
            have hev : Even (4 * k) := ⟨2 * k, by ring⟩
            rw [hcard, hev.neg_one_pow, one_smul]
  rw [exteriorSpace_eq_sum_extBasis v]
  simp only [map_sum, map_smul, hbasis]

/-- On an oriented `n`-dimensional inner product space with positively oriented orthonormal basis
`e`, `formToExt` intertwines `o.formHodgeStar` with `hodgeStarExt n` in EVERY degree `r + l = n`. -/
theorem formToExt_formHodgeStar_general {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n r l : ℕ}
    [Fact (finrank ℝ V = n)] (o : Orientation ℝ V (Fin n))
    (e : OrthonormalBasis (Fin n) ℝ V) (he : o.volumeForm e = 1)
    (hrl : r + l = finrank ℝ V) (α : V [⋀^Fin r]→L[ℝ] ℝ) :
    formToExt e l (o.formHodgeStar hrl α) = hodgeStarExt n (formToExt e r α) := by
  have hrln : r + l = n := hrl.trans (Fact.out : finrank ℝ V = n)
  let b := (e.exteriorPower r).toBasis.map (alternatingFormEquiv V r)
  have hbasis : ∀ s : Set.powersetCard (Fin n) r,
      formToExt e l (o.formHodgeStar hrl (b s)) = hodgeStarExt n (formToExt e r (b s)) := by
    intro s
    simp only [b, Basis.map_apply, OrthonormalBasis.coe_toBasis]
    rw [formToExt_basis, hodgeStarExt_extBasis]
    have hs_eq : e.exteriorPower r s =
        exteriorPower.ιMulti ℝ r (e ∘ Set.powersetCard.ofFinEmbEquiv.symm s) := by
      rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
        exteriorPower.basis_apply, exteriorPower.ιMulti_family, OrthonormalBasis.coe_toBasis]
    have hcomp_card : s.1ᶜ.card = l := by
      rw [card_compl, Fintype.card_fin, s.2]; omega
    ext T
    rw [formToExt_apply_coord, PiLp.smul_apply, smul_eq_mul, extBasis_apply]
    by_cases hT : T.card = l
    · simp only [hT, ↓reduceDIte, hs_eq,
        Orientation.formHodgeStar_alternatingFormEquiv_ιMulti_apply]
      let u := Set.powersetCard.ofFinEmbEquiv.symm s
      let w := Set.powersetCard.ofFinEmbEquiv.symm ⟨T, hT⟩
      let f : Fin n → Fin n := Fin.append (fun i ↦ u i) (fun j ↦ w j) ∘ Fin.cast hrln.symm
      have hvol_eq : o.volumeForm
          (Fin.append (e ∘ u) (e ∘ w) ∘ Fin.cast hrln.symm) = o.volumeForm (e ∘ f) := by
        congr 1; ext i; simp only [Function.comp_def, f]
        refine Fin.addCases (fun a ↦ by simp) (fun j ↦ by rw [Fin.append_right, Fin.append_right])
          (Fin.cast hrln.symm i)
      rw [show (Fin.cast (hrl.trans (Fact.out : finrank ℝ V = n)).symm : Fin n → Fin (r + l)) =
          Fin.cast hrln.symm from rfl, hvol_eq]
      by_cases hTc : s.1ᶜ = T
      · subst hTc
        simp only [↓reduceIte, mul_one]
        have hu_mem : ∀ a, u a ∈ s.1 := fun a ↦
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s (u a)).mp
            (Set.mem_range_self a)
        have hw_mem : ∀ j, w j ∈ s.1ᶜ := fun j ↦
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨s.1ᶜ, hT⟩ (w j)).mp
            (Set.mem_range_self j)
        have hbij : Function.Bijective f := by
          refine Finite.injective_iff_bijective.mp ?_
          intro x y hxy
          have hcast : Fin.cast hrln.symm x = Fin.cast hrln.symm y := by
            change Fin.append (fun i ↦ u i) (fun j ↦ w j) (Fin.cast hrln.symm x) =
              Fin.append (fun i ↦ u i) (fun j ↦ w j) (Fin.cast hrln.symm y) at hxy
            revert hxy
            refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) (Fin.cast hrln.symm x)
            · refine Fin.addCases (fun a' h ↦ ?_) (fun j' h ↦ ?_) (Fin.cast hrln.symm y)
              · simp only [Fin.append_left] at h
                exact congrArg (Fin.castAdd l) (u.injective h)
              · simp only [Fin.append_left, Fin.append_right] at h
                exact False.elim ((mem_compl.mp (hw_mem j')) (h ▸ hu_mem a))
            · refine Fin.addCases (fun a' h ↦ ?_) (fun j' h ↦ ?_) (Fin.cast hrln.symm y)
              · simp only [Fin.append_left, Fin.append_right] at h
                exact False.elim ((mem_compl.mp (hw_mem j)) (h.symm ▸ hu_mem a'))
              · simp only [Fin.append_right] at h
                exact congrArg (Fin.natAdd r) (w.injective h)
          exact Fin.ext (by simpa [Fin.ext_iff] using hcast)
        let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f hbij
        have hperm : o.volumeForm (e ∘ f) = (Equiv.Perm.sign σ : ℝ) * o.volumeForm e := by
          simpa [σ, Units.smul_def, zsmul_eq_mul] using o.volumeForm.map_perm e σ
        rw [hperm, he, mul_one, perm_sign_eq_signAux]
        unfold Equiv.Perm.signAux
        rw [show (((∏ x ∈ Equiv.Perm.finPairsLT n,
            (if σ x.1 ≤ σ x.2 then (-1 : ℤˣ) else 1)) : ℤˣ) : ℤ) =
            ∏ x ∈ Equiv.Perm.finPairsLT n,
              (((if σ x.1 ≤ σ x.2 then (-1 : ℤˣ) else 1) : ℤˣ) : ℤ) from
          map_prod (Units.coeHom ℤ) _ _, Int.cast_prod]
        have hprod_ite :
            (∏ x ∈ Equiv.Perm.finPairsLT n,
              ((if σ x.1 ≤ σ x.2 then (-1 : ℤˣ) else 1 : ℤˣ) : ℝ)) =
            (-1 : ℝ) ^ ((Equiv.Perm.finPairsLT n).filter fun x ↦ σ x.1 ≤ σ x.2).card := by
          rw [← prod_filter_mul_prod_filter_not (Equiv.Perm.finPairsLT n)
            (fun x ↦ σ x.1 ≤ σ x.2)]
          have h1 : (∏ x ∈ (Equiv.Perm.finPairsLT n).filter fun x ↦ σ x.1 ≤ σ x.2,
              ((if σ x.1 ≤ σ x.2 then (-1 : ℤˣ) else 1 : ℤˣ) : ℝ)) =
              ∏ _x ∈ (Equiv.Perm.finPairsLT n).filter fun x ↦ σ x.1 ≤ σ x.2, (-1 : ℝ) :=
            prod_congr rfl fun x hx ↦ by simp [(mem_filter.mp hx).2]
          have h2 : (∏ x ∈ (Equiv.Perm.finPairsLT n).filter fun x ↦ ¬ σ x.1 ≤ σ x.2,
              ((if σ x.1 ≤ σ x.2 then (-1 : ℤˣ) else 1 : ℤˣ) : ℝ)) =
              ∏ _x ∈ (Equiv.Perm.finPairsLT n).filter fun x ↦ ¬ σ x.1 ≤ σ x.2, (1 : ℝ) :=
            prod_congr rfl fun x hx ↦ by simp [(mem_filter.mp hx).2]
          rw [h1, h2, prod_const, prod_const_one, mul_one]
        rw [hprod_ite]
        congr 1
        rw [invCount_def]
        refine card_bij (fun x _ ↦ (σ x.2, σ x.1)) (fun x hx ↦ ?_)
          (fun x₁ _ x₂ _ h ↦ Sigma.ext (σ.injective (congrArg Prod.snd h))
            (heq_of_eq (σ.injective (congrArg Prod.fst h))))
          (fun p hp ↦ ?_)
        · obtain ⟨hpair, hle⟩ := mem_filter.mp hx
          have hlt : x.2 < x.1 := Equiv.Perm.mem_finPairsLT.mp hpair
          have hσlt : σ x.1 < σ x.2 := lt_of_le_of_ne hle (σ.injective.ne (ne_of_gt hlt))
          have h2 : x.2.1 < r := by
            by_contra hge; push Not at hge
            have h1 : r ≤ x.1.1 := le_trans hge (le_of_lt hlt)
            let b₁ : Fin l := ⟨x.1.1 - r, by omega⟩
            let b₂ : Fin l := ⟨x.2.1 - r, by omega⟩
            have hf1 : σ x.1 = w b₁ := by
              change Fin.append (fun i ↦ u i) (fun j ↦ w j) (Fin.cast hrln.symm x.1) = w b₁
              rw [show Fin.cast hrln.symm x.1 = Fin.natAdd r b₁ from
                Fin.ext (by simp [b₁]; omega), Fin.append_right]
            have hf2 : σ x.2 = w b₂ := by
              change Fin.append (fun i ↦ u i) (fun j ↦ w j) (Fin.cast hrln.symm x.2) = w b₂
              rw [show Fin.cast hrln.symm x.2 = Fin.natAdd r b₂ from
                Fin.ext (by simp [b₂]; omega), Fin.append_right]
            rw [hf1, hf2] at hσlt
            exact lt_asymm hσlt (w.strictMono (Fin.lt_def.mpr (by simp [b₁, b₂]; omega)))
          have h1 : r ≤ x.1.1 := by
            by_contra hlt1; push Not at hlt1
            let a₁ : Fin r := ⟨x.1.1, hlt1⟩
            let a₂ : Fin r := ⟨x.2.1, h2⟩
            have hf1 : σ x.1 = u a₁ := by
              change Fin.append (fun i ↦ u i) (fun j ↦ w j) (Fin.cast hrln.symm x.1) = u a₁
              rw [show Fin.cast hrln.symm x.1 = Fin.castAdd l a₁ from
                Fin.ext (by simp [a₁]), Fin.append_left]
            have hf2 : σ x.2 = u a₂ := by
              change Fin.append (fun i ↦ u i) (fun j ↦ w j) (Fin.cast hrln.symm x.2) = u a₂
              rw [show Fin.cast hrln.symm x.2 = Fin.castAdd l a₂ from
                Fin.ext (by simp [a₂]), Fin.append_left]
            rw [hf1, hf2] at hσlt
            exact lt_asymm hσlt (u.strictMono (Fin.lt_def.mpr hlt))
          have hσ2 : σ x.2 ∈ s.1 := by
            let a₂ : Fin r := ⟨x.2.1, h2⟩
            have hf2 : σ x.2 = u a₂ := by
              change Fin.append (fun i ↦ u i) (fun j ↦ w j) (Fin.cast hrln.symm x.2) = u a₂
              rw [show Fin.cast hrln.symm x.2 = Fin.castAdd l a₂ from
                Fin.ext (by simp [a₂]), Fin.append_left]
            exact hf2 ▸ hu_mem a₂
          have hσ1 : σ x.1 ∈ s.1ᶜ := by
            let b₁ : Fin l := ⟨x.1.1 - r, by omega⟩
            have hf1 : σ x.1 = w b₁ := by
              change Fin.append (fun i ↦ u i) (fun j ↦ w j) (Fin.cast hrln.symm x.1) = w b₁
              rw [show Fin.cast hrln.symm x.1 = Fin.natAdd r b₁ from
                Fin.ext (by simp [b₁]; omega), Fin.append_right]
            exact hf1 ▸ hw_mem b₁
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hσ2, hσ1⟩, hσlt⟩
        · obtain ⟨hp_prod, hlt⟩ := mem_filter.mp hp
          obtain ⟨hp1, hp2⟩ := mem_product.mp hp_prod
          obtain ⟨a, ha⟩ : ∃ a, u a = p.1 :=
            (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s p.1).mpr hp1
          obtain ⟨j, hj⟩ : ∃ j, w j = p.2 :=
            (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨s.1ᶜ, hT⟩ p.2).mpr hp2
          let x₁ : Fin n := Fin.cast hrln (Fin.natAdd r j)
          let x₂ : Fin n := Fin.cast hrln (Fin.castAdd l a)
          have hf1 : σ x₁ = p.2 := by
            change Fin.append (fun i ↦ u i) (fun j ↦ w j) (Fin.cast hrln.symm x₁) = p.2
            rw [show Fin.cast hrln.symm x₁ = Fin.natAdd r j from Fin.ext (by simp [x₁]),
              Fin.append_right, hj]
          have hf2 : σ x₂ = p.1 := by
            change Fin.append (fun i ↦ u i) (fun j ↦ w j) (Fin.cast hrln.symm x₂) = p.1
            rw [show Fin.cast hrln.symm x₂ = Fin.castAdd l a from Fin.ext (by simp [x₂]),
              Fin.append_left, ha]
          refine ⟨⟨x₁, x₂⟩, mem_filter.mpr ⟨Equiv.Perm.mem_finPairsLT.mpr ?_, ?_⟩,
            Prod.ext hf2 hf1⟩
          · exact Fin.lt_def.mpr (by simp [x₁, x₂]; omega)
          · rw [hf1, hf2]; exact le_of_lt hlt
      · simp only [hTc, ↓reduceIte, mul_zero]
        have hnotinj : ¬ Function.Injective f := by
          intro hinj
          have hdisj : Disjoint s.1 T := by
            rw [disjoint_left]
            intro a haS haT
            obtain ⟨i, hi⟩ : ∃ i, u i = a :=
              (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s a).mpr haS
            obtain ⟨j, hj⟩ : ∃ j, w j = a :=
              (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨T, hT⟩ a).mpr haT
            have h1 : f (Fin.cast hrln (Fin.castAdd l i)) = a := by
              change Fin.append (fun i ↦ u i) (fun j ↦ w j) (Fin.cast hrln.symm _) = a
              rw [show Fin.cast hrln.symm (Fin.cast hrln (Fin.castAdd l i)) = Fin.castAdd l i from
                Fin.ext (by simp), Fin.append_left, hi]
            have h2 : f (Fin.cast hrln (Fin.natAdd r j)) = a := by
              change Fin.append (fun i ↦ u i) (fun j ↦ w j) (Fin.cast hrln.symm _) = a
              rw [show Fin.cast hrln.symm (Fin.cast hrln (Fin.natAdd r j)) = Fin.natAdd r j from
                Fin.ext (by simp), Fin.append_right, hj]
            have hval := congrArg Fin.val (hinj (h1.trans h2.symm))
            simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at hval
            omega
          exact hTc (eq_of_subset_of_card_le (subset_compl_iff_disjoint_left.mpr hdisj)
            (by rw [hT, hcomp_card])).symm
        obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hnotinj
        exact o.volumeForm.map_eq_zero_of_eq (e ∘ f) (by simp [hxy]) hne
    · simp only [hT, ↓reduceDIte]
      have hne : s.1ᶜ ≠ T := fun h ↦ hT (h ▸ hcomp_card)
      simp [hne]
  rw [← b.sum_repr α, map_sum, map_sum, map_sum, map_sum]
  exact sum_congr rfl fun s _ ↦ by rw [map_smul, map_smul, map_smul, map_smul, hbasis s]

/-! ### 3. The `so(n)` derivation action and Weitzenböck curvature endomorphism -/

/-- The induced `so(n)` derivation action `∑_{p, q} A_{p q} ε_p ι_q` on `ExteriorSpace n`. -/
def soAction {n : ℕ} (A : Fin n → Fin n → ℝ) : Module.End ℝ (ExteriorSpace n) :=
  ∑ p : Fin n, ∑ q : Fin n, A p q • (extWedge p * extContract q)

theorem soAction_def {n : ℕ} (A : Fin n → Fin n → ℝ) :
    soAction A = ∑ p : Fin n, ∑ q : Fin n, A p q • (extWedge p * extContract q) := by rfl

@[simp]
theorem soAction_zero {n : ℕ} : soAction (fun _ _ : Fin n ↦ (0 : ℝ)) = 0 := by
  simp [soAction]

theorem soAction_add {n : ℕ} (A B : Fin n → Fin n → ℝ) :
    soAction (fun p q ↦ A p q + B p q) = soAction A + soAction B := by
  simp [soAction, add_smul, sum_add_distrib]

theorem soAction_smul {n : ℕ} (c : ℝ) (A : Fin n → Fin n → ℝ) :
    soAction (fun p q ↦ c * A p q) = c • soAction A := by
  simp [soAction, smul_sum, smul_smul]

theorem soAction_preserves_degree {n : ℕ} (A : Fin n → Fin n → ℝ) (S T : Finset (Fin n))
    (hcard : S.card ≠ T.card) :
    ⟪extBasis T, soAction A (extBasis S)⟫_ℝ = 0 := by
  simp only [soAction, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
    real_inner_smul_right]
  refine sum_eq_zero fun p _ ↦ sum_eq_zero fun q _ ↦ ?_
  rw [mul_eq_zero]; right
  rw [mul_apply_eq_comp, extContract_extBasis]
  split_ifs with hq
  · rw [map_smul, extWedge_extBasis]
    split_ifs with hp
    · simp
    · rw [smul_smul, real_inner_smul_right, inner_extBasis]
      have hne : T ≠ insert p (S.erase q) := fun h ↦ hcard <| by
        rw [h, card_insert_of_notMem hp, card_erase_of_mem hq]
        exact (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨q, hq⟩)).symm
      simp [hne]
  · simp

/-- `soAction A` commutes with `hodgeStarExt (4 * k)` for skew-symmetric `A`. -/
theorem hodgeStarExt_comm_soAction {k : ℕ} (A : Fin (4 * k) → Fin (4 * k) → ℝ)
    (hA : ∀ p q, A p q = -A q p) (v : ExteriorSpace (4 * k)) :
    hodgeStarExt (4 * k) (soAction A v) = soAction A (hodgeStarExt (4 * k) v) := by
  have hcl : cliffLProd Finset.univ * soAction A = soAction A * cliffLProd Finset.univ := by
    rw [soAction_def, soAction_eq_clifford A hA, mul_smul_comm, smul_mul_assoc]
    congr 1
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    have hL : ∀ j : Fin (4 * k),
        cliffLProd Finset.univ * cliffL j = -(cliffL j * cliffLProd Finset.univ) := by
      intro j
      have h := signatureChirality_mul_cliffL j
      rw [signatureChirality_def, smul_mul_assoc, mul_smul_comm, ← smul_neg] at h
      exact smul_right_injective _ (pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)) h
    have hR : ∀ j : Fin (4 * k),
        cliffLProd Finset.univ * cliffR j = cliffR j * cliffLProd Finset.univ := by
      intro j
      have h := signatureChirality_mul_cliffR j
      rw [signatureChirality_def, smul_mul_assoc, mul_smul_comm] at h
      exact smul_right_injective _ (pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)) h
    rw [mul_sub, sub_mul]
    congr 1
    · rw [← mul_assoc, hR p, mul_assoc, hR q, ← mul_assoc]
    · rw [← mul_assoc, hL p, neg_mul, mul_assoc, hL q, mul_neg, neg_neg, ← mul_assoc]
  have hbasis : ∀ S : Finset (Fin (4 * k)),
      hodgeStarExt (4 * k) (soAction A (extBasis S)) =
        soAction A (hodgeStarExt (4 * k) (extBasis S)) := by
    intro S
    have hdeg : ∀ T : Finset (Fin (4 * k)), T.card ≠ S.card →
        (soAction A (extBasis S)) T = 0 := fun T hT ↦ by
      have h0 := soAction_preserves_degree A S T (Ne.symm hT)
      rwa [inner_extBasis_left] at h0
    have hexp : soAction A (extBasis S) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (4 * k)) ↦ T.card = S.card),
          (soAction A (extBasis S) T) • extBasis T := by
      ext U
      conv_rhs => rw [← inner_extBasis_left]
      rw [inner_sum]
      simp_rw [real_inner_smul_right, inner_extBasis]
      by_cases hU : U.card = S.card
      · rw [sum_eq_single U]
        · simp
        · intro T _ hTU; simp [Ne.symm hTU]
        · intro h; exact False.elim (h (mem_filter.mpr ⟨mem_univ _, hU⟩))
      · rw [sum_eq_zero]
        · exact hdeg U hU
        · intro T hT
          have hne : U ≠ T := fun h ↦ hU (h ▸ (mem_filter.mp hT).2)
          simp [hne]
    rw [hexp, map_sum]
    simp_rw [map_smul, hodgeStarExt_eq_cliffLProd_univ]
    have hpull : (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (4 * k)) ↦ T.card = S.card),
        soAction A (extBasis S) T •
          ((-1 : ℝ) ^ (T.card * (T.card - 1) / 2) • cliffLProd Finset.univ (extBasis T))) =
        (-1 : ℝ) ^ (S.card * (S.card - 1) / 2) •
          cliffLProd Finset.univ (soAction A (extBasis S)) := by
      conv_rhs => rw [hexp, map_sum, smul_sum]
      refine sum_congr rfl fun T hT ↦ ?_
      rw [(mem_filter.mp hT).2, map_smul, smul_comm]
    rw [hpull, map_smul]
    congr 1
    exact congrArg (fun f : Module.End ℝ (ExteriorSpace (4 * k)) ↦ f (extBasis S)) hcl
  rw [exteriorSpace_eq_sum_extBasis v]
  simp only [map_sum, map_smul, hbasis]

/-- Commutator of `soAction A` with `cliffL j` for skew-symmetric `A`:
`[soAction A, c_j] = ∑_p A_{p j} c_p`. -/
theorem soAction_comm_cliffL {n : ℕ} (A : Fin n → Fin n → ℝ) (hA : ∀ p q, A p q = -A q p)
    (j : Fin n) :
    soAction A * cliffL j - cliffL j * soAction A = ∑ p : Fin n, A p j • cliffL p := by
  rw [soAction_def, soAction_eq_clifford A hA, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  simp_rw [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← sum_sub_distrib, ← smul_sub]
  have hterm : ∀ p q : Fin n,
      (cliffR p * cliffR q - cliffL p * cliffL q) * cliffL j -
        cliffL j * (cliffR p * cliffR q - cliffL p * cliffL q) =
      -((if p = j then (2 : ℝ) else 0) • cliffL q -
        (if q = j then (2 : ℝ) else 0) • cliffL p) := by
    intro p q
    have hRcomm : cliffR p * cliffR q * cliffL j = cliffL j * (cliffR p * cliffR q) := by
      rw [mul_assoc, cliffR_mul_cliffL, mul_neg, ← mul_assoc, cliffR_mul_cliffL, neg_mul,
        neg_neg, mul_assoc]
    have hL1 : cliffL q * cliffL j =
        -(cliffL j * cliffL q) + (if q = j then (-2 : ℝ) else 0) • 1 := by
      rw [← cliffL_anticomm q j]; abel
    have hL2 : cliffL p * cliffL j =
        -(cliffL j * cliffL p) + (if p = j then (-2 : ℝ) else 0) • 1 := by
      rw [← cliffL_anticomm p j]; abel
    have hLcomm : cliffL p * cliffL q * cliffL j - cliffL j * (cliffL p * cliffL q) =
        (if p = j then (2 : ℝ) else 0) • cliffL q -
        (if q = j then (2 : ℝ) else 0) • cliffL p := by
      calc cliffL p * cliffL q * cliffL j - cliffL j * (cliffL p * cliffL q)
          = cliffL p * (cliffL q * cliffL j) - cliffL j * (cliffL p * cliffL q) := by
              rw [mul_assoc]
        _ = cliffL p * (-(cliffL j * cliffL q) + (if q = j then (-2 : ℝ) else 0) • 1) -
              cliffL j * (cliffL p * cliffL q) := by rw [hL1]
        _ = -(cliffL p * cliffL j) * cliffL q +
              (if q = j then (-2 : ℝ) else 0) • cliffL p -
              cliffL j * cliffL p * cliffL q := by
              simp only [mul_add, mul_neg, mul_smul_comm, mul_one, mul_assoc, neg_mul]
        _ = -(-(cliffL j * cliffL p) + (if p = j then (-2 : ℝ) else 0) • 1) * cliffL q +
              (if q = j then (-2 : ℝ) else 0) • cliffL p -
              cliffL j * cliffL p * cliffL q := by rw [hL2]
        _ = (if p = j then (2 : ℝ) else 0) • cliffL q -
              (if q = j then (2 : ℝ) else 0) • cliffL p := by
              simp only [neg_add, neg_neg, add_mul, neg_mul, smul_mul_assoc, one_mul]
              split_ifs <;> simp; module
    rw [sub_mul, mul_sub, hRcomm]
    calc cliffL j * (cliffR p * cliffR q) - cliffL p * cliffL q * cliffL j -
          (cliffL j * (cliffR p * cliffR q) - cliffL j * (cliffL p * cliffL q))
        = -(cliffL p * cliffL q * cliffL j - cliffL j * (cliffL p * cliffL q)) := by abel
      _ = _ := by rw [hLcomm]
  simp_rw [hterm, smul_neg, sum_neg_distrib, smul_sub, sum_sub_distrib, smul_smul]
  have h1 : (∑ p : Fin n, ∑ q : Fin n,
      (A p q * if p = j then (2 : ℝ) else 0) • cliffL q) =
      (2 : ℝ) • ∑ q : Fin n, A j q • cliffL q := by
    rw [smul_sum, sum_eq_single j]
    · refine sum_congr rfl fun q _ ↦ by simp [smul_smul, mul_comm]
    · intro p _ hp; exact sum_eq_zero fun q _ ↦ by simp [hp]
    · intro h; exact False.elim (h (mem_univ j))
  have h2 : (∑ p : Fin n, ∑ q : Fin n,
      (A p q * if q = j then (2 : ℝ) else 0) • cliffL p) =
      (2 : ℝ) • ∑ p : Fin n, A p j • cliffL p := by
    rw [smul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [sum_eq_single j]
    · simp [smul_smul, mul_comm]
    · intro q _ hq; simp [hq]
    · intro h; exact False.elim (h (mem_univ j))
  rw [h1, h2]
  have hflip : (∑ q : Fin n, A j q • cliffL q) = -(∑ p : Fin n, A p j • cliffL p) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun p _ ↦ by rw [hA j p, neg_smul]
  rw [hflip]
  module

/-- Lie bracket of `soAction` endomorphisms: `[soAction A, soAction B] = soAction [A, B]`. -/
theorem soAction_bracket {n : ℕ} (A B : Fin n → Fin n → ℝ) :
    soAction A * soAction B - soAction B * soAction A =
      soAction (fun p q ↦ ∑ m : Fin n, (A p m * B m q - B p m * A m q)) := by
  have hcomm : ∀ p r s q : Fin n,
      (extWedge p * extContract r) * (extWedge s * extContract q) -
        (extWedge s * extContract q) * (extWedge p * extContract r) =
      (if r = s then (1 : ℝ) else 0) • (extWedge p * extContract q) -
        (if p = q then (1 : ℝ) else 0) • (extWedge s * extContract r) := by
    intro p r s q
    have h1 : extContract r * extWedge s =
        (if s = r then (1 : ℝ) else 0) • 1 - extWedge s * extContract r :=
      eq_sub_of_add_eq' (extWedge_extContract_anticomm s r)
    have h2 : extContract q * extWedge p =
        (if p = q then (1 : ℝ) else 0) • 1 - extWedge p * extContract q :=
      eq_sub_of_add_eq' (extWedge_extContract_anticomm p q)
    have hW : extWedge s * extWedge p = -(extWedge p * extWedge s) :=
      eq_neg_of_add_eq_zero_right (extWedge_anticomm p s)
    have hC : extContract q * extContract r = -(extContract r * extContract q) :=
      eq_neg_of_add_eq_zero_right (extContract_anticomm r q)
    have hA1 : (extWedge p * extContract r) * (extWedge s * extContract q) =
        (if s = r then (1 : ℝ) else 0) • (extWedge p * extContract q) -
          extWedge p * extWedge s * extContract r * extContract q := by
      calc (extWedge p * extContract r) * (extWedge s * extContract q)
          = extWedge p * (extContract r * extWedge s) * extContract q := by simp only [mul_assoc]
        _ = extWedge p * ((if s = r then (1 : ℝ) else 0) • 1 - extWedge s * extContract r) *
              extContract q := by rw [h1]
        _ = (if s = r then (1 : ℝ) else 0) • (extWedge p * extContract q) -
              extWedge p * extWedge s * extContract r * extContract q := by
              simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
    have hA2 : (extWedge s * extContract q) * (extWedge p * extContract r) =
        (if p = q then (1 : ℝ) else 0) • (extWedge s * extContract r) -
          extWedge p * extWedge s * extContract r * extContract q := by
      calc (extWedge s * extContract q) * (extWedge p * extContract r)
          = extWedge s * (extContract q * extWedge p) * extContract r := by simp only [mul_assoc]
        _ = extWedge s * ((if p = q then (1 : ℝ) else 0) • 1 - extWedge p * extContract q) *
              extContract r := by rw [h2]
        _ = (if p = q then (1 : ℝ) else 0) • (extWedge s * extContract r) -
              (extWedge s * extWedge p) * (extContract q * extContract r) := by
              simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
        _ = (if p = q then (1 : ℝ) else 0) • (extWedge s * extContract r) -
              extWedge p * extWedge s * extContract r * extContract q := by
              rw [hW, hC, neg_mul_neg]; simp only [mul_assoc]
    rw [hA1, hA2]
    by_cases hsr : s = r
    · subst hsr; simp only [↓reduceIte]; abel
    · have hrs : r ≠ s := Ne.symm hsr
      simp only [hsr, hrs, ↓reduceIte]; abel
  have hexpand : soAction A * soAction B - soAction B * soAction A =
      ∑ p : Fin n, ∑ r : Fin n, ∑ s : Fin n, ∑ q : Fin n,
        (A p r * B s q) • ((extWedge p * extContract r) * (extWedge s * extContract q) -
          (extWedge s * extContract q) * (extWedge p * extContract r)) := by
    have hAB : soAction A * soAction B =
        ∑ p : Fin n, ∑ r : Fin n, ∑ s : Fin n, ∑ q : Fin n,
          (A p r * B s q) • ((extWedge p * extContract r) * (extWedge s * extContract q)) := by
      simp only [soAction, sum_mul, smul_mul_assoc]
      simp_rw [mul_sum, mul_smul_comm, smul_sum, smul_smul]
    have hBA : soAction B * soAction A =
        ∑ p : Fin n, ∑ r : Fin n, ∑ s : Fin n, ∑ q : Fin n,
          (A p r * B s q) • ((extWedge s * extContract q) * (extWedge p * extContract r)) := by
      calc soAction B * soAction A
          = ∑ s, ∑ q, ∑ p, ∑ r,
              (B s q * A p r) • ((extWedge s * extContract q) * (extWedge p * extContract r)) := by
              simp only [soAction, sum_mul, smul_mul_assoc]
              simp_rw [mul_sum, mul_smul_comm, smul_sum, smul_smul]
        _ = ∑ s, ∑ p, ∑ q, ∑ r,
              (B s q * A p r) • ((extWedge s * extContract q) * (extWedge p * extContract r)) :=
              sum_congr rfl fun _ _ ↦ sum_comm
        _ = ∑ p, ∑ s, ∑ q, ∑ r,
              (B s q * A p r) • ((extWedge s * extContract q) * (extWedge p * extContract r)) :=
              sum_comm
        _ = ∑ p, ∑ s, ∑ r, ∑ q,
              (B s q * A p r) • ((extWedge s * extContract q) * (extWedge p * extContract r)) :=
              sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_comm
        _ = ∑ p, ∑ r, ∑ s, ∑ q,
              (B s q * A p r) • ((extWedge s * extContract q) * (extWedge p * extContract r)) :=
              sum_congr rfl fun _ _ ↦ sum_comm
        _ = _ := sum_congr rfl fun p _ ↦ sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦
              sum_congr rfl fun q _ ↦ by rw [mul_comm (B s q)]
    rw [hAB, hBA]
    simp_rw [smul_sub, sum_sub_distrib]
  rw [hexpand]
  simp_rw [hcomm, smul_sub, smul_smul, sum_sub_distrib]
  have hfirst : (∑ p : Fin n, ∑ r : Fin n, ∑ s : Fin n, ∑ q : Fin n,
      (A p r * B s q * if r = s then (1 : ℝ) else 0) • (extWedge p * extContract q)) =
      ∑ p : Fin n, ∑ q : Fin n, (∑ m : Fin n, A p m * B m q) • (extWedge p * extContract q) := by
    refine sum_congr rfl fun p _ ↦ ?_
    calc ∑ r, ∑ s, ∑ q, (A p r * B s q * if r = s then (1 : ℝ) else 0) •
            (extWedge p * extContract q)
        = ∑ r, ∑ q, (A p r * B r q) • (extWedge p * extContract q) :=
            sum_congr rfl fun r _ ↦ by
              rw [sum_eq_single r]
              · exact sum_congr rfl fun q _ ↦ by simp
              · intro s _ hs; exact sum_eq_zero fun q _ ↦ by simp [Ne.symm hs]
              · intro h; exact False.elim (h (mem_univ r))
      _ = ∑ q, ∑ r, (A p r * B r q) • (extWedge p * extContract q) := sum_comm
      _ = _ := sum_congr rfl fun q _ ↦ by rw [← sum_smul]
  have hsecond : (∑ p : Fin n, ∑ r : Fin n, ∑ s : Fin n, ∑ q : Fin n,
      (A p r * B s q * if p = q then (1 : ℝ) else 0) • (extWedge s * extContract r)) =
      ∑ s : Fin n, ∑ r : Fin n, (∑ m : Fin n, B s m * A m r) • (extWedge s * extContract r) := by
    calc ∑ p, ∑ r, ∑ s, ∑ q, (A p r * B s q * if p = q then (1 : ℝ) else 0) •
            (extWedge s * extContract r)
        = ∑ p, ∑ r, ∑ s, (A p r * B s p) • (extWedge s * extContract r) :=
            sum_congr rfl fun p _ ↦ sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ by
              rw [sum_eq_single p]
              · simp
              · intro q _ hq; simp [Ne.symm hq]
              · intro h; exact False.elim (h (mem_univ p))
      _ = ∑ p, ∑ s, ∑ r, (A p r * B s p) • (extWedge s * extContract r) :=
            sum_congr rfl fun _ _ ↦ sum_comm
      _ = ∑ s, ∑ p, ∑ r, (A p r * B s p) • (extWedge s * extContract r) := sum_comm
      _ = ∑ s, ∑ r, ∑ p, (B s p * A p r) • (extWedge s * extContract r) :=
            sum_congr rfl fun s _ ↦ by
              rw [sum_comm]
              exact sum_congr rfl fun r _ ↦ sum_congr rfl fun p _ ↦ by rw [mul_comm]
      _ = _ := sum_congr rfl fun s _ ↦ sum_congr rfl fun r _ ↦ by rw [← sum_smul]
  rw [hfirst, hsecond, soAction_def]
  simp only [sum_sub_distrib, sub_smul]

/-- Purely algebraic degree preservation of the Weitzenböck curvature endomorphism: for any
algebraic curvature tensor `R`, `(1/2) ∑_{i, j} c_i c_j soAction(R_{ij})` preserves form degree. -/
theorem curvClifford_preserves_degree {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hskew1 : ∀ i j p q, R i j p q = -R j i p q)
    (hskew2 : ∀ i j p q, R i j p q = -R i j q p)
    (hpair : ∀ i j p q, R i j p q = R p q i j)
    (hbianchi : ∀ i j p q, R i j p q + R j p i q + R p i j q = 0)
    (S T : Finset (Fin n)) (hcard : S.card ≠ T.card) :
    ⟪extBasis T,
      (((1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, R i j i j) • (1 : Module.End ℝ (ExteriorSpace n)) +
        (1 / 8 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          R i j p q • (cliffL i * cliffL j * cliffR p * cliffR q)) (extBasis S)⟫_ℝ = 0 := by
  have heq :
      ((1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, R i j i j) • (1 : Module.End ℝ (ExteriorSpace n)) +
        (1 / 8 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          R i j p q • (cliffL i * cliffL j * cliffR p * cliffR q) =
      (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n,
        (cliffL i * cliffL j) * soAction (fun p q ↦ R i j p q) := by
    rw [← lichnerowicz_quartic_eq_scalar R hskew1 hpair hbianchi]
    have hso : ∀ i j : Fin n,
        (cliffL i * cliffL j) * soAction (fun p q ↦ R i j p q) =
        (1 / 4 : ℝ) • ∑ p : Fin n, ∑ q : Fin n,
          R i j p q • (cliffL i * cliffL j * cliffR p * cliffR q -
            cliffL i * cliffL j * cliffL p * cliffL q) := by
      intro i j
      rw [soAction_def, soAction_eq_clifford _ (hskew2 i j), mul_smul_comm]
      congr 1
      simp_rw [mul_sum, mul_smul_comm, mul_sub, mul_assoc]
    simp_rw [hso, ← smul_sum, smul_smul, smul_sub, sum_sub_distrib]
    module
  rw [heq]
  have hW3 : ∀ q : Fin n,
      (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n,
        R i j p q • (extWedge i * extWedge j * extWedge p)) = 0 := by
    intro q
    have hperm : ∀ F : Fin n → Fin n → Fin n → ℝ,
        (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n,
          F i j p • (extWedge i * extWedge j * extWedge p)) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n,
          F j p i • (extWedge i * extWedge j * extWedge p) := by
      intro F
      conv_lhs => arg 2; ext i; rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun p _ ↦ ?_
      congr 1
      have h1 : extWedge j * extWedge i = -(extWedge i * extWedge j) :=
        eq_neg_of_add_eq_zero_right (extWedge_anticomm i j)
      have h2 : extWedge p * extWedge i = -(extWedge i * extWedge p) :=
        eq_neg_of_add_eq_zero_right (extWedge_anticomm i p)
      rw [mul_assoc, h2, mul_neg, ← mul_assoc, h1, neg_mul, neg_neg]
    have h3 : (3 : ℝ) • (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n,
        R i j p q • (extWedge i * extWedge j * extWedge p)) = 0 := by
      have hthree : ∀ x : Module.End ℝ (ExteriorSpace n), (3 : ℝ) • x = x + x + x :=
        fun x ↦ by module
      rw [hthree]
      conv_lhs => arg 1; arg 2; rw [hperm (fun i j p ↦ R i j p q)]
      conv_lhs => arg 2; rw [hperm (fun i j p ↦ R i j p q), hperm (fun i j p ↦ R j p i q)]
      simp_rw [← sum_add_distrib, ← add_smul, hbianchi, zero_smul, sum_const_zero]
    exact smul_right_injective _ (by norm_num : (3 : ℝ) ≠ 0) (by simpa using h3)
  have hC3 : ∀ p : Fin n,
      (∑ i : Fin n, ∑ j : Fin n, ∑ q : Fin n,
        R i j p q • (extContract i * extContract j * extContract q)) = 0 := by
    intro p
    have hbianchi' : ∀ i j q : Fin n, R i j p q + R j q p i + R q i p j = 0 := by
      intro i j q
      have h := hbianchi i j q p
      rw [hskew2 i j q p, hskew2 j q i p, hskew2 q i j p] at h
      linarith
    have hperm : ∀ F : Fin n → Fin n → Fin n → ℝ,
        (∑ i : Fin n, ∑ j : Fin n, ∑ q : Fin n,
          F i j q • (extContract i * extContract j * extContract q)) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ q : Fin n,
          F j q i • (extContract i * extContract j * extContract q) := by
      intro F
      conv_lhs => arg 2; ext i; rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun q _ ↦ ?_
      congr 1
      have h1 : extContract j * extContract i = -(extContract i * extContract j) :=
        eq_neg_of_add_eq_zero_right (extContract_anticomm i j)
      have h2 : extContract q * extContract i = -(extContract i * extContract q) :=
        eq_neg_of_add_eq_zero_right (extContract_anticomm i q)
      rw [mul_assoc, h2, mul_neg, ← mul_assoc, h1, neg_mul, neg_neg]
    have h3 : (3 : ℝ) • (∑ i : Fin n, ∑ j : Fin n, ∑ q : Fin n,
        R i j p q • (extContract i * extContract j * extContract q)) = 0 := by
      have hthree : ∀ x : Module.End ℝ (ExteriorSpace n), (3 : ℝ) • x = x + x + x :=
        fun x ↦ by module
      rw [hthree]
      conv_lhs => arg 1; arg 2; rw [hperm (fun i j q ↦ R i j p q)]
      conv_lhs => arg 2; rw [hperm (fun i j q ↦ R i j p q), hperm (fun i j q ↦ R j q p i)]
      simp_rw [← sum_add_distrib, ← add_smul, hbianchi', zero_smul, sum_const_zero]
    exact smul_right_injective _ (by norm_num : (3 : ℝ) ≠ 0) (by simpa using h3)
  have hWW : (∑ i : Fin n, ∑ j : Fin n,
      (extWedge i * extWedge j) * soAction (fun p q ↦ R i j p q)) = 0 := by
    simp_rw [soAction_def, mul_sum, mul_smul_comm]
    calc ∑ i, ∑ j, ∑ p, ∑ q, R i j p q • ((extWedge i * extWedge j) * (extWedge p * extContract q))
        = ∑ q, (∑ i, ∑ j, ∑ p, R i j p q • (extWedge i * extWedge j * extWedge p)) *
            extContract q := by
          simp_rw [sum_mul, smul_mul_assoc, mul_assoc]
          calc ∑ i, ∑ j, ∑ p, ∑ q, _ = ∑ i, ∑ j, ∑ q, ∑ p, _ :=
                sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_comm
            _ = ∑ i, ∑ q, ∑ j, ∑ p, _ := sum_congr rfl fun _ _ ↦ sum_comm
            _ = ∑ q, ∑ i, ∑ j, ∑ p, _ := sum_comm
      _ = 0 := sum_eq_zero fun q _ ↦ by rw [hW3 q, zero_mul]
  have hCC : (∑ i : Fin n, ∑ j : Fin n,
      (extContract i * extContract j) * soAction (fun p q ↦ R i j p q)) = 0 := by
    have hmove : ∀ i j p q : Fin n,
        extContract i * extContract j * (extWedge p * extContract q) =
        (if p = j then (1 : ℝ) else 0) • (extContract i * extContract q) -
          (if p = i then (1 : ℝ) else 0) • (extContract j * extContract q) +
          extWedge p * (extContract i * extContract j * extContract q) := by
      intro i j p q
      have h1 : extContract j * extWedge p =
          (if p = j then (1 : ℝ) else 0) • 1 - extWedge p * extContract j :=
        eq_sub_of_add_eq' (extWedge_extContract_anticomm p j)
      have h2 : extContract i * extWedge p =
          (if p = i then (1 : ℝ) else 0) • 1 - extWedge p * extContract i :=
        eq_sub_of_add_eq' (extWedge_extContract_anticomm p i)
      calc extContract i * extContract j * (extWedge p * extContract q)
          = extContract i * (extContract j * extWedge p) * extContract q := by simp only [mul_assoc]
        _ = (if p = j then (1 : ℝ) else 0) • (extContract i * extContract q) -
              (extContract i * extWedge p) * extContract j * extContract q := by
            rw [h1]; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
        _ = _ := by
            rw [h2]; simp only [sub_mul, smul_mul_assoc, one_mul, mul_assoc]; abel
    simp_rw [soAction_def, mul_sum, mul_smul_comm, hmove, smul_add, smul_sub, sum_add_distrib,
      sum_sub_distrib, smul_smul]
    have htail : (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        R i j p q • (extWedge p * (extContract i * extContract j * extContract q))) = 0 := by
      calc ∑ i, ∑ j, ∑ p, ∑ q, R i j p q •
            (extWedge p * (extContract i * extContract j * extContract q))
          = ∑ p, extWedge p * (∑ i, ∑ j, ∑ q,
              R i j p q • (extContract i * extContract j * extContract q)) := by
            simp_rw [mul_sum, mul_smul_comm]
            calc ∑ i, ∑ j, ∑ p, ∑ q, _ = ∑ i, ∑ p, ∑ j, ∑ q, _ :=
                  sum_congr rfl fun _ _ ↦ sum_comm
              _ = ∑ p, ∑ i, ∑ j, ∑ q, _ := sum_comm
        _ = 0 := sum_eq_zero fun p _ ↦ by rw [hC3 p, mul_zero]
    have hric1 : (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        (R i j p q * if p = j then (1 : ℝ) else 0) • (extContract i * extContract q)) = 0 := by
      have hsimp : (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          (R i j p q * if p = j then (1 : ℝ) else 0) • (extContract i * extContract q)) =
          ∑ i : Fin n, ∑ q : Fin n,
            (∑ j : Fin n, R i j j q) • (extContract i * extContract q) := by
        refine sum_congr rfl fun i _ ↦ ?_
        calc ∑ j, ∑ p, ∑ q, (R i j p q * if p = j then (1 : ℝ) else 0) •
                (extContract i * extContract q)
            = ∑ j, ∑ q, R i j j q • (extContract i * extContract q) :=
                sum_congr rfl fun j _ ↦ by
                  rw [sum_eq_single j]
                  · exact sum_congr rfl fun q _ ↦ by simp
                  · intro p _ hp; exact sum_eq_zero fun q _ ↦ by simp [hp]
                  · intro h; exact False.elim (h (mem_univ j))
          _ = ∑ q, ∑ j, R i j j q • (extContract i * extContract q) := sum_comm
          _ = _ := sum_congr rfl fun q _ ↦ by rw [← sum_smul]
      rw [hsimp]
      have hsymm : ∀ i q : Fin n, (∑ j : Fin n, R i j j q) = ∑ j : Fin n, R q j j i := by
        intro i q
        refine sum_congr rfl fun j _ ↦ ?_
        rw [hpair i j j q, hskew1 j q i j, hskew2 q j i j, neg_neg]
      have h2 : (2 : ℝ) • (∑ i : Fin n, ∑ q : Fin n,
          (∑ j : Fin n, R i j j q) • (extContract i * extContract q)) = 0 := by
        rw [two_smul]
        conv_lhs =>
          arg 2; rw [sum_comm]
          arg 2; ext i; arg 2; ext q
          rw [← hsymm i q, eq_neg_of_add_eq_zero_right (extContract_anticomm i q), smul_neg]
        simp_rw [← sum_add_distrib, add_neg_cancel, sum_const_zero]
      exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) (by simpa using h2)
    have hric2 : (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        (R i j p q * if p = i then (1 : ℝ) else 0) • (extContract j * extContract q)) = 0 := by
      have hneg : (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          (R i j p q * if p = i then (1 : ℝ) else 0) • (extContract j * extContract q)) =
          -(∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
            (R i j p q * if p = j then (1 : ℝ) else 0) • (extContract i * extContract q)) := by
        rw [sum_comm, ← sum_neg_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun p _ ↦ ?_
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun q _ ↦ ?_
        rw [hskew1 j i p q, neg_mul, neg_smul]
      rw [hneg, hric1, neg_zero]
    rw [htail, hric1, hric2, sub_zero, add_zero]
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, (cliffL i * cliffL j) * soAction (R i j)) =
      -(∑ i : Fin n, ∑ j : Fin n,
        (extWedge i * extContract j + extContract i * extWedge j) * soAction (R i j)) := by
    have hmul : ∀ i j : Fin n, cliffL i * cliffL j =
        extWedge i * extWedge j + extContract i * extContract j -
          (extWedge i * extContract j + extContract i * extWedge j) := fun i j ↦ by
      simp only [cliffL_eq_sub, sub_mul, mul_sub]; abel
    simp_rw [hmul, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib]
    rw [hWW, hCC, zero_add, zero_sub]
  rw [hsplit, smul_neg, LinearMap.neg_apply, LinearMap.smul_apply, inner_neg_right,
    real_inner_smul_right, neg_eq_zero, mul_eq_zero]
  right
  simp only [LinearMap.sum_apply, inner_sum]
  refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
  rw [mul_apply_eq_comp, LinearMap.add_apply, inner_add_right]
  have h0 : ∀ (A : Module.End ℝ (ExteriorSpace n)) (v : ExteriorSpace n),
      (∀ U : Finset (Fin n), U.card ≠ S.card → ⟪extBasis U, v⟫_ℝ = 0) →
      (∀ U : Finset (Fin n), U.card = S.card → ⟪extBasis T, A (extBasis U)⟫_ℝ = 0) →
      ⟪extBasis T, A v⟫_ℝ = 0 := by
    intro A v hv hA
    rw [exteriorSpace_eq_sum_extBasis v, map_sum, inner_sum]
    refine sum_eq_zero fun U _ ↦ ?_
    rw [map_smul, real_inner_smul_right, ← inner_extBasis_left]
    by_cases hU : U.card = S.card
    · rw [hA U hU, mul_zero]
    · rw [hv U hU, zero_mul]
  have hso_deg : ∀ U : Finset (Fin n), U.card ≠ S.card →
      ⟪extBasis U, soAction (R i j) (extBasis S)⟫_ℝ = 0 :=
    fun U hU ↦ soAction_preserves_degree (R i j) S U (Ne.symm hU)
  have hEC : ∀ U : Finset (Fin n), U.card = S.card →
      ⟪extBasis T, (extWedge i * extContract j) (extBasis U)⟫_ℝ = 0 := by
    intro U hU
    rw [mul_apply_eq_comp, extContract_extBasis]
    split_ifs with hj
    · rw [map_smul, extWedge_extBasis]
      split_ifs with hi
      · simp
      · rw [smul_smul, real_inner_smul_right, inner_extBasis]
        have hne : T ≠ insert i (U.erase j) := fun h ↦ hcard <| by
          rw [← hU, h, card_insert_of_notMem hi, card_erase_of_mem hj]
          exact (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨j, hj⟩)).symm
        simp [hne]
    · simp
  have hCE : ∀ U : Finset (Fin n), U.card = S.card →
      ⟪extBasis T, (extContract i * extWedge j) (extBasis U)⟫_ℝ = 0 := by
    intro U hU
    rw [mul_apply_eq_comp, extWedge_extBasis]
    split_ifs with hj
    · simp
    · rw [map_smul, extContract_extBasis]
      split_ifs with hi
      · rw [smul_smul, real_inner_smul_right, inner_extBasis]
        have hne : T ≠ (insert j U).erase i := fun h ↦ hcard <| by
          rw [← hU, h, card_erase_of_mem hi, card_insert_of_notMem hj]; omega
        simp [hne]
      · simp
  rw [h0 _ _ hso_deg hEC, h0 _ _ hso_deg hCE, add_zero]

/-! ### 4. Pairing `extWedge` with `formToExt` -/

/-- Pairing `extWedge q (extBasis T)` with `formToExt e (r + 1) α` evaluates `α` on `e q`
prepended to the sorted `e`-tuple for `T`. -/
theorem inner_extWedge_formToExt {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {n r : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ V) (α : V [⋀^Fin (r + 1)]→L[ℝ] ℝ)
    (T : Finset (Fin n)) (hT : T.card = r) (q : Fin n) :
    ⟪extWedge q (extBasis T), formToExt e (r + 1) α⟫_ℝ =
      α (Matrix.vecCons (e q) (e ∘ Set.powersetCard.ofFinEmbEquiv.symm ⟨T, hT⟩)) := by
  let u := Set.powersetCard.ofFinEmbEquiv.symm ⟨T, hT⟩
  have hu_mem : ∀ a : Fin r, u a ∈ T := fun a ↦
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨T, hT⟩ (u a)).mp (Set.mem_range_self a)
  rw [extWedge_extBasis]
  by_cases hq : q ∈ T
  · simp only [hq, not_true_eq_false, ↓reduceIte, inner_zero_left]
    obtain ⟨a, ha⟩ : ∃ a : Fin r, u a = q :=
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨T, hT⟩ q).mpr hq
    symm
    refine α.map_eq_zero_of_eq _ ?_ (Fin.succ_ne_zero a).symm
    change e q = e (u a)
    rw [ha]
  · simp only [hq, not_false_eq_true, ↓reduceIte, real_inner_smul_left, inner_extBasis_left]
    have hcard : (insert q T).card = r + 1 := by rw [card_insert_of_notMem hq, hT]
    rw [formToExt_apply_coord]
    simp only [hcard, ↓reduceDIte]
    let w := Set.powersetCard.ofFinEmbEquiv.symm ⟨insert q T, hcard⟩
    let pos : ℕ := (T.filter (· < q)).card
    have hpos_le : pos ≤ r := by
      have : (T.filter (· < q)).card ≤ T.card := card_le_card (filter_subset _ _)
      omega
    let k0 : Fin (r + 1) := ⟨pos, by omega⟩
    let σ : Equiv.Perm (Fin (r + 1)) := Fin.cycleRange k0
    let g : Fin (r + 1) → Fin n := k0.insertNth q u
    have hu_lt : ∀ a : Fin r, a.val < pos → u a < q := by
      intro a ha
      by_contra hge; push Not at hge
      have hsub : T.filter (· < q) ⊆ Finset.image u (Finset.univ.filter (· < a)) := by
        intro x hx
        obtain ⟨hxT, hxq⟩ := mem_filter.mp hx
        obtain ⟨b, rfl⟩ : ∃ b, u b = x :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨T, hT⟩ x).mpr hxT
        refine mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
        exact u.lt_iff_lt.mp (lt_of_lt_of_le hxq hge)
      have hcard_le := card_le_card hsub
      have hcard_im : (Finset.image u (Finset.univ.filter (· < a))).card = a.val := by
        rw [card_image_of_injective _ u.injective]
        trans (Finset.range a.val).card
        · refine card_bij (fun b _ ↦ b.val)
            (fun b hb ↦ mem_range.mpr (mem_filter.mp hb).2)
            (fun b₁ _ b₂ _ h ↦ Fin.ext h)
            (fun m hm ↦ ⟨⟨m, lt_trans (mem_range.mp hm) a.2⟩,
              mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr (mem_range.mp hm)⟩, rfl⟩)
        · exact card_range a.val
      omega
    have hu_gt : ∀ a : Fin r, pos ≤ a.val → q < u a := by
      intro a ha
      by_contra hle; push Not at hle
      have hne : u a ≠ q := fun h ↦ hq (h ▸ hu_mem a)
      have hltq : u a < q := lt_of_le_of_ne hle hne
      have hsub : Finset.image u (Finset.univ.filter (· ≤ a)) ⊆ T.filter (· < q) := by
        intro x hx
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
        exact mem_filter.mpr ⟨hu_mem b, lt_of_le_of_lt (u.monotone (mem_filter.mp hb).2) hltq⟩
      have hcard_le := card_le_card hsub
      have hcard_im : (Finset.image u (Finset.univ.filter (· ≤ a))).card = a.val + 1 := by
        rw [card_image_of_injective _ u.injective]
        trans (Finset.range (a.val + 1)).card
        · refine card_bij (fun b _ ↦ b.val)
            (fun b hb ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hb).2))
            (fun b₁ _ b₂ _ h ↦ Fin.ext h)
            (fun m hm ↦ ⟨⟨m, by have := mem_range.mp hm; omega⟩,
              mem_filter.mpr ⟨mem_univ _, Fin.le_def.mpr (Nat.le_of_lt_succ (mem_range.mp hm))⟩,
              rfl⟩)
        · exact card_range (a.val + 1)
      omega
    have hg_mono : StrictMono g := by
      intro i j hij
      by_cases hi : i = k0
      · subst hi
        have hj : j ≠ k0 := ne_of_gt hij
        obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hj
        simp only [g, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        have hposb : pos ≤ b.val := by
          by_contra hlt; push Not at hlt
          have hlt' : b.castSucc < k0 := Fin.lt_def.mpr hlt
          rw [Fin.succAbove_of_castSucc_lt k0 b hlt'] at hij
          exact lt_asymm hij hlt'
        exact hu_gt b hposb
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hi
        by_cases hj : j = k0
        · subst hj
          simp only [g, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          have hapos : a.val < pos := by
            by_contra hge; push Not at hge
            have hle' : k0 ≤ a.castSucc := Fin.le_def.mpr hge
            rw [Fin.succAbove_of_le_castSucc k0 a hle'] at hij
            have : a.val + 1 < pos := hij
            omega
          exact hu_lt a hapos
        · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hj
          simp only [g, Fin.insertNth_apply_succAbove]
          exact u.strictMono (k0.succAbove_lt_succAbove_iff.mp hij)
    have hrange_g : Set.range g = Set.range w := by
      ext x
      rw [show (x ∈ Set.range w ↔ x ∈ insert q T) from
        Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨insert q T, hcard⟩ x]
      simp only [Set.mem_range, mem_insert]
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hx ↦ ?_⟩
      · by_cases hik : i = k0
        · subst hik
          exact Or.inl (by simpa [g] using hi.symm)
        · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hik
          have hua : u a = x := by simpa [g] using hi
          exact Or.inr (hua ▸ hu_mem a)
      · rcases hx with hxq | hxT
        · exact ⟨k0, by simpa [g] using hxq.symm⟩
        · obtain ⟨a, rfl⟩ : ∃ a, u a = x :=
            (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨T, hT⟩ x).mpr hxT
          exact ⟨k0.succAbove a, by simp [g]⟩
    have hgw : g = w := by
      by_contra hne
      let D : Finset (Fin (r + 1)) := Finset.univ.filter fun i ↦ g i ≠ w i
      have hne_pt : D.Nonempty := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      let i := D.min' hne_pt
      have hi_ne : g i ≠ w i := (mem_filter.mp (D.min'_mem hne_pt)).2
      have hlt_eq : ∀ j : Fin (r + 1), j < i → g j = w j := by
        intro j hj
        by_contra hgj
        exact not_le_of_gt hj (D.min'_le j (mem_filter.mpr ⟨mem_univ _, hgj⟩))
      obtain ⟨k, hk⟩ : ∃ k, w k = g i := by
        have : g i ∈ Set.range w := hrange_g ▸ Set.mem_range_self i
        exact this
      have hik : i ≤ k := by
        by_contra hki; push Not at hki
        exact (ne_of_lt hki).symm (hg_mono.injective (hk.symm.trans (hlt_eq k hki).symm))
      obtain ⟨m, hm⟩ : ∃ m, g m = w i := by
        have : w i ∈ Set.range g := hrange_g.symm ▸ Set.mem_range_self i
        exact this
      have him : i ≤ m := by
        by_contra hmi; push Not at hmi
        exact (ne_of_lt hmi).symm (w.injective (hm.symm.trans (hlt_eq m hmi)))
      exact hi_ne (le_antisymm (hm ▸ hg_mono.monotone him) (hk ▸ w.monotone hik))
    have hfun : e ∘ w = (Matrix.vecCons (e q) (e ∘ u)) ∘ σ := by
      rw [← hgw]
      ext i
      change e (g i) = (Fin.cons (e q) (e ∘ u) ∘ k0.cycleRange) i
      rw [Fin.cons_comp_cycleRange]
      by_cases hik : i = k0
      · subst hik; simp [g]
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hik
        simp [g]
    have hperm := α.map_perm (Matrix.vecCons (e q) (e ∘ u)) σ
    rw [hfun]
    have hsign : (Equiv.Perm.sign σ : ℝ) = koszulSign T q := by
      simp only [σ, Fin.sign_cycleRange, koszulSign_def, k0, pos]
      norm_cast
    have hperm' : α (Matrix.vecCons (e q) (e ∘ u) ∘ σ) =
        (Equiv.Perm.sign σ : ℝ) * α (Matrix.vecCons (e q) (e ∘ u)) := by
      simpa [Units.smul_def, zsmul_eq_mul] using hperm
    rw [hperm', hsign, ← mul_assoc, koszulSign_sq, one_mul]

end TauCeti

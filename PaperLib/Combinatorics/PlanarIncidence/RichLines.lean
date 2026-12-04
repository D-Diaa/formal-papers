module

public import PaperLib.Combinatorics.PlanarIncidence.SzemerediTrotter
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Spanned Lines, Point Pencils, and Rich Lines in the Euclidean Plane

Develops pair-spanned affine lines, point pencils, and $t$-rich lines for finite point sets in
`EuclideanSpace ℝ (Fin 2)` under standard Lean axioms, deduces the Szemerédi–Trotter upper bound
$O(|S|^2 / t^3 + |S| / t)$ on the number of $t$-rich lines for $t \ge 2$ from
`AffineSubspace.pointLineIncidences_le_szemerediTrotter`, establishes equivalences between line
incidences and collinear subset bounds together with a division-guarded slope bijection for
non-vertical pencils, and provides concrete triangle non-vacuity and singleton $t \ge 2$ sharpness
witnesses.

## Main declarations

- **Spanned pair lines, point pencils, and $t$-rich lines**: `AffineSubspace.planarPairLines`,
  `AffineSubspace.planarPencilLines`, `AffineSubspace.planarRichPairLines`, together with their
  definitional, empty/singleton, membership, direction-dimension, monotonicity, and `Set.ncard`
  theorems (`AffineSubspace.planarPairLines_def`, `AffineSubspace.mem_planarPairLines_iff`,
  `AffineSubspace.two_le_pointLineIncidences_of_mem_planarPairLines`,
  `AffineSubspace.planarPencilLines_def`, `AffineSubspace.mem_planarPencilLines_iff`,
  `AffineSubspace.card_planarPencilLines_eq_ncard_image_of_notMem`,
  `AffineSubspace.planarRichPairLines_def`, `AffineSubspace.mem_planarRichPairLines_iff`,
  `AffineSubspace.mem_planarRichPairLines_iff_pointLineIncidences_of_two_le`,
  `AffineSubspace.mem_planarRichPairLines_iff_ncard_of_two_le`).
- **Szemerédi–Trotter $t$-rich lines bound**: `AffineSubspace.card_planarRichPairLines_le`.
- **Collinearity and incidence equivalences**:
  `AffineSubspace.ncard_coe_inter_eq_pointLineIncidences_singleton`,
  `AffineSubspace.forall_pointLineIncidences_singleton_le_iff_forall_collinear_le`.
- **Guarded non-vertical slopes**: `AffineSubspace.planarLine_eq_iff_slope_eq`,
  `AffineSubspace.card_slopes_eq_card_planarPencilLines_filter`,
  `AffineSubspace.card_planarPencilLines_le_card_slopes_add_one`.
- **Non-vacuity and sharpness witnesses**:
  `AffineSubspace.exists_planarRichPairLines_triangle_witness`,
  `AffineSubspace.infinite_innerEqLines_through_singleton`.
-/

public section

namespace AffineSubspace

open scoped RealInnerProductSpace

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Spanned Pair Lines, Point Pencils, and $t$-Rich Lines -/

section SpannedAndRichLines

private lemma finrank_direction_line_of_ne {p q : E2} (hpq : p ≠ q) :
    Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair]; exact finrank_span_singleton (vsub_ne_zero.mpr hpq)

/-- Distinct affine lines spanned by pairs of distinct points of `S ⊆ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarPairLines (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := by
  classical exact S.offDiag.image fun pq ↦ line[ℝ, pq.1, pq.2]

/-- Set-level definitional expansion of `AffineSubspace.planarPairLines`. -/
theorem planarPairLines_def (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    (planarPairLines S : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) =
      (fun pq ↦ line[ℝ, pq.1, pq.2]) ''
        (S.offDiag : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) := by
  classical unfold planarPairLines; exact Finset.coe_image

@[simp, grind =]
theorem mem_planarPairLines_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} :
    ℓ ∈ planarPairLines S ↔ ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ line[ℝ, p, q] = ℓ := by
  rw [← Finset.mem_coe, planarPairLines_def, Set.mem_image]
  exact ⟨fun ⟨⟨p, q⟩, hpq, h⟩ ↦
      let ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpq; ⟨p, hp, q, hq, hne, h⟩,
    fun ⟨p, hp, q, hq, hne, h⟩ ↦ ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hne⟩, h⟩⟩

@[simp, grind =]
theorem planarPairLines_empty :
    planarPairLines (∅ : Finset (EuclideanSpace ℝ (Fin 2))) = ∅ := by
  ext ℓ; simp

@[simp, grind =]
theorem planarPairLines_singleton (p : EuclideanSpace ℝ (Fin 2)) :
    planarPairLines ({p} : Finset (EuclideanSpace ℝ (Fin 2))) = ∅ := by
  ext ℓ; simp

/-- Every affine subspace in `planarPairLines S` has one-dimensional direction. -/
theorem finrank_direction_of_mem_planarPairLines {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hℓ : ℓ ∈ planarPairLines S) :
    Module.finrank ℝ ℓ.direction = 1 := by
  obtain ⟨p, _, q, _, hpq, rfl⟩ := mem_planarPairLines_iff.mp hℓ
  exact finrank_direction_line_of_ne hpq

/-- Every line in `planarPairLines S` has at least two incidences with `S`. -/
theorem two_le_pointLineIncidences_of_mem_planarPairLines
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hℓ : ℓ ∈ planarPairLines S) :
    2 ≤ pointLineIncidences S {ℓ} := by
  classical
  rw [pointLineIncidences_singleton_right]
  obtain ⟨p, hp, q, hq, hpq, hℓ_eq⟩ := mem_planarPairLines_iff.mp hℓ
  have hsub : ({p, q} : Finset E2) ⊆ S.filter (· ∈ ℓ) := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxq
    · exact Finset.mem_filter.mpr ⟨hp, hℓ_eq ▸ left_mem_affineSpan_pair ℝ x q⟩
    · rw [Finset.mem_singleton.mp hxq]
      exact Finset.mem_filter.mpr ⟨hq, hℓ_eq ▸ right_mem_affineSpan_pair ℝ p q⟩
  exact (Finset.card_pair hpq).symm.le.trans (Finset.card_le_card hsub)

/-- The pencil of affine lines through `p` spanned by points `q ∈ Q` distinct from `p`. -/
noncomputable def planarPencilLines (p : EuclideanSpace ℝ (Fin 2))
    (Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := by
  classical exact (Q.erase p).image fun q ↦ line[ℝ, p, q]

/-- Set-level definitional expansion of `AffineSubspace.planarPencilLines`. -/
theorem planarPencilLines_def (p : EuclideanSpace ℝ (Fin 2))
    (Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    (planarPencilLines p Q : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) =
      (fun q ↦ line[ℝ, p, q]) ''
        ((Q.erase p : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical unfold planarPencilLines; exact Finset.coe_image

/-- When `p ∉ Q`, the underlying set of `planarPencilLines p Q` is the image of `Q` under
`q ↦ line[ℝ, p, q]`. -/
theorem planarPencilLines_eq_image_of_notMem {p : EuclideanSpace ℝ (Fin 2)}
    {Q : Finset (EuclideanSpace ℝ (Fin 2))} (hp : p ∉ Q) :
    (planarPencilLines p Q : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) =
      (fun q ↦ line[ℝ, p, q]) '' (Q : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [planarPencilLines_def, Finset.erase_eq_of_notMem hp]

@[simp, grind =]
theorem mem_planarPencilLines_iff {p : EuclideanSpace ℝ (Fin 2)}
    {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} :
    ℓ ∈ planarPencilLines p Q ↔ ∃ q ∈ Q, q ≠ p ∧ line[ℝ, p, q] = ℓ := by
  rw [← Finset.mem_coe, planarPencilLines_def, Set.mem_image]
  exact ⟨fun ⟨q, hq, h⟩ ↦
      ⟨q, Finset.mem_of_mem_erase hq, Finset.ne_of_mem_erase hq, h⟩,
    fun ⟨q, hq, hne, h⟩ ↦ ⟨q, Finset.mem_erase.mpr ⟨hne, hq⟩, h⟩⟩

@[simp, grind =]
theorem planarPencilLines_empty (p : EuclideanSpace ℝ (Fin 2)) :
    planarPencilLines p ∅ = ∅ := by
  ext ℓ; simp

@[simp, grind =]
theorem planarPencilLines_singleton_self (p : EuclideanSpace ℝ (Fin 2)) :
    planarPencilLines p {p} = ∅ := by
  ext ℓ; simp

@[simp, grind =]
theorem planarPencilLines_erase_self (p : EuclideanSpace ℝ (Fin 2))
    (Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    planarPencilLines p (Q.erase p) = planarPencilLines p Q := by
  ext ℓ; simp only [mem_planarPencilLines_iff, Finset.mem_erase]
  exact ⟨fun ⟨q, ⟨_, hq⟩, hne, hℓ⟩ ↦ ⟨q, hq, hne, hℓ⟩,
    fun ⟨q, hq, hne, hℓ⟩ ↦ ⟨q, ⟨hne, hq⟩, hne, hℓ⟩⟩

/-- Membership in `planarPencilLines p Q` when `p ∉ Q`. -/
theorem mem_planarPencilLines_iff_of_notMem {p : EuclideanSpace ℝ (Fin 2)}
    {Q : Finset (EuclideanSpace ℝ (Fin 2))} (hp : p ∉ Q)
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} :
    ℓ ∈ planarPencilLines p Q ↔ ∃ q ∈ Q, line[ℝ, p, q] = ℓ := by
  rw [mem_planarPencilLines_iff]
  exact ⟨fun ⟨q, hq, _, hℓ⟩ ↦ ⟨q, hq, hℓ⟩, fun ⟨q, hq, hℓ⟩ ↦ ⟨q, hq, fun h ↦ hp (h ▸ hq), hℓ⟩⟩

/-- Every element of `planarPencilLines p Q` has one-dimensional direction. -/
theorem finrank_direction_of_mem_planarPencilLines {p : EuclideanSpace ℝ (Fin 2)}
    {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hℓ : ℓ ∈ planarPencilLines p Q) : Module.finrank ℝ ℓ.direction = 1 := by
  obtain ⟨q, _, hqp, rfl⟩ := mem_planarPencilLines_iff.mp hℓ
  exact finrank_direction_line_of_ne hqp.symm

/-- Monotonicity of `planarPencilLines p` in the target point set. -/
theorem planarPencilLines_mono (p : EuclideanSpace ℝ (Fin 2))
    {Q₁ Q₂ : Finset (EuclideanSpace ℝ (Fin 2))} (hQ : Q₁ ⊆ Q₂) :
    planarPencilLines p Q₁ ⊆ planarPencilLines p Q₂ := fun _ hℓ ↦ by
  obtain ⟨q, hq, hne, rfl⟩ := mem_planarPencilLines_iff.mp hℓ
  exact mem_planarPencilLines_iff.mpr ⟨q, hQ hq, hne, rfl⟩

/-- For `p ∈ S`, the pencil `planarPencilLines p S` is contained in `planarPairLines S`. -/
theorem planarPencilLines_subset_planarPairLines_of_mem {p : EuclideanSpace ℝ (Fin 2)}
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (hp : p ∈ S) :
    planarPencilLines p S ⊆ planarPairLines S := fun _ hℓ ↦ by
  obtain ⟨q, hq, hqp, rfl⟩ := mem_planarPencilLines_iff.mp hℓ
  exact mem_planarPairLines_iff.mpr ⟨p, hp, q, hq, hqp.symm, rfl⟩

/-- When `p ∉ Q`, `(planarPencilLines p Q).card` equals `Set.ncard` of `(line[ℝ, p, ·]) '' Q`. -/
theorem card_planarPencilLines_eq_ncard_image_of_notMem {p : EuclideanSpace ℝ (Fin 2)}
    {Q : Finset (EuclideanSpace ℝ (Fin 2))} (hp : p ∉ Q) :
    (planarPencilLines p Q).card =
      ((fun q ↦ line[ℝ, p, q]) '' (Q : Set (EuclideanSpace ℝ (Fin 2)))).ncard := by
  rw [← Set.ncard_coe_finset, planarPencilLines_eq_image_of_notMem hp]

/-- The finite set of $t$-rich spanned lines of `S ⊆ EuclideanSpace ℝ (Fin 2)`, consisting of
all `ℓ ∈ planarPairLines S` with `t ≤ pointLineIncidences S {ℓ}`. -/
noncomputable def planarRichPairLines (S : Finset (EuclideanSpace ℝ (Fin 2))) (t : ℕ) :
    Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
  (planarPairLines S).filter fun ℓ ↦ t ≤ pointLineIncidences S {ℓ}

/-- Definitional expansion of `AffineSubspace.planarRichPairLines`. -/
theorem planarRichPairLines_def (S : Finset (EuclideanSpace ℝ (Fin 2))) (t : ℕ) :
    planarRichPairLines S t =
      (planarPairLines S).filter fun ℓ ↦ t ≤ pointLineIncidences S {ℓ} := by rfl

@[simp, grind =]
theorem mem_planarRichPairLines_iff {S : Finset (EuclideanSpace ℝ (Fin 2))} {t : ℕ}
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} :
    ℓ ∈ planarRichPairLines S t ↔
      ℓ ∈ planarPairLines S ∧ t ≤ pointLineIncidences S {ℓ} := by
  rw [planarRichPairLines_def]; exact Finset.mem_filter

@[simp, grind =]
theorem planarRichPairLines_empty (t : ℕ) :
    planarRichPairLines (∅ : Finset (EuclideanSpace ℝ (Fin 2))) t = ∅ := by
  ext ℓ; simp

@[simp, grind =]
theorem planarRichPairLines_singleton (p : EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    planarRichPairLines ({p} : Finset (EuclideanSpace ℝ (Fin 2))) t = ∅ := by
  ext ℓ; simp

/-- Every line in `planarRichPairLines S t` has one-dimensional direction. -/
theorem finrank_direction_of_mem_planarRichPairLines {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {t : ℕ} {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hℓ : ℓ ∈ planarRichPairLines S t) :
    Module.finrank ℝ ℓ.direction = 1 :=
  finrank_direction_of_mem_planarPairLines (mem_planarRichPairLines_iff.mp hℓ).1

/-- Antitonicity of `planarRichPairLines S t` in the richness threshold `t`. -/
theorem planarRichPairLines_antitone (S : Finset (EuclideanSpace ℝ (Fin 2))) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) : planarRichPairLines S t₂ ⊆ planarRichPairLines S t₁ := fun _ hℓ ↦ by
  rw [mem_planarRichPairLines_iff] at hℓ ⊢; exact ⟨hℓ.1, ht.trans hℓ.2⟩

/-- For `2 ≤ t`, an affine subspace `ℓ` belongs to `planarRichPairLines S t` if and only if `ℓ`
has one-dimensional direction and `t ≤ pointLineIncidences S {ℓ}`. -/
theorem mem_planarRichPairLines_iff_pointLineIncidences_of_two_le
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {t : ℕ} (ht : 2 ≤ t)
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} :
    ℓ ∈ planarRichPairLines S t ↔
      Module.finrank ℝ ℓ.direction = 1 ∧ t ≤ pointLineIncidences S {ℓ} := by
  classical
  rw [mem_planarRichPairLines_iff]
  refine ⟨fun ⟨hsp, hinc⟩ ↦ ⟨finrank_direction_of_mem_planarPairLines hsp, hinc⟩,
    fun ⟨hfin, hinc⟩ ↦ ⟨?_, hinc⟩⟩
  rw [pointLineIncidences_singleton_right] at hinc
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.filter (· ∈ ℓ)).card)
  obtain ⟨hpS, hpℓ⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqS, hqℓ⟩ := Finset.mem_filter.mp hq
  exact mem_planarPairLines_iff.mpr ⟨p, hpS, q, hqS, hpq, eq_of_mem_of_finrank_direction_eq_one
    (finrank_direction_line_of_ne hpq) hfin hpq (left_mem_affineSpan_pair ℝ p q)
    (right_mem_affineSpan_pair ℝ p q) hpℓ hqℓ⟩

end SpannedAndRichLines

/-! ### 2. Szemerédi–Trotter Upper Bound on $t$-Rich Lines -/

section RichLinesBound

/-- **Szemerédi–Trotter $t$-rich lines bound**: for any finite set of points
`S ⊆ EuclideanSpace ℝ (Fin 2)` and any integer threshold `2 ≤ t`,
$$|\mathcal{L}_{\ge t}(S)| \le \frac{4096\, |S|^2}{t^3} + \frac{16\, |S|}{t}.$$ -/
theorem card_planarRichPairLines_le (S : Finset (EuclideanSpace ℝ (Fin 2))) {t : ℕ}
    (ht : 2 ≤ t) :
    ((planarRichPairLines S t).card : ℝ) ≤
      4096 * (S.card : ℝ) ^ 2 / (t : ℝ) ^ 3 + 16 * (S.card : ℝ) / (t : ℝ) := by
  classical
  set L := planarRichPairLines S t
  have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  by_cases hL0 : L.card = 0
  · rw [hL0, Nat.cast_zero]; positivity
  · have hL_pos : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL0)
    have hst := pointLineIncidences_le_szemerediTrotter S L
      fun _ hℓ ↦ finrank_direction_of_mem_planarRichPairLines hℓ
    have hlow_nat : L.card * t ≤ pointLineIncidences S L := by
      rw [pointLineIncidences_eq_sum_lines, ← smul_eq_mul]
      exact Finset.card_nsmul_le_sum L _ t fun ℓ hℓ ↦
        pointLineIncidences_singleton_right S ℓ ▸ (mem_planarRichPairLines_iff.mp hℓ).2
    have hlow : (t : ℝ) * (L.card : ℝ) ≤ (pointLineIncidences S L : ℝ) := by
      rw [mul_comm]; exact_mod_cast hlow_nat
    have hmain : (t : ℝ) * (L.card : ℝ) ≤
        8 * (S.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) + 8 * (S.card : ℝ) := by
      linarith [mul_le_mul_of_nonneg_right (by linarith : (t : ℝ) / 2 ≤ (t : ℝ) - 1) hL_pos.le]
    by_cases hcase : (S.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) ≤ (S.card : ℝ)
    · linarith [(le_div_iff₀ ht_pos).mpr (by linarith : (L.card : ℝ) * t ≤ 16 * S.card),
        show 0 ≤ 4096 * (S.card : ℝ) ^ 2 / (t : ℝ) ^ 3 by positivity]
    · push Not at hcase
      have hcube : ((t : ℝ) * (L.card : ℝ)) ^ 3 ≤
          (16 * (S.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      have hS_pow : ((S.card : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (S.card : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      have hL_pow : ((L.card : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (L.card : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      have hcube_simp : ((t : ℝ) ^ 3 * (L.card : ℝ)) * (L.card : ℝ) ^ 2 ≤
          (4096 * (S.card : ℝ) ^ 2) * (L.card : ℝ) ^ 2 := by
        linarith [hcube, show ((t : ℝ) * (L.card : ℝ)) ^ 3 =
            ((t : ℝ) ^ 3 * (L.card : ℝ)) * (L.card : ℝ) ^ 2 by ring,
          show (16 * (S.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ)) ^ 3 =
            (4096 * (S.card : ℝ) ^ 2) * (L.card : ℝ) ^ 2 by
            rw [mul_pow, mul_pow, hS_pow, hL_pow]; ring]
      have hcancel := le_of_mul_le_mul_right hcube_simp (sq_pos_of_pos hL_pos)
      linarith [(le_div_iff₀ (pow_pos ht_pos 3)).mpr
        (by linarith : (L.card : ℝ) * (t : ℝ) ^ 3 ≤ 4096 * (S.card : ℝ) ^ 2),
        show 0 ≤ 16 * (S.card : ℝ) / (t : ℝ) by positivity]

end RichLinesBound

/-! ### 3. Collinearity and Line-Incidence Cardinality Equivalences -/

section CollinearEquiv

/-- The set-theoretic intersection cardinality `((S : Set E) ∩ (ℓ : Set E)).ncard` equals the
singleton-family incidence count `pointLineIncidences S {ℓ}`. -/
theorem ncard_coe_inter_eq_pointLineIncidences_singleton {k V E : Type*} [Ring k]
    [AddCommGroup V] [Module k V] [AddTorsor V E] (S : Finset E) (ℓ : AffineSubspace k E) :
    ((S : Set E) ∩ (ℓ : Set E)).ncard = pointLineIncidences S {ℓ} := by
  classical
  rw [pointLineIncidences_singleton_right, ← Set.ncard_coe_finset]
  congr 1; ext p; simp

/-- Set-cardinality (`Set.ncard`) characterization of `planarRichPairLines S t` for `2 ≤ t`. -/
theorem mem_planarRichPairLines_iff_ncard_of_two_le
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {t : ℕ} (ht : 2 ≤ t)
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} :
    ℓ ∈ planarRichPairLines S t ↔
      Module.finrank ℝ ℓ.direction = 1 ∧
        t ≤ ((S : Set (EuclideanSpace ℝ (Fin 2))) ∩
          (ℓ : Set (EuclideanSpace ℝ (Fin 2)))).ncard := by
  rw [mem_planarRichPairLines_iff_pointLineIncidences_of_two_le ht,
    ncard_coe_inter_eq_pointLineIncidences_singleton]

private lemma exists_line_mem_of_point (p : E2) :
    ∃ ℓ : AffineSubspace ℝ E2, Module.finrank ℝ ℓ.direction = 1 ∧ p ∈ ℓ := by
  let e₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun (congrArg WithLp.ofLp h) 0
  have hpq : p ≠ p + e₀ := fun h ↦ he₀ (by simpa using congrArg (fun x ↦ x - p) h.symm)
  exact ⟨line[ℝ, p, p + e₀], finrank_direction_line_of_ne hpq, left_mem_affineSpan_pair ℝ p _⟩

/-- Bounding `pointLineIncidences S {ℓ}` across all affine lines `ℓ` (`finrank = 1`) in
`EuclideanSpace ℝ (Fin 2)` is equivalent to bounding the cardinality of every collinear subset
`T ⊆ S`. -/
theorem forall_pointLineIncidences_singleton_le_iff_forall_collinear_le
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (M : ℝ) :
    (∀ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      Module.finrank ℝ ℓ.direction = 1 → (pointLineIncidences S {ℓ} : ℝ) ≤ M) ↔
    (∀ T ⊆ S, Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) → (T.card : ℝ) ≤ M) := by
  classical
  refine ⟨fun hline T hTS hcol ↦ ?_, fun hcol ℓ hℓ ↦ ?_⟩
  · obtain ⟨ℓ₀, hℓ₀, -⟩ := exists_line_mem_of_point 0
    rcases Nat.lt_trichotomy T.card 1 with h0 | h1 | h2
    · rw [show T.card = 0 by omega, Nat.cast_zero]; exact (Nat.cast_nonneg _).trans (hline ℓ₀ hℓ₀)
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
      obtain ⟨ℓ, hℓ_dim, hpℓ⟩ := exists_line_mem_of_point p
      have h1_le : 1 ≤ pointLineIncidences S {ℓ} := by
        rw [pointLineIncidences_singleton_right]
        exact Finset.card_pos.mpr
          ⟨p, Finset.mem_filter.mpr ⟨hTS (Finset.mem_singleton_self p), hpℓ⟩⟩
      simpa using le_trans (by exact_mod_cast h1_le) (hline ℓ hℓ_dim)
    · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h2
      have hle_nat : T.card ≤ pointLineIncidences S {line[ℝ, p, q]} := by
        rw [pointLineIncidences_singleton_right]
        exact Finset.card_le_card fun r hr ↦
          Finset.mem_filter.mpr ⟨hTS hr, hcol.mem_affineSpan_of_mem_of_ne hp hq hr hpq⟩
      exact le_trans (by exact_mod_cast hle_nat) (hline _ (finrank_direction_line_of_ne hpq))
  · let T := S.filter (· ∈ ℓ)
    have hvec_le : vectorSpan ℝ (T : Set E2) ≤ ℓ.direction := by
      rw [← direction_affineSpan]
      exact direction_le (affineSpan_le.mpr fun _ hx ↦ (Finset.mem_filter.mp hx).2)
    have : FiniteDimensional ℝ ℓ.direction := Module.finite_of_finrank_pos (by omega)
    rw [pointLineIncidences_singleton_right]
    exact hcol T (Finset.filter_subset _ _)
      (collinear_iff_finrank_le_one.mpr ((Submodule.finrank_mono hvec_le).trans hℓ.le))

end CollinearEquiv

/-! ### 4. Guarded Non-Vertical Slopes and Point Pencils -/

section GuardedSlopes

/-- Totalized-division guard for planar slopes: for `p 0 ≠ q₁ 0` and `p 0 ≠ q₂ 0`, the lines
`line[ℝ, p, q₁]` and `line[ℝ, p, q₂]` coincide iff their guarded slopes agree. -/
theorem planarLine_eq_iff_slope_eq {p q₁ q₂ : EuclideanSpace ℝ (Fin 2)}
    (hq₁ : p 0 ≠ q₁ 0) (hq₂ : p 0 ≠ q₂ 0) :
    line[ℝ, p, q₁] = line[ℝ, p, q₂] ↔
      (p 1 - q₁ 1) / (p 0 - q₁ 0) = (p 1 - q₂ 1) / (p 0 - q₂ 0) := by
  have hpq₁ : p ≠ q₁ := fun h ↦ hq₁ (congrArg (· 0) h)
  have hpq₂ : p ≠ q₂ := fun h ↦ hq₂ (congrArg (· 0) h)
  have hd₁ : p 0 - q₁ 0 ≠ 0 := sub_ne_zero.mpr hq₁
  have hd₂ : p 0 - q₂ 0 ≠ 0 := sub_ne_zero.mpr hq₂
  refine ⟨fun heq ↦ ?_, fun hslope ↦ ?_⟩
  · have hvsub : q₂ -ᵥ p ∈ vectorSpan ℝ ({p, q₁} : Set E2) := by
      rw [← direction_affineSpan]
      exact vsub_mem_direction (heq ▸ right_mem_affineSpan_pair ℝ p q₂)
        (left_mem_affineSpan_pair ℝ p q₁)
    rw [vectorSpan_pair, Submodule.mem_span_singleton] at hvsub
    obtain ⟨t, ht⟩ := hvsub
    have ht0 : t * (p 0 - q₁ 0) = q₂ 0 - p 0 := congrArg (· 0) ht
    have ht1 : t * (p 1 - q₁ 1) = q₂ 1 - p 1 := congrArg (· 1) ht
    have ht_ne : t ≠ 0 := fun h0 ↦
      hq₂ (sub_eq_zero.mp (by rw [h0, zero_mul] at ht0; exact ht0.symm)).symm
    rw [show p 1 - q₂ 1 = (-t) * (p 1 - q₁ 1) by linarith,
      show p 0 - q₂ 0 = (-t) * (p 0 - q₁ 0) by linarith,
      mul_div_mul_left _ _ (neg_ne_zero.mpr ht_ne)]
  · set t : ℝ := (p 0 - q₂ 0) / (p 0 - q₁ 0)
    have hvec : q₂ = t • (q₁ -ᵥ p) +ᵥ p := by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, t]
        linarith [div_mul_cancel₀ (p 0 - q₂ 0) hd₁]
      · simp only [Fin.mk_one, Fin.isValue, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, t]
        have hcross : (p 0 - q₂ 0) * (q₁ 1 - p 1) = (q₂ 1 - p 1) * (p 0 - q₁ 0) := by
          linarith [(div_eq_div_iff hd₁ hd₂).mp hslope]
        linarith [show (p 0 - q₂ 0) / (p 0 - q₁ 0) * (q₁ 1 - p 1) = q₂ 1 - p 1 by
          rw [div_mul_eq_mul_div, hcross, mul_div_cancel_right₀ _ hd₁]]
    have hq₂_mem : q₂ ∈ line[ℝ, p, q₁] := hvec ▸ AffineSubspace.smul_vsub_vadd_mem _ t
      (right_mem_affineSpan_pair ℝ p q₁) (left_mem_affineSpan_pair ℝ p q₁)
      (left_mem_affineSpan_pair ℝ p q₁)
    exact eq_of_mem_of_finrank_direction_eq_one (finrank_direction_line_of_ne hpq₁)
      (finrank_direction_line_of_ne hpq₂) hpq₂ (left_mem_affineSpan_pair ℝ p q₁) hq₂_mem
      (left_mem_affineSpan_pair ℝ p q₂) (right_mem_affineSpan_pair ℝ p q₂)

/-- Bijection between distinct guarded slopes from `p` to `Q` and `planarPencilLines p` on the
non-vertical subset `Q.filter (p 0 ≠ · 0)`. -/
theorem card_slopes_eq_card_planarPencilLines_filter (p : EuclideanSpace ℝ (Fin 2))
    (Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    ((Q.filter fun q ↦ p 0 ≠ q 0).image fun q ↦ (p 1 - q 1) / (p 0 - q 0)).card =
      (planarPencilLines p (Q.filter fun q ↦ p 0 ≠ q 0)).card := by
  classical
  set Qnv := Q.filter fun q ↦ p 0 ≠ q 0
  have hp_notMem : p ∉ Qnv := fun hp ↦ (Finset.mem_filter.mp hp).2 rfl
  let g : E2 → AffineSubspace ℝ E2 := fun q ↦ line[ℝ, p, q]
  have himg : planarPencilLines p Qnv = Qnv.image g := by
    ext ℓ; simp [mem_planarPencilLines_iff_of_notMem hp_notMem, g]
  rw [himg]
  let f : E2 → ℝ := fun q ↦ (p 1 - q 1) / (p 0 - q 0)
  have hiff : ∀ q₁ ∈ Qnv, ∀ q₂ ∈ Qnv, g q₁ = g q₂ ↔ f q₁ = f q₂ := fun _ h₁ _ h₂ ↦
    planarLine_eq_iff_slope_eq (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  refine Finset.card_bij (fun m hm ↦ g (Classical.choose (Finset.mem_image.mp hm)))
    (fun _ hm ↦ Finset.mem_image_of_mem g (Classical.choose_spec (Finset.mem_image.mp hm)).1)
    (fun _ hm₁ _ hm₂ heq ↦ ?_) (fun _ hℓ ↦ ?_)
  · obtain ⟨h₁, hm₁_eq⟩ := Classical.choose_spec (Finset.mem_image.mp hm₁)
    obtain ⟨h₂, hm₂_eq⟩ := Classical.choose_spec (Finset.mem_image.mp hm₂)
    rw [← hm₁_eq, ← hm₂_eq]; exact (hiff _ h₁ _ h₂).mp heq
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hℓ
    have hfq : f q ∈ Qnv.image f := Finset.mem_image_of_mem f hq
    obtain ⟨hq', heq⟩ := Classical.choose_spec (Finset.mem_image.mp hfq)
    exact ⟨f q, hfq, (hiff _ hq' _ hq).mpr heq⟩

/-- Removing points vertically aligned with `p` reduces `(planarPencilLines p Q).card` by at most
`1`, since all `q ≠ p` with `p 0 = q 0` span the unique vertical line `{x | x 0 = p 0}`. -/
theorem card_planarPencilLines_le_card_slopes_add_one (p : EuclideanSpace ℝ (Fin 2))
    (Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    (planarPencilLines p Q).card ≤
      ((Q.filter fun q ↦ p 0 ≠ q 0).image fun q ↦ (p 1 - q 1) / (p 0 - q 0)).card + 1 := by
  classical
  rw [card_slopes_eq_card_planarPencilLines_filter]
  let e₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun (congrArg WithLp.ofLp h) 0
  let ℓv := innerEqLine e₀ (p 0)
  have hℓv_dim : Module.finrank ℝ ℓv.direction = 1 := finrank_direction_innerEqLine he₀ (p 0)
  have hp_ℓv : p ∈ ℓv := by simp [ℓv, e₀, EuclideanSpace.inner_single_left]
  refine (Finset.card_le_card (t := insert ℓv (planarPencilLines p (Q.filter fun q ↦ p 0 ≠ q 0)))
    fun ℓ hℓ ↦ ?_).trans (Finset.card_insert_le _ _)
  obtain ⟨q, hq, hqp, rfl⟩ := mem_planarPencilLines_iff.mp hℓ
  by_cases hne0 : p 0 ≠ q 0
  · exact Finset.mem_insert_of_mem
      (mem_planarPencilLines_iff.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hne0⟩, hqp, rfl⟩)
  · push Not at hne0
    have hq_ℓv : q ∈ ℓv := by simp [ℓv, e₀, EuclideanSpace.inner_single_left, hne0]
    exact eq_of_mem_of_finrank_direction_eq_one (finrank_direction_line_of_ne hqp.symm) hℓv_dim
      hqp.symm (left_mem_affineSpan_pair ℝ p q) (right_mem_affineSpan_pair ℝ p q) hp_ℓv hq_ℓv ▸
      Finset.mem_insert_self _ _

end GuardedSlopes

/-! ### 5. Triangle Non-Vacuity and Singleton Sharpness Witnesses -/

section Witnesses

/-- **Triangle non-vacuity witness**: the non-collinear planar triangle
`S = {(0, 0), (1, 0), (0, 1)}` spans exactly three affine lines, all three are `2`-rich, and none
is `3`-rich (`(planarPairLines S).card = 3`, `(planarRichPairLines S 2).card = 3`, and
`(planarRichPairLines S 3).card = 0`). -/
theorem exists_planarRichPairLines_triangle_witness :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
      S = {0, EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)} ∧
      S.card = 3 ∧
      ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (planarPairLines S).card = 3 ∧
      (planarRichPairLines S 2).card = 3 ∧
      (planarRichPairLines S 3).card = 0 := by
  classical
  let p₀ : E2 := 0
  let p₁ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  let p₂ : E2 := EuclideanSpace.single 1 (1 : ℝ)
  have hp₀₁ : p₀ ≠ p₁ := fun h ↦ by simpa [p₀, p₁] using congrFun (congrArg WithLp.ofLp h) 0
  have hp₀₂ : p₀ ≠ p₂ := fun h ↦ by simpa [p₀, p₂] using congrFun (congrArg WithLp.ofLp h) 1
  have hp₁₂ : p₁ ≠ p₂ := fun h ↦ by simpa [p₁, p₂] using congrFun (congrArg WithLp.ofLp h) 0
  have hp₁₂_ne0 : p₁ + p₂ ≠ 0 := fun h ↦ by
    simpa [p₁, p₂] using congrFun (congrArg WithLp.ofLp h) 0
  let S : Finset E2 := {p₀, p₁, p₂}
  have hS_card : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hp₀₁, hp₀₂]),
      Finset.card_insert_of_notMem (by simp [hp₁₂]), Finset.card_singleton]
  let ℓ₀₁ := innerEqLine p₂ 0
  let ℓ₀₂ := innerEqLine p₁ 0
  let ℓ₁₂ := innerEqLine (p₁ + p₂) 1
  have hline₀₁ : line[ℝ, p₀, p₁] = ℓ₀₁ :=
    eq_of_mem_of_finrank_direction_eq_one (finrank_direction_line_of_ne hp₀₁)
      (finrank_direction_innerEqLine hp₀₂.symm 0) hp₀₁
      (left_mem_affineSpan_pair ℝ p₀ p₁) (right_mem_affineSpan_pair ℝ p₀ p₁)
      (by simp [ℓ₀₁, p₀, p₂]) (by simp [ℓ₀₁, p₁, p₂, EuclideanSpace.inner_single_left])
  have hline₀₂ : line[ℝ, p₀, p₂] = ℓ₀₂ :=
    eq_of_mem_of_finrank_direction_eq_one (finrank_direction_line_of_ne hp₀₂)
      (finrank_direction_innerEqLine hp₀₁.symm 0) hp₀₂
      (left_mem_affineSpan_pair ℝ p₀ p₂) (right_mem_affineSpan_pair ℝ p₀ p₂)
      (by simp [ℓ₀₂, p₀, p₁]) (by simp [ℓ₀₂, p₁, p₂, EuclideanSpace.inner_single_left])
  have hline₁₂ : line[ℝ, p₁, p₂] = ℓ₁₂ :=
    eq_of_mem_of_finrank_direction_eq_one (finrank_direction_line_of_ne hp₁₂)
      (finrank_direction_innerEqLine hp₁₂_ne0 1) hp₁₂
      (left_mem_affineSpan_pair ℝ p₁ p₂) (right_mem_affineSpan_pair ℝ p₁ p₂)
      (by simp [ℓ₁₂, p₁, p₂, inner_add_left, EuclideanSpace.inner_single_left])
      (by simp [ℓ₁₂, p₁, p₂, inner_add_left, EuclideanSpace.inner_single_left])
  have hp₂_not_₀₁ : p₂ ∉ ℓ₀₁ := by simp [ℓ₀₁, p₂]
  have hp₁_not_₀₂ : p₁ ∉ ℓ₀₂ := by simp [ℓ₀₂, p₁]
  have hp₀_not_₁₂ : p₀ ∉ ℓ₁₂ := by simp [ℓ₁₂, p₀]
  have hnot_col : ¬ Collinear ℝ (S : Set E2) := fun hcol ↦ hp₂_not_₀₁ <| hline₀₁ ▸
    hcol.mem_affineSpan_of_mem_of_ne (by simp [S]) (by simp [S]) (by simp [S]) hp₀₁
  have hpair_eq : planarPairLines S = {ℓ₀₁, ℓ₀₂, ℓ₁₂} := by
    ext ℓ; rw [mem_planarPairLines_iff]
    refine ⟨fun ⟨p, hp, q, hq, hpq, hℓ⟩ ↦ ?_, fun hℓ ↦ ?_⟩
    · subst hℓ
      rcases Finset.mem_insert.mp hp with rfl | hp' <;>
        rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact (hpq rfl).elim
      · rcases Finset.mem_insert.mp hq' with rfl | hq''
        · simp [hline₀₁]
        · rw [Finset.mem_singleton.mp hq'']; simp [hline₀₂]
      · rcases Finset.mem_insert.mp hp' with rfl | hp''
        · rw [Set.pair_comm]; simp [hline₀₁]
        · rw [Finset.mem_singleton.mp hp'', Set.pair_comm]; simp [hline₀₂]
      · rcases Finset.mem_insert.mp hp' with rfl | hp'' <;>
          rcases Finset.mem_insert.mp hq' with rfl | hq''
        · exact (hpq rfl).elim
        · rw [Finset.mem_singleton.mp hq'']; simp [hline₁₂]
        · rw [Finset.mem_singleton.mp hp'', Set.pair_comm]; simp [hline₁₂]
        · exact (hpq ((Finset.mem_singleton.mp hp'').trans
            (Finset.mem_singleton.mp hq'').symm)).elim
    · rcases Finset.mem_insert.mp hℓ with rfl | hℓ'
      · exact ⟨p₀, by simp [S], p₁, by simp [S], hp₀₁, hline₀₁⟩
      · rcases Finset.mem_insert.mp hℓ' with rfl | hℓ''
        · exact ⟨p₀, by simp [S], p₂, by simp [S], hp₀₂, hline₀₂⟩
        · rw [Finset.mem_singleton.mp hℓ'']
          exact ⟨p₁, by simp [S], p₂, by simp [S], hp₁₂, hline₁₂⟩
  have hℓ_ne₀₁_₀₂ : ℓ₀₁ ≠ ℓ₀₂ := fun h ↦
    hp₁_not_₀₂ (h ▸ hline₀₁ ▸ right_mem_affineSpan_pair ℝ p₀ p₁)
  have hℓ_ne₀₁_₁₂ : ℓ₀₁ ≠ ℓ₁₂ := fun h ↦
    hp₀_not_₁₂ (h ▸ hline₀₁ ▸ left_mem_affineSpan_pair ℝ p₀ p₁)
  have hℓ_ne₀₂_₁₂ : ℓ₀₂ ≠ ℓ₁₂ := fun h ↦
    hp₀_not_₁₂ (h ▸ hline₀₂ ▸ left_mem_affineSpan_pair ℝ p₀ p₂)
  have hpair_card : (planarPairLines S).card = 3 := by
    rw [hpair_eq, Finset.card_insert_of_notMem (by simp [hℓ_ne₀₁_₀₂, hℓ_ne₀₁_₁₂]),
      Finset.card_insert_of_notMem (by simp [hℓ_ne₀₂_₁₂]), Finset.card_singleton]
  have hrich2_eq : planarRichPairLines S 2 = planarPairLines S := by
    ext ℓ; rw [mem_planarRichPairLines_iff]
    exact ⟨And.left, fun h ↦ ⟨h, two_le_pointLineIncidences_of_mem_planarPairLines h⟩⟩
  have hrich3_empty : planarRichPairLines S 3 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro ℓ hℓ
    obtain ⟨hsp, hinc⟩ := mem_planarRichPairLines_iff.mp hℓ
    rw [pointLineIncidences_singleton_right] at hinc
    have hex_not : ∃ x ∈ S, x ∉ ℓ := by
      rw [hpair_eq] at hsp
      rcases Finset.mem_insert.mp hsp with rfl | h'
      · exact ⟨p₂, by simp [S], hp₂_not_₀₁⟩
      · rcases Finset.mem_insert.mp h' with rfl | h''
        · exact ⟨p₁, by simp [S], hp₁_not_₀₂⟩
        · rw [Finset.mem_singleton.mp h'']; exact ⟨p₀, by simp [S], hp₀_not_₁₂⟩
    obtain ⟨x, hxS, hx_not⟩ := hex_not
    have hssub : S.filter (· ∈ ℓ) ⊂ S :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ S, fun heq ↦ hx_not (Finset.mem_filter.mp (heq.symm ▸ hxS)).2⟩
    have hlt := Finset.card_lt_card hssub
    omega
  exact ⟨S, rfl, hS_card, hnot_col, hpair_card, hrich2_eq ▸ hpair_card, by simp [hrich3_empty]⟩

/-- **Sharpness of `2 ≤ t` in `mem_planarRichPairLines_iff_pointLineIncidences_of_two_le` and
`card_planarRichPairLines_le`**: infinitely many distinct inner-product lines through `p` achieve
`1 ≤ pointLineIncidences {p} {ℓ}`, whereas `planarRichPairLines {p} 1 = ∅`. -/
theorem infinite_innerEqLines_through_singleton (p : EuclideanSpace ℝ (Fin 2)) :
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) |
      Module.finrank ℝ ℓ.direction = 1 ∧ 1 ≤ pointLineIncidences {p} {ℓ}}.Infinite := by
  classical
  let a : ℝ → E2 := fun m ↦ EuclideanSpace.single 0 m + EuclideanSpace.single 1 (-1 : ℝ)
  have ha_ne : ∀ m : ℝ, a m ≠ 0 := fun m h ↦ by simpa [a] using congrArg (· 1) h
  let f : ℝ → AffineSubspace ℝ E2 := fun m ↦ innerEqLine (a m) ⟪a m, p⟫
  refine Set.infinite_of_injective_forall_mem (f := f) (fun m₁ m₂ heq ↦ ?_) (fun m ↦ ?_)
  · let u : E2 := EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 m₁
    have h_au : ∀ m : ℝ, ⟪a m, u⟫ = m - m₁ := fun m ↦ by
      simp [a, u, inner_add_left, inner_add_right, EuclideanSpace.inner_single_left]; ring
    have hmem₂ : p + u ∈ f m₂ := heq ▸ (mem_innerEqLine_iff _ _ _).mpr
      (by rw [inner_add_right, h_au m₁, sub_self, add_zero])
    rw [mem_innerEqLine_iff, inner_add_right, h_au m₂] at hmem₂; linarith
  · refine ⟨finrank_direction_innerEqLine (ha_ne m) _, ?_⟩
    rw [pointLineIncidences_singleton_right]
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_singleton_self p, (mem_innerEqLine_iff _ _ _).mpr rfl⟩⟩

end Witnesses

end AffineSubspace

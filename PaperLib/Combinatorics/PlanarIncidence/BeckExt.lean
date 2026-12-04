module

public import PaperLib.Combinatorics.PlanarIncidence.SpannedLines

/-!
# Low-Multiplicity Pairs, Affine Subspace Transport, and Beck's Planar Theorem

Develops the combinatorics of low-multiplicity point pairs
(`AffineSubspace.lowMultiplicityLinePairs`) and affine-equivalence pushforward of affine subspaces
(`AffineSubspace.mapEquiv`), and proves Beck's planar theorem (both the pair-counting dichotomy and
the two-extremes theorem) under standard Lean axioms from
`AffineSubspace.pointLineIncidences_le_szemerediTrotter`.

## Main declarations

- **Low-multiplicity point pairs and pair double counting**:
  `AffineSubspace.lowMultiplicityLinePairs`, `AffineSubspace.lowMultiplicityLinePairs_def`,
  `AffineSubspace.lowMultiplicityLinePairs_empty`,
  `AffineSubspace.lowMultiplicityLinePairs_singleton`,
  `AffineSubspace.lowMultiplicityLinePairs_zero`,
  `AffineSubspace.lowMultiplicityLinePairs_mono_left`,
  `AffineSubspace.lowMultiplicityLinePairs_le_card_mul_pred`,
  `AffineSubspace.lowMultiplicityLinePairs_eq_sum_filter`,
  `AffineSubspace.lowMultiplicityLinePairs_le_card_mul_sq`.
- **Affine-equivalence transport**:
  `AffineSubspace.mapEquiv`, `AffineSubspace.mapEquiv_apply`, `AffineSubspace.mapEquiv_symm`,
  `AffineSubspace.mapEquiv_refl`, `AffineSubspace.mapEquiv_trans`,
  `AffineSubspace.finrank_direction_map_toAffineMap`,
  `AffineSubspace.finrank_direction_mapEquiv`,
  `AffineSubspace.pointLineIncidences_map`, `AffineSubspace.pointLineIncidences_map_singleton`,
  `AffineSubspace.lowMultiplicityLinePairs_map`.
- **Beck's planar theorem (under standard Lean axioms)**:
  `AffineSubspace.exists_const_beck_pair_dichotomy`,
  `AffineSubspace.exists_const_beck_two_extremes`,
  `AffineSubspace.exists_const_beck_two_extremes_euclidean`,
  `AffineSubspace.exists_const_beck_two_extremes_prod`.
- **Non-vacuity and sharpness witnesses**:
  `AffineSubspace.exists_lowMultiplicityLinePairs_triangle_witness`,
  `AffineSubspace.exists_collinear_beck_sharpness_witness`.
-/

public section

namespace AffineSubspace

open scoped Affine RealInnerProductSpace

/-! ### 1. Low-Multiplicity Point Pairs and Pair Double-Counting Identity -/

section PrivateSpannedLines

variable {K V E : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V E]

private lemma filter_offDiag_affineSpan_eq {P : Finset E} {ℓ : AffineSubspace K E}
    (hℓ : ℓ ∈ spannedLines K P) [DecidablePred fun x : E ↦ x ∈ ℓ]
    [DecidablePred fun pq : E × E ↦ affineSpan K ({pq.1, pq.2} : Set E) = ℓ] :
    (P.offDiag.filter fun pq ↦ affineSpan K ({pq.1, pq.2} : Set E) = ℓ) =
      (P.filter fun x ↦ x ∈ ℓ).offDiag := by
  ext ⟨p, q⟩
  simp only [Finset.mem_filter, Finset.mem_offDiag]
  exact ⟨fun ⟨⟨hp, hq, hpq⟩, h⟩ ↦ ⟨⟨hp, h ▸ subset_affineSpan K _ (by simp)⟩,
      ⟨hq, h ▸ subset_affineSpan K _ (by simp)⟩, hpq⟩,
    fun ⟨⟨hpP, hpℓ⟩, ⟨hqP, hqℓ⟩, hpq⟩ ↦
      ⟨⟨hpP, hqP, hpq⟩, ((isAffineLine_of_mem_spannedLines hℓ).eq_affineSpan_pair
        hpq hpℓ hqℓ).symm⟩⟩

private lemma card_offDiag_eq_mul_pred {α : Type*} (s : Finset α) :
    s.offDiag.card = s.card * (s.card - 1) := by
  rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]

end PrivateSpannedLines

section LowMultiplicityPairs

variable (K : Type*) {V E : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V E]

/-- Number of ordered pairs `(p, q)` of distinct points in `P` whose spanned affine line
`affineSpan K {p, q}` contains strictly fewer than `C` points of `P`. -/
noncomputable def lowMultiplicityLinePairs (C : ℕ) (P : Finset E) : ℕ :=
  (P.offDiag.filter fun pq ↦
    pointLineIncidences P {affineSpan K ({pq.1, pq.2} : Set E)} < C).card

/-- Definitional expansion of `AffineSubspace.lowMultiplicityLinePairs`. -/
theorem lowMultiplicityLinePairs_def (C : ℕ) (P : Finset E) :
    lowMultiplicityLinePairs K C P =
      (P.offDiag.filter fun pq ↦
        pointLineIncidences P {affineSpan K ({pq.1, pq.2} : Set E)} < C).card := by rfl

@[simp, grind =]
theorem lowMultiplicityLinePairs_empty (C : ℕ) :
    lowMultiplicityLinePairs K C (∅ : Finset E) = 0 := by
  simp [lowMultiplicityLinePairs_def]

@[simp, grind =]
theorem lowMultiplicityLinePairs_singleton (C : ℕ) (p : E) :
    lowMultiplicityLinePairs K C ({p} : Finset E) = 0 := by
  simp [lowMultiplicityLinePairs_def]

@[simp, grind =]
theorem lowMultiplicityLinePairs_zero (P : Finset E) :
    lowMultiplicityLinePairs K 0 P = 0 := by
  simp [lowMultiplicityLinePairs_def]

/-- Monotonicity of `lowMultiplicityLinePairs` in the multiplicity threshold `C`. -/
theorem lowMultiplicityLinePairs_mono_left {C₁ C₂ : ℕ} (hC : C₁ ≤ C₂) (P : Finset E) :
    lowMultiplicityLinePairs K C₁ P ≤ lowMultiplicityLinePairs K C₂ P := by
  rw [lowMultiplicityLinePairs_def, lowMultiplicityLinePairs_def]
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h ↦ lt_of_lt_of_le h hC)

/-- `lowMultiplicityLinePairs K C P` never exceeds `|P| (|P| - 1)`. -/
theorem lowMultiplicityLinePairs_le_card_mul_pred (C : ℕ) (P : Finset E) :
    lowMultiplicityLinePairs K C P ≤ P.card * (P.card - 1) := by
  rw [lowMultiplicityLinePairs_def, ← card_offDiag_eq_mul_pred]
  exact Finset.card_filter_le _ _

private lemma lowMultiplicityLinePairs_eq_sum_spannedLines (C : ℕ) (P : Finset E)
    [DecidablePred fun ℓ : AffineSubspace K E ↦ pointLineIncidences P {ℓ} < C] :
    lowMultiplicityLinePairs K C P =
      ∑ ℓ ∈ (spannedLines K P).filter (fun ℓ ↦ pointLineIncidences P {ℓ} < C),
        pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) := by
  let f : E × E → AffineSubspace K E := fun pq ↦ affineSpan K ({pq.1, pq.2} : Set E)
  let S := P.offDiag.filter fun pq ↦ pointLineIncidences P {f pq} < C
  have hlow : lowMultiplicityLinePairs K C P = S.card := by
    rw [lowMultiplicityLinePairs_def]; congr 1; ext pq; simp [S, f]
  classical
  have himg : S.image f =
      (spannedLines K P).filter (fun ℓ ↦ pointLineIncidences P {ℓ} < C) := by
    ext ℓ
    simp only [S, f, Finset.mem_image, Finset.mem_filter, Finset.mem_offDiag,
      mem_spannedLines_iff]
    constructor
    · rintro ⟨⟨p, q⟩, ⟨⟨hp, hq, hpq⟩, hlt⟩, rfl⟩; exact ⟨⟨p, hp, q, hq, hpq, rfl⟩, hlt⟩
    · rintro ⟨⟨p, hp, q, hq, hpq, rfl⟩, hlt⟩; exact ⟨(p, q), ⟨⟨hp, hq, hpq⟩, hlt⟩, rfl⟩
  rw [hlow, Finset.card_eq_sum_card_image f S, himg]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓ_mem : ℓ ∈ spannedLines K P := (Finset.mem_filter.mp hℓ).1
  have hℓ_lt : pointLineIncidences P {ℓ} < C := (Finset.mem_filter.mp hℓ).2
  have hfib : (S.filter fun pq ↦ f pq = ℓ) =
      (P.offDiag.filter fun pq ↦ affineSpan K ({pq.1, pq.2} : Set E) = ℓ) := by
    ext pq; simp only [S, f, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.symm ▸ hℓ_lt⟩, h.2⟩⟩
  rw [hfib, filter_offDiag_affineSpan_eq hℓ_mem, card_offDiag_eq_mul_pred,
    pointLineIncidences_singleton_right]

/-- Fiber-sum expansion of `lowMultiplicityLinePairs K C P` over any finite family `L` of
one-dimensional affine lines containing every line spanned by two distinct points of `P`. -/
theorem lowMultiplicityLinePairs_eq_sum_filter (C : ℕ) (P : Finset E)
    (L : Finset (AffineSubspace K E))
    (hL_dim : ∀ ℓ ∈ L, Module.finrank K ℓ.direction = 1)
    (hL_cov : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → affineSpan K ({p, q} : Set E) ∈ L)
    [DecidablePred fun ℓ : AffineSubspace K E ↦ pointLineIncidences P {ℓ} < C] :
    lowMultiplicityLinePairs K C P =
      ∑ ℓ ∈ L.filter (fun ℓ ↦ pointLineIncidences P {ℓ} < C),
        pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) := by
  classical
  rw [lowMultiplicityLinePairs_eq_sum_spannedLines K C P]
  have hsub : (spannedLines K P).filter (fun ℓ ↦ pointLineIncidences P {ℓ} < C) ⊆
      L.filter (fun ℓ ↦ pointLineIncidences P {ℓ} < C) := by
    intro ℓ hℓ
    obtain ⟨hℓ_sp, hℓ_lt⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_spannedLines_iff.mp hℓ_sp
    exact Finset.mem_filter.mpr ⟨hL_cov p hp q hq hpq, hℓ_lt⟩
  refine Finset.sum_subset hsub fun ℓ hℓL hℓnot ↦ ?_
  have hℓ_in : ℓ ∈ L := (Finset.mem_filter.mp hℓL).1
  have hℓ_lt : pointLineIncidences P {ℓ} < C := (Finset.mem_filter.mp hℓL).2
  have hnot_sp : ℓ ∉ spannedLines K P := fun h ↦
    hℓnot (Finset.mem_filter.mpr ⟨h, hℓ_lt⟩)
  have hle1 : pointLineIncidences P {ℓ} ≤ 1 := by
    by_contra hgt
    push Not at hgt
    rw [pointLineIncidences_singleton_right] at hgt
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt
    rw [Finset.mem_filter] at hp hq
    have hEq := ((isAffineLine_iff_finrank_direction_eq_one.mpr (hL_dim ℓ hℓ_in)).eq_affineSpan_pair
      hpq hp.2 hq.2)
    exact hnot_sp (mem_spannedLines_iff.mpr ⟨p, hp.1, q, hq.1, hpq, hEq⟩)
  have hsub0 : pointLineIncidences P {ℓ} - 1 = 0 := by omega
  rw [hsub0, mul_zero]

/-- Upper bound `lowMultiplicityLinePairs K C P ≤ |L| * C^2` for any finite family `L` containing
every line spanned by two distinct points of `P`. -/
theorem lowMultiplicityLinePairs_le_card_mul_sq (C : ℕ) (P : Finset E)
    (L : Finset (AffineSubspace K E))
    (hL_cov : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → affineSpan K ({p, q} : Set E) ∈ L) :
    lowMultiplicityLinePairs K C P ≤ L.card * C ^ 2 := by
  classical
  rw [lowMultiplicityLinePairs_eq_sum_spannedLines K C P]
  have hsub : spannedLines K P ⊆ L := by
    intro ℓ hℓ
    obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_spannedLines_iff.mp hℓ
    exact hL_cov p hp q hq hpq
  refine (Finset.sum_le_sum (g := fun _ ↦ C ^ 2) fun ℓ hℓ ↦ ?_).trans ?_
  · have hlt : pointLineIncidences P {ℓ} < C := (Finset.mem_filter.mp hℓ).2
    rw [sq]
    exact Nat.mul_le_mul (Nat.le_of_lt hlt) ((Nat.sub_le _ _).trans (Nat.le_of_lt hlt))
  · rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (Finset.card_le_card hsub))

end LowMultiplicityPairs

/-! ### 2. Affine-Equivalence Transport of Incidences and Low-Multiplicity Pairs -/

section AffineEquivTransport

section Ring

variable {k V₁ E₁ V₂ E₂ V₃ E₃ : Type*} [Ring k]
  [AddCommGroup V₁] [Module k V₁] [AddTorsor V₁ E₁]
  [AddCommGroup V₂] [Module k V₂] [AddTorsor V₂ E₂]
  [AddCommGroup V₃] [Module k V₃] [AddTorsor V₃ E₃]

/-- An affine equivalence `e : E₁ ≃ᵃ[k] E₂` induces an equivalence between affine subspaces of `E₁`
and affine subspaces of `E₂` via `AffineSubspace.map`. -/
def mapEquiv (e : E₁ ≃ᵃ[k] E₂) : AffineSubspace k E₁ ≃ AffineSubspace k E₂ where
  toFun := map e.toAffineMap
  invFun := map e.symm.toAffineMap
  left_inv s := by
    ext x; simp only [mem_map, AffineEquiv.coe_toAffineMap]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ by rw [← hy, e.symm_apply_apply]; exact hz,
      fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  right_inv s := by
    ext x; simp only [mem_map, AffineEquiv.coe_toAffineMap]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ by rw [← hy, e.apply_symm_apply]; exact hz,
      fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩

@[simp, grind =]
theorem mapEquiv_apply (e : E₁ ≃ᵃ[k] E₂) (s : AffineSubspace k E₁) :
    mapEquiv e s = s.map e.toAffineMap := by rfl

@[simp, grind =]
theorem mapEquiv_symm (e : E₁ ≃ᵃ[k] E₂) : (mapEquiv e).symm = mapEquiv e.symm := by rfl

@[simp, grind =]
theorem mapEquiv_refl : mapEquiv (AffineEquiv.refl k E₁) = Equiv.refl (AffineSubspace k E₁) := by
  ext s x; simp

/-- Functoriality of `AffineSubspace.mapEquiv` under composition of affine equivalences. -/
theorem mapEquiv_trans (e₁ : E₁ ≃ᵃ[k] E₂) (e₂ : E₂ ≃ᵃ[k] E₃) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) := by
  ext s x; simp only [Equiv.trans_apply, mapEquiv_apply, map_map]; rfl

/-- Affine equivalences preserve the `finrank` of subspace directions under `AffineSubspace.map`. -/
theorem finrank_direction_map_toAffineMap (e : E₁ ≃ᵃ[k] E₂) (s : AffineSubspace k E₁) :
    Module.finrank k (s.map e.toAffineMap).direction = Module.finrank k s.direction := by
  rw [map_direction, AffineEquiv.linear_toAffineMap]
  exact (e.linear.submoduleMap s.direction).finrank_eq.symm

/-- Affine equivalences preserve the `finrank` of subspace directions. -/
theorem finrank_direction_mapEquiv (e : E₁ ≃ᵃ[k] E₂) (s : AffineSubspace k E₁) :
    Module.finrank k (mapEquiv e s).direction = Module.finrank k s.direction :=
  finrank_direction_map_toAffineMap e s

/-- Affine equivalences preserve point–subspace incidence counts. -/
@[simp, grind =]
theorem pointLineIncidences_map (e : E₁ ≃ᵃ[k] E₂) (P : Finset E₁)
    (L : Finset (AffineSubspace k E₁)) :
    pointLineIncidences (P.map e.toEmbedding) (L.map (mapEquiv e).toEmbedding) =
      pointLineIncidences P L := by
  classical
  rw [pointLineIncidences_def, pointLineIncidences_def]
  refine (Finset.card_bij (fun pl _ ↦ (e pl.1, mapEquiv e pl.2)) ?_ ?_ ?_).symm
  · intro ⟨p, ℓ⟩ hpl
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map, Equiv.coe_toEmbedding,
      AffineEquiv.coe_toEquiv] at hpl ⊢
    exact ⟨⟨⟨p, hpl.1.1, rfl⟩, ⟨ℓ, hpl.1.2, rfl⟩⟩, mem_map_of_mem e.toAffineMap hpl.2⟩
  · intro ⟨_, _⟩ _ ⟨_, _⟩ _ hEq
    exact Prod.ext (e.injective (congrArg Prod.fst hEq))
      ((mapEquiv e).injective (congrArg Prod.snd hEq))
  · intro ⟨_, _⟩ hpl'
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map, Equiv.coe_toEmbedding,
      AffineEquiv.coe_toEquiv] at hpl'
    obtain ⟨⟨⟨p, hp, rfl⟩, ⟨ℓ, hℓ, rfl⟩⟩, hmem⟩ := hpl'
    exact ⟨(p, ℓ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hℓ⟩,
      (mem_map_iff_mem_of_injective e.injective).mp hmem⟩, rfl⟩

/-- Affine equivalences preserve single-subspace point incidence counts. -/
@[simp, grind =]
theorem pointLineIncidences_map_singleton (e : E₁ ≃ᵃ[k] E₂) (P : Finset E₁)
    (ℓ : AffineSubspace k E₁) :
    pointLineIncidences (P.map e.toEmbedding) {ℓ.map e.toAffineMap} =
      pointLineIncidences P {ℓ} := by
  have hsing : ({ℓ.map e.toAffineMap} : Finset (AffineSubspace k E₂)) =
      ({ℓ} : Finset (AffineSubspace k E₁)).map (mapEquiv e).toEmbedding := by simp
  rw [hsing, pointLineIncidences_map]

end Ring

section DivisionRing

variable {K V₁ E₁ V₂ E₂ : Type*} [DivisionRing K]
  [AddCommGroup V₁] [Module K V₁] [AddTorsor V₁ E₁]
  [AddCommGroup V₂] [Module K V₂] [AddTorsor V₂ E₂]

/-- Affine equivalences preserve `lowMultiplicityLinePairs`. -/
@[simp, grind =]
theorem lowMultiplicityLinePairs_map (e : E₁ ≃ᵃ[K] E₂) (C : ℕ) (P : Finset E₁) :
    lowMultiplicityLinePairs K C (P.map e.toEmbedding) = lowMultiplicityLinePairs K C P := by
  classical
  have hmap : spannedLines K (P.map e.toEmbedding) =
      (spannedLines K P).map (mapEquiv e).toEmbedding := by
    rw [spannedLines_map_affineEquiv e P, Finset.map_eq_image]; rfl
  rw [lowMultiplicityLinePairs_eq_sum_spannedLines,
    lowMultiplicityLinePairs_eq_sum_spannedLines, hmap,
    Finset.filter_map, Finset.sum_map]
  simp only [Function.comp_def, Equiv.coe_toEmbedding, mapEquiv_apply,
    pointLineIncidences_map_singleton]

end DivisionRing

end AffineEquivTransport

/-! ### 3. Beck's Planar Pair Dichotomy and Two-Extremes Theorem -/

section Beck

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma rpow_two_thirds_cubed {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = x ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private noncomputable def dyadicLineShell (P : Finset E2) (j : ℕ) :
    Finset (AffineSubspace ℝ E2) :=
  (spannedLines ℝ P).filter fun ℓ ↦
    2 ^ j ≤ pointLineIncidences P {ℓ} ∧ pointLineIncidences P {ℓ} < 2 ^ (j + 1)

private lemma card_dyadicLineShell_le (P : Finset E2) {j : ℕ} (hj : 1 ≤ j) :
    ((dyadicLineShell P j).card : ℝ) ≤
      4096 * (P.card : ℝ) ^ 2 / (2 : ℝ) ^ (3 * j) + 16 * (P.card : ℝ) / (2 : ℝ) ^ j := by
  classical
  set L := dyadicLineShell P j
  have hdim : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1 := fun ℓ hℓ ↦
    (isAffineLine_of_mem_spannedLines (Finset.mem_filter.mp hℓ).1).finrank_direction_eq_one
  have hST := pointLineIncidences_le_szemerediTrotter P L hdim
  have hlow_nat : L.card * 2 ^ j ≤ pointLineIncidences P L := by
    rw [pointLineIncidences_eq_sum_lines, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
    rw [← pointLineIncidences_singleton_right]; exact (Finset.mem_filter.mp hℓ).2.1
  have hlow : (2 : ℝ) ^ j * (L.card : ℝ) ≤ (pointLineIncidences P L : ℝ) := by
    have : (L.card : ℝ) * (2 : ℝ) ^ j ≤ (pointLineIncidences P L : ℝ) := by exact_mod_cast hlow_nat
    linarith
  have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ j :=
    (pow_one (2 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) hj)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hpow3_pos : (0 : ℝ) < (2 : ℝ) ^ (3 * j) := by positivity
  have hhalf : ((2 : ℝ) ^ j / 2) * (L.card : ℝ) ≤
      4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) + 4 * (P.card : ℝ) := by
    have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ j / 2 ≤ (2 : ℝ) ^ j - 1 by linarith)
      (Nat.cast_nonneg L.card)
    linarith
  rcases le_or_gt ((2 : ℝ) ^ j * (L.card : ℝ)) (16 * (P.card : ℝ)) with hlin | hmain
  · have hdiv : (L.card : ℝ) ≤ 16 * (P.card : ℝ) / (2 : ℝ) ^ j := by
      rw [le_div_iff₀ hpow_pos]; linarith
    linarith [show (0 : ℝ) ≤ 4096 * (P.card : ℝ) ^ 2 / (2 : ℝ) ^ (3 * j) by positivity]
  · rcases Nat.eq_zero_or_pos L.card with hL0 | hLpos
    · rw [hL0, Nat.cast_zero]; positivity
    · have hle_rpow : (2 : ℝ) ^ j * (L.card : ℝ) ≤
          16 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) := by linarith
      have hcube := pow_le_pow_left₀ (by positivity) hle_rpow 3
      have hlhs : ((2 : ℝ) ^ j * (L.card : ℝ)) ^ (3 : ℕ) =
          ((2 : ℝ) ^ (3 * j) * (L.card : ℝ)) * (L.card : ℝ) ^ 2 := by
        rw [mul_pow, ← pow_mul']; ring
      have hrhs : (16 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) =
          (4096 * (P.card : ℝ) ^ 2) * (L.card : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, rpow_two_thirds_cubed (Nat.cast_nonneg _),
          rpow_two_thirds_cubed (Nat.cast_nonneg _)]; norm_num
      rw [hlhs, hrhs] at hcube
      have hcancel := le_of_mul_le_mul_right hcube (pow_pos (Nat.cast_pos.mpr hLpos) 2)
      have hdiv : (L.card : ℝ) ≤ 4096 * (P.card : ℝ) ^ 2 / (2 : ℝ) ^ (3 * j) := by
        rw [le_div_iff₀ hpow3_pos]; linarith
      linarith [show (0 : ℝ) ≤ 16 * (P.card : ℝ) / (2 : ℝ) ^ j by positivity]

private lemma sum_pairs_dyadicLineShell_le (P : Finset E2) {j : ℕ} (hj : 1 ≤ j) :
    ∑ ℓ ∈ dyadicLineShell P j,
        ((pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) : ℕ) : ℝ) ≤
      16384 * (P.card : ℝ) ^ 2 / (2 : ℝ) ^ j + 64 * (P.card : ℝ) * (2 : ℝ) ^ j := by
  have hterm : ∀ ℓ ∈ dyadicLineShell P j,
      ((pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) : ℕ) : ℝ) ≤
        4 * (2 : ℝ) ^ (2 * j) := fun ℓ hℓ ↦ by
    have hlt : pointLineIncidences P {ℓ} < 2 ^ (j + 1) := (Finset.mem_filter.mp hℓ).2.2
    have hnat : pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) ≤ 4 * 2 ^ (2 * j) :=
      (Nat.mul_le_mul (Nat.le_of_lt hlt) ((Nat.sub_le _ _).trans (Nat.le_of_lt hlt))).trans_eq
        (by rw [pow_succ, show 2 * j = j + j by omega, pow_add]; ring)
    exact_mod_cast hnat
  have hsum_le : ∑ ℓ ∈ dyadicLineShell P j,
      ((pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) : ℕ) : ℝ) ≤
        ((dyadicLineShell P j).card : ℝ) * (4 * (2 : ℝ) ^ (2 * j)) :=
    (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hmul := mul_le_mul_of_nonneg_right (card_dyadicLineShell_le P hj)
    (by positivity : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ (2 * j))
  have halg : (4096 * (P.card : ℝ) ^ 2 / (2 : ℝ) ^ (3 * j) + 16 * (P.card : ℝ) / (2 : ℝ) ^ j) *
      (4 * (2 : ℝ) ^ (2 * j)) =
        16384 * (P.card : ℝ) ^ 2 / (2 : ℝ) ^ j + 64 * (P.card : ℝ) * (2 : ℝ) ^ j := by
    have hpos : (2 : ℝ) ^ j ≠ 0 := by positivity
    rw [show 3 * j = 2 * j + j by omega, pow_add, show 2 * j = j + j by omega, pow_add]
    field_simp; ring
  linarith

private lemma sum_one_div_two_pow_Ico_eq (a k : ℕ) :
    ∑ j ∈ Finset.Ico a (a + k), (1 / (2 : ℝ) ^ j) =
      2 / (2 : ℝ) ^ a - 2 / (2 : ℝ) ^ (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a k), ih, pow_succ]
    have : (2 : ℝ) ^ (a + k) ≠ 0 := by positivity
    field_simp; ring

private lemma sum_one_div_two_pow_Icc_le (a b : ℕ) :
    ∑ j ∈ Finset.Icc a b, (1 / (2 : ℝ) ^ j) ≤ 2 / (2 : ℝ) ^ a := by
  by_cases hab : a ≤ b
  · have hIcc : Finset.Icc a b = Finset.Ico a (a + (b + 1 - a)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc, sum_one_div_two_pow_Ico_eq]
    linarith [show (0 : ℝ) ≤ 2 / (2 : ℝ) ^ (a + (b + 1 - a)) by positivity]
  · have hemp : Finset.Icc a b = ∅ := by
      ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]; positivity

private lemma sum_two_pow_Icc_le (a b : ℕ) :
    ∑ j ∈ Finset.Icc a b, (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ b := by
  have hsub : Finset.Icc a b ⊆ Finset.range (b + 1) := fun j hj ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
  have hle : ∑ j ∈ Finset.Icc a b, (2 : ℝ) ^ j ≤ ∑ j ∈ Finset.range (b + 1), (2 : ℝ) ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hgeom := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (b + 1)
  rw [pow_succ] at hgeom; norm_num at hgeom; linarith

private lemma sum_pairs_highMultiplicity_le (P : Finset E2) (hP : 2 ^ 28 ≤ P.card)
    (hrich : ∀ ℓ ∈ spannedLines ℝ P,
      (pointLineIncidences P {ℓ} : ℝ) < (1 / 1024 : ℝ) * (P.card : ℝ)) :
    ∑ ℓ ∈ (spannedLines ℝ P).filter (fun ℓ ↦ 2 ^ 18 ≤ pointLineIncidences P {ℓ}),
        ((pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) : ℕ) : ℝ) ≤
      (1 / 4 : ℝ) * (P.card : ℝ) ^ 2 := by
  classical
  set M : ℕ := P.card / 1024
  set J₁ : ℕ := Nat.log 2 M
  have hM_ge : 2 ^ 18 ≤ M := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hM_pos : 0 < M := lt_of_lt_of_le (by decide) hM_ge
  have hJ₁_pow : (2 : ℝ) ^ J₁ ≤ (P.card : ℝ) / 1024 := by
    have h1 : (2 : ℝ) ^ J₁ ≤ (M : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hM_pos.ne'
    have h2 : ((M * 1024 : ℕ) : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self P.card 1024
    push_cast at h2; linarith
  have hS_high_eq : (spannedLines ℝ P).filter (fun ℓ ↦ 2 ^ 18 ≤ pointLineIncidences P {ℓ}) =
      (Finset.Icc 18 J₁).biUnion (dyadicLineShell P) := by
    ext ℓ
    simp only [dyadicLineShell, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨hℓ_mem, hℓ_ge⟩
      set m := pointLineIncidences P {ℓ}
      set j := Nat.log 2 m
      have hm_pos : 0 < m := lt_of_lt_of_le (by decide) hℓ_ge
      have hj_le : 2 ^ j ≤ m := Nat.pow_log_le_self 2 hm_pos.ne'
      have hj_lt : m < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) m
      have hj_ge18 : 18 ≤ j := by
        have := (Nat.pow_lt_pow_iff_right (by decide)).mp (lt_of_le_of_lt hℓ_ge hj_lt)
        omega
      have hmul_lt_real : ((2 ^ j * 1024 : ℕ) : ℝ) < (P.card : ℝ) := by
        have hj_real : (2 : ℝ) ^ j ≤ (m : ℝ) := by exact_mod_cast hj_le
        have hlt_real := hrich ℓ hℓ_mem
        push_cast; linarith
      have hj_le_M : 2 ^ j ≤ M :=
        (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.le_of_lt (Nat.cast_lt.mp hmul_lt_real))
      exact ⟨j, ⟨hj_ge18, Nat.le_log_of_pow_le (by decide) hj_le_M⟩, hℓ_mem, hj_le, hj_lt⟩
    · rintro ⟨j, ⟨hj18, _⟩, hℓ_mem, hj_le, _⟩
      exact ⟨hℓ_mem, (Nat.pow_le_pow_right (by decide) hj18).trans hj_le⟩
  have hdisj : (Finset.Icc 18 J₁ : Set ℕ).PairwiseDisjoint (dyadicLineShell P) := by
    intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro ℓ hℓi hℓj
    have hi := (Finset.mem_filter.mp hℓi).2; have hj := (Finset.mem_filter.mp hℓj).2
    rcases lt_or_gt_of_ne hij with hlt | hlt <;>
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hlt <;> omega
  rw [hS_high_eq, Finset.sum_biUnion hdisj]
  have hshell_bound : ∑ j ∈ Finset.Icc 18 J₁,
      ∑ ℓ ∈ dyadicLineShell P j,
        ((pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.Icc 18 J₁,
        (16384 * (P.card : ℝ) ^ 2 / (2 : ℝ) ^ j + 64 * (P.card : ℝ) * (2 : ℝ) ^ j) :=
    Finset.sum_le_sum fun j hj ↦
      sum_pairs_dyadicLineShell_le P (by have := (Finset.mem_Icc.mp hj).1; omega)
  have hsplit : ∑ j ∈ Finset.Icc 18 J₁,
      (16384 * (P.card : ℝ) ^ 2 / (2 : ℝ) ^ j + 64 * (P.card : ℝ) * (2 : ℝ) ^ j) =
      16384 * (P.card : ℝ) ^ 2 * (∑ j ∈ Finset.Icc 18 J₁, (1 / (2 : ℝ) ^ j)) +
        64 * (P.card : ℝ) * (∑ j ∈ Finset.Icc 18 J₁, (2 : ℝ) ^ j) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hg1 := mul_le_mul_of_nonneg_left (sum_one_div_two_pow_Icc_le 18 J₁)
    (by positivity : (0 : ℝ) ≤ 16384 * (P.card : ℝ) ^ 2)
  have hg2 := mul_le_mul_of_nonneg_left (sum_two_pow_Icc_le 18 J₁)
    (by positivity : (0 : ℝ) ≤ 64 * (P.card : ℝ))
  have hg1_val : 16384 * (P.card : ℝ) ^ 2 * (2 / (2 : ℝ) ^ 18) =
      (1 / 8 : ℝ) * (P.card : ℝ) ^ 2 := by norm_num; ring
  have hg2_val : 64 * (P.card : ℝ) * (2 * (2 : ℝ) ^ J₁) ≤ (1 / 8 : ℝ) * (P.card : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 2 * (2 : ℝ) ^ J₁ ≤ 2 * ((P.card : ℝ) / 1024) by
      linarith) (by positivity : (0 : ℝ) ≤ 64 * (P.card : ℝ))
    linarith
  linarith

private lemma beck_pair_dichotomy_euclidean (P : Finset E2) :
    (∃ ℓ ∈ spannedLines ℝ P,
      (1 / 1024 : ℝ) * (P.card : ℝ) ≤ (pointLineIncidences P {ℓ} : ℝ)) ∨
    ((P.card * (P.card - 1) : ℕ) : ℝ) / 2 ≤
      (lowMultiplicityLinePairs ℝ (2 ^ 28) P : ℝ) := by
  classical
  by_cases hrich : ∃ ℓ ∈ spannedLines ℝ P,
      (1 / 1024 : ℝ) * (P.card : ℝ) ≤ (pointLineIncidences P {ℓ} : ℝ)
  · exact Or.inl hrich
  · refine Or.inr ?_
    push Not at hrich
    by_cases hsmall : P.card < 2 ^ 28
    · have hall : lowMultiplicityLinePairs ℝ (2 ^ 28) P = P.card * (P.card - 1) := by
        rw [lowMultiplicityLinePairs_def, ← card_offDiag_eq_mul_pred]; congr 1; ext pq
        simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _
        exact (pointLineIncidences_le_card_mul_card _ _).trans_lt (by simpa using hsmall)
      rw [hall]
      linarith [Nat.cast_nonneg (α := ℝ) (P.card * (P.card - 1))]
    · push Not at hsmall
      set S_high := (spannedLines ℝ P).filter fun ℓ ↦ 2 ^ 18 ≤ pointLineIncidences P {ℓ}
      set S_low := (spannedLines ℝ P).filter fun ℓ ↦ pointLineIncidences P {ℓ} < 2 ^ 18
      have hhigh_sum : ∑ ℓ ∈ S_high,
          ((pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) : ℕ) : ℝ) ≤
            (1 / 4 : ℝ) * (P.card : ℝ) ^ 2 :=
        sum_pairs_highMultiplicity_le P hsmall hrich
      have htot_nat : ∑ ℓ ∈ spannedLines ℝ P,
          pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) =
            P.card * (P.card - 1) := by
        rw [card_mul_card_sub_one_eq_sum_spannedLines_filter ℝ P]
        exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [pointLineIncidences_singleton_right]
      have htot : ∑ ℓ ∈ spannedLines ℝ P,
          ((pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) : ℕ) : ℝ) =
            ((P.card * (P.card - 1) : ℕ) : ℝ) := by
        exact_mod_cast htot_nat
      have hunion : S_low ∪ S_high = spannedLines ℝ P := by
        ext ℓ; simp only [S_low, S_high, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦
          (lt_or_ge (pointLineIncidences P {ℓ}) (2 ^ 18)).imp (fun hlt ↦ ⟨h, hlt⟩)
            (fun hge ↦ ⟨h, hge⟩)⟩
      have hdisj_lh : Disjoint S_low S_high := by
        rw [Finset.disjoint_left]; intro ℓ h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hpart : ∑ ℓ ∈ S_low,
          ((pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) : ℕ) : ℝ) +
          ∑ ℓ ∈ S_high,
            ((pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) : ℕ) : ℝ) =
          ((P.card * (P.card - 1) : ℕ) : ℝ) := by
        rw [← Finset.sum_union hdisj_lh, hunion, htot]
      have hquad : (1 / 4 : ℝ) * (P.card : ℝ) ^ 2 ≤
          ((P.card * (P.card - 1) : ℕ) : ℝ) / 2 := by
        have hP_real : (2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast (show 2 ≤ P.card by omega)
        have hcast : ((P.card * (P.card - 1) : ℕ) : ℝ) =
            (P.card : ℝ) * ((P.card : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega)]; norm_num
        rw [hcast]; nlinarith
      have hlow_sub : S_low ⊆ (spannedLines ℝ P).filter
          (fun ℓ ↦ pointLineIncidences P {ℓ} < 2 ^ 28) := fun _ hℓ ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hℓ).1,
          lt_of_lt_of_le (Finset.mem_filter.mp hℓ).2 (by decide)⟩
      have hlow_le : ∑ ℓ ∈ S_low,
          ((pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) : ℕ) : ℝ) ≤
            (lowMultiplicityLinePairs ℝ (2 ^ 28) P : ℝ) := by
        rw [lowMultiplicityLinePairs_eq_sum_spannedLines, Nat.cast_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg hlow_sub fun _ _ _ ↦ Nat.cast_nonneg _
      have hhigh_half := hhigh_sum.trans hquad
      have hlow_half : ((P.card * (P.card - 1) : ℕ) : ℝ) / 2 ≤
          ∑ ℓ ∈ S_low,
            ((pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) : ℕ) : ℝ) := by
        linarith [hpart, hhigh_half]
      exact hlow_half.trans hlow_le

private lemma beck_pair_dichotomy_of_finrank_eq_two {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V E] [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2) (P : Finset E) :
    (∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧
      (1 / 1024 : ℝ) * (P.card : ℝ) ≤
        (pointLineIncidences P {affineSpan ℝ ({p, q} : Set E)} : ℝ)) ∨
    ((P.card * (P.card - 1) : ℕ) : ℝ) / 2 ≤
      (lowMultiplicityLinePairs ℝ (2 ^ 28) P : ℝ) := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | ⟨p₀, _⟩
  · exact Or.inr (by simp)
  · let linEq : V ≃ₗ[ℝ] E2 :=
      LinearEquiv.ofFinrankEq V E2 (hdim.trans (finrank_euclideanSpace_fin (𝕜 := ℝ)
        (n := 2)).symm)
    let e : E ≃ᵃ[ℝ] E2 := (AffineEquiv.vaddConst ℝ p₀).symm.trans linEq.toAffineEquiv
    rcases beck_pair_dichotomy_euclidean (P.map e.toEmbedding) with ⟨ℓ', hℓ', hge⟩ | hlow
    · rw [spannedLines_map_affineEquiv e P, Finset.mem_image] at hℓ'
      obtain ⟨ℓ, hℓ, rfl⟩ := hℓ'
      rw [Finset.card_map, pointLineIncidences_map_singleton] at hge
      obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_spannedLines_iff.mp hℓ
      exact Or.inl ⟨p, hp, q, hq, hpq, hge⟩
    · rw [Finset.card_map, lowMultiplicityLinePairs_map] at hlow
      exact Or.inr hlow

/-- **Beck's Planar Pair-Counting Dichotomy** (proved under standard Lean axioms): there exist
absolute constants `C_B ≥ 2` and `c_B > 0` such that in any two-dimensional real affine space `E`
and for any finite point set `P ⊆ E`, either some pair of distinct points `p, q ∈ P` spans a line
containing at least `c_B |P|` points of `P`, or at least half of the ordered pairs of distinct
points of `P` span lines containing strictly fewer than `C_B` points of `P`. -/
theorem exists_const_beck_pair_dichotomy :
    ∃ (C_B : ℕ) (c_B : ℝ), 2 ≤ C_B ∧ 0 < c_B ∧
      ∀ {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V E]
        [FiniteDimensional ℝ V], Module.finrank ℝ V = 2 →
        ∀ (P : Finset E),
          (∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧
            c_B * (P.card : ℝ) ≤
              (pointLineIncidences P {affineSpan ℝ ({p, q} : Set E)} : ℝ)) ∨
          ((P.card * (P.card - 1) : ℕ) : ℝ) / 2 ≤
            (lowMultiplicityLinePairs ℝ C_B P : ℝ) :=
  ⟨2 ^ 28, 1 / 1024, by decide, by norm_num,
    fun {_ _} _ _ _ _ hdim P ↦ beck_pair_dichotomy_of_finrank_eq_two hdim P⟩

/-- **Beck's Two-Extremes Theorem** (proved under standard Lean axioms): there exist absolute
constants `C₁ > 1` and `c₁ > 0` such that in any two-dimensional real affine space `E`, for any
finite point set `P ⊆ E` with `|P| ≥ 2` and any finite family `L` of affine subspaces containing
every line spanned by two distinct points of `P`, either some spanned line `affineSpan ℝ {p, q}`
(`p, q ∈ P`, `p ≠ q`) contains at least `|P| / C₁` points of `P`, or `L` contains at least
`c₁ |P|^2` lines. -/
theorem exists_const_beck_two_extremes :
    ∃ (C₁ c₁ : ℝ), 1 < C₁ ∧ 0 < c₁ ∧
      ∀ {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V E]
        [FiniteDimensional ℝ V], Module.finrank ℝ V = 2 →
        ∀ (P : Finset E) (L : Finset (AffineSubspace ℝ E)), 2 ≤ P.card →
          (∀ p ∈ P, ∀ q ∈ P, p ≠ q → affineSpan ℝ ({p, q} : Set E) ∈ L) →
          (∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧
            (P.card : ℝ) / C₁ ≤
              (pointLineIncidences P {affineSpan ℝ ({p, q} : Set E)} : ℝ)) ∨
          c₁ * (P.card : ℝ) ^ 2 ≤ (L.card : ℝ) := by
  refine ⟨1024, 1 / (4 * ((2 : ℝ) ^ 28) ^ 2), by norm_num, by positivity, ?_⟩
  intro V E _ _ _ _ hdim P L hP hL
  rcases beck_pair_dichotomy_of_finrank_eq_two hdim P with ⟨p, hp, q, hq, hpq, hrich⟩ | hlow
  · exact Or.inl ⟨p, hp, q, hq, hpq, by linarith⟩
  · refine Or.inr ?_
    have hpair_ub_nat : lowMultiplicityLinePairs ℝ (2 ^ 28) P ≤ L.card * (2 ^ 28) ^ 2 :=
      lowMultiplicityLinePairs_le_card_mul_sq ℝ (2 ^ 28) P L hL
    have hpair_ub : (lowMultiplicityLinePairs ℝ (2 ^ 28) P : ℝ) ≤
        (L.card : ℝ) * ((2 : ℝ) ^ 28) ^ 2 := by exact_mod_cast hpair_ub_nat
    have hquad : (P.card : ℝ) ^ 2 / 4 ≤ ((P.card * (P.card - 1) : ℕ) : ℝ) / 2 := by
      have hP_real : (2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP
      have hcast : ((P.card * (P.card - 1) : ℕ) : ℝ) =
          (P.card : ℝ) * ((P.card : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega)]; norm_num
      rw [hcast]; nlinarith
    have hcomb := hquad.trans (hlow.trans hpair_ub)
    have hpos : (0 : ℝ) < 4 * ((2 : ℝ) ^ 28) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]; linarith

/-- Specialization of Beck's two-extremes theorem to `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_const_beck_two_extremes_euclidean :
    ∃ (C₁ c₁ : ℝ), 1 < C₁ ∧ 0 < c₁ ∧
      ∀ (P : Finset (EuclideanSpace ℝ (Fin 2)))
        (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))), 2 ≤ P.card →
        (∀ p ∈ P, ∀ q ∈ P, p ≠ q → affineSpan ℝ ({p, q} : Set _) ∈ L) →
        (∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧
          (P.card : ℝ) / C₁ ≤
            (pointLineIncidences P {affineSpan ℝ ({p, q} : Set _)} : ℝ)) ∨
        c₁ * (P.card : ℝ) ^ 2 ≤ (L.card : ℝ) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h⟩ := exists_const_beck_two_extremes
  exact ⟨C₁, c₁, hC₁, hc₁, h (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))⟩

/-- Specialization of Beck's two-extremes theorem to the Cartesian plane `ℝ × ℝ`. -/
theorem exists_const_beck_two_extremes_prod :
    ∃ (C₁ c₁ : ℝ), 1 < C₁ ∧ 0 < c₁ ∧
      ∀ (P : Finset (ℝ × ℝ)) (L : Finset (AffineSubspace ℝ (ℝ × ℝ))), 2 ≤ P.card →
        (∀ p ∈ P, ∀ q ∈ P, p ≠ q → affineSpan ℝ ({p, q} : Set _) ∈ L) →
        (∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧
          (P.card : ℝ) / C₁ ≤
            (pointLineIncidences P {affineSpan ℝ ({p, q} : Set _)} : ℝ)) ∨
        c₁ * (P.card : ℝ) ^ 2 ≤ (L.card : ℝ) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h⟩ := exists_const_beck_two_extremes
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  exact ⟨C₁, c₁, hC₁, hc₁, h hdim⟩

end Beck

/-! ### 4. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the three vertices `{0, e₀, e₁}` of the
standard right triangle have `P.card = 3`, satisfy `lowMultiplicityLinePairs ℝ 3 P = 6`, and
every pair of distinct points spans a line of multiplicity `2`. -/
theorem exists_lowMultiplicityLinePairs_triangle_witness :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = 3 ∧ lowMultiplicityLinePairs ℝ 3 P = 6 ∧
        ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
          pointLineIncidences P {affineSpan ℝ ({p, q} : Set _)} = 2 := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have h10 : ⟪e₁, e₀⟫ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have h11 : ⟪e₁, e₁⟫ = 1 := by simp [e₁]
  have h0e₀ : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₀ := fun h ↦ by
    simpa [e₀] using congrFun (congrArg WithLp.ofLp h.symm) 0
  have h0e₁ : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₁ := fun h ↦ by
    simpa [e₁] using congrFun (congrArg WithLp.ofLp h.symm) 1
  have he₀e₁ : e₀ ≠ e₁ := fun h ↦ by
    simpa [e₀, e₁] using congrFun (congrArg WithLp.ofLp h) 0
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := {0, e₀, e₁}
  have hP_card : P.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h0e₀, h0e₁]), Finset.card_pair he₀e₁]
  have hall_two : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      pointLineIncidences P {affineSpan ℝ ({p, q} : Set _)} = 2 := by
    intro p hp q hq hpq
    set ℓ := affineSpan ℝ ({p, q} : Set _)
    have hℓ_sp : ℓ ∈ spannedLines ℝ P := mem_spannedLines_iff.mpr ⟨p, hp, q, hq, hpq, rfl⟩
    have hge2 : 2 ≤ pointLineIncidences P {ℓ} := by
      rw [pointLineIncidences_singleton_right]
      have hsub : ({p, q} : Finset _) ⊆ P.filter fun x ↦ x ∈ ℓ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨hp, subset_affineSpan ℝ _ (by simp)⟩
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_filter.mpr ⟨hq, subset_affineSpan ℝ _ (by simp)⟩
      exact (Finset.card_pair hpq).symm.le.trans (Finset.card_le_card hsub)
    have hle3 : pointLineIncidences P {ℓ} ≤ 3 := by
      rw [pointLineIncidences_singleton_right, ← hP_card]; exact Finset.card_filter_le _ _
    by_contra hne2
    have heq3 : (P.filter fun x ↦ x ∈ ℓ).card = P.card := by
      rw [← pointLineIncidences_singleton_right, hP_card]; omega
    have hsub_eq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ P) heq3.ge
    have hmem : ∀ x ∈ P, x ∈ ℓ := fun x hx ↦ (Finset.mem_filter.mp (hsub_eq ▸ hx)).2
    have hℓ_eq := (isAffineLine_of_mem_spannedLines hℓ_sp).eq_affineSpan_pair h0e₀
      (hmem 0 (by simp [P])) (hmem e₀ (by simp [P]))
    have he₁_mem : e₁ ∈ affineSpan ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), e₀} : Set _) :=
      hℓ_eq ▸ hmem e₁ (by simp [P])
    have hvsub : e₁ -ᵥ (0 : EuclideanSpace ℝ (Fin 2)) ∈
        (affineSpan ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), e₀} : Set _)).direction :=
      vsub_mem_direction he₁_mem (subset_affineSpan ℝ _ (by simp))
    change e₁ - 0 ∈
      (affineSpan ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), e₀} : Set _)).direction at hvsub
    rw [sub_zero, direction_affineSpan, vectorSpan_pair_rev, vsub_eq_sub, sub_zero,
      Submodule.mem_span_singleton] at hvsub
    obtain ⟨c, hc⟩ := hvsub
    have hinner := congrArg (⟪e₁, ·⟫) hc
    rw [inner_smul_right, h10, h11, mul_zero] at hinner; norm_num at hinner
  have hlow : lowMultiplicityLinePairs ℝ 3 P = 6 := by
    rw [lowMultiplicityLinePairs_def]
    have hfilt : (P.offDiag.filter fun pq ↦
        pointLineIncidences P {affineSpan ℝ ({pq.1, pq.2} : Set _)} < 3) = P.offDiag := by
      rw [Finset.filter_eq_self]
      intro pq hpq
      obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpq
      rw [hall_two pq.1 hp pq.2 hq hne]; decide
    rw [hfilt, card_offDiag_eq_mul_pred, hP_card]
  exact ⟨P, hP_card, hlow, hall_two⟩

/-- Hypothesis-sharpness witness for Beck's theorem: for every `n ≥ 2`, there exist an `n`-element
collinear point set `P ⊆ EuclideanSpace ℝ (Fin 2)` and a single line `ℓ₀` containing every line
spanned by distinct points of `P`, showing that the rich-line branch in Beck's theorem cannot be
omitted. -/
theorem exists_collinear_beck_sharpness_witness {n : ℕ} (hn : 2 ≤ n) :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 2)))
      (ℓ₀ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
      P.card = n ∧ Module.finrank ℝ ℓ₀.direction = 1 ∧
        (∃ p ∈ P, ∃ q ∈ P, p ≠ q) ∧
        ∀ p ∈ P, ∀ q ∈ P, p ≠ q → affineSpan ℝ ({p, q} : Set _) = ℓ₀ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have h00 : ⟪e₀, e₀⟫ = 1 := by simp [e₀]
  have he₁ : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congrFun (congrArg WithLp.ofLp h) 1
  have hinj : Function.Injective fun k : ℕ ↦ (k : ℝ) • e₀ := fun a b hab ↦ by
    have hinner := congrArg (⟪e₀, ·⟫) hab
    rw [inner_smul_right, inner_smul_right, h00, mul_one, mul_one] at hinner
    exact Nat.cast_injective hinner
  let P : Finset (EuclideanSpace ℝ (Fin 2)) :=
    (Finset.range n).map ⟨fun k : ℕ ↦ (k : ℝ) • e₀, hinj⟩
  let ℓ₀ := innerEqLine e₁ 0
  have hP_mem_ℓ₀ : ∀ p ∈ P, p ∈ ℓ₀ := by
    intro p hp; rcases Finset.mem_map.mp hp with ⟨k, _, rfl⟩
    change ⟪e₁, (k : ℝ) • e₀⟫ = 0; rw [inner_smul_right]
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have h0P : (0 : EuclideanSpace ℝ (Fin 2)) ∈ P :=
    Finset.mem_map.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  have h1P : e₀ ∈ P :=
    Finset.mem_map.mpr ⟨1, Finset.mem_range.mpr (by omega), by simp⟩
  have h01 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₀ := fun h ↦ by
    simpa [e₀] using congrFun (congrArg WithLp.ofLp h.symm) 0
  refine ⟨P, ℓ₀, by rw [Finset.card_map, Finset.card_range],
    finrank_direction_innerEqLine he₁ 0, ⟨0, h0P, e₀, h1P, h01⟩, ?_⟩
  intro p hp q hq hpq
  exact eq_of_mem_of_finrank_direction_eq_one
    (isAffineLine_affineSpan_pair hpq).finrank_direction_eq_one
    (finrank_direction_innerEqLine he₁ 0) hpq
    (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
    (hP_mem_ℓ₀ p hp) (hP_mem_ℓ₀ q hq)

end Witnesses

end AffineSubspace

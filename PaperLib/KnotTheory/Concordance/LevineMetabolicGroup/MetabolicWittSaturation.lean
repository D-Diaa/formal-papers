module

public import PaperLib.KnotTheory.SeifertMatrix.IntersectionForm

import PaperLib.KnotTheory.Concordance.LevineAlgebraicGroup.MetabolicSeifertTristramLevineHom

/-!
# PID Metabolic Characterization, Block Sums, and S-Equivalence Invariance

This module provides a PID direct-summand characterization of `IsMetabolicSeifertMatrix`,
even-size for integral square matrices with `(V - Vᵀ).det ≠ 0`, block orthogonal-sum
characterization for `IsKnotSeifertMatrix` over `ℤ`, enlargement cancellation for integer
metabolic matrices without determinant hypotheses, and `S`-equivalence invariance of metabolicity
and algebraic sliceness over `ℤ`.

## Main results

- `PaperLib.KnotTheory.ConcordanceUnknotLegend.isMetabolicSeifertMatrix_iff_exists_metabolizer`:
  PID direct-summand metabolizer characterization.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.even_card_of_det_sub_transpose_ne_zero` and
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.isKnotSeifertMatrix_fromBlocks_zero_int_iff`:
  even-size for `(V - Vᵀ).det ≠ 0` and block orthogonal-sum characterization for integral knot
  Seifert matrices.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.isMetabolicSeifertMatrix_enlargeColumn_int_iff`,
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.isMetabolicSeifertMatrix_enlargeRow_int_iff`,
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.isMetabolicSeifertMatrix_enlargeColumnFin_int_iff`,
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.isMetabolicSeifertMatrix_enlargeRowFin_int_iff`:
  enlargement cancellation for integer metabolic matrices without determinant hypotheses.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.sEquivalent_isMetabolicSeifertMatrix_iff` and
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.isAlgebraicallySlice_iff_isMetabolicSeifertMatrix`:
  `S`-equivalence invariance of metabolicity and algebraic sliceness over `ℤ`.

## References

- J. Levine, *Knot cobordism groups in codimension two*, Comment. Math. Helv. **44** (1969),
  229–244.
- J. Levine, *Invariants of knot cobordism*, Invent. Math. **8** (1969), 98–110.
- W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics **175**,
  Springer, 1997, Chapter 8.
-/

public section

open Matrix
open TauCeti.KnotTheory

namespace PaperLib.KnotTheory.ConcordanceUnknotLegend

/-! ### 1. PID Metabolic Characterization and Block Orthogonal Sums -/
section MetabolicAndKnot
variable {R ι : Type*}

/-- Over a PID `R`, `V` is metabolic iff `ι → R` splits as `H ⊕ K` with `2 * finrank H = |ι|`
and `H` isotropic for `(x, y) ↦ x ⬝ᵥ V *ᵥ y`. -/
theorem isMetabolicSeifertMatrix_iff_exists_metabolizer [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Fintype ι] (V : Matrix ι ι R) :
    IsMetabolicSeifertMatrix V ↔ ∃ H K : Submodule R (ι → R), IsCompl H K ∧
      2 * Module.finrank R H = Fintype.card ι ∧ ∀ x ∈ H, ∀ y ∈ H, x ⬝ᵥ V *ᵥ y = 0 := by
  have hsum (H K : Submodule R (ι → R)) (hHK : IsCompl H K) :
      Module.finrank R H + Module.finrank R K = Fintype.card ι := by
    have : Module.Free R H := inferInstance; have : Module.Finite R H := inferInstance
    have : Module.Free R K := inferInstance; have : Module.Finite R K := inferInstance
    exact (Module.finrank_prod.symm.trans (Submodule.prodEquivOfIsCompl H K hHK).finrank_eq).trans
      (Module.finrank_fintype_fun_eq_card R)
  rw [isMetabolicSeifertMatrix_iff_exists_isCompl_metabolizer]
  exact ⟨fun ⟨H, K, hHK, _, hiso⟩ ↦ have := hsum H K hHK; ⟨H, K, hHK, by omega, hiso⟩,
    fun ⟨H, K, hHK, _, hiso⟩ ↦ have := hsum H K hHK; ⟨H, K, hHK, by omega, hiso⟩⟩

/-- Every integral square matrix with `(V - Vᵀ).det ≠ 0` has even size. -/
theorem even_card_of_det_sub_transpose_ne_zero [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℤ}
    (hdet : (V - Vᵀ).det ≠ 0) : Even (Fintype.card ι) := by
  by_contra hodd
  exact hdet (det_seifertIntersection_eq_zero_of_odd V (Nat.not_even_iff_odd.mp hodd))

/-- Over `ℤ`, orthogonal block sum preserves and reflects `IsKnotSeifertMatrix`. -/
@[grind =] theorem isKnotSeifertMatrix_fromBlocks_zero_int_iff [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (V : Matrix ι ι ℤ) (W : Matrix κ κ ℤ) :
    IsKnotSeifertMatrix (Matrix.fromBlocks V 0 0 W) ↔
      IsKnotSeifertMatrix V ∧ IsKnotSeifertMatrix W := by
  rw [isKnotSeifertMatrix_int_iff_isUnit, isKnotSeifertMatrix_int_iff_isUnit,
    isKnotSeifertMatrix_int_iff_isUnit, show fromBlocks V 0 0 W - (fromBlocks V 0 0 W)ᵀ =
      fromBlocks (V - Vᵀ) 0 0 (W - Wᵀ) by ext (i | i) (j | j) <;> simp,
    det_fromBlocks_zero₂₁, IsUnit.mul_iff]

end MetabolicAndKnot

/-! ### 2. Enlargement Reduction and S-Equivalence Invariance -/
section SaturationAndSEquivalence
open Module (finrank)

private lemma exists_finrank_le_subspace {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [FiniteDimensional 𝕜 E] {W : Submodule 𝕜 E} {g : ℕ} (hg : g ≤ finrank 𝕜 W) :
    ∃ L : Submodule 𝕜 E, L ≤ W ∧ finrank 𝕜 L = g := by
  let b := Module.finBasis 𝕜 W; let f (i : Fin g) : E := b (Fin.castLE hg i)
  have hli : LinearIndependent 𝕜 f := (b.linearIndependent.comp _ (Fin.castLE_injective hg)).map'
    W.subtype (Submodule.ker_subtype W)
  exact ⟨Submodule.span 𝕜 (Set.range f), Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact
    (b (Fin.castLE hg i)).2), by rw [finrank_span_eq_card hli]; simp⟩

private lemma isMetabolicSeifertMatrix_of_enlargeColumn_int {ι : Type*} [Finite ι]
    {V : Matrix ι ι ℤ} {ξ : ι → ℤ} (h : IsMetabolicSeifertMatrix (enlargeColumn V ξ)) :
    IsMetabolicSeifertMatrix V := by
  cases nonempty_fintype ι
  have hQ : IsMetabolicSeifertMatrix ((enlargeColumn V ξ).map (Int.castRingHom ℚ)) :=
    (KnotTheory.ConcordanceTorusVassiliev.isMetabolicSeifertMatrix_iff_map_rat _).mp h
  obtain ⟨H', hcard', hisoH'⟩ :=
    (KnotTheory.ConcordanceTorusVassiliev.isMetabolicSeifertMatrix_iff_exists_halfRank_isotropic
      _).mp hQ
  rw [Fintype.card_sum, Fintype.card_fin] at hcard'
  let g : ℕ := finrank ℚ H' - 1
  have hdimH' : finrank ℚ H' = g + 1 := by omega
  have hcard : Fintype.card ι = 2 * g := by omega
  let coordA : (ι ⊕ Fin 2 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj (Sum.inr 0)
  let piL : (ι ⊕ Fin 2 → ℚ) →ₗ[ℚ] (ι → ℚ) :=
    ⟨⟨fun v i ↦ v (.inl i), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let K1 : Submodule ℚ (ι ⊕ Fin 2 → ℚ) := H' ⊓ LinearMap.ker coordA
  have hK1_iso : ∀ v ∈ K1, ∀ w ∈ K1,
      piL v ⬝ᵥ (V.map (Int.castRingHom ℚ)) *ᵥ piL w = 0 := fun v hv w hw ↦
    (by have hv0 : v (Sum.inr 0) = 0 := hv.2; have hw0 : w (Sum.inr 0) = 0 := hw.2
        simp only [dotProduct, mulVec, Matrix.map_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          enlargeColumn_apply_inl_inl, enlargeColumn_apply_inl_inr_one, enlargeColumn_apply_inr_inl,
          enlargeColumn_apply_inr_zero_inr_one, enlargeColumn_apply_inr_one_inr_one,
          Int.coe_castRingHom, Int.cast_zero, Int.cast_one, zero_mul, one_mul, mul_zero, hv0, hw0,
          Finset.sum_const_zero, add_zero, zero_add]; rfl :
      v ⬝ᵥ ((enlargeColumn V ξ).map (Int.castRingHom ℚ)) *ᵥ w =
      piL v ⬝ᵥ (V.map (Int.castRingHom ℚ)) *ᵥ piL w).symm.trans (hisoH' v hv.1 w hw.1)
  have hK1_dim : g ≤ finrank ℚ K1 := by
    let fA : H' →ₗ[ℚ] ℚ := coordA.comp H'.subtype
    have hrank_fA : finrank ℚ (LinearMap.range fA) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range fA)
    have hsum := LinearMap.finrank_range_add_finrank_ker fA
    have hker_dim : finrank ℚ (LinearMap.ker fA) = finrank ℚ K1 := by
      rw [show LinearMap.ker fA = K1.comap H'.subtype by ext ⟨x, hx⟩; simp [fA, K1],
        ← Submodule.finrank_map_subtype_eq H' _,
        Submodule.map_comap_eq_of_le ((Submodule.range_subtype H').symm ▸ (inf_le_left : K1 ≤ H'))]
    rw [hker_dim, hdimH'] at hsum; omega
  have hg_le_proj : g ≤ finrank ℚ (K1.map piL) := by
    let pRes : K1 →ₗ[ℚ] (ι → ℚ) := piL.comp K1.subtype
    have hsum := LinearMap.finrank_range_add_finrank_ker pRes
    rw [show LinearMap.range pRes = K1.map piL by ext y; simp [pRes, Submodule.mem_map]] at hsum
    by_cases hker0 : LinearMap.ker pRes = ⊥
    · rw [show finrank ℚ (LinearMap.ker pRes) = 0 by rw [hker0, finrank_bot]] at hsum; omega
    · rw [← ne_eq, Submodule.ne_bot_iff] at hker0; obtain ⟨⟨v0, hv0⟩, hv0_pi, hv0_ne⟩ := hker0
      have hv0_b : v0 (Sum.inr 1) ≠ 0 := fun hb0 ↦ hv0_ne (Subtype.ext <| funext fun k ↦ by
        change v0 k = 0; rcases k with i | j; · exact congrFun hv0_pi i
        · fin_cases j <;> [exact hv0.2; exact hb0])
      have hK1_eq : K1 = H' := le_antisymm inf_le_left fun w hw ↦ ⟨hw, by
        have hpi : ∀ j : ι, v0 (Sum.inl j) = 0 := fun j ↦ congrFun hv0_pi j
        have ha0 : v0 (Sum.inr 0) = 0 := hv0.2
        have hmul : w ⬝ᵥ ((enlargeColumn V ξ).map (Int.castRingHom ℚ)) *ᵥ v0 =
            w (Sum.inr 0) * v0 (Sum.inr 1) := by
          simp [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, hpi, ha0]
        exact (mul_eq_zero.mp (hmul ▸ hisoH' w hw v0 hv0.1)).resolve_right hv0_b⟩
      have hker_le : finrank ℚ (LinearMap.ker pRes) ≤ 1 := by
        let bRes : LinearMap.ker pRes →ₗ[ℚ] ℚ :=
          (LinearMap.proj (Sum.inr 1)).comp (K1.subtype.comp (LinearMap.ker pRes).subtype)
        have hb_inj : Function.Injective bRes := fun ⟨⟨_, hxK⟩, hxKer⟩ ⟨⟨_, hyK⟩, hyKer⟩ hxy ↦
          Subtype.ext <| Subtype.ext <| funext fun k ↦ match k with
          | Sum.inl i => (congrFun hxKer i).trans (congrFun hyKer i).symm
          | Sum.inr j => by fin_cases j <;> [exact hxK.2.trans hyK.2.symm; exact hxy]
        simpa using LinearMap.finrank_le_finrank_of_injective hb_inj
      have hK1_full : finrank ℚ K1 = g + 1 := hK1_eq ▸ hdimH'; omega
  obtain ⟨W, hW_le, hW_dim⟩ := exists_finrank_le_subspace hg_le_proj
  refine (KnotTheory.ConcordanceTorusVassiliev.isMetabolicSeifertMatrix_iff_map_rat V).mpr
    ((KnotTheory.ConcordanceTorusVassiliev.isMetabolicSeifertMatrix_iff_exists_halfRank_isotropic
      _).mpr ⟨W, by rw [hcard, hW_dim], fun x hx y hy ↦ ?_⟩)
  obtain ⟨vx, hvx, rfl⟩ := Submodule.mem_map.mp (hW_le hx)
  obtain ⟨vy, hvy, rfl⟩ := Submodule.mem_map.mp (hW_le hy)
  exact hK1_iso vx hvx vy hvy

/-- Elementary column enlargement preserves and reflects metabolicity of integer matrices. -/
@[simp, grind =] theorem isMetabolicSeifertMatrix_enlargeColumn_int_iff {ι : Type*} [Finite ι]
    (V : Matrix ι ι ℤ) (ξ : ι → ℤ) :
    IsMetabolicSeifertMatrix (enlargeColumn V ξ) ↔ IsMetabolicSeifertMatrix V :=
  ⟨isMetabolicSeifertMatrix_of_enlargeColumn_int, fun h ↦ h.enlargeColumn ξ⟩

/-- Elementary row enlargement preserves and reflects metabolicity of integer matrices. -/
@[simp, grind =] theorem isMetabolicSeifertMatrix_enlargeRow_int_iff {ι : Type*} [Finite ι]
    (V : Matrix ι ι ℤ) (η : ι → ℤ) :
    IsMetabolicSeifertMatrix (enlargeRow V η) ↔ IsMetabolicSeifertMatrix V := by
  rw [enlargeRow_def, isMetabolicSeifertMatrix_transpose_iff,
    isMetabolicSeifertMatrix_enlargeColumn_int_iff, isMetabolicSeifertMatrix_transpose_iff]

/-- Canonically reindexed column enlargement preserves and reflects metabolicity over `ℤ`. -/
@[simp, grind =] theorem isMetabolicSeifertMatrix_enlargeColumnFin_int_iff {n : ℕ}
    (V : Matrix (Fin n) (Fin n) ℤ) (ξ : Fin n → ℤ) :
    IsMetabolicSeifertMatrix (enlargeColumnFin V ξ) ↔ IsMetabolicSeifertMatrix V := by
  rw [enlargeColumnFin_def, isMetabolicSeifertMatrix_submatrix_equiv_iff]
  exact isMetabolicSeifertMatrix_enlargeColumn_int_iff V ξ

/-- Canonically reindexed row enlargement preserves and reflects metabolicity over `ℤ`. -/
@[simp, grind =] theorem isMetabolicSeifertMatrix_enlargeRowFin_int_iff {n : ℕ}
    (V : Matrix (Fin n) (Fin n) ℤ) (η : Fin n → ℤ) :
    IsMetabolicSeifertMatrix (enlargeRowFin V η) ↔ IsMetabolicSeifertMatrix V := by
  rw [enlargeRowFin_def, isMetabolicSeifertMatrix_submatrix_equiv_iff]
  exact isMetabolicSeifertMatrix_enlargeRow_int_iff V η

/-- S-equivalence preserves and reflects metabolicity of integral square matrices. -/
theorem sEquivalent_isMetabolicSeifertMatrix_iff {X Y : IntegralSquareMatrix}
    (h : IntegralSquareMatrix.SEquivalent X Y) :
    IsMetabolicSeifertMatrix X.2 ↔ IsMetabolicSeifertMatrix Y.2 := by
  refine IntegralSquareMatrix.SEquivalent.induction
    (motive := fun A B ↦ IsMetabolicSeifertMatrix A.2 ↔ IsMetabolicSeifertMatrix B.2)
    ?_ (fun _ ↦ Iff.rfl) (fun _ ih ↦ ih.symm) (fun _ _ ih1 ih2 ↦ ih1.trans ih2) h
  intro _ _ hmove; cases hmove with
  | congr _ _ hP => simp only [isMetabolicSeifertMatrix_congr_iff hP]
  | enlargeColumn V ξ => exact (isMetabolicSeifertMatrix_enlargeColumnFin_int_iff V ξ).symm
  | enlargeRow V η => exact (isMetabolicSeifertMatrix_enlargeRowFin_int_iff V η).symm

/-- An integral square matrix is algebraically slice if and only if it is metabolic. -/
theorem isAlgebraicallySlice_iff_isMetabolicSeifertMatrix (X : IntegralSquareMatrix) :
    IntegralSquareMatrix.IsAlgebraicallySlice X ↔ IsMetabolicSeifertMatrix X.2 :=
  ⟨fun ⟨_, hXY, hY⟩ ↦ (sEquivalent_isMetabolicSeifertMatrix_iff hXY).mpr hY,
    fun hX ↦ ⟨X, IntegralSquareMatrix.SEquivalent.refl X, hX⟩⟩

end SaturationAndSEquivalence

end PaperLib.KnotTheory.ConcordanceUnknotLegend


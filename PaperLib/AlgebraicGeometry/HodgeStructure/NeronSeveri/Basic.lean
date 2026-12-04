module

public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.Polarization
public import PaperLib.LinearAlgebra.HodgeStructure.Level
public import PaperLib.LinearAlgebra.HodgeStructure.TypedMorphism

/-!
# Algebraic Hodge Substructures, Generalized Picard Rank, and Ample Hodge Pairings

This module formalizes the rational algebraic (or Néron–Severi) Hodge substructure `Hg^p(H)`,
generalized Picard-type Hodge ranks `ρ_p(H)`, the Lefschetz–Picard dimension bound
`ρ_p(H) ≤ h^{p, p}(H)` with its exact equality criterion, the primitive orthogonal Hodge
substructure `ℓ^⊥`, and the ample Hodge pairing predicate
`PaperLib.AlgebraicGeometry.HodgeStructure.IsAmpleHodgePairing`.

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.AlgebraicGeometry.HodgeStructure.algebraicSubstructure`,
  `PaperLib.AlgebraicGeometry.HodgeStructure.picardRank`,
  `PaperLib.AlgebraicGeometry.HodgeStructure.WC_le_piece_iff_le_algebraicSubstructure`,
  `PaperLib.AlgebraicGeometry.HodgeStructure.WC_le_piece_iff_hodgeLevel_eq_zero`,
  `PaperLib.AlgebraicGeometry.HodgeStructure.le_algebraicSubstructure_iff_hodgeLevel_eq_zero`,
  `PaperLib.AlgebraicGeometry.HodgeStructure.finrank_algebraicSubstructure_WC`,
  `PaperLib.AlgebraicGeometry.HodgeStructure.picardRank_le_hodgeNumber`,
  `PaperLib.AlgebraicGeometry.HodgeStructure.picardRank_eq_hodgeNumber_iff`: the maximal
  level-zero rational Hodge substructure cut out by `rationalHodgeClasses`, generalized Picard
  rank `ρ_p(H)`, and the Lefschetz–Picard bound `ρ_p(H) ≤ h^{p, p}(H)`.
* `PaperLib.AlgebraicGeometry.HodgeStructure.ratBilinFormToComplex_im_eq_zero_of_mem_realPoints`,
  `PaperLib.AlgebraicGeometry.HodgeStructure.ratBilinFormToComplex_eq_re_of_mem_realPoints`,
  `PaperLib.AlgebraicGeometry.HodgeStructure.piece_le_complex_orthogonal_of_le_piece`,
  `PaperLib.AlgebraicGeometry.HodgeStructure.isSubstructure_complex_orthogonal_of_le_piece`,
  `PaperLib.AlgebraicGeometry.HodgeStructure.rationalToComplexSubmodule_orthogonal_eq_of_isCompl`:
  reality and Hodge-piece orthogonality of complexified rational bilinear forms.
* `PaperLib.AlgebraicGeometry.HodgeStructure.primitiveOrthogonalSubstructure`,
  `isCompl_span_singleton_primitiveOrthogonalSubstructure_WQ`,
  `isCompl_span_singleton_primitiveOrthogonalSubstructure_WC`,
  `PaperLib.AlgebraicGeometry.HodgeStructure.IsAmpleHodgePairing`,
  `PaperLib.AlgebraicGeometry.HodgeStructure.isAmpleHodgePairing_iff`: primitive orthogonal
  substructure `ℓ^⊥` and the ample Hodge pairing predicate in even weight `n = 2 * p`.

## References

* P. Deligne, *Théorie de Hodge : II*, Publ. Math. IHÉS **40** (1971), 5–57,
  `doi:10.1007/bf02684692`.
* D. Huybrechts, *Lectures on K3 Surfaces*, Cambridge University Press (2016),
  `doi:10.1017/cbo9781316594193`.
* C. Voisin, *Hodge Theory and Complex Algebraic Geometry I*, Cambridge University Press (2002),
  `doi:10.1017/cbo9780511615344`.
-/

public section

open scoped TensorProduct

namespace PaperLib.AlgebraicGeometry.HodgeStructure

open TauCeti TauCeti.Hodge

universe u v w

/-! ### Algebraic Hodge substructure, generalized Picard rank, and Lefschetz–Picard bound -/

section AlgebraicSubstructure

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}

/-- The complexification of `rationalHodgeClasses hℚ hℂ hs p` is contained in `hs.piece p`. -/
theorem rationalToComplexSubmodule_rationalHodgeClasses_le_piece
    (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ) {n p : ℤ}
    (hs : HodgeStructure hℂ n) :
    rationalToComplexSubmodule hℚ hℂ (rationalHodgeClasses hℚ hℂ hs p) ≤ hs.piece p := by
  rw [rationalToComplexSubmodule_eq_span]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, hv, rfl⟩
  dsimp only
  rw [rationalToComplexLinearEquiv_one_tmul]
  exact (mem_rationalHodgeClasses_iff hℚ hℂ hs p v).mp hv

/-- **The algebraic (or Néron–Severi) rational Hodge substructure** `Hg^p(H)` at index `p` of a
pure Hodge structure `hs` (of type `(p, p)` when `n = 2 * p`): the rational Hodge class subspace
`rationalHodgeClasses hℚ hℂ hs p` packaged as a `RationalHodgeSubstructure`. -/
noncomputable def algebraicSubstructure (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : HodgeStructure hℂ n) (p : ℤ) :
    RationalHodgeSubstructure hℚ hs where
  WQ := rationalHodgeClasses hℚ hℂ hs p
  hodge_spanning := by
    have hle := rationalToComplexSubmodule_rationalHodgeClasses_le_piece hℚ hℂ hs (p := p)
    refine le_antisymm ?_ (iSup_le fun _ ↦ inf_le_left)
    exact (inf_eq_left.mpr hle).symm.le.trans
      (le_iSup (fun q ↦
        rationalToComplexSubmodule hℚ hℂ (rationalHodgeClasses hℚ hℂ hs p) ⊓ hs.piece q) p)

/-- The rational subspace of `algebraicSubstructure hℚ hℂ hs p` is
`rationalHodgeClasses hℚ hℂ hs p`. -/
@[simp, grind =]
theorem algebraicSubstructure_WQ (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : HodgeStructure hℂ n) (p : ℤ) :
    (algebraicSubstructure hℚ hℂ hs p).WQ = rationalHodgeClasses hℚ hℂ hs p := by
  rfl

/-- Membership criterion for `(algebraicSubstructure hℚ hℂ hs p).WQ`. -/
@[grind =]
theorem mem_algebraicSubstructure_WQ_iff {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    {n p : ℤ} {hs : HodgeStructure hℂ n} {v : Vℚ} :
    v ∈ (algebraicSubstructure hℚ hℂ hs p).WQ ↔ v ∈ rationalHodgeClasses hℚ hℂ hs p := by
  rfl

/-- The complexification of `algebraicSubstructure hℚ hℂ hs p` is contained in `hs.piece p`. -/
theorem algebraicSubstructure_WC_le_piece (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : HodgeStructure hℂ n) (p : ℤ) :
    (algebraicSubstructure hℚ hℂ hs p).WC ≤ hs.piece p := by
  rw [RationalHodgeSubstructure.WC_def, algebraicSubstructure_WQ]
  exact rationalToComplexSubmodule_rationalHodgeClasses_le_piece hℚ hℂ hs

/-- The intersection `(algebraicSubstructure hℚ hℂ hs p).WC ⊓ hs.piece p` equals
`(algebraicSubstructure hℚ hℂ hs p).WC`. -/
@[simp]
theorem algebraicSubstructure_WC_inf_piece_self (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ} (hs : HodgeStructure hℂ n) (p : ℤ) :
    (algebraicSubstructure hℚ hℂ hs p).WC ⊓ hs.piece p =
      (algebraicSubstructure hℚ hℂ hs p).WC :=
  inf_eq_left.mpr (algebraicSubstructure_WC_le_piece hℚ hℂ hs p)

/-- For `q ≠ p`, `(algebraicSubstructure hℚ hℂ hs p).WC` meets `hs.piece q` trivially. -/
@[simp]
theorem algebraicSubstructure_WC_inf_piece_of_ne (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) {n p q : ℤ} (hs : HodgeStructure hℂ n)
    (hqp : q ≠ p) :
    (algebraicSubstructure hℚ hℂ hs p).WC ⊓ hs.piece q = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x ⟨hxA, hxq⟩ ↦ ?_
  have hxp := algebraicSubstructure_WC_le_piece hℚ hℂ hs p hxA
  rw [← hs.proj_apply_of_mem hxp, hs.proj_apply_eq_zero_of_mem_of_ne hxq hqp]

/-- **Maximality of the algebraic substructure.** For any pure Hodge structure `hs`, a rational
Hodge substructure `U` satisfies `U.WC ≤ hs.piece p` if and only if
`U ≤ algebraicSubstructure hℚ hℂ hs p`. -/
theorem WC_le_piece_iff_le_algebraicSubstructure {hℚ : IsBaseChange ℚ ιℚ}
    {hℂ : IsBaseChange ℂ ιℂ} {n p : ℤ} {hs : HodgeStructure hℂ n}
    (U : RationalHodgeSubstructure hℚ hs) :
    U.WC ≤ hs.piece p ↔ U ≤ algebraicSubstructure hℚ hℂ hs p := by
  refine ⟨fun hU ↦ ?_, fun hle ↦ ?_⟩
  · rw [RationalHodgeSubstructure.le_def, algebraicSubstructure_WQ]
    intro u hu
    rw [mem_rationalHodgeClasses_iff, ← rationalToComplexLinearEquiv_one_tmul hℚ hℂ]
    exact hU (U.WC_def.symm ▸ rationalToComplexLinearEquiv_one_tmul_mem hℚ hℂ hu)
  · rw [U.WC_def]
    exact (rationalToComplexSubmodule_mono hℚ hℂ hle).trans
      ((algebraicSubstructure hℚ hℂ hs p).WC_def ▸
        algebraicSubstructure_WC_le_piece hℚ hℂ hs p)

/-- **Level-`0` characterization of algebraic substructures.** For a pure Hodge structure `hs` of
weight `n = 2 * p`, a rational Hodge substructure `U` satisfies `U.WC ≤ hs.piece p` if and only if
its induced Hodge structure has Hodge level `0`. -/
theorem WC_le_piece_iff_hodgeLevel_eq_zero {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    {n p : ℤ} {hs : HodgeStructure hℂ n} (hn : n = 2 * p)
    (U : RationalHodgeSubstructure hℚ hs) :
    U.WC ≤ hs.piece p ↔ U.hodgeStructure.hodgeLevel = 0 := by
  rw [U.hodgeStructure.hodgeLevel_eq_zero_iff]
  refine ⟨fun hU q hq ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp
      (U.hodgeStructure.mem_hodgeSupport_iff.mp hq)
    rw [U.hodgeStructure_piece, Submodule.mem_comap, Submodule.coe_subtype] at hy
    by_contra hqp
    have hne : q ≠ p := fun heq ↦ hqp (by omega)
    have hyU : (y : Vℂ) ∈ U.WC := by rw [U.WC_def]; exact y.2
    have hy0' : (y : Vℂ) = 0 := by
      rw [← hs.proj_apply_of_mem (hU hyU), hs.proj_apply_eq_zero_of_mem_of_ne hy hne]
    exact hy0 (Subtype.ext hy0')
  · rw [U.WC_eq_iSup_inf_piece]
    refine iSup_le fun q z hz ↦ ?_
    rcases eq_or_ne q p with rfl | hqp
    · exact hz.2
    · by_cases hz0 : z = 0
      · rw [hz0]; exact (hs.piece p).zero_mem
      · have hq_mem : q ∈ U.hodgeStructure.hodgeSupport := by
          rw [U.hodgeStructure.mem_hodgeSupport_iff, Submodule.ne_bot_iff]
          exact ⟨⟨z, U.WC_def ▸ hz.1⟩, by simpa [U.hodgeStructure_piece] using hz.2,
            Subtype.coe_ne_coe.mp hz0⟩
        have h2q := h0 q hq_mem
        omega

/-- A rational Hodge substructure `U` of an even-weight structure `hs` (`n = 2 * p`) is contained
in `algebraicSubstructure hℚ hℂ hs p` if and only if `U.hodgeStructure.hodgeLevel = 0`. -/
theorem le_algebraicSubstructure_iff_hodgeLevel_eq_zero {hℚ : IsBaseChange ℚ ιℚ}
    {hℂ : IsBaseChange ℂ ιℂ} {n p : ℤ} {hs : HodgeStructure hℂ n} (hn : n = 2 * p)
    (U : RationalHodgeSubstructure hℚ hs) :
    U ≤ algebraicSubstructure hℚ hℂ hs p ↔ U.hodgeStructure.hodgeLevel = 0 :=
  (WC_le_piece_iff_le_algebraicSubstructure U).symm.trans
    (WC_le_piece_iff_hodgeLevel_eq_zero hn U)

/-- **The `p`-th Picard-type Hodge rank** `ρ_p(H) = dim_ℚ Hg^p(H)` of a pure Hodge structure (the
Picard number when `p = 1`).

Following `TauCeti.Hodge.HodgeStructureOn.hodgeNumber` and `Module.finrank`, dimension-comparison
statements such as `picardRank_le_hodgeNumber` assume `[FiniteDimensional ℚ Vℚ]` explicitly. -/
noncomputable def picardRank (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : HodgeStructure hℂ n) (p : ℤ) : ℕ :=
  Module.finrank ℚ (rationalHodgeClasses hℚ hℂ hs p)

/-- Unfolding identity for `picardRank`. -/
theorem picardRank_def (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : HodgeStructure hℂ n) (p : ℤ) :
    picardRank hℚ hℂ hs p = Module.finrank ℚ (rationalHodgeClasses hℚ hℂ hs p) := by
  rfl

private theorem finrank_rationalToComplexSubmodule (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (W : Submodule ℚ Vℚ) :
    Module.finrank ℂ (rationalToComplexSubmodule hℚ hℂ W) = Module.finrank ℚ W := by
  rw [← (rationalToComplexSubmoduleEquiv hℚ hℂ W).finrank_eq, Module.finrank_baseChange]

/-- The complex dimension of `(algebraicSubstructure hℚ hℂ hs p).WC` equals
`picardRank hℚ hℂ hs p`. -/
theorem finrank_algebraicSubstructure_WC (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : HodgeStructure hℂ n) (p : ℤ) :
    Module.finrank ℂ (algebraicSubstructure hℚ hℂ hs p).WC = picardRank hℚ hℂ hs p := by
  rw [RationalHodgeSubstructure.WC_def, algebraicSubstructure_WQ,
    finrank_rationalToComplexSubmodule, picardRank_def]

/-- **The Lefschetz–Picard bound**: on a finite-dimensional rational vector space `Vℚ`,
`picardRank hℚ hℂ hs p ≤ hs.hodgeNumber p`. -/
theorem picardRank_le_hodgeNumber (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} [FiniteDimensional ℚ Vℚ] (hs : HodgeStructure hℂ n) (p : ℤ) :
    picardRank hℚ hℂ hs p ≤ hs.hodgeNumber p := by
  have : FiniteDimensional ℂ Vℂ :=
    Module.Finite.equiv (rationalToComplexLinearEquiv hℚ hℂ)
  rw [picardRank_def, ← finrank_rationalToComplexSubmodule hℚ hℂ, hs.hodgeNumber_def]
  exact Submodule.finrank_mono (rationalToComplexSubmodule_rationalHodgeClasses_le_piece hℚ hℂ hs)

/-- **Equality criterion in the Lefschetz–Picard bound**: over finite-dimensional `Vℚ`,
`picardRank hℚ hℂ hs p = hs.hodgeNumber p` if and only if
`(algebraicSubstructure hℚ hℂ hs p).WC = hs.piece p`. -/
theorem picardRank_eq_hodgeNumber_iff (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} [FiniteDimensional ℚ Vℚ] (hs : HodgeStructure hℂ n) (p : ℤ) :
    picardRank hℚ hℂ hs p = hs.hodgeNumber p ↔
      (algebraicSubstructure hℚ hℂ hs p).WC = hs.piece p := by
  have : FiniteDimensional ℂ Vℂ :=
    Module.Finite.equiv (rationalToComplexLinearEquiv hℚ hℂ)
  rw [← finrank_algebraicSubstructure_WC hℚ hℂ hs p, hs.hodgeNumber_def]
  exact ⟨fun h ↦ Submodule.eq_of_le_of_finrank_eq
      (algebraicSubstructure_WC_le_piece hℚ hℂ hs p) h,
    fun h ↦ by rw [h]⟩

end AlgebraicSubstructure

/-! ### Primitive orthogonal Hodge substructures and ample Hodge pairings -/

section AmpleHodgePairing

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}

/-- Complexified rational bilinear pairings take real values (`im = 0`) on vectors fixed by
lattice conjugation (`realPoints (latticeConj hℂ)`). -/
theorem ratBilinFormToComplex_im_eq_zero_of_mem_realPoints (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (Q : LinearMap.BilinForm ℚ Vℚ) {x y : Vℂ}
    (hx : x ∈ realPoints (latticeConj hℂ)) (hy : y ∈ realPoints (latticeConj hℂ)) :
    (ratBilinFormToComplex hℚ hℂ Q x y).im = 0 := by
  have hconj := ratBilinFormToComplex_latticeConj hℚ hℂ Q x y
  rw [mem_realPoints.mp hx, mem_realPoints.mp hy] at hconj
  exact Complex.conj_eq_iff_im.mp hconj.symm

/-- Any complexified rational bilinear pairing evaluated on two vectors fixed by `latticeConj hℂ`
equals the cast of its real part. -/
theorem ratBilinFormToComplex_eq_re_of_mem_realPoints (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (Q : LinearMap.BilinForm ℚ Vℚ) {x y : Vℂ}
    (hx : x ∈ realPoints (latticeConj hℂ)) (hy : y ∈ realPoints (latticeConj hℂ)) :
    ratBilinFormToComplex hℚ hℂ Q x y = ((ratBilinFormToComplex hℚ hℂ Q x y).re : ℂ) :=
  Complex.ext rfl (by
    simpa using ratBilinFormToComplex_im_eq_zero_of_mem_realPoints hℚ hℂ Q hx hy)

/-- The complexification of the rational line `ℚ ∙ ℓ` is the complex line spanned by
`rationalToComplexMap hℚ ιℂ ℓ`. -/
theorem rationalToComplexSubmodule_span_singleton (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (ℓ : Vℚ) :
    rationalToComplexSubmodule hℚ hℂ (ℚ ∙ ℓ) = ℂ ∙ rationalToComplexMap hℚ ιℂ ℓ := by
  refine le_antisymm ?_ ?_
  · rw [rationalToComplexSubmodule_eq_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hq : (1 : ℂ) ⊗ₜ[ℚ] (q • ℓ) = (q : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] ℓ) := by
      rw [TensorProduct.tmul_smul, ← algebraMap_smul ℂ q]
      rfl
    rw [hq, map_smul, rationalToComplexLinearEquiv_one_tmul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem, ← rationalToComplexLinearEquiv_one_tmul hℚ hℂ]
    exact rationalToComplexLinearEquiv_one_tmul_mem hℚ hℂ (Submodule.mem_span_singleton_self ℓ)

private theorem ratBilinFormToComplex_orthogonal_conjF (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ} {hs : HodgeStructure hℂ n}
    {Q : LinearMap.BilinForm ℚ Vℚ}
    (hQorth : ∀ q, ∀ x ∈ hs.F q, ∀ y ∈ hs.F (n + 1 - q), ratBilinFormToComplex hℚ hℂ Q x y = 0)
    (q : ℤ) {x y : Vℂ} (hx : x ∈ hs.conjF q) (hy : y ∈ hs.conjF (n + 1 - q)) :
    ratBilinFormToComplex hℚ hℂ Q x y = 0 := by
  have hx' : latticeConj hℂ x ∈ hs.F q := by simpa using (hs.mem_conjF_iff q x).mp hx
  have hy' : latticeConj hℂ y ∈ hs.F (n + 1 - q) := by
    simpa using (hs.mem_conjF_iff (n + 1 - q) y).mp hy
  have h0 := hQorth q _ hx' _ hy'
  rw [ratBilinFormToComplex_latticeConj] at h0
  simpa using congrArg (starRingEnd ℂ) h0

private theorem ratBilinFormToComplex_orthogonal_piece_of_ne (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) {n p q : ℤ} {hs : HodgeStructure hℂ n} (hn : n = 2 * p)
    {Q : LinearMap.BilinForm ℚ Vℚ}
    (hQorth : ∀ r, ∀ x ∈ hs.F r, ∀ y ∈ hs.F (n + 1 - r), ratBilinFormToComplex hℚ hℂ Q x y = 0)
    (hqp : q ≠ p) {x y : Vℂ} (hx : x ∈ hs.piece p) (hy : y ∈ hs.piece q) :
    ratBilinFormToComplex hℚ hℂ Q x y = 0 := by
  rcases lt_or_gt_of_ne hqp with hlt | hgt
  · exact ratBilinFormToComplex_orthogonal_conjF hℚ hℂ hQorth (n - p)
      (hs.piece_le_conjF p hx) (hs.conjF_antitone (by omega) (hs.piece_le_conjF q hy))
  · exact hQorth p x (hs.piece_le_F p hx) y (hs.F_antitone (by omega) (hs.piece_le_F q hy))

/-- Under a rational bilinear form `Q` satisfying the first Hodge–Riemann orthogonality relation
in weight `n = 2 * p`, every Hodge component `hs.piece q` with `q ≠ p` lies in the
`Qℂ`-orthogonal complement of any subspace `A ≤ hs.piece p`. -/
theorem piece_le_complex_orthogonal_of_le_piece (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) {n p q : ℤ} {hs : HodgeStructure hℂ n} (hn : n = 2 * p)
    {Q : LinearMap.BilinForm ℚ Vℚ}
    (hQorth : ∀ r, ∀ x ∈ hs.F r, ∀ y ∈ hs.F (n + 1 - r), ratBilinFormToComplex hℚ hℂ Q x y = 0)
    {A : Submodule ℂ Vℂ} (hA : A ≤ hs.piece p) (hqp : q ≠ p) :
    hs.piece q ≤ (ratBilinFormToComplex hℚ hℂ Q).orthogonal A :=
  fun _ hy _ hx ↦ ratBilinFormToComplex_orthogonal_piece_of_ne hℚ hℂ hn hQorth hqp (hA hx) hy

/-- Under a rational bilinear form `Q` satisfying the first Hodge–Riemann orthogonality relation
in weight `n = 2 * p`, the `Qℂ`-orthogonal complement of any conjugation-invariant subspace
`A ≤ hs.piece p` is a complex Hodge substructure of `hs`. -/
theorem isSubstructure_complex_orthogonal_of_le_piece (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) {n p : ℤ} {hs : HodgeStructure hℂ n} (hn : n = 2 * p)
    {Q : LinearMap.BilinForm ℚ Vℚ}
    (hQorth : ∀ r, ∀ x ∈ hs.F r, ∀ y ∈ hs.F (n + 1 - r), ratBilinFormToComplex hℚ hℂ Q x y = 0)
    {A : Submodule ℂ Vℂ} (hA : A ≤ hs.piece p) (hAconj : ∀ x ∈ A, latticeConj hℂ x ∈ A) :
    hs.IsSubstructure ((ratBilinFormToComplex hℚ hℂ Q).orthogonal A) := by
  refine hs.isSubstructure_of_proj_mem (fun z hz x hx ↦ ?_) (fun q z hz x hx ↦ ?_)
  · rw [latticeConjugation_toEquiv_apply]
    have hx' : latticeConj hℂ x ∈ A := hAconj x hx
    have h0 : ratBilinFormToComplex hℚ hℂ Q (latticeConj hℂ x) z = 0 := hz _ hx'
    have hconj := ratBilinFormToComplex_latticeConj hℚ hℂ Q (latticeConj hℂ x) z
    rw [latticeConj_apply_apply, h0, map_zero] at hconj
    exact hconj
  · rcases eq_or_ne q p with hqp | hqp
    · rw [hqp]
      have hcomp : (ratBilinFormToComplex hℚ hℂ Q x) ∘ₗ hs.proj p =
          ratBilinFormToComplex hℚ hℂ Q x :=
        hs.addHom_ext_of_piece fun r y hy ↦ by
          rcases eq_or_ne r p with hrp | hrp
          · rw [hrp] at hy; simp [hs.proj_apply_of_mem hy]
          · rw [LinearMap.comp_apply, hs.proj_apply_eq_zero_of_mem_of_ne hy hrp, map_zero]
            exact (ratBilinFormToComplex_orthogonal_piece_of_ne hℚ hℂ hn hQorth hrp (hA hx) hy).symm
      simpa using (DFunLike.congr_fun hcomp z).trans (hz x hx)
    · exact piece_le_complex_orthogonal_of_le_piece hℚ hℂ hn hQorth hA hqp (hs.proj_mem q z) x hx

/-- If `U` and `Q.orthogonal U` are complementary over `ℚ`, and the complexification of `U` is
disjoint from its `Qℂ`-orthogonal complement, then complexification commutes with taking the
orthogonal complement of `U`. -/
theorem rationalToComplexSubmodule_orthogonal_eq_of_isCompl (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) {Q : LinearMap.BilinForm ℚ Vℚ} {U : Submodule ℚ Vℚ}
    (hcomplQ : IsCompl U (Q.orthogonal U))
    (hdisjC : Disjoint (rationalToComplexSubmodule hℚ hℂ U)
      ((ratBilinFormToComplex hℚ hℂ Q).orthogonal (rationalToComplexSubmodule hℚ hℂ U))) :
    rationalToComplexSubmodule hℚ hℂ (Q.orthogonal U) =
      (ratBilinFormToComplex hℚ hℂ Q).orthogonal (rationalToComplexSubmodule hℚ hℂ U) := by
  have hle := rationalToComplexSubmodule_ratOrthogonal_le hℚ hℂ Q U
  have hcomplC : IsCompl (rationalToComplexSubmodule hℚ hℂ U)
      (rationalToComplexSubmodule hℚ hℂ (Q.orthogonal U)) := by
    refine ⟨hdisjC.mono_right hle, ?_⟩
    rw [codisjoint_iff, ← rationalToComplexSubmodule_sup, hcomplQ.sup_eq_top,
      rationalToComplexSubmodule_top]
  exact (le_iff_eq_of_codisjoint_of_disjoint hcomplC.symm.codisjoint hdisjC).mp hle

private theorem disjoint_WC_span_singleton_orthogonal (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) {Q : LinearMap.BilinForm ℚ Vℚ} {ℓ : Vℚ} (hℓ : Q ℓ ℓ ≠ 0) :
    Disjoint (rationalToComplexSubmodule hℚ hℂ (ℚ ∙ ℓ))
      ((ratBilinFormToComplex hℚ hℂ Q).orthogonal
        (rationalToComplexSubmodule hℚ hℂ (ℚ ∙ ℓ))) := by
  rw [Submodule.disjoint_def]
  intro z hz1 hz2
  rw [rationalToComplexSubmodule_span_singleton] at hz1 hz2
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz1
  have hpair := hz2 (rationalToComplexMap hℚ ιℂ ℓ) (Submodule.mem_span_singleton_self _)
  rw [map_smul, smul_eq_mul, ratBilinFormToComplex_apply_rationalToComplexMap] at hpair
  have hneC : (Q ℓ ℓ : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hℓ
  rcases mul_eq_zero.mp hpair with hc0 | h0
  · rw [hc0, zero_smul]
  · exact absurd h0 hneC

/-- **The primitive orthogonal Hodge substructure** `ℓ^⊥ = Q.orthogonal (ℚ ∙ ℓ)` attached to a
rational `(p, p)`-Hodge class `ℓ` with `Q ℓ ℓ ≠ 0` under a bilinear form `Q` satisfying the first
Hodge–Riemann orthogonality relation in weight `n = 2 * p`. -/
noncomputable def primitiveOrthogonalSubstructure (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n p : ℤ} (hs : HodgeStructure hℂ n) (hn : n = 2 * p) (Q : LinearMap.BilinForm ℚ Vℚ)
    (hQorth : ∀ q, ∀ x ∈ hs.F q, ∀ y ∈ hs.F (n + 1 - q), ratBilinFormToComplex hℚ hℂ Q x y = 0)
    {ℓ : Vℚ} (hℓ : ℓ ∈ rationalHodgeClasses hℚ hℂ hs p) (hℓne : Q ℓ ℓ ≠ 0) :
    RationalHodgeSubstructure hℚ hs where
  WQ := Q.orthogonal (ℚ ∙ ℓ)
  hodge_spanning := by
    have hsub : hs.IsSubstructure (rationalToComplexSubmodule hℚ hℂ (Q.orthogonal (ℚ ∙ ℓ))) := by
      rw [rationalToComplexSubmodule_orthogonal_eq_of_isCompl hℚ hℂ
        (LinearMap.BilinForm.isCompl_span_singleton_orthogonal hℓne)
        (disjoint_WC_span_singleton_orthogonal hℚ hℂ hℓne)]
      refine isSubstructure_complex_orthogonal_of_le_piece hℚ hℂ hn hQorth ?_ ?_
      · refine (rationalToComplexSubmodule_mono hℚ hℂ
          ((Submodule.span_singleton_le_iff_mem _ _).mpr hℓ)).trans ?_
        exact rationalToComplexSubmodule_rationalHodgeClasses_le_piece hℚ hℂ hs
      · intro x hx
        rw [← rationalToComplexSubmodule_conj hℚ hℂ]
        exact Submodule.mem_map_of_mem hx
    exact hsub.eq_iSup_inf_piece

/-- The rational subspace of `primitiveOrthogonalSubstructure` is `Q.orthogonal (ℚ ∙ ℓ)`. -/
@[simp, grind =]
theorem primitiveOrthogonalSubstructure_WQ (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n p : ℤ} (hs : HodgeStructure hℂ n) (hn : n = 2 * p) (Q : LinearMap.BilinForm ℚ Vℚ)
    (hQorth : ∀ q, ∀ x ∈ hs.F q, ∀ y ∈ hs.F (n + 1 - q), ratBilinFormToComplex hℚ hℂ Q x y = 0)
    {ℓ : Vℚ} (hℓ : ℓ ∈ rationalHodgeClasses hℚ hℂ hs p) (hℓne : Q ℓ ℓ ≠ 0) :
    (primitiveOrthogonalSubstructure hℚ hℂ hs hn Q hQorth hℓ hℓne).WQ = Q.orthogonal (ℚ ∙ ℓ) := by
  rfl

/-- The complexification of `primitiveOrthogonalSubstructure` is the complex orthogonal complement
of `(ℚ ∙ ℓ)ℂ` under `ratBilinFormToComplex hℚ hℂ Q`. -/
@[simp]
theorem primitiveOrthogonalSubstructure_WC (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n p : ℤ} (hs : HodgeStructure hℂ n) (hn : n = 2 * p) (Q : LinearMap.BilinForm ℚ Vℚ)
    (hQorth : ∀ q, ∀ x ∈ hs.F q, ∀ y ∈ hs.F (n + 1 - q), ratBilinFormToComplex hℚ hℂ Q x y = 0)
    {ℓ : Vℚ} (hℓ : ℓ ∈ rationalHodgeClasses hℚ hℂ hs p) (hℓne : Q ℓ ℓ ≠ 0) :
    (primitiveOrthogonalSubstructure hℚ hℂ hs hn Q hQorth hℓ hℓne).WC =
      (ratBilinFormToComplex hℚ hℂ Q).orthogonal
        (rationalToComplexSubmodule hℚ hℂ (ℚ ∙ ℓ)) := by
  rw [RationalHodgeSubstructure.WC_def, primitiveOrthogonalSubstructure_WQ]
  exact rationalToComplexSubmodule_orthogonal_eq_of_isCompl hℚ hℂ
    (LinearMap.BilinForm.isCompl_span_singleton_orthogonal hℓne)
    (disjoint_WC_span_singleton_orthogonal hℚ hℂ hℓne)

/-- Direct-sum decomposition `Vℚ = ℚ ∙ ℓ ⊕ ℓ^⊥` for `primitiveOrthogonalSubstructure`. -/
theorem isCompl_span_singleton_primitiveOrthogonalSubstructure_WQ (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) {n p : ℤ} (hs : HodgeStructure hℂ n) (hn : n = 2 * p)
    (Q : LinearMap.BilinForm ℚ Vℚ)
    (hQorth : ∀ q, ∀ x ∈ hs.F q, ∀ y ∈ hs.F (n + 1 - q), ratBilinFormToComplex hℚ hℂ Q x y = 0)
    {ℓ : Vℚ} (hℓ : ℓ ∈ rationalHodgeClasses hℚ hℂ hs p) (hℓne : Q ℓ ℓ ≠ 0) :
    IsCompl (ℚ ∙ ℓ) (primitiveOrthogonalSubstructure hℚ hℂ hs hn Q hQorth hℓ hℓne).WQ := by
  rw [primitiveOrthogonalSubstructure_WQ]
  exact LinearMap.BilinForm.isCompl_span_singleton_orthogonal hℓne

/-- Complex direct-sum decomposition `Vℂ = ℂ ∙ ℓℂ ⊕ (ℓ^⊥)ℂ` for
`primitiveOrthogonalSubstructure`. -/
theorem isCompl_span_singleton_primitiveOrthogonalSubstructure_WC (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) {n p : ℤ} (hs : HodgeStructure hℂ n) (hn : n = 2 * p)
    (Q : LinearMap.BilinForm ℚ Vℚ)
    (hQorth : ∀ q, ∀ x ∈ hs.F q, ∀ y ∈ hs.F (n + 1 - q), ratBilinFormToComplex hℚ hℂ Q x y = 0)
    {ℓ : Vℚ} (hℓ : ℓ ∈ rationalHodgeClasses hℚ hℂ hs p) (hℓne : Q ℓ ℓ ≠ 0) :
    IsCompl (ℂ ∙ rationalToComplexMap hℚ ιℂ ℓ)
      (primitiveOrthogonalSubstructure hℚ hℂ hs hn Q hQorth hℓ hℓne).WC := by
  rw [← rationalToComplexSubmodule_span_singleton hℚ hℂ ℓ,
    RationalHodgeSubstructure.WC_def, primitiveOrthogonalSubstructure_WQ]
  refine ⟨disjoint_rationalToComplexSubmodule hℚ hℂ
    (LinearMap.BilinForm.isCompl_span_singleton_orthogonal hℓne).disjoint, ?_⟩
  rw [codisjoint_iff, ← rationalToComplexSubmodule_sup,
    (LinearMap.BilinForm.isCompl_span_singleton_orthogonal hℓne).sup_eq_top,
    rationalToComplexSubmodule_top]

/-- **Ample Hodge pairing predicate** on `(hs, Q, ℓ)` in weight `n = 2 * p`: `Q` is symmetric,
satisfies the first Hodge–Riemann orthogonality relation, `ℓ ∈ Hg^p(H)` has `Q(ℓ, ℓ) > 0`, and
`(p.negOnePow : ℚ) • Q` (i.e. `(-1)^p • Q`) restricts to a rational polarization on the primitive
orthogonal substructure `ℓ^⊥`. -/
structure IsAmpleHodgePairing (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n p : ℤ} (hs : HodgeStructure hℂ n) (hn : n = 2 * p)
    (Q : LinearMap.BilinForm ℚ Vℚ) (ℓ : Vℚ) : Prop where
  /-- The rational bilinear form `Q` is symmetric. -/
  isSymm : Q.IsSymm
  /-- The complexification `Qℂ` pairs `F^q` and `F^{n + 1 - q}` to zero for every `q : ℤ`. -/
  orthogonal_F : ∀ q, ∀ x ∈ hs.F q, ∀ y ∈ hs.F (n + 1 - q),
    ratBilinFormToComplex hℚ hℂ Q x y = 0
  /-- The polarization class `ℓ` is a rational `(p, p)`-Hodge class. -/
  mem_rationalHodgeClasses : ℓ ∈ rationalHodgeClasses hℚ hℂ hs p
  /-- The self-intersection `Q ℓ ℓ` is strictly positive. -/
  self_pos : 0 < Q ℓ ℓ
  /-- On `ℓ^⊥`, the Hodge–Riemann signed form `(-1)^p • Q` is a rational polarization. -/
  isRatPolarization_primitive :
    IsRatPolarization
      (isBaseChange_integralSubmoduleToRational hℚ
        (primitiveOrthogonalSubstructure hℚ hℂ hs hn Q orthogonal_F
          mem_rationalHodgeClasses self_pos.ne').WQ)
      (isBaseChange_integralSubmoduleToComplex hℚ hℂ
        (primitiveOrthogonalSubstructure hℚ hℂ hs hn Q orthogonal_F
          mem_rationalHodgeClasses self_pos.ne').WQ)
      (primitiveOrthogonalSubstructure hℚ hℂ hs hn Q orthogonal_F
        mem_rationalHodgeClasses self_pos.ne').hodgeStructure
      (((p.negOnePow : ℚ) • Q).restrict
        (primitiveOrthogonalSubstructure hℚ hℂ hs hn Q orthogonal_F
          mem_rationalHodgeClasses self_pos.ne').WQ)

/-- Unfolding characterization of `IsAmpleHodgePairing` into its five defining conditions. -/
@[grind =]
theorem isAmpleHodgePairing_iff {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    {n p : ℤ} {hs : HodgeStructure hℂ n} {hn : n = 2 * p}
    {Q : LinearMap.BilinForm ℚ Vℚ} {ℓ : Vℚ} :
    IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ ↔
      Q.IsSymm ∧ ∃
        (hQorth : ∀ q, ∀ x ∈ hs.F q, ∀ y ∈ hs.F (n + 1 - q),
          ratBilinFormToComplex hℚ hℂ Q x y = 0)
        (hℓ : ℓ ∈ rationalHodgeClasses hℚ hℂ hs p)
        (hℓpos : 0 < Q ℓ ℓ),
        IsRatPolarization
          (isBaseChange_integralSubmoduleToRational hℚ
            (primitiveOrthogonalSubstructure hℚ hℂ hs hn Q hQorth hℓ hℓpos.ne').WQ)
          (isBaseChange_integralSubmoduleToComplex hℚ hℂ
            (primitiveOrthogonalSubstructure hℚ hℂ hs hn Q hQorth hℓ hℓpos.ne').WQ)
          (primitiveOrthogonalSubstructure hℚ hℂ hs hn Q hQorth hℓ hℓpos.ne').hodgeStructure
          (((p.negOnePow : ℚ) • Q).restrict
            (primitiveOrthogonalSubstructure hℚ hℂ hs hn Q hQorth hℓ hℓpos.ne').WQ) :=
  ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, ⟨h2, h3, h4, h5⟩⟩,
    fun ⟨h1, ⟨h2, h3, h4, h5⟩⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

end AmpleHodgePairing

end PaperLib.AlgebraicGeometry.HodgeStructure

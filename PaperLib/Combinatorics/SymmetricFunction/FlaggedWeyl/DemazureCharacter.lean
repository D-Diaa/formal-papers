module

public import PaperLib.Combinatorics.FlaggedWeyl.SkylineBounds
public import PaperLib.Meta.Megatheorem
public import PaperLib.RepresentationTheory.HeckeAlgebra.QuiverHecke.DividedDifference

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Demazure Row-Swap Characters, Kraśkiewicz–Pragacz Theorem, and Skyline Key Characters

This module develops characteristic-zero field invariance, base cases, sharpness witnesses, and
lower-set column factorization for flagged Weyl module dual characters under standard Lean axioms,
declares the canonical Demazure–Magyar row-swap character pillar on
`FlaggedWeyl.flaggedWeylDualChar`, and derives the Kraśkiewicz–Pragacz theorem, skyline Demazure
character formulas, and coefficientwise bounding inequalities for
`PaperLib.MvPolynomial.schubertDemazurePoly` and `KeyPolynomial.keyPolynomial`:

1. **Characteristic-zero invariance, base cases, sharpness, and factorization (under standard
   Lean axioms)**:
   - `PaperLib.FlaggedWeyl.map_diagramMinorProd`,
     `PaperLib.FlaggedWeyl.finrank_flaggedWeylWeightSpace_eq_of_charZero`,
     `PaperLib.FlaggedWeyl.flaggedWeylDualChar_eq_of_charZero`: over every pair of
     characteristic-zero fields `K, L`, the weight-space dimensions and dual-character polynomial
     of `flaggedWeylModule` agree.
   - `PaperLib.FlaggedWeyl.flaggedWeylDualChar_rotheDiagram_one`,
     `PaperLib.FlaggedWeyl.flaggedWeylDualChar_rotheDiagram_revPerm_eq_schubertDemazurePoly`:
     standard Lean axioms base cases of the Kraśkiewicz–Pragacz identity at `1` and `Fin.revPerm`
     over every field `K`.
   - `PaperLib.FlaggedWeyl.flaggedWeylDualChar_fullSkylineGrid_eq_rename_keyPolynomial_of_antitone`,
     `PaperLib.FlaggedWeyl.flaggedWeylDualChar_swapRows_singleBox`: standard Lean axioms partition
     and single-box Demazure row-swap base cases over every field `K`.
   - A private standard Lean axioms hypothesis-sharpness counterexample refuting the Demazure
     row-swap character formula over every field `K` when the dominance hypothesis
     `strandSucc r ∈ D j → strand r ∈ D j` is omitted.
   - `PaperLib.FlaggedWeyl.flaggedWeylDualChar_eq_prod_X_mul_update_empty_of_isLowerSet`: over
     every field `K`, any downward-closed column `D j₀` factors out `∏ i ∈ D j₀, X i` from
     `flaggedWeylDualChar K D`.
2. **Canonical character pillar and `@[megatheorem_corollary]` consequences**:
   - `PaperLib.FlaggedWeyl.flaggedWeylDualChar_swapRows_eq_isobaricDemazure` (Demazure 1974;
     Andersen 1985; Mehta–Ramanathan 1985; Magyar 1998; Reiner–Shimozono 1998): adjacent row-swap
     Demazure recursion on `flaggedWeylDualChar K` for percentage-avoiding grid diagrams over
     `[Field K] [CharZero K]`, together with its northwest specialization
     `PaperLib.FlaggedWeyl.flaggedWeylDualChar_swapRows_eq_isobaricDemazure_of_isNorthwest`.
   - `PaperLib.FlaggedWeyl.flaggedWeylDualChar_rotheDiagram_eq_adjDividedDiff_mul_transposition`
     and `PaperLib.FlaggedWeyl.flaggedWeylDualChar_rotheDiagram_eq_schubertDemazurePoly`
     (Kraśkiewicz–Pragacz 1987, 2004; Magyar 1998): derived from the row-swap pillar via northwest
     orthodontia box-deletion and descending induction from `Fin.revPerm`.
   - `PaperLib.FlaggedWeyl.flaggedWeylDualChar_skylineGrid_eq_keyPolynomial`,
     `PaperLib.FlaggedWeyl.flaggedWeylDualChar_fullSkylineGrid_eq_rename_keyPolynomial`,
     `PaperLib.FlaggedWeyl.projSkylinePoly_flaggedWeylDualChar_fullSkylineGrid_eq_keyPolynomial`:
     Demazure skyline character theorem for `KeyPolynomial.keyPolynomial ℤ α`.
   - `PaperLib.FlaggedWeyl.minPoly_rotheDiagram_coeffLe_schubertDemazurePoly`,
     `PaperLib.FlaggedWeyl.schubertDemazurePoly_coeffLe_maxPoly_rotheDiagram`,
     `PaperLib.FlaggedWeyl.skylineMinPoly_coeffLe_keyPolynomial`,
     `PaperLib.FlaggedWeyl.keyPolynomial_coeffLe_skylineMaxPoly`, and linear-independence
     attainment bridges.

## Main declarations

- `PaperLib.FlaggedWeyl.map_diagramMinorProd`,
  `PaperLib.FlaggedWeyl.finrank_flaggedWeylWeightSpace_eq_of_charZero`,
  `PaperLib.FlaggedWeyl.flaggedWeylDualChar_eq_of_charZero`,
  `PaperLib.FlaggedWeyl.flaggedWeylDualChar_eq_prod_X_mul_update_empty_of_isLowerSet`.
- `PaperLib.FlaggedWeyl.flaggedWeylDualChar_rotheDiagram_one`,
  `PaperLib.FlaggedWeyl.flaggedWeylDualChar_rotheDiagram_revPerm_eq_schubertDemazurePoly`,
  `PaperLib.FlaggedWeyl.flaggedWeylDualChar_fullSkylineGrid_eq_rename_keyPolynomial_of_antitone`,
  `PaperLib.FlaggedWeyl.flaggedWeylDualChar_swapRows_singleBox`.
- `PaperLib.FlaggedWeyl.flaggedWeylDualChar_swapRows_eq_isobaricDemazure`,
  `PaperLib.FlaggedWeyl.flaggedWeylDualChar_swapRows_eq_isobaricDemazure_of_isNorthwest`,
  `PaperLib.FlaggedWeyl.flaggedWeylDualChar_rotheDiagram_eq_adjDividedDiff_mul_transposition`,
  `PaperLib.FlaggedWeyl.flaggedWeylDualChar_rotheDiagram_eq_schubertDemazurePoly`.
- `PaperLib.FlaggedWeyl.flaggedWeylDualChar_skylineGrid_eq_keyPolynomial`,
  `PaperLib.FlaggedWeyl.flaggedWeylDualChar_fullSkylineGrid_eq_rename_keyPolynomial`,
  `PaperLib.FlaggedWeyl.projSkylinePoly_flaggedWeylDualChar_fullSkylineGrid_eq_keyPolynomial`,
  `PaperLib.FlaggedWeyl.minPoly_rotheDiagram_coeffLe_schubertDemazurePoly`,
  `PaperLib.FlaggedWeyl.schubertDemazurePoly_coeffLe_maxPoly_rotheDiagram`,
  `PaperLib.FlaggedWeyl.skylineMinPoly_coeffLe_keyPolynomial`,
  `PaperLib.FlaggedWeyl.keyPolynomial_coeffLe_skylineMaxPoly`.
-/

public section

open FlaggedWeyl MvPolynomial PaperLib.MvPolynomial TauCeti.BraidGroup

namespace PaperLib.FlaggedWeyl

/-! ### Section 1: Standard Lean axioms Characteristic-Zero Invariance, Base Cases, and Sharpness -/

section StandardLeanAxiomsTheory

/-- Applying `MvPolynomial.map φ` entrywise to `upperTriangularGenericMatrix R n` gives
`upperTriangularGenericMatrix S n`. -/
theorem map_upperTriangularGenericMatrix {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) :
    (upperTriangularGenericMatrix R n).map (MvPolynomial.map φ) =
      upperTriangularGenericMatrix S n := by
  ext i j
  by_cases hij : i ≤ j <;> simp [hij]

/-- `upperTriangularMinorDet` commutes with ring homomorphisms `φ : R →+* S`. -/
theorem map_upperTriangularMinorDet {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (C D : Finset (Fin n)) :
    MvPolynomial.map φ (upperTriangularMinorDet R C D) = upperTriangularMinorDet S C D := by
  by_cases h : C.card = D.card
  · rw [upperTriangularMinorDet_of_card_eq R h, upperTriangularMinorDet_of_card_eq S h,
      RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    ext a b
    simp [← map_upperTriangularGenericMatrix φ n]
  · rw [upperTriangularMinorDet_of_card_ne R h, upperTriangularMinorDet_of_card_ne S h, map_zero]

/-- `diagramMinorProd` commutes with ring homomorphisms `φ : R →+* S`. -/
theorem map_diagramMinorProd {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (D C : GridDiagram n) :
    MvPolynomial.map φ (diagramMinorProd R D C) = diagramMinorProd S D C := by
  rw [diagramMinorProd_def, diagramMinorProd_def, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ map_upperTriangularMinorDet φ (C j) (D j)

private lemma linearIndependent_map_ratCast {σ ι : Type*} [Finite ι] (K : Type*) [Field K]
    [CharZero K] {v : ι → MvPolynomial σ ℚ} (hli : LinearIndependent ℚ v) :
    LinearIndependent K (fun i ↦ MvPolynomial.map (algebraMap ℚ K) (v i)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  let b := Module.Basis.ofVectorSpace ℚ K
  have hcoord : ∀ ξ (i : ι), b.repr (c i) ξ = 0 := fun ξ ↦ by
    have hq : ∑ i : ι, (b.repr (c i) ξ) • v i = 0 := by
      ext m
      rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      simp_rw [coeff_smul, smul_eq_mul]
      have hm := congrArg (fun p : MvPolynomial σ K ↦ p.coeff m) hsum
      rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hm
      have hterm : ∀ i : ι, (c i • MvPolynomial.map (algebraMap ℚ K) (v i)).coeff m =
          (v i).coeff m • c i := fun i ↦ by
        rw [coeff_smul, coeff_map, smul_eq_mul, Algebra.smul_def, mul_comm]
      simp_rw [hterm] at hm
      have hrepr := congrArg (b.coord ξ) hm
      rw [map_sum, map_zero] at hrepr
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hrepr
      rw [map_smul, Module.Basis.coord_apply, smul_eq_mul, mul_comm]
    exact Fintype.linearIndependent_iff.mp hli (fun i ↦ b.repr (c i) ξ) hq
  intro i
  exact b.repr.injective (by ext ξ; simp [hcoord ξ i])

private lemma finrank_span_map_ratCast {σ ι : Type*} [Finite ι] (K : Type*) [Field K] [CharZero K]
    (v : ι → MvPolynomial σ ℚ) :
    Module.finrank K
        (Submodule.span K (Set.range fun i ↦ MvPolynomial.map (algebraMap ℚ K) (v i))) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range v)) := by
  classical
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℚ (Set.range v)
  have hb_fin : b.Finite := (Set.finite_range v).subset hb_sub
  let _ : Fintype b := hb_fin.fintype
  let φ : MvPolynomial σ ℚ →+* MvPolynomial σ K := MvPolynomial.map (algebraMap ℚ K)
  have hli_K : LinearIndependent K (fun x : b ↦ φ x.1) := linearIndependent_map_ratCast K hb_li
  have hspan_K : Submodule.span K (Set.range fun x : b ↦ φ x.1) =
      Submodule.span K (Set.range fun i ↦ φ (v i)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      obtain ⟨i, hi⟩ := hb_sub x.2
      exact Submodule.subset_span ⟨i, congrArg φ hi⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hmem : v i ∈ Submodule.span ℚ b := by rw [hb_span]; exact Submodule.subset_span ⟨i, rfl⟩
      refine Submodule.span_induction
        (p := fun p _ ↦ φ p ∈ Submodule.span K (Set.range fun x : b ↦ φ x.1))
        (fun x hx ↦ Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun q x _ hx ↦ ?_) hmem
      have hsmul : φ (q • x) = (algebraMap ℚ K q) • φ x := by
        ext m; simp [φ, Algebra.smul_def]
      rw [hsmul]
      exact Submodule.smul_mem _ _ hx
  have hspan_b : Submodule.span ℚ (Set.range ((↑) : b → MvPolynomial σ ℚ)) =
      Submodule.span ℚ (Set.range v) := by simpa using hb_span
  have hQ : Module.finrank ℚ (Submodule.span ℚ (Set.range v)) = Fintype.card b := by
    rw [← hspan_b]
    exact Module.finrank_eq_card_basis (Module.Basis.span hb_li)
  have hK : Module.finrank K (Submodule.span K (Set.range fun i ↦ φ (v i))) = Fintype.card b := by
    rw [← hspan_K]
    exact Module.finrank_eq_card_basis (Module.Basis.span hli_K)
  exact hK.trans hQ.symm

private lemma finrank_flaggedWeylWeightSpace_eq_rat (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (D : GridDiagram n) (α : Fin n →₀ ℕ) :
    Module.finrank K (flaggedWeylWeightSpace K D α) =
      Module.finrank ℚ (flaggedWeylWeightSpace ℚ D α) := by
  classical
  let s : Set (GridDiagram n) :=
    {C ∈ (galeSubdiagrams D : Set (GridDiagram n)) | diagramRowWeight C = α}
  have hspan_K : flaggedWeylWeightSpace K D α =
      Submodule.span K
        (Set.range fun C : s ↦ MvPolynomial.map (algebraMap ℚ K) (diagramMinorProd ℚ D C.1)) := by
    rw [flaggedWeylWeightSpace_def]
    congr 1; ext f
    simp only [s, Set.mem_image, Set.mem_range, Subtype.exists, exists_prop, map_diagramMinorProd]
  have hspan_Q : flaggedWeylWeightSpace ℚ D α =
      Submodule.span ℚ (Set.range fun C : s ↦ diagramMinorProd ℚ D C.1) := by
    rw [flaggedWeylWeightSpace_def]
    congr 1; ext f
    simp only [s, Set.mem_image, Set.mem_range, Subtype.exists, exists_prop]
  rw [hspan_K, hspan_Q]
  exact finrank_span_map_ratCast K (fun C : s ↦ diagramMinorProd ℚ D C.1)

/-- **Characteristic-zero invariance of weight-space dimensions (under standard Lean axioms)**: for
  any two fields
`K, L` of characteristic zero, every weight space `flaggedWeylWeightSpace · D α` has the same
finite dimension over `K` and over `L`. -/
theorem finrank_flaggedWeylWeightSpace_eq_of_charZero (K L : Type*) [Field K] [CharZero K]
    [Field L] [CharZero L] {n : ℕ} (D : GridDiagram n) (α : Fin n →₀ ℕ) :
    Module.finrank K (flaggedWeylWeightSpace K D α) =
      Module.finrank L (flaggedWeylWeightSpace L D α) :=
  (finrank_flaggedWeylWeightSpace_eq_rat K D α).trans
    (finrank_flaggedWeylWeightSpace_eq_rat L D α).symm

/-- **Characteristic-zero invariance of `flaggedWeylDualChar` (under standard Lean axioms)**: for
  any two fields `K, L`
of characteristic zero and every grid diagram `D`,
`flaggedWeylDualChar K D = flaggedWeylDualChar L D`. -/
theorem flaggedWeylDualChar_eq_of_charZero (K L : Type*) [Field K] [CharZero K] [Field L]
    [CharZero L] {n : ℕ} (D : GridDiagram n) :
    flaggedWeylDualChar K D = flaggedWeylDualChar L D := by
  ext α
  rw [coeff_flaggedWeylDualChar, coeff_flaggedWeylDualChar,
    finrank_flaggedWeylWeightSpace_eq_of_charZero K L D α]

/-- The Rothe diagram of the identity permutation `1 : Equiv.Perm (Fin n)` is empty in every column.
-/
@[simp]
theorem rotheDiagram_one_apply {n : ℕ} (j : Fin n) :
    rotheDiagram (1 : Equiv.Perm (Fin n)) j = ∅ := by
  ext i
  simp only [mem_rotheDiagram_iff, Finset.notMem_empty, iff_false]
  exact fun ⟨h1, h2⟩ ↦ lt_asymm h1 h2

/-- At the identity permutation `1 : Equiv.Perm (Fin n)`, `schubertDemazurePoly R 1 = 1`. -/
@[simp]
theorem schubertDemazurePoly_one (R : Type*) [CommRing R] (n : ℕ) :
    PaperLib.MvPolynomial.schubertDemazurePoly R (1 : Equiv.Perm (Fin n)) = 1 := by
  rw [PaperLib.MvPolynomial.schubertDemazurePoly_def, inv_one, one_mul,
    PaperLib.MvPolynomial.permDividedDiff_revPerm_staircaseMonomial]

/-- At the longest permutation `Fin.revPerm`, `schubertDemazurePoly R Fin.revPerm` equals
`staircaseMonomial R n`. -/
@[simp]
theorem schubertDemazurePoly_revPerm (R : Type*) [CommRing R] (n : ℕ) :
    PaperLib.MvPolynomial.schubertDemazurePoly R (Fin.revPerm : Equiv.Perm (Fin n)) =
      PaperLib.MvPolynomial.staircaseMonomial R n := by
  have hinv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ * Fin.revPerm = 1 := inv_mul_cancel _
  rw [PaperLib.MvPolynomial.schubertDemazurePoly_def, hinv,
    PaperLib.MvPolynomial.permDividedDiff_one]
  rfl

/-- **Base case (under standard Lean axioms) for Kraśkiewicz–Pragacz (`w = 1`)**: over every field
  `K`,
`flaggedWeylDualChar K (rotheDiagram 1) = PaperLib.MvPolynomial.schubertDemazurePoly ℤ 1 = 1`. -/
theorem flaggedWeylDualChar_rotheDiagram_one (K : Type*) [Field K] (n : ℕ) :
    flaggedWeylDualChar K (rotheDiagram (1 : Equiv.Perm (Fin n))) =
      PaperLib.MvPolynomial.schubertDemazurePoly ℤ (1 : Equiv.Perm (Fin n)) := by
  have hsub : galeSubdiagrams (rotheDiagram (1 : Equiv.Perm (Fin n))) =
      {rotheDiagram (1 : Equiv.Perm (Fin n))} := by
    ext C
    simp only [mem_galeSubdiagrams_iff, Finset.mem_singleton, GridDiagram.le_iff]
    refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ h ▸ fun _ ↦ Finset.GaleLe.refl _⟩
    have hj := h j
    rw [rotheDiagram_one_apply] at hj ⊢
    exact Finset.galeLe_empty_iff.mp hj
  have hmin : minPoly (rotheDiagram (1 : Equiv.Perm (Fin n))) = 1 := by
    rw [minPoly_def, hsub, Finset.image_singleton, Finset.sum_singleton,
      ← diagramMonomial_eq_monomial_diagramRowWeight, diagramMonomial_def]
    exact Finset.prod_eq_one fun j _ ↦ by simp
  have hmax : maxPoly (rotheDiagram (1 : Equiv.Perm (Fin n))) = 1 := by
    rw [maxPoly_def, hsub, Finset.sum_singleton, diagramMonomial_def]
    exact Finset.prod_eq_one fun j _ ↦ by simp
  rw [schubertDemazurePoly_one]
  exact (hmax ▸ flaggedWeylDualChar_coeffLe_maxPoly K _).antisymm
    (hmin ▸ minPoly_coeffLe_flaggedWeylDualChar K _)

/-- **Base case (under standard Lean axioms) for Kraśkiewicz–Pragacz (`w = Fin.revPerm`)**: over
  every field `K`,
`flaggedWeylDualChar K (rotheDiagram Fin.revPerm)` equals
`PaperLib.MvPolynomial.schubertDemazurePoly ℤ Fin.revPerm`. -/
theorem flaggedWeylDualChar_rotheDiagram_revPerm_eq_schubertDemazurePoly (K : Type*) [Field K]
    (n : ℕ) :
    flaggedWeylDualChar K (rotheDiagram (Fin.revPerm : Equiv.Perm (Fin n))) =
      PaperLib.MvPolynomial.schubertDemazurePoly ℤ (Fin.revPerm : Equiv.Perm (Fin n)) := by
  rw [flaggedWeylDualChar_rotheDiagram_revPerm K n, schubertDemazurePoly_revPerm,
    PaperLib.MvPolynomial.staircaseMonomial_def]

/-- **Base case (under standard Lean axioms) for the Demazure skyline character formula (`Antitone
  α`)**: over every
field `K` and for every weakly decreasing composition `α : Fin n → ℕ`,
`flaggedWeylDualChar K (fullSkylineGrid α)` equals the `Fin.castLE` variable embedding of
`KeyPolynomial.keyPolynomial ℤ α`. -/
theorem flaggedWeylDualChar_fullSkylineGrid_eq_rename_keyPolynomial_of_antitone (K : Type*)
    [Field K] {n : ℕ} {α : Fin n → ℕ} (hα : Antitone α) :
    flaggedWeylDualChar K (fullSkylineGrid α) =
      rename (Fin.castLE (le_skylineGridSize_left α)) (KeyPolynomial.keyPolynomial ℤ α) := by
  rw [flaggedWeylDualChar_fullSkylineGrid_of_antitone K hα,
    KeyPolynomial.keyPolynomial_of_antitone hα, KeyPolynomial.compMonomial_eq_prod_X_pow, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, rename_X]

private lemma flaggedWeylDualChar_singleBox_zero (K : Type*) [Field K] :
    flaggedWeylDualChar K (![({0} : Finset (Fin 2)), ∅] : GridDiagram 2) = X 0 := by
  have hsky :
      (![({0} : Finset (Fin 2)), ∅] : GridDiagram 2) = skylineGrid (![1, 0] : Fin 2 → ℕ) := by
    ext j i; fin_cases j <;> fin_cases i <;> decide
  have hanti : Antitone (![1, 0] : Fin 2 → ℕ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  rw [hsky, flaggedWeylDualChar_skylineGrid_of_antitone K hanti, diagramMonomial_def,
    Fin.prod_univ_two]
  have h0 : skylineGrid (![1, 0] : Fin 2 → ℕ) 0 = {0} := by ext i; fin_cases i <;> decide
  have h1 : skylineGrid (![1, 0] : Fin 2 → ℕ) 1 = ∅ := by ext i; fin_cases i <;> decide
  rw [h0, h1, Finset.prod_singleton, Finset.prod_empty, mul_one]

private lemma flaggedWeylDualChar_singleBox_one (K : Type*) [Field K] :
    flaggedWeylDualChar K (![({1} : Finset (Fin 2)), ∅] : GridDiagram 2) = X 0 + X 1 := by
  let D₁ : GridDiagram 2 := ![{1}, ∅]
  have hdisj : Pairwise fun j₁ j₂ : Fin 2 ↦
      Disjoint (reducedColumn (D₁ j₁)) (reducedColumn (D₁ j₂)) := by
    intro j₁ j₂ hne
    fin_cases j₁ <;> fin_cases j₂
    · exact absurd rfl hne
    · simp [D₁, reducedColumn_eq_sdiff_initialPrefixFinset]
    · simp [D₁, reducedColumn_eq_sdiff_initialPrefixFinset]
    · exact absurd rfl hne
  rw [flaggedWeylDualChar_eq_maxPoly_of_pairwise_disjoint_reducedColumn K hdisj,
    maxPoly_eq_prod_columnSum, Fin.prod_univ_two]
  have hf0 : (Finset.univ.filter fun S : Finset (Fin 2) ↦ S.GaleLe (D₁ 0)) = {{0}, {1}} := by
    decide
  have hf1 : (Finset.univ.filter fun S : Finset (Fin 2) ↦ S.GaleLe (D₁ 1)) = {∅} := by
    ext S; simp [D₁, Finset.galeLe_empty_iff]
  rw [hf0, hf1, Finset.sum_pair (by decide), Finset.sum_singleton, Finset.prod_singleton,
    Finset.prod_singleton, Finset.prod_empty, mul_one]

/-- **Base case (under standard Lean axioms) for the Demazure row-swap character formula (`Fin 2`,
single box)**: on `D = ![{0}, ∅] : GridDiagram 2` and `r = (0 : Fin 1)`, `D` is northwest and
percentage-avoiding, the dominance hypothesis `∀ j, strandSucc r ∈ D j → strand r ∈ D j` holds,
`flaggedWeylDualChar K D = X 0`, and
`flaggedWeylDualChar K (swapRows 0 D) = X 0 + X 1 = KeyPolynomial.isobaricDemazure ℤ 0 (X 0)` over
every field `K`. -/
theorem flaggedWeylDualChar_swapRows_singleBox (K : Type*) [Field K] :
    let D : GridDiagram 2 := ![{0}, ∅]
    let r : Fin (2 - 1) := 0
    D.IsNorthwest ∧ D.IsPercentageAvoiding ∧
      (∀ j : Fin 2, strandSucc r ∈ D j → strand r ∈ D j) ∧
      flaggedWeylDualChar K D = X 0 ∧
      flaggedWeylDualChar K (swapRows r D) = X 0 + X 1 ∧
      flaggedWeylDualChar K (swapRows r D) =
        KeyPolynomial.isobaricDemazure ℤ r (flaggedWeylDualChar K D) := by
  intro D r
  have hnw : D.IsNorthwest := by decide
  have hs0 : strand r = (0 : Fin 2) := Fin.ext (by simp [r, val_strand])
  have hs1 : strandSucc r = (1 : Fin 2) := Fin.ext (by simp [r, val_strandSucc])
  have htr0 : transposition r (0 : Fin 2) = 1 := Fin.ext (by simp [r, val_transposition_apply])
  have htr1 : transposition r (1 : Fin 2) = 0 := Fin.ext (by simp [r, val_transposition_apply])
  have hdom : ∀ j : Fin 2, strandSucc r ∈ D j → strand r ∈ D j := fun j hj ↦ by
    rw [hs1] at hj
    fin_cases j <;> simp [D] at hj
  have hswap : swapRows r D = (![({1} : Finset (Fin 2)), ∅] : GridDiagram 2) := by
    ext j i
    rw [mem_swapRows_iff]
    fin_cases j <;> fin_cases i <;> simp [D, htr0, htr1]
  have hdem : KeyPolynomial.isobaricDemazure ℤ r (X 0 : MvPolynomial (Fin 2) ℤ) = X 0 + X 1 := by
    rw [KeyPolynomial.isobaricDemazure_eq_iff, hs0, hs1, rename_X, htr0]
    ring
  refine ⟨hnw, hnw.isPercentageAvoiding, hdom, flaggedWeylDualChar_singleBox_zero K, ?_, ?_⟩
  · rw [hswap, flaggedWeylDualChar_singleBox_one K]
  · rw [hswap, flaggedWeylDualChar_singleBox_one K, flaggedWeylDualChar_singleBox_zero K, hdem]

/-- **Hypothesis-sharpness counterexample (under standard Lean axioms) for the Demazure row-swap
character formula**: on `D = ![{1}, ∅] : GridDiagram 2` and `r = (0 : Fin 1)`, `D` is both
northwest and percentage-avoiding while the dominance hypothesis
`∀ j, strandSucc r ∈ D j → strand r ∈ D j` fails, and over **every** field `K` (including every
characteristic-zero field), `flaggedWeylDualChar K (swapRows 0 D) = X 0` whereas
`KeyPolynomial.isobaricDemazure ℤ 0 (flaggedWeylDualChar K D) = X 0 + X 1`, refuting the identity
when `hD` is omitted. -/
private theorem flaggedWeylDualChar_swapRows_ne_isobaricDemazure_witness (K : Type*) [Field K] :
    let D : GridDiagram 2 := ![{1}, ∅]
    let r : Fin (2 - 1) := 0
    D.IsNorthwest ∧ D.IsPercentageAvoiding ∧
      ¬ (∀ j : Fin 2, strandSucc r ∈ D j → strand r ∈ D j) ∧
      flaggedWeylDualChar K (swapRows r D) ≠
        KeyPolynomial.isobaricDemazure ℤ r (flaggedWeylDualChar K D) := by
  intro D r
  have hnw : D.IsNorthwest := by decide
  have hs0 : strand r = (0 : Fin 2) := Fin.ext (by simp [r, val_strand])
  have hs1 : strandSucc r = (1 : Fin 2) := Fin.ext (by simp [r, val_strandSucc])
  have htr0 : transposition r (0 : Fin 2) = 1 := Fin.ext (by simp [r, val_transposition_apply])
  have htr1 : transposition r (1 : Fin 2) = 0 := Fin.ext (by simp [r, val_transposition_apply])
  have hnot_dom : ¬ (∀ j : Fin 2, strandSucc r ∈ D j → strand r ∈ D j) := fun h ↦ by
    have h0 := h 0 (by simp [D, hs1])
    simp [D, hs0] at h0
  have hswap : swapRows r D = (![({0} : Finset (Fin 2)), ∅] : GridDiagram 2) := by
    ext j i
    rw [mem_swapRows_iff]
    fin_cases j <;> fin_cases i <;> simp [D, htr0, htr1]
  have hdem : KeyPolynomial.isobaricDemazure ℤ r (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) =
      X 0 + X 1 := by
    rw [KeyPolynomial.isobaricDemazure_eq_iff, hs0, hs1, map_add, rename_X, rename_X, htr0, htr1]
    ring
  refine ⟨hnw, hnw.isPercentageAvoiding, hnot_dom, ?_⟩
  rw [hswap, flaggedWeylDualChar_singleBox_zero K, flaggedWeylDualChar_singleBox_one K, hdem]
  intro heq
  have heval := congrArg (MvPolynomial.aeval (![0, 1] : Fin 2 → ℤ)) heq
  simp at heval

private lemma prod_X_eq_monomial_sum_single {σ R : Type*} [CommSemiring R] (s : Finset σ) :
    (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial σ R)) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one]

/-- **Lower-set column factorization (under standard Lean axioms)**: over every field `K`, if
column `j₀` of a grid diagram `D` is downward-closed (`IsLowerSet`), then
`flaggedWeylDualChar K D` factors out the column monomial `∏ i ∈ D j₀, X i` times the dual
character of `Function.update D j₀ ∅`. -/
theorem flaggedWeylDualChar_eq_prod_X_mul_update_empty_of_isLowerSet (K : Type*) [Field K] {n : ℕ}
    {D : GridDiagram n} {j₀ : Fin n} (hlow : IsLowerSet (D j₀ : Set (Fin n))) :
    flaggedWeylDualChar K D =
      (∏ i ∈ D j₀, (X i : MvPolynomial (Fin n) ℤ)) *
        flaggedWeylDualChar K (Function.update D j₀ ∅) := by
  classical
  let D' : GridDiagram n := Function.update D j₀ ∅
  let m₀ : Fin n →₀ ℕ := ∑ i ∈ D j₀, Finsupp.single i 1
  let p₀ : MvPolynomial (Fin n × Fin n) K := ∏ i ∈ D j₀, MvPolynomial.X (i, i)
  have hp₀_ne : p₀ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ MvPolynomial.X_ne_zero (i, i)
  have hC_step : ∀ {C : GridDiagram n}, C.Le D →
      C j₀ = D j₀ ∧ GridDiagram.Le (Function.update C j₀ ∅) D' ∧
        diagramRowWeight C = m₀ + diagramRowWeight (Function.update C j₀ ∅) ∧
        diagramMinorProd K D C = p₀ * diagramMinorProd K D' (Function.update C j₀ ∅) := by
    intro C hCD
    have hCj₀ : C j₀ = D j₀ := Finset.eq_of_isLowerSet_of_galeLe hlow (hCD j₀)
    have hC'D' : GridDiagram.Le (Function.update C j₀ ∅) D' := fun j ↦ by
      by_cases hj : j = j₀
      · subst hj; dsimp only [D']; rw [Function.update_self, Function.update_self]
      · dsimp only [D']; rw [Function.update_of_ne hj, Function.update_of_ne hj]; exact hCD j
    have hwt : diagramRowWeight C = m₀ + diagramRowWeight (Function.update C j₀ ∅) := by
      rw [diagramRowWeight_eq_sum_single, diagramRowWeight_eq_sum_single,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      simp only [Function.update_self, Finset.sum_empty, zero_add, hCj₀]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hprod : diagramMinorProd K D C = p₀ * diagramMinorProd K D' (Function.update C j₀ ∅) := by
      rw [diagramMinorProd_def, diagramMinorProd_def,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
      simp only [D', Function.update_self, hCj₀, upperTriangularMinorDet_self, Finset.prod_empty,
        one_mul]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne := Finset.ne_of_mem_erase hj
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
    exact ⟨hCj₀, hC'D', hwt, hprod⟩
  have hmap_wt : ∀ β : Fin n →₀ ℕ,
      flaggedWeylWeightSpace K D (m₀ + β) =
        (flaggedWeylWeightSpace K D' β).map (Algebra.lmul K (MvPolynomial (Fin n × Fin n) K) p₀) :=
    fun β ↦ by
      rw [flaggedWeylWeightSpace_def, flaggedWeylWeightSpace_def, Submodule.map_span]
      congr 1; ext f
      simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, mem_galeSubdiagrams_iff]
      constructor
      · rintro ⟨C, ⟨hCD, hwt⟩, rfl⟩
        obtain ⟨_, hC'D', hwt_eq, hprod⟩ := hC_step hCD
        exact ⟨diagramMinorProd K D' (Function.update C j₀ ∅),
          ⟨Function.update C j₀ ∅, ⟨hC'D', add_left_cancel (hwt_eq.symm.trans hwt)⟩, rfl⟩,
          hprod.symm⟩
      · rintro ⟨_, ⟨C', ⟨hC'D', rfl⟩, rfl⟩, rfl⟩
        have hC'j₀ : C' j₀ = ∅ := by simpa [D'] using hC'D' j₀
        let C : GridDiagram n := Function.update C' j₀ (D j₀)
        have hCD : C.Le D := fun j ↦ by
          by_cases hj : j = j₀
          · subst hj; dsimp only [C]; rw [Function.update_self]
          · dsimp only [C]; rw [Function.update_of_ne hj]; simpa [D', hj] using hC'D' j
        have hupd : Function.update C j₀ ∅ = C' := by
          ext j i; by_cases hj : j = j₀ <;> simp [C, hj, hC'j₀]
        obtain ⟨_, _, hwt_eq, hprod⟩ := hC_step hCD
        rw [hupd] at hwt_eq hprod
        exact ⟨C, ⟨hCD, hwt_eq⟩, hprod⟩
  have hfinrank_add : ∀ β : Fin n →₀ ℕ,
      Module.finrank K (flaggedWeylWeightSpace K D (m₀ + β)) =
        Module.finrank K (flaggedWeylWeightSpace K D' β) := fun β ↦ by
    rw [hmap_wt β]
    exact (Submodule.equivMapOfInjective (Algebra.lmul K (MvPolynomial (Fin n × Fin n) K) p₀)
      (mul_right_injective₀ hp₀_ne) (flaggedWeylWeightSpace K D' β)).symm.finrank_eq
  have hbot_of_not_le : ∀ α : Fin n →₀ ℕ, ¬ m₀ ≤ α → flaggedWeylWeightSpace K D α = ⊥ :=
    fun α hnot ↦ by
      rw [flaggedWeylWeightSpace_def, Submodule.span_eq_bot]
      rintro _ ⟨C, ⟨hCD, rfl⟩, rfl⟩
      obtain ⟨_, _, hwt_eq, _⟩ := hC_step (mem_galeSubdiagrams_iff.mp (Finset.mem_coe.mp hCD))
      exact absurd (hwt_eq ▸ le_self_add) hnot
  ext α
  rw [prod_X_eq_monomial_sum_single, coeff_flaggedWeylDualChar]
  change (Module.finrank K (flaggedWeylWeightSpace K D α) : ℤ) =
    (MvPolynomial.monomial m₀ (1 : ℤ) * flaggedWeylDualChar K D').coeff α
  rw [MvPolynomial.coeff_monomial_mul']
  by_cases hle : m₀ ≤ α
  · obtain ⟨β, rfl⟩ := exists_add_of_le hle
    simp only [hle, ↓reduceIte, one_mul, add_tsub_cancel_left, coeff_flaggedWeylDualChar,
      hfinrank_add β]
  · simp only [hle, ↓reduceIte]
    rw [hbot_of_not_le α hle, finrank_bot, Nat.cast_zero]

private lemma adjDividedDiff_mul_of_rename_eq {R : Type*} [CommRing R] {n : ℕ}
    (r : Fin (n - 1)) {g : MvPolynomial (Fin n) R} (hg : rename (transposition r) g = g)
    (f : MvPolynomial (Fin n) R) :
    PaperLib.MvPolynomial.adjDividedDiff R r (g * f) =
      g * PaperLib.MvPolynomial.adjDividedDiff R r f := by
  rw [PaperLib.MvPolynomial.adjDividedDiff_apply, PaperLib.MvPolynomial.adjDividedDiff_apply]
  exact PaperLib.MvPolynomial.swapDividedDiff_mul_of_rename_swap_eq (strand_ne_strandSucc r)
    (transposition_eq_swap r ▸ hg) f

private lemma adjDividedDiff_isobaricDemazure_comm {R : Type*} [CommRing R] {n : ℕ}
    {r s : Fin (n - 1)} (h : (r : ℕ) + 2 ≤ s ∨ (s : ℕ) + 2 ≤ r) (f : MvPolynomial (Fin n) R) :
    PaperLib.MvPolynomial.adjDividedDiff R r (KeyPolynomial.isobaricDemazure R s f) =
      KeyPolynomial.isobaricDemazure R s (PaperLib.MvPolynomial.adjDividedDiff R r f) := by
  have hfix : rename (transposition r) (X (strand s) : MvPolynomial (Fin n) R) = X (strand s) := by
    rw [rename_X]; congr 1; apply Fin.ext
    simp only [val_transposition_apply, val_strand]; split_ifs <;> omega
  have hcomm :=
    LinearMap.congr_fun (PaperLib.MvPolynomial.adjDividedDiff_comm (R := R) h) (X (strand s) * f)
  simp only [KeyPolynomial.isobaricDemazure_apply, mul_apply_eq_comp] at hcomm ⊢
  rw [hcomm, adjDividedDiff_mul_of_rename_eq r hfix]

private lemma adjDividedDiff_isobaricDemazure_isobaricDemazure {R : Type*} [CommRing R] {n : ℕ}
    {r s : Fin (n - 1)} (hsr : (s : ℕ) + 1 = r) (f : MvPolynomial (Fin n) R) :
    PaperLib.MvPolynomial.adjDividedDiff R r
        (KeyPolynomial.isobaricDemazure R s (KeyPolynomial.isobaricDemazure R r f)) =
      KeyPolynomial.isobaricDemazure R s
        (KeyPolynomial.isobaricDemazure R r (PaperLib.MvPolynomial.adjDividedDiff R s f)) := by
  have hsucc : strandSucc s = strand r := Fin.ext (by simp [val_strand, val_strandSucc, hsr])
  have hfix_r :
      rename (transposition r) (X (strand s) : MvPolynomial (Fin n) R) = X (strand s) := by
    rw [rename_X]; congr 1; apply Fin.ext
    simp only [val_transposition_apply, val_strand]; split_ifs <;> omega
  have hfix_s : rename (transposition s)
      (X (strand s) * X (strand r) : MvPolynomial (Fin n) R) = X (strand s) * X (strand r) := by
    rw [map_mul, rename_X, rename_X, ← hsucc, transposition_apply_strand,
      transposition_apply_strandSucc, mul_comm]
  have hbraid := LinearMap.congr_fun
    (PaperLib.MvPolynomial.adjDividedDiff_braid (R := R) (r := r) (s := s) (Or.inr hsr))
    (X (strand s) * X (strand r) * f)
  simp only [mul_apply_eq_comp] at hbraid
  simp only [KeyPolynomial.isobaricDemazure_apply]
  rw [← adjDividedDiff_mul_of_rename_eq r hfix_r, ← mul_assoc, hbraid,
    adjDividedDiff_mul_of_rename_eq s hfix_s, mul_assoc, adjDividedDiff_mul_of_rename_eq r hfix_r]

private lemma rename_transposition_prod_X {R : Type*} [CommRing R] {n : ℕ} (r : Fin (n - 1))
    {S : Finset (Fin n)} (hS : strand r ∈ S ↔ strandSucc r ∈ S) :
    rename (transposition r) (∏ i ∈ S, (X i : MvPolynomial (Fin n) R)) = ∏ i ∈ S, X i := by
  have hmem : ∀ i, transposition r i ∈ S ↔ i ∈ S := fun i ↦ by
    by_cases h1 : i = strand r
    · subst h1; rw [transposition_apply_strand]; exact hS.symm
    · by_cases h2 : i = strandSucc r
      · subst h2; rw [transposition_apply_strandSucc]; exact hS
      · rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [map_prod]; simp_rw [rename_X]
  exact Finset.prod_bij (fun i _ ↦ transposition r i) (fun i hi ↦ (hmem i).mpr hi)
    (fun _ _ _ _ h ↦ (transposition r).injective h)
    (fun b hb ↦ ⟨transposition r b, (hmem b).mpr hb, by simp [transposition_eq_swap]⟩)
    (fun _ _ ↦ rfl)

private lemma isNorthwest_update_erase_of_le {n : ℕ} {D : GridDiagram n} (hNW : D.IsNorthwest)
    {j₀ : Fin n} {b : Fin n} (hle : ∀ i ∈ D j₀, i ≤ b) :
    GridDiagram.IsNorthwest (Function.update D j₀ ((D j₀).erase b)) := by
  classical
  intro i₁ i₂ j₁ j₂ hi hj h12 h21
  have hsub : ∀ j, Function.update D j₀ ((D j₀).erase b) j ⊆ D j := fun j ↦ by
    by_cases h : j = j₀
    · subst h; rw [Function.update_self]; exact Finset.erase_subset _ _
    · rw [Function.update_of_ne h]
  have h11 : i₁ ∈ D j₁ := hNW hi hj (hsub j₂ h12) (hsub j₁ h21)
  by_cases hj₁ : j₁ = j₀
  · subst hj₁; rw [Function.update_self, Finset.mem_erase]
    exact ⟨ne_of_lt (lt_of_lt_of_le hi (hle i₂ (hsub j₁ h21))), h11⟩
  · rw [Function.update_of_ne hj₁]; exact h11

private def diagramBoxCount {n : ℕ} (D : GridDiagram n) : ℕ := ∑ j : Fin n, (D j).card

private def diagramRowSum {n : ℕ} (D : GridDiagram n) : ℕ := ∑ j : Fin n, ∑ i ∈ D j, i.val

private def diagramMeasure {n : ℕ} (D : GridDiagram n) : ℕ :=
  diagramBoxCount D * (n ^ 3 + 1) + diagramRowSum D

private lemma diagramRowSum_le_cube {n : ℕ} (D : GridDiagram n) : diagramRowSum D ≤ n ^ 3 := by
  have hcol : ∀ j : Fin n, ∑ i ∈ D j, i.val ≤ n ^ 2 := fun j ↦ by
    calc ∑ i ∈ D j, i.val ≤ ∑ _i ∈ D j, n := Finset.sum_le_sum fun i _ ↦ i.isLt.le
      _ = (D j).card * n := by simp
      _ ≤ n * n := Nat.mul_le_mul_right n (by simpa using Finset.card_le_univ (D j))
      _ = n ^ 2 := by ring
  calc diagramRowSum D ≤ ∑ _j : Fin n, n ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
    _ = n ^ 3 := by simp; ring

private lemma diagramMeasure_update_empty_lt {n : ℕ} {D : GridDiagram n} {c : Fin n}
    (hc : (D c).Nonempty) :
    diagramMeasure (Function.update D c ∅) < diagramMeasure D := by
  classical
  have hbox : diagramBoxCount (Function.update D c ∅) < diagramBoxCount D := by
    rw [diagramBoxCount, diagramBoxCount, ← Finset.add_sum_erase _ _ (Finset.mem_univ c),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ c), Function.update_self, Finset.card_empty,
      zero_add]
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
    exact Nat.lt_add_of_pos_left hc.card_pos
  have hrow := diagramRowSum_le_cube (Function.update D c ∅)
  have h2 := Nat.mul_le_mul_right (n ^ 3 + 1) hbox
  simp only [diagramMeasure] at h2 ⊢; nlinarith

private lemma diagramBoxCount_swapRows {n : ℕ} (s : Fin (n - 1)) (D : GridDiagram n) :
    diagramBoxCount (swapRows s D) = diagramBoxCount D :=
  Finset.sum_congr rfl fun j _ ↦ by
    rw [swapRows_def, Finset.card_image_of_injective _ (transposition s).injective]

private lemma sum_val_swapRows_col_le {n : ℕ} (s : Fin (n - 1)) (S : Finset (Fin n))
    (hS : strand s ∈ S → strandSucc s ∈ S) :
    (∑ i ∈ S.image (transposition s), i.val) ≤ ∑ i ∈ S, i.val := by
  by_cases h1 : strand s ∈ S
  · have h2 : strandSucc s ∈ S := hS h1
    have himg : S.image (transposition s) = S := by
      ext i; simp only [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩
        by_cases hA : a = strand s
        · subst hA; rwa [transposition_apply_strand]
        · by_cases hB : a = strandSucc s
          · subst hB; rwa [transposition_apply_strandSucc]
          · rwa [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hA hB]
      · intro hi
        refine ⟨transposition s i, ?_, by simp [transposition_eq_swap]⟩
        by_cases hA : i = strand s
        · subst hA; rwa [transposition_apply_strand]
        · by_cases hB : i = strandSucc s
          · subst hB; rwa [transposition_apply_strandSucc]
          · rwa [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hA hB]
    rw [himg]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ (transposition s).injective h]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hne : i ≠ strand s := fun he ↦ h1 (he ▸ hi)
    by_cases h2 : i = strandSucc s
    · subst h2; rw [transposition_apply_strandSucc, val_strand, val_strandSucc]; omega
    · rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hne h2]

private lemma sum_val_swapRows_col_lt {n : ℕ} (s : Fin (n - 1)) {S : Finset (Fin n)}
    (hnot : strand s ∉ S) (hmem : strandSucc s ∈ S) :
    (∑ i ∈ S.image (transposition s), i.val) < ∑ i ∈ S, i.val := by
  rw [Finset.sum_image fun _ _ _ _ h ↦ (transposition s).injective h]
  refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨strandSucc s, hmem, ?_⟩
  · have hne : i ≠ strand s := fun he ↦ hnot (he ▸ hi)
    by_cases h2 : i = strandSucc s
    · subst h2; rw [transposition_apply_strandSucc, val_strand, val_strandSucc]; omega
    · rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hne h2]
  · rw [transposition_apply_strandSucc, val_strand, val_strandSucc]; omega

private lemma diagramMeasure_swapRows_le {n : ℕ} {D : GridDiagram n} {s : Fin (n - 1)}
    (hD : ∀ j : Fin n, strand s ∈ D j → strandSucc s ∈ D j) :
    diagramMeasure (swapRows s D) ≤ diagramMeasure D := by
  rw [diagramMeasure, diagramMeasure, diagramBoxCount_swapRows]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun j _ ↦ sum_val_swapRows_col_le s (D j) (hD j)) _

private lemma diagramMeasure_swapRows_lt {n : ℕ} {D : GridDiagram n} {s : Fin (n - 1)}
    (hD : ∀ j : Fin n, strand s ∈ D j → strandSucc s ∈ D j)
    {j₀ : Fin n} (hnot : strand s ∉ D j₀) (hmem : strandSucc s ∈ D j₀) :
    diagramMeasure (swapRows s D) < diagramMeasure D := by
  rw [diagramMeasure, diagramMeasure, diagramBoxCount_swapRows]
  exact Nat.add_lt_add_left (Finset.sum_lt_sum (fun j _ ↦ sum_val_swapRows_col_le s (D j) (hD j))
    ⟨j₀, Finset.mem_univ j₀, sum_val_swapRows_col_lt s hnot hmem⟩) _

private lemma exists_northwest_orthodontia_step {n : ℕ} {D : GridDiagram n} (hNW : D.IsNorthwest)
    (hnot_lower : ∀ j : Fin n, (D j).Nonempty → ¬ IsLowerSet (D j : Set (Fin n)))
    (hne : ∃ j : Fin n, (D j).Nonempty) :
    ∃ (jStar : Fin n) (s : Fin (n - 1)),
      (∀ j : Fin n, (D j).Nonempty → jStar ≤ j) ∧
      (∀ j : Fin n, strand s ∉ D j) ∧
      strandSucc s ∈ D jStar ∧
      (swapRows s D).IsNorthwest := by
  let cols : Finset (Fin n) := Finset.univ.filter fun j ↦ (D j).Nonempty
  have hcols : cols.Nonempty := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let jStar := cols.min' hcols
  have hjStar_ne : (D jStar).Nonempty := (Finset.mem_filter.mp (Finset.min'_mem cols hcols)).2
  have hjStar_min : ∀ j : Fin n, (D j).Nonempty → jStar ≤ j := fun j hj ↦
    Finset.min'_le cols j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  have hred_ne : (reducedColumn (D jStar)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have heq : D jStar = initialPrefixFinset (D jStar) := by
      simpa [hemp] using (initialPrefixFinset_union_reducedColumn (D jStar)).symm
    exact hnot_lower jStar hjStar_ne (heq ▸ isLowerSet_initialPrefixFinset (D jStar))
  obtain ⟨b, hb⟩ := hred_ne
  obtain ⟨_, a, hab, ha_not⟩ := mem_reducedColumn_iff.mp hb
  let above : Finset (Fin n) := (D jStar).filter fun x ↦ a < x
  have habove : above.Nonempty :=
    ⟨b, Finset.mem_filter.mpr ⟨(mem_reducedColumn_iff.mp hb).1, hab⟩⟩
  let m := above.min' habove
  obtain ⟨hm_mem, ham⟩ := Finset.mem_filter.mp (Finset.min'_mem above habove)
  have hm_pos : 0 < m.val := lt_of_le_of_lt (Nat.zero_le a.val) ham
  let s : Fin (n - 1) := ⟨m.val - 1, by have := m.isLt; omega⟩
  have hsucc : strandSucc s = m := Fin.ext (by simp [s, val_strandSucc]; omega)
  have hstr_not_jStar : strand s ∉ D jStar := fun hmem ↦ by
    rcases lt_trichotomy (strand s) a with hlt | heq_a | hgt
    · have h1 : (strand s).val < a.val := hlt
      have h2 : a.val < m.val := ham
      simp only [s, val_strand] at h1
      omega
    · exact ha_not (heq_a ▸ hmem)
    · have h3 : m.val ≤ (strand s).val :=
        Finset.min'_le above (strand s) (Finset.mem_filter.mpr ⟨hmem, hgt⟩)
      simp only [s, val_strand] at h3
      omega
  have hall_not : ∀ j : Fin n, strand s ∉ D j := fun j hj ↦ by
    have hj_le : jStar ≤ j := hjStar_min j ⟨strand s, hj⟩
    have hj_lt : jStar < j := lt_of_le_of_ne hj_le fun h ↦ hstr_not_jStar (h ▸ hj)
    have hlt_s : strand s < strandSucc s := by
      rw [Fin.lt_def, val_strand, val_strandSucc]; omega
    exact hstr_not_jStar (hNW hlt_s hj_lt hj (hsucc ▸ hm_mem))
  exact ⟨jStar, s, hjStar_min, hall_not, hsucc ▸ hm_mem,
    hNW.swapRows_of_strand_imp_strandSucc fun j hj ↦ absurd hj (hall_not j)⟩

end StandardLeanAxiomsTheory

/-! ### Section 2: Canonical Pillar and `@[megatheorem_corollary]` Consequences -/

section CanonicalCharacterPillars

/-- **Demazure–Magyar Row-Swap Character Formula for Percentage-Avoiding Flagged Weyl Modules**
(M. Demazure, *Ann. Sci. Éc. Norm. Supér.* (4) **7** (1974), 53–88; H. H. Andersen,
*Invent. Math.* **79** (1985), 611–618; V. B. Mehta and A. Ramanathan, *Ann. of Math.* (2) **122**
(1985), 27–40; P. Magyar, *Adv. Math.* **134** (1998), 328–366 and *Comment. Math. Helv.* **73**
(1998), 603–636; V. Reiner and M. Shimozono, *J. Combin. Theory Ser. A* **82** (1998), 1–73):
over any field `K` of characteristic zero, if `D` is a percentage-avoiding $n \times n$ grid
diagram (`D.IsPercentageAvoiding`) and every column of `D` containing row `strandSucc r` also
contains row `strand r`, then exchanging rows `strand r` and `strandSucc r` transforms the dual
character `flaggedWeylDualChar K D` by the isobaric Demazure operator
`KeyPolynomial.isobaricDemazure ℤ r`. -/
megatheorem flaggedWeylDualChar_swapRows_eq_isobaricDemazure
    (K : Type*) [Field K] [CharZero K] {n : ℕ} (D : GridDiagram n) (r : Fin (n - 1))
    (hPA : D.IsPercentageAvoiding)
    (hD : ∀ j : Fin n, strandSucc r ∈ D j → strand r ∈ D j) :
    flaggedWeylDualChar K (swapRows r D) =
      KeyPolynomial.isobaricDemazure ℤ r (flaggedWeylDualChar K D)

/-- Specialization of `flaggedWeylDualChar_swapRows_eq_isobaricDemazure` to northwest grid diagrams
(`D.IsNorthwest`), including all Rothe and skyline diagrams. -/
@[megatheorem_corollary]
theorem flaggedWeylDualChar_swapRows_eq_isobaricDemazure_of_isNorthwest
    (K : Type*) [Field K] [CharZero K] {n : ℕ} (D : GridDiagram n) (r : Fin (n - 1))
    (hNW : D.IsNorthwest)
    (hD : ∀ j : Fin n, strandSucc r ∈ D j → strand r ∈ D j) :
    flaggedWeylDualChar K (swapRows r D) =
      KeyPolynomial.isobaricDemazure ℤ r (flaggedWeylDualChar K D) :=
  flaggedWeylDualChar_swapRows_eq_isobaricDemazure K D r hNW.isPercentageAvoiding hD

@[megatheorem_corollary]
private lemma adjDividedDiff_flaggedWeylDualChar_eq_isobaricDemazure_erase
    (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (D : GridDiagram n) (r : Fin (n - 1)) (j₀ : Fin n)
    (hNW : D.IsNorthwest)
    (hH1 : ∀ j : Fin n, strandSucc r ∈ D j → strand r ∈ D j)
    (hH2_mem : strand r ∈ D j₀)
    (hH2_le : ∀ i ∈ D j₀, i ≤ strand r)
    (hH3 : ∀ j : Fin n, j < j₀ → strand r ∈ D j → strandSucc r ∈ D j) :
    PaperLib.MvPolynomial.adjDividedDiff ℤ r (flaggedWeylDualChar K D) =
      KeyPolynomial.isobaricDemazure ℤ r
        (flaggedWeylDualChar K (Function.update D j₀ ((D j₀).erase (strand r)))) := by
  classical
  suffices hmain : ∀ (M : ℕ) (D : GridDiagram n) (r : Fin (n - 1)) (j₀ : Fin n),
      diagramMeasure D = M → D.IsNorthwest →
      (∀ j : Fin n, strandSucc r ∈ D j → strand r ∈ D j) →
      strand r ∈ D j₀ → (∀ i ∈ D j₀, i ≤ strand r) →
      (∀ j : Fin n, j < j₀ → strand r ∈ D j → strandSucc r ∈ D j) →
      PaperLib.MvPolynomial.adjDividedDiff ℤ r (flaggedWeylDualChar K D) =
        KeyPolynomial.isobaricDemazure ℤ r
          (flaggedWeylDualChar K (Function.update D j₀ ((D j₀).erase (strand r)))) from
    hmain (diagramMeasure D) D r j₀ rfl hNW hH1 hH2_mem hH2_le hH3
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro D r j₀ hM hNW hH1 hH2_mem hH2_le hH3
    let E : GridDiagram n := Function.update D j₀ ((D j₀).erase (strand r))
    have hE_NW : E.IsNorthwest := isNorthwest_update_erase_of_le hNW hH2_le
    by_cases hlow_j₀ : IsLowerSet (D j₀ : Set (Fin n))
    · have hlow_erase : IsLowerSet (E j₀ : Set (Fin n)) := fun a b hab ha ↦ by
        dsimp only [E] at ha ⊢
        rw [Finset.mem_coe, Function.update_self, Finset.mem_erase] at ha ⊢
        exact ⟨fun he ↦ ha.1 (le_antisymm (hH2_le a ha.2) (he ▸ hab)),
          Finset.mem_coe.mp (hlow_j₀ hab (Finset.mem_coe.mpr ha.2))⟩
      have hupd_eq : Function.update E j₀ ∅ = Function.update D j₀ ∅ := by
        ext j i; by_cases hj : j = j₀ <;> simp [E, hj]
      have hfacD := flaggedWeylDualChar_eq_prod_X_mul_update_empty_of_isLowerSet K hlow_j₀
      have hfacE := flaggedWeylDualChar_eq_prod_X_mul_update_empty_of_isLowerSet K hlow_erase
      dsimp only [E] at hfacE
      rw [hupd_eq, Function.update_self] at hfacE
      have hfix : rename (transposition r)
          (∏ i ∈ (D j₀).erase (strand r), (X i : MvPolynomial (Fin n) ℤ)) =
            ∏ i ∈ (D j₀).erase (strand r), X i := by
        refine rename_transposition_prod_X r
          ⟨fun h ↦ absurd rfl (Finset.mem_erase.mp h).1, fun h ↦ ?_⟩
        have hle := Fin.le_def.mp (hH2_le (strandSucc r) (Finset.mem_of_mem_erase h))
        simp only [val_strand, val_strandSucc] at hle; omega
      rw [hfacD, hfacE, ← Finset.mul_prod_erase (D j₀) (fun i ↦ (X i : MvPolynomial (Fin n) ℤ))
        hH2_mem, mul_comm (X (strand r)), mul_assoc, adjDividedDiff_mul_of_rename_eq r hfix,
        ← KeyPolynomial.isobaricDemazure_apply,
        KeyPolynomial.isobaricDemazure_mul_of_rename_eq r hfix]
    · by_cases hex_low : ∃ c : Fin n, (D c).Nonempty ∧ IsLowerSet (D c : Set (Fin n))
      · obtain ⟨c, hc_ne, hc_low⟩ := hex_low
        have hcj₀ : c ≠ j₀ := fun h ↦ hlow_j₀ (h ▸ hc_low)
        have hsym_c : strand r ∈ D c ↔ strandSucc r ∈ D c := by
          refine ⟨fun hrc ↦ ?_, hH1 c⟩
          rcases lt_or_gt_of_ne hcj₀ with hlt | hgt
          · exact hH3 c hlt hrc
          · exfalso; apply hlow_j₀; intro a b hab ha
            rw [Finset.mem_coe] at ha ⊢
            have hb_le : b ≤ strand r := hab.trans (hH2_le a ha)
            rcases eq_or_lt_of_le hb_le with rfl | hb_lt
            · exact hH2_mem
            · exact hNW hb_lt hgt
                (Finset.mem_coe.mp (hc_low hb_le (Finset.mem_coe.mpr hrc))) hH2_mem
        have hfix : rename (transposition r) (∏ i ∈ D c, (X i : MvPolynomial (Fin n) ℤ)) =
            ∏ i ∈ D c, X i := rename_transposition_prod_X r hsym_c
        let D' : GridDiagram n := Function.update D c ∅
        have hE_c : E c = D c := Function.update_of_ne hcj₀ _ D
        have hupd_comm : Function.update D' j₀ ((D' j₀).erase (strand r)) =
            Function.update E c ∅ := by
          ext j i
          by_cases hjc : j = c
          · subst hjc; simp [D', E, hcj₀]
          · by_cases hjj₀ : j = j₀
            · subst hjj₀; simp [D', E, hcj₀.symm]
            · simp [D', E, hjc, hjj₀]
        have hih := ih (diagramMeasure D') (hM ▸ diagramMeasure_update_empty_lt hc_ne) D' r j₀ rfl
          (hNW.update_empty c)
          (fun j hj ↦ by
            by_cases h : j = c
            · subst h; simp [D'] at hj
            · dsimp only [D'] at hj ⊢; rw [Function.update_of_ne h] at hj ⊢; exact hH1 j hj)
          (by simpa [D', hcj₀.symm] using hH2_mem)
          (fun i hi ↦ hH2_le i (by simpa [D', hcj₀.symm] using hi))
          (fun j hj hmem ↦ by
            by_cases h : j = c
            · subst h; simp [D'] at hmem
            · dsimp only [D'] at hmem ⊢
              rw [Function.update_of_ne h] at hmem ⊢; exact hH3 j hj hmem)
        rw [hupd_comm] at hih
        have hfacD := flaggedWeylDualChar_eq_prod_X_mul_update_empty_of_isLowerSet K hc_low
        have hfacE := flaggedWeylDualChar_eq_prod_X_mul_update_empty_of_isLowerSet K
          (j₀ := c) (D := E) (hE_c ▸ hc_low)
        rw [hE_c] at hfacE
        rw [hfacD, hfacE, adjDividedDiff_mul_of_rename_eq r hfix, hih,
          KeyPolynomial.isobaricDemazure_mul_of_rename_eq r hfix]
      · push Not at hex_low
        obtain ⟨jStar, s, hjStar_min, hs_not, hs_succ_mem, hswap_NW⟩ :=
          exists_northwest_orthodontia_step hNW hex_low ⟨j₀, ⟨strand r, hH2_mem⟩⟩
        have hs_ne_r : s ≠ r := fun h ↦ hs_not j₀ (h ▸ hH2_mem)
        have hs_ne_succ : (s : ℕ) ≠ (r : ℕ) + 1 := fun hsr ↦ by
          have hss_eq : strand s = strandSucc r :=
            Fin.ext (by simp [val_strand, val_strandSucc, hsr])
          have hlt_row : strand r < strandSucc s := by
            rw [Fin.lt_def, val_strand, val_strandSucc]; omega
          have hjStar_lt : jStar < j₀ := lt_of_le_of_ne (hjStar_min j₀ ⟨strand r, hH2_mem⟩) fun h ↦
            not_le_of_gt hlt_row (hH2_le (strandSucc s) (h ▸ hs_succ_mem))
          exact hs_not jStar
            (hss_eq ▸ hH3 jStar hjStar_lt (hNW hlt_row hjStar_lt hH2_mem hs_succ_mem))
        have hs_imp : ∀ j : Fin n, strand s ∈ D j → strandSucc s ∈ D j :=
          fun j hj ↦ absurd hj (hs_not j)
        let D' : GridDiagram n := swapRows s D
        have hcharD : flaggedWeylDualChar K D =
            KeyPolynomial.isobaricDemazure ℤ s (flaggedWeylDualChar K D') := by
          conv_lhs => rw [← swapRows_swapRows s D]
          exact flaggedWeylDualChar_swapRows_eq_isobaricDemazure_of_isNorthwest K D' s hswap_NW
            fun j hj ↦ by
              rw [mem_swapRows_iff, transposition_apply_strandSucc] at hj
              exact absurd hj (hs_not j)
        have hE_not : ∀ j : Fin n, strand s ∉ E j := fun j hj ↦ by
          by_cases hjj₀ : j = j₀
          · subst hjj₀; dsimp only [E] at hj; rw [Function.update_self] at hj
            exact hs_not j (Finset.mem_of_mem_erase hj)
          · dsimp only [E] at hj; rw [Function.update_of_ne hjj₀] at hj; exact hs_not j hj
        have hE'_NW : (swapRows s E).IsNorthwest :=
          hE_NW.swapRows_of_strand_imp_strandSucc fun j hj ↦ absurd hj (hE_not j)
        have hcharE : flaggedWeylDualChar K E =
            KeyPolynomial.isobaricDemazure ℤ s (flaggedWeylDualChar K (swapRows s E)) := by
          conv_lhs => rw [← swapRows_swapRows s E]
          exact flaggedWeylDualChar_swapRows_eq_isobaricDemazure_of_isNorthwest K (swapRows s E) s
            hE'_NW fun j hj ↦ by
              rw [mem_swapRows_iff, transposition_apply_strandSucc] at hj
              exact absurd hj (hE_not j)
        have hmeas_D' : diagramMeasure D' < M :=
          hM ▸ diagramMeasure_swapRows_lt hs_imp (hs_not jStar) hs_succ_mem
        by_cases hsr : (s : ℕ) + 1 = (r : ℕ)
        · -- Adjacent case `s + 1 = r`: step further to `D'' = swapRows r (swapRows s D)`.
          have hsucc_eq : strandSucc s = strand r :=
            Fin.ext (by simp [val_strand, val_strandSucc, hsr])
          have hD'_not_r : ∀ j : Fin n, strand r ∉ D' j := fun j hj ↦ by
            rw [mem_swapRows_iff, ← hsucc_eq, transposition_apply_strandSucc] at hj
            exact hs_not j hj
          let D'' : GridDiagram n := swapRows r D'
          have hD''_NW : D''.IsNorthwest :=
            hswap_NW.swapRows_of_strand_imp_strandSucc fun j hj ↦ absurd hj (hD'_not_r j)
          have hcharD' : flaggedWeylDualChar K D' =
              KeyPolynomial.isobaricDemazure ℤ r (flaggedWeylDualChar K D'') := by
            conv_lhs => rw [← swapRows_swapRows r D']
            exact flaggedWeylDualChar_swapRows_eq_isobaricDemazure_of_isNorthwest K D'' r hD''_NW
              fun j hj ↦ by
                rw [mem_swapRows_iff, transposition_apply_strandSucc] at hj
                exact absurd hj (hD'_not_r j)
          have htr_r_s : transposition r (strand s) = strand s := by
            apply Fin.ext; simp only [val_transposition_apply, val_strand]; split_ifs <;> omega
          have htr_s_r1 : transposition s (strandSucc r) = strandSucc r := by
            apply Fin.ext; simp only [val_transposition_apply, val_strandSucc]; split_ifs <;> omega
          have hD''_s : ∀ j : Fin n, strand s ∈ D'' j ↔ strand r ∈ D j := fun j ↦ by
            rw [mem_swapRows_iff, mem_swapRows_iff, htr_r_s, transposition_apply_strand, hsucc_eq]
          have hD''_s1 : ∀ j : Fin n, strandSucc s ∈ D'' j ↔ strandSucc r ∈ D j := fun j ↦ by
            rw [mem_swapRows_iff, mem_swapRows_iff, hsucc_eq, transposition_apply_strand, htr_s_r1]
          have hD''_le : ∀ i ∈ D'' j₀, i ≤ strand s := fun i hi ↦ by
            by_contra hgt; push Not at hgt
            rw [mem_swapRows_iff, mem_swapRows_iff] at hi
            by_cases hi1 : i = strand r
            · subst hi1; rw [transposition_apply_strand, htr_s_r1] at hi
              have hle := Fin.le_def.mp (hH2_le (strandSucc r) hi)
              simp only [val_strand, val_strandSucc] at hle; omega
            · by_cases hi2 : i = strandSucc r
              · subst hi2
                rw [transposition_apply_strandSucc, ← hsucc_eq,
                  transposition_apply_strandSucc] at hi
                exact hs_not j₀ hi
              · have ht1 : transposition r i = i := by
                  rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
                have hi_gt : (s : ℕ) < i.val := by simpa [val_strand] using Fin.lt_def.mp hgt
                have hi_ne_r : i.val ≠ (r : ℕ) := fun he ↦
                  hi1 (Fin.ext (by simpa [val_strand] using he))
                have ht2 : transposition s i = i := by
                  apply Fin.ext; simp only [val_transposition_apply]; split_ifs <;> omega
                rw [ht1, ht2] at hi
                have hle_r : i.val ≤ (r : ℕ) := by
                  simpa [val_strand] using Fin.le_def.mp (hH2_le i hi)
                omega
          have hmeas_D'' : diagramMeasure D'' < M :=
            (diagramMeasure_swapRows_le fun j hj ↦ absurd hj (hD'_not_r j)).trans_lt hmeas_D'
          have hE'_not_r : ∀ j : Fin n, strand r ∉ swapRows s E j := fun j hj ↦ by
            rw [mem_swapRows_iff, ← hsucc_eq, transposition_apply_strandSucc] at hj
            exact hE_not j hj
          have hE''_NW : (swapRows r (swapRows s E)).IsNorthwest :=
            hE'_NW.swapRows_of_strand_imp_strandSucc fun j hj ↦ absurd hj (hE'_not_r j)
          have hcharE' : flaggedWeylDualChar K (swapRows s E) =
              KeyPolynomial.isobaricDemazure ℤ r
                (flaggedWeylDualChar K (swapRows r (swapRows s E))) := by
            conv_lhs => rw [← swapRows_swapRows r (swapRows s E)]
            exact flaggedWeylDualChar_swapRows_eq_isobaricDemazure_of_isNorthwest K _ r hE''_NW
              fun j hj ↦ by
                rw [mem_swapRows_iff, transposition_apply_strandSucc] at hj
                exact absurd hj (hE'_not_r j)
          have hE''_eq : swapRows r (swapRows s E) =
              Function.update D'' j₀ ((D'' j₀).erase (strand s)) := by
            ext j i
            by_cases hjj₀ : j = j₀
            · subst hjj₀
              dsimp only [D'', D', E]
              rw [Function.update_self, Finset.mem_erase, mem_swapRows_iff, mem_swapRows_iff,
                mem_swapRows_iff, mem_swapRows_iff, Function.update_self, Finset.mem_erase]
              refine and_congr_left' (not_congr ⟨fun h ↦ ?_, fun h ↦ by
                rw [h, htr_r_s, transposition_apply_strand, hsucc_eq]⟩)
              have h2 : transposition s (strand r) = strand s := by
                rw [← hsucc_eq, transposition_apply_strandSucc]
              have h3 := congrArg (transposition r) (congrArg (transposition s) h)
              simp only [transposition_eq_swap, Equiv.swap_apply_self] at h3
              rw [← transposition_eq_swap, ← transposition_eq_swap, h2, htr_r_s] at h3
              exact h3
            · simp [D'', D', E, hjj₀]
          have hih := ih (diagramMeasure D'') hmeas_D'' D'' s j₀ rfl hD''_NW
            (fun j hj ↦ (hD''_s j).mpr (hH1 j ((hD''_s1 j).mp hj)))
            ((hD''_s j₀).mpr hH2_mem) hD''_le
            (fun j hj hmem ↦ (hD''_s1 j).mpr (hH3 j hj ((hD''_s j).mp hmem)))
          rw [← hE''_eq] at hih
          have hbraid := LinearMap.congr_fun
            (KeyPolynomial.isobaricDemazure_braid (R := ℤ) (r := s) (s := r) (Or.inl hsr))
            (flaggedWeylDualChar K (swapRows r (swapRows s E)))
          simp only [mul_apply_eq_comp] at hbraid
          rw [hcharD, hcharD', adjDividedDiff_isobaricDemazure_isobaricDemazure hsr, hih,
            hbraid, ← hcharE', ← hcharE]
        · -- Distant case `|s - r| ≥ 2`.
          have hdist : (r : ℕ) + 2 ≤ (s : ℕ) ∨ (s : ℕ) + 2 ≤ (r : ℕ) := by
            have hne_val : (s : ℕ) ≠ (r : ℕ) := fun h ↦ hs_ne_r (Fin.ext h)
            omega
          have htr_r : transposition s (strand r) = strand r := by
            apply Fin.ext; simp only [val_transposition_apply, val_strand]; split_ifs <;> omega
          have htr_r1 : transposition s (strandSucc r) = strandSucc r := by
            apply Fin.ext; simp only [val_transposition_apply, val_strandSucc]; split_ifs <;> omega
          have hD'_le : ∀ i ∈ D' j₀, i ≤ strand r := fun i hi ↦ by
            rw [mem_swapRows_iff] at hi
            have hle_tr : (transposition s i).val ≤ (r : ℕ) := by
              simpa [val_strand] using Fin.le_def.mp (hH2_le _ hi)
            rw [Fin.le_def, val_strand]; simp only [val_transposition_apply] at hle_tr
            split_ifs at hle_tr <;> omega
          have hE'_eq : swapRows s E = Function.update D' j₀ ((D' j₀).erase (strand r)) := by
            ext j i
            by_cases hjj₀ : j = j₀
            · subst hjj₀
              dsimp only [D', E]
              rw [Function.update_self, Finset.mem_erase, mem_swapRows_iff, mem_swapRows_iff,
                Function.update_self, Finset.mem_erase]
              refine and_congr_left' (not_congr ⟨fun h ↦ ?_, fun h ↦ h ▸ htr_r⟩)
              have h' := congrArg (transposition s) h
              rw [transposition_eq_swap, Equiv.swap_apply_self,
                ← transposition_eq_swap, htr_r] at h'
              exact h'
            · simp [D', E, hjj₀]
          have hih := ih (diagramMeasure D') hmeas_D' D' r j₀ rfl hswap_NW
            (fun j hj ↦ by
              rw [mem_swapRows_iff, htr_r1] at hj; rw [mem_swapRows_iff, htr_r]; exact hH1 j hj)
            (by rw [mem_swapRows_iff, htr_r]; exact hH2_mem) hD'_le
            (fun j hj hmem ↦ by
              rw [mem_swapRows_iff, htr_r] at hmem
              rw [mem_swapRows_iff, htr_r1]; exact hH3 j hj hmem)
          rw [← hE'_eq] at hih
          have hcomm := LinearMap.congr_fun
            (KeyPolynomial.isobaricDemazure_comm (R := ℤ) hdist)
            (flaggedWeylDualChar K (swapRows s E))
          simp only [mul_apply_eq_comp] at hcomm
          rw [hcharD, adjDividedDiff_isobaricDemazure_comm hdist, hih, ← hcomm, ← hcharE]

private lemma swapRows_update_erase_rotheDiagram_mul_transposition {n : ℕ}
    (w : Equiv.Perm (Fin n)) {r : Fin (n - 1)} (hr : w (strand r) < w (strandSucc r)) :
    let w' := w * transposition r
    let j₀ := w (strand r)
    swapRows r (Function.update (rotheDiagram w') j₀
      ((rotheDiagram w' j₀).erase (strand r))) = rotheDiagram w := by
  classical
  intro w' j₀
  have hw'_apply : ∀ i : Fin n, w' i = w (transposition r i) := fun _ ↦ rfl
  have hw'_symm : ∀ j : Fin n, w'.symm j = transposition r (w.symm j) := fun j ↦ by
    apply w'.injective
    rw [Equiv.apply_symm_apply, hw'_apply, transposition_eq_swap, Equiv.swap_apply_self,
      Equiv.apply_symm_apply]
  have htr_lt_strand : ∀ i : Fin n, transposition r i < strand r ↔ i < strand r := fun i ↦ by
    rw [Fin.lt_def, Fin.lt_def, val_transposition_apply, val_strand]; split_ifs <;> omega
  ext j i
  rw [mem_swapRows_iff, mem_rotheDiagram_iff]
  by_cases hj : j = j₀
  · subst hj
    rw [Function.update_self, Finset.mem_erase, mem_rotheDiagram_iff, hw'_apply, hw'_symm,
      transposition_eq_swap, Equiv.swap_apply_self, Equiv.symm_apply_apply,
      ← transposition_eq_swap, transposition_apply_strand]
    have hlt_iff : transposition r i ≠ strand r ∧ transposition r i < strandSucc r ↔
        i < strand r := by
      rw [← htr_lt_strand i]
      refine ⟨fun ⟨hne, hlt⟩ ↦ ?_, fun hlt ↦ ⟨ne_of_lt hlt, ?_⟩⟩
      · have h1 : (transposition r i).val < (r : ℕ) + 1 := by
          simpa [val_strandSucc] using Fin.lt_def.mp hlt
        have h2 : (transposition r i).val ≠ (r : ℕ) := fun he ↦
          hne (Fin.ext (by simpa [val_strand] using he))
        rw [Fin.lt_def, val_strand]; omega
      · have h1 : (transposition r i).val < (r : ℕ) := by
          simpa [val_strand] using Fin.lt_def.mp hlt
        rw [Fin.lt_def, val_strandSucc]; omega
    tauto
  · rw [Function.update_of_ne hj, mem_rotheDiagram_iff, hw'_apply, hw'_symm,
      transposition_eq_swap, Equiv.swap_apply_self, ← transposition_eq_swap]
    have hne_s : w.symm j ≠ strand r := fun h ↦ hj (by simpa [j₀] using congrArg w h)
    by_cases hj1 : j = w (strandSucc r)
    · subst hj1
      rw [Equiv.symm_apply_apply, transposition_apply_strandSucc, htr_lt_strand]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans (by rw [Fin.lt_def, val_strand, val_strandSucc]; omega)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
      have hne_i : i ≠ strand r := fun he ↦ by subst he; exact not_lt_of_gt hr h1
      have h2' : i.val < (r : ℕ) + 1 := by simpa [val_strandSucc] using Fin.lt_def.mp h2
      have hne_i' : i.val ≠ (r : ℕ) := fun he ↦ hne_i (Fin.ext (by simpa [val_strand] using he))
      rw [Fin.lt_def, val_strand]; omega
    · have hne_s1 : w.symm j ≠ strandSucc r := fun h ↦ hj1 (by simpa using congrArg w h)
      have htr_lt_other : transposition r i < transposition r (w.symm j) ↔ i < w.symm j := by
        rw [Fin.lt_def, Fin.lt_def, val_transposition_apply, val_transposition_apply]
        have h1 : (w.symm j).val ≠ (r : ℕ) := fun he ↦
          hne_s (Fin.ext (by simpa [val_strand] using he))
        have h2 : (w.symm j).val ≠ (r : ℕ) + 1 := fun he ↦
          hne_s1 (Fin.ext (by simpa [val_strandSucc] using he))
        split_ifs <;> omega
      rw [htr_lt_other]

/-- **Rothe Diagram Divided-Difference Recursion**: over any field `K` of characteristic zero,
whenever `w (strand r) < w (strandSucc r)`, the dual character of `rotheDiagram w` is obtained by
applying `PaperLib.MvPolynomial.adjDividedDiff ℤ r` to the dual character of
`rotheDiagram (w * transposition r)`. -/
@[megatheorem_corollary]
theorem flaggedWeylDualChar_rotheDiagram_eq_adjDividedDiff_mul_transposition
    (K : Type*) [Field K] [CharZero K] {n : ℕ} (w : Equiv.Perm (Fin n)) {r : Fin (n - 1)}
    (hr : w (strand r) < w (strandSucc r)) :
    flaggedWeylDualChar K (rotheDiagram w) =
      PaperLib.MvPolynomial.adjDividedDiff ℤ r
        (flaggedWeylDualChar K (rotheDiagram (w * transposition r))) := by
  classical
  let w' : Equiv.Perm (Fin n) := w * transposition r
  let j₀ : Fin n := w (strand r)
  have hw'_symm : ∀ j : Fin n, w'.symm j = transposition r (w.symm j) := fun j ↦ by
    apply w'.injective; rw [Equiv.apply_symm_apply]; symm
    change w (transposition r (transposition r (w.symm j))) = j
    rw [transposition_eq_swap, Equiv.swap_apply_self, Equiv.apply_symm_apply]
  have hw'_r : w' (strand r) = w (strandSucc r) := by
    change w (transposition r (strand r)) = _; rw [transposition_apply_strand]
  have hw'_r1 : w' (strandSucc r) = w (strand r) := by
    change w (transposition r (strandSucc r)) = _; rw [transposition_apply_strandSucc]
  have hw'_symm_j₀ : w'.symm j₀ = strandSucc r := by
    rw [hw'_symm, Equiv.symm_apply_apply, transposition_apply_strand]
  have hH1 : ∀ j : Fin n, strandSucc r ∈ rotheDiagram w' j → strand r ∈ rotheDiagram w' j := by
    intro j hj
    rw [mem_rotheDiagram_iff] at hj ⊢; rw [hw'_r1] at hj; rw [hw'_r]
    exact ⟨hj.1.trans hr, (by rw [Fin.lt_def, val_strand, val_strandSucc]; omega :
      strand r < strandSucc r).trans hj.2⟩
  have hH2_mem : strand r ∈ rotheDiagram w' j₀ := by
    rw [mem_rotheDiagram_iff, hw'_r, hw'_symm_j₀]
    exact ⟨hr, by rw [Fin.lt_def, val_strand, val_strandSucc]; omega⟩
  have hH2_le : ∀ i ∈ rotheDiagram w' j₀, i ≤ strand r := fun i hi ↦ by
    rw [mem_rotheDiagram_iff, hw'_symm_j₀] at hi
    have h1 : i.val < (r : ℕ) + 1 := by simpa [val_strandSucc] using Fin.lt_def.mp hi.2
    rw [Fin.le_def, val_strand]; omega
  have hH3 : ∀ j : Fin n, j < j₀ → strand r ∈ rotheDiagram w' j →
      strandSucc r ∈ rotheDiagram w' j := fun j hj hmem ↦ by
    rw [mem_rotheDiagram_iff] at hmem ⊢; rw [hw'_r1]; refine ⟨hj, ?_⟩
    have hne : w'.symm j ≠ strandSucc r := fun he ↦
      ne_of_lt hj (by simpa [j₀, hw'_r1] using congrArg w' he)
    have h1 : (r : ℕ) < (w'.symm j).val := by simpa [val_strand] using Fin.lt_def.mp hmem.2
    have h2 : (w'.symm j).val ≠ (r : ℕ) + 1 := fun he ↦
      hne (Fin.ext (by simpa [val_strandSucc] using he))
    rw [Fin.lt_def, val_strandSucc]; omega
  let E : GridDiagram n := Function.update (rotheDiagram w') j₀
    ((rotheDiagram w' j₀).erase (strand r))
  have hE_NW : E.IsNorthwest :=
    isNorthwest_update_erase_of_le (isNorthwest_rotheDiagram w') hH2_le
  have hE_dom : ∀ j : Fin n, strandSucc r ∈ E j → strand r ∈ E j := fun j hj ↦ by
    by_cases hjj₀ : j = j₀
    · subst hjj₀; dsimp only [E] at hj; rw [Function.update_self] at hj
      have hle := Fin.le_def.mp (hH2_le (strandSucc r) (Finset.mem_of_mem_erase hj))
      simp only [val_strand, val_strandSucc] at hle; omega
    · dsimp only [E] at hj ⊢; rw [Function.update_of_ne hjj₀] at hj ⊢; exact hH1 j hj
  rw [← swapRows_update_erase_rotheDiagram_mul_transposition w hr,
    flaggedWeylDualChar_swapRows_eq_isobaricDemazure_of_isNorthwest K E r hE_NW hE_dom,
    ← adjDividedDiff_flaggedWeylDualChar_eq_isobaricDemazure_erase K (rotheDiagram w') r j₀
      (isNorthwest_rotheDiagram w') hH1 hH2_mem hH2_le hH3]

private lemma schubertDemazurePoly_eq_adjDividedDiff_mul_transposition (R : Type*) [CommRing R]
    {n : ℕ} (w : Equiv.Perm (Fin n)) {r : Fin (n - 1)} (hr : w (strand r) < w (strandSucc r)) :
    PaperLib.MvPolynomial.schubertDemazurePoly R w =
      PaperLib.MvPolynomial.adjDividedDiff R r
        (PaperLib.MvPolynomial.schubertDemazurePoly R (w * transposition r)) := by
  have hnot_desc : ¬ (TauCeti.permCoxeterSystem n).IsRightDescent w r := by
    rw [TauCeti.isRightDescent_permCoxeterSystem_iff]; exact not_lt_of_gt hr
  have hlen_mul : (TauCeti.permCoxeterSystem n).length (w * transposition r) =
      (TauCeti.permCoxeterSystem n).length w + 1 := by
    simpa [TauCeti.permCoxeterSystem_simple] using
      (TauCeti.permCoxeterSystem n).not_isRightDescent_iff.mp hnot_desc
  have hw0 := PaperLib.MvPolynomial.isLongest_permCoxeterSystem_revPerm n
  have hcomp_w : (TauCeti.permCoxeterSystem n).length (w⁻¹ * Fin.revPerm) +
      (TauCeti.permCoxeterSystem n).length w =
      (TauCeti.permCoxeterSystem n).length (Fin.revPerm : Equiv.Perm (Fin n)) := by
    have := hw0.length_mul_add_length w⁻¹; rwa [(TauCeti.permCoxeterSystem n).length_inv] at this
  have hcomp_wr : (TauCeti.permCoxeterSystem n).length ((w * transposition r)⁻¹ * Fin.revPerm) +
      (TauCeti.permCoxeterSystem n).length (w * transposition r) =
      (TauCeti.permCoxeterSystem n).length (Fin.revPerm : Equiv.Perm (Fin n)) := by
    have := hw0.length_mul_add_length (w * transposition r)⁻¹
    rwa [(TauCeti.permCoxeterSystem n).length_inv] at this
  have htr_inv : (transposition r)⁻¹ = transposition r := by
    rw [transposition_eq_swap]; exact Equiv.swap_inv _ _
  have hprod_eq :
      transposition r * ((w * transposition r)⁻¹ * Fin.revPerm) = w⁻¹ * Fin.revPerm := by
    rw [mul_inv_rev, htr_inv, ← mul_assoc, ← mul_assoc, transposition_eq_swap,
      Equiv.swap_mul_self, one_mul]
  have hlen_tr : (TauCeti.permCoxeterSystem n).length (transposition r) = 1 := by
    rw [← TauCeti.permCoxeterSystem_simple, (TauCeti.permCoxeterSystem n).length_simple]
  have hlen_add : (TauCeti.permCoxeterSystem n).length
      (transposition r * ((w * transposition r)⁻¹ * Fin.revPerm)) =
      (TauCeti.permCoxeterSystem n).length (transposition r) +
        (TauCeti.permCoxeterSystem n).length ((w * transposition r)⁻¹ * Fin.revPerm) := by
    rw [hprod_eq, hlen_tr]; omega
  rw [PaperLib.MvPolynomial.schubertDemazurePoly_def,
    PaperLib.MvPolynomial.schubertDemazurePoly_def, ← hprod_eq,
    ← PaperLib.MvPolynomial.permDividedDiff_mul_of_length_add hlen_add,
    PaperLib.MvPolynomial.permDividedDiff_transposition]
  rfl

/-- **Kraśkiewicz–Pragacz Theorem** (W. Kraśkiewicz and P. Pragacz, *C. R. Acad. Sci. Paris Sér. I
Math.* **304** (1987), 209–211; *European J. Combin.* **25** (2004), 1327–1344, Theorem 4.1;
P. Magyar, *Comment. Math. Helv.* **73** (1998), 603–636): over any field `K` of characteristic zero
and for every permutation `w : Equiv.Perm (Fin n)`, the dual character
`flaggedWeylDualChar K (rotheDiagram w)` of the flagged Weyl module of the Rothe diagram `D(w)`
equals the Schubert polynomial `PaperLib.MvPolynomial.schubertDemazurePoly ℤ w`. -/
@[megatheorem_corollary]
theorem flaggedWeylDualChar_rotheDiagram_eq_schubertDemazurePoly
    (K : Type*) [Field K] [CharZero K] {n : ℕ} (w : Equiv.Perm (Fin n)) :
    flaggedWeylDualChar K (rotheDiagram w) = PaperLib.MvPolynomial.schubertDemazurePoly ℤ w := by
  suffices hmain : ∀ (k : ℕ) (u : Equiv.Perm (Fin n)),
      (TauCeti.permCoxeterSystem n).length (u⁻¹ * Fin.revPerm) = k →
      flaggedWeylDualChar K (rotheDiagram u) = PaperLib.MvPolynomial.schubertDemazurePoly ℤ u from
    hmain ((TauCeti.permCoxeterSystem n).length (w⁻¹ * Fin.revPerm)) w rfl
  intro k
  induction k with
  | zero =>
    intro u hu
    have hu_eq : u = Fin.revPerm :=
      inv_mul_eq_one.mp ((TauCeti.permCoxeterSystem n).length_eq_zero_iff.mp hu)
    rw [hu_eq, flaggedWeylDualChar_rotheDiagram_revPerm_eq_schubertDemazurePoly]
  | succ k ih =>
    intro u hu
    obtain ⟨ω, hω, hω_prod⟩ := (TauCeti.permCoxeterSystem n).exists_isReduced (u⁻¹ * Fin.revPerm)
    cases ω with
    | nil =>
      have hlen0 : (TauCeti.permCoxeterSystem n).length (u⁻¹ * Fin.revPerm) = 0 := by
        rw [hω_prod, hω.eq, List.length_nil]
      omega
    | cons r ω' =>
      have htr_inv : (transposition r)⁻¹ = transposition r := by
        rw [transposition_eq_swap]; exact Equiv.swap_inv _ _
      have hprod_eq : (TauCeti.permCoxeterSystem n).simple r * (u⁻¹ * Fin.revPerm) =
          (u * transposition r)⁻¹ * Fin.revPerm := by
        rw [TauCeti.permCoxeterSystem_simple, mul_inv_rev, htr_inv, mul_assoc]
      have hword : (u * transposition r)⁻¹ * Fin.revPerm =
          (TauCeti.permCoxeterSystem n).wordProd ω' := by
        rw [← hprod_eq, hω_prod, CoxeterSystem.wordProd_cons,
          (TauCeti.permCoxeterSystem n).simple_mul_simple_cancel_left]
      have hlen_ur_rev :
          (TauCeti.permCoxeterSystem n).length ((u * transposition r)⁻¹ * Fin.revPerm) = k := by
        have h1 : (r :: ω').length = k + 1 := by rw [← hω.eq, ← hω_prod, hu]
        have h2 : (TauCeti.permCoxeterSystem n).length ((TauCeti.permCoxeterSystem n).wordProd ω') =
            ω'.length := by simpa using (hω.drop 1).eq
        rw [hword, h2]; simp only [List.length_cons] at h1; omega
      have hw0 := PaperLib.MvPolynomial.isLongest_permCoxeterSystem_revPerm n
      have hcomp_u : (TauCeti.permCoxeterSystem n).length (u⁻¹ * Fin.revPerm) +
          (TauCeti.permCoxeterSystem n).length u =
          (TauCeti.permCoxeterSystem n).length (Fin.revPerm : Equiv.Perm (Fin n)) := by
        have := hw0.length_mul_add_length u⁻¹
        rwa [(TauCeti.permCoxeterSystem n).length_inv] at this
      have hcomp_ur : (TauCeti.permCoxeterSystem n).length ((u * transposition r)⁻¹ * Fin.revPerm) +
          (TauCeti.permCoxeterSystem n).length (u * transposition r) =
          (TauCeti.permCoxeterSystem n).length (Fin.revPerm : Equiv.Perm (Fin n)) := by
        have := hw0.length_mul_add_length (u * transposition r)⁻¹
        rwa [(TauCeti.permCoxeterSystem n).length_inv] at this
      have hnot_desc : ¬ (TauCeti.permCoxeterSystem n).IsRightDescent u r := by
        rw [(TauCeti.permCoxeterSystem n).isRightDescent_iff, TauCeti.permCoxeterSystem_simple]
        omega
      have hr_lt : u (strand r) < u (strandSucc r) := by
        rw [TauCeti.isRightDescent_permCoxeterSystem_iff] at hnot_desc
        exact lt_of_le_of_ne (not_lt.mp hnot_desc) (u.injective.ne (strand_ne_strandSucc r))
      rw [flaggedWeylDualChar_rotheDiagram_eq_adjDividedDiff_mul_transposition K u hr_lt,
        schubertDemazurePoly_eq_adjDividedDiff_mul_transposition ℤ u hr_lt,
        ih (u * transposition r) hlen_ur_rev]

/-- **Demazure Skyline Character Theorem (bounded composition parts `α i ≤ n`)**: over any field
`K` of characteristic zero, when every part of `α : Fin n → ℕ` satisfies `α i ≤ n`, the dual
character `flaggedWeylDualChar K (skylineGrid α)` equals `KeyPolynomial.keyPolynomial ℤ α`. -/
@[megatheorem_corollary]
theorem flaggedWeylDualChar_skylineGrid_eq_keyPolynomial (K : Type*) [Field K] [CharZero K]
    {n : ℕ} {α : Fin n → ℕ} (hle : ∀ i : Fin n, α i ≤ n) :
    flaggedWeylDualChar K (skylineGrid α) = KeyPolynomial.keyPolynomial ℤ α := by
  suffices hmain : ∀ (m : ℕ) (β : Fin n → ℕ),
      KeyPolynomial.compInvCount β = m → (∀ i : Fin n, β i ≤ n) →
        flaggedWeylDualChar K (skylineGrid β) = KeyPolynomial.keyPolynomial ℤ β from
    hmain (KeyPolynomial.compInvCount α) α rfl hle
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro β hm hβ_le
    by_cases h0 : KeyPolynomial.compInvCount β = 0
    · have hanti : Antitone β := (KeyPolynomial.compInvCount_eq_zero_iff_antitone β).mp h0
      rw [flaggedWeylDualChar_skylineGrid_of_antitone K hanti,
        KeyPolynomial.keyPolynomial_of_antitone hanti,
        diagramMonomial_eq_monomial_diagramRowWeight, KeyPolynomial.compMonomial_eq_prod_X_pow,
        MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hwt : diagramRowWeight (skylineGrid β) i = β i := by
        rw [diagramRowWeight_apply]
        have hflt : (Finset.univ.filter fun j : Fin n ↦ i ∈ skylineGrid β j) =
            Finset.univ.filter fun j : Fin n ↦ j.val < β i := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_skylineGrid_iff]
        rw [hflt, Fin.card_filter_val_lt, Nat.min_eq_right (hβ_le i)]
      rw [hwt]
    · obtain ⟨r, hr⟩ := KeyPolynomial.exists_ascent_of_not_antitone
        (mt (KeyPolynomial.compInvCount_eq_zero_iff_antitone β).mpr h0)
      let γ := KeyPolynomial.adjSwap β r
      have hγ_le : ∀ i : Fin n, γ i ≤ n := fun i ↦ by
        change KeyPolynomial.adjSwap β r i ≤ n
        rw [KeyPolynomial.adjSwap_apply]; exact hβ_le _
      have hcr : KeyPolynomial.compInvCount γ < m :=
        hm ▸ Nat.lt_of_succ_le (KeyPolynomial.compInvCount_adjSwap_of_lt hr).le
      have hdom : ∀ j : Fin n, strandSucc r ∈ skylineGrid γ j → strand r ∈ skylineGrid γ j := by
        intro j hj
        rw [mem_skylineGrid_iff] at hj ⊢
        have h1 : γ (strandSucc r) = β (strand r) := by simp [γ, KeyPolynomial.adjSwap_apply]
        have h2 : γ (strand r) = β (strandSucc r) := by simp [γ, KeyPolynomial.adjSwap_apply]
        omega
      have hgrid : skylineGrid β = swapRows r (skylineGrid γ) := by
        rw [swapRows_skylineGrid, KeyPolynomial.adjSwap_adjSwap]
      rw [hgrid, flaggedWeylDualChar_swapRows_eq_isobaricDemazure K (skylineGrid γ) r
          (isPercentageAvoiding_skylineGrid γ) hdom,
        ih _ hcr γ rfl hγ_le, KeyPolynomial.keyPolynomial_eq_isobaricDemazure_of_lt hr]

/-- **Demazure Skyline Character Theorem (arbitrary weak compositions)**: over any field `K` of
characteristic zero and for every weak composition `α : Fin n → ℕ`, the dual character of the
un-truncated padded skyline grid `fullSkylineGrid α` equals the `Fin.castLE` variable embedding of
`KeyPolynomial.keyPolynomial ℤ α`. -/
@[megatheorem_corollary]
theorem flaggedWeylDualChar_fullSkylineGrid_eq_rename_keyPolynomial (K : Type*) [Field K]
    [CharZero K] {n : ℕ} (α : Fin n → ℕ) :
    flaggedWeylDualChar K (fullSkylineGrid α) =
      rename (Fin.castLE (le_skylineGridSize_left α)) (KeyPolynomial.keyPolynomial ℤ α) := by
  have hpad_le :
      ∀ i : Fin (skylineGridSize α), padComposition α i ≤ skylineGridSize α := fun i ↦ by
    by_cases hi : i.val < n
    · rw [padComposition_apply_of_lt α hi]
      exact (Finset.le_sup (f := α) (Finset.mem_univ ⟨i.val, hi⟩)).trans (le_max_right n _)
    · rw [padComposition_apply_of_ge α (not_lt.mp hi)]
      exact Nat.zero_le _
  rw [fullSkylineGrid_def, flaggedWeylDualChar_skylineGrid_eq_keyPolynomial K hpad_le,
    keyPolynomial_padComposition_eq_rename ℤ α]

/-- Over any field `K` of characteristic zero and for every weak composition `α : Fin n → ℕ` (with
no part-size bound), projecting `flaggedWeylDualChar K (fullSkylineGrid α)` back to
`MvPolynomial (Fin n) ℤ` via `projSkylinePoly ℤ α` recovers `KeyPolynomial.keyPolynomial ℤ α`. -/
@[megatheorem_corollary]
theorem projSkylinePoly_flaggedWeylDualChar_fullSkylineGrid_eq_keyPolynomial (K : Type*) [Field K]
    [CharZero K] {n : ℕ} (α : Fin n → ℕ) :
    projSkylinePoly ℤ α (flaggedWeylDualChar K (fullSkylineGrid α)) =
      KeyPolynomial.keyPolynomial ℤ α := by
  rw [flaggedWeylDualChar_fullSkylineGrid_eq_rename_keyPolynomial K α,
    projSkylinePoly_rename_castLE]

/-- Weight-space dimension formula for `PaperLib.MvPolynomial.schubertDemazurePoly ℤ w`: over any
characteristic-zero field `K`, the coefficient of `x^m` in `schubertDemazurePoly ℤ w` equals
`Module.finrank K (flaggedWeylWeightSpace K (rotheDiagram w) m)`. -/
@[megatheorem_corollary]
theorem coeff_schubertDemazurePoly_eq_finrank (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (m : Fin n →₀ ℕ) :
    (PaperLib.MvPolynomial.schubertDemazurePoly ℤ w).coeff m =
      (Module.finrank K (flaggedWeylWeightSpace K (rotheDiagram w) m) : ℤ) := by
  rw [← flaggedWeylDualChar_rotheDiagram_eq_schubertDemazurePoly K w, coeff_flaggedWeylDualChar]

/-- Monomial support characterization of `PaperLib.MvPolynomial.schubertDemazurePoly ℤ w`: an
exponent vector `m` lies in the support iff `m = diagramRowWeight C` for some Gale subdiagram
`C ≤ rotheDiagram w`. -/
@[megatheorem_corollary]
theorem mem_support_schubertDemazurePoly_iff {n : ℕ} (w : Equiv.Perm (Fin n)) (m : Fin n →₀ ℕ) :
    m ∈ (PaperLib.MvPolynomial.schubertDemazurePoly ℤ w).support ↔
      ∃ C : GridDiagram n, C.Le (rotheDiagram w) ∧ diagramRowWeight C = m := by
  rw [← flaggedWeylDualChar_rotheDiagram_eq_schubertDemazurePoly ℚ w,
    mem_support_flaggedWeylDualChar_iff]

/-- Dual character trace identity for Rothe diagrams: over any characteristic-zero field `K`,
`flaggedWeylDualCharTrace K (rotheDiagram w) x` equals `aeval x (schubertDemazurePoly ℤ w)`. -/
@[megatheorem_corollary]
theorem flaggedWeylDualCharTrace_rotheDiagram_eq_aeval_schubertDemazurePoly (K : Type*) [Field K]
    [CharZero K] {n : ℕ} (w : Equiv.Perm (Fin n)) (x : Fin n → K) :
    flaggedWeylDualCharTrace K (rotheDiagram w) x =
      MvPolynomial.aeval x (PaperLib.MvPolynomial.schubertDemazurePoly ℤ w) := by
  rw [flaggedWeylDualCharTrace_eq_aeval_flaggedWeylDualChar,
    flaggedWeylDualChar_rotheDiagram_eq_schubertDemazurePoly K w]

/-- Dual character trace identity for bounded skyline diagrams: over any characteristic-zero field
`K`, when `∀ i, α i ≤ n`, `flaggedWeylDualCharTrace K (skylineGrid α) x` equals
`aeval x (KeyPolynomial.keyPolynomial ℤ α)`. -/
@[megatheorem_corollary]
theorem flaggedWeylDualCharTrace_skylineGrid_eq_aeval_keyPolynomial (K : Type*) [Field K]
    [CharZero K] {n : ℕ} {α : Fin n → ℕ} (hle : ∀ i : Fin n, α i ≤ n) (x : Fin n → K) :
    flaggedWeylDualCharTrace K (skylineGrid α) x =
      MvPolynomial.aeval x (KeyPolynomial.keyPolynomial ℤ α) := by
  rw [flaggedWeylDualCharTrace_eq_aeval_flaggedWeylDualChar,
    flaggedWeylDualChar_skylineGrid_eq_keyPolynomial K hle]

/-- Coefficientwise lower bound $\mathrm{Min}_{D(w)}(x) \le_{\mathrm{coeff}} \mathfrak{S}_w(x)$ for
every permutation `w : Equiv.Perm (Fin n)`. -/
@[megatheorem_corollary]
theorem minPoly_rotheDiagram_coeffLe_schubertDemazurePoly {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (minPoly (rotheDiagram w)).CoeffLe (PaperLib.MvPolynomial.schubertDemazurePoly ℤ w) := by
  rw [← flaggedWeylDualChar_rotheDiagram_eq_schubertDemazurePoly ℚ w]
  exact minPoly_coeffLe_flaggedWeylDualChar ℚ (rotheDiagram w)

/-- Coefficientwise upper bound $\mathfrak{S}_w(x) \le_{\mathrm{coeff}} \mathrm{Max}_{D(w)}(x)$ for
every permutation `w : Equiv.Perm (Fin n)`. -/
@[megatheorem_corollary]
theorem schubertDemazurePoly_coeffLe_maxPoly_rotheDiagram {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (PaperLib.MvPolynomial.schubertDemazurePoly ℤ w).CoeffLe (maxPoly (rotheDiagram w)) := by
  rw [← flaggedWeylDualChar_rotheDiagram_eq_schubertDemazurePoly ℚ w]
  exact flaggedWeylDualChar_coeffLe_maxPoly ℚ (rotheDiagram w)

/-- Upper-bound attainment criterion for `PaperLib.MvPolynomial.schubertDemazurePoly ℤ w` via
linear independence of `{diagramMinorProd K (rotheDiagram w) C | C ≤ rotheDiagram w}` over any
characteristic-zero field `K`. -/
@[megatheorem_corollary]
theorem schubertDemazurePoly_eq_maxPoly_rotheDiagram_iff_linearIndependent (K : Type*) [Field K]
    [CharZero K] {n : ℕ} (w : Equiv.Perm (Fin n)) :
    PaperLib.MvPolynomial.schubertDemazurePoly ℤ w = maxPoly (rotheDiagram w) ↔
      LinearIndependent K
        (fun C : {C : GridDiagram n // C.Le (rotheDiagram w)} ↦
          diagramMinorProd K (rotheDiagram w) C.1) := by
  rw [← flaggedWeylDualChar_rotheDiagram_eq_schubertDemazurePoly K w,
    flaggedWeylDualChar_eq_maxPoly_iff]

/-- Un-truncated coefficientwise lower bound
$\mathrm{Min}_\alpha(x) \le_{\mathrm{coeff}} \kappa_\alpha(x)$ directly in `MvPolynomial (Fin n) ℤ`
for every weak composition `α : Fin n → ℕ`. -/
@[megatheorem_corollary]
theorem skylineMinPoly_coeffLe_keyPolynomial {n : ℕ} (α : Fin n → ℕ) :
    (skylineMinPoly α).CoeffLe (KeyPolynomial.keyPolynomial ℤ α) := by
  rw [← coeffLe_rename_iff_of_injective (Fin.castLE_injective (le_skylineGridSize_left α)),
    rename_castLE_skylineMinPoly,
    ← flaggedWeylDualChar_fullSkylineGrid_eq_rename_keyPolynomial ℚ α]
  exact minPoly_coeffLe_flaggedWeylDualChar ℚ (fullSkylineGrid α)

/-- Un-truncated coefficientwise upper bound
$\kappa_\alpha(x) \le_{\mathrm{coeff}} \mathrm{Max}_\alpha(x)$ directly in `MvPolynomial (Fin n) ℤ`
for every weak composition `α : Fin n → ℕ`. -/
@[megatheorem_corollary]
theorem keyPolynomial_coeffLe_skylineMaxPoly {n : ℕ} (α : Fin n → ℕ) :
    (KeyPolynomial.keyPolynomial ℤ α).CoeffLe (skylineMaxPoly α) := by
  rw [← coeffLe_rename_iff_of_injective (Fin.castLE_injective (le_skylineGridSize_left α)),
    rename_castLE_skylineMaxPoly,
    ← flaggedWeylDualChar_fullSkylineGrid_eq_rename_keyPolynomial ℚ α]
  exact flaggedWeylDualChar_coeffLe_maxPoly ℚ (fullSkylineGrid α)

/-- Equivalence between `KeyPolynomial.keyPolynomial ℤ α = skylineMaxPoly α` in
`MvPolynomial (Fin n) ℤ` and
`flaggedWeylDualChar K (fullSkylineGrid α) = maxPoly (fullSkylineGrid α)` over any
characteristic-zero field `K`. -/
@[megatheorem_corollary]
theorem keyPolynomial_eq_skylineMaxPoly_iff_flaggedWeylDualChar (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (α : Fin n → ℕ) :
    KeyPolynomial.keyPolynomial ℤ α = skylineMaxPoly α ↔
      flaggedWeylDualChar K (fullSkylineGrid α) = maxPoly (fullSkylineGrid α) := by
  rw [flaggedWeylDualChar_fullSkylineGrid_eq_rename_keyPolynomial K α,
    ← rename_castLE_skylineMaxPoly α]
  exact ⟨congrArg _, fun h ↦ rename_castLE_skyline_injective ℤ α h⟩

/-- Upper-bound attainment criterion for `KeyPolynomial.keyPolynomial ℤ α` via linear independence
of `{diagramMinorProd K (fullSkylineGrid α) C | C ≤ fullSkylineGrid α}` over any characteristic-zero
field `K`. -/
@[megatheorem_corollary]
theorem keyPolynomial_eq_skylineMaxPoly_iff_linearIndependent (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (α : Fin n → ℕ) :
    KeyPolynomial.keyPolynomial ℤ α = skylineMaxPoly α ↔
      LinearIndependent K
        (fun C : {C : GridDiagram (skylineGridSize α) // C.Le (fullSkylineGrid α)} ↦
          diagramMinorProd K (fullSkylineGrid α) C.1) := by
  rw [keyPolynomial_eq_skylineMaxPoly_iff_flaggedWeylDualChar K α,
    flaggedWeylDualChar_eq_maxPoly_iff]

end CanonicalCharacterPillars

end PaperLib.FlaggedWeyl

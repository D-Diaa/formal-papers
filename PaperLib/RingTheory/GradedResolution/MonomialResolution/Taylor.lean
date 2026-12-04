module

public import PaperLib.RingTheory.GradedResolution.PolynomialBetti
public import PaperLib.RingTheory.GradedResolution.MonomialResolution.Basic

/-!
# The Taylor Complex, Multidegree Contracting Homotopy, and Graded Taylor Resolution

For a multivariate polynomial ring `MvPolynomial V k` in finitely many variables `[Finite V]` over
a nontrivial commutative ring `[CommRing k] [Nontrivial k]`, an ideal
`I : Ideal (MvPolynomial V k)`, and a linear order `ord : LinearOrder (minimalMonomialGenFinset I)`
on the minimal monic monomial generating set `𝒢(I)`, this module constructs Diana Taylor's
cellular chain complex and graded projective free resolution of `MvPolynomial V k ⧸ I`:

1. **Taylor basis indexing, degree shifts, graded free modules, differentials, and augmentation**:
   - `MvPolynomial.TaylorBasisIdx`: `r`-element Taylor cells `{σ : TaylorCell I // σ.card = r}`
     of cardinality `(minimalMonomialGenFinset I).card.choose r`, with unique `0`-cell
     `MvPolynomial.taylorEmptyIdx`, singleton equivalence `MvPolynomial.taylorSingletonEquiv`, and
     emptiness `MvPolynomial.isEmpty_taylorBasisIdx_of_gt` above `#𝒢(I)`.
   - `MvPolynomial.taylorCellDeg`, `MvPolynomial.taylorTermObj`, `MvPolynomial.taylorBasisGen`:
     internal `ℤ`-degree `((cellLcmExp σ.1).degree : ℤ)`, graded free `MvPolynomial V k`-module
     `⨁_{|σ| = r} R(-deg(lcm(σ)))` in `TauCeti.GradedModuleCat (TauCeti.mvPolynomialGrade V k)`,
     basis coordinates, finite basis expansion, and vanishing
     `MvPolynomial.subsingleton_taylorTermObj_of_gt` above `#𝒢(I)`.
   - `MvPolynomial.taylorDiff` and `MvPolynomial.taylorQuotientAugmentation`: degree-zero
     homogeneous `MvPolynomial V k`-linear Taylor differential `∂_{r + 1} : F_{r + 1} →ₗ[R] F_r`
     weighted by `[σ : σ'] · (lcm(σ) / lcm(σ'))` and quotient augmentation `ε : F_0 →ₗ[R] R ⧸ I`,
     with generator evaluation, coordinate formulas, surjectivity, and internal degree-`0`
     homogeneity (`MvPolynomial.isHomogeneous_taylorDiff`,
     `MvPolynomial.isHomogeneous_taylorQuotientAugmentation`).
2. **Square-zero identities, multidegree contracting homotopy, exactness, and bundled resolution**:
   - `MvPolynomial.taylorDiff_comp_taylorDiff`,
     `MvPolynomial.taylorQuotientAugmentation_comp_taylorDiff_zero`, and
     `MvPolynomial.taylorChainComplex`: chain-complex identities `∂_r ∘ ∂_{r + 1} = 0` and
     `ε ∘ ∂_1 = 0` and the bundled `ModuleCat` chain complex.
   - `MvPolynomial.taylorMultidegGenFinset` and `MvPolynomial.taylorHomotopy`: multidegree
     divisibility simplex `K_α = {m ∈ 𝒢(I) | m ∣ x^α}` (`cellLcm σ ∣ x^α ↔ σ ⊆ K_α`) and
     `k`-linear multidegree contracting homotopy `s_r : F_r →ₗ[k] F_{r + 1}` adjoining the
     `ord`-maximum element of `K_α` (where the descending simplicial sign is identically `+1`),
     satisfying `∂_{r + 2} ∘ s_{r + 1} + s_r ∘ ∂_{r + 1} = id` on `F_{r + 1}` and `∂_1 ∘ s_0 = id`
     on ideal multidegrees.
   - `MvPolynomial.exact_taylorDiff_taylorQuotientAugmentation`,
     `MvPolynomial.exact_taylorDiff_taylorDiff`, `MvPolynomial.taylorGradedResolution`, and
     `MvPolynomial.hasProjectiveDimensionLT_quotient_of_isMonomialIdeal`: exactness of the
     augmented Taylor complex for every monomial ideal `I` over any nontrivial commutative ring `k`,
     the bundled `TauCeti.GradedProjectiveResolution` of `MvPolynomial V k ⧸ I`, Taylor's
     projective dimension bound `< #𝒢(I) + 1`, and concrete `[Nontrivial]` benchmark witnesses on
     `MvPolynomial (Fin 2) ℚ`.

## Main declarations

- `MvPolynomial.TaylorBasisIdx`, `MvPolynomial.taylorEmptyIdx`,
  `MvPolynomial.taylorSingletonEquiv`, `MvPolynomial.card_taylorBasisIdx`,
  `MvPolynomial.isEmpty_taylorBasisIdx_of_gt`
- `MvPolynomial.taylorCellDeg`, `MvPolynomial.taylorTermObj`, `MvPolynomial.taylorBasisGen`,
  `MvPolynomial.sum_smul_taylorBasisGen`, `MvPolynomial.subsingleton_taylorTermObj_of_gt`
- `MvPolynomial.taylorDiff`, `MvPolynomial.taylorDiff_basisGen`, `MvPolynomial.taylorDiff_apply`,
  `MvPolynomial.isHomogeneous_taylorDiff`
- `MvPolynomial.taylorQuotientAugmentation`, `MvPolynomial.taylorQuotientAugmentation_basisGen`,
  `MvPolynomial.taylorQuotientAugmentation_apply`,
  `MvPolynomial.taylorQuotientAugmentation_surjective`,
  `MvPolynomial.isHomogeneous_taylorQuotientAugmentation`
- `MvPolynomial.taylorDiff_comp_taylorDiff`,
  `MvPolynomial.taylorQuotientAugmentation_comp_taylorDiff_zero`, `MvPolynomial.taylorChainComplex`
- `MvPolynomial.taylorMultidegGenFinset`, `MvPolynomial.cellLcm_dvd_monomial_one_iff_subset`,
  `MvPolynomial.taylorHomotopy`,
  `MvPolynomial.taylorDiff_taylorHomotopy_add_taylorHomotopy_taylorDiff`,
  `MvPolynomial.taylorDiff_taylorHomotopy_zero_of_nonempty`
- `MvPolynomial.exact_taylorDiff_taylorQuotientAugmentation`,
  `MvPolynomial.exact_taylorDiff_taylorDiff`, `MvPolynomial.taylorGradedResolution`,
  `MvPolynomial.subsingleton_taylorGradedResolution_X_of_gt`,
  `MvPolynomial.hasProjectiveDimensionLT_quotient_of_isMonomialIdeal`,
  `MvPolynomial.taylorWitnessIdeal`, `MvPolynomial.taylorWitnessIdeal_resolution_properties`
-/

public section

open CategoryTheory
open scoped BigOperators DirectSum

namespace MvPolynomial

universe u

/-! ### 1. Taylor Basis Indexing, Cardinality, and High-Degree Emptiness -/

section BasisIndexing
variable {V : Type u} {k : Type u} [CommRing k] [Finite V]

/-- Index type `Δ_{I, r} = {σ : TaylorCell I // σ.card = r}` of Taylor cells of cardinality `r`
in homological degree `r : ℕ`. -/
abbrev TaylorBasisIdx (I : Ideal (MvPolynomial V k)) (r : ℕ) : Type u :=
  {σ : TaylorCell I // σ.card = r}

/-- The unique empty Taylor basis cell `⟨∅, Finset.card_empty⟩` in homological degree `0`. -/
@[expose] def taylorEmptyIdx (I : Ideal (MvPolynomial V k)) : TaylorBasisIdx I 0 :=
  ⟨∅, Finset.card_empty⟩

/-- Definitional unfolding of `MvPolynomial.taylorEmptyIdx`. -/
lemma taylorEmptyIdx_def (I : Ideal (MvPolynomial V k)) :
    taylorEmptyIdx I = ⟨∅, Finset.card_empty⟩ := by rfl

@[simp, grind =] theorem coe_taylorEmptyIdx (I : Ideal (MvPolynomial V k)) :
    (taylorEmptyIdx I).1 = ∅ := by rfl

/-- `TaylorBasisIdx I 0` has the unique inhabitant `taylorEmptyIdx I`. -/
instance instUniqueTaylorBasisIdxZero (I : Ideal (MvPolynomial V k)) :
    Unique (TaylorBasisIdx I 0) where
  default := taylorEmptyIdx I
  uniq σ := Subtype.ext (Finset.card_eq_zero.mp σ.2)

/-- Every `0`-cell index in `TaylorBasisIdx I 0` equals `taylorEmptyIdx I`. -/
theorem taylorBasisIdx_zero_eq (I : Ideal (MvPolynomial V k)) (σ : TaylorBasisIdx I 0) :
    σ = taylorEmptyIdx I :=
  Unique.eq_default σ

/-- Canonical bijection between minimal monomial generators `m : minimalMonomialGenFinset I` and
`1`-cell basis indices `{m}` in `TaylorBasisIdx I 1`. -/
noncomputable def taylorSingletonEquiv (I : Ideal (MvPolynomial V k)) :
    minimalMonomialGenFinset I ≃ TaylorBasisIdx I 1 :=
  Equiv.ofBijective (fun m ↦ ⟨{m}, Finset.card_singleton m⟩)
    ⟨fun _ _ h ↦ Finset.singleton_injective (congrArg Subtype.val h),
      fun σ ↦ let ⟨m, hm⟩ := Finset.card_eq_one.mp σ.2; ⟨m, Subtype.ext hm.symm⟩⟩

@[simp, grind =] theorem coe_taylorSingletonEquiv (I : Ideal (MvPolynomial V k))
    (m : minimalMonomialGenFinset I) :
    (taylorSingletonEquiv I m).1 = {m} := by rfl

private def taylorBasisIdxEquivPowersetCard (I : Ideal (MvPolynomial V k)) (r : ℕ) :
    TaylorBasisIdx I r ≃
      ((Finset.univ : Finset (minimalMonomialGenFinset I)).powersetCard r) where
  toFun σ := ⟨σ.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ σ.1, σ.2⟩⟩
  invFun τ := ⟨τ.1, (Finset.mem_powersetCard.mp τ.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- In homological degree `r`, `TaylorBasisIdx I r` has cardinality `(#𝒢(I)).choose r`. -/
theorem card_taylorBasisIdx (I : Ideal (MvPolynomial V k)) (r : ℕ) :
    Fintype.card (TaylorBasisIdx I r) = (minimalMonomialGenFinset I).card.choose r := by
  rw [Fintype.card_congr (taylorBasisIdxEquivPowersetCard I r), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]

/-- Above `n = (minimalMonomialGenFinset I).card`, `TaylorBasisIdx I r` is empty. -/
theorem isEmpty_taylorBasisIdx_of_gt {I : Ideal (MvPolynomial V k)} {r : ℕ}
    (hr : (minimalMonomialGenFinset I).card < r) : IsEmpty (TaylorBasisIdx I r) := by
  refine ⟨fun σ ↦ ?_⟩
  have hle : σ.1.card ≤ Fintype.card (minimalMonomialGenFinset I) := Finset.card_le_univ σ.1
  rw [σ.2, Fintype.card_coe] at hle
  omega

end BasisIndexing

/-! ### 2. Internal Degree Shifts, Graded Free Taylor Modules, Differentials, and Augmentation -/

section TaylorComplex
variable {V : Type u} {k : Type u} [CommRing k] [Nontrivial k] [Finite V]

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Internal `ℤ`-degree shift `((cellLcmExp σ.1).degree : ℤ)` assigned to a Taylor basis cell
`σ : TaylorBasisIdx I r`. -/
noncomputable def taylorCellDeg (I : Ideal (MvPolynomial V k)) (r : ℕ)
    (σ : TaylorBasisIdx I r) : ℤ :=
  ((cellLcmExp σ.1).degree : ℤ)

/-- Definitional unfolding of `MvPolynomial.taylorCellDeg`. -/
@[grind =] lemma taylorCellDeg_def (I : Ideal (MvPolynomial V k)) (r : ℕ)
    (σ : TaylorBasisIdx I r) :
    taylorCellDeg I r σ = ((cellLcmExp σ.1).degree : ℤ) := by rfl

/-- Every `0`-cell in `TaylorBasisIdx I 0` has internal degree `0`. -/
@[simp, grind =] theorem taylorCellDeg_zero (I : Ideal (MvPolynomial V k))
    (σ : TaylorBasisIdx I 0) : taylorCellDeg I 0 σ = 0 := by
  rw [taylorCellDeg_def, Finset.card_eq_zero.mp σ.2, cellLcmExp_empty, map_zero, Nat.cast_zero]

/-- A singleton `1`-cell `{m}` has internal degree `((genExp m).degree : ℤ)`. -/
@[simp, grind =] theorem taylorCellDeg_singleton (I : Ideal (MvPolynomial V k))
    (m : minimalMonomialGenFinset I) :
    taylorCellDeg I 1 ⟨{m}, Finset.card_singleton m⟩ = ((genExp m).degree : ℤ) := by
  rw [taylorCellDeg_def, cellLcmExp_singleton]

/-- The `r`-th graded free Taylor module `⨁_{|σ| = r} R(-deg(lcm(σ)))` as an object of
`TauCeti.GradedModuleCat (TauCeti.mvPolynomialGrade V k)`. -/
noncomputable abbrev taylorTermObj (I : Ideal (MvPolynomial V k)) (r : ℕ) :
    TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k) :=
  TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) (taylorCellDeg I r)

/-- Standard homogeneous basis vector `e_σ` (`σ : TaylorBasisIdx I r`) of `taylorTermObj I r`. -/
noncomputable def taylorBasisGen (I : Ideal (MvPolynomial V k)) (r : ℕ)
    (σ : TaylorBasisIdx I r) : taylorTermObj I r :=
  TauCeti.GradedModuleCat.freeGenerator
    (𝒜 := TauCeti.mvPolynomialGrade V k) (d := taylorCellDeg I r) σ

/-- Definitional unfolding of `MvPolynomial.taylorBasisGen`. -/
lemma taylorBasisGen_def (I : Ideal (MvPolynomial V k)) (r : ℕ) (σ : TaylorBasisIdx I r) :
    taylorBasisGen I r σ =
      TauCeti.GradedModuleCat.freeGenerator
        (𝒜 := TauCeti.mvPolynomialGrade V k) (d := taylorCellDeg I r) σ := by rfl

/-- Representation of `taylorBasisGen I r σ` as the direct-sum generator `DirectSum.lof _ _ _ σ 1`.
-/
theorem taylorBasisGen_eq_lof (I : Ideal (MvPolynomial V k)) (r : ℕ)
    [DecidableEq (TaylorBasisIdx I r)] (σ : TaylorBasisIdx I r) :
    taylorBasisGen I r σ =
      DirectSum.lof (MvPolynomial V k) (TaylorBasisIdx I r)
        (fun _ ↦ MvPolynomial V k) σ 1 := by
  rw [taylorBasisGen_def, TauCeti.GradedModuleCat.freeGenerator_eq_lof]

@[simp, grind =] theorem taylorBasisGen_apply (I : Ideal (MvPolynomial V k)) (r : ℕ)
    [DecidableEq (TaylorBasisIdx I r)] (σ τ : TaylorBasisIdx I r) :
    taylorBasisGen I r σ τ = if σ = τ then 1 else 0 := by
  rw [taylorBasisGen_def, TauCeti.GradedModuleCat.freeGenerator_apply]

/-- Each basis vector `taylorBasisGen I r σ` is homogeneous of internal degree
`taylorCellDeg I r σ`. -/
theorem taylorBasisGen_mem_piece (I : Ideal (MvPolynomial V k)) (r : ℕ)
    (σ : TaylorBasisIdx I r) :
    taylorBasisGen I r σ ∈ (taylorTermObj I r).grading.piece (taylorCellDeg I r σ) := by
  rw [taylorBasisGen_def]
  exact TauCeti.GradedModuleCat.freeGenerator_mem_free_piece σ

/-- Characterization of the internal degree-`p` piece of `taylorTermObj I r` via basis coordinates.
-/
theorem mem_taylorTermObj_piece_iff (I : Ideal (MvPolynomial V k)) (r : ℕ) (p : ℤ)
    (x : taylorTermObj I r) :
    x ∈ (taylorTermObj I r).grading.piece p ↔
      ∀ σ : TaylorBasisIdx I r,
        x σ ∈ TauCeti.mvPolynomialGrade V k (p - taylorCellDeg I r σ) :=
  TauCeti.GradedModuleCat.mem_free_piece_iff (TauCeti.mvPolynomialGrade V k)
    (taylorCellDeg I r) p x

/-- Coordinatewise extensionality on `taylorTermObj I r`. -/
theorem taylorTermObj_ext {I : Ideal (MvPolynomial V k)} {r : ℕ}
    {x y : taylorTermObj I r} (h : ∀ σ : TaylorBasisIdx I r, x σ = y σ) : x = y :=
  DFinsupp.ext h

private lemma taylorTermObj_sum_apply {I : Ideal (MvPolynomial V k)} {r : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → taylorTermObj I r) (τ : TaylorBasisIdx I r) :
    (∑ i ∈ s, f i) τ = ∑ i ∈ s, f i τ :=
  map_sum (DirectSum.component (MvPolynomial V k) (TaylorBasisIdx I r)
    (fun _ ↦ MvPolynomial V k) τ) f s

private lemma taylorTermObj_smul_apply {I : Ideal (MvPolynomial V k)} {r : ℕ}
    (a : MvPolynomial V k) (y : taylorTermObj I r) (τ : TaylorBasisIdx I r) :
    (a • y) τ = a * y τ :=
  map_smul (DirectSum.component (MvPolynomial V k) (TaylorBasisIdx I r)
    (fun _ ↦ MvPolynomial V k) τ) a y

private lemma taylorTermObj_sum_smul_basisGen_apply {I : Ideal (MvPolynomial V k)} {r : ℕ}
    (f : TaylorBasisIdx I r → MvPolynomial V k) (τ : TaylorBasisIdx I r) :
    (∑ σ : TaylorBasisIdx I r, f σ • taylorBasisGen I r σ) τ = f τ := by
  classical
  rw [taylorTermObj_sum_apply, Finset.sum_eq_single τ]
  · rw [taylorTermObj_smul_apply, taylorBasisGen_apply, ite_eq_left rfl, mul_one]
  · intro σ _ hστ
    rw [taylorTermObj_smul_apply, taylorBasisGen_apply, ite_eq_right hστ, mul_zero]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ τ))

/-- Finite basis expansion `x = ∑ σ, x σ • taylorBasisGen I r σ` in `taylorTermObj I r`. -/
theorem sum_smul_taylorBasisGen {I : Ideal (MvPolynomial V k)} {r : ℕ}
    (x : taylorTermObj I r) :
    ∑ σ : TaylorBasisIdx I r, x σ • taylorBasisGen I r σ = x :=
  taylorTermObj_ext (taylorTermObj_sum_smul_basisGen_apply x)

/-- Two `MvPolynomial V k`-linear maps out of `taylorTermObj I r` agree iff they agree on every
basis generator `taylorBasisGen I r σ`. -/
theorem taylorTermObj_hom_ext {I : Ideal (MvPolynomial V k)} {r : ℕ} {M : Type*}
    [AddCommMonoid M] [Module (MvPolynomial V k) M]
    {f g : taylorTermObj I r →ₗ[MvPolynomial V k] M}
    (h : ∀ σ : TaylorBasisIdx I r, f (taylorBasisGen I r σ) = g (taylorBasisGen I r σ)) :
    f = g := by
  refine LinearMap.ext fun x ↦ ?_
  rw [← sum_smul_taylorBasisGen x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [map_smul, map_smul, h σ]

/-- Above `n = (minimalMonomialGenFinset I).card`, `taylorTermObj I r` is a zero module
(`Subsingleton`). -/
theorem subsingleton_taylorTermObj_of_gt {I : Ideal (MvPolynomial V k)} {r : ℕ}
    (hr : (minimalMonomialGenFinset I).card < r) :
    Subsingleton (taylorTermObj I r) := by
  have hempty : IsEmpty (TaylorBasisIdx I r) := isEmpty_taylorBasisIdx_of_gt hr
  exact ⟨fun _ _ ↦ taylorTermObj_ext fun σ ↦ hempty.elim σ⟩

private noncomputable def taylorDiffGenImage (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ)
    (σ : TaylorBasisIdx I (r + 1)) : taylorTermObj I r :=
  ∑ σ' : TaylorBasisIdx I r,
    ((cellIncidence ord σ.1 σ'.1 : MvPolynomial V k) * cellLcmQuot σ.1 σ'.1) •
      taylorBasisGen I r σ'

private theorem taylorDiffGenImage_mem_piece (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ)
    (σ : TaylorBasisIdx I (r + 1)) :
    taylorDiffGenImage I ord r σ ∈
      (taylorTermObj I r).grading.piece (taylorCellDeg I (r + 1) σ) := by
  let _ := (taylorTermObj I r).gradedSMul
  refine Submodule.sum_mem _ fun σ' _ ↦ ?_
  by_cases hsub : σ'.1 ⊆ σ.1
  · have hle : cellLcmExp σ'.1 ≤ cellLcmExp σ.1 := cellLcmExp_mono hsub
    have hq_mem : cellLcmQuot σ.1 σ'.1 ∈
        TauCeti.mvPolynomialGrade V k (((cellLcmExp σ.1 - cellLcmExp σ'.1).degree : ℕ) : ℤ) := by
      rw [cellLcmQuot_def]
      exact TauCeti.monomial_mem_mvPolynomialGrade V k (cellLcmExp σ.1 - cellLcmExp σ'.1) 1
    have hcoef_mem :
        (cellIncidence ord σ.1 σ'.1 : MvPolynomial V k) * cellLcmQuot σ.1 σ'.1 ∈
          TauCeti.mvPolynomialGrade V k (((cellLcmExp σ.1 - cellLcmExp σ'.1).degree : ℕ) : ℤ) := by
      rw [← zsmul_eq_mul]
      exact zsmul_mem hq_mem (cellIncidence ord σ.1 σ'.1)
    have hsmul := SetLike.GradedSMul.smul_mem
      (B := (taylorTermObj I r).grading.piece) hcoef_mem (taylorBasisGen_mem_piece I r σ')
    have hdeg : (((cellLcmExp σ.1 - cellLcmExp σ'.1).degree : ℕ) : ℤ) +
        taylorCellDeg I r σ' = taylorCellDeg I (r + 1) σ := by
      rw [taylorCellDeg_def, taylorCellDeg_def, ← Nat.cast_add, ← map_add Finsupp.degree,
        tsub_add_cancel_of_le hle]
    rwa [vadd_eq_add, hdeg] at hsmul
  · have hinc : cellIncidence ord σ.1 σ'.1 = 0 :=
      cellIncidence_of_not_adj ord fun h ↦ hsub h.1
    rw [hinc, Int.cast_zero, zero_mul, zero_smul]
    exact Submodule.zero_mem _

/-- Bundled morphism of graded modules `taylorTermObj I (r + 1) ⟶ taylorTermObj I r` underlying
`MvPolynomial.taylorDiff`. -/
noncomputable def taylorDiffHom (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) :
    taylorTermObj I (r + 1) ⟶ taylorTermObj I r :=
  TauCeti.GradedModuleCat.freeLift
    (𝒜 := TauCeti.mvPolynomialGrade V k) (d := taylorCellDeg I (r + 1))
    (M := taylorTermObj I r)
    fun σ ↦ ⟨taylorDiffGenImage I ord r σ, taylorDiffGenImage_mem_piece I ord r σ⟩

/-- The `r`-th Taylor differential `∂_{r + 1} : taylorTermObj I (r + 1) →ₗ[MvPolynomial V k]
taylorTermObj I r` sending `e_σ` to `∑_{σ'} [σ : σ'] (lcm(σ) / lcm(σ')) • e_{σ'}`. -/
noncomputable def taylorDiff (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) :
    taylorTermObj I (r + 1) →ₗ[MvPolynomial V k] taylorTermObj I r :=
  (taylorDiffHom I ord r).hom

/-- Definitional unfolding of `MvPolynomial.taylorDiff` via `MvPolynomial.taylorDiffHom`. -/
lemma taylorDiff_def (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) :
    taylorDiff I ord r = (taylorDiffHom I ord r).hom := by rfl

/-- Evaluation of `taylorDiff I ord r` on the homogeneous basis generator `taylorBasisGen`. -/
@[simp, grind =] theorem taylorDiff_basisGen (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ)
    (σ : TaylorBasisIdx I (r + 1)) :
    taylorDiff I ord r (taylorBasisGen I (r + 1) σ) =
      ∑ σ' : TaylorBasisIdx I r,
        ((cellIncidence ord σ.1 σ'.1 : MvPolynomial V k) * cellLcmQuot σ.1 σ'.1) •
          taylorBasisGen I r σ' := by
  rw [taylorDiff_def, taylorDiffHom, taylorBasisGen_def]
  exact TauCeti.GradedModuleCat.freeLift_generator
    (𝒜 := TauCeti.mvPolynomialGrade V k) _ σ

/-- Coordinate extraction for `taylorDiff I ord r x` at `σ' : TaylorBasisIdx I r`. -/
@[grind =] theorem taylorDiff_apply (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ)
    (x : taylorTermObj I (r + 1)) (σ' : TaylorBasisIdx I r) :
    taylorDiff I ord r x σ' =
      ∑ σ : TaylorBasisIdx I (r + 1),
        x σ * ((cellIncidence ord σ.1 σ'.1 : MvPolynomial V k) * cellLcmQuot σ.1 σ'.1) := by
  classical
  conv_lhs => rw [← sum_smul_taylorBasisGen x]
  rw [map_sum, taylorTermObj_sum_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_smul, taylorDiff_basisGen, taylorTermObj_smul_apply,
    taylorTermObj_sum_smul_basisGen_apply]

/-- Evaluation of `taylorDiff I ord 0` on a singleton `1`-cell generator `{m}` yields
`m • taylorBasisGen I 0 (taylorEmptyIdx I)`. -/
theorem taylorDiff_zero_singleton (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (m : minimalMonomialGenFinset I) :
    taylorDiff I ord 0 (taylorBasisGen I 1 ⟨{m}, Finset.card_singleton m⟩) =
      (m : MvPolynomial V k) • taylorBasisGen I 0 (taylorEmptyIdx I) := by
  rw [taylorDiff_basisGen, Fintype.sum_unique]
  have hdef : (default : TaylorBasisIdx I 0) = taylorEmptyIdx I := rfl
  rw [hdef, coe_taylorEmptyIdx, cellIncidence_singleton_empty, Int.cast_one, one_mul,
    cellLcmQuot_empty_right, cellLcm_singleton]

/-- Every Taylor differential `taylorDiff I ord r` is homogeneous of internal degree `0`. -/
theorem isHomogeneous_taylorDiff (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) :
    TauCeti.LinearMap.IsHomogeneous (taylorDiff I ord r)
      (taylorTermObj I (r + 1)).grading.piece (taylorTermObj I r).grading.piece 0 :=
  (taylorDiffHom I ord r).isHomogeneous

/-- The Taylor quotient augmentation
`ε : taylorTermObj I 0 →ₗ[MvPolynomial V k] MvPolynomial V k ⧸ I`
sending `taylorBasisGen I 0 ⟨∅, rfl⟩` to `Ideal.Quotient.mk I 1`. -/
noncomputable def taylorQuotientAugmentation (I : Ideal (MvPolynomial V k)) :
    taylorTermObj I 0 →ₗ[MvPolynomial V k] MvPolynomial V k ⧸ I :=
  (Ideal.Quotient.mkₐ (MvPolynomial V k) I).toLinearMap ∘ₗ
    DirectSum.component (MvPolynomial V k) (TaylorBasisIdx I 0)
      (fun _ ↦ MvPolynomial V k) (taylorEmptyIdx I)

/-- Definitional unfolding of `MvPolynomial.taylorQuotientAugmentation`. -/
lemma taylorQuotientAugmentation_def (I : Ideal (MvPolynomial V k)) :
    taylorQuotientAugmentation I =
      (Ideal.Quotient.mkₐ (MvPolynomial V k) I).toLinearMap ∘ₗ
        DirectSum.component (MvPolynomial V k) (TaylorBasisIdx I 0)
          (fun _ ↦ MvPolynomial V k) (taylorEmptyIdx I) := by rfl

/-- Applying `taylorQuotientAugmentation I` to `x : taylorTermObj I 0` projects its `∅`-coordinate
to `MvPolynomial V k ⧸ I`. -/
@[grind =] theorem taylorQuotientAugmentation_apply (I : Ideal (MvPolynomial V k))
    (x : taylorTermObj I 0) :
    taylorQuotientAugmentation I x = Ideal.Quotient.mk I (x (taylorEmptyIdx I)) := by rfl

/-- Evaluation of `taylorQuotientAugmentation I` on any `0`-cell basis generator `σ`. -/
@[simp, grind =] theorem taylorQuotientAugmentation_basisGen (I : Ideal (MvPolynomial V k))
    (σ : TaylorBasisIdx I 0) :
    taylorQuotientAugmentation I (taylorBasisGen I 0 σ) = Ideal.Quotient.mk I 1 := by
  classical
  rw [taylorQuotientAugmentation_apply, taylorBasisIdx_zero_eq I σ, taylorBasisGen_apply,
    ite_eq_left rfl]

/-- The Taylor augmentation `taylorQuotientAugmentation I` onto `MvPolynomial V k ⧸ I` is
surjective. -/
theorem taylorQuotientAugmentation_surjective (I : Ideal (MvPolynomial V k)) :
    Function.Surjective (taylorQuotientAugmentation I) := by
  intro y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨f • taylorBasisGen I 0 (taylorEmptyIdx I), ?_⟩
  rw [map_smul, taylorQuotientAugmentation_basisGen]
  change Ideal.Quotient.mk I (f * 1) = Ideal.Quotient.mk I f
  rw [mul_one]

/-- For a monomial ideal `I`, `taylorQuotientAugmentation I` is homogeneous of internal degree `0`
with respect to `TauCeti.quotientIdealGrading`. -/
theorem isHomogeneous_taylorQuotientAugmentation {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) :
    TauCeti.LinearMap.IsHomogeneous (taylorQuotientAugmentation I)
      (taylorTermObj I 0).grading.piece
      (TauCeti.quotientIdealGrading V k I
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hI)).piece 0 := by
  refine TauCeti.LinearMap.isHomogeneous_def.mpr fun q x hx ↦ ?_
  rw [add_zero, TauCeti.mem_quotientIdealGrading_piece_iff, taylorQuotientAugmentation_apply]
  have hx0 := (mem_taylorTermObj_piece_iff I 0 q x).mp hx (taylorEmptyIdx I)
  rw [taylorCellDeg_zero, sub_zero] at hx0
  exact ⟨x (taylorEmptyIdx I), hx0, rfl⟩

end TaylorComplex

/-! ### 3. Square-Zero Identities, Multidegree Contracting Homotopy, and Exactness -/

section ExactnessAndResolution
variable {V : Type u} {k : Type u} [CommRing k] [Nontrivial k] [Finite V]

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- **Square-zero law `∂_r ∘ ∂_{r + 1} = 0`** for the Taylor differentials. -/
theorem taylorDiff_comp_taylorDiff (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) :
    (taylorDiff I ord r).comp (taylorDiff I ord (r + 1)) = 0 := by
  refine taylorTermObj_hom_ext fun σ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  refine taylorTermObj_ext fun τ ↦ ?_
  rw [DFinsupp.zero_apply, taylorDiff_apply]
  have hcoeff : ∀ σ' : TaylorBasisIdx I (r + 1),
      taylorDiff I ord (r + 1) (taylorBasisGen I (r + 2) σ) σ' =
        (cellIncidence ord σ.1 σ'.1 : MvPolynomial V k) * cellLcmQuot σ.1 σ'.1 := by
    classical
    intro σ'
    rw [taylorDiff_basisGen, taylorTermObj_sum_smul_basisGen_apply]
  simp_rw [hcoeff]
  by_cases hsub : τ.1 ⊆ σ.1
  · have hterm : ∀ σ' : TaylorBasisIdx I (r + 1),
        ((cellIncidence ord σ.1 σ'.1 : MvPolynomial V k) * cellLcmQuot σ.1 σ'.1) *
          ((cellIncidence ord σ'.1 τ.1 : MvPolynomial V k) * cellLcmQuot σ'.1 τ.1) =
        ((cellIncidence ord σ.1 σ'.1 * cellIncidence ord σ'.1 τ.1 : ℤ) : MvPolynomial V k) *
          cellLcmQuot σ.1 τ.1 := fun σ' ↦ by
      by_cases h1 : σ'.1 ⊆ σ.1
      · by_cases h2 : τ.1 ⊆ σ'.1
        · rw [Int.cast_mul, mul_mul_mul_comm,
            cellLcmQuot_mul_cellLcmQuot (cellLcmExp_mono h2) (cellLcmExp_mono h1)]
        · have h0 : cellIncidence ord σ'.1 τ.1 = 0 :=
            cellIncidence_of_not_adj ord fun h ↦ h2 h.1
          simp [h0]
      · have h0 : cellIncidence ord σ.1 σ'.1 = 0 :=
          cellIncidence_of_not_adj ord fun h ↦ h1 h.1
        simp [h0]
    simp_rw [hterm, ← Finset.sum_mul, ← Int.cast_sum]
    have hsum_zero :
        (∑ σ' : TaylorBasisIdx I (r + 1),
          cellIncidence ord σ.1 σ'.1 * cellIncidence ord σ'.1 τ.1) = 0 := by
      classical
      have hcard : τ.1.card + 2 = σ.1.card := by rw [τ.2, σ.2]
      rw [← sum_cellIncidence_mul_cellIncidence_eq_zero ord hsub hcard]
      let emb : TaylorBasisIdx I (r + 1) ↪ TaylorCell I := Function.Embedding.subtype _
      have hmap :
          (∑ σ' : TaylorBasisIdx I (r + 1),
            cellIncidence ord σ.1 σ'.1 * cellIncidence ord σ'.1 τ.1) =
          ∑ s ∈ Finset.univ.map emb,
            cellIncidence ord σ.1 s * cellIncidence ord s τ.1 :=
        (Finset.sum_map Finset.univ emb
          (fun s ↦ cellIncidence ord σ.1 s * cellIncidence ord s τ.1)).symm
      rw [hmap]
      refine (Finset.sum_subset (fun s hs ↦ ?_) (fun s hs hnot ↦ ?_)).symm
      · rw [Finset.mem_filter] at hs
        rw [Finset.mem_map]
        exact ⟨⟨s, by have := hs.2.2; have := σ.2; omega⟩, Finset.mem_univ _, rfl⟩
      · rw [Finset.mem_map] at hs
        obtain ⟨⟨s, _⟩, -, rfl⟩ := hs
        rw [Finset.mem_filter] at hnot
        have hnot_sub : ¬ (s ⊆ σ.1 ∧ s.card + 1 = σ.1.card) :=
          fun h ↦ hnot ⟨Finset.mem_univ s, h⟩
        change cellIncidence ord σ.1 s * cellIncidence ord s τ.1 = 0
        rw [cellIncidence_of_not_adj ord hnot_sub, zero_mul]
    rw [hsum_zero, Int.cast_zero, zero_mul]
  · refine Finset.sum_eq_zero fun σ' _ ↦ ?_
    by_cases h1 : σ'.1 ⊆ σ.1
    · have h2 : ¬ (τ.1 ⊆ σ'.1) := fun h ↦ hsub (h.trans h1)
      rw [cellIncidence_of_not_adj ord (fun h ↦ h2 h.1), Int.cast_zero, zero_mul, mul_zero]
    · rw [cellIncidence_of_not_adj ord (fun h ↦ h1 h.1), Int.cast_zero, zero_mul, zero_mul]

@[simp] theorem taylorDiff_taylorDiff (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ)
    (x : taylorTermObj I (r + 2)) :
    taylorDiff I ord r (taylorDiff I ord (r + 1) x) = 0 :=
  LinearMap.congr_fun (taylorDiff_comp_taylorDiff I ord r) x

/-- **Augmentation compatibility `ε ∘ ∂_1 = 0`** for the Taylor complex. -/
theorem taylorQuotientAugmentation_comp_taylorDiff_zero (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    (taylorQuotientAugmentation I).comp (taylorDiff I ord 0) = 0 := by
  refine taylorTermObj_hom_ext fun σ ↦ ?_
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp σ.2
  have hσ : σ = ⟨{m}, Finset.card_singleton m⟩ := Subtype.ext hm
  rw [hσ, LinearMap.comp_apply, LinearMap.zero_apply, taylorDiff_zero_singleton, map_smul,
    taylorQuotientAugmentation_basisGen]
  change Ideal.Quotient.mk I ((m : MvPolynomial V k) * 1) = 0
  rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
  exact coe_mem_ideal m

@[simp] theorem taylorQuotientAugmentation_taylorDiff_zero (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (x : taylorTermObj I 1) :
    taylorQuotientAugmentation I (taylorDiff I ord 0 x) = 0 :=
  LinearMap.congr_fun (taylorQuotientAugmentation_comp_taylorDiff_zero I ord) x

/-- The ungraded Taylor chain complex `⋯ ⟶ F_2 ⟶ F_1 ⟶ F_0` in `ModuleCat (MvPolynomial V k)`. -/
@[expose] noncomputable def taylorChainComplex (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    ChainComplex (ModuleCat.{u} (MvPolynomial V k)) ℕ :=
  ChainComplex.of (fun r ↦ ModuleCat.of (MvPolynomial V k) (taylorTermObj I r))
    (fun r ↦ ModuleCat.ofHom (taylorDiff I ord r))
    (fun r ↦ ModuleCat.hom_ext (taylorDiff_comp_taylorDiff I ord r))

@[simp] theorem taylorChainComplex_X (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) :
    (taylorChainComplex I ord).X r = ModuleCat.of (MvPolynomial V k) (taylorTermObj I r) := by rfl

@[simp] theorem taylorChainComplex_d (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) :
    (taylorChainComplex I ord).d (r + 1) r = ModuleCat.ofHom (taylorDiff I ord r) := by
  simp [taylorChainComplex]

/-- Multidegree divisibility vertex set `K_α = {m ∈ 𝒢(I) | genExp m ≤ α}` of minimal monomial
generators dividing `monomial α (1 : k)`. -/
noncomputable def taylorMultidegGenFinset (I : Ideal (MvPolynomial V k)) (α : V →₀ ℕ) :
    Finset (minimalMonomialGenFinset I) :=
  let _ := Classical.decPred fun m : minimalMonomialGenFinset I ↦ genExp m ≤ α
  Finset.univ.filter fun m ↦ genExp m ≤ α

/-- Definitional unfolding of `MvPolynomial.taylorMultidegGenFinset`. -/
lemma taylorMultidegGenFinset_def (I : Ideal (MvPolynomial V k)) (α : V →₀ ℕ) :
    taylorMultidegGenFinset I α =
      (let _ := Classical.decPred fun m : minimalMonomialGenFinset I ↦ genExp m ≤ α;
        Finset.univ.filter fun m ↦ genExp m ≤ α) := by rfl

@[simp, grind =] theorem mem_taylorMultidegGenFinset_iff {I : Ideal (MvPolynomial V k)}
    {α : V →₀ ℕ} {m : minimalMonomialGenFinset I} :
    m ∈ taylorMultidegGenFinset I α ↔ genExp m ≤ α := by
  let _ := Classical.decPred fun m' : minimalMonomialGenFinset I ↦ genExp m' ≤ α
  change m ∈ Finset.univ.filter (fun m' : minimalMonomialGenFinset I ↦ genExp m' ≤ α) ↔ _
  simp

/-- Membership in `taylorMultidegGenFinset I α` via monomial divisibility `m ∣ monomial α 1`. -/
theorem mem_taylorMultidegGenFinset_iff_dvd {I : Ideal (MvPolynomial V k)}
    {α : V →₀ ℕ} {m : minimalMonomialGenFinset I} :
    m ∈ taylorMultidegGenFinset I α ↔ (m : MvPolynomial V k) ∣ monomial α (1 : k) := by
  rw [mem_taylorMultidegGenFinset_iff, ← monomial_genExp m, monomial_one_dvd_monomial_one_iff]

@[simp, grind =] theorem subset_taylorMultidegGenFinset_iff {I : Ideal (MvPolynomial V k)}
    {α : V →₀ ℕ} {σ : TaylorCell I} :
    σ ⊆ taylorMultidegGenFinset I α ↔ cellLcmExp σ ≤ α := by
  rw [Finset.subset_iff, cellLcmExp_def, Finset.sup_le_iff]
  simp_rw [mem_taylorMultidegGenFinset_iff]

/-- **Multidegree simplicial characterization**: `cellLcm σ ∣ monomial α 1` iff
`σ ⊆ taylorMultidegGenFinset I α`. -/
theorem cellLcm_dvd_monomial_one_iff_subset {I : Ideal (MvPolynomial V k)}
    {α : V →₀ ℕ} {σ : TaylorCell I} :
    cellLcm σ ∣ monomial α (1 : k) ↔ σ ⊆ taylorMultidegGenFinset I α := by
  rw [cellLcm_def, monomial_one_dvd_monomial_one_iff, subset_taylorMultidegGenFinset_iff]

/-- Whenever `monomial α (1 : k) ∈ I`, `taylorMultidegGenFinset I α` is nonempty. -/
theorem nonempty_taylorMultidegGenFinset_of_mem {I : Ideal (MvPolynomial V k)} {α : V →₀ ℕ}
    (hα : monomial α (1 : k) ∈ I) : (taylorMultidegGenFinset I α).Nonempty := by
  obtain ⟨γ, hγ, hle⟩ := exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hα)
  refine ⟨minimalMonomialGenEquiv I ⟨γ, mem_minimalMonomialFinset_iff.mpr hγ⟩, ?_⟩
  rw [mem_taylorMultidegGenFinset_iff, genExp_minimalMonomialGenEquiv]
  exact hle

private noncomputable def taylorHomotopyTerm (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ)
    (τ : TaylorBasisIdx I r) (β : V →₀ ℕ) : taylorTermObj I (r + 1) :=
  let _ := ord
  if hK : (taylorMultidegGenFinset I (β + cellLcmExp τ.1)).Nonempty then
    let m₀ := (taylorMultidegGenFinset I (β + cellLcmExp τ.1)).max' hK
    if hm₀ : m₀ ∈ τ.1 then 0
    else
      monomial ((β + cellLcmExp τ.1) - cellLcmExp (insert m₀ τ.1)) (1 : k) •
        taylorBasisGen I (r + 1)
          ⟨insert m₀ τ.1, by rw [Finset.card_insert_of_notMem hm₀, τ.2]⟩
  else 0

private theorem taylorHomotopyTerm_of_mem (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ)
    (τ : TaylorBasisIdx I r) {β α : V →₀ ℕ}
    (hα : β + cellLcmExp τ.1 = α)
    (hK : (taylorMultidegGenFinset I α).Nonempty)
    (hm₀ : @Finset.max' _ ord (taylorMultidegGenFinset I α) hK ∈ τ.1) :
    taylorHomotopyTerm I ord r τ β = 0 := by
  subst hα
  let _ := ord
  unfold taylorHomotopyTerm
  simp only [hK, ↓reduceDIte, hm₀]

private theorem taylorHomotopyTerm_of_notMem (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ)
    (τ : TaylorBasisIdx I r) {β α : V →₀ ℕ}
    (hα : β + cellLcmExp τ.1 = α)
    (hK : (taylorMultidegGenFinset I α).Nonempty)
    (hm₀ : @Finset.max' _ ord (taylorMultidegGenFinset I α) hK ∉ τ.1) :
    taylorHomotopyTerm I ord r τ β =
      (let _ := ord
        let m₀ := (taylorMultidegGenFinset I α).max' hK
        monomial (α - cellLcmExp (insert m₀ τ.1)) (1 : k) •
          taylorBasisGen I (r + 1)
            ⟨insert m₀ τ.1, by rw [Finset.card_insert_of_notMem hm₀, τ.2]⟩) := by
  subst hα
  let _ := ord
  unfold taylorHomotopyTerm
  simp only [hK, ↓reduceDIte, hm₀]

/-- Multidegree-preserving `k`-linear contracting homotopy `s_r : taylorTermObj I r →ₗ[k]
taylorTermObj I (r + 1)` on the Taylor complex with respect to `ord`. -/
noncomputable def taylorHomotopy (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) :
    taylorTermObj I r →ₗ[k] taylorTermObj I (r + 1) :=
  ∑ τ : TaylorBasisIdx I r,
    Finsupp.linearCombination k (taylorHomotopyTerm I ord r τ) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap ∘ₗ
      (DirectSum.component (MvPolynomial V k) (TaylorBasisIdx I r)
        (fun _ ↦ MvPolynomial V k) τ).restrictScalars k

private theorem lof_monomial_eq_smul_taylorBasisGen (I : Ideal (MvPolynomial V k)) (r : ℕ)
    [DecidableEq (TaylorBasisIdx I r)] (τ : TaylorBasisIdx I r) (p : MvPolynomial V k) :
    DirectSum.lof k (TaylorBasisIdx I r) (fun _ ↦ MvPolynomial V k) τ p =
      p • taylorBasisGen I r τ := by
  refine taylorTermObj_ext fun σ ↦ ?_
  rw [DirectSum.lof_eq_of, DirectSum.of_apply, taylorTermObj_smul_apply, taylorBasisGen_apply]
  split_ifs with hτσ
  · subst hτσ; rw [mul_one]
  · rw [mul_zero]

private theorem taylorHomotopy_monomial_one_smul (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ)
    (τ : TaylorBasisIdx I r) (β : V →₀ ℕ) :
    taylorHomotopy I ord r (monomial β (1 : k) • taylorBasisGen I r τ) =
      taylorHomotopyTerm I ord r τ β := by
  classical
  rw [taylorHomotopy, LinearMap.sum_apply, Finset.sum_eq_single τ]
  · simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars]
    have hcomp : (DirectSum.component (MvPolynomial V k) (TaylorBasisIdx I r)
        (fun _ ↦ MvPolynomial V k) τ) (monomial β (1 : k) • taylorBasisGen I r τ) =
        monomial β (1 : k) := by
      change (monomial β (1 : k) • taylorBasisGen I r τ) τ = monomial β (1 : k)
      rw [taylorTermObj_smul_apply, taylorBasisGen_apply, ite_eq_left rfl, mul_one]
    have hsingle : (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap (monomial β (1 : k)) =
        Finsupp.single β (1 : k) := by
      ext γ
      change (monomial β (1 : k)).coeff γ = Finsupp.single β (1 : k) γ
      rw [coeff_monomial, Finsupp.single_apply]
    rw [hcomp, hsingle, Finsupp.linearCombination_single, one_smul]
  · intro τ' _ hτ'
    simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars]
    have h0 : (DirectSum.component (MvPolynomial V k) (TaylorBasisIdx I r)
        (fun _ ↦ MvPolynomial V k) τ') (monomial β (1 : k) • taylorBasisGen I r τ) = 0 := by
      change (monomial β (1 : k) • taylorBasisGen I r τ) τ' = 0
      rw [taylorTermObj_smul_apply, taylorBasisGen_apply, ite_eq_right hτ'.symm, mul_zero]
    rw [h0, map_zero, map_zero]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ τ))

private theorem taylorDiff_monomial_smul_eq_sum_erase (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (s : ℕ)
    (ξ : TaylorBasisIdx I (s + 1)) {α : V →₀ ℕ} (hξ : cellLcmExp ξ.1 ≤ α) :
    let _ := ord
    taylorDiff I ord s (monomial (α - cellLcmExp ξ.1) (1 : k) • taylorBasisGen I (s + 1) ξ) =
      ∑ u ∈ ξ.1.attach,
        cellIncidence ord ξ.1 (ξ.1.erase u.1) •
          (monomial (α - cellLcmExp (ξ.1.erase u.1)) (1 : k) •
            taylorBasisGen I s
              ⟨ξ.1.erase u.1, by rw [Finset.card_erase_of_mem u.2, ξ.2]; rfl⟩) := by
  dsimp only
  let _ := ord
  rw [map_smul, taylorDiff_basisGen, Finset.smul_sum]
  let emb : {u // u ∈ ξ.1} ↪ TaylorBasisIdx I s :=
    ⟨fun u ↦ ⟨ξ.1.erase u.1, by rw [Finset.card_erase_of_mem u.2, ξ.2]; rfl⟩,
      fun u₁ u₂ h ↦ Subtype.ext <| by
        have heq : ξ.1.erase u₁.1 = ξ.1.erase u₂.1 := congrArg Subtype.val h
        by_contra hne
        have hmem : u₁.1 ∈ ξ.1.erase u₂.1 := Finset.mem_erase.mpr ⟨hne, u₁.2⟩
        exact Finset.notMem_erase u₁.1 ξ.1 (heq ▸ hmem)⟩
  have hsum_eq :
      (∑ u ∈ ξ.1.attach,
        cellIncidence ord ξ.1 (ξ.1.erase u.1) •
          (monomial (α - cellLcmExp (ξ.1.erase u.1)) (1 : k) •
            taylorBasisGen I s (emb u))) =
      ∑ η ∈ ξ.1.attach.map emb,
        monomial (α - cellLcmExp ξ.1) (1 : k) •
          (((cellIncidence ord ξ.1 η.1 : MvPolynomial V k) * cellLcmQuot ξ.1 η.1) •
            taylorBasisGen I s η) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hle_u : cellLcmExp (ξ.1.erase u.1) ≤ cellLcmExp ξ.1 :=
      cellLcmExp_mono (Finset.erase_subset u.1 ξ.1)
    have hexp : (α - cellLcmExp ξ.1) + (cellLcmExp ξ.1 - cellLcmExp (ξ.1.erase u.1)) =
        α - cellLcmExp (ξ.1.erase u.1) := by
      ext v
      have h1 := hle_u v; have h2 := hξ v
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      omega
    have hmul :
        (cellIncidence ord ξ.1 (ξ.1.erase u.1) : MvPolynomial V k) *
            monomial (α - cellLcmExp (ξ.1.erase u.1)) (1 : k) =
          monomial (α - cellLcmExp ξ.1) (1 : k) *
            ((cellIncidence ord ξ.1 (ξ.1.erase u.1) : MvPolynomial V k) *
              cellLcmQuot ξ.1 (ξ.1.erase u.1)) := by
      have hmon : monomial (α - cellLcmExp ξ.1) (1 : k) * cellLcmQuot ξ.1 (ξ.1.erase u.1) =
          monomial (α - cellLcmExp (ξ.1.erase u.1)) (1 : k) := by
        rw [cellLcmQuot_def, monomial_mul_monomial, one_mul, hexp]
      rw [← hmon]
      ring
    change cellIncidence ord ξ.1 (ξ.1.erase u.1) •
        (monomial (α - cellLcmExp (ξ.1.erase u.1)) (1 : k) • taylorBasisGen I s (emb u)) =
      monomial (α - cellLcmExp ξ.1) (1 : k) •
        (((cellIncidence ord ξ.1 (ξ.1.erase u.1) : MvPolynomial V k) *
          cellLcmQuot ξ.1 (ξ.1.erase u.1)) • taylorBasisGen I s (emb u))
    rw [← smul_assoc, zsmul_eq_mul, ← mul_smul, hmul, mul_smul]
  refine (Finset.sum_subset (Finset.subset_univ _) fun η _ hnot ↦ ?_).symm.trans hsum_eq.symm
  by_cases hsub : η.1 ⊆ ξ.1
  · have hsd : (ξ.1 \ η.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, ξ.2, η.2]; omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hsd
    have hu_mem : u ∈ ξ.1 \ η.1 := hu ▸ Finset.mem_singleton_self u
    have huξ : u ∈ ξ.1 := (Finset.mem_sdiff.mp hu_mem).1
    have huη : u ∉ η.1 := (Finset.mem_sdiff.mp hu_mem).2
    have herase : ξ.1.erase u = η.1 := by
      refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
      · exact Finset.mem_erase.mpr ⟨fun hxu ↦ huη (hxu ▸ hx), hsub hx⟩
      · rw [Finset.card_erase_of_mem huξ, ξ.2, η.2]; rfl
    exact False.elim (hnot (Finset.mem_map.mpr
      ⟨⟨u, huξ⟩, Finset.mem_attach _ _, Subtype.ext herase⟩))
  · rw [cellIncidence_of_not_adj ord (fun h ↦ hsub h.1), Int.cast_zero, zero_mul, zero_smul,
      smul_zero]

omit [Nontrivial k] in
private theorem cellIncidence_insert_max_eq_one {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I))
    {K : Finset (minimalMonomialGenFinset I)} (hK : K.Nonempty)
    {ξ : TaylorCell I} (hξ : ξ ⊆ K)
    (hm₀ : @Finset.max' _ ord K hK ∉ ξ) :
    let _ := ord
    cellIncidence ord (insert (K.max' hK) ξ) ξ = 1 := by
  dsimp only
  let _ := ord
  rw [cellIncidence_insert_of_notMem ord hm₀]
  have hfilt : (ξ.filter fun x ↦ K.max' hK < x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    exact fun x hx ↦ not_lt_of_ge (Finset.le_max' K x (hξ hx))
  rw [hfilt, Finset.card_empty, pow_zero]

omit [Nontrivial k] in
private theorem cellIncidence_insert_max_erase_eq_neg {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I))
    {K : Finset (minimalMonomialGenFinset I)} (hK : K.Nonempty)
    {σ : TaylorCell I} (hσ : σ ⊆ K)
    (hm₀ : @Finset.max' _ ord K hK ∉ σ) {u : minimalMonomialGenFinset I} (hu : u ∈ σ) :
    let _ := ord
    cellIncidence ord (insert (K.max' hK) σ) (insert (K.max' hK) (σ.erase u)) =
      -cellIncidence ord σ (σ.erase u) := by
  dsimp only
  let _ := ord
  set m₀ := K.max' hK
  have hum₀ : u ≠ m₀ := fun h ↦ hm₀ (h ▸ hu)
  have hlt : u < m₀ := lt_of_le_of_ne (Finset.le_max' K u (hσ hu)) hum₀
  have hu_not_er : u ∉ σ.erase u := Finset.notMem_erase u σ
  have hu_not_ins : u ∉ insert m₀ (σ.erase u) := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hum₀, hu_not_er⟩
  have hm₀_not_er : m₀ ∉ σ.erase u := fun h ↦ hm₀ (Finset.mem_of_mem_erase h)
  have hins_σ : insert u (σ.erase u) = σ := Finset.insert_erase hu
  have hins_top : insert u (insert m₀ (σ.erase u)) = insert m₀ σ := by
    rw [Finset.insert_comm, hins_σ]
  have h1 : cellIncidence ord (insert m₀ σ) (insert m₀ (σ.erase u)) =
      (-1 : ℤ) ^ ((σ.erase u).filter fun x ↦ u < x).card * (-1) := by
    rw [← hins_top, cellIncidence_insert_of_notMem ord hu_not_ins, Finset.filter_insert,
      ite_eq_left hlt,
      Finset.card_insert_of_notMem (fun h ↦ hm₀_not_er (Finset.mem_of_mem_filter m₀ h)),
      pow_succ]
  have h2 : cellIncidence ord σ (σ.erase u) =
      (-1 : ℤ) ^ ((σ.erase u).filter fun x ↦ u < x).card := by
    have h := cellIncidence_insert_of_notMem ord hu_not_er
    rwa [hins_σ] at h
  rw [h1, h2, mul_neg_one]

/-- **Multidegree contracting homotopy identity at homological degree `0`**: whenever
`taylorMultidegGenFinset I α` is nonempty, `∂_1 (s_0 (monomial α c • e_∅)) = monomial α c • e_∅`. -/
theorem taylorDiff_taylorHomotopy_zero_of_nonempty (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) {α : V →₀ ℕ}
    (hK : (taylorMultidegGenFinset I α).Nonempty) (c : k) :
    taylorDiff I ord 0
      (taylorHomotopy I ord 0 (monomial α c • taylorBasisGen I 0 (taylorEmptyIdx I))) =
      monomial α c • taylorBasisGen I 0 (taylorEmptyIdx I) := by
  have hc : monomial α c • taylorBasisGen I 0 (taylorEmptyIdx I) =
      c • (monomial α (1 : k) • taylorBasisGen I 0 (taylorEmptyIdx I)) := by
    rw [← smul_assoc, smul_monomial, smul_eq_mul, mul_one]
  rw [hc, map_smul, LinearMap.map_smul_of_tower, taylorHomotopy_monomial_one_smul]
  let _ := ord
  have hα0 : α + cellLcmExp (taylorEmptyIdx I).1 = α := by
    rw [coe_taylorEmptyIdx, cellLcmExp_empty, add_zero]
  set m₀ := (taylorMultidegGenFinset I α).max' hK
  have hm₀_not : m₀ ∉ (taylorEmptyIdx I).1 := Finset.notMem_empty m₀
  rw [taylorHomotopyTerm_of_notMem I ord 0 (taylorEmptyIdx I) hα0 hK hm₀_not]
  dsimp only
  have hm₀_le : genExp m₀ ≤ α :=
    mem_taylorMultidegGenFinset_iff.mp (Finset.max'_mem (taylorMultidegGenFinset I α) hK)
  have hins : insert m₀ (taylorEmptyIdx I).1 = {m₀} := rfl
  have hidx : (⟨insert m₀ (taylorEmptyIdx I).1,
        by rw [Finset.card_insert_of_notMem hm₀_not, (taylorEmptyIdx I).2]⟩ :
        TaylorBasisIdx I 1) =
      ⟨{m₀}, Finset.card_singleton m₀⟩ := Subtype.ext hins
  rw [hidx, hins, map_smul, taylorDiff_zero_singleton]
  congr 1
  rw [← mul_smul, ← monomial_genExp m₀, cellLcmExp_singleton, monomial_mul_monomial, mul_one,
    tsub_add_cancel_of_le hm₀_le]

/-- **Multidegree contracting homotopy identity on ideal monomials**: whenever
`monomial α (1 : k) ∈ I`, `∂_1 (s_0 (monomial α c • e_∅)) = monomial α c • e_∅`. -/
theorem taylorDiff_taylorHomotopy_zero_of_mem {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {α : V →₀ ℕ}
    (hα : monomial α (1 : k) ∈ I) (c : k) :
    taylorDiff I ord 0
      (taylorHomotopy I ord 0 (monomial α c • taylorBasisGen I 0 (taylorEmptyIdx I))) =
      monomial α c • taylorBasisGen I 0 (taylorEmptyIdx I) :=
  taylorDiff_taylorHomotopy_zero_of_nonempty I ord (nonempty_taylorMultidegGenFinset_of_mem hα) c

/-- **Global contracting homotopy identity `∂_{r + 2} ∘ s_{r + 1} + s_r ∘ ∂_{r + 1} = id`** on
`taylorTermObj I (r + 1)` for every `r : ℕ`. -/
theorem taylorDiff_taylorHomotopy_add_taylorHomotopy_taylorDiff (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ)
    (x : taylorTermObj I (r + 1)) :
    taylorDiff I ord (r + 1) (taylorHomotopy I ord (r + 1) x) +
      taylorHomotopy I ord r (taylorDiff I ord r x) = x := by
  let L : taylorTermObj I (r + 1) →ₗ[k] taylorTermObj I (r + 1) :=
    (taylorDiff I ord (r + 1)).restrictScalars k ∘ₗ taylorHomotopy I ord (r + 1) +
      taylorHomotopy I ord r ∘ₗ (taylorDiff I ord r).restrictScalars k
  suffices hL : L = LinearMap.id from LinearMap.congr_fun hL x
  let _ := Classical.decEq (TaylorBasisIdx I (r + 1))
  refine DirectSum.linearMap_ext k fun σ ↦ MvPolynomial.linearMap_ext fun β ↦
    LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, lof_monomial_eq_smul_taylorBasisGen, L,
    LinearMap.add_apply, LinearMap.coe_restrictScalars]
  let _ := ord
  set α := β + cellLcmExp σ.1
  have hle_σ : cellLcmExp σ.1 ≤ α := le_add_left le_rfl
  have hsub_K : σ.1 ⊆ taylorMultidegGenFinset I α := subset_taylorMultidegGenFinset_iff.mpr hle_σ
  have hσ_ne : σ.1.Nonempty := Finset.card_pos.mp (by rw [σ.2]; omega)
  have hK : (taylorMultidegGenFinset I α).Nonempty := hσ_ne.mono hsub_K
  set m₀ := (taylorMultidegGenFinset I α).max' hK
  have hm₀_le : genExp m₀ ≤ α :=
    mem_taylorMultidegGenFinset_iff.mp (Finset.max'_mem (taylorMultidegGenFinset I α) hK)
  have hβ_eq : α - cellLcmExp σ.1 = β := add_tsub_cancel_right β (cellLcmExp σ.1)
  rw [taylorHomotopy_monomial_one_smul]
  have hd_σ := taylorDiff_monomial_smul_eq_sum_erase I ord r σ hle_σ
  dsimp only at hd_σ
  rw [hβ_eq] at hd_σ
  rw [hd_σ, map_sum]
  by_cases hm₀ : m₀ ∈ σ.1
  · rw [taylorHomotopyTerm_of_mem I ord (r + 1) σ (α := α) rfl hK hm₀, map_zero, zero_add]
    rw [Finset.sum_eq_single ⟨m₀, hm₀⟩]
    · dsimp only
      rw [map_zsmul, taylorHomotopy_monomial_one_smul]
      have hle_er : cellLcmExp (σ.1.erase m₀) ≤ α :=
        (cellLcmExp_mono (Finset.erase_subset m₀ σ.1)).trans hle_σ
      have hα_er : (α - cellLcmExp (σ.1.erase m₀)) + cellLcmExp (σ.1.erase m₀) = α :=
        tsub_add_cancel_of_le hle_er
      have hm₀_not_er : m₀ ∉ σ.1.erase m₀ := Finset.notMem_erase m₀ σ.1
      have hht0 : taylorHomotopyTerm I ord r
          ⟨σ.1.erase m₀, by rw [Finset.card_erase_of_mem hm₀, σ.2]; rfl⟩
          (α - cellLcmExp (σ.1.erase m₀)) =
          monomial (α - cellLcmExp (insert m₀ (σ.1.erase m₀))) (1 : k) •
            taylorBasisGen I (r + 1)
              ⟨insert m₀ (σ.1.erase m₀), by
                rw [Finset.card_insert_of_notMem hm₀_not_er, Finset.card_erase_of_mem hm₀, σ.2]
                rfl⟩ :=
        taylorHomotopyTerm_of_notMem I ord r
          ⟨σ.1.erase m₀, by rw [Finset.card_erase_of_mem hm₀, σ.2]; rfl⟩ hα_er hK hm₀_not_er
      rw [hht0]
      have hins : insert m₀ (σ.1.erase m₀) = σ.1 := Finset.insert_erase hm₀
      have hinc : cellIncidence ord σ.1 (σ.1.erase m₀) = 1 := by
        have h := cellIncidence_insert_max_eq_one ord hK
          ((Finset.erase_subset m₀ σ.1).trans hsub_K) hm₀_not_er
        dsimp only at h
        rwa [hins] at h
      have hidx : (⟨insert m₀ (σ.1.erase m₀), by
            rw [Finset.card_insert_of_notMem hm₀_not_er, Finset.card_erase_of_mem hm₀, σ.2]
            rfl⟩ : TaylorBasisIdx I (r + 1)) = σ := Subtype.ext hins
      rw [hinc, one_smul, hidx, hins, hβ_eq]
    · intro u _ hum₀
      have hne_val : m₀ ≠ u.1 := fun h ↦ hum₀ (Subtype.ext h.symm)
      rw [map_zsmul, taylorHomotopy_monomial_one_smul]
      have hle_u : cellLcmExp (σ.1.erase u.1) ≤ α :=
        (cellLcmExp_mono (Finset.erase_subset u.1 σ.1)).trans hle_σ
      have hα_u : (α - cellLcmExp (σ.1.erase u.1)) + cellLcmExp (σ.1.erase u.1) = α :=
        tsub_add_cancel_of_le hle_u
      have hm₀_er : m₀ ∈ σ.1.erase u.1 := Finset.mem_erase.mpr ⟨hne_val, hm₀⟩
      have hht_u : taylorHomotopyTerm I ord r
          ⟨σ.1.erase u.1, by rw [Finset.card_erase_of_mem u.2, σ.2]; rfl⟩
          (α - cellLcmExp (σ.1.erase u.1)) = 0 :=
        taylorHomotopyTerm_of_mem I ord r
          ⟨σ.1.erase u.1, by rw [Finset.card_erase_of_mem u.2, σ.2]; rfl⟩ hα_u hK hm₀_er
      rw [hht_u, smul_zero]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_attach _ ⟨m₀, hm₀⟩))
  · let σp : TaylorBasisIdx I (r + 2) :=
      ⟨insert m₀ σ.1, by rw [Finset.card_insert_of_notMem hm₀, σ.2]⟩
    have hle_σp : cellLcmExp σp.1 ≤ α := by
      change cellLcmExp (insert m₀ σ.1) ≤ α
      rw [cellLcmExp_insert]
      exact sup_le hm₀_le hle_σ
    have hht_top : taylorHomotopyTerm I ord (r + 1) σ β =
        monomial (α - cellLcmExp σp.1) (1 : k) • taylorBasisGen I (r + 2) σp :=
      taylorHomotopyTerm_of_notMem I ord (r + 1) σ (α := α) rfl hK hm₀
    have hd_σp := taylorDiff_monomial_smul_eq_sum_erase I ord (r + 1) σp hle_σp
    dsimp only at hd_σp
    rw [hht_top, hd_σp]
    let w₀ : {w // w ∈ σp.1} := ⟨m₀, Finset.mem_insert_self m₀ σ.1⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_attach σp.1 w₀)]
    have hw₀_term :
        cellIncidence ord σp.1 (σp.1.erase w₀.1) •
          (monomial (α - cellLcmExp (σp.1.erase w₀.1)) (1 : k) •
            taylorBasisGen I (r + 1)
              ⟨σp.1.erase w₀.1, by rw [Finset.card_erase_of_mem w₀.2, σp.2]; rfl⟩) =
          monomial β (1 : k) • taylorBasisGen I (r + 1) σ := by
      have her : σp.1.erase w₀.1 = σ.1 := Finset.erase_insert hm₀
      have hinc : cellIncidence ord σp.1 (σp.1.erase w₀.1) = 1 := by
        rw [her]
        exact cellIncidence_insert_max_eq_one ord hK hsub_K hm₀
      have hidx : (⟨σp.1.erase w₀.1, by rw [Finset.card_erase_of_mem w₀.2, σp.2]; rfl⟩ :
          TaylorBasisIdx I (r + 1)) = σ := Subtype.ext her
      rw [hinc, one_smul, hidx, her, hβ_eq]
    rw [hw₀_term, add_assoc]
    suffices hcancel :
        (∑ w ∈ σp.1.attach.erase w₀,
          cellIncidence ord σp.1 (σp.1.erase w.1) •
            (monomial (α - cellLcmExp (σp.1.erase w.1)) (1 : k) •
              taylorBasisGen I (r + 1)
                ⟨σp.1.erase w.1, by rw [Finset.card_erase_of_mem w.2, σp.2]; rfl⟩)) +
        ∑ u ∈ σ.1.attach,
          (taylorHomotopy I ord r)
            (cellIncidence ord σ.1 (σ.1.erase u.1) •
              (monomial (α - cellLcmExp (σ.1.erase u.1)) (1 : k) •
                taylorBasisGen I r
                  ⟨σ.1.erase u.1, by rw [Finset.card_erase_of_mem u.2, σ.2]; rfl⟩)) = 0 by
      rw [hcancel, add_zero]
    let emb_u : {u // u ∈ σ.1} ↪ {w // w ∈ σp.1} :=
      ⟨fun u ↦ ⟨u.1, Finset.mem_insert_of_mem u.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (fun w : {w // w ∈ σp.1} ↦ w.1) h)⟩
    have hattach_eq : σp.1.attach.erase w₀ = σ.1.attach.map emb_u := by
      ext w
      simp only [Finset.mem_erase, Finset.mem_attach, and_true, Finset.mem_map, true_and]
      refine ⟨fun hw_ne ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp w.2 with heq | hmem
        · exact False.elim (hw_ne (Subtype.ext heq))
        · exact ⟨⟨w.1, hmem⟩, Subtype.ext rfl⟩
      · rintro ⟨⟨u, hu⟩, rfl⟩ hval
        have hval' : u = m₀ := congrArg Subtype.val hval
        exact hm₀ (hval' ▸ hu)
    rw [hattach_eq, Finset.sum_map, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hum₀ : u.1 ≠ m₀ := fun h ↦ hm₀ (h ▸ u.2)
    have her_ins : σp.1.erase (emb_u u).1 = insert m₀ (σ.1.erase u.1) :=
      Finset.erase_insert_of_ne hum₀.symm
    have hm₀_not_er : m₀ ∉ σ.1.erase u.1 := fun h ↦ hm₀ (Finset.mem_of_mem_erase h)
    have hle_u : cellLcmExp (σ.1.erase u.1) ≤ α :=
      (cellLcmExp_mono (Finset.erase_subset u.1 σ.1)).trans hle_σ
    have hα_u : (α - cellLcmExp (σ.1.erase u.1)) + cellLcmExp (σ.1.erase u.1) = α :=
      tsub_add_cancel_of_le hle_u
    have hht_u2 : taylorHomotopyTerm I ord r
        ⟨σ.1.erase u.1, by rw [Finset.card_erase_of_mem u.2, σ.2]; rfl⟩
        (α - cellLcmExp (σ.1.erase u.1)) =
        monomial (α - cellLcmExp (insert m₀ (σ.1.erase u.1))) (1 : k) •
          taylorBasisGen I (r + 1)
            ⟨insert m₀ (σ.1.erase u.1), by
              rw [Finset.card_insert_of_notMem hm₀_not_er, Finset.card_erase_of_mem u.2, σ.2]
              rfl⟩ :=
      taylorHomotopyTerm_of_notMem I ord r
        ⟨σ.1.erase u.1, by rw [Finset.card_erase_of_mem u.2, σ.2]; rfl⟩ hα_u hK hm₀_not_er
    rw [map_zsmul, taylorHomotopy_monomial_one_smul, hht_u2]
    have hidx : (⟨σp.1.erase (emb_u u).1,
          by rw [Finset.card_erase_of_mem (emb_u u).2, σp.2]; rfl⟩ :
          TaylorBasisIdx I (r + 1)) =
        ⟨insert m₀ (σ.1.erase u.1), by
          rw [Finset.card_insert_of_notMem hm₀_not_er, Finset.card_erase_of_mem u.2, σ.2]
          rfl⟩ := Subtype.ext her_ins
    have hsign : cellIncidence ord σp.1 (σp.1.erase (emb_u u).1) =
        -cellIncidence ord σ.1 (σ.1.erase u.1) := by
      rw [her_ins]
      exact cellIncidence_insert_max_erase_eq_neg ord hK hsub_K hm₀ u.2
    rw [hidx, hsign, her_ins, neg_zsmul, neg_add_cancel]

/-- **Exactness of the Taylor complex at homological degree `0`**: for every monomial ideal `I`,
`Function.Exact (taylorDiff I ord 0) (taylorQuotientAugmentation I)`. -/
theorem exact_taylorDiff_taylorQuotientAugmentation {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (ord : LinearOrder (minimalMonomialGenFinset I)) :
    Function.Exact (taylorDiff I ord 0) (taylorQuotientAugmentation I) := by
  rw [LinearMap.exact_iff]
  refine le_antisymm ?_
    (LinearMap.range_le_ker_iff.mpr (taylorQuotientAugmentation_comp_taylorDiff_zero I ord))
  intro x hx
  rw [LinearMap.mem_ker, taylorQuotientAugmentation_apply, Ideal.Quotient.eq_zero_iff_mem] at hx
  have hx_span : x (taylorEmptyIdx I) ∈
      Ideal.span (↑(minimalMonomialGenFinset I) : Set (MvPolynomial V k)) :=
    hI.span_minimalMonomialGenFinset.symm ▸ hx
  have hx_eq : x = x (taylorEmptyIdx I) • taylorBasisGen I 0 (taylorEmptyIdx I) := by
    conv_lhs => rw [← sum_smul_taylorBasisGen x]
    rw [Fintype.sum_unique]; rfl
  rw [hx_eq]
  refine Submodule.span_induction
    (p := fun f _ ↦ f • taylorBasisGen I 0 (taylorEmptyIdx I) ∈
      LinearMap.range (taylorDiff I ord 0))
    (fun f hf ↦ ?_)
    (by rw [zero_smul]; exact Submodule.zero_mem _)
    (fun f g _ _ hf hg ↦ by rw [add_smul]; exact Submodule.add_mem _ hf hg)
    (fun a f _ hf ↦ by rw [smul_eq_mul, mul_smul]; exact Submodule.smul_mem _ a hf) hx_span
  exact ⟨taylorBasisGen I 1 ⟨{⟨f, hf⟩}, Finset.card_singleton ⟨f, hf⟩⟩,
    taylorDiff_zero_singleton I ord ⟨f, hf⟩⟩

/-- **Exactness of the Taylor complex in all positive homological degrees `r + 1`**:
`Function.Exact (taylorDiff I ord (r + 1)) (taylorDiff I ord r)`. -/
theorem exact_taylorDiff_taylorDiff (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) :
    Function.Exact (taylorDiff I ord (r + 1)) (taylorDiff I ord r) := by
  rw [LinearMap.exact_iff]
  refine le_antisymm ?_
    (LinearMap.range_le_ker_iff.mpr (taylorDiff_comp_taylorDiff I ord r))
  intro x hx
  rw [LinearMap.mem_ker] at hx
  refine ⟨taylorHomotopy I ord (r + 1) x, ?_⟩
  have hid := taylorDiff_taylorHomotopy_add_taylorHomotopy_taylorDiff I ord r x
  rwa [hx, map_zero, add_zero] at hid

/-- **Bundled `ℤ`-graded Taylor free resolution** of `MvPolynomial V k ⧸ I` over a nontrivial
commutative ring `k` for any monomial ideal `I` and generator ordering `ord`. -/
@[expose] noncomputable def taylorGradedResolution {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (ord : LinearOrder (minimalMonomialGenFinset I)) :
    TauCeti.GradedProjectiveResolution.{u, u, u, u} (TauCeti.mvPolynomialGrade V k)
      (TauCeti.quotientIdealGrading V k I
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hI)) where
  X n := taylorTermObj I n
  grading n := (taylorTermObj I n).grading
  gradedSMul n := (taylorTermObj I n).gradedSMul
  projective _ := Module.Projective.directSum_iff.mpr fun _ ↦ inferInstance
  d n := taylorDiff I ord n
  «π» := taylorQuotientAugmentation I
  isHomogeneous_d n := isHomogeneous_taylorDiff I ord n
  isHomogeneous_π := isHomogeneous_taylorQuotientAugmentation hI
  surjective_π := taylorQuotientAugmentation_surjective I
  exact_d_π := exact_taylorDiff_taylorQuotientAugmentation hI ord
  exact_d_d n := exact_taylorDiff_taylorDiff I ord n

@[simp] theorem taylorGradedResolution_X {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (ord : LinearOrder (minimalMonomialGenFinset I)) (n : ℕ) :
    (taylorGradedResolution hI ord).X n = taylorTermObj I n := rfl

@[simp] theorem taylorGradedResolution_grading {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (ord : LinearOrder (minimalMonomialGenFinset I)) (n : ℕ) :
    (taylorGradedResolution hI ord).grading n = (taylorTermObj I n).grading := rfl

@[simp] theorem taylorGradedResolution_d {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (ord : LinearOrder (minimalMonomialGenFinset I)) (n : ℕ) :
    (taylorGradedResolution hI ord).d n = taylorDiff I ord n := rfl

@[simp] theorem taylorGradedResolution_π {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (ord : LinearOrder (minimalMonomialGenFinset I)) :
    (taylorGradedResolution hI ord).π = taylorQuotientAugmentation I := rfl

/-- Above `n = (minimalMonomialGenFinset I).card`, the terms of `taylorGradedResolution hI ord`
vanish (`Subsingleton`). -/
theorem subsingleton_taylorGradedResolution_X_of_gt {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (ord : LinearOrder (minimalMonomialGenFinset I)) {r : ℕ}
    (hr : (minimalMonomialGenFinset I).card < r) :
    Subsingleton ((taylorGradedResolution hI ord).X r) :=
  subsingleton_taylorTermObj_of_gt hr

/-- **Taylor projective-dimension bound**: for any monomial ideal `I` in finitely many variables
over a nontrivial commutative ring `k`, `MvPolynomial V k ⧸ I` has projective dimension
`< #𝒢(I) + 1` (i.e., `≤ #𝒢(I)`). -/
theorem hasProjectiveDimensionLT_quotient_of_isMonomialIdeal {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) :
    HasProjectiveDimensionLT (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I))
      ((minimalMonomialGenFinset I).card + 1) := by
  let e := Fintype.equivFin (minimalMonomialGenFinset I)
  let ord := linearOrderOfEquiv e.symm
  exact (taylorGradedResolution hI ord).hasProjectiveDimensionLT
    (M := TauCeti.quotientIdealObj V k I (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hI))
    ((minimalMonomialGenFinset I).card + 1)
    fun r hr ↦ subsingleton_taylorTermObj_of_gt (Nat.lt_of_succ_le hr)

end ExactnessAndResolution

/-! ### 4. Concrete `[Nontrivial]` Benchmark Witness on `MvPolynomial (Fin 2) ℚ` -/

section Witnesses

/-- Concrete benchmark ideal `I = Ideal.span {X 0, X 1}` in `MvPolynomial (Fin 2) ℚ`. -/
noncomputable def taylorWitnessIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {X 0, X 1}

/-- Definitional unfolding of `MvPolynomial.taylorWitnessIdeal`. -/
lemma taylorWitnessIdeal_def :
    taylorWitnessIdeal = (Ideal.span {X 0, X 1} : Ideal (MvPolynomial (Fin 2) ℚ)) := by rfl

private lemma taylorWitnessIdeal_eq_range :
    taylorWitnessIdeal =
      Ideal.span (Set.range fun i : Fin 2 ↦ monomial (Finsupp.single i 1) (1 : ℚ)) := by
  have hrng : (Set.range fun i : Fin 2 ↦ monomial (Finsupp.single i 1) (1 : ℚ)) = {X 0, X 1} := by
    ext p
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two, X]
    tauto
  rw [taylorWitnessIdeal_def, hrng]

private lemma taylorWitness_inj :
    Function.Injective (fun i : Fin 2 ↦ Finsupp.single i (1 : ℕ)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl |
    (have hc := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hij; simp at hc)

private lemma taylorWitness_anti :
    Pairwise (fun i j : Fin 2 ↦ ¬ Finsupp.single i (1 : ℕ) ≤ Finsupp.single j 1) := by
  intro i j hij hle
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · have h0 := hle 0; simp at h0
  · have h1 := hle 1; simp at h1
  · exact hij rfl

/-- `taylorWitnessIdeal = Ideal.span {X 0, X 1}` in `MvPolynomial (Fin 2) ℚ` is a monomial ideal. -/
theorem isMonomialIdeal_taylorWitnessIdeal : IsMonomialIdeal taylorWitnessIdeal := by
  have hrng : (Set.range fun i : Fin 2 ↦ monomial (Finsupp.single i 1) (1 : ℚ)) =
      (fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        Set.range (fun i : Fin 2 ↦ Finsupp.single i 1) := by
    ext p
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
  rw [taylorWitnessIdeal_eq_range, hrng]
  exact isMonomialIdeal_span_monomial_image _

/-- Properness (`≠ ⊤`) of `taylorWitnessIdeal` in `MvPolynomial (Fin 2) ℚ`. -/
theorem taylorWitnessIdeal_ne_top : taylorWitnessIdeal ≠ ⊤ := by
  intro htop
  have h1 : (1 : MvPolynomial (Fin 2) ℚ) ∈ taylorWitnessIdeal := htop ▸ Submodule.mem_top
  rw [taylorWitnessIdeal_eq_range, ← Set.image_univ, ← Set.image_image
    (g := fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) (f := fun i : Fin 2 ↦ Finsupp.single i 1),
    mem_ideal_span_monomial_image] at h1
  have hmem0 : (0 : Fin 2 →₀ ℕ) ∈ (1 : MvPolynomial (Fin 2) ℚ).support := by
    classical
    rw [one_def, support_monomial, ite_eq_right one_ne_zero]
    exact Finset.mem_singleton_self 0
  obtain ⟨_, ⟨i, -, rfl⟩, hle⟩ := h1 0 hmem0
  have hi := hle i
  simp at hi

/-- The quotient `MvPolynomial (Fin 2) ℚ ⧸ taylorWitnessIdeal` is `[Nontrivial]`. -/
instance instNontrivialQuotientTaylorWitnessIdeal :
    Nontrivial (MvPolynomial (Fin 2) ℚ ⧸ taylorWitnessIdeal) :=
  Ideal.Quotient.nontrivial_iff.mpr taylorWitnessIdeal_ne_top

/-- In homological degree `2`, `TaylorBasisIdx taylorWitnessIdeal 2` has cardinality `1`. -/
theorem card_taylorBasisIdx_taylorWitnessIdeal_two :
    Fintype.card (TaylorBasisIdx taylorWitnessIdeal 2) = 1 := by
  let e := minimalMonomialGenEquivOfAntichain taylorWitness_inj taylorWitness_anti
    taylorWitnessIdeal_eq_range
  have hcard : (minimalMonomialGenFinset taylorWitnessIdeal).card = 2 := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_congr e.symm
  rw [card_taylorBasisIdx, hcard]
  rfl

/-- The top Taylor module `taylorTermObj taylorWitnessIdeal 2` is `[Nontrivial]`. -/
instance instNontrivialTaylorTermObjTaylorWitnessIdealTwo :
    Nontrivial (taylorTermObj taylorWitnessIdeal 2) := by
  classical
  have hpos : 0 < Fintype.card (TaylorBasisIdx taylorWitnessIdeal 2) := by
    rw [card_taylorBasisIdx_taylorWitnessIdeal_two]; omega
  obtain ⟨σ⟩ := Fintype.card_pos_iff.mp hpos
  refine ⟨⟨taylorBasisGen taylorWitnessIdeal 2 σ, 0, fun h ↦ ?_⟩⟩
  have hc := congrArg (fun x : taylorTermObj taylorWitnessIdeal 2 ↦ x σ) h
  rw [taylorBasisGen_apply, ite_eq_left rfl, DFinsupp.zero_apply] at hc
  exact one_ne_zero hc

/-- Explicit benchmark verification on `MvPolynomial (Fin 2) ℚ` for
`I = Ideal.span {X 0, X 1}`: nontriviality of `R ⧸ I` and `F_2`, rank `1` in homological degree `2`,
vanishing in homological degree `3`, and full exactness of `taylorGradedResolution`. -/
theorem taylorWitnessIdeal_resolution_properties :
    Fintype.card (TaylorBasisIdx taylorWitnessIdeal 2) = 1 ∧
      Subsingleton (taylorTermObj taylorWitnessIdeal 3) ∧
      ∃ ord : LinearOrder (minimalMonomialGenFinset taylorWitnessIdeal),
        Function.Surjective
          (taylorGradedResolution isMonomialIdeal_taylorWitnessIdeal ord).π ∧
        Function.Exact
          ((taylorGradedResolution isMonomialIdeal_taylorWitnessIdeal ord).d 0)
          (taylorGradedResolution isMonomialIdeal_taylorWitnessIdeal ord).π ∧
        ∀ r : ℕ, Function.Exact
          ((taylorGradedResolution isMonomialIdeal_taylorWitnessIdeal ord).d (r + 1))
          ((taylorGradedResolution isMonomialIdeal_taylorWitnessIdeal ord).d r) := by
  let e := minimalMonomialGenEquivOfAntichain taylorWitness_inj taylorWitness_anti
    taylorWitnessIdeal_eq_range
  have hcard : (minimalMonomialGenFinset taylorWitnessIdeal).card = 2 := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_congr e.symm
  let ord := linearOrderOfEquiv e
  exact ⟨card_taylorBasisIdx_taylorWitnessIdeal_two,
    subsingleton_taylorTermObj_of_gt (by rw [hcard]; omega),
    ord,
    (taylorGradedResolution isMonomialIdeal_taylorWitnessIdeal ord).surjective_π,
    (taylorGradedResolution isMonomialIdeal_taylorWitnessIdeal ord).exact_d_π,
    (taylorGradedResolution isMonomialIdeal_taylorWitnessIdeal ord).exact_d_d⟩

end Witnesses

end MvPolynomial

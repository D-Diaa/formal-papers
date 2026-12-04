module

public import PaperLib.Analysis.CStarAlgebra.Inclusion.ConditionalExpectation
public import PaperLib.Analysis.CStarAlgebra.Inclusion.Normalizer

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

/-!
# Generalized Cartan Subalgebras and Unique C⋆-Conditional Expectations

This module develops Exel's generalized Cartan subalgebras for unital $C^*$-algebra inclusions,
their invariance under arbitrary $*$-algebra equivalences, and the finite-dimensional equivalence
between relative-commutant triviality ($B' \cap A \subseteq B$), `Max'`, and uniqueness of the
$C^*$-conditional expectation onto $B$:

1. **Generalized Cartan subalgebras**: `PaperLib.StarSubalgebra.IsGeneralizedCartan` combining
   containment of an approximate unit, Exel's `Max'` property, regularity (`IsRegularIn`), and
   existence of a faithful $C^*$-conditional expectation
   (`TauCeti.CStarConditionalExpectation.IsFaithful`), together with its projection API and general
   relative-commutant inclusion (`PaperLib.StarSubalgebra.IsGeneralizedCartan.centralizer_le`).
2. **Isomorphism and automorphism invariance**: `PaperLib.StarAlgEquiv.isGeneralizedCartan_map_iff`
   proving `(B.map σ.toStarAlgHom).IsGeneralizedCartan ↔ B.IsGeneralizedCartan` for arbitrary
   (possibly infinite-dimensional) unital $C^*$-algebras `A` and `C` and `σ : A ≃⋆ₐ[ℂ] C`.
3. **Uniqueness of $C^*$-conditional expectations vs relative commutant in finite dimension**:
   * `PaperLib.CStarConditionalExpectation.map_mem_center_of_mem_centralizer`: any
     $C^*$-conditional expectation maps the relative commutant `B' ∩ A` into `Z(B)`.
   * `PaperLib.CStarConditionalExpectation.isFaithful_of_subsingleton_finiteDimensional`: if `A` is
     finite-dimensional and the $C^*$-conditional expectation onto `B` is unique, then it is
     faithful.
   * `PaperLib.StarSubalgebra.existsUnique_cstarConditionalExpectation_iff_centralizer_le`: in
     finite dimension,
     `(∃! E : TauCeti.CStarConditionalExpectation B.subtype, True) ↔ B' ∩ A ≤ B`,
     proved via Watatani's quasi-basis uniqueness in one direction and strictly positive central
     rescaling of perturbed expectations $E_c(y) = E(c y c)$ in the converse direction.
4. **Finite-dimensional structural characterizations**:
   * `PaperLib.StarSubalgebra.isGeneralizedCartan_iff_isRegularIn_and_hasMaxPrime`: in finite
     dimension, `IsGeneralizedCartan B ↔ IsRegularIn B ∧ HasMaxPrime B`.
   * `PaperLib.StarSubalgebra.hasMaxPrime_relCommutant_uniqueExp_tfae`: unconditional four-way
     equivalence between `HasMaxPrime B`, `B' ∩ A ≤ B`, `B' ∩ A = Z(B)`, and
     `∃! E : TauCeti.CStarConditionalExpectation B.subtype, True`.
5. **Concrete positive and negative witnesses**: `PaperLib.CStarAlgebra.diagMatrixTwoSubalgebra` in
   $M_2(\mathbb{C})$ is a generalized Cartan subalgebra with a unique $C^*$-conditional
   expectation, whereas `PaperLib.CStarAlgebra.blockOneScalarTwoSubalgebra`
   ($M_1(\mathbb{C}) \oplus \mathbb{C} I_2 \subseteq M_3(\mathbb{C})$) is neither generalized
   Cartan nor admits a unique $C^*$-conditional expectation.

## Main definitions

* `PaperLib.StarSubalgebra.IsGeneralizedCartan`: generalized Cartan subalgebra predicate.

## Main results

* `PaperLib.StarSubalgebra.isGeneralizedCartan_iff`,
  `PaperLib.StarSubalgebra.IsGeneralizedCartan.containsApproximateUnit`,
  `PaperLib.StarSubalgebra.IsGeneralizedCartan.hasMaxPrime`,
  `PaperLib.StarSubalgebra.IsGeneralizedCartan.isRegularIn`,
  `PaperLib.StarSubalgebra.IsGeneralizedCartan.exists_isFaithful`,
  `PaperLib.StarSubalgebra.IsGeneralizedCartan.centralizer_le`,
  `PaperLib.StarSubalgebra.isGeneralizedCartan_iff_of_unital`.
* `PaperLib.StarAlgEquiv.isGeneralizedCartan_map_iff`.
* `PaperLib.CStarConditionalExpectation.map_mem_center_of_mem_centralizer`,
  `PaperLib.CStarConditionalExpectation.isFaithful_of_subsingleton_finiteDimensional`,
  `PaperLib.StarSubalgebra.existsUnique_cstarConditionalExpectation_iff_centralizer_le`,
  `PaperLib.StarSubalgebra.nonempty_unique_cstarConditionalExpectation_iff_centralizer_le`.
* `PaperLib.StarSubalgebra.isGeneralizedCartan_iff_isRegularIn_and_hasMaxPrime`,
  `PaperLib.StarSubalgebra.hasMaxPrime_relCommutant_uniqueExp_tfae`,
  `PaperLib.StarSubalgebra.hasMaxPrime_iff_existsUnique_cstarConditionalExpectation`,
  `PaperLib.StarSubalgebra.existsUnique_cstarConditionalExpectation_iff_centralizer_eq_center`,
  `PaperLib.StarSubalgebra.IsGeneralizedCartan.existsUnique_cstarConditionalExpectation`.
* `PaperLib.CStarAlgebra.diagMatrixTwoSubalgebra_isGeneralizedCartan`,
  `PaperLib.CStarAlgebra.diagMatrixTwoSubalgebra_existsUnique_expectation`,
  `PaperLib.CStarAlgebra.blockOneScalarTwoSubalgebra_not_isGeneralizedCartan`,
  `PaperLib.CStarAlgebra.blockOneScalarTwoSubalgebra_not_unique_expectation`,
  `PaperLib.CStarAlgebra.blockOneScalarTwoSubalgebra_exists_ne_expectation`.

## References

* R. Exel, *Noncommutative Cartan subalgebras of $C^*$-algebras*, New York J. Math. **17** (2011),
  331–382.
* Y. Watatani, *Index for $C^*$-subalgebras*, Mem. Amer. Math. Soc. **83** (1990), no. 424,
  DOI `10.1090/memo/0424`.
* J. Renault, *Cartan subalgebras in $C^*$-algebras*, Irish Math. Soc. Bull. **61** (2008),
  29–63, DOI `10.33232/bims.0061.29.63`.
* A. Kumjian, *On $C^*$-diagonals*, Canad. J. Math. **38** (1986), 969–1008,
  DOI `10.4153/cjm-1986-048-0`.
* D. R. Pitts, *Structure for regular inclusions. I*, J. Operator Theory **78** (2017), 357–416,
  DOI `10.7900/jot.2016sep15.2128`.
* B. Blackadar, *Operator Algebras*, Springer, 2006, DOI `10.1007/3-540-28517-2`.
* K. R. Davidson, *$C^*$-Algebras by Example*, American Mathematical Society, 1996,
  DOI `10.1090/fim/006`.
-/

public section

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder NNReal

namespace PaperLib

open scoped _root_.PaperLib.CStarAlgebra.Inclusion

/-! ### Generalized Cartan subalgebras of unital C⋆-algebras -/

namespace StarSubalgebra

section Defs

variable {A : Type*} [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A closed unital $*$-subalgebra `B` of a unital $C^*$-algebra `A` is a *generalized Cartan
subalgebra* (in the sense of Exel) if `B` contains an approximate unit for `A`, satisfies Exel's
`Max'` property, is regular in `A`, and admits a faithful $C^*$-conditional expectation from
`A` onto `B`. -/
@[expose] def IsGeneralizedCartan (B : _root_.StarSubalgebra ℂ A) [IsClosed (B : Set A)] : Prop :=
  PaperLib.NonUnitalStarSubalgebra.ContainsApproximateUnit B.toNonUnitalStarSubalgebra ∧
    HasMaxPrime B ∧ IsRegularIn B ∧
    ∃ E : TauCeti.CStarConditionalExpectation B.subtype, E.IsFaithful

/-- Characterization of `PaperLib.StarSubalgebra.IsGeneralizedCartan`. -/
theorem isGeneralizedCartan_iff {B : _root_.StarSubalgebra ℂ A} [IsClosed (B : Set A)] :
    IsGeneralizedCartan B ↔
      PaperLib.NonUnitalStarSubalgebra.ContainsApproximateUnit B.toNonUnitalStarSubalgebra ∧
        HasMaxPrime B ∧ IsRegularIn B ∧
        ∃ E : TauCeti.CStarConditionalExpectation B.subtype, E.IsFaithful :=
  Iff.rfl

/-- A generalized Cartan subalgebra contains an approximate unit for the ambient $C^*$-algebra. -/
theorem IsGeneralizedCartan.containsApproximateUnit {B : _root_.StarSubalgebra ℂ A}
    [IsClosed (B : Set A)] (h : IsGeneralizedCartan B) :
    PaperLib.NonUnitalStarSubalgebra.ContainsApproximateUnit B.toNonUnitalStarSubalgebra :=
  h.1

/-- A generalized Cartan subalgebra satisfies Exel's `Max'` property. -/
theorem IsGeneralizedCartan.hasMaxPrime {B : _root_.StarSubalgebra ℂ A}
    [IsClosed (B : Set A)] (h : IsGeneralizedCartan B) :
    HasMaxPrime B :=
  h.2.1

/-- A generalized Cartan subalgebra is regular in the ambient $C^*$-algebra. -/
theorem IsGeneralizedCartan.isRegularIn {B : _root_.StarSubalgebra ℂ A}
    [IsClosed (B : Set A)] (h : IsGeneralizedCartan B) :
    IsRegularIn B :=
  h.2.2.1

/-- A generalized Cartan subalgebra admits a faithful $C^*$-conditional expectation. -/
theorem IsGeneralizedCartan.exists_isFaithful {B : _root_.StarSubalgebra ℂ A}
    [IsClosed (B : Set A)] (h : IsGeneralizedCartan B) :
    ∃ E : TauCeti.CStarConditionalExpectation B.subtype, E.IsFaithful :=
  h.2.2.2

/-- Every generalized Cartan subalgebra `B` of a unital $C^*$-algebra `A` contains its relative
commutant `B' ∩ A`. -/
theorem IsGeneralizedCartan.centralizer_le {B : _root_.StarSubalgebra ℂ A}
    [IsClosed (B : Set A)] (h : IsGeneralizedCartan B) :
    _root_.StarSubalgebra.centralizer ℂ (B : Set A) ≤ B :=
  centralizer_le_of_hasMaxPrime B h.hasMaxPrime

/-- Because every unital $*$-subalgebra contains the constant approximate unit `pure 1`, a closed
unital $*$-subalgebra `B` is generalized Cartan if and only if it satisfies `Max'`, is
regular, and admits a faithful $C^*$-conditional expectation. -/
theorem isGeneralizedCartan_iff_of_unital (B : _root_.StarSubalgebra ℂ A)
    [IsClosed (B : Set A)] :
    IsGeneralizedCartan B ↔
      HasMaxPrime B ∧ IsRegularIn B ∧
        ∃ E : TauCeti.CStarConditionalExpectation B.subtype, E.IsFaithful :=
  ⟨fun h ↦ ⟨h.hasMaxPrime, h.isRegularIn, h.exists_isFaithful⟩,
   fun ⟨hmax, hreg, hexp⟩ ↦
     ⟨containsApproximateUnit_toNonUnitalStarSubalgebra B, hmax, hreg, hexp⟩⟩

end Defs

end StarSubalgebra

/-! ### Automorphism and star-isomorphism invariance -/

namespace StarAlgEquiv

/-- Generalized Cartan subalgebras of arbitrary (possibly infinite-dimensional) unital
$C^*$-algebras are preserved and reflected under any unital complex $*$-algebra equivalence
`σ : A ≃⋆ₐ[ℂ] C`. -/
theorem isGeneralizedCartan_map_iff {A C : Type*}
    [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [_root_.CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (σ : A ≃⋆ₐ[ℂ] C) (B : _root_.StarSubalgebra ℂ A) [IsClosed (B : Set A)] :
    PaperLib.StarSubalgebra.IsGeneralizedCartan (B.map σ.toStarAlgHom) ↔
      PaperLib.StarSubalgebra.IsGeneralizedCartan B := by
  let eB : B ≃⋆ₐ[ℂ] B.map σ.toStarAlgHom :=
    { toFun := fun b ↦ ⟨σ (b : A), _root_.StarSubalgebra.mem_map.mpr ⟨b, b.2, rfl⟩⟩
      invFun := fun b' ↦ ⟨σ.symm (b' : C), by
        obtain ⟨b, hb, hbe⟩ := _root_.StarSubalgebra.mem_map.mp b'.2
        rw [← hbe]
        change σ.symm (σ b) ∈ B
        simpa [σ.symm_apply_apply] using hb⟩
      left_inv := fun b ↦ Subtype.ext (σ.symm_apply_apply (b : A))
      right_inv := fun b' ↦ Subtype.ext (σ.apply_symm_apply (b' : C))
      map_mul' := fun x y ↦ Subtype.ext (map_mul σ (x : A) (y : A))
      map_add' := fun x y ↦ Subtype.ext (map_add σ (x : A) (y : A))
      map_smul' := fun r x ↦ Subtype.ext (map_smul σ r (x : A))
      map_star' := fun x ↦ Subtype.ext (map_star σ (x : A)) }
  have hexp :
      (∃ E' : TauCeti.CStarConditionalExpectation (B.map σ.toStarAlgHom).subtype, E'.IsFaithful) ↔
        ∃ E : TauCeti.CStarConditionalExpectation B.subtype, E.IsFaithful := by
    refine ⟨fun ⟨E', hE'⟩ ↦ ?_, fun ⟨E, hE⟩ ↦ ?_⟩
    · refine ⟨PaperLib.CStarConditionalExpectation.congr E' σ.symm eB.symm (fun _ ↦ rfl), ?_⟩
      exact (PaperLib.CStarConditionalExpectation.isFaithful_congr_iff
        E' σ.symm eB.symm (fun _ ↦ rfl)).mpr hE'
    · refine ⟨PaperLib.CStarConditionalExpectation.congr E σ eB (fun _ ↦ rfl), ?_⟩
      exact (PaperLib.CStarConditionalExpectation.isFaithful_congr_iff
        E σ eB (fun _ ↦ rfl)).mpr hE
  have hmap_nu : (B.map σ.toStarAlgHom).toNonUnitalStarSubalgebra =
      B.toNonUnitalStarSubalgebra.map σ.toNonUnitalStarAlgHom := by
    ext c
    simp [_root_.StarSubalgebra.mem_map, _root_.NonUnitalStarSubalgebra.mem_map]
  have happ :
      PaperLib.NonUnitalStarSubalgebra.ContainsApproximateUnit
          (B.map σ.toStarAlgHom).toNonUnitalStarSubalgebra ↔
        PaperLib.NonUnitalStarSubalgebra.ContainsApproximateUnit B.toNonUnitalStarSubalgebra := by
    rw [hmap_nu]
    exact containsApproximateUnit_map_iff σ B.toNonUnitalStarSubalgebra
  rw [PaperLib.StarSubalgebra.isGeneralizedCartan_iff,
    PaperLib.StarSubalgebra.isGeneralizedCartan_iff]
  exact and_congr happ (and_congr (hasMaxPrime_map_iff σ B)
    (and_congr (isRegularIn_map_iff σ B) hexp))

end StarAlgEquiv

/-! ### Unique conditional expectations and relative commutants in finite dimension -/

namespace CStarConditionalExpectation

/-- Every $C^*$-conditional expectation onto `B` maps elements of the relative commutant `B' ∩ A`
into the center `PaperLib.StarSubalgebra.center ℂ B`. -/
theorem map_mem_center_of_mem_centralizer {A : Type*}
    [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : _root_.StarSubalgebra ℂ A} [IsClosed (B : Set A)]
    (E : TauCeti.CStarConditionalExpectation B.subtype) {x : A}
    (hx : x ∈ _root_.StarSubalgebra.centralizer ℂ (B : Set A)) :
    E x ∈ PaperLib.StarSubalgebra.center ℂ B := by
  rw [PaperLib.StarSubalgebra.mem_center_iff]
  intro b
  rw [_root_.StarSubalgebra.mem_centralizer_iff] at hx
  have hcomm : (b : A) * x = x * (b : A) := (hx b.1 b.2).1
  calc b * E x = E (B.subtype b * x) := (E.map_mul_left b x).symm
    _ = E (x * B.subtype b) := congrArg E hcomm
    _ = E x * b := E.map_mul_right x b

/-- If `A` is finite-dimensional and `B ⊆ A` admits at most one $C^*$-conditional expectation,
then every $C^*$-conditional expectation from `A` onto `B` is faithful. -/
theorem isFaithful_of_subsingleton_finiteDimensional {A : Type*}
    [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    {B : _root_.StarSubalgebra ℂ A}
    (hsub : Subsingleton (TauCeti.CStarConditionalExpectation B.subtype))
    (E : TauCeti.CStarConditionalExpectation B.subtype) :
    E.IsFaithful := by
  obtain ⟨F, hF⟩ := exists_isFaithful_of_finiteDimensional B
  exact @Subsingleton.elim _ hsub F E ▸ hF

end CStarConditionalExpectation

namespace StarSubalgebra

private lemma exists_selfAdjoint_mem_centralizer_notMem {A : Type*} [_root_.CStarAlgebra A]
    {B : _root_.StarSubalgebra ℂ A}
    (hnot : ¬ _root_.StarSubalgebra.centralizer ℂ (B : Set A) ≤ B) :
    ∃ w : A, w ∈ _root_.StarSubalgebra.centralizer ℂ (B : Set A) ∧ w ∉ B ∧ IsSelfAdjoint w := by
  have hex : ∃ x : A, x ∈ _root_.StarSubalgebra.centralizer ℂ (B : Set A) ∧ x ∉ B := by
    by_contra hall
    push Not at hall
    exact hnot hall
  obtain ⟨x, hxC, hxB⟩ := hex
  let w₁ : A := (2⁻¹ : ℂ) • (x + star x)
  let w₂ : A := (-(2⁻¹ : ℂ) * Complex.I) • (x - star x)
  have hw₁_C : w₁ ∈ _root_.StarSubalgebra.centralizer ℂ (B : Set A) :=
    SMulMemClass.smul_mem _ (add_mem hxC (star_mem hxC))
  have hw₂_C : w₂ ∈ _root_.StarSubalgebra.centralizer ℂ (B : Set A) :=
    SMulMemClass.smul_mem _ (sub_mem hxC (star_mem hxC))
  have hw₁_sa : IsSelfAdjoint w₁ := by
    change star w₁ = w₁
    simp [w₁, star_smul, star_add, add_comm]
  have hw₂_sa : IsSelfAdjoint w₂ := by
    change star w₂ = w₂
    have hc : star (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) * Complex.I := by
      simp only [star_mul, star_neg, star_inv₀, RCLike.star_def, Complex.conj_I,
        map_ofNat]
      ring
    rw [star_smul, hc, star_sub, star_star, ← neg_sub x (star x), smul_neg, ← neg_smul, ← neg_mul]
  by_cases hw₁_B : w₁ ∈ B
  · refine ⟨w₂, hw₂_C, fun hw₂_B ↦ hxB ?_, hw₂_sa⟩
    have hdecomp : x = w₁ + Complex.I • w₂ := by
      simp only [w₁, w₂, smul_smul]
      have hI : Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) := by
        calc Complex.I * (-(2⁻¹ : ℂ) * Complex.I)
            = -(2⁻¹ : ℂ) * (Complex.I * Complex.I) := by ring
          _ = (2⁻¹ : ℂ) := by rw [Complex.I_mul_I]; ring
      rw [hI, ← smul_add, add_add_sub_cancel, ← two_smul ℂ x, smul_smul]
      norm_num
    rw [hdecomp]
    exact add_mem hw₁_B (SMulMemClass.smul_mem _ hw₂_B)
  · exact ⟨w₁, hw₁_C, hw₁_B, hw₁_sa⟩

private lemma half_smul_one_le_one_add {A : Type*}
    [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {u : A} (hu_sa : IsSelfAdjoint u) (hu_norm : ‖u‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) • (1 : A) ≤ 1 + u := by
  obtain (_ | _) := subsingleton_or_nontrivial A
  · exact (Subsingleton.elim _ _).le
  · have hneg : (-(1 / 2 : ℝ)) • (1 : A) ≤ u := by
      rw [← Algebra.algebraMap_eq_smul_one, algebraMap_le_iff_le_spectrum hu_sa]
      intro x hx
      have hx_norm : |x| ≤ 1 / 2 := (spectrum.norm_le_norm_of_mem hx).trans hu_norm
      exact neg_le_of_abs_le hx_norm
    have hadd := add_le_add_right hneg (1 : A)
    have hlhs : (1 : A) + (-(1 / 2 : ℝ)) • (1 : A) = (1 / 2 : ℝ) • (1 : A) := by
      nth_rw 1 [← one_smul ℝ (1 : A)]
      rw [← add_smul]
      norm_num
    rwa [hlhs] at hadd

private lemma quarter_smul_one_le_sq_of_half_le {A : Type*}
    [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {c : A} (hc_le : (1 / 2 : ℝ) • (1 : A) ≤ c) :
    (1 / 4 : ℝ) • (1 : A) ≤ c * c := by
  let d : A := c - (1 / 2 : ℝ) • (1 : A)
  have hd_nonneg : 0 ≤ d := sub_nonneg.mpr hc_le
  have hd_sa : IsSelfAdjoint d := hd_nonneg.isSelfAdjoint
  have hdd_nonneg : 0 ≤ d * d := by
    simpa [hd_sa.star_eq] using star_mul_self_nonneg d
  have hsum_nonneg : 0 ≤ d * d + d := add_nonneg hdd_nonneg hd_nonneg
  have hexp : c * c = (d * d + d) + (1 / 4 : ℝ) • (1 : A) := by
    have hc_eq : c = d + (1 / 2 : ℝ) • (1 : A) := (sub_add_cancel c _).symm
    rw [hc_eq]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add]
    rw [smul_smul, add_assoc (d * d), ← add_assoc ((1 / 2 : ℝ) • d), ← add_smul, ← add_assoc]
    norm_num
  rw [hexp]
  exact le_add_of_nonneg_left hsum_nonneg

private lemma isStrictlyPositive_quarter_one {B : Type*}
    [_root_.CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] :
    IsStrictlyPositive ((1 / 4 : ℝ) • (1 : B)) := by
  rw [IsStrictlyPositive.iff_of_unital]
  refine ⟨smul_nonneg (by positivity) zero_le_one, ?_⟩
  refine ⟨⟨(1 / 4 : ℝ) • (1 : B), (4 : ℝ) • (1 : B), ?_, ?_⟩, rfl⟩
  · simp only [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
    norm_num
  · simp only [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
    norm_num

private lemma conj_one_add_smul_sub {A : Type*} [Ring A] [Algebra ℂ A]
    (α : ℂ) (w y : A) :
    (1 + α • w) * y * (1 + α • w) - (1 + (-α) • w) * y * (1 + (-α) • w) =
      (2 * α) • (w * y + y * w) := by
  have hexp (β : ℂ) :
      (1 + β • w) * y * (1 + β • w) =
        y + β • (w * y + y * w) + (β * β) • (w * y * w) := by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_smul]
    abel
  rw [hexp α, hexp (-α), neg_mul_neg]
  have hsub :
      (y + α • (w * y + y * w) + (α * α) • (w * y * w)) -
          (y + (-α) • (w * y + y * w) + (α * α) • (w * y * w)) =
        (α - -α) • (w * y + y * w) := by
    rw [sub_smul]
    abel
  rw [hsub]
  congr 1
  ring

private lemma map_conj_eq_mul_of_unique_expectation {A : Type*}
    [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    {B : _root_.StarSubalgebra ℂ A} (E : TauCeti.CStarConditionalExpectation B.subtype)
    [Subsingleton (TauCeti.CStarConditionalExpectation B.subtype)]
    {w₀ : A} (hw₀_sa : IsSelfAdjoint w₀)
    (hw₀_cent : w₀ ∈ _root_.StarSubalgebra.centralizer ℂ (B : Set A))
    {s : ℝ} (hs_norm : ‖s • w₀‖ ≤ 1 / 2) (y : A) :
    E ((1 + (s : ℂ) • w₀) * y * (1 + (s : ℂ) • w₀)) =
      E ((1 + (s : ℂ) • w₀) * (1 + (s : ℂ) • w₀)) * E y := by
  have _ : FiniteDimensional ℂ B :=
    FiniteDimensional.of_injective B.subtype.toLinearMap Subtype.val_injective
  let c : A := 1 + (s : ℂ) • w₀
  have hc_real : c = 1 + s • w₀ := by
    simp [c, Complex.coe_smul]
  have hc_sa : IsSelfAdjoint c := by
    rw [hc_real]
    exact (IsSelfAdjoint.one A).add ((IsSelfAdjoint.all s).smul hw₀_sa)
  have hc_cent : c ∈ _root_.StarSubalgebra.centralizer ℂ (B : Set A) :=
    add_mem (one_mem _) (SMulMemClass.smul_mem (s : ℂ) hw₀_cent)
  have hc_half : (1 / 2 : ℝ) • (1 : A) ≤ c := by
    rw [hc_real]
    exact half_smul_one_le_one_add ((IsSelfAdjoint.all s).smul hw₀_sa) hs_norm
  have hcc_quarter : (1 / 4 : ℝ) • (1 : A) ≤ c * c :=
    quarter_smul_one_le_sq_of_half_le hc_half
  let q : B := E (c * c)
  have hq_ge : (1 / 4 : ℝ) • (1 : B) ≤ q := by
    have hmono := OrderHomClass.mono E hcc_quarter
    have hlhs : E ((1 / 4 : ℝ) • (1 : A)) = (1 / 4 : ℝ) • (1 : B) := by
      rw [← Complex.coe_smul, map_smul, map_one, Complex.coe_smul]
    rwa [hlhs] at hmono
  have hq_sp : IsStrictlyPositive q :=
    IsStrictlyPositive.of_le isStrictlyPositive_quarter_one hq_ge
  have hq_cent : q ∈ center ℂ B :=
    PaperLib.CStarConditionalExpectation.map_mem_center_of_mem_centralizer E
      (mul_mem hc_cent hc_cent)
  let z : B := CFC.rpow q (-(1 / 2) : ℝ)
  have hz_cent : z ∈ center ℂ B := by
    change q ^ (-(1 / 2) : ℝ) ∈ center ℂ B
    rw [CFC.rpow_def]
    exact cfc_nnreal_mem (𝕜 := ℂ) (fun x : ℝ≥0 ↦ x ^ (-(1 / 2) : ℝ)) hq_cent
  have hz_sa : IsSelfAdjoint z := CFC.rpow_nonneg.isSelfAdjoint
  have hz_sq : z * z = q ^ (-1 : ℝ) := by
    change q ^ (-(1 / 2) : ℝ) * q ^ (-(1 / 2) : ℝ) = q ^ (-1 : ℝ)
    rw [← CFC.rpow_add hq_sp.isUnit]
    norm_num
  have hqz : q * (z * z) = 1 := by
    rw [hz_sq]
    nth_rw 1 [← CFC.rpow_one q hq_sp.nonneg]
    exact CFC.rpow_mul_rpow_neg 1 hq_sp
  have hzq : (z * z) * q = 1 := by
    rw [hz_sq]
    nth_rw 2 [← CFC.rpow_one q hq_sp.nonneg]
    exact CFC.rpow_neg_mul_rpow 1 hq_sp
  have hcz_comm : (z : A) * c = c * (z : A) := by
    have hc_mem := hc_cent
    rw [_root_.StarSubalgebra.mem_centralizer_iff] at hc_mem
    exact (hc_mem (z : A) z.2).1
  have hzA_cent : (z : A) ∈ _root_.StarSubalgebra.centralizer ℂ (B : Set A) := by
    have hmem : (z : A) ∈ (center ℂ B).map B.subtype :=
      _root_.StarSubalgebra.mem_map.mpr ⟨z, hz_cent, rfl⟩
    rw [map_center_subtype] at hmem
    exact hmem.2
  let u : A := c * (z : A)
  have hu_cent : u ∈ _root_.StarSubalgebra.centralizer ℂ (B : Set A) := mul_mem hc_cent hzA_cent
  have hu_comm (b : B) : (b : A) * u = u * (b : A) := by
    have hu_mem := hu_cent
    rw [_root_.StarSubalgebra.mem_centralizer_iff] at hu_mem
    exact (hu_mem b.1 b.2).1
  have hu_sa : IsSelfAdjoint u := by
    change star (c * (z : A)) = c * (z : A)
    have hzA_sa : star (z : A) = (z : A) := by
      rw [← StarMemClass.coe_star, hz_sa.star_eq]
    rw [star_mul, hzA_sa, hc_sa.star_eq, hcz_comm]
  have hEu (x : A) : E (u * x * u) = (z * z) * E (c * x * c) := by
    have huxu : u * x * u = B.subtype z * (c * x * c) * B.subtype z := by
      calc (c * (z : A)) * x * (c * (z : A))
          = ((z : A) * c) * x * (c * (z : A)) := by rw [hcz_comm]
        _ = (z : A) * (c * x * c) * (z : A) := by simp only [mul_assoc]
    rw [huxu, E.map_mul_right, E.map_mul_left]
    have hz_comm := (mem_center_iff.mp hz_cent) (E (c * x * c))
    rw [mul_assoc, hz_comm, ← mul_assoc]
  let φ : A →ₚ[ℂ] B :=
    PositiveLinearMap.mk₀
      { toFun := fun x ↦ E (u * x * u)
        map_add' := fun x₁ x₂ ↦ by simp [mul_add, add_mul, map_add]
        map_smul' := fun r x ↦ by
          change E (u * (r • x) * u) = r • E (u * x * u)
          rw [mul_smul_comm, smul_mul_assoc, map_smul] }
      fun x hx ↦ by
        change 0 ≤ E (u * x * u)
        refine map_nonneg E ?_
        simpa [hu_sa.star_eq] using star_left_conjugate_nonneg hx u
  let Ec : TauCeti.CStarConditionalExpectation B.subtype :=
    { toPositiveLinearMap := φ
      map_one' := by
        change E (u * 1 * u) = 1
        rw [hEu 1, mul_one]
        exact hzq
      map_mul_left' := fun b x ↦ by
        change E (u * ((b : A) * x) * u) = b * E (u * x * u)
        have hassoc : u * ((b : A) * x) * u = B.subtype b * (u * x * u) := by
          calc u * ((b : A) * x) * u = (u * (b : A)) * x * u := by simp only [mul_assoc]
            _ = ((b : A) * u) * x * u := by rw [hu_comm b]
            _ = (b : A) * (u * x * u) := by simp only [mul_assoc]
        rw [hassoc, E.map_mul_left]
      map_mul_right' := fun x b ↦ by
        change E (u * (x * (b : A)) * u) = E (u * x * u) * b
        have hassoc : u * (x * (b : A)) * u = (u * x * u) * B.subtype b := by
          calc u * (x * (b : A)) * u = u * x * ((b : A) * u) := by simp only [mul_assoc]
            _ = u * x * (u * (b : A)) := by rw [hu_comm b]
            _ = (u * x * u) * (b : A) := by simp only [mul_assoc]
        rw [hassoc, E.map_mul_right] }
  have hEc_eq : Ec y = E y := DFunLike.congr_fun (Subsingleton.elim Ec E) y
  have hEy : (z * z) * E (c * y * c) = E y := by
    rw [← hEu y]
    exact hEc_eq
  calc E (c * y * c)
      = 1 * E (c * y * c) := (one_mul _).symm
    _ = (q * (z * z)) * E (c * y * c) := by rw [hqz]
    _ = q * ((z * z) * E (c * y * c)) := mul_assoc _ _ _
    _ = q * E y := by rw [hEy]

/-- **Uniqueness of $C^*$-conditional expectations in finite dimension**: for a unital
$*$-subalgebra `B` of a finite-dimensional unital $C^*$-algebra `A`, there exists a unique
$C^*$-conditional expectation from `A` onto `B` if and only if `B' ∩ A ≤ B`. -/
theorem existsUnique_cstarConditionalExpectation_iff_centralizer_le {A : Type*}
    [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    (B : _root_.StarSubalgebra ℂ A) :
    (∃! _ : TauCeti.CStarConditionalExpectation B.subtype, True) ↔
      _root_.StarSubalgebra.centralizer ℂ (B : Set A) ≤ B := by
  refine ⟨fun huniq ↦ ?_, fun hle ↦ ?_⟩
  · obtain ⟨E, -, hE_uniq⟩ := huniq
    have hsub : Subsingleton (TauCeti.CStarConditionalExpectation B.subtype) :=
      ⟨fun F₁ F₂ ↦ (hE_uniq F₁ trivial).trans (hE_uniq F₂ trivial).symm⟩
    have hE_faith : E.IsFaithful :=
      PaperLib.CStarConditionalExpectation.isFaithful_of_subsingleton_finiteDimensional hsub E
    by_contra hnot
    obtain ⟨w, hwC, hwB, hw_sa⟩ := exists_selfAdjoint_mem_centralizer_notMem hnot
    let w₀ : A := w - B.subtype (E w)
    have hw₀_sa : IsSelfAdjoint w₀ := by
      change star (w - B.subtype (E w)) = w - B.subtype (E w)
      rw [star_sub, ← map_star B.subtype, ← map_star E, hw_sa.star_eq]
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hwB (by
      have heq : w = B.subtype (E w) := sub_eq_zero.mp h0
      rw [heq]
      exact (E w).2)
    have hw₀_E : E w₀ = 0 := E.map_sub_inclusion w
    have hw₀_cent : w₀ ∈ _root_.StarSubalgebra.centralizer ℂ (B : Set A) := by
      have hEw_cent : B.subtype (E w) ∈ _root_.StarSubalgebra.centralizer ℂ (B : Set A) := by
        have hmem : B.subtype (E w) ∈ (center ℂ B).map B.subtype :=
          _root_.StarSubalgebra.mem_map.mpr
            ⟨E w, PaperLib.CStarConditionalExpectation.map_mem_center_of_mem_centralizer E hwC,
              rfl⟩
        rw [map_center_subtype] at hmem
        exact hmem.2
      exact sub_mem hwC hEw_cent
    let t : ℝ := (2 * (‖w₀‖ + 1))⁻¹
    have ht_pos : 0 < t := by positivity
    have ht_norm : ‖t • w₀‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      dsimp only [t]
      have hden : (0 : ℝ) < 2 * (‖w₀‖ + 1) := by positivity
      rw [inv_mul_le_iff₀ hden]
      linarith [norm_nonneg w₀]
    have hnt_norm : ‖(-t) • w₀‖ ≤ 1 / 2 := by
      rwa [neg_smul, norm_neg]
    have hpos_eq : E ((1 + (t : ℂ) • w₀) * w₀ * (1 + (t : ℂ) • w₀)) = 0 := by
      rw [map_conj_eq_mul_of_unique_expectation E hw₀_sa hw₀_cent ht_norm w₀, hw₀_E, mul_zero]
    have hneg_eq : E ((1 + (-(t : ℂ)) • w₀) * w₀ * (1 + (-(t : ℂ)) • w₀)) = 0 := by
      have hcast : (-(t : ℂ)) = ((-t : ℝ) : ℂ) := (Complex.ofReal_neg t).symm
      rw [hcast, map_conj_eq_mul_of_unique_expectation E hw₀_sa hw₀_cent hnt_norm w₀, hw₀_E,
        mul_zero]
    have hdiff := congrArg E (conj_one_add_smul_sub (t : ℂ) w₀ w₀)
    rw [map_sub, hpos_eq, hneg_eq, sub_self, map_smul, map_add, ← two_smul ℂ (E (w₀ * w₀)),
      smul_smul] at hdiff
    have hcoef_ne : (2 * (t : ℂ) * 2 : ℂ) ≠ 0 := by
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      exact mul_ne_zero (mul_ne_zero two_ne_zero ht_ne) two_ne_zero
    have hEw₀_sq : E (star w₀ * w₀) = 0 := by
      rw [hw₀_sa.star_eq]
      exact (smul_eq_zero.mp hdiff.symm).resolve_left hcoef_ne
    exact hw₀_ne
      (PaperLib.CStarConditionalExpectation.IsFaithful.eq_zero_of_map_star_mul_self hE_faith
        hEw₀_sq)
  · obtain ⟨E, hE⟩ :=
      PaperLib.CStarConditionalExpectation.exists_isFaithful_of_finiteDimensional B
    obtain ⟨κ, _, u, hu⟩ :=
      PaperLib.CStarConditionalExpectation.exists_isRightQuasiBasis_of_isFaithful E hE
    refine ⟨E, trivial, fun F _ ↦ ?_⟩
    refine PaperLib.CStarConditionalExpectation.eq_of_isRightQuasiBasis_of_centralizer_le
      E F hu ?_
    intro z hz
    have hz_cent : z ∈ _root_.StarSubalgebra.centralizer ℂ (B : Set A) := by
      rw [_root_.StarSubalgebra.mem_centralizer_iff]
      intro g hg
      exact ⟨hz ⟨g, hg⟩, hz ⟨star g, star_mem hg⟩⟩
    exact ⟨⟨z, hle hz_cent⟩, rfl⟩

/-- Equivalence between `Nonempty (Unique ...)` for $C^*$-conditional expectations onto `B` and
the relative-commutant inclusion `B' ∩ A ≤ B` in finite dimension. -/
theorem nonempty_unique_cstarConditionalExpectation_iff_centralizer_le {A : Type*}
    [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    (B : _root_.StarSubalgebra ℂ A) :
    Nonempty (Unique (TauCeti.CStarConditionalExpectation B.subtype)) ↔
      _root_.StarSubalgebra.centralizer ℂ (B : Set A) ≤ B := by
  rw [← existsUnique_cstarConditionalExpectation_iff_centralizer_le B]
  exact ⟨fun ⟨u⟩ ↦ ⟨u.toInhabited.default, trivial, fun E _ ↦ u.uniq E⟩,
    fun ⟨E, _, hE⟩ ↦ ⟨{ default := E, uniq := fun F ↦ hE F trivial }⟩⟩

/-! ### Finite-dimensional structural characterizations -/

/-- In a finite-dimensional unital $C^*$-algebra `A`, a unital $*$-subalgebra `B` is a generalized
Cartan subalgebra if and only if `B` is regular in `A` and satisfies Exel's `Max'`
property. -/
theorem isGeneralizedCartan_iff_isRegularIn_and_hasMaxPrime {A : Type*}
    [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    (B : _root_.StarSubalgebra ℂ A) :
    IsGeneralizedCartan B ↔ IsRegularIn B ∧ HasMaxPrime B :=
  ⟨fun h ↦ ⟨h.isRegularIn, h.hasMaxPrime⟩, fun ⟨hreg, hmax⟩ ↦
    ⟨containsApproximateUnit_toNonUnitalStarSubalgebra B, hmax, hreg,
      PaperLib.CStarConditionalExpectation.exists_isFaithful_of_finiteDimensional B⟩⟩

/-- Unconditional equivalence of `Max'`, relative-commutant inclusion `B' ∩ A ≤ B`,
relative-commutant equality `B' ∩ A = Z(B)`, and uniqueness of the $C^*$-conditional expectation
for any unital $*$-subalgebra `B` of a finite-dimensional unital $C^*$-algebra `A`. -/
theorem hasMaxPrime_relCommutant_uniqueExp_tfae {A : Type*}
    [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    (B : _root_.StarSubalgebra ℂ A) :
    [HasMaxPrime B,
     _root_.StarSubalgebra.centralizer ℂ (B : Set A) ≤ B,
     _root_.StarSubalgebra.centralizer ℂ (B : Set A) = (center ℂ B).map B.subtype,
     ∃! _ : TauCeti.CStarConditionalExpectation B.subtype, True].TFAE := by
  tfae_have 1 ↔ 2 := hasMaxPrime_iff_centralizer_le B
  tfae_have 2 ↔ 3 := centralizer_le_iff_eq_center B
  tfae_have 4 ↔ 2 := existsUnique_cstarConditionalExpectation_iff_centralizer_le B
  tfae_finish

/-- In finite dimension, a unital $*$-subalgebra `B` satisfies `Max'` if and only if there
exists a unique $C^*$-conditional expectation from `A` onto `B`. -/
theorem hasMaxPrime_iff_existsUnique_cstarConditionalExpectation {A : Type*}
    [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    (B : _root_.StarSubalgebra ℂ A) :
    HasMaxPrime B ↔ ∃! _ : TauCeti.CStarConditionalExpectation B.subtype, True :=
  (hasMaxPrime_iff_centralizer_le B).trans
    (existsUnique_cstarConditionalExpectation_iff_centralizer_le B).symm

/-- In finite dimension, `B` admits a unique $C^*$-conditional expectation if and only if
`B' ∩ A = Z(B)`. -/
theorem existsUnique_cstarConditionalExpectation_iff_centralizer_eq_center {A : Type*}
    [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    (B : _root_.StarSubalgebra ℂ A) :
    (∃! _ : TauCeti.CStarConditionalExpectation B.subtype, True) ↔
      _root_.StarSubalgebra.centralizer ℂ (B : Set A) = (center ℂ B).map B.subtype :=
  (existsUnique_cstarConditionalExpectation_iff_centralizer_le B).trans
    (centralizer_le_iff_eq_center B)

/-- Every generalized Cartan subalgebra of a finite-dimensional unital $C^*$-algebra admits a
unique $C^*$-conditional expectation. -/
theorem IsGeneralizedCartan.existsUnique_cstarConditionalExpectation {A : Type*}
    [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    {B : _root_.StarSubalgebra ℂ A} (h : IsGeneralizedCartan B) :
    ∃! _ : TauCeti.CStarConditionalExpectation B.subtype, True :=
  (hasMaxPrime_iff_existsUnique_cstarConditionalExpectation B).mp h.hasMaxPrime

end StarSubalgebra

/-! ### Concrete positive and negative witnesses -/

namespace CStarAlgebra

/-- The diagonal subalgebra `diagMatrixTwoSubalgebra ⊆ M₂(ℂ)` is a generalized Cartan
subalgebra. -/
theorem diagMatrixTwoSubalgebra_isGeneralizedCartan :
    PaperLib.StarSubalgebra.IsGeneralizedCartan diagMatrixTwoSubalgebra :=
  (PaperLib.StarSubalgebra.isGeneralizedCartan_iff_isRegularIn_and_hasMaxPrime
    diagMatrixTwoSubalgebra).mpr
    ⟨diagMatrixTwoSubalgebra_isRegularIn, diagMatrixTwoSubalgebra_hasMaxPrime⟩

/-- There exists a unique $C^*$-conditional expectation from `M₂(ℂ)` onto
`diagMatrixTwoSubalgebra`. -/
theorem diagMatrixTwoSubalgebra_existsUnique_expectation :
    ∃! _ : TauCeti.CStarConditionalExpectation diagMatrixTwoSubalgebra.subtype, True :=
  diagMatrixTwoSubalgebra_isGeneralizedCartan.existsUnique_cstarConditionalExpectation

/-- The block subalgebra `M₁(ℂ) ⊕ (ℂ · I₂) ⊆ M₃(ℂ)` (`blockOneScalarTwoSubalgebra`) is not a
generalized Cartan subalgebra. -/
theorem blockOneScalarTwoSubalgebra_not_isGeneralizedCartan :
    ¬ PaperLib.StarSubalgebra.IsGeneralizedCartan blockOneScalarTwoSubalgebra :=
  fun h ↦ blockOneScalarTwoSubalgebra_not_isRegularIn h.isRegularIn

/-- The block subalgebra `M₁(ℂ) ⊕ (ℂ · I₂) ⊆ M₃(ℂ)` (`blockOneScalarTwoSubalgebra`) does not
admit a unique $C^*$-conditional expectation. -/
theorem blockOneScalarTwoSubalgebra_not_unique_expectation :
    ¬ ∃! _ : TauCeti.CStarConditionalExpectation blockOneScalarTwoSubalgebra.subtype, True := by
  rw [← PaperLib.StarSubalgebra.hasMaxPrime_iff_existsUnique_cstarConditionalExpectation
    blockOneScalarTwoSubalgebra]
  exact blockOneScalarTwoSubalgebra_not_hasMaxPrime

/-- Because `M₃(ℂ)` is finite-dimensional while `blockOneScalarTwoSubalgebra` fails `Max'`,
there exist at least two distinct $C^*$-conditional expectations onto
`blockOneScalarTwoSubalgebra` (at least one of which is faithful). -/
theorem blockOneScalarTwoSubalgebra_exists_ne_expectation :
    ∃ E₁ E₂ : TauCeti.CStarConditionalExpectation blockOneScalarTwoSubalgebra.subtype,
      E₁.IsFaithful ∧ E₁ ≠ E₂ := by
  obtain ⟨E₁, hE₁⟩ :=
    PaperLib.CStarConditionalExpectation.exists_isFaithful_of_finiteDimensional
      blockOneScalarTwoSubalgebra
  by_contra hall
  push Not at hall
  exact blockOneScalarTwoSubalgebra_not_unique_expectation
    ⟨E₁, trivial, fun E₂ _ ↦ (hall E₁ E₂ hE₁).symm⟩

end CStarAlgebra

end PaperLib

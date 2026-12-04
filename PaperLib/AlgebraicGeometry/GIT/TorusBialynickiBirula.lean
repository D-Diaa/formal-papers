module

public import PaperLib.AlgebraicGeometry.FlagVariety.MomentGraph
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Localization.Basic

/-!
# Torus Actions, Fixed-Point Subschemes, Białynicki-Birula Decompositions, and GKM Localization

This module develops algebraic torus and multiplicative-group actions via graded commutative
algebras, closed torus fixed-point subschemes `X^T`, scheme-theoretic Białynicki-Birula `+`/`-`
attractor and repeller decompositions with canonical limit retractions, projective Białynicki-Birula
cell stratifications and Poincaré polynomial identities, and moment-graph Goresky–Kottwitz–
MacPherson (GKM) equivariant localization and Atiyah–Bott–Berline–Vergne (ABBV) residue formulas.

## Main definitions

- `PaperLib.AlgebraicGeometry.torusFixedIdeal`, `PaperLib.AlgebraicGeometry.gradedZeroSubalgebra`,
  `PaperLib.AlgebraicGeometry.gradedZeroToFixedQuotient`,
  `PaperLib.AlgebraicGeometry.torusFixedSubscheme`,
  `PaperLib.AlgebraicGeometry.torusFixedSubschemeι`: closed torus fixed-point subscheme `X^T` and
  its degree-zero invariant algebra map.
- `PaperLib.AlgebraicGeometry.bbPlusIdeal`, `PaperLib.AlgebraicGeometry.bbMinusIdeal`,
  `PaperLib.AlgebraicGeometry.bbPlusProjAlgHom`, `PaperLib.AlgebraicGeometry.bbMinusProjAlgHom`,
  `PaperLib.AlgebraicGeometry.bbPlusRetractAlgHom`,
  `PaperLib.AlgebraicGeometry.bbMinusRetractAlgHom`,
  `PaperLib.AlgebraicGeometry.bbPlusSubscheme`, `PaperLib.AlgebraicGeometry.bbMinusSubscheme`,
  `PaperLib.AlgebraicGeometry.bbPlusRetraction`, `PaperLib.AlgebraicGeometry.bbMinusRetraction`:
  affine Białynicki-Birula `+`/`-` attracting and repelling subschemes and limit retractions.
- `PaperLib.AlgebraicGeometry.bbPlusIndexSet`, `PaperLib.AlgebraicGeometry.bbMinusIndexSet`,
  `PaperLib.AlgebraicGeometry.bbPlusDimEquiv`, `PaperLib.AlgebraicGeometry.bbPlusCellCarrier`,
  `PaperLib.AlgebraicGeometry.bbPlusCellEquiv`: projective Białynicki-Birula cell index sets and
  affine coordinate parametrizations.
- `PaperLib.AlgebraicGeometry.MomentGraph.gkmAxialSubmonoid`,
  `PaperLib.AlgebraicGeometry.MomentGraph.gkmEulerClass`,
  `PaperLib.AlgebraicGeometry.MomentGraph.gkmOutgoingEulerClass`,
  `PaperLib.AlgebraicGeometry.MomentGraph.gkmTotalEulerClass`,
  `PaperLib.AlgebraicGeometry.MomentGraph.gkmABBVResidue`,
  `PaperLib.AlgebraicGeometry.MomentGraph.gkmOutgoingABBVResidue`,
  `PaperLib.AlgebraicGeometry.MomentGraph.orientedLineMomentGraph`: moment-graph equivariant Euler
  classes, ABBV residue functionals, and the oriented `ℙ¹` moment graph.

## Main results

- `PaperLib.AlgebraicGeometry.sub_proj_zero_mem_torusFixedIdeal`,
  `PaperLib.AlgebraicGeometry.gradedZeroToFixedQuotient_surjective`: surjectivity of the
  degree-zero algebra map `𝒜 0 →ₐ[R] A ⧸ torusFixedIdeal 𝒜`.
- `PaperLib.AlgebraicGeometry.bbPlusIdeal_sup_bbMinusIdeal`,
  `PaperLib.AlgebraicGeometry.mem_bbPlusIdeal_iff_mem_torusFixedIdeal_of_mem_zero`,
  `PaperLib.AlgebraicGeometry.mem_bbMinusIdeal_iff_mem_torusFixedIdeal_of_mem_zero`,
  `PaperLib.AlgebraicGeometry.fixedToBBPlusι_comp_bbPlusRetraction`,
  `PaperLib.AlgebraicGeometry.fixedToBBMinusι_comp_bbMinusRetraction`: attractor–repeller
  intersection and scheme-theoretic Białynicki-Birula retraction identities.
- `PaperLib.AlgebraicGeometry.card_bbPlusIndexSet_add_card_bbMinusIndexSet`,
  `PaperLib.AlgebraicGeometry.sum_pow_card_bbPlusIndexSet`,
  `PaperLib.AlgebraicGeometry.sum_pow_card_bbMinusIndexSet`: projective Białynicki-Birula
  dimension duality and Poincaré polynomial identities.
- `PaperLib.AlgebraicGeometry.MomentGraph.isGKMCompatible_gkmEulerClass_single`,
  `PaperLib.AlgebraicGeometry.MomentGraph.isGKMCompatible_gkmTotalEulerClass_smul`,
  `PaperLib.AlgebraicGeometry.MomentGraph.gkmABBVResidue_single_eulerClass`,
  `PaperLib.AlgebraicGeometry.MomentGraph.gkmOutgoingABBVResidue_orientedLine_const_one`,
  `PaperLib.AlgebraicGeometry.MomentGraph.gkmOutgoingABBVResidue_orientedLine_hyperplane`:
  GKM Thom-class compatibility, universal denominator clearing, ABBV reciprocity, and `ℙ¹`
  localization formulas.

## References

- A. Białynicki-Birula, *Some theorems on actions of algebraic groups*, Ann. of Math. (2) **98**
  (1973), 480–497, DOI `10.2307/1970915`.
- M. Goresky, R. Kottwitz, and R. MacPherson, *Equivariant cohomology, Koszul duality, and the
  localization theorem*, Invent. Math. **131** (1998), 25–83, DOI `10.1007/s002220050197`.
- H. Nakajima, *Lectures on Hilbert Schemes of Points on Surfaces*, Univ. Lecture Ser., vol. 18,
  Amer. Math. Soc., Providence, RI, 1999, DOI `10.1090/ulect/018`.
- D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties*, Grad. Stud. Math., vol. 124,
  Amer. Math. Soc., Providence, RI, 2011, DOI `10.1090/gsm/124`.
-/

public section

open CategoryTheory AlgebraicGeometry Set

namespace PaperLib

namespace AlgebraicGeometry

/-! ### 1. Split Torus Actions via `M`-Gradings and Closed Fixed-Point Subschemes -/

section TorusFixedSubscheme

universe u

variable {R M : Type*} {A : Type u} [CommRing R] [AddCommGroup M] [CommRing A] [Algebra R A]
  (𝒜 : M → Submodule R A)

/-- Ideal of `A` generated by all homogeneous components `𝒜 m` of nonzero weight `m ≠ 0`, cutting
out the torus fixed-point subscheme `X^T ↪ Spec A`. -/
def torusFixedIdeal : Ideal A :=
  Ideal.span (⋃ (m : M) (_ : m ≠ 0), (𝒜 m : Set A))

/-- Definitional unfolding of `torusFixedIdeal`. -/
theorem torusFixedIdeal_def :
    torusFixedIdeal 𝒜 = Ideal.span (⋃ (m : M) (_ : m ≠ 0), (𝒜 m : Set A)) := by rfl

/-- Any homogeneous element of nonzero weight `m ≠ 0` belongs to `torusFixedIdeal 𝒜`. -/
theorem mem_torusFixedIdeal_of_mem_ne_zero {m : M} (hm : m ≠ 0) {a : A} (ha : a ∈ 𝒜 m) :
    a ∈ torusFixedIdeal 𝒜 :=
  Ideal.subset_span (Set.mem_iUnion₂.mpr ⟨m, hm, ha⟩)

/-- Closed torus fixed-point subscheme `X^T := Spec (A ⧸ torusFixedIdeal 𝒜)` inside `Spec A`. -/
noncomputable abbrev torusFixedSubscheme : Scheme.{u} :=
  Spec (.of (A ⧸ torusFixedIdeal 𝒜))

/-- Canonical closed immersion `torusFixedSubscheme 𝒜 ⟶ Spec (.of A)`. -/
noncomputable def torusFixedSubschemeι : torusFixedSubscheme 𝒜 ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (torusFixedIdeal 𝒜)))

/-- Definitional unfolding of `torusFixedSubschemeι`. -/
theorem torusFixedSubschemeι_def :
    torusFixedSubschemeι 𝒜 =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (torusFixedIdeal 𝒜))) := by rfl

/-- `torusFixedSubschemeι 𝒜` is a closed immersion of schemes. -/
instance instIsClosedImmersionTorusFixedSubschemeι :
    IsClosedImmersion (torusFixedSubschemeι 𝒜) :=
  IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Ideal.Quotient.mk (torusFixedIdeal 𝒜)))
    Ideal.Quotient.mk_surjective

variable [DecidableEq M] [GradedAlgebra 𝒜]

/-- Every element `a : A` is congruent modulo `torusFixedIdeal 𝒜` to its degree-zero component
`GradedAlgebra.proj 𝒜 0 a`. -/
theorem sub_proj_zero_mem_torusFixedIdeal (a : A) :
    a - GradedAlgebra.proj 𝒜 0 a ∈ torusFixedIdeal 𝒜 := by
  classical
  have hsum := DirectSum.sum_support_decompose 𝒜 a
  by_cases h0 : (0 : M) ∈ (DirectSum.decompose 𝒜 a).support
  · have hsplit : a - GradedAlgebra.proj 𝒜 0 a =
        ∑ m ∈ (DirectSum.decompose 𝒜 a).support.erase 0, (DirectSum.decompose 𝒜 a m : A) := by
      have herase := Finset.add_sum_erase (DirectSum.decompose 𝒜 a).support
        (fun m ↦ (DirectSum.decompose 𝒜 a m : A)) h0
      rw [hsum] at herase
      change a - (DirectSum.decompose 𝒜 a 0 : A) = _
      exact sub_eq_of_eq_add' herase.symm
    rw [hsplit]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    exact mem_torusFixedIdeal_of_mem_ne_zero 𝒜 (Finset.ne_of_mem_erase hm)
      (DirectSum.decompose 𝒜 a m).2
  · have h0_eq : DirectSum.decompose 𝒜 a 0 = 0 :=
      Classical.byContradiction fun hne ↦ h0 (DFinsupp.mem_support_iff.mpr hne)
    have hproj0 : GradedAlgebra.proj 𝒜 0 a = 0 := by
      rw [GradedAlgebra.proj_apply, h0_eq]
      rfl
    rw [hproj0, sub_zero, ← hsum]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    have hm0 : m ≠ 0 := fun h ↦ h0 (h ▸ hm)
    exact mem_torusFixedIdeal_of_mem_ne_zero 𝒜 hm0 (DirectSum.decompose 𝒜 a m).2

/-- Degree-zero invariant `R`-subalgebra `𝒜 0` of an `M`-graded `R`-algebra. -/
def gradedZeroSubalgebra : Subalgebra R A where
  carrier := 𝒜 0
  mul_mem' hx hy := by simpa using SetLike.GradedMul.mul_mem hx hy
  one_mem' := SetLike.GradedOne.one_mem
  add_mem' hx hy := add_mem hx hy
  zero_mem' := zero_mem (𝒜 0)
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem (𝒜 0) r SetLike.GradedOne.one_mem

/-- Membership in `gradedZeroSubalgebra 𝒜` equals membership in `𝒜 0`. -/
@[simp, grind =]
theorem mem_gradedZeroSubalgebra_iff {a : A} :
    a ∈ gradedZeroSubalgebra 𝒜 ↔ a ∈ 𝒜 0 := Iff.rfl

/-- Canonical `R`-algebra homomorphism `gradedZeroSubalgebra 𝒜 →ₐ[R] A ⧸ torusFixedIdeal 𝒜`. -/
def gradedZeroToFixedQuotient :
    gradedZeroSubalgebra 𝒜 →ₐ[R] A ⧸ torusFixedIdeal 𝒜 :=
  (Ideal.Quotient.mkₐ R (torusFixedIdeal 𝒜)).comp (gradedZeroSubalgebra 𝒜).val

/-- Evaluation of `gradedZeroToFixedQuotient 𝒜` on an element `a : gradedZeroSubalgebra 𝒜`. -/
@[simp]
theorem gradedZeroToFixedQuotient_apply (a : gradedZeroSubalgebra 𝒜) :
    gradedZeroToFixedQuotient 𝒜 a = Ideal.Quotient.mk (torusFixedIdeal 𝒜) (a : A) := by rfl

/-- `gradedZeroToFixedQuotient 𝒜` is surjective onto `A ⧸ torusFixedIdeal 𝒜`. -/
theorem gradedZeroToFixedQuotient_surjective :
    Function.Surjective (gradedZeroToFixedQuotient 𝒜) := by
  intro q
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨⟨GradedAlgebra.proj 𝒜 0 a, (DirectSum.decompose 𝒜 a 0).2⟩, ?_⟩
  change Ideal.Quotient.mk (torusFixedIdeal 𝒜) (GradedAlgebra.proj 𝒜 0 a) =
    Ideal.Quotient.mk (torusFixedIdeal 𝒜) a
  rw [Ideal.Quotient.eq]
  simpa using neg_mem (sub_proj_zero_mem_torusFixedIdeal 𝒜 a)

end TorusFixedSubscheme

/-! ### 2. Affine Białynicki-Birula `+`/`-` Decompositions and Limit Retractions -/

section AffineBialynickiBirula

universe u

variable {R : Type*} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℤ → Submodule R A)

/-- Negative-weight ideal `I⁺(𝒜) = ⟨⋃_{m < 0} 𝒜 m⟩` cutting out the Białynicki-Birula attractor
subscheme `X⁺` where `lim_{t → 0} t • x` exists. -/
def bbPlusIdeal : Ideal A :=
  Ideal.span (⋃ (m : ℤ) (_ : m < 0), (𝒜 m : Set A))

/-- Definitional unfolding of `bbPlusIdeal`. -/
theorem bbPlusIdeal_def :
    bbPlusIdeal 𝒜 = Ideal.span (⋃ (m : ℤ) (_ : m < 0), (𝒜 m : Set A)) := by rfl

/-- Positive-weight ideal `I⁻(𝒜) = ⟨⋃_{0 < m} 𝒜 m⟩` cutting out the Białynicki-Birula repeller
subscheme `X⁻` where `lim_{t → ∞} t • x` exists. -/
def bbMinusIdeal : Ideal A :=
  Ideal.span (⋃ (m : ℤ) (_ : 0 < m), (𝒜 m : Set A))

/-- Definitional unfolding of `bbMinusIdeal`. -/
theorem bbMinusIdeal_def :
    bbMinusIdeal 𝒜 = Ideal.span (⋃ (m : ℤ) (_ : 0 < m), (𝒜 m : Set A)) := by rfl

/-- `bbPlusIdeal 𝒜` is contained in `torusFixedIdeal 𝒜`. -/
theorem bbPlusIdeal_le_torusFixedIdeal : bbPlusIdeal 𝒜 ≤ torusFixedIdeal 𝒜 :=
  Ideal.span_mono <| Set.iUnion₂_mono' fun m hm ↦ ⟨m, ne_of_lt hm, Subset.rfl⟩

/-- `bbMinusIdeal 𝒜` is contained in `torusFixedIdeal 𝒜`. -/
theorem bbMinusIdeal_le_torusFixedIdeal : bbMinusIdeal 𝒜 ≤ torusFixedIdeal 𝒜 :=
  Ideal.span_mono <| Set.iUnion₂_mono' fun m hm ↦ ⟨m, ne_of_gt hm, Subset.rfl⟩

/-- **Attractor–Repeller Ideal Intersection**: `bbPlusIdeal 𝒜 ⊔ bbMinusIdeal 𝒜 = torusFixedIdeal 𝒜`,
so scheme-theoretically `X⁺ ×_X X⁻ ≅ X^{𝔾_m}`. -/
theorem bbPlusIdeal_sup_bbMinusIdeal :
    bbPlusIdeal 𝒜 ⊔ bbMinusIdeal 𝒜 = torusFixedIdeal 𝒜 := by
  rw [bbPlusIdeal_def, bbMinusIdeal_def, torusFixedIdeal_def, ← Ideal.span_union]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
  constructor
  · rintro (⟨m, hm, hx⟩ | ⟨m, hm, hx⟩)
    · exact ⟨m, ne_of_lt hm, hx⟩
    · exact ⟨m, ne_of_gt hm, hx⟩
  · rintro ⟨m, hm, hx⟩
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · exact Or.inl ⟨m, hlt, hx⟩
    · exact Or.inr ⟨m, hgt, hx⟩

variable [GradedAlgebra 𝒜]

private lemma proj_zero_mem_bbPlusIdeal_of_mem_torusFixedIdeal {y : A}
    (hy : y ∈ torusFixedIdeal 𝒜) : GradedAlgebra.proj 𝒜 0 y ∈ bbPlusIdeal 𝒜 := by
  classical
  let K : Ideal A :=
    { carrier := {w : A | ∀ c : A, GradedAlgebra.proj 𝒜 0 (c * w) ∈ bbPlusIdeal 𝒜}
      add_mem' := fun {u v} hu hv c ↦ by
        rw [mul_add, map_add]
        exact add_mem (hu c) (hv c)
      zero_mem' := fun c ↦ by simp
      smul_mem' := fun a {w} hw c ↦ by
        rw [smul_eq_mul, ← mul_assoc]
        exact hw (c * a) }
  have hle : torusFixedIdeal 𝒜 ≤ K := by
    rw [torusFixedIdeal_def, Ideal.span_le]
    intro u hu c
    rcases Set.mem_iUnion₂.mp hu with ⟨m, hm : m ≠ 0, hum⟩
    have hsum := DirectSum.sum_support_decompose 𝒜 c
    rw [← hsum, Finset.sum_mul, map_sum]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    have hprod_mem : (DirectSum.decompose 𝒜 c n : A) * u ∈ 𝒜 (n + m) :=
      SetLike.GradedMul.mul_mem (DirectSum.decompose 𝒜 c n).2 hum
    by_cases hnm : n + m = 0
    · have hproj : GradedAlgebra.proj 𝒜 0 ((DirectSum.decompose 𝒜 c n : A) * u) =
          (DirectSum.decompose 𝒜 c n : A) * u := by
        rw [GradedAlgebra.proj_apply]
        exact DirectSum.decompose_of_mem_same 𝒜 (hnm ▸ hprod_mem)
      rw [hproj]
      rcases lt_or_gt_of_ne hm with hlt | hgt
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_iUnion₂.mpr ⟨m, hlt, hum⟩))
      · have hn_neg : n < 0 := by omega
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span
          (Set.mem_iUnion₂.mpr ⟨n, hn_neg, (DirectSum.decompose 𝒜 c n).2⟩))
    · have hproj0 : GradedAlgebra.proj 𝒜 0 ((DirectSum.decompose 𝒜 c n : A) * u) = 0 := by
        rw [GradedAlgebra.proj_apply]
        exact DirectSum.decompose_of_mem_ne 𝒜 hprod_mem hnm
      rw [hproj0]
      exact zero_mem _
  simpa using hle hy 1

private lemma proj_zero_mem_bbMinusIdeal_of_mem_torusFixedIdeal {y : A}
    (hy : y ∈ torusFixedIdeal 𝒜) : GradedAlgebra.proj 𝒜 0 y ∈ bbMinusIdeal 𝒜 := by
  classical
  let K : Ideal A :=
    { carrier := {w : A | ∀ c : A, GradedAlgebra.proj 𝒜 0 (c * w) ∈ bbMinusIdeal 𝒜}
      add_mem' := fun {u v} hu hv c ↦ by
        rw [mul_add, map_add]
        exact add_mem (hu c) (hv c)
      zero_mem' := fun c ↦ by simp
      smul_mem' := fun a {w} hw c ↦ by
        rw [smul_eq_mul, ← mul_assoc]
        exact hw (c * a) }
  have hle : torusFixedIdeal 𝒜 ≤ K := by
    rw [torusFixedIdeal_def, Ideal.span_le]
    intro u hu c
    rcases Set.mem_iUnion₂.mp hu with ⟨m, hm : m ≠ 0, hum⟩
    have hsum := DirectSum.sum_support_decompose 𝒜 c
    rw [← hsum, Finset.sum_mul, map_sum]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    have hprod_mem : (DirectSum.decompose 𝒜 c n : A) * u ∈ 𝒜 (n + m) :=
      SetLike.GradedMul.mul_mem (DirectSum.decompose 𝒜 c n).2 hum
    by_cases hnm : n + m = 0
    · have hproj : GradedAlgebra.proj 𝒜 0 ((DirectSum.decompose 𝒜 c n : A) * u) =
          (DirectSum.decompose 𝒜 c n : A) * u := by
        rw [GradedAlgebra.proj_apply]
        exact DirectSum.decompose_of_mem_same 𝒜 (hnm ▸ hprod_mem)
      rw [hproj]
      rcases lt_or_gt_of_ne hm with hlt | hgt
      · have hn_pos : 0 < n := by omega
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span
          (Set.mem_iUnion₂.mpr ⟨n, hn_pos, (DirectSum.decompose 𝒜 c n).2⟩))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_iUnion₂.mpr ⟨m, hgt, hum⟩))
    · have hproj0 : GradedAlgebra.proj 𝒜 0 ((DirectSum.decompose 𝒜 c n : A) * u) = 0 := by
        rw [GradedAlgebra.proj_apply]
        exact DirectSum.decompose_of_mem_ne 𝒜 hprod_mem hnm
      rw [hproj0]
      exact zero_mem _
  simpa using hle hy 1

/-- **Degree-Zero Attractor Kernel Equality**: for `x ∈ 𝒜 0`, `x ∈ bbPlusIdeal 𝒜` iff
`x ∈ torusFixedIdeal 𝒜`. -/
theorem mem_bbPlusIdeal_iff_mem_torusFixedIdeal_of_mem_zero {x : A} (hx : x ∈ 𝒜 0) :
    x ∈ bbPlusIdeal 𝒜 ↔ x ∈ torusFixedIdeal 𝒜 := by
  refine ⟨fun h ↦ bbPlusIdeal_le_torusFixedIdeal 𝒜 h, fun h ↦ ?_⟩
  have hproj : GradedAlgebra.proj 𝒜 0 x = x := by
    simpa [GradedAlgebra.proj_apply] using DirectSum.decompose_of_mem_same 𝒜 hx
  exact hproj ▸ proj_zero_mem_bbPlusIdeal_of_mem_torusFixedIdeal 𝒜 h

/-- **Degree-Zero Repeller Kernel Equality**: for `x ∈ 𝒜 0`, `x ∈ bbMinusIdeal 𝒜` iff
`x ∈ torusFixedIdeal 𝒜`. -/
theorem mem_bbMinusIdeal_iff_mem_torusFixedIdeal_of_mem_zero {x : A} (hx : x ∈ 𝒜 0) :
    x ∈ bbMinusIdeal 𝒜 ↔ x ∈ torusFixedIdeal 𝒜 := by
  refine ⟨fun h ↦ bbMinusIdeal_le_torusFixedIdeal 𝒜 h, fun h ↦ ?_⟩
  have hproj : GradedAlgebra.proj 𝒜 0 x = x := by
    simpa [GradedAlgebra.proj_apply] using DirectSum.decompose_of_mem_same 𝒜 hx
  exact hproj ▸ proj_zero_mem_bbMinusIdeal_of_mem_torusFixedIdeal 𝒜 h

/-- Canonical degree-zero projection `R`-algebra homomorphism `A →ₐ[R] A ⧸ bbPlusIdeal 𝒜`. -/
noncomputable def bbPlusProjAlgHom : A →ₐ[R] A ⧸ bbPlusIdeal 𝒜 where
  toFun a := Ideal.Quotient.mk (bbPlusIdeal 𝒜) (GradedAlgebra.proj 𝒜 0 a)
  map_one' := by
    have h1 : GradedAlgebra.proj 𝒜 0 (1 : A) = 1 := by
      simpa [GradedAlgebra.proj_apply] using
        DirectSum.decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem
    rw [h1, map_one]
  map_mul' a b := by
    let a₀ : A := GradedAlgebra.proj 𝒜 0 a
    let b₀ : A := GradedAlgebra.proj 𝒜 0 b
    have ha : a - a₀ ∈ torusFixedIdeal 𝒜 := sub_proj_zero_mem_torusFixedIdeal 𝒜 a
    have hb : b - b₀ ∈ torusFixedIdeal 𝒜 := sub_proj_zero_mem_torusFixedIdeal 𝒜 b
    have hdiff : a * b - a₀ * b₀ ∈ torusFixedIdeal 𝒜 := by
      have : a * b - a₀ * b₀ = a * (b - b₀) + (a - a₀) * b₀ := by ring
      rw [this]
      exact add_mem (Ideal.mul_mem_left _ _ hb) (Ideal.mul_mem_right _ _ ha)
    have h0mem : a₀ * b₀ ∈ 𝒜 0 := by
      have hm := SetLike.GradedMul.mul_mem
        (DirectSum.decompose 𝒜 a 0).2 (DirectSum.decompose 𝒜 b 0).2
      rwa [add_zero] at hm
    have hproj_prod : GradedAlgebra.proj 𝒜 0 (a₀ * b₀) = a₀ * b₀ := by
      simpa [GradedAlgebra.proj_apply] using DirectSum.decompose_of_mem_same 𝒜 h0mem
    have hmem_plus : GradedAlgebra.proj 𝒜 0 (a * b) - a₀ * b₀ ∈ bbPlusIdeal 𝒜 := by
      rw [← hproj_prod, ← map_sub]
      exact proj_zero_mem_bbPlusIdeal_of_mem_torusFixedIdeal 𝒜 hdiff
    rw [← map_mul, Ideal.Quotient.eq]
    exact hmem_plus
  map_zero' := by simp
  map_add' a b := by rw [map_add, map_add]
  commutes' r := by
    have hr : algebraMap R A r ∈ 𝒜 0 := (gradedZeroSubalgebra 𝒜).algebraMap_mem r
    have hproj : GradedAlgebra.proj 𝒜 0 (algebraMap R A r) = algebraMap R A r := by
      simpa [GradedAlgebra.proj_apply] using DirectSum.decompose_of_mem_same 𝒜 hr
    rw [hproj]
    rfl

/-- Evaluation of `bbPlusProjAlgHom 𝒜` sends `a` to the quotient class of
`GradedAlgebra.proj 𝒜 0 a`. -/
@[simp]
theorem bbPlusProjAlgHom_apply (a : A) :
    bbPlusProjAlgHom 𝒜 a = Ideal.Quotient.mk (bbPlusIdeal 𝒜) (GradedAlgebra.proj 𝒜 0 a) := by rfl

/-- Canonical degree-zero projection `R`-algebra homomorphism `A →ₐ[R] A ⧸ bbMinusIdeal 𝒜`. -/
noncomputable def bbMinusProjAlgHom : A →ₐ[R] A ⧸ bbMinusIdeal 𝒜 where
  toFun a := Ideal.Quotient.mk (bbMinusIdeal 𝒜) (GradedAlgebra.proj 𝒜 0 a)
  map_one' := by
    have h1 : GradedAlgebra.proj 𝒜 0 (1 : A) = 1 := by
      simpa [GradedAlgebra.proj_apply] using
        DirectSum.decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem
    rw [h1, map_one]
  map_mul' a b := by
    let a₀ : A := GradedAlgebra.proj 𝒜 0 a
    let b₀ : A := GradedAlgebra.proj 𝒜 0 b
    have ha : a - a₀ ∈ torusFixedIdeal 𝒜 := sub_proj_zero_mem_torusFixedIdeal 𝒜 a
    have hb : b - b₀ ∈ torusFixedIdeal 𝒜 := sub_proj_zero_mem_torusFixedIdeal 𝒜 b
    have hdiff : a * b - a₀ * b₀ ∈ torusFixedIdeal 𝒜 := by
      have : a * b - a₀ * b₀ = a * (b - b₀) + (a - a₀) * b₀ := by ring
      rw [this]
      exact add_mem (Ideal.mul_mem_left _ _ hb) (Ideal.mul_mem_right _ _ ha)
    have h0mem : a₀ * b₀ ∈ 𝒜 0 := by
      have hm := SetLike.GradedMul.mul_mem
        (DirectSum.decompose 𝒜 a 0).2 (DirectSum.decompose 𝒜 b 0).2
      rwa [add_zero] at hm
    have hproj_prod : GradedAlgebra.proj 𝒜 0 (a₀ * b₀) = a₀ * b₀ := by
      simpa [GradedAlgebra.proj_apply] using DirectSum.decompose_of_mem_same 𝒜 h0mem
    have hmem_minus : GradedAlgebra.proj 𝒜 0 (a * b) - a₀ * b₀ ∈ bbMinusIdeal 𝒜 := by
      rw [← hproj_prod, ← map_sub]
      exact proj_zero_mem_bbMinusIdeal_of_mem_torusFixedIdeal 𝒜 hdiff
    rw [← map_mul, Ideal.Quotient.eq]
    exact hmem_minus
  map_zero' := by simp
  map_add' a b := by rw [map_add, map_add]
  commutes' r := by
    have hr : algebraMap R A r ∈ 𝒜 0 := (gradedZeroSubalgebra 𝒜).algebraMap_mem r
    have hproj : GradedAlgebra.proj 𝒜 0 (algebraMap R A r) = algebraMap R A r := by
      simpa [GradedAlgebra.proj_apply] using DirectSum.decompose_of_mem_same 𝒜 hr
    rw [hproj]
    rfl

/-- Evaluation of `bbMinusProjAlgHom 𝒜` sends `a` to the quotient class of
`GradedAlgebra.proj 𝒜 0 a`. -/
@[simp]
theorem bbMinusProjAlgHom_apply (a : A) :
    bbMinusProjAlgHom 𝒜 a = Ideal.Quotient.mk (bbMinusIdeal 𝒜) (GradedAlgebra.proj 𝒜 0 a) := by rfl

/-- Canonical Białynicki-Birula `+` algebra section
`(A ⧸ torusFixedIdeal 𝒜) →ₐ[R] (A ⧸ bbPlusIdeal 𝒜)` splitting quotient modulo `I₀`. -/
noncomputable def bbPlusRetractAlgHom :
    (A ⧸ torusFixedIdeal 𝒜) →ₐ[R] (A ⧸ bbPlusIdeal 𝒜) :=
  Ideal.Quotient.liftₐ (torusFixedIdeal 𝒜) (bbPlusProjAlgHom 𝒜) fun y hy ↦ by
    change Ideal.Quotient.mk (bbPlusIdeal 𝒜) (GradedAlgebra.proj 𝒜 0 y) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact proj_zero_mem_bbPlusIdeal_of_mem_torusFixedIdeal 𝒜 hy

/-- Evaluation of `bbPlusRetractAlgHom 𝒜` on a quotient class `Ideal.Quotient.mk _ a`. -/
@[simp]
theorem bbPlusRetractAlgHom_apply (a : A) :
    bbPlusRetractAlgHom 𝒜 (Ideal.Quotient.mk (torusFixedIdeal 𝒜) a) =
      Ideal.Quotient.mk (bbPlusIdeal 𝒜) (GradedAlgebra.proj 𝒜 0 a) := by rfl

/-- Canonical Białynicki-Birula `-` algebra section
`(A ⧸ torusFixedIdeal 𝒜) →ₐ[R] (A ⧸ bbMinusIdeal 𝒜)` splitting quotient modulo `I₀`. -/
noncomputable def bbMinusRetractAlgHom :
    (A ⧸ torusFixedIdeal 𝒜) →ₐ[R] (A ⧸ bbMinusIdeal 𝒜) :=
  Ideal.Quotient.liftₐ (torusFixedIdeal 𝒜) (bbMinusProjAlgHom 𝒜) fun y hy ↦ by
    change Ideal.Quotient.mk (bbMinusIdeal 𝒜) (GradedAlgebra.proj 𝒜 0 y) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact proj_zero_mem_bbMinusIdeal_of_mem_torusFixedIdeal 𝒜 hy

/-- Evaluation of `bbMinusRetractAlgHom 𝒜` on a quotient class `Ideal.Quotient.mk _ a`. -/
@[simp]
theorem bbMinusRetractAlgHom_apply (a : A) :
    bbMinusRetractAlgHom 𝒜 (Ideal.Quotient.mk (torusFixedIdeal 𝒜) a) =
      Ideal.Quotient.mk (bbMinusIdeal 𝒜) (GradedAlgebra.proj 𝒜 0 a) := by rfl

/-- Factoring `bbPlusRetractAlgHom 𝒜` to `A ⧸ torusFixedIdeal 𝒜` is the identity. -/
@[simp]
theorem factor_comp_bbPlusRetractAlgHom :
    (Ideal.Quotient.factor (bbPlusIdeal_le_torusFixedIdeal 𝒜)).comp
      (bbPlusRetractAlgHom 𝒜 : (A ⧸ torusFixedIdeal 𝒜) →+* (A ⧸ bbPlusIdeal 𝒜)) =
      RingHom.id (A ⧸ torusFixedIdeal 𝒜) := by
  ext a
  change Ideal.Quotient.mk (torusFixedIdeal 𝒜) (GradedAlgebra.proj 𝒜 0 a) =
    Ideal.Quotient.mk (torusFixedIdeal 𝒜) a
  rw [Ideal.Quotient.eq]
  simpa using neg_mem (sub_proj_zero_mem_torusFixedIdeal 𝒜 a)

/-- Factoring `bbMinusRetractAlgHom 𝒜` to `A ⧸ torusFixedIdeal 𝒜` is the identity. -/
@[simp]
theorem factor_comp_bbMinusRetractAlgHom :
    (Ideal.Quotient.factor (bbMinusIdeal_le_torusFixedIdeal 𝒜)).comp
      (bbMinusRetractAlgHom 𝒜 : (A ⧸ torusFixedIdeal 𝒜) →+* (A ⧸ bbMinusIdeal 𝒜)) =
      RingHom.id (A ⧸ torusFixedIdeal 𝒜) := by
  ext a
  change Ideal.Quotient.mk (torusFixedIdeal 𝒜) (GradedAlgebra.proj 𝒜 0 a) =
    Ideal.Quotient.mk (torusFixedIdeal 𝒜) a
  rw [Ideal.Quotient.eq]
  simpa using neg_mem (sub_proj_zero_mem_torusFixedIdeal 𝒜 a)

/-- Closed Białynicki-Birula `+` attractor subscheme `X⁺ := Spec (A ⧸ bbPlusIdeal 𝒜)`. -/
noncomputable abbrev bbPlusSubscheme : Scheme.{u} :=
  Spec (.of (A ⧸ bbPlusIdeal 𝒜))

/-- Closed Białynicki-Birula `-` repeller subscheme `X⁻ := Spec (A ⧸ bbMinusIdeal 𝒜)`. -/
noncomputable abbrev bbMinusSubscheme : Scheme.{u} :=
  Spec (.of (A ⧸ bbMinusIdeal 𝒜))

/-- Closed immersion `bbPlusSubscheme 𝒜 ⟶ Spec (.of A)`. -/
noncomputable def bbPlusSubschemeι : bbPlusSubscheme 𝒜 ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (bbPlusIdeal 𝒜)))

omit [GradedAlgebra 𝒜] in
/-- Definitional unfolding of `bbPlusSubschemeι`. -/
theorem bbPlusSubschemeι_def :
    bbPlusSubschemeι 𝒜 =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (bbPlusIdeal 𝒜))) := by rfl

/-- Closed immersion `bbMinusSubscheme 𝒜 ⟶ Spec (.of A)`. -/
noncomputable def bbMinusSubschemeι : bbMinusSubscheme 𝒜 ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (bbMinusIdeal 𝒜)))

omit [GradedAlgebra 𝒜] in
/-- Definitional unfolding of `bbMinusSubschemeι`. -/
theorem bbMinusSubschemeι_def :
    bbMinusSubschemeι 𝒜 =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (bbMinusIdeal 𝒜))) := by rfl

/-- Closed immersion of `torusFixedSubscheme 𝒜` into `bbPlusSubscheme 𝒜`. -/
noncomputable def fixedToBBPlusι : torusFixedSubscheme 𝒜 ⟶ bbPlusSubscheme 𝒜 :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (bbPlusIdeal_le_torusFixedIdeal 𝒜)))

omit [GradedAlgebra 𝒜] in
/-- Definitional unfolding of `fixedToBBPlusι`. -/
theorem fixedToBBPlusι_def :
    fixedToBBPlusι 𝒜 =
      Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.factor (bbPlusIdeal_le_torusFixedIdeal 𝒜))) := by rfl

/-- Closed immersion of `torusFixedSubscheme 𝒜` into `bbMinusSubscheme 𝒜`. -/
noncomputable def fixedToBBMinusι : torusFixedSubscheme 𝒜 ⟶ bbMinusSubscheme 𝒜 :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (bbMinusIdeal_le_torusFixedIdeal 𝒜)))

omit [GradedAlgebra 𝒜] in
/-- Definitional unfolding of `fixedToBBMinusι`. -/
theorem fixedToBBMinusι_def :
    fixedToBBMinusι 𝒜 =
      Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.factor (bbMinusIdeal_le_torusFixedIdeal 𝒜))) := by rfl

/-- Canonical Białynicki-Birula `+` limit retraction morphism `X⁺ ⟶ X^{𝔾_m}`. -/
noncomputable def bbPlusRetraction : bbPlusSubscheme 𝒜 ⟶ torusFixedSubscheme 𝒜 :=
  Spec.map (CommRingCat.ofHom
    (bbPlusRetractAlgHom 𝒜 : (A ⧸ torusFixedIdeal 𝒜) →+* (A ⧸ bbPlusIdeal 𝒜)))

/-- Definitional unfolding of `bbPlusRetraction`. -/
theorem bbPlusRetraction_def :
    bbPlusRetraction 𝒜 =
      Spec.map (CommRingCat.ofHom
        (bbPlusRetractAlgHom 𝒜 : (A ⧸ torusFixedIdeal 𝒜) →+* (A ⧸ bbPlusIdeal 𝒜))) := by rfl

/-- Canonical Białynicki-Birula `-` limit retraction morphism `X⁻ ⟶ X^{𝔾_m}`. -/
noncomputable def bbMinusRetraction : bbMinusSubscheme 𝒜 ⟶ torusFixedSubscheme 𝒜 :=
  Spec.map (CommRingCat.ofHom
    (bbMinusRetractAlgHom 𝒜 : (A ⧸ torusFixedIdeal 𝒜) →+* (A ⧸ bbMinusIdeal 𝒜)))

/-- Definitional unfolding of `bbMinusRetraction`. -/
theorem bbMinusRetraction_def :
    bbMinusRetraction 𝒜 =
      Spec.map (CommRingCat.ofHom
        (bbMinusRetractAlgHom 𝒜 : (A ⧸ torusFixedIdeal 𝒜) →+* (A ⧸ bbMinusIdeal 𝒜))) := by rfl

/-- **Białynicki-Birula `+` Retraction Identity**: `fixedToBBPlusι 𝒜 ≫ bbPlusRetraction 𝒜 = 𝟙 _`. -/
@[simp]
theorem fixedToBBPlusι_comp_bbPlusRetraction :
    fixedToBBPlusι 𝒜 ≫ bbPlusRetraction 𝒜 = 𝟙 (torusFixedSubscheme 𝒜) := by
  rw [fixedToBBPlusι, bbPlusRetraction, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    factor_comp_bbPlusRetractAlgHom, CommRingCat.ofHom_id, Spec.map_id]

/-- **Białynicki-Birula `-` Retraction Identity**:
`fixedToBBMinusι 𝒜 ≫ bbMinusRetraction 𝒜 = 𝟙 _`. -/
@[simp]
theorem fixedToBBMinusι_comp_bbMinusRetraction :
    fixedToBBMinusι 𝒜 ≫ bbMinusRetraction 𝒜 = 𝟙 (torusFixedSubscheme 𝒜) := by
  rw [fixedToBBMinusι, bbMinusRetraction, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    factor_comp_bbMinusRetractAlgHom, CommRingCat.ofHom_id, Spec.map_id]

end AffineBialynickiBirula

/-- Hypothesis-sharpness witness on Laurent polynomials `ℚ[T; T⁻¹]`: `1 ∈ 𝒜 0` while the product of
oppositely weighted monomials `T 1 * T (-1) = 1` lies in `torusFixedIdeal`, `bbPlusIdeal`, and
`bbMinusIdeal` (`torusFixedIdeal = ⊤`), showing `𝒜 0 ∩ torusFixedIdeal` can be nonzero when both
positive and negative weights occur. -/
private theorem hyperbolicPlane_bb_sharpness_witness :
    let 𝒜 : ℤ → Submodule ℚ (AddMonoidAlgebra ℚ ℤ) :=
      LinearMap.range ∘ AddMonoidAlgebra.lsingle
    (1 : AddMonoidAlgebra ℚ ℤ) ∈ torusFixedIdeal 𝒜 ∧
      (1 : AddMonoidAlgebra ℚ ℤ) ∈ bbPlusIdeal 𝒜 ∧
      (1 : AddMonoidAlgebra ℚ ℤ) ∈ bbMinusIdeal 𝒜 := by
  let 𝒜 : ℤ → Submodule ℚ (AddMonoidAlgebra ℚ ℤ) :=
    LinearMap.range ∘ AddMonoidAlgebra.lsingle
  have hpos : AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ) ∈ bbMinusIdeal 𝒜 :=
    Ideal.subset_span (Set.mem_iUnion₂.mpr ⟨1, Int.zero_lt_one, ⟨1, rfl⟩⟩)
  have hneg : AddMonoidAlgebra.single (-1 : ℤ) (1 : ℚ) ∈ bbPlusIdeal 𝒜 :=
    Ideal.subset_span (Set.mem_iUnion₂.mpr ⟨-1, by omega, ⟨1, rfl⟩⟩)
  have hmul : AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ) *
      AddMonoidAlgebra.single (-1 : ℤ) (1 : ℚ) = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
    rfl
  have h1plus : (1 : AddMonoidAlgebra ℚ ℤ) ∈ bbPlusIdeal 𝒜 :=
    hmul ▸ Ideal.mul_mem_left _ _ hneg
  have h1minus : (1 : AddMonoidAlgebra ℚ ℤ) ∈ bbMinusIdeal 𝒜 :=
    hmul ▸ Ideal.mul_mem_right _ _ hpos
  exact ⟨bbPlusIdeal_le_torusFixedIdeal 𝒜 h1plus, h1plus, h1minus⟩

/-! ### 3. Projective Białynicki-Birula Cell Dimensions and Poincaré Polynomial Identity -/

section ProjectiveBialynickiBirula

/-- Coordinate indices `j` of strictly greater weight `w k < w j`, parametrizing the `k`-th
projective Białynicki-Birula `+`-cell on `ℙⁿ`. -/
def bbPlusIndexSet {n : ℕ} (w : Fin (n + 1) → ℤ) (k : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun j ↦ w k < w j

/-- Membership in `bbPlusIndexSet w k`. -/
@[simp, grind =]
theorem mem_bbPlusIndexSet_iff {n : ℕ} (w : Fin (n + 1) → ℤ) (k j : Fin (n + 1)) :
    j ∈ bbPlusIndexSet w k ↔ w k < w j := by
  simp [bbPlusIndexSet]

/-- Coordinate indices `j` of strictly smaller weight `w j < w k`, parametrizing the `k`-th
projective Białynicki-Birula `-`-cell on `ℙⁿ`. -/
def bbMinusIndexSet {n : ℕ} (w : Fin (n + 1) → ℤ) (k : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun j ↦ w j < w k

/-- Membership in `bbMinusIndexSet w k`. -/
@[simp, grind =]
theorem mem_bbMinusIndexSet_iff {n : ℕ} (w : Fin (n + 1) → ℤ) (k j : Fin (n + 1)) :
    j ∈ bbMinusIndexSet w k ↔ w j < w k := by
  simp [bbMinusIndexSet]

/-- **Projective Białynicki-Birula Dimension Duality**: for distinct cocharacter weights
`w : Fin (n + 1) → ℤ`, `(bbPlusIndexSet w k).card + (bbMinusIndexSet w k).card = n`. -/
theorem card_bbPlusIndexSet_add_card_bbMinusIndexSet {n : ℕ} {w : Fin (n + 1) → ℤ}
    (hw : Function.Injective w) (k : Fin (n + 1)) :
    (bbPlusIndexSet w k).card + (bbMinusIndexSet w k).card = n := by
  have hdisj : Disjoint (bbPlusIndexSet w k) (bbMinusIndexSet w k) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [mem_bbPlusIndexSet_iff] at hj1
    rw [mem_bbMinusIndexSet_iff] at hj2
    omega
  have hunion : bbPlusIndexSet w k ∪ bbMinusIndexSet w k = Finset.univ.erase k := by
    ext j
    simp only [Finset.mem_union, mem_bbPlusIndexSet_iff, mem_bbMinusIndexSet_iff,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (h | h) rfl <;> exact lt_irrefl _ h
    · intro hjk
      exact (lt_or_gt_of_ne (hw.ne hjk)).symm
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin] at hcard
  omega

/-- For distinct weights `w : Fin (n + 1) → ℤ`, the `+`-cell dimension map
`k ↦ ⟨(bbPlusIndexSet w k).card, _⟩` is a bijection `Fin (n + 1) ≃ Fin (n + 1)`. -/
noncomputable def bbPlusDimEquiv {n : ℕ} {w : Fin (n + 1) → ℤ} (hw : Function.Injective w) :
    Fin (n + 1) ≃ Fin (n + 1) := by
  let f : Fin (n + 1) → Fin (n + 1) := fun k ↦
    ⟨(bbPlusIndexSet w k).card, by
      have h := card_bbPlusIndexSet_add_card_bbMinusIndexSet hw k
      omega⟩
  have hinj : Function.Injective f := by
    intro k₁ k₂ hfk
    have hcard : (bbPlusIndexSet w k₁).card = (bbPlusIndexSet w k₂).card :=
      congrArg Fin.val hfk
    by_contra hne
    rcases lt_or_gt_of_ne (hw.ne hne) with hlt | hgt
    · have hssub : bbPlusIndexSet w k₂ ⊂ bbPlusIndexSet w k₁ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩
        · rw [mem_bbPlusIndexSet_iff] at hj ⊢; omega
        · have hk₂ : k₂ ∈ bbPlusIndexSet w k₁ := (mem_bbPlusIndexSet_iff w k₁ k₂).mpr hlt
          rw [← heq, mem_bbPlusIndexSet_iff] at hk₂
          exact lt_irrefl _ hk₂
      exact (Finset.card_lt_card hssub).ne hcard.symm
    · have hssub : bbPlusIndexSet w k₁ ⊂ bbPlusIndexSet w k₂ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩
        · rw [mem_bbPlusIndexSet_iff] at hj ⊢; omega
        · have hk₁ : k₁ ∈ bbPlusIndexSet w k₂ := (mem_bbPlusIndexSet_iff w k₂ k₁).mpr hgt
          rw [← heq, mem_bbPlusIndexSet_iff] at hk₁
          exact lt_irrefl _ hk₁
      exact (Finset.card_lt_card hssub).ne hcard
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

/-- Value of `bbPlusDimEquiv hw k` in `ℕ` is `(bbPlusIndexSet w k).card`. -/
@[simp]
theorem bbPlusDimEquiv_apply {n : ℕ} {w : Fin (n + 1) → ℤ} (hw : Function.Injective w)
    (k : Fin (n + 1)) :
    (bbPlusDimEquiv hw k : ℕ) = (bbPlusIndexSet w k).card := by rfl

/-- **Białynicki-Birula Poincaré Polynomial Identity (`+`-cells)**: for any commutative semiring
`S`, parameter `t : S`, and injective cocharacter weights `w : Fin (n + 1) → ℤ`,
`∑ k, t ^ (bbPlusIndexSet w k).card = ∑ d ∈ range (n + 1), t ^ d`. -/
theorem sum_pow_card_bbPlusIndexSet {S : Type*} [CommSemiring S] {n : ℕ}
    {w : Fin (n + 1) → ℤ} (hw : Function.Injective w) (t : S) :
    (∑ k : Fin (n + 1), t ^ (bbPlusIndexSet w k).card) =
      ∑ d ∈ Finset.range (n + 1), t ^ d := by
  have heq : (∑ k : Fin (n + 1), t ^ (bbPlusIndexSet w k).card) =
      ∑ k : Fin (n + 1), t ^ (bbPlusDimEquiv hw k : ℕ) := rfl
  rw [heq, Equiv.sum_comp (bbPlusDimEquiv hw) (fun d : Fin (n + 1) ↦ t ^ (d : ℕ)),
    Fin.sum_univ_eq_sum_range]

/-- **Białynicki-Birula Poincaré Polynomial Identity (`-`-cells)**:
`∑ k, t ^ (bbMinusIndexSet w k).card = ∑ d ∈ range (n + 1), t ^ d`. -/
theorem sum_pow_card_bbMinusIndexSet {S : Type*} [CommSemiring S] {n : ℕ}
    {w : Fin (n + 1) → ℤ} (hw : Function.Injective w) (t : S) :
    (∑ k : Fin (n + 1), t ^ (bbMinusIndexSet w k).card) =
      ∑ d ∈ Finset.range (n + 1), t ^ d := by
  have hneg : Function.Injective (fun j ↦ -w j) := fun i j hij ↦ hw (neg_inj.mp hij)
  have hset : ∀ k, bbMinusIndexSet w k = bbPlusIndexSet (fun j ↦ -w j) k := fun k ↦ by
    ext j
    simp [mem_bbMinusIndexSet_iff, mem_bbPlusIndexSet_iff]
  simp_rw [hset]
  exact sum_pow_card_bbPlusIndexSet hneg t

/-- Normalized homogeneous coordinate representatives `{v : Fin (n + 1) → K | v k = 1 ∧ ∀ j, w j ≤
w k → j ≠ k → v j = 0}` of the `k`-th projective Białynicki-Birula `+`-cell. -/
def bbPlusCellCarrier (K : Type*) [Zero K] [One K] {n : ℕ} (w : Fin (n + 1) → ℤ)
    (k : Fin (n + 1)) : Set (Fin (n + 1) → K) :=
  {v : Fin (n + 1) → K | v k = 1 ∧ ∀ j : Fin (n + 1), j ≠ k → w j ≤ w k → v j = 0}

/-- Membership characterization for `bbPlusCellCarrier K w k`. -/
theorem mem_bbPlusCellCarrier_iff (K : Type*) [Zero K] [One K] {n : ℕ} (w : Fin (n + 1) → ℤ)
    (k : Fin (n + 1)) (v : Fin (n + 1) → K) :
    v ∈ bbPlusCellCarrier K w k ↔
      v k = 1 ∧ ∀ j : Fin (n + 1), j ≠ k → w j ≤ w k → v j = 0 := Iff.rfl

/-- Explicit affine-space parametrization `(bbPlusIndexSet w k → K) ≃ bbPlusCellCarrier K w k`. -/
def bbPlusCellEquiv (K : Type*) [Zero K] [One K] {n : ℕ} (w : Fin (n + 1) → ℤ)
    (k : Fin (n + 1)) :
    (bbPlusIndexSet w k → K) ≃ bbPlusCellCarrier K w k where
  toFun u :=
    ⟨fun j ↦ if _hjk : j = k then 1 else if hmem : j ∈ bbPlusIndexSet w k then u ⟨j, hmem⟩ else 0,
      by
        refine ⟨by simp, fun j hjk hle ↦ ?_⟩
        have hnot : j ∉ bbPlusIndexSet w k := by
          rw [mem_bbPlusIndexSet_iff]; omega
        simp [hjk, hnot]⟩
  invFun v j := v.1 j.1
  left_inv u := by
    ext ⟨j, hj⟩
    have hjk : j ≠ k := by
      rw [mem_bbPlusIndexSet_iff] at hj
      rintro rfl
      exact lt_irrefl _ hj
    simp [hjk, hj]
  right_inv v := by
    ext j
    by_cases hjk : j = k
    · subst hjk
      simp [v.2.1]
    · by_cases hj : j ∈ bbPlusIndexSet w k
      · simp [hjk, hj]
      · have hle : w j ≤ w k := by
          rw [mem_bbPlusIndexSet_iff] at hj; omega
        simpa [hjk, hj] using (v.2.2 j hjk hle).symm

/-- Coordinate evaluation of `bbPlusCellEquiv K w k`. -/
theorem bbPlusCellEquiv_apply (K : Type*) [Zero K] [One K] {n : ℕ} (w : Fin (n + 1) → ℤ)
    (k : Fin (n + 1)) (u : bbPlusIndexSet w k → K) (j : Fin (n + 1)) :
    (bbPlusCellEquiv K w k u).1 j =
      if j = k then 1 else if hmem : j ∈ bbPlusIndexSet w k then u ⟨j, hmem⟩ else 0 := by rfl

/-- Inverse evaluation of `bbPlusCellEquiv K w k` extracts coordinate `j`. -/
@[simp]
theorem bbPlusCellEquiv_symm_apply (K : Type*) [Zero K] [One K] {n : ℕ} (w : Fin (n + 1) → ℤ)
    (k : Fin (n + 1)) (v : bbPlusCellCarrier K w k) (j : bbPlusIndexSet w k) :
    (bbPlusCellEquiv K w k).symm v j = v.1 j.1 := by rfl

end ProjectiveBialynickiBirula

/-! ### 4. Moment-Graph GKM Localization and Atiyah–Bott–Berline–Vergne Residues -/

namespace MomentGraph

section GKMLocalizationAndABBV

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Multiplicative submonoid of `SymmetricAlgebra R M` generated by the axial labels of non-loop
edges of `G`. -/
def gkmAxialSubmonoid {V E : Type*} (G : _root_.AlgebraicGeometry.MomentGraph R M V E) :
    Submonoid (SymmetricAlgebra R M) :=
  Submonoid.closure {x : SymmetricAlgebra R M |
    ∃ e : E, G.src e ≠ G.tgt e ∧ SymmetricAlgebra.ι R M (G.label e) = x}

/-- Definitional unfolding of `gkmAxialSubmonoid`. -/
theorem gkmAxialSubmonoid_def {V E : Type*} (G : _root_.AlgebraicGeometry.MomentGraph R M V E) :
    gkmAxialSubmonoid G =
      Submonoid.closure {x : SymmetricAlgebra R M |
        ∃ e : E, G.src e ≠ G.tgt e ∧ SymmetricAlgebra.ι R M (G.label e) = x} := by rfl

section FiniteEdges

variable {V E : Type*} [DecidableEq V] [Fintype E]

/-- Equivariant Euler class `Λ_v = ∏_{e incident to v, src e ≠ tgt e} ι_M(label e)` at vertex `v`
of a finite-edge moment graph `G`. -/
noncomputable def gkmEulerClass (G : _root_.AlgebraicGeometry.MomentGraph R M V E) (v : V) :
    SymmetricAlgebra R M :=
  ∏ e ∈ Finset.univ.filter (fun e : E ↦ G.src e ≠ G.tgt e ∧ (G.src e = v ∨ G.tgt e = v)),
    SymmetricAlgebra.ι R M (G.label e)

/-- Definitional unfolding of `MomentGraph.gkmEulerClass`. -/
theorem gkmEulerClass_def (G : _root_.AlgebraicGeometry.MomentGraph R M V E) (v : V) :
    gkmEulerClass G v =
      ∏ e ∈ Finset.univ.filter (fun e : E ↦ G.src e ≠ G.tgt e ∧ (G.src e = v ∨ G.tgt e = v)),
        SymmetricAlgebra.ι R M (G.label e) := by rfl

/-- **GKM Thom-Class Compatibility**: for every vertex `v`, the Kronecker delta tuple scaled by
`gkmEulerClass G v` belongs to `G.gkmSubalgebra`. -/
theorem isGKMCompatible_gkmEulerClass_single (G : _root_.AlgebraicGeometry.MomentGraph R M V E)
    (v : V) : G.IsGKMCompatible (Pi.single v (gkmEulerClass G v)) := by
  intro e
  by_cases hloop : G.src e = G.tgt e
  · rw [hloop, sub_self]
    exact dvd_zero _
  · by_cases hinc : G.src e = v ∨ G.tgt e = v
    · have hmem : e ∈ Finset.univ.filter
          (fun e' : E ↦ G.src e' ≠ G.tgt e' ∧ (G.src e' = v ∨ G.tgt e' = v)) := by
        simp [hloop, hinc]
      have hdvd : SymmetricAlgebra.ι R M (G.label e) ∣ gkmEulerClass G v :=
        Finset.dvd_prod_of_mem _ hmem
      rcases hinc with hsrc | htgt
      · have hne : G.tgt e ≠ v := fun h ↦ hloop (hsrc.trans h.symm)
        simp only [hsrc, Pi.single_eq_same, Pi.single_eq_of_ne hne, sub_zero]
        exact hdvd
      · have hne : G.src e ≠ v := fun h ↦ hloop (h.trans htgt.symm)
        simp only [htgt, Pi.single_eq_of_ne hne, Pi.single_eq_same, zero_sub]
        exact hdvd.neg_right
    · push Not at hinc
      simp [Pi.single_eq_of_ne hinc.1, Pi.single_eq_of_ne hinc.2]

/-- Every vertex Euler class `gkmEulerClass G v` belongs to `gkmAxialSubmonoid G`. -/
theorem gkmEulerClass_mem_gkmAxialSubmonoid (G : _root_.AlgebraicGeometry.MomentGraph R M V E)
    (v : V) : gkmEulerClass G v ∈ gkmAxialSubmonoid G := by
  rw [gkmEulerClass_def]
  refine Submonoid.prod_mem _ fun e he ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
  exact Submonoid.subset_closure ⟨e, he.1, rfl⟩

/-- Outgoing equivariant Euler class `Λ_v^+ = ∏_{e : src e ≠ tgt e, src e = v} ι_M(label e)` for
directed opposite-paired GKM moment graphs where each outgoing edge records a tangent weight at
`v`. -/
noncomputable def gkmOutgoingEulerClass (G : _root_.AlgebraicGeometry.MomentGraph R M V E)
    (v : V) : SymmetricAlgebra R M :=
  ∏ e ∈ Finset.univ.filter (fun e : E ↦ G.src e ≠ G.tgt e ∧ G.src e = v),
    SymmetricAlgebra.ι R M (G.label e)

/-- Definitional unfolding of `gkmOutgoingEulerClass`. -/
theorem gkmOutgoingEulerClass_def (G : _root_.AlgebraicGeometry.MomentGraph R M V E) (v : V) :
    gkmOutgoingEulerClass G v =
      ∏ e ∈ Finset.univ.filter (fun e : E ↦ G.src e ≠ G.tgt e ∧ G.src e = v),
        SymmetricAlgebra.ι R M (G.label e) := by rfl

/-- Every outgoing Euler class `gkmOutgoingEulerClass G v` belongs to `gkmAxialSubmonoid G`. -/
theorem gkmOutgoingEulerClass_mem_gkmAxialSubmonoid
    (G : _root_.AlgebraicGeometry.MomentGraph R M V E) (v : V) :
    gkmOutgoingEulerClass G v ∈ gkmAxialSubmonoid G := by
  refine Submonoid.prod_mem _ fun e he ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
  exact Submonoid.subset_closure ⟨e, he.1, rfl⟩

/-- Product of all vertex Euler classes `∏_{v ∈ V} Λ_v` on a finite-vertex moment graph. -/
noncomputable def gkmTotalEulerClass [Fintype V]
    (G : _root_.AlgebraicGeometry.MomentGraph R M V E) : SymmetricAlgebra R M :=
  ∏ v : V, gkmEulerClass G v

/-- Definitional unfolding of `gkmTotalEulerClass`. -/
theorem gkmTotalEulerClass_def [Fintype V]
    (G : _root_.AlgebraicGeometry.MomentGraph R M V E) :
    gkmTotalEulerClass G = ∏ v : V, gkmEulerClass G v := by rfl

/-- `gkmTotalEulerClass G` lies in `gkmAxialSubmonoid G`. -/
theorem gkmTotalEulerClass_mem_gkmAxialSubmonoid [Fintype V]
    (G : _root_.AlgebraicGeometry.MomentGraph R M V E) :
    gkmTotalEulerClass G ∈ gkmAxialSubmonoid G :=
  Submonoid.prod_mem _ fun v _ ↦ gkmEulerClass_mem_gkmAxialSubmonoid G v

/-- **Universal GKM Denominator Theorem**: on a finite moment graph, scaling any arbitrary tuple
`y : V → SymmetricAlgebra R M` by `gkmTotalEulerClass G` lands inside `G.gkmSubalgebra`. -/
theorem isGKMCompatible_gkmTotalEulerClass_smul [Fintype V]
    (G : _root_.AlgebraicGeometry.MomentGraph R M V E) (y : V → SymmetricAlgebra R M) :
    G.IsGKMCompatible (gkmTotalEulerClass G • y) := by
  have hdecomp : gkmTotalEulerClass G • y =
      ∑ v : V, (y v * ∏ u ∈ Finset.univ.erase v, gkmEulerClass G u) •
        Pi.single v (gkmEulerClass G v) := by
    ext w
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [Finset.sum_eq_single w]
    · simp only [Pi.single_eq_same]
      have hprod := Finset.mul_prod_erase Finset.univ (gkmEulerClass G) (Finset.mem_univ w)
      rw [gkmTotalEulerClass, ← hprod]
      ring
    · intro v _ hvw
      simp [Pi.single_eq_of_ne (Ne.symm hvw)]
    · intro hw
      exact absurd (Finset.mem_univ w) hw
  rw [hdecomp]
  exact G.gkmSubalgebra.toSubmodule.sum_mem fun v _ ↦
    G.gkmSubalgebra.toSubmodule.smul_mem _ (isGKMCompatible_gkmEulerClass_single G v)

/-- **Atiyah–Bott–Berline–Vergne (ABBV) Equivariant Residue Functional**
`f ↦ ∑_{v ∈ V} f(v) / Λ_v` valued in `Localization (gkmAxialSubmonoid G)`. -/
noncomputable def gkmABBVResidue [Fintype V]
    (G : _root_.AlgebraicGeometry.MomentGraph R M V E) :
    (V → SymmetricAlgebra R M) →ₗ[SymmetricAlgebra R M] Localization (gkmAxialSubmonoid G) where
  toFun f := ∑ v : V,
    Localization.mk (f v) ⟨gkmEulerClass G v, gkmEulerClass_mem_gkmAxialSubmonoid G v⟩
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [Localization.add_mk_self]
  map_smul' c f := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, Localization.smul_mk, smul_eq_mul]

/-- Evaluation formula for `gkmABBVResidue`. -/
theorem gkmABBVResidue_apply [Fintype V]
    (G : _root_.AlgebraicGeometry.MomentGraph R M V E) (f : V → SymmetricAlgebra R M) :
    gkmABBVResidue G f =
      ∑ v : V,
        Localization.mk (f v) ⟨gkmEulerClass G v, gkmEulerClass_mem_gkmAxialSubmonoid G v⟩ := by
  rfl

/-- **ABBV Thom-Class Reciprocity**: the ABBV residue of `Pi.single v₀ (gkmEulerClass G v₀)` is `1`
in `Localization (gkmAxialSubmonoid G)`. -/
@[simp]
theorem gkmABBVResidue_single_eulerClass [Fintype V]
    (G : _root_.AlgebraicGeometry.MomentGraph R M V E) (v₀ : V) :
    gkmABBVResidue G (Pi.single v₀ (gkmEulerClass G v₀)) = 1 := by
  simp only [gkmABBVResidue, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single v₀]
  · rw [Pi.single_eq_same]
    exact Localization.mk_self ⟨gkmEulerClass G v₀, gkmEulerClass_mem_gkmAxialSubmonoid G v₀⟩
  · intro v _ hvv₀
    rw [Pi.single_eq_of_ne hvv₀, Localization.mk_zero]
  · intro hv₀
    exact absurd (Finset.mem_univ v₀) hv₀

/-- **Directed ABBV Equivariant Residue Functional** `f ↦ ∑_{v ∈ V} f(v) / Λ_v^+` associated to
`gkmOutgoingEulerClass` on an opposite-paired directed GKM graph. -/
noncomputable def gkmOutgoingABBVResidue [Fintype V]
    (G : _root_.AlgebraicGeometry.MomentGraph R M V E) :
    (V → SymmetricAlgebra R M) →ₗ[SymmetricAlgebra R M] Localization (gkmAxialSubmonoid G) where
  toFun f := ∑ v : V,
    Localization.mk (f v)
      ⟨gkmOutgoingEulerClass G v, gkmOutgoingEulerClass_mem_gkmAxialSubmonoid G v⟩
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [Localization.add_mk_self]
  map_smul' c f := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, Localization.smul_mk, smul_eq_mul]

/-- Evaluation formula for `gkmOutgoingABBVResidue`. -/
theorem gkmOutgoingABBVResidue_apply [Fintype V]
    (G : _root_.AlgebraicGeometry.MomentGraph R M V E) (f : V → SymmetricAlgebra R M) :
    gkmOutgoingABBVResidue G f =
      ∑ v : V,
        Localization.mk (f v)
          ⟨gkmOutgoingEulerClass G v, gkmOutgoingEulerClass_mem_gkmAxialSubmonoid G v⟩ := by
  rfl

end FiniteEdges

end GKMLocalizationAndABBV

section OrientedLineMomentGraph

variable (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Oriented `ℙ¹` GKM moment graph with opposite directed edges `0 → 1` of weight `ℓ` and `1 → 0`
of weight `-ℓ`. -/
@[expose]
def orientedLineMomentGraph (ℓ : M) : _root_.AlgebraicGeometry.MomentGraph R M (Fin 2) (Fin 2) where
  src e := e
  tgt e := if e = 0 then 1 else 0
  label e := if e = 0 then ℓ else -ℓ

/-- Source vertex of an edge in `orientedLineMomentGraph R ℓ`. -/
@[simp]
theorem orientedLineMomentGraph_src (ℓ : M) (e : Fin 2) :
    (orientedLineMomentGraph R ℓ).src e = e := rfl

/-- Target vertex of an edge in `orientedLineMomentGraph R ℓ`. -/
@[simp]
theorem orientedLineMomentGraph_tgt (ℓ : M) (e : Fin 2) :
    (orientedLineMomentGraph R ℓ).tgt e = if e = 0 then 1 else 0 := rfl

/-- Axial weight label of an edge in `orientedLineMomentGraph R ℓ`. -/
@[simp]
theorem orientedLineMomentGraph_label (ℓ : M) (e : Fin 2) :
    (orientedLineMomentGraph R ℓ).label e = if e = 0 then ℓ else -ℓ := rfl

/-- The equivariant hyperplane class `(ι_M ℓ, 0)` on `orientedLineMomentGraph R ℓ` is
GKM-compatible. -/
theorem isGKMCompatible_orientedLine_hyperplane (ℓ : M) :
    (orientedLineMomentGraph R ℓ).IsGKMCompatible
      (fun v : Fin 2 ↦ if v = 0 then SymmetricAlgebra.ι R M ℓ else 0) := by
  intro e
  fin_cases e
  · change SymmetricAlgebra.ι R M ℓ ∣ SymmetricAlgebra.ι R M ℓ - 0
    simp
  · change SymmetricAlgebra.ι R M (-ℓ) ∣ 0 - SymmetricAlgebra.ι R M ℓ
    rw [map_neg, zero_sub]

private lemma gkmOutgoingEulerClass_orientedLine_zero (ℓ : M) :
    gkmOutgoingEulerClass (orientedLineMomentGraph R ℓ) 0 = SymmetricAlgebra.ι R M ℓ := by
  have hfilt : Finset.univ.filter
      (fun e : Fin 2 ↦ (orientedLineMomentGraph R ℓ).src e ≠
        (orientedLineMomentGraph R ℓ).tgt e ∧ (orientedLineMomentGraph R ℓ).src e = 0) = {0} := by
    ext e
    rw [Finset.mem_filter, Finset.mem_singleton]
    fin_cases e <;> simp [orientedLineMomentGraph]
  rw [gkmOutgoingEulerClass, hfilt, Finset.prod_singleton]
  rfl

private lemma gkmOutgoingEulerClass_orientedLine_one (ℓ : M) :
    gkmOutgoingEulerClass (orientedLineMomentGraph R ℓ) 1 = -SymmetricAlgebra.ι R M ℓ := by
  have hfilt : Finset.univ.filter
      (fun e : Fin 2 ↦ (orientedLineMomentGraph R ℓ).src e ≠
        (orientedLineMomentGraph R ℓ).tgt e ∧ (orientedLineMomentGraph R ℓ).src e = 1) = {1} := by
    ext e
    rw [Finset.mem_filter, Finset.mem_singleton]
    fin_cases e <;> simp [orientedLineMomentGraph]
  rw [gkmOutgoingEulerClass, hfilt, Finset.prod_singleton]
  change SymmetricAlgebra.ι R M (-ℓ) = -SymmetricAlgebra.ι R M ℓ
  exact map_neg _ ℓ

/-- **ABBV Constant-Class Vanishing on Oriented `ℙ¹`**: `∫_{ℙ¹} 1 = 1/ℓ + 1/(-ℓ) = 0`
unconditionally over any commutative ring `R`. -/
theorem gkmOutgoingABBVResidue_orientedLine_const_one (ℓ : M) :
    gkmOutgoingABBVResidue (orientedLineMomentGraph R ℓ) (fun _ ↦ 1) = 0 := by
  simp only [gkmOutgoingABBVResidue, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two,
    Localization.add_mk, mul_one]
  have hsum : gkmOutgoingEulerClass (orientedLineMomentGraph R ℓ) 0 +
      gkmOutgoingEulerClass (orientedLineMomentGraph R ℓ) 1 = 0 := by
    rw [gkmOutgoingEulerClass_orientedLine_zero, gkmOutgoingEulerClass_orientedLine_one]
    abel
  rw [hsum, Localization.mk_zero]

/-- **ABBV Degree-One Normalization on Oriented `ℙ¹`**: `∫_{ℙ¹} c_1^T(𝒪(1)) = ℓ/ℓ + 0/(-ℓ) = 1`. -/
theorem gkmOutgoingABBVResidue_orientedLine_hyperplane (ℓ : M) :
    gkmOutgoingABBVResidue (orientedLineMomentGraph R ℓ)
      (fun v : Fin 2 ↦ if v = 0 then SymmetricAlgebra.ι R M ℓ else 0) = 1 := by
  let f : Fin 2 → SymmetricAlgebra R M :=
    fun v ↦ if v = 0 then SymmetricAlgebra.ι R M ℓ else 0
  change ∑ v : Fin 2,
    Localization.mk (f v)
      ⟨gkmOutgoingEulerClass (orientedLineMomentGraph R ℓ) v,
        gkmOutgoingEulerClass_mem_gkmAxialSubmonoid (orientedLineMomentGraph R ℓ) v⟩ = 1
  rw [Fin.sum_univ_two]
  have hf0 : f 0 = gkmOutgoingEulerClass (orientedLineMomentGraph R ℓ) 0 :=
    (gkmOutgoingEulerClass_orientedLine_zero (R := R) ℓ).symm
  have hf1 : f 1 = 0 := rfl
  rw [hf0, hf1, Localization.mk_zero, add_zero]
  exact Localization.mk_self
    ⟨gkmOutgoingEulerClass (orientedLineMomentGraph R ℓ) 0,
      gkmOutgoingEulerClass_mem_gkmAxialSubmonoid (orientedLineMomentGraph R ℓ) 0⟩

end OrientedLineMomentGraph

end MomentGraph

end AlgebraicGeometry

end PaperLib

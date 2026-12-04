module

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.RingTheory.PowerSeries.Entire.Eval

import all PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
import PaperLib.AlgebraicGeometry.Analytification.Morphism
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import TauCeti.RingTheory.PowerSeries.Entire.Factorization

/-!
# Non-Archimedean Analytic Maps, $K$-Hyperbolicity, and Irreducibility of Analytic Images

For a field `K` and `N : ℕ`, this module first constructs canonical homogeneous coordinate point
evaluation `projHomogPoint K N v hv : (projectiveSpace K N).Analytification K` for any tuple
`v : Fin (N + 1) → K` with `∃ i, v i ≠ 0`, proves chart independence and projective scaling
invariance, and establishes the Zariski vanishing and nonvanishing criteria for homogeneous
polynomials `Q ∈ K[X₀, …, Xₙ]`.

Over a normed field `K`, for a `Spec K`-morphism `ι : U ⟶ projectiveSpace K N` (geometrically
intended to be an immersion, or more generally a monomorphism, so that `ι.analytificationMap` is
injective), we define non-archimedean analytic maps `IsAnalyticMap ι f`
(`f : K → U.Analytification K`) represented in homogeneous coordinates by entire power series
without common zeros on `K`, together with `K`-hyperbolicity `IsKHyperbolic ι` (constancy of all
analytic maps from `K`). We establish stability under constant maps, morphism and sub-immersion
composition, lifting to open and closed subschemes, and affine-linear reparametrization on `K`.

Using the Baire category theorem, we prove that every complete nontrivially normed field `K` is
uncountable (`uncountable_of_completeSpace`), and deduce that over any complete nontrivially
normed ultrametric field `K`, the Zariski image of any analytic map into a closed subscheme
`X ↪ projectiveSpace K N` cannot split nontrivially across a finite (or countable) union of closed
subsets: its Zariski image and Zariski closure are irreducible and lie inside a single irreducible
component of `X`. Finally, we provide positive and negative hyperbolicity benchmarks on `Spec K`,
`ℙ⁰_K`, `ℙⁿ⁺¹_K`, `𝔸¹_K ↪ ℙ¹_K`, and `𝔾ₘ = ℙ¹_K \ {0, ∞} ↪ ℙ¹_K` (including over `ℚ_[p]` and
`ℂ_[p]` for any prime `p`, and concretely for `p = 2`).

## Main definitions

- `PaperLib.AlgebraicGeometry.projHomogPoint`: homogeneous coordinate point `[v₀ : … : vₙ]` in
  `(projectiveSpace K N).Analytification K`.
- `PaperLib.AlgebraicGeometry.projectiveSpacePolyBasicOpen`,
  `PaperLib.AlgebraicGeometry.projectiveSpaceZeroLocus`: Zariski basic open `D₊(Q)` and zero
  locus `V₊(s)` on `projectiveSpace K N`.
- `PaperLib.AlgebraicGeometry.IsAnalyticMap`, `PaperLib.AlgebraicGeometry.IsKHyperbolic`:
  non-archimedean analytic maps `K → U.Analytification K` and `K`-hyperbolicity.

## Main results

- `PaperLib.AlgebraicGeometry.projHomogPoint_eq_chartEmbedding`,
  `PaperLib.AlgebraicGeometry.projHomogPoint_insertNth_one`,
  `PaperLib.AlgebraicGeometry.projHomogPoint_eq_iff`,
  `PaperLib.AlgebraicGeometry.projHomogPoint_smul`,
  `PaperLib.AlgebraicGeometry.projHomogPoint_congr`: chart independence, chart normalization,
  scalar equivalence, and congruence for `projHomogPoint`.
- `PaperLib.AlgebraicGeometry.toScheme_projHomogPoint_mem_projectiveSpaceBasicOpen_iff`,
  `PaperLib.AlgebraicGeometry.toScheme_projHomogPoint_mem_polyBasicOpen_iff`,
  `PaperLib.AlgebraicGeometry.toScheme_projHomogPoint_mem_zeroLocus_singleton_iff`,
  `PaperLib.AlgebraicGeometry.toScheme_projHomogPoint_mem_isClosed_iff`: Zariski basic-open,
  zero-locus, and closed-subset criteria for `projHomogPoint`.
- `PaperLib.AlgebraicGeometry.isAnalyticMap_const`,
  `PaperLib.AlgebraicGeometry.isAnalyticMap_comp_iff`,
  `PaperLib.AlgebraicGeometry.IsAnalyticMap.comp`,
  `PaperLib.AlgebraicGeometry.IsAnalyticMap.comp_affineLinear`,
  `PaperLib.AlgebraicGeometry.IsAnalyticMap.exists_lift_of_isOpenImmersion`,
  `PaperLib.AlgebraicGeometry.IsAnalyticMap.exists_lift_of_isClosedImmersion`: permanence and
  open/closed subscheme lifting for non-archimedean analytic maps.
- `PaperLib.AlgebraicGeometry.isKHyperbolic_iff_analytificationMap_const`,
  `PaperLib.AlgebraicGeometry.IsKHyperbolic.of_comp`,
  `PaperLib.AlgebraicGeometry.isKHyperbolic_iso_comp_iff`: characterization of `K`-hyperbolicity
  for monomorphisms/immersions and inheritance along monomorphisms and isomorphisms over `Spec K`.
- `PaperLib.AlgebraicGeometry.uncountable_of_completeSpace`: uncountability of complete
  nontrivially normed fields via Baire category.
- `PaperLib.AlgebraicGeometry.IsAnalyticMap.exists_forall_toScheme_mem_of_countable_isClosed`,
  `PaperLib.AlgebraicGeometry.IsAnalyticMap.exists_forall_toScheme_mem_of_isClosed`,
  `PaperLib.AlgebraicGeometry.IsAnalyticMap.exists_forall_toScheme_mem_closeds`,
  `PaperLib.AlgebraicGeometry.IsAnalyticMap.exists_forall_toScheme_mem_of_subset_iUnion_isClosed`,
  `PaperLib.AlgebraicGeometry.IsAnalyticMap.isIrreducible_range_toScheme`,
  `PaperLib.AlgebraicGeometry.IsAnalyticMap.isIrreducible_closure_range_toScheme`,
  `PaperLib.AlgebraicGeometry.IsAnalyticMap.exists_mem_irreducibleComponents_subset_closure_range`,
  `PaperLib.AlgebraicGeometry.IsAnalyticMap.nontrivial_closure_range_toScheme_of_ne`:
  irreducibility and component containment of Zariski analytic images.
- `PaperLib.AlgebraicGeometry.isKHyperbolic_spec_hom`,
  `PaperLib.AlgebraicGeometry.not_isKHyperbolic_projectiveSpace_succ`,
  `PaperLib.AlgebraicGeometry.not_isKHyperbolic_projectiveLine_padic_prime`,
  `PaperLib.AlgebraicGeometry.not_isKHyperbolic_projectiveLine_padic`,
  `PaperLib.AlgebraicGeometry.not_isKHyperbolic_projectiveLineChart`,
  `PaperLib.AlgebraicGeometry.isKHyperbolic_puncturedProjectiveLine`,
  `PaperLib.AlgebraicGeometry.isKHyperbolic_puncturedProjectiveLine_padicComplex_prime`,
  `PaperLib.AlgebraicGeometry.isKHyperbolic_puncturedProjectiveLine_padicComplex`: positive and
  negative `K`-hyperbolicity witnesses.

## References

- V. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*, AMS (2012),
  DOI `10.1090/surv/033`.
- S. Bosch, U. Güntzer, R. Remmert, *Non-Archimedean Analysis*, Springer (1984),
  DOI `10.1007/978-3-642-52229-1`.
- W. Cherry, *Non-Archimedean analytic curves in Abelian varieties*, Math. Ann. **300** (1994),
  393–404, DOI `10.1007/bf01450493`.
- W. Cherry, Z. Ye, *Non-Archimedean Nevanlinna theory in several variables and the
  non-Archimedean Nevanlinna inverse problem*, Trans. AMS **349** (1997), 5043–5071,
  DOI `10.1090/s0002-9947-97-01874-6`.
- A. M. Robert, *A Course in $p$-adic Analysis*, Springer (2000),
  DOI `10.1007/978-1-4757-3254-2`.
-/

public section

open CategoryTheory Opposite TopologicalSpace Topology HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

local notation3 "botHomIdeal" K:arg n:arg =>
  (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))

universe u

namespace PaperLib.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-! ### Section 1: Homogeneous coordinate point evaluation on `projectiveSpace K N` -/

section ProjHomogPoint

private theorem insertNth_one_removeNth_inv_smul {K : Type u} [Field K] {N : ℕ}
    {v : Fin (N + 1) → K} {i : Fin (N + 1)} (hi : v i ≠ 0) :
    Fin.insertNth (α := fun _ ↦ K) i 1 (Fin.removeNth i ((v i)⁻¹ • v)) = (v i)⁻¹ • v :=
  funext <| Fin.succAboveCases i (by simp [inv_mul_cancel₀ hi]) (fun _ ↦ by simp [Fin.removeNth])

/-- Evaluates a nonzero homogeneous coordinate tuple `v : Fin (N + 1) → K` (`∃ i, v i ≠ 0`) to its
canonical `K`-point `[v₀ : … : vₙ]` in `(projectiveSpace K N).Analytification K`. -/
noncomputable def projHomogPoint (K : Type u) [Field K] (N : ℕ) (v : Fin (N + 1) → K)
    (hv : ∃ i, v i ≠ 0) : (projectiveSpace K N).Analytification K :=
  projectiveSpaceChartEmbedding K N hv.choose (Fin.removeNth hv.choose ((v hv.choose)⁻¹ • v))

/-- Definitional unfolding of `projHomogPoint K N v hv` via `projectiveSpaceChartEmbedding` at the
chosen nonvanishing coordinate `hv.choose`. -/
theorem projHomogPoint_def (K : Type u) [Field K] (N : ℕ) (v : Fin (N + 1) → K)
    (hv : ∃ i, v i ≠ 0) :
    projHomogPoint K N v hv =
      projectiveSpaceChartEmbedding K N hv.choose
        (Fin.removeNth hv.choose ((v hv.choose)⁻¹ • v)) := by rfl

section Field

variable {K : Type u} [Field K] {N : ℕ}

/-- Congruence of `projHomogPoint` with respect to equality of coordinate tuples and proofs of
nonvanishing. -/
theorem projHomogPoint_congr {u v : Fin (N + 1) → K} (h : u = v)
    (hu : ∃ i, u i ≠ 0) (hv : ∃ i, v i ≠ 0) :
    projHomogPoint K N u hu = projHomogPoint K N v hv := by
  subst h; rfl

/-- `projHomogPoint K N v hv` agrees with `projectiveSpaceChartEmbedding K N i` of the normalized
ratios `Fin.removeNth i ((v i)⁻¹ • v)` on every chart `i` where `v i ≠ 0`. -/
theorem projHomogPoint_eq_chartEmbedding {v : Fin (N + 1) → K} (hv : ∃ i, v i ≠ 0)
    {i : Fin (N + 1)} (hi : v i ≠ 0) :
    projHomogPoint K N v hv =
      projectiveSpaceChartEmbedding K N i (Fin.removeNth i ((v i)⁻¹ • v)) := by
  rw [projHomogPoint_def, projectiveSpaceChartEmbedding_eq_iff]
  refine ⟨(v hv.choose)⁻¹ * v i, mul_ne_zero (inv_ne_zero hv.choose_spec) hi, ?_⟩
  rw [insertNth_one_removeNth_inv_smul hv.choose_spec, insertNth_one_removeNth_inv_smul hi,
    smul_smul, mul_assoc, mul_inv_cancel₀ hi, mul_one]

/-- On a tuple `Fin.insertNth i 1 w` normalized to `1` in slot `i`, `projHomogPoint` recovers
`projectiveSpaceChartEmbedding K N i w`. -/
@[simp, grind =]
theorem projHomogPoint_insertNth_one (i : Fin (N + 1)) (w : Fin N → K)
    (hw : ∃ k, Fin.insertNth (α := fun _ ↦ K) i 1 w k ≠ 0) :
    projHomogPoint K N (Fin.insertNth (α := fun _ ↦ K) i 1 w) hw =
      projectiveSpaceChartEmbedding K N i w := by
  rw [projHomogPoint_eq_chartEmbedding hw (i := i) (by simp)]
  simp

/-- Two nonzero homogeneous tuples define the same point of
`(projectiveSpace K N).Analytification K` if and only if they differ by a nonzero scalar in `K`. -/
theorem projHomogPoint_eq_iff {v u : Fin (N + 1) → K} {hv : ∃ i, v i ≠ 0} {hu : ∃ i, u i ≠ 0} :
    projHomogPoint K N v hv = projHomogPoint K N u hu ↔
      ∃ c : K, c ≠ 0 ∧ v = c • u := by
  let i₀ := hv.choose
  let j₀ := hu.choose
  have hi₀ : v i₀ ≠ 0 := hv.choose_spec
  have hj₀ : u j₀ ≠ 0 := hu.choose_spec
  rw [projHomogPoint_def, projHomogPoint_def, projectiveSpaceChartEmbedding_eq_iff,
    insertNth_one_removeNth_inv_smul hi₀, insertNth_one_removeNth_inv_smul hj₀]
  constructor
  · rintro ⟨c, hc0, hrel⟩
    refine ⟨v i₀ * c * (u j₀)⁻¹, mul_ne_zero (mul_ne_zero hi₀ hc0) (inv_ne_zero hj₀), ?_⟩
    calc v = v i₀ • ((v i₀)⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hi₀, one_smul]
      _ = v i₀ • (c • ((u j₀)⁻¹ • u)) := congrArg (v i₀ • ·) hrel
      _ = (v i₀ * c * (u j₀)⁻¹) • u := by rw [smul_smul, smul_smul, mul_assoc]
  · rintro ⟨c, hc0, hvu⟩
    refine ⟨(v i₀)⁻¹ * c * u j₀, mul_ne_zero (mul_ne_zero (inv_ne_zero hi₀) hc0) hj₀, ?_⟩
    calc (v i₀)⁻¹ • v = (v i₀)⁻¹ • (c • u) := congrArg ((v i₀)⁻¹ • ·) hvu
      _ = ((v i₀)⁻¹ * c * u j₀) • ((u j₀)⁻¹ • u) := by
        rw [smul_smul, smul_smul, mul_assoc, mul_assoc, mul_inv_cancel₀ hj₀, mul_one]

/-- Rescaling a nonzero homogeneous tuple `v` by a nonzero scalar `c : K` leaves `projHomogPoint`
unchanged. -/
theorem projHomogPoint_smul {c : K} (hc : c ≠ 0) {v : Fin (N + 1) → K}
    (hv : ∃ i, v i ≠ 0) (hcv : ∃ i, (c • v) i ≠ 0) :
    projHomogPoint K N (c • v) hcv = projHomogPoint K N v hv :=
  projHomogPoint_eq_iff.mpr ⟨c, hc, rfl⟩

/-- Every `K`-point of `projectiveSpace K N` over a field `K` is represented by some nonzero
homogeneous coordinate tuple via `projHomogPoint`. -/
theorem exists_projHomogPoint_eq (p : (projectiveSpace K N).Analytification K) :
    ∃ (v : Fin (N + 1) → K) (hv : ∃ i, v i ≠ 0), projHomogPoint K N v hv = p := by
  have hmem : p ∈ ⋃ i : Fin (N + 1), Set.range (projectiveSpaceChartEmbedding K N i) := by
    rw [iUnion_range_projectiveSpaceChartEmbedding]
    exact Set.mem_univ p
  obtain ⟨i, w, rfl⟩ := Set.mem_iUnion.mp hmem
  exact ⟨Fin.insertNth (α := fun _ ↦ K) i 1 w, ⟨i, by simp⟩,
    projHomogPoint_insertNth_one i w ⟨i, by simp⟩⟩

/-- The underlying Zariski point of `projHomogPoint K N v hv` lies in the `k`-th standard affine
open `projectiveSpaceBasicOpen K N k` if and only if `v k ≠ 0`. -/
@[simp, grind =]
theorem toScheme_projHomogPoint_mem_projectiveSpaceBasicOpen_iff {v : Fin (N + 1) → K}
    (hv : ∃ i, v i ≠ 0) (k : Fin (N + 1)) :
    (projHomogPoint K N v hv).toScheme ∈ projectiveSpaceBasicOpen K N k ↔ v k ≠ 0 := by
  have hrange :
      (projHomogPoint K N v hv).toScheme ∈ projectiveSpaceBasicOpen K N k ↔
        projHomogPoint K N v hv ∈ Set.range (projectiveSpaceChartEmbedding K N k) := by
    rw [range_projectiveSpaceChartEmbedding, Set.mem_ofPred_eq]
  rw [hrange, projHomogPoint_def, projectiveSpaceChartEmbedding_mem_range_iff,
    insertNth_one_removeNth_inv_smul hv.choose_spec, Pi.smul_apply, smul_eq_mul,
    mul_ne_zero_iff, and_iff_right (inv_ne_zero hv.choose_spec)]

end Field

/-- The Zariski basic open `D₊(Q)` on `projectiveSpace K N` associated to a polynomial
`Q ∈ K[X₀, …, Xₙ]`. -/
noncomputable def projectiveSpacePolyBasicOpen (K : Type u) [CommRing K] (N : ℕ)
    (Q : MvPolynomial (Fin (N + 1)) K) : (projectiveSpace K N).Opens :=
  Proj.basicOpen (botHomIdeal K N).quotientGrading
    (Ideal.Quotient.mk (botHomIdeal K N).toIdeal Q)

/-- Definitional unfolding of `projectiveSpacePolyBasicOpen K N Q` as `Proj.basicOpen`. -/
theorem projectiveSpacePolyBasicOpen_def (K : Type u) [CommRing K] (N : ℕ)
    (Q : MvPolynomial (Fin (N + 1)) K) :
    projectiveSpacePolyBasicOpen K N Q =
      Proj.basicOpen (botHomIdeal K N).quotientGrading
        (Ideal.Quotient.mk (botHomIdeal K N).toIdeal Q) := by rfl

/-- At the `i`-th coordinate variable `X i`, `projectiveSpacePolyBasicOpen` agrees with
`projectiveSpaceBasicOpen`. -/
@[simp, grind =]
theorem projectiveSpacePolyBasicOpen_X (K : Type u) [CommRing K] (N : ℕ) (i : Fin (N + 1)) :
    projectiveSpacePolyBasicOpen K N (MvPolynomial.X i) =
      projectiveSpaceBasicOpen K N i := by rfl

/-- The Zariski zero locus `V₊(s) ⊆ projectiveSpace K N` cut out by a set `s` of polynomials in
`K[X₀, …, Xₙ]`. -/
noncomputable def projectiveSpaceZeroLocus (K : Type u) [CommRing K] (N : ℕ)
    (s : Set (MvPolynomial (Fin (N + 1)) K)) : Set (projectiveSpace K N) :=
  ProjectiveSpectrum.zeroLocus (botHomIdeal K N).quotientGrading
    (Ideal.Quotient.mk (botHomIdeal K N).toIdeal '' s)

/-- Definitional unfolding of `projectiveSpaceZeroLocus K N s` as `ProjectiveSpectrum.zeroLocus`. -/
theorem projectiveSpaceZeroLocus_def (K : Type u) [CommRing K] (N : ℕ)
    (s : Set (MvPolynomial (Fin (N + 1)) K)) :
    projectiveSpaceZeroLocus K N s =
      ProjectiveSpectrum.zeroLocus (botHomIdeal K N).quotientGrading
        (Ideal.Quotient.mk (botHomIdeal K N).toIdeal '' s) := by rfl

/-- Every `projectiveSpaceZeroLocus K N s` is Zariski closed in `projectiveSpace K N`. -/
theorem isClosed_projectiveSpaceZeroLocus (K : Type u) [CommRing K] (N : ℕ)
    (s : Set (MvPolynomial (Fin (N + 1)) K)) :
    IsClosed (projectiveSpaceZeroLocus K N s) :=
  ProjectiveSpectrum.isClosed_zeroLocus (botHomIdeal K N).quotientGrading _

private theorem mem_zeroLocus_singleton_iff_mk_mem {K : Type u} [CommRing K] {N : ℕ}
    {Q : MvPolynomial (Fin (N + 1)) K} {x : projectiveSpace K N} :
    x ∈ projectiveSpaceZeroLocus K N {Q} ↔
      Ideal.Quotient.mk (botHomIdeal K N).toIdeal Q ∈
        (x : ProjectiveSpectrum (botHomIdeal K N).quotientGrading).asHomogeneousIdeal := by
  let xSpec : ProjectiveSpectrum (botHomIdeal K N).quotientGrading := x
  change xSpec ∈ ProjectiveSpectrum.zeroLocus (botHomIdeal K N).quotientGrading
    (Ideal.Quotient.mk (botHomIdeal K N).toIdeal '' {Q}) ↔ _
  rw [Set.image_singleton, ProjectiveSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  rfl

/-- On `projectiveSpace K N`, the singleton zero locus `projectiveSpaceZeroLocus K N {Q}` is the
complement of `projectiveSpacePolyBasicOpen K N Q`. -/
theorem mem_projectiveSpaceZeroLocus_singleton_iff {K : Type u} [CommRing K] {N : ℕ}
    {Q : MvPolynomial (Fin (N + 1)) K} {x : projectiveSpace K N} :
    x ∈ projectiveSpaceZeroLocus K N {Q} ↔ x ∉ projectiveSpacePolyBasicOpen K N Q := by
  let xProj : Proj (botHomIdeal K N).quotientGrading := x
  have h2 : x ∉ projectiveSpacePolyBasicOpen K N Q ↔
      Ideal.Quotient.mk (botHomIdeal K N).toIdeal Q ∈ xProj.asHomogeneousIdeal := by
    change xProj ∉ Proj.basicOpen (botHomIdeal K N).quotientGrading
      (Ideal.Quotient.mk (botHomIdeal K N).toIdeal Q) ↔ _
    rw [Proj.mem_basicOpen, not_not]
  exact mem_zeroLocus_singleton_iff_mk_mem.trans h2.symm

section ZariskiCriteria

variable {K : Type u} [Field K] {N : ℕ}

private theorem chartEmbedding_toScheme_mem_polyBasicOpen_iff
    (i : Fin (N + 1)) (w : Fin N → K) {d : ℕ} (hd : 0 < d)
    {Q : MvPolynomial (Fin (N + 1)) K} (hQ : Q.IsHomogeneous d) :
    (projectiveSpaceChartEmbedding K N i w).toScheme ∈ projectiveSpacePolyBasicOpen K N Q ↔
      MvPolynomial.aeval (Fin.insertNth (α := fun _ ↦ K) i 1 w) Q ≠ 0 := by
  let I := botHomIdeal K N
  let z := Fin.insertNth (α := fun _ ↦ K) i 1 w
  have hQ_mem : Ideal.Quotient.mk I.toIdeal Q ∈ I.quotientGrading d :=
    TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
      ((MvPolynomial.mem_homogeneousSubmodule d Q).mpr hQ)
  rw [← Scheme.Analytification.preimage_eq_top_iff_toScheme_mem]
  have hhom := projectiveSpaceChartEmbedding_hom K N i w
  let fProj : Spec (.of K) ⟶ Proj I.quotientGrading :=
    Spec.map (CommRingCat.ofHom
      (Away.lift I.quotientGrading (quotientEvalRingHom K N z)
        (isUnit_quotientEvalRingHom_self K N i w))) ≫
      Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))
        (I.mk_X_mem_quotientGrading i) Nat.one_pos
  have hf :
      (projectiveSpaceChartEmbedding K N i w).hom ⁻¹ᵁ projectiveSpacePolyBasicOpen K N Q =
        fProj ⁻¹ᵁ Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal Q) := by
    rw [hhom]; rfl
  rw [hf]
  dsimp only [fProj]
  rw [Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen _ (I.mk_X_mem_quotientGrading i) Nat.one_pos hQ_mem hd,
    SpecMap_preimage_basicOpen]
  let φ := Away.lift I.quotientGrading (quotientEvalRingHom K N z)
    (isUnit_quotientEvalRingHom_self K N i w)
  have hval :
      φ (Away.isLocalizationElem (I.mk_X_mem_quotientGrading i) hQ_mem) =
        MvPolynomial.aeval z Q := by
    have hu : (isUnit_quotientEvalRingHom_self K N i w).unit = 1 :=
      Units.ext (by
        rw [IsUnit.unit_spec, quotientEvalRingHom_mk, MvPolynomial.aeval_X,
          Fin.insertNth_apply_same, Units.val_one])
    change Away.lift I.quotientGrading _ _
      (Away.mk I.quotientGrading (I.mk_X_mem_quotientGrading i) d
        (Ideal.Quotient.mk I.toIdeal Q ^ 1) _) = _
    rw [Away.lift_mk, pow_one, quotientEvalRingHom_mk, hu, one_pow, inv_one, Units.val_one, mul_one]
  change (PrimeSpectrum.basicOpen (φ _) : Opens (PrimeSpectrum K)) = ⊤ ↔ _
  rw [hval, ← top_le_iff]
  refine ⟨fun h ↦ ?_, fun h q _ ↦ ?_⟩
  · have hmem : IsLocalRing.closedPoint K ∈ PrimeSpectrum.basicOpen (MvPolynomial.aeval z Q) :=
      h trivial
    rw [PrimeSpectrum.mem_basicOpen] at hmem
    exact isUnit_iff_ne_zero.mp (IsLocalRing.notMem_maximalIdeal.mp hmem)
  · rw [PrimeSpectrum.mem_basicOpen]
    exact fun h0 ↦ q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h0 (isUnit_iff_ne_zero.mpr h))

/-- For any homogeneous polynomial `Q ∈ K[X₀, …, Xₙ]` of degree `d`, the underlying Zariski point
of `projHomogPoint K N v hv` belongs to the basic open `projectiveSpacePolyBasicOpen K N Q`
(`D₊(Q)`) if and only if `MvPolynomial.aeval v Q ≠ 0`. -/
theorem toScheme_projHomogPoint_mem_polyBasicOpen_iff {d : ℕ}
    {v : Fin (N + 1) → K} (hv : ∃ i, v i ≠ 0)
    {Q : MvPolynomial (Fin (N + 1)) K} (hQ : Q.IsHomogeneous d) :
    (projHomogPoint K N v hv).toScheme ∈ projectiveSpacePolyBasicOpen K N Q ↔
      MvPolynomial.aeval v Q ≠ 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
      MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hQ
    let c : K := Q.coeff 0
    have hQc : Q = MvPolynomial.C c := hQ
    rw [hQc, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    let x : Proj (botHomIdeal K N).quotientGrading := (projHomogPoint K N v hv).toScheme
    change x ∈ Proj.basicOpen (botHomIdeal K N).quotientGrading
      (Ideal.Quotient.mk (botHomIdeal K N).toIdeal (MvPolynomial.C c)) ↔ c ≠ 0
    by_cases hc : c = 0
    · rw [hc]
      simp [Proj.basicOpen_zero]
    · refine ⟨fun _ ↦ hc, fun _ ↦ ?_⟩
      rw [Proj.mem_basicOpen]
      intro hmem
      have hunit : IsUnit (Ideal.Quotient.mk (botHomIdeal K N).toIdeal (MvPolynomial.C c)) :=
        ((Ideal.Quotient.mk (botHomIdeal K N).toIdeal).comp MvPolynomial.C).isUnit_map
          (isUnit_iff_ne_zero.mpr hc)
      exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hunit)
  · rw [projHomogPoint_def, chartEmbedding_toScheme_mem_polyBasicOpen_iff _ _ hd hQ,
      insertNth_one_removeNth_inv_smul hv.choose_spec, hQ.aeval_smul, smul_eq_mul,
      mul_ne_zero_iff, and_iff_right (pow_ne_zero d (inv_ne_zero hv.choose_spec))]

/-- For any homogeneous polynomial `Q ∈ K[X₀, …, Xₙ]` of degree `d`, the underlying Zariski point
of `projHomogPoint K N v hv` belongs to the zero locus `projectiveSpaceZeroLocus K N {Q}` (`V₊(Q)`)
if and only if `MvPolynomial.aeval v Q = 0`. -/
theorem toScheme_projHomogPoint_mem_zeroLocus_singleton_iff {d : ℕ}
    {v : Fin (N + 1) → K} (hv : ∃ i, v i ≠ 0)
    {Q : MvPolynomial (Fin (N + 1)) K} (hQ : Q.IsHomogeneous d) :
    (projHomogPoint K N v hv).toScheme ∈ projectiveSpaceZeroLocus K N {Q} ↔
      MvPolynomial.aeval v Q = 0 := by
  rw [mem_projectiveSpaceZeroLocus_singleton_iff,
    (toScheme_projHomogPoint_mem_polyBasicOpen_iff hv hQ).not, not_not]

/-- Zariski closed-subset membership criterion for `projHomogPoint`: for any closed subset
`S : Set (projectiveSpace K N)`, `(projHomogPoint K N v hv).toScheme ∈ S` if and only if
`MvPolynomial.aeval v Q = 0` for every homogeneous polynomial `Q` whose zero locus contains `S`. -/
theorem toScheme_projHomogPoint_mem_isClosed_iff
    {S : Set (projectiveSpace K N)} (hS : IsClosed S)
    {v : Fin (N + 1) → K} (hv : ∃ i, v i ≠ 0) :
    (projHomogPoint K N v hv).toScheme ∈ S ↔
      ∀ (d : ℕ) (Q : MvPolynomial (Fin (N + 1)) K), Q.IsHomogeneous d →
        S ⊆ projectiveSpaceZeroLocus K N {Q} →
        MvPolynomial.aeval v Q = 0 := by
  let I := botHomIdeal K N
  let S' : Set (ProjectiveSpectrum I.quotientGrading) := S
  have hS' : IsClosed S' := hS
  let x : ProjectiveSpectrum I.quotientGrading := (projHomogPoint K N v hv).toScheme
  have hS_eq : S' = ProjectiveSpectrum.zeroLocus I.quotientGrading
      (ProjectiveSpectrum.vanishingIdeal S' : Set _) := by
    rw [ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure, hS'.closure_eq]
  constructor
  · intro hp d Q hQ hsub
    exact (toScheme_projHomogPoint_mem_zeroLocus_singleton_iff hv hQ).mp (hsub hp)
  · classical
    intro hvan
    change x ∈ S'
    rw [hS_eq, ProjectiveSpectrum.mem_zeroLocus]
    intro a ha
    have ha_van : a ∈ ProjectiveSpectrum.vanishingIdeal S' := ha
    rw [← DirectSum.sum_support_decompose I.quotientGrading a]
    refine x.asHomogeneousIdeal.toIdeal.sum_mem fun d _ ↦ ?_
    have hd_van : (DirectSum.decompose I.quotientGrading a d).1 ∈
        ProjectiveSpectrum.vanishingIdeal S' :=
      (ProjectiveSpectrum.vanishingIdeal S').isHomogeneous d ha_van
    obtain ⟨Q, hQ_sub, hQ_mk⟩ :=
      (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp
        (DirectSum.decompose I.quotientGrading a d).2
    have hQ : Q.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d Q).mp hQ_sub
    change (DirectSum.decompose I.quotientGrading a d).1 ∈ x.asHomogeneousIdeal.toIdeal
    rw [← hQ_mk]
    have hsubQ : S ⊆ projectiveSpaceZeroLocus K N {Q} := fun y hy ↦
      mem_zeroLocus_singleton_iff_mk_mem.mpr
        (hQ_mk ▸ (ProjectiveSpectrum.mem_vanishingIdeal S' _).mp hd_van y hy)
    exact mem_zeroLocus_singleton_iff_mk_mem.mp
      ((toScheme_projHomogPoint_mem_zeroLocus_singleton_iff hv hQ).mpr (hvan d Q hQ hsubQ))

end ZariskiCriteria

end ProjHomogPoint

/-! ### Section 2: Non-archimedean analytic maps and `K`-hyperbolicity -/

section AnalyticMaps

section NormedField

variable {K : Type u} [NormedField K] {N : ℕ} {U : Scheme.{u}} [Scheme.Over U (Spec (.of K))]

/-- A map `f : K → U.Analytification K` into a `Spec K`-scheme `U` equipped with a morphism
`ι : U ⟶ projectiveSpace K N` over `Spec K` is *analytic* (`\label{def:nac-analytic-map}`(i)) if
there exist entire power series `F₀, …, Fₙ ∈ K⟦X⟧` without common zeros on `K` such that
`ι.analytificationMap (f z) = [F₀(z) : … : Fₙ(z)]` for every `z : K`. -/
def IsAnalyticMap (ι : U ⟶ projectiveSpace K N) [Scheme.Hom.IsOver ι (Spec (.of K))]
    (f : K → U.Analytification K) : Prop :=
  ∃ (F : Fin (N + 1) → PowerSeries K) (_ : ∀ i, (F i).IsEntire)
    (hz : ∀ z : K, ∃ i, (F i).evalAt z ≠ 0),
    ∀ z : K, ι.analytificationMap (f z) = projHomogPoint K N (fun i ↦ (F i).evalAt z) (hz z)

/-- Definitional unfolding of `IsAnalyticMap ι f`. -/
theorem isAnalyticMap_def (ι : U ⟶ projectiveSpace K N) [Scheme.Hom.IsOver ι (Spec (.of K))]
    (f : K → U.Analytification K) :
    IsAnalyticMap ι f =
      (∃ (F : Fin (N + 1) → PowerSeries K) (_ : ∀ i, (F i).IsEntire)
        (hz : ∀ z : K, ∃ i, (F i).evalAt z ≠ 0),
        ∀ z : K, ι.analytificationMap (f z) =
          projHomogPoint K N (fun i ↦ (F i).evalAt z) (hz z)) := by rfl

/-- Logical characterization of `IsAnalyticMap ι f` by a tuple of entire series without common
zeros on `K`. -/
theorem isAnalyticMap_iff {ι : U ⟶ projectiveSpace K N} [Scheme.Hom.IsOver ι (Spec (.of K))]
    {f : K → U.Analytification K} :
    IsAnalyticMap ι f ↔
      ∃ (F : Fin (N + 1) → PowerSeries K) (_ : ∀ i, (F i).IsEntire)
        (hz : ∀ z : K, ∃ i, (F i).evalAt z ≠ 0),
        ∀ z : K, ι.analytificationMap (f z) =
          projHomogPoint K N (fun i ↦ (F i).evalAt z) (hz z) := Iff.rfl

/-- Every constant map `z ↦ y` into `U.Analytification K` is analytic. -/
@[simp]
theorem isAnalyticMap_const (ι : U ⟶ projectiveSpace K N) [Scheme.Hom.IsOver ι (Spec (.of K))]
    (y : U.Analytification K) :
    IsAnalyticMap ι (fun _ : K ↦ y) := by
  obtain ⟨v, hv, hvy⟩ := exists_projHomogPoint_eq (ι.analytificationMap y)
  have hz : ∀ z : K, ∃ i, (PowerSeries.C (v i)).evalAt z ≠ 0 := fun _ ↦
    let ⟨i, hi⟩ := hv; ⟨i, by simpa using hi⟩
  refine ⟨fun i ↦ PowerSeries.C (v i), fun i ↦ PowerSeries.isEntire_C (v i), hz, fun z ↦ ?_⟩
  rw [← hvy]
  refine (projHomogPoint_congr ?_ (hz z) hv).symm
  ext i; simp

/-- A map `f' : K → U'.Analytification K` is analytic with respect to a composite morphism
`g ≫ ι : U' ⟶ projectiveSpace K N` over `Spec K` if and only if `z ↦ g.analytificationMap (f' z)`
is analytic with respect to `ι`. -/
@[simp, grind =]
theorem isAnalyticMap_comp_iff {U' : Scheme.{u}} [Scheme.Over U' (Spec (.of K))]
    (g : U' ⟶ U) [Scheme.Hom.IsOver g (Spec (.of K))]
    (ι : U ⟶ projectiveSpace K N) [Scheme.Hom.IsOver ι (Spec (.of K))]
    (f' : K → U'.Analytification K) :
    IsAnalyticMap (g ≫ ι) f' ↔ IsAnalyticMap ι (fun z ↦ g.analytificationMap (f' z)) := by
  simp only [isAnalyticMap_iff, Scheme.Hom.analytificationMap_comp]

/-- Postcomposition with any `Spec K`-morphism `g : U' ⟶ U` pushes an analytic map for `g ≫ ι`
forward to an analytic map for `ι`. -/
theorem IsAnalyticMap.comp {U' : Scheme.{u}} [Scheme.Over U' (Spec (.of K))]
    (g : U' ⟶ U) [Scheme.Hom.IsOver g (Spec (.of K))]
    {ι : U ⟶ projectiveSpace K N} [Scheme.Hom.IsOver ι (Spec (.of K))]
    {f' : K → U'.Analytification K} (hf' : IsAnalyticMap (g ≫ ι) f') :
    IsAnalyticMap ι (fun z ↦ g.analytificationMap (f' z)) :=
  (isAnalyticMap_comp_iff g ι f').mp hf'

/-- Any analytic map `f : K → U.Analytification K` whose Zariski image lies inside the open range
of an open immersion `j : U' ⟶ U` over `Spec K` lifts to an analytic map into
`U'.Analytification K`. -/
theorem IsAnalyticMap.exists_lift_of_isOpenImmersion {U' : Scheme.{u}}
    [Scheme.Over U' (Spec (.of K))] (j : U' ⟶ U) [IsOpenImmersion j]
    [Scheme.Hom.IsOver j (Spec (.of K))] {ι : U ⟶ projectiveSpace K N}
    [Scheme.Hom.IsOver ι (Spec (.of K))] {f : K → U.Analytification K} (hf : IsAnalyticMap ι f)
    (hmem : ∀ z : K, (f z).toScheme ∈ j.opensRange) :
    ∃ f' : K → U'.Analytification K,
      IsAnalyticMap (j ≫ ι) f' ∧ ∀ z : K, j.analytificationMap (f' z) = f z := by
  have hrange : ∀ z : K, ∃ q : U'.Analytification K, j.analytificationMap q = f z := fun z ↦ by
    rw [← Set.mem_range, j.range_analytificationMap_of_isOpenImmersion]; exact hmem z
  choose f' hf' using hrange
  refine ⟨f', ?_, hf'⟩
  rwa [isAnalyticMap_comp_iff, show (fun z ↦ j.analytificationMap (f' z)) = f from funext hf']

/-- Any analytic map `f : K → U.Analytification K` whose Zariski image lies inside the range of a
closed immersion `j : Z ⟶ U` over `Spec K` lifts to an analytic map into `Z.Analytification K`. -/
theorem IsAnalyticMap.exists_lift_of_isClosedImmersion {Z : Scheme.{u}}
    [Scheme.Over Z (Spec (.of K))] (j : Z ⟶ U) [IsClosedImmersion j]
    [Scheme.Hom.IsOver j (Spec (.of K))] {ι : U ⟶ projectiveSpace K N}
    [Scheme.Hom.IsOver ι (Spec (.of K))] {f : K → U.Analytification K} (hf : IsAnalyticMap ι f)
    (hmem : ∀ z : K, (f z).toScheme ∈ Set.range j) :
    ∃ f' : K → Z.Analytification K,
      IsAnalyticMap (j ≫ ι) f' ∧ ∀ z : K, j.analytificationMap (f' z) = f z := by
  have hrange : ∀ z : K, ∃ q : Z.Analytification K, j.analytificationMap q = f z := fun z ↦ by
    rw [← Set.mem_range, j.range_analytificationMap_of_isClosedImmersion]; exact hmem z
  choose f' hf' using hrange
  refine ⟨f', ?_, hf'⟩
  rwa [isAnalyticMap_comp_iff, show (fun z ↦ j.analytificationMap (f' z)) = f from funext hf']

/-- A `Spec K`-scheme `U` equipped with `ι : U ⟶ projectiveSpace K N` is *$K$-hyperbolic*
(`\label{def:nac-analytic-map}`(ii)) if every analytic map `f : K → U.Analytification K` is
constant. -/
def IsKHyperbolic (ι : U ⟶ projectiveSpace K N) [Scheme.Hom.IsOver ι (Spec (.of K))] : Prop :=
  ∀ f : K → U.Analytification K, IsAnalyticMap ι f → ∀ z₁ z₂ : K, f z₁ = f z₂

/-- Definitional unfolding of `IsKHyperbolic ι`. -/
theorem isKHyperbolic_def (ι : U ⟶ projectiveSpace K N) [Scheme.Hom.IsOver ι (Spec (.of K))] :
    IsKHyperbolic ι =
      (∀ f : K → U.Analytification K, IsAnalyticMap ι f → ∀ z₁ z₂ : K, f z₁ = f z₂) := by rfl

/-- Logical characterization of `IsKHyperbolic ι` via pairwise equality of values. -/
theorem isKHyperbolic_iff {ι : U ⟶ projectiveSpace K N} [Scheme.Hom.IsOver ι (Spec (.of K))] :
    IsKHyperbolic ι ↔
      ∀ f : K → U.Analytification K, IsAnalyticMap ι f → ∀ z₁ z₂ : K, f z₁ = f z₂ := Iff.rfl

/-- Equivalent characterization of `IsKHyperbolic ι`: every analytic map
`f : K → U.Analytification K` takes a single constant value `y : U.Analytification K`. -/
theorem isKHyperbolic_iff_exists_const {ι : U ⟶ projectiveSpace K N}
    [Scheme.Hom.IsOver ι (Spec (.of K))] :
    IsKHyperbolic ι ↔
      ∀ f : K → U.Analytification K,
        IsAnalyticMap ι f → ∃ y : U.Analytification K, ∀ z : K, f z = y :=
  ⟨fun h f hf ↦ ⟨f 0, fun z ↦ h f hf z 0⟩,
    fun h f hf z₁ z₂ ↦ let ⟨_, hy⟩ := h f hf; (hy z₁).trans (hy z₂).symm⟩

/-- Any scheme `U` over `Spec K` whose analytification `U.Analytification K` is a subsingleton
(including empty schemes and `Spec K`) is `K`-hyperbolic. -/
@[simp]
theorem isKHyperbolic_of_subsingleton [Subsingleton (U.Analytification K)]
    (ι : U ⟶ projectiveSpace K N) [Scheme.Hom.IsOver ι (Spec (.of K))] :
    IsKHyperbolic ι :=
  fun _ _ _ _ ↦ Subsingleton.elim _ _

/-- `K`-hyperbolicity descends along any monomorphism `g : U' ⟶ U` over `Spec K` (including every
immersion, open immersion, closed immersion, and isomorphism). -/
theorem IsKHyperbolic.of_comp {U' : Scheme.{u}} [Scheme.Over U' (Spec (.of K))]
    (g : U' ⟶ U) [Scheme.Hom.IsOver g (Spec (.of K))] [Mono g]
    {ι : U ⟶ projectiveSpace K N} [Scheme.Hom.IsOver ι (Spec (.of K))]
    (hU : IsKHyperbolic ι) :
    IsKHyperbolic (g ≫ ι) :=
  fun _ hf' z₁ z₂ ↦ g.analytificationMap_injective (hU _ hf'.comp z₁ z₂)

/-- `K`-hyperbolicity is invariant under precomposition with any isomorphism `e : U' ≅ U` over
`Spec K`. -/
theorem isKHyperbolic_iso_comp_iff {U' : Scheme.{u}} [Scheme.Over U' (Spec (.of K))]
    (e : U' ≅ U) [Scheme.Hom.IsOver e.hom (Spec (.of K))]
    (ι : U ⟶ projectiveSpace K N) [Scheme.Hom.IsOver ι (Spec (.of K))] :
    IsKHyperbolic (e.hom ≫ ι) ↔ IsKHyperbolic ι := by
  refine ⟨fun hU' ↦ ?_, fun hU ↦ hU.of_comp e.hom⟩
  simpa only [Iso.inv_hom_id_assoc] using hU'.of_comp e.inv

end NormedField

/-- Direct construction of an analytic map `K → (projectiveSpace K N).Analytification K` from a
tuple of entire power series without common zeros on `K`. -/
theorem isAnalyticMap_projHomogPoint {K : Type u} [NormedField K] {N : ℕ}
    (F : Fin (N + 1) → PowerSeries K) (hF : ∀ i, (F i).IsEntire)
    (hz : ∀ z : K, ∃ i, (F i).evalAt z ≠ 0) :
    IsAnalyticMap (𝟙 (projectiveSpace K N))
      (fun z ↦ projHomogPoint K N (fun i ↦ (F i).evalAt z) (hz z)) :=
  ⟨F, hF, hz, fun _ ↦ by simp⟩

section AffineLinear

variable {K : Type u} [NormedField K] [CompleteSpace K] {N : ℕ} {U : Scheme.{u}}
  [Scheme.Over U (Spec (.of K))] {ι : U ⟶ projectiveSpace K N}
  [Scheme.Hom.IsOver ι (Spec (.of K))]

/-- Over a complete normed field `K`, precomposing an analytic map `f : K → U.Analytification K`
with an affine-linear map `z ↦ a * z + b` yields an analytic map. -/
theorem IsAnalyticMap.comp_affineLinear {f : K → U.Analytification K}
    (hf : IsAnalyticMap ι f) (a b : K) :
    IsAnalyticMap ι (fun z ↦ f (a * z + b)) := by
  obtain ⟨F, hF, hz, hfF⟩ := hf
  let G : Fin (N + 1) → PowerSeries K := fun i ↦ PowerSeries.rescale a (PowerSeries.taylor b (F i))
  have hG : ∀ i, (G i).IsEntire := fun i ↦ ((hF i).taylor b).rescale a
  have hGeval : ∀ (i : Fin (N + 1)) (z : K), (G i).evalAt z = (F i).evalAt (a * z + b) :=
    fun i z ↦ by rw [PowerSeries.evalAt_rescale, smul_eq_mul, (hF i).evalAt_taylor]
  have hzG : ∀ z : K, ∃ i, (G i).evalAt z ≠ 0 := fun z ↦
    let ⟨i, hi⟩ := hz (a * z + b); ⟨i, (hGeval i z).symm ▸ hi⟩
  refine ⟨G, hG, hzG, fun z ↦ ?_⟩
  rw [hfF (a * z + b)]
  exact projHomogPoint_congr (funext fun i ↦ (hGeval i z).symm) (hz (a * z + b)) (hzG z)

/-- Over a complete normed field `K`, precomposing an analytic map with translation `z ↦ z + b`
yields an analytic map. -/
theorem IsAnalyticMap.comp_add_right {f : K → U.Analytification K}
    (hf : IsAnalyticMap ι f) (b : K) :
    IsAnalyticMap ι (fun z ↦ f (z + b)) := by
  simpa only [one_mul] using hf.comp_affineLinear 1 b

/-- Over a complete normed field `K`, precomposing an analytic map with scalar multiplication
`z ↦ a * z` yields an analytic map. -/
theorem IsAnalyticMap.comp_mul_left {f : K → U.Analytification K}
    (hf : IsAnalyticMap ι f) (a : K) :
    IsAnalyticMap ι (fun z ↦ f (a * z)) := by
  simpa only [add_zero] using hf.comp_affineLinear a 0

end AffineLinear

end AnalyticMaps

/-! ### Section 3: Baire uncountability and irreducibility of non-archimedean analytic images -/

section IrreducibleImages

/-- By the Baire category theorem, every complete nontrivially normed field `K` is uncountable:
every singleton is closed with empty interior because `K` has no isolated points. -/
theorem uncountable_of_completeSpace (K : Type*) [NontriviallyNormedField K] [CompleteSpace K] :
    Uncountable K := by
  rw [← not_countable_iff]
  intro hcount
  obtain ⟨x, y, hy⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun x : K ↦ ({x} : Set K)) (fun _ ↦ isClosed_singleton) (by ext z; simp)
  have hyx : y = x := interior_subset hy
  subst hyx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨w, hw_pos, hw_lt⟩ := NormedField.exists_norm_lt K hε
  have hmem : y + w ∈ Metric.ball y ε := by
    rw [Metric.mem_ball, dist_self_add_left]; exact hw_lt
  have hw0 : w = 0 := by simpa using hball hmem
  exact hw_pos.ne' (by simp [hw0])

private theorem isEntire_aeval {K σ : Type*} [NormedCommRing K] {F : σ → PowerSeries K}
    (hF : ∀ i, (F i).IsEntire) (Q : MvPolynomial σ K) :
    (MvPolynomial.aeval F Q).IsEntire := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, PowerSeries.algebraMap_apply]; exact PowerSeries.isEntire_C a
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact hp.mul (hF i)

private theorem evalAt_aeval_isEntire {K σ : Type*} [NormedCommRing K] [CompleteSpace K]
    {F : σ → PowerSeries K} (hF : ∀ i, (F i).IsEntire) (Q : MvPolynomial σ K) (z : K) :
    (MvPolynomial.aeval F Q).evalAt z = MvPolynomial.aeval (fun i ↦ (F i).evalAt z) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, PowerSeries.algebraMap_apply, PowerSeries.evalAt_C,
      MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  | add p q hp hq =>
    rw [map_add, (isEntire_aeval hF p).evalAt_add (isEntire_aeval hF q), map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X, (isEntire_aeval hF p).evalAt_mul (hF i),
      map_mul, MvPolynomial.aeval_X, hp]

section ClosedSubscheme

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {N : ℕ} {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
  {ι : X ⟶ projectiveSpace K N} [IsClosedImmersion ι] [Scheme.Hom.IsOver ι (Spec (.of K))]

/-- Countable-union version of `\label{prop:nac-analytic-irreducible-component}`: over a complete
nontrivially normed ultrametric field `K`, if the Zariski image of an analytic map
`f : K → X.Analytification K` into a closed projective subscheme `X ↪ projectiveSpace K N` is
covered by a countable family of closed subsets `Z j ⊆ X`, then some single `Z j` contains the
entire Zariski image of `f`. -/
theorem IsAnalyticMap.exists_forall_toScheme_mem_of_countable_isClosed
    {α : Type*} [Countable α] {Z : α → Set X} (hZ : ∀ j, IsClosed (Z j))
    {f : K → X.Analytification K} (hf : IsAnalyticMap ι f)
    (hcov : ∀ z : K, ∃ j : α, (f z).toScheme ∈ Z j) :
    ∃ j : α, ∀ z : K, (f z).toScheme ∈ Z j := by
  have _ : Uncountable K := uncountable_of_completeSpace K
  have huniv : (⋃ j : α, { z : K | (f z).toScheme ∈ Z j }) = Set.univ := by
    ext z
    simpa only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true] using hcov z
  have hex_uncount : ∃ j : α, ¬ { z : K | (f z).toScheme ∈ Z j }.Countable := by
    by_contra! hall
    exact Set.not_countable_univ (huniv ▸ Set.countable_iUnion hall)
  obtain ⟨j, hj_uncount⟩ := hex_uncount
  obtain ⟨F, hF, hz, hfF⟩ := hf
  have hW_closed : IsClosed (ι '' Z j) := ι.isClosedEmbedding.isClosedMap (Z j) (hZ j)
  have hmem_iff : ∀ z : K,
      (f z).toScheme ∈ Z j ↔
        (projHomogPoint K N (fun i ↦ (F i).evalAt z) (hz z)).toScheme ∈ ι '' Z j := fun z ↦ by
    rw [← hfF z, Scheme.Analytification.toScheme_analytificationMap]
    exact ι.isClosedEmbedding.injective.mem_set_image.symm
  refine ⟨j, fun z ↦ (hmem_iff z).mpr ?_⟩
  rw [toScheme_projHomogPoint_mem_isClosed_iff hW_closed (hz z)]
  intro d Q hQ hsub
  let G : PowerSeries K := MvPolynomial.aeval F Q
  have hG : G.IsEntire := isEntire_aeval hF Q
  have hG_zero_on : { w : K | (f w).toScheme ∈ Z j } ⊆ { w : K | G.evalAt w = 0 } := by
    intro w hw
    rw [Set.mem_ofPred_eq] at hw ⊢
    have hw_mem := (toScheme_projHomogPoint_mem_isClosed_iff hW_closed (hz w)).mp
      ((hmem_iff w).mp hw) d Q hQ hsub
    rwa [evalAt_aeval_isEntire hF Q w]
  have hG_eq_zero : G = 0 := by
    by_contra hG_ne
    have hcnt := hG.countable_setOf_evalAt_eq_zero (L := K) hG_ne
    have hmap_id : PowerSeries.map (algebraMap K K) G = G := by
      simp only [Algebra.algebraMap_self, PowerSeries.map_id, id_eq]
    rw [hmap_id] at hcnt
    exact hj_uncount (hcnt.mono hG_zero_on)
  rw [← evalAt_aeval_isEntire hF Q z]
  change G.evalAt z = 0
  rw [hG_eq_zero, PowerSeries.evalAt_zero]

/-- Irreducibility of non-archimedean analytic images
(`\label{prop:nac-analytic-irreducible-component}`): over a complete nontrivially normed
ultrametric field `K`, if the Zariski image of an analytic map `f : K → X.Analytification K` into a
closed projective subscheme `X ↪ projectiveSpace K N` is covered by finitely many closed subsets
`Z j ⊆ X`, then some single `Z j` contains the entire Zariski image of `f`. -/
theorem IsAnalyticMap.exists_forall_toScheme_mem_of_isClosed
    {α : Type*} [Finite α] {Z : α → Set X} (hZ : ∀ j, IsClosed (Z j))
    {f : K → X.Analytification K} (hf : IsAnalyticMap ι f)
    (hcov : ∀ z : K, ∃ j : α, (f z).toScheme ∈ Z j) :
    ∃ j : α, ∀ z : K, (f z).toScheme ∈ Z j :=
  hf.exists_forall_toScheme_mem_of_countable_isClosed hZ hcov

/-- `Fin m → Closeds X` formulation of `\label{prop:nac-analytic-irreducible-component}`: if the
Zariski image of an analytic map `f : K → X.Analytification K` is covered by `Z 0, …, Z (m - 1)` in
`Closeds X`, then `(f z).toScheme ∈ Z j` for some `j : Fin m` and all `z : K`. -/
theorem IsAnalyticMap.exists_forall_toScheme_mem_closeds {m : ℕ} (Z : Fin m → Closeds X)
    {f : K → X.Analytification K} (hf : IsAnalyticMap ι f)
    (hcov : ∀ z : K, ∃ j : Fin m, (f z).toScheme ∈ Z j) :
    ∃ j : Fin m, ∀ z : K, (f z).toScheme ∈ Z j :=
  hf.exists_forall_toScheme_mem_of_isClosed (fun j ↦ (Z j).isClosed) hcov

/-- Finite closed-decomposition specialization: if `(f z).toScheme ∈ W` for every `z : K` and
`W ⊆ ⋃ j, Z j` for a finite family of closed (e.g. irreducible closed) subsets `Z j ⊆ X`, then both
the Zariski image of `f` and its Zariski closure lie inside a single `Z j`. -/
theorem IsAnalyticMap.exists_forall_toScheme_mem_of_subset_iUnion_isClosed
    {α : Type*} [Finite α] {W : Set X} {Z : α → Set X} (hZ : ∀ j, IsClosed (Z j))
    (hWZ : W ⊆ ⋃ j, Z j) {f : K → X.Analytification K} (hf : IsAnalyticMap ι f)
    (hfW : ∀ z : K, (f z).toScheme ∈ W) :
    ∃ j : α, (∀ z : K, (f z).toScheme ∈ Z j) ∧
      closure (Set.range (fun z : K ↦ (f z).toScheme)) ⊆ Z j := by
  obtain ⟨j, hj⟩ := hf.exists_forall_toScheme_mem_of_isClosed hZ fun z ↦
    Set.mem_iUnion.mp (hWZ (hfW z))
  exact ⟨j, hj, (hZ j).closure_subset_iff.mpr (Set.range_subset_iff.mpr hj)⟩

/-- Over a complete nontrivially normed ultrametric field `K`, for any closed projective subscheme
`ι : X ⟶ projectiveSpace K N` over `Spec K` and any analytic map `f : K → X.Analytification K`, the
Zariski image `Set.range (fun z ↦ (f z).toScheme)` is an irreducible subset of `X`. -/
theorem IsAnalyticMap.isIrreducible_range_toScheme
    {f : K → X.Analytification K} (hf : IsAnalyticMap ι f) :
    IsIrreducible (Set.range (fun z : K ↦ (f z).toScheme)) := by
  refine ⟨⟨(f 0).toScheme, 0, rfl⟩, ?_⟩
  rw [isPreirreducible_iff_isClosed_union_isClosed]
  intro Z₁ Z₂ hZ₁ hZ₂ hsub
  let fam : Bool → Set X := fun b ↦ if b then Z₁ else Z₂
  have hfam : ∀ b : Bool, IsClosed (fam b) := fun b ↦ by cases b <;> assumption
  have hcov : ∀ z : K, ∃ b : Bool, (f z).toScheme ∈ fam b := fun z ↦ by
    rcases hsub ⟨z, rfl⟩ with hz₁ | hz₂
    · exact ⟨true, hz₁⟩
    · exact ⟨false, hz₂⟩
  obtain ⟨b, hb⟩ := hf.exists_forall_toScheme_mem_of_isClosed hfam hcov
  cases b
  · exact Or.inr (Set.range_subset_iff.mpr hb)
  · exact Or.inl (Set.range_subset_iff.mpr hb)

/-- Over a complete nontrivially normed ultrametric field `K`, for any closed projective subscheme
`ι : X ⟶ projectiveSpace K N` over `Spec K` and any analytic map `f : K → X.Analytification K`, the
Zariski closure `closure (Set.range (fun z ↦ (f z).toScheme))` is an irreducible closed subset of
`X`. -/
theorem IsAnalyticMap.isIrreducible_closure_range_toScheme
    {f : K → X.Analytification K} (hf : IsAnalyticMap ι f) :
    IsIrreducible (closure (Set.range (fun z : K ↦ (f z).toScheme))) :=
  hf.isIrreducible_range_toScheme.closure

/-- Over a complete nontrivially normed ultrametric field `K`, the Zariski closure of the image of
any analytic map `f : K → X.Analytification K` into a closed projective subscheme
`X ↪ projectiveSpace K N` is contained in a single irreducible component of `X`. -/
theorem IsAnalyticMap.exists_mem_irreducibleComponents_subset_closure_range
    {f : K → X.Analytification K} (hf : IsAnalyticMap ι f) :
    ∃ W ∈ irreducibleComponents X,
      closure (Set.range (fun z : K ↦ (f z).toScheme)) ⊆ W :=
  exists_mem_irreducibleComponents_subset_of_isIrreducible _ hf.isIrreducible_closure_range_toScheme

end ClosedSubscheme

/-- Over an algebraically closed normed field `K`, if a map `f : K → U.Analytification K` into an
immersed subscheme `ι : U ⟶ projectiveSpace K N` over `Spec K` takes two distinct values
`f z₁ ≠ f z₂`, then the Zariski closure of its image contains at least two distinct scheme
points. -/
theorem IsAnalyticMap.nontrivial_closure_range_toScheme_of_ne
    {K : Type u} [NormedField K] [IsAlgClosed K] {N : ℕ} {U : Scheme.{u}}
    [Scheme.Over U (Spec (.of K))] (ι : U ⟶ projectiveSpace K N)
    [IsImmersion ι] [Scheme.Hom.IsOver ι (Spec (.of K))]
    {f : K → U.Analytification K} {z₁ z₂ : K} (hne : f z₁ ≠ f z₂) :
    (closure (Set.range (fun z : K ↦ (f z).toScheme))).Nontrivial := by
  have _ : LocallyOfFiniteType (U ↘ Spec (.of K)) := by
    rw [← comp_over ι (Spec (.of K))]; infer_instance
  refine ⟨(f z₁).toScheme, subset_closure ⟨z₁, rfl⟩, (f z₂).toScheme, subset_closure ⟨z₂, rfl⟩,
    fun h ↦ hne (Scheme.Analytification.toScheme_injective h)⟩

end IrreducibleImages

/-! ### Section 4: Positive and negative `K`-hyperbolicity witnesses -/

section Witnesses

/-- Concrete `p`-adic witness: `ℚ_[2]` is uncountable. -/
theorem uncountable_padic_two : Uncountable ℚ_[2] := uncountable_of_completeSpace ℚ_[2]

/-- Concrete `p`-adic complex witness: `ℂ_[2]` is uncountable. -/
theorem uncountable_padicComplex_two : Uncountable ℂ_[2] := uncountable_of_completeSpace ℂ_[2]

/-- Positive witness: `Spec K` embedded into `projectiveSpace K N` via any `K`-point
`p : (projectiveSpace K N).Analytification K` is `K`-hyperbolic. -/
theorem isKHyperbolic_spec_hom {K : Type u} [NormedField K] {N : ℕ}
    (p : (projectiveSpace K N).Analytification K) :
    let _ : Scheme.Hom.IsOver p.hom (Spec (.of K)) := ⟨by rw [p.over, specOverSpec_over]; simp⟩
    IsKHyperbolic p.hom := by
  let _ : Scheme.Hom.IsOver p.hom (Spec (.of K)) := ⟨by rw [p.over, specOverSpec_over]; simp⟩
  exact isKHyperbolic_of_subsingleton p.hom

/-- Positive witness: projective `0`-space `projectiveSpace K 0` is `K`-hyperbolic over any normed
field `K`. -/
theorem isKHyperbolic_projectiveSpace_zero (K : Type u) [NormedField K] :
    IsKHyperbolic (𝟙 (projectiveSpace K 0)) :=
  isKHyperbolic_of_subsingleton (𝟙 (projectiveSpace K 0))

/-- Negative witness: for every `n : ℕ` and every normed field `K`, projective `(n + 1)`-space
`projectiveSpace K (n + 1)` is NOT `K`-hyperbolic, witnessed by the nonconstant analytic line
`z ↦ [1 : z : 0 : … : 0]`. -/
theorem not_isKHyperbolic_projectiveSpace_succ (K : Type u) [NormedField K] (n : ℕ) :
    ¬ IsKHyperbolic (𝟙 (projectiveSpace K (n + 1))) := by
  intro hhyp
  let F : Fin (n + 2) → PowerSeries K :=
    Fin.insertNth (α := fun _ ↦ PowerSeries K) 0 1 (Pi.single 0 PowerSeries.X)
  have hF : ∀ i : Fin (n + 2), (F i).IsEntire := fun i ↦
    Fin.succAboveCases 0 (by simp [F])
      (fun j ↦ by rcases eq_or_ne j 0 with rfl | hj <;> simp [F, *]) i
  have hz : ∀ z : K, ∃ i : Fin (n + 2), (F i).evalAt z ≠ 0 := fun _ ↦ ⟨0, by simp [F]⟩
  let f : K → (projectiveSpace K (n + 1)).Analytification K :=
    fun z ↦ projHomogPoint K (n + 1) (fun i ↦ (F i).evalAt z) (hz z)
  have heq : f 0 = f 1 := hhyp f (isAnalyticMap_projHomogPoint F hF hz) 0 1
  have hf_entry : ∀ (z : K) (i : Fin (n + 2)),
      (F i).evalAt z = Fin.insertNth (α := fun _ ↦ K) 0 1 (Pi.single 0 z) i := fun z i ↦
    Fin.succAboveCases 0 (by simp [F])
      (fun j ↦ by rcases eq_or_ne j 0 with rfl | hj <;> simp [F, *]) i
  have hf_chart : ∀ z : K,
      f z = projectiveSpaceChartEmbedding K (n + 1) 0 (Pi.single 0 z) := fun z ↦
    (projHomogPoint_congr (funext (hf_entry z)) (hz z) ⟨0, by simp⟩).trans
      (projHomogPoint_insertNth_one 0 (Pi.single 0 z) ⟨0, by simp⟩)
  rw [hf_chart 0, hf_chart 1] at heq
  have h01 := congrFun (projectiveSpaceChartEmbedding_injective K (n + 1) 0 heq) 0
  simp at h01

/-- Concrete non-archimedean negative witness: `ℙ¹_{ℚ_[2]}` is NOT `ℚ_[2]`-hyperbolic. -/
theorem not_isKHyperbolic_projectiveLine_padic :
    ¬ IsKHyperbolic (𝟙 (projectiveSpace ℚ_[2] 1)) :=
  not_isKHyperbolic_projectiveSpace_succ ℚ_[2] 0

/-- Negative witness for a singly punctured projective line: the standard affine line chart
`projectiveSpaceChartι K 1 0 : D₊(X₀) ↪ projectiveSpace K 1` (`ℙ¹_K \ {∞}`) is NOT `K`-hyperbolic
over any normed field `K`. -/
theorem not_isKHyperbolic_projectiveLineChart (K : Type u) [NormedField K] :
    ¬ IsKHyperbolic (projectiveSpaceChartι K 1 0) := by
  intro hhyp
  let f : K → (projectiveSpaceBasicOpen K 1 0 : Scheme.{u}).Analytification K :=
    fun z ↦ (projectiveSpaceChartAnalytificationEquiv K 1 0).symm (fun _ ↦ z)
  have hf_comp : ∀ z : K,
      (projectiveSpaceChartι K 1 0).analytificationMap (f z) =
        projectiveSpaceChartEmbedding K 1 0 (fun _ ↦ z) := fun _ ↦ rfl
  let F : Fin 2 → PowerSeries K := Fin.insertNth (α := fun _ ↦ PowerSeries K) 0 1 (fun _ ↦ .X)
  have hz : ∀ z : K, ∃ i : Fin 2, (F i).evalAt z ≠ 0 := fun _ ↦ ⟨0, by simp [F]⟩
  have hf : IsAnalyticMap (projectiveSpaceChartι K 1 0) f := by
    refine ⟨F, fun i ↦ Fin.succAboveCases 0 (by simp [F]) (fun _ ↦ by simp [F]) i, hz, fun z ↦ ?_⟩
    rw [hf_comp z, ← projHomogPoint_insertNth_one 0 (fun _ ↦ z) ⟨0, by simp⟩]
    exact projHomogPoint_congr
      (funext fun i ↦ Fin.succAboveCases 0 (by simp [F]) (fun _ ↦ by simp [F]) i)
      ⟨0, by simp⟩ (hz z)
  have heq := congrArg (projectiveSpaceChartι K 1 0).analytificationMap (hhyp f hf 0 1)
  rw [hf_comp 0, hf_comp 1] at heq
  exact zero_ne_one (congrFun (projectiveSpaceChartEmbedding_injective K 1 0 heq) 0)

private theorem eq_C_of_isEntire_forall_evalAt_ne_zero
    {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    {g : PowerSeries K} (hg : g.IsEntire) (hne : ∀ z : K, g.evalAt z ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ z : K, g.evalAt z = c := by
  have hfin : { z : K | g.evalAt z = 0 }.Finite := by
    rw [show { z : K | g.evalAt z = 0 } = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hne z hz]
    exact Set.finite_empty
  obtain ⟨P, rfl⟩ := hg.exists_polynomial_eq_of_finite hfin
  have hdeg : P.degree ≤ 0 := by
    by_contra! hpos
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root P hpos.ne'
    exact hne z (by simpa [Polynomial.IsRoot] using hz)
  rw [Polynomial.eq_C_of_degree_le_zero hdeg] at hne ⊢
  exact ⟨P.coeff 0, by simpa using hne 0, fun _ ↦ by simp⟩

/-- Non-degenerate positive witness: over any algebraically closed complete ultrametric normed
field `K`, the doubly punctured projective line
`ℙ¹_K \ {0, ∞} = D₊(X₀) ∩ D₊(X₁) ↪ projectiveSpace K 1` is `K`-hyperbolic. -/
theorem isKHyperbolic_puncturedProjectiveLine
    (K : Type u) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] :
    IsKHyperbolic ((projectiveSpaceBasicOpen K 1 0 ⊓ projectiveSpaceBasicOpen K 1 1).ι) := by
  let U := projectiveSpaceBasicOpen K 1 0 ⊓ projectiveSpaceBasicOpen K 1 1
  intro f hf z₁ z₂
  obtain ⟨F, hF, hz, hfF⟩ := hf
  have hmem0 : ∀ z : K, (F 0).evalAt z ≠ 0 := fun z ↦ by
    rw [← toScheme_projHomogPoint_mem_projectiveSpaceBasicOpen_iff (hz z) 0, ← hfF z,
      Scheme.Analytification.toScheme_analytificationMap]
    exact ((f z).toScheme).2.1
  have hmem1 : ∀ z : K, (F 1).evalAt z ≠ 0 := fun z ↦ by
    rw [← toScheme_projHomogPoint_mem_projectiveSpaceBasicOpen_iff (hz z) 1, ← hfF z,
      Scheme.Analytification.toScheme_analytificationMap]
    exact ((f z).toScheme).2.2
  obtain ⟨c₀, _, hF0⟩ := eq_C_of_isEntire_forall_evalAt_ne_zero (hF 0) hmem0
  obtain ⟨c₁, _, hF1⟩ := eq_C_of_isEntire_forall_evalAt_ne_zero (hF 1) hmem1
  apply U.ι.analytificationMap_injective
  rw [hfF z₁, hfF z₂, projHomogPoint_eq_iff]
  exact ⟨1, one_ne_zero, funext fun i ↦ by fin_cases i <;> simp [hF0, hF1]⟩

/-- Non-vacuity witness accompanying `isKHyperbolic_puncturedProjectiveLine`: over any
nontrivially normed field `K`, the analytification of `ℙ¹_K \ {0, ∞}` has at least two distinct
`K`-points (e.g. `[1 : 1]` and `[1 : c]` for `‖c‖ > 1`). -/
theorem nontrivial_analytification_puncturedProjectiveLine
    (K : Type u) [NontriviallyNormedField K] :
    Nontrivial
      ((projectiveSpaceBasicOpen K 1 0 ⊓ projectiveSpaceBasicOpen K 1 1).toScheme.Analytification
        K) := by
  let U := projectiveSpaceBasicOpen K 1 0 ⊓ projectiveSpaceBasicOpen K 1 1
  obtain ⟨c, hc_gt⟩ := NormedField.exists_lt_norm K 1
  have hc0 : c ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hc_gt)
  have hc1 : c ≠ 1 := fun h ↦ hc_gt.ne' (by simp [h])
  have hp : ∀ {a : K}, a ≠ 0 →
      projectiveSpaceChartEmbedding K 1 0 (fun _ ↦ a) ∈
        Set.range (U.ι.analytificationMap (K := K)) := fun {a} ha ↦ by
    rw [U.ι.range_analytificationMap_of_isOpenImmersion, Set.mem_ofPred_eq,
      Scheme.Opens.opensRange_ι, Opens.mem_inf,
      ← projHomogPoint_insertNth_one 0 (fun _ ↦ a) ⟨0, by simp⟩,
      toScheme_projHomogPoint_mem_projectiveSpaceBasicOpen_iff,
      toScheme_projHomogPoint_mem_projectiveSpaceBasicOpen_iff]
    exact ⟨by simp, by simpa using ha⟩
  obtain ⟨q₁, hq₁⟩ := hp one_ne_zero
  obtain ⟨q₂, hq₂⟩ := hp hc0
  refine ⟨q₁, q₂, fun h ↦ hc1.symm ?_⟩
  have heq := hq₁.symm.trans ((congrArg U.ι.analytificationMap h).trans hq₂)
  exact congrFun (projectiveSpaceChartEmbedding_injective K 1 0 heq) 0

/-- Concrete `ℂ_[2]` specialization: `ℙ¹_{ℂ_[2]} \ {0, ∞}` is `ℂ_[2]`-hyperbolic and its
analytification is nontrivial. -/
theorem isKHyperbolic_puncturedProjectiveLine_padicComplex :
    IsKHyperbolic ((projectiveSpaceBasicOpen ℂ_[2] 1 0 ⊓ projectiveSpaceBasicOpen ℂ_[2] 1 1).ι) ∧
      Nontrivial
        ((projectiveSpaceBasicOpen ℂ_[2] 1 0 ⊓
          projectiveSpaceBasicOpen ℂ_[2] 1 1).toScheme.Analytification ℂ_[2]) :=
  ⟨isKHyperbolic_puncturedProjectiveLine ℂ_[2],
    nontrivial_analytification_puncturedProjectiveLine ℂ_[2]⟩

end Witnesses

end PaperLib.AlgebraicGeometry

end

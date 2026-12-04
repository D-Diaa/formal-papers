module

public import PaperLib.Algebra.KoszulTateResolutions.KoszulAlgebra
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Basic
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Attach.Basic

import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv

/-!
# Koszul Twisting Cocycles, Interior Contractions, and Semifree Cohomology Operators

Over an arbitrary commutative ring `Q` and tuple `f : Fin n → Q`, this module develops row-finite
twisting cocycles over the cohomologically graded Koszul differential graded `Q`-algebra
`E = ExteriorAlgebra Q (Fin n → Q)` (`koszulGrading`, `koszulSeqDifferential`) via
`TauCeti.RowFiniteTwistingCocycle`, proves automatic well-foundedness of the support relation on
`P → ℕ`, defines semifree augmentations and resolutions, and constructs the degree-`+1` interior
contractions `koszulContraction` and `semifreeContraction` together with the degree-`+2` semifree
Eisenbud–Gulliksen cohomology operators `KoszulTwistingCocycle.chiOp` and their explicit
cocycle-row formula.

## Main declarations

* `PaperLib.CohomologicalSupport.koszulBasisGen`,
  `PaperLib.CohomologicalSupport.koszulBasisGen_mem`,
  `PaperLib.CohomologicalSupport.koszulSeqDifferential_basisGen`,
  `PaperLib.CohomologicalSupport.koszulBasisGen_sq_zero`,
  `PaperLib.CohomologicalSupport.koszulBasisGen_anticomm`,
  `PaperLib.CohomologicalSupport.koszulGrading_eq_bot_of_lt_neg`,
  `PaperLib.CohomologicalSupport.koszulScalarProj`,
  `PaperLib.CohomologicalSupport.koszulScalarProj_eq_zero_of_mem_ne_zero`,
  `PaperLib.CohomologicalSupport.koszulResidueHom`,
  `PaperLib.CohomologicalSupport.koszulResidueHom_comp_differential_eq_zero`.
* `PaperLib.CohomologicalSupport.KoszulTwistingCocycle`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.entry`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.entry_mem`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.maurer_cartan`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.ofEntry`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.ofEntry_entry`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.ext_entry`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.zero`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.zero_entry`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.entry_eq_zero_of_le`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.ind_lt_of_entry_ne_zero`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.wellFounded_entry_ne_zero`.
* `PaperLib.CohomologicalSupport.semifreeGrading`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.diff`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.diff_single_of_mem_koszulGrading`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.diff_smul`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.diff_mem_semifreeGrading`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.diff_diff`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.diff_comp_diff`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.attach`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.attach_entry_inl`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.attach_entry_inr`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.attach_diff_mapDomain_inl`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.attach_diff_single_inr_one`.
* `PaperLib.CohomologicalSupport.IsSemifreeAugmentation`,
  `PaperLib.CohomologicalSupport.IsSemifreeAugmentation.eq_zero_of_mem_ne_zero`,
  `PaperLib.CohomologicalSupport.IsSemifreeResolution`.
* `PaperLib.CohomologicalSupport.koszulContraction`,
  `PaperLib.CohomologicalSupport.koszulContraction_basisGen`,
  `PaperLib.CohomologicalSupport.koszulContraction_mul`,
  `PaperLib.CohomologicalSupport.koszulContraction_leibniz`,
  `PaperLib.CohomologicalSupport.koszulContraction_mem_koszulGrading`,
  `PaperLib.CohomologicalSupport.koszulContraction_involute`,
  `PaperLib.CohomologicalSupport.koszulContraction_sq_zero`,
  `PaperLib.CohomologicalSupport.koszulContraction_anticomm`,
  `PaperLib.CohomologicalSupport.koszulSeqDifferential_koszulContraction_add`.
* `PaperLib.CohomologicalSupport.semifreeContraction`,
  `PaperLib.CohomologicalSupport.semifreeContraction_mem_semifreeGrading`,
  `PaperLib.CohomologicalSupport.semifreeContraction_smul`,
  `PaperLib.CohomologicalSupport.semifreeContraction_involute_pointwise`,
  `PaperLib.CohomologicalSupport.semifreeContraction_sq_zero`,
  `PaperLib.CohomologicalSupport.semifreeContraction_anticomm`.
* `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.chiOp`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.chiOp_single`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.chiOp_single_one`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.chiOp_smul`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.chiOp_mem_semifreeGrading`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.diff_chiOp`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.chiOp_comp_diff`,
  `PaperLib.CohomologicalSupport.KoszulTwistingCocycle.zero_chiOp`,
  `PaperLib.CohomologicalSupport.int_zero_boolCocycle_chiOp_nontrivial`.

## References

* L. L. Avramov, *Infinite free resolutions*, Six lectures on commutative algebra, Mod. Birkhäuser
  Class., Birkhäuser, Basel (2010), 1–118, doi:10.1007/978-3-0346-0329-4_1.
* L. L. Avramov and R.-O. Buchweitz, *Support varieties and cohomology over complete intersections*,
  Invent. Math. 142 (2000), no. 2, 285–318, doi:10.1007/s002220000090.
* B. Briggs, E. Grifo, and J. Pollitz, *Bounds on cohomological support varieties*, Trans. Amer.
  Math. Soc. Ser. B 11 (2024), no. 21, doi:10.1090/btran/182.
* B. Briggs, E. Grifo, and J. Pollitz, *The embedded deformation problem for monomial ideals*,
  arXiv:2506.10827 (2025).
* W. Bruns and J. Herzog, *Cohen–Macaulay rings*, Cambridge Studies in Advanced Mathematics 39,
  Cambridge University Press (1998), ISBN 0-521-56674-6.
* T. H. Gulliksen, *A change of ring theorem with applications to Poincaré series and intersection
  multiplicity*, Math. Scand. 34 (1974), 167–183, doi:10.7146/math.scand.a-11518.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press (1987),
  ISBN 9781139171762, doi:10.1017/CBO9781139171762.
* J. Pollitz, *Cohomological supports over derived complete intersections and local rings*,
  Math. Z. 299 (2021), no. 3–4, 2063–2101, doi:10.1007/s00209-021-02738-2.
* J. Shamash, *The Poincaré series of a local ring*, J. Algebra 12 (1969), 453–470.
* D. K. Taylor, *Ideals generated by monomials in an R-sequence*, Ph.D. thesis, University of
  Chicago (1966), MR2611561.
-/

public section

open scoped DirectSum

namespace PaperLib.CohomologicalSupport

open PaperLib.KoszulTate

/-! ### 1. Koszul Sequence Helpers, Scalar Projection, and Residue Augmentation -/

section KoszulHelpers

/-- The `i`-th standard exterior basis generator `ι (Pi.single i 1)` of
`ExteriorAlgebra Q (Fin n → Q)`. -/
@[expose] def koszulBasisGen (Q : Type*) [CommRing Q] {n : ℕ} (i : Fin n) :
    _root_.ExteriorAlgebra Q (Fin n → Q) :=
  _root_.ExteriorAlgebra.ι Q (Pi.single i 1)

/-- Definitional unfolding of `koszulBasisGen`. -/
theorem koszulBasisGen_def (Q : Type*) [CommRing Q] {n : ℕ} (i : Fin n) :
    koszulBasisGen Q i = _root_.ExteriorAlgebra.ι Q (Pi.single i 1) := rfl

/-- Each standard basis generator `koszulBasisGen Q i` has Koszul degree `-1`. -/
theorem koszulBasisGen_mem (Q : Type*) [CommRing Q] {n : ℕ} (i : Fin n) :
    koszulBasisGen Q i ∈ koszulGrading Q (Fin n → Q) (-1) :=
  ι_mem_koszulGrading (R := Q) (M := Fin n → Q) (Pi.single i 1)

section
variable {Q : Type*} [CommRing Q]

/-- The Koszul differential sends `koszulBasisGen Q i` to `algebraMap Q _ (f i)`. -/
@[simp, grind =] theorem koszulSeqDifferential_basisGen {n : ℕ} (f : Fin n → Q) (i : Fin n) :
    koszulSeqDifferential f (koszulBasisGen Q i) =
      algebraMap Q (_root_.ExteriorAlgebra Q (Fin n → Q)) (f i) := by
  rw [koszulSeqDifferential_def, koszulBasisGen_def, koszulDGDifferential_ι,
    Fintype.linearCombination_apply_single, one_smul]

end

/-- Each standard basis generator `koszulBasisGen Q i` squares to `0`. -/
@[simp, grind =] theorem koszulBasisGen_sq_zero (Q : Type*) [CommRing Q] {n : ℕ} (i : Fin n) :
    koszulBasisGen Q i * koszulBasisGen Q i = 0 := _root_.ExteriorAlgebra.ι_sq_zero _

/-- Standard basis generators `koszulBasisGen Q i` and `koszulBasisGen Q j` anticommute. -/
@[simp, grind =] theorem koszulBasisGen_anticomm (Q : Type*) [CommRing Q] {n : ℕ} (i j : Fin n) :
    koszulBasisGen Q i * koszulBasisGen Q j + koszulBasisGen Q j * koszulBasisGen Q i = 0 := by
  have h := _root_.ExteriorAlgebra.ι_sq_zero (R := Q)
    (Pi.single i (1 : Q) + Pi.single j 1 : Fin n → Q)
  rwa [map_add, add_mul, mul_add, mul_add, _root_.ExteriorAlgebra.ι_sq_zero,
    _root_.ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at h

/-- Reordering a product of two standard basis generators negates the product. -/
theorem koszulBasisGen_mul_swap (Q : Type*) [CommRing Q] {n : ℕ} (i j : Fin n) :
    koszulBasisGen Q i * koszulBasisGen Q j = -(koszulBasisGen Q j * koszulBasisGen Q i) :=
  eq_neg_of_add_eq_zero_left (koszulBasisGen_anticomm Q i j)

section
variable {Q : Type*} [CommRing Q]

/-- On `ExteriorAlgebra Q (Fin n → Q)`, `koszulGrading` vanishes in every degree `< -n`. -/
theorem koszulGrading_eq_bot_of_lt_neg {n : ℕ} {p : ℤ} (hp : p < -(n : ℤ)) :
    koszulGrading Q (Fin n → Q) p = ⊥ := by
  set d : ℕ := (-p).toNat; have hp_eq : p = -(d : ℤ) := by omega
  have hd : Nat.card (Fin n) < d := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega
  have hsub : Subsingleton (⋀[Q]^d (Fin n → Q)) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt (Pi.basisFun Q (Fin n))
      (Pi.basisFun Q (Fin n)).span_eq d hd
  rw [hp_eq, koszulGrading_neg_natCast, eq_bot_iff]
  exact fun x hx ↦ congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : ⋀[Q]^d (Fin n → Q)) 0)

/-- The grade involution acts on `koszulGrading Q M p` by `p.negOnePow • a`. -/
theorem involute_of_mem_koszulGrading {M : Type*} [AddCommGroup M] [Module Q M] {p : ℤ}
    {a : _root_.ExteriorAlgebra Q M} (ha : a ∈ koszulGrading Q M p) :
    CliffordAlgebra.involute (Q := (0 : QuadraticForm Q M)) a = p.negOnePow • a := by
  rcases lt_or_ge 0 p with hp | hp
  · rw [koszulGrading_of_pos hp, Submodule.mem_bot] at ha; simp [ha]
  · set d : ℕ := (-p).toNat; have hp_eq : p = -(d : ℤ) := by omega
    rw [hp_eq, koszulGrading_neg_natCast] at ha
    rw [hp_eq, TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower ha, Int.negOnePow_neg,
      Units.smul_def, ← Int.cast_smul_eq_zsmul Q, Int.cast_negOnePow_natCast Q d]

/-- The grade involution preserves each homogeneous piece `koszulGrading Q M p`. -/
theorem involute_mem_koszulGrading {M : Type*} [AddCommGroup M] [Module Q M] {p : ℤ}
    {a : _root_.ExteriorAlgebra Q M} (ha : a ∈ koszulGrading Q M p) :
    CliffordAlgebra.involute (Q := (0 : QuadraticForm Q M)) a ∈ koszulGrading Q M p := by
  rw [involute_of_mem_koszulGrading ha]; exact Submodule.smul_of_tower_mem _ _ ha

/-- `koszulSeqDifferential f` annihilates `1`. -/
@[simp, grind =] theorem koszulSeqDifferential_one {n : ℕ} (f : Fin n → Q) :
    koszulSeqDifferential f 1 = 0 := by rw [koszulSeqDifferential_def, koszulDGDifferential_one]

/-- `koszulSeqDifferential f` annihilates scalars `algebraMap Q _ r`. -/
@[simp, grind =] theorem koszulSeqDifferential_algebraMap {n : ℕ} (f : Fin n → Q) (r : Q) :
    koszulSeqDifferential f (algebraMap Q (_root_.ExteriorAlgebra Q (Fin n → Q)) r) = 0 := by
  rw [koszulSeqDifferential_def, koszulDGDifferential_algebraMap]

/-- `koszulSeqDifferential f` squares to `0`. -/
@[simp, grind =] theorem koszulSeqDifferential_sq_zero {n : ℕ} (f : Fin n → Q)
    (u : _root_.ExteriorAlgebra Q (Fin n → Q)) :
    koszulSeqDifferential f (koszulSeqDifferential f u) = 0 := by
  rw [koszulSeqDifferential_def, koszulDGDifferential_sq_zero]

/-- Graded Leibniz rule for `koszulSeqDifferential f` via `CliffordAlgebra.involute`. -/
theorem koszulSeqDifferential_mul {n : ℕ} (f : Fin n → Q)
    (a b : _root_.ExteriorAlgebra Q (Fin n → Q)) :
    koszulSeqDifferential f (a * b) =
      koszulSeqDifferential f a * b +
        CliffordAlgebra.involute (Q := (0 : QuadraticForm Q (Fin n → Q))) a *
          koszulSeqDifferential f b := by
  rw [koszulSeqDifferential_def, koszulDGDifferential_def, CliffordAlgebra.contractLeft_mul]

/-- `CliffordAlgebra.involute` anticommutes with `koszulSeqDifferential f`. -/
theorem koszulSeqDifferential_involute {n : ℕ} (f : Fin n → Q)
    (u : _root_.ExteriorAlgebra Q (Fin n → Q)) :
    koszulSeqDifferential f
        (CliffordAlgebra.involute (Q := (0 : QuadraticForm Q (Fin n → Q))) u) =
      -(CliffordAlgebra.involute (Q := (0 : QuadraticForm Q (Fin n → Q)))
        (koszulSeqDifferential f u)) := by
  rw [koszulSeqDifferential_def, koszulDGDifferential_def, CliffordAlgebra.involute_contractLeft,
    neg_neg]

end

/-- Canonical scalar projection `ExteriorAlgebra Q (Fin n → Q) →ₐ[Q] Q` onto degree `0`. -/
@[expose] def koszulScalarProj (Q : Type*) [CommRing Q] (n : ℕ) :
    _root_.ExteriorAlgebra Q (Fin n → Q) →ₐ[Q] Q :=
  _root_.ExteriorAlgebra.algebraMapInv

/-- Definitional unfolding of `koszulScalarProj`. -/
theorem koszulScalarProj_def (Q : Type*) [CommRing Q] (n : ℕ) :
    koszulScalarProj Q n = _root_.ExteriorAlgebra.algebraMapInv := rfl

/-- `koszulScalarProj Q n` acts as the identity on embedded scalars `algebraMap Q _ r`. -/
@[grind =] theorem koszulScalarProj_algebraMap (Q : Type*) [CommRing Q] (n : ℕ) (r : Q) :
    koszulScalarProj Q n (algebraMap Q (_root_.ExteriorAlgebra Q (Fin n → Q)) r) = r :=
  _root_.ExteriorAlgebra.algebraMap_leftInverse (Fin n → Q) r

/-- `koszulScalarProj Q n` vanishes on exterior generators `ι Q v`. -/
@[simp, grind =] theorem koszulScalarProj_ι (Q : Type*) [CommRing Q] (n : ℕ) (v : Fin n → Q) :
    koszulScalarProj Q n (_root_.ExteriorAlgebra.ι Q v) = 0 := by
  rw [koszulScalarProj_def, _root_.ExteriorAlgebra.algebraMapInv_ι]

/-- `koszulScalarProj Q n` vanishes on standard exterior basis generators `koszulBasisGen Q i`. -/
@[simp, grind =] theorem koszulScalarProj_basisGen (Q : Type*) [CommRing Q] {n : ℕ} (i : Fin n) :
    koszulScalarProj Q n (koszulBasisGen Q i) = 0 := by
  rw [koszulBasisGen_def, koszulScalarProj_ι]

section
variable {Q : Type*} [CommRing Q]

/-- `koszulScalarProj Q n` vanishes on every homogeneous component of nonzero degree. -/
theorem koszulScalarProj_eq_zero_of_mem_ne_zero {n : ℕ} {p : ℤ} (hp : p ≠ 0)
    {u : _root_.ExteriorAlgebra Q (Fin n → Q)} (hu : u ∈ koszulGrading Q (Fin n → Q) p) :
    koszulScalarProj Q n u = 0 := by
  rcases lt_or_gt_of_ne hp with hp_neg | hp_pos
  · set d : ℕ := (-p - 1).toNat; have hp_eq : p = -((d + 1 : ℕ) : ℤ) := by omega
    rw [hp_eq, koszulGrading_neg_natCast, _root_.ExteriorAlgebra.exteriorPower, pow_succ'] at hu
    refine Submodule.mul_induction_on hu (fun x hx _ _ ↦ ?_)
      (fun _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    obtain ⟨v, rfl⟩ := hx; rw [map_mul, koszulScalarProj_ι, zero_mul]
  · rw [koszulGrading_of_pos hp_pos, Submodule.mem_bot] at hu; rw [hu, map_zero]

/-- On `koszulGrading Q (Fin n → Q) 0`, `algebraMap Q _` inverts `koszulScalarProj Q n`. -/
theorem algebraMap_koszulScalarProj_of_mem_zero {n : ℕ}
    {u : _root_.ExteriorAlgebra Q (Fin n → Q)} (hu : u ∈ koszulGrading Q (Fin n → Q) 0) :
    algebraMap Q (_root_.ExteriorAlgebra Q (Fin n → Q)) (koszulScalarProj Q n u) = u := by
  rw [koszulGrading_zero, _root_.ExteriorAlgebra.exteriorPower, pow_zero] at hu
  obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hu; rw [koszulScalarProj_algebraMap]

end

/-- `koszulScalarProj Q n` is invariant under `CliffordAlgebra.involute`. -/
@[simp, grind =] theorem koszulScalarProj_involute (Q : Type*) [CommRing Q] (n : ℕ)
    (u : _root_.ExteriorAlgebra Q (Fin n → Q)) :
    koszulScalarProj Q n (CliffordAlgebra.involute (Q := (0 : QuadraticForm Q (Fin n → Q))) u) =
      koszulScalarProj Q n u := by
  induction u using DirectSum.Decomposition.inductionOn (koszulGrading Q (Fin n → Q)) with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | @homogeneous p x =>
    rw [involute_of_mem_koszulGrading x.2]
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul Q, map_smul,
        koszulScalarProj_eq_zero_of_mem_ne_zero hp x.2, smul_zero]

section
variable {Q : Type*} [CommRing Q]

/-- `koszulSeqAugmentation f` factors as quotient reduction modulo `Ideal.span (Set.range f)`
composed with `koszulScalarProj Q n`. -/
@[grind =] theorem koszulSeqAugmentation_eq_mk_koszulScalarProj {n : ℕ} (f : Fin n → Q)
    (u : _root_.ExteriorAlgebra Q (Fin n → Q)) :
    koszulSeqAugmentation f u =
      Ideal.Quotient.mk (Ideal.span (Set.range f)) (koszulScalarProj Q n u) := by
  have hhom : (koszulSeqAugmentation f).toGradedAlgHom.toAlgHom =
      (Ideal.Quotient.mkₐ Q (Ideal.span (Set.range f))).comp (koszulScalarProj Q n) := by
    ext v; simp [koszulScalarProj_ι]
  exact AlgHom.congr_fun hhom u

/-- Residue ring homomorphism `ExteriorAlgebra Q (Fin n → Q) →+* R` induced by `ρ : Q →+* R`. -/
@[expose] def koszulResidueHom {R : Type*} [CommRing R] (ρ : Q →+* R) (n : ℕ) :
    _root_.ExteriorAlgebra Q (Fin n → Q) →+* R :=
  ρ.comp (koszulScalarProj Q n).toRingHom

/-- Definitional unfolding of `koszulResidueHom`. -/
theorem koszulResidueHom_def {R : Type*} [CommRing R] (ρ : Q →+* R) (n : ℕ) :
    koszulResidueHom ρ n = ρ.comp (koszulScalarProj Q n).toRingHom := rfl

/-- Evaluation of `koszulResidueHom ρ n`. -/
theorem koszulResidueHom_apply {R : Type*} [CommRing R] (ρ : Q →+* R) (n : ℕ)
    (u : _root_.ExteriorAlgebra Q (Fin n → Q)) :
    koszulResidueHom ρ n u = ρ (koszulScalarProj Q n u) := rfl

/-- `koszulResidueHom ρ n` acts on embedded scalars `algebraMap Q _ r` as `ρ r`. -/
@[simp, grind =] theorem koszulResidueHom_algebraMap {R : Type*} [CommRing R] (ρ : Q →+* R)
    (n : ℕ) (r : Q) :
    koszulResidueHom ρ n (algebraMap Q (_root_.ExteriorAlgebra Q (Fin n → Q)) r) = ρ r := by
  rw [koszulResidueHom_apply, koszulScalarProj_algebraMap]

/-- `koszulResidueHom ρ n` vanishes on exterior generators `ι Q v`. -/
@[simp, grind =] theorem koszulResidueHom_ι {R : Type*} [CommRing R] (ρ : Q →+* R) (n : ℕ)
    (v : Fin n → Q) : koszulResidueHom ρ n (_root_.ExteriorAlgebra.ι Q v) = 0 := by
  rw [koszulResidueHom_apply, koszulScalarProj_ι, map_zero]

/-- `koszulResidueHom ρ n` vanishes on standard exterior basis generators `koszulBasisGen Q i`. -/
@[simp, grind =] theorem koszulResidueHom_basisGen {R : Type*} [CommRing R] (ρ : Q →+* R)
    {n : ℕ} (i : Fin n) : koszulResidueHom ρ n (koszulBasisGen Q i) = 0 := by
  rw [koszulBasisGen_def, koszulResidueHom_ι]

private lemma koszulScalarProj_diff_mem_span {n : ℕ} (f : Fin n → Q)
    (u : _root_.ExteriorAlgebra Q (Fin n → Q)) :
    koszulScalarProj Q n (koszulSeqDifferential f u) ∈ Ideal.span (Set.range f) := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← koszulSeqAugmentation_eq_mk_koszulScalarProj]
  exact ((koszulSeqAugmentation f).map_d u).symm

/-- `koszulResidueHom ρ n` annihilates `koszulSeqDifferential f u` whenever `ρ` vanishes on all
`f i`. -/
theorem koszulResidueHom_comp_differential_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    {ρ : Q →+* R} {f : Fin n → Q} (hρ : ∀ i, ρ (f i) = 0)
    (u : _root_.ExteriorAlgebra Q (Fin n → Q)) :
    koszulResidueHom ρ n (koszulSeqDifferential f u) = 0 := by
  have hle : Ideal.span (Set.range f) ≤ RingHom.ker ρ :=
    Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hρ i)
  exact hle (koszulScalarProj_diff_mem_span f u)

/-- If every `f i` annihilates a `Q`-module `M`, then
`koszulScalarProj Q n (koszulSeqDifferential f a)` annihilates every element of `M`. -/
theorem koszulScalarProj_differential_smul_eq_zero {M : Type*} [AddCommGroup M] [Module Q M]
    {n : ℕ} {f : Fin n → Q} (hfM : ∀ i (v : M), f i • v = 0)
    (a : _root_.ExteriorAlgebra Q (Fin n → Q)) (v : M) :
    koszulScalarProj Q n (koszulSeqDifferential f a) • v = 0 := by
  let I : Ideal Q :=
    { carrier := {r | r • v = 0}
      zero_mem' := zero_smul Q v
      add_mem' := fun {x y} hx hy ↦ by change (x + y) • v = 0; rw [add_smul, hx, hy, add_zero]
      smul_mem' := fun c {x} hx ↦ by change (c * x) • v = 0; rw [mul_smul, hx, smul_zero] }
  exact (Ideal.span_le (I := I)).mpr (by rintro _ ⟨i, rfl⟩; exact hfM i v)
    (koszulScalarProj_diff_mem_span f a)

end

end KoszulHelpers

/-! ### 2. Row-Finite Koszul Twisting Cocycles and Automatic Well-Foundedness -/

section TwistingCocycle

/-- A row-finite **Koszul twisting cocycle** on an `ℕ`-indexed generator family `(P, ind)` over
the Koszul DG algebra `ExteriorAlgebra Q (Fin n → Q)` attached to `f : Fin n → Q`. -/
@[ext]
structure KoszulTwistingCocycle (Q : Type*) [CommRing Q] {n : ℕ} (f : Fin n → Q)
    (P : Type*) (ind : P → ℕ) where
  /-- Underlying row-finite twisting cocycle in `TauCeti`. -/
  toRowFinite : TauCeti.RowFiniteTwistingCocycle
    (koszulGrading Q (Fin n → Q)) (koszulSeqDifferential f) P (fun x ↦ (ind x : ℤ))

namespace KoszulTwistingCocycle

section
variable {Q : Type*} [CommRing Q] {n : ℕ} {f : Fin n → Q} {P : Type*} {ind : P → ℕ}

/-- Finitely supported twisting row issuing from each generator `x : P`. -/
abbrev entry (m : KoszulTwistingCocycle Q f P ind) :
    P → (P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) :=
  m.toRowFinite.m

/-- Each coefficient `m.entry x y` is homogeneous of cohomological degree
`ind y - ind x + 1`. -/
theorem entry_mem (m : KoszulTwistingCocycle Q f P ind) (x y : P) :
    m.entry x y ∈ koszulGrading Q (Fin n → Q) ((ind y : ℤ) - (ind x : ℤ) + 1) :=
  m.toRowFinite.mem_graded x y

/-- Row-finite Maurer–Cartan twisting equation. -/
theorem maurer_cartan (m : KoszulTwistingCocycle Q f P ind) (x z : P) :
    koszulSeqDifferential f (m.entry x z) +
      (m.entry x).sum (fun y mxy ↦
        ((ind y : ℤ) - (ind x : ℤ) + 1).negOnePow • (mxy * m.entry y z)) = 0 := by
  rw [m.toRowFinite.twisting_apply x z, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rw [show (ind y : ℤ) - (ind x : ℤ) + 1 = -((ind x : ℤ) - (ind y : ℤ)) + 1 by ring,
    Int.negOnePow_succ, Int.negOnePow_neg, Units.neg_smul, add_neg_cancel]

/-- Construct a `KoszulTwistingCocycle` from a row assignment `entry`, degree condition
`entry_mem`, and Maurer–Cartan equation `maurer_cartan`. -/
@[expose] noncomputable def ofEntry
    (entry : P → (P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)))
    (entry_mem : ∀ x y,
      entry x y ∈ koszulGrading Q (Fin n → Q) ((ind y : ℤ) - (ind x : ℤ) + 1))
    (maurer_cartan : ∀ x z,
      koszulSeqDifferential f (entry x z) +
        (entry x).sum (fun y mxy ↦
          ((ind y : ℤ) - (ind x : ℤ) + 1).negOnePow • (mxy * entry y z)) = 0) :
    KoszulTwistingCocycle Q f P ind where
  toRowFinite :=
    { m := entry
      mem_graded := entry_mem
      twisting := fun x ↦ by
        ext z
        simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
          Finsupp.sum_apply, Finsupp.smul_apply, smul_eq_mul]
        have hmc := eq_neg_of_add_eq_zero_left (maurer_cartan x z)
        rw [hmc, Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [show (ind y : ℤ) - (ind x : ℤ) + 1 = -((ind x : ℤ) - (ind y : ℤ)) + 1 by ring,
          Int.negOnePow_succ, Int.negOnePow_neg, Units.neg_smul, neg_neg] }

/-- Extracting the row family from `KoszulTwistingCocycle.ofEntry` recovers `entry`. -/
@[simp, grind =] theorem ofEntry_entry
    (entry : P → (P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)))
    (entry_mem : ∀ x y,
      entry x y ∈ koszulGrading Q (Fin n → Q) ((ind y : ℤ) - (ind x : ℤ) + 1))
    (maurer_cartan : ∀ x z,
      koszulSeqDifferential f (entry x z) +
        (entry x).sum (fun y mxy ↦
          ((ind y : ℤ) - (ind x : ℤ) + 1).negOnePow • (mxy * entry y z)) = 0) :
    (KoszulTwistingCocycle.ofEntry entry entry_mem maurer_cartan).entry = entry := rfl

/-- Extensionality in terms of individual matrix entries `m.entry x y`. -/
theorem ext_entry {m₁ m₂ : KoszulTwistingCocycle Q f P ind}
    (h : ∀ x y, m₁.entry x y = m₂.entry x y) : m₁ = m₂ :=
  KoszulTwistingCocycle.ext (TauCeti.RowFiniteTwistingCocycle.ext h)

end

/-- The zero twisting cocycle on `(P, ind)`. -/
@[expose] noncomputable def zero (Q : Type*) [CommRing Q] {n : ℕ} (f : Fin n → Q)
    (P : Type*) (ind : P → ℕ) : KoszulTwistingCocycle Q f P ind :=
  ⟨0⟩

/-- Every row of `KoszulTwistingCocycle.zero` is `0`. -/
@[simp, grind =] theorem zero_entry (Q : Type*) [CommRing Q] {n : ℕ} (f : Fin n → Q) (P : Type*)
    (ind : P → ℕ) (x : P) : (KoszulTwistingCocycle.zero Q f P ind).entry x = 0 := rfl

section
variable {Q : Type*} [CommRing Q] {n : ℕ} {f : Fin n → Q} {P : Type*} {ind : P → ℕ}

/-- One-sidedness: since `koszulGrading` vanishes in positive degrees, `m.entry x y = 0` whenever
`ind x ≤ ind y`. -/
theorem entry_eq_zero_of_le (m : KoszulTwistingCocycle Q f P ind) {x y : P} (h : ind x ≤ ind y) :
    m.entry x y = 0 := by
  have hm := m.entry_mem x y
  rw [koszulGrading_of_pos (by omega), Submodule.mem_bot] at hm; exact hm

/-- Every diagonal entry `m.entry x x` of a `KoszulTwistingCocycle` vanishes. -/
@[simp, grind =] theorem entry_self (m : KoszulTwistingCocycle Q f P ind) (x : P) :
    m.entry x x = 0 := m.entry_eq_zero_of_le le_rfl

/-- Every nonzero entry `m.entry x y ≠ 0` strictly lowers the generator index `ind`. -/
theorem ind_lt_of_entry_ne_zero (m : KoszulTwistingCocycle Q f P ind) {x y : P}
    (h : m.entry x y ≠ 0) : ind y < ind x := by
  by_contra hle; exact h (m.entry_eq_zero_of_le (not_lt.mp hle))

/-- Automatic well-foundedness: the support relation `fun y x ↦ m.entry x y ≠ 0` is well-founded
for every `KoszulTwistingCocycle` on `ind : P → ℕ`. -/
theorem wellFounded_entry_ne_zero (m : KoszulTwistingCocycle Q f P ind) :
    WellFounded (fun y x : P ↦ m.entry x y ≠ 0) :=
  Subrelation.wf (fun h ↦ Finsupp.mem_support_iff.mpr h)
    (m.toRowFinite.wellFounded_mem_support
      (fun x y hxy ↦ m.entry_eq_zero_of_le (x := x) (y := y) (Int.ofNat_le.mp hxy))
      (fun x ↦ Int.natCast_nonneg (ind x)))

end

end KoszulTwistingCocycle

end TwistingCocycle

/-! ### 3. Twisted Semifree DG `E`-Modules and Cell Attachment -/

section SemifreeModule

/-- The cohomological `ℤ`-grading on `P →₀ ExteriorAlgebra Q (Fin n → Q)` placing generator
`x : P` in cohomological degree `-(ind x : ℤ)`. -/
abbrev semifreeGrading (Q : Type*) [CommRing Q] (n : ℕ) {P : Type*} (ind : P → ℕ)
    (q : ℤ) : Submodule Q (P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) :=
  TauCeti.rowFiniteTotalGrading (koszulGrading Q (Fin n → Q)) (fun x ↦ (ind x : ℤ)) q

/-- Definitional unfolding of `semifreeGrading`. -/
theorem semifreeGrading_def (Q : Type*) [CommRing Q] (n : ℕ) {P : Type*} (ind : P → ℕ)
    (q : ℤ) :
    (semifreeGrading Q n ind q : Set (P →₀ _root_.ExteriorAlgebra Q (Fin n → Q))) =
      {u | ∀ x, u x ∈ koszulGrading Q (Fin n → Q) (q + (ind x : ℤ))} :=
  Set.ext fun _ ↦ TauCeti.mem_rowFiniteTotalGrading_iff _ _

section
variable {Q : Type*} [CommRing Q] {n : ℕ} {P : Type*} {ind : P → ℕ}

/-- Membership characterization for `semifreeGrading`. -/
theorem mem_semifreeGrading_iff {q : ℤ}
    {u : P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)} :
    u ∈ semifreeGrading Q n ind q ↔
      ∀ x, u x ∈ koszulGrading Q (Fin n → Q) (q + (ind x : ℤ)) :=
  TauCeti.mem_rowFiniteTotalGrading_iff _ _

end

/-- `semifreeGrading Q n ind q` vanishes in every strictly positive degree `0 < q`. -/
theorem semifreeGrading_of_pos (Q : Type*) [CommRing Q] (n : ℕ) {P : Type*} (ind : P → ℕ)
    {q : ℤ} (hq : 0 < q) : semifreeGrading Q n ind q = ⊥ := by
  rw [eq_bot_iff]; intro u hu; rw [Submodule.mem_bot]; ext x
  have hx := (TauCeti.mem_rowFiniteTotalGrading_iff _ _).mp hu x
  rw [koszulGrading_of_pos (by omega), Submodule.mem_bot] at hx; exact hx

section
variable {Q : Type*} [CommRing Q] {n : ℕ} {P : Type*} {ind : P → ℕ}

/-- Characterization of when a single elementary vector `Finsupp.single x a` lies in
`semifreeGrading Q n ind q`. -/
@[simp high] theorem single_mem_semifreeGrading_iff (x : P)
    (a : _root_.ExteriorAlgebra Q (Fin n → Q)) (q : ℤ) :
    Finsupp.single x a ∈ semifreeGrading Q n ind q ↔
      a ∈ koszulGrading Q (Fin n → Q) (q + (ind x : ℤ)) := by
  classical
  rw [TauCeti.mem_rowFiniteTotalGrading_iff]
  refine ⟨fun h ↦ by simpa using h x, fun ha y ↦ ?_⟩
  by_cases hy : x = y
  · subst hy; simpa using ha
  · simp [Finsupp.single_eq_of_ne (Ne.symm hy)]

/-- Pointwise left multiplication by a degree-`p` element of `ExteriorAlgebra Q (Fin n → Q)` shifts
`semifreeGrading` by `p`. -/
theorem smul_mem_semifreeGrading {p q : ℤ} {b : _root_.ExteriorAlgebra Q (Fin n → Q)}
    (hb : b ∈ koszulGrading Q (Fin n → Q) p) {u : P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)}
    (hu : u ∈ semifreeGrading Q n ind q) : b • u ∈ semifreeGrading Q n ind (p + q) :=
  SetLike.GradedSMul.smul_mem hb hu

private lemma sum_single_mul (c : _root_.ExteriorAlgebra Q (Fin n → Q))
    (v : P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) :
    v.sum (fun y a ↦ Finsupp.single y (c * a)) = c • v := by
  classical
  ext y; rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.sum_apply, Finsupp.sum]
  by_cases hy : y ∈ v.support
  · rw [Finset.sum_eq_single y (fun z _ hzy ↦ Finsupp.single_eq_of_ne hzy.symm)
      (fun h ↦ absurd hy h), Finsupp.single_eq_same]
  · rw [Finset.sum_eq_zero (fun z hz ↦ Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hz hy).symm),
      Finsupp.notMem_support_iff.mp hy, mul_zero]

private lemma koszulTwist_one_eq_involute (a : _root_.ExteriorAlgebra Q (Fin n → Q)) :
    (TauCeti.InternalGrading.ofDecomposition (koszulGrading Q (Fin n → Q))).koszulTwist 1 a =
      CliffordAlgebra.involute (Q := (0 : QuadraticForm Q (Fin n → Q))) a := by
  induction a using DirectSum.Decomposition.inductionOn (koszulGrading Q (Fin n → Q)) with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous p x =>
    rw [TauCeti.koszulTwist_one_eq_negOnePow_smul (R := Q) x.2,
      involute_of_mem_koszulGrading x.2]

namespace KoszulTwistingCocycle

variable {f : Fin n → Q}

/-- The twisted `Q`-linear differential `D_m` on `P →₀ ExteriorAlgebra Q (Fin n → Q)`. -/
noncomputable abbrev diff (m : KoszulTwistingCocycle Q f P ind) :
    (P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) →ₗ[Q]
      (P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) :=
  TauCeti.rowFiniteTwistedDifferential (𝒜 := koszulGrading Q (Fin n → Q))
    (d := koszulSeqDifferential f) m.toRowFinite.m

/-- Scalar-action rewrite of `m.diff (Finsupp.single x a)`. -/
theorem diff_single_eq_add_smul (m : KoszulTwistingCocycle Q f P ind) (x : P)
    (a : _root_.ExteriorAlgebra Q (Fin n → Q)) :
    m.diff (Finsupp.single x a) =
      Finsupp.single x (koszulSeqDifferential f a) +
        CliffordAlgebra.involute (Q := (0 : QuadraticForm Q (Fin n → Q))) a • m.entry x := by
  rw [TauCeti.rowFiniteTwistedDifferential_single_koszulTwist, koszulTwist_one_eq_involute]

/-- Evaluation of `m.diff` on an elementary vector `Finsupp.single x a`. -/
@[simp, grind =] theorem diff_single (m : KoszulTwistingCocycle Q f P ind) (x : P)
    (a : _root_.ExteriorAlgebra Q (Fin n → Q)) :
    m.diff (Finsupp.single x a) =
      Finsupp.single x (koszulSeqDifferential f a) +
        (m.entry x).sum (fun y mxy ↦ Finsupp.single y
          (CliffordAlgebra.involute (Q := (0 : QuadraticForm Q (Fin n → Q))) a * mxy)) := by
  rw [diff_single_eq_add_smul, sum_single_mul]

/-- Definitional unfolding of `KoszulTwistingCocycle.diff`. -/
theorem diff_def (m : KoszulTwistingCocycle Q f P ind)
    (u : P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) :
    m.diff u = u.sum fun x a ↦
      Finsupp.single x (koszulSeqDifferential f a) +
        (m.entry x).sum (fun y mxy ↦ Finsupp.single y
          (CliffordAlgebra.involute (Q := (0 : QuadraticForm Q (Fin n → Q))) a * mxy)) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ hu₁ hu₂ =>
    rw [map_add, hu₁, hu₂, Finsupp.sum_add_index']
    · intro x; simp [Finsupp.sum]
    · intro x a b
      simp only [map_add, add_mul, Finsupp.single_add, Finsupp.sum]
      rw [Finset.sum_add_distrib]; abel
  | single x a =>
    rw [diff_single, Finsupp.sum_single_index]
    simp [Finsupp.sum]

/-- Evaluation of `m.diff` on a generator `Finsupp.single x 1` recovers its twisting row
`m.entry x`. -/
@[grind =] theorem diff_single_one (m : KoszulTwistingCocycle Q f P ind) (x : P) :
    m.diff (Finsupp.single x 1) = m.entry x :=
  m.toRowFinite.differential_single_one (isDGAlgebra_koszulSeq f) x

/-- Evaluation of `m.diff` on a homogeneous elementary vector `Finsupp.single x a` with
`a ∈ koszulGrading Q (Fin n → Q) p`. -/
theorem diff_single_of_mem_koszulGrading (m : KoszulTwistingCocycle Q f P ind) (x : P) {p : ℤ}
    {a : _root_.ExteriorAlgebra Q (Fin n → Q)} (ha : a ∈ koszulGrading Q (Fin n → Q) p) :
    m.diff (Finsupp.single x a) =
      Finsupp.single x (koszulSeqDifferential f a) +
        p.negOnePow • (m.entry x).sum (fun y mxy ↦ Finsupp.single y (a * mxy)) := by
  rw [TauCeti.rowFiniteTwistedDifferential_single m.toRowFinite.m x ha, sum_single_mul]

/-- Graded Leibniz rule for `m.diff` under left multiplication by an arbitrary element of
`ExteriorAlgebra Q (Fin n → Q)`. -/
theorem diff_smul (m : KoszulTwistingCocycle Q f P ind)
    (b : _root_.ExteriorAlgebra Q (Fin n → Q))
    (u : P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) :
    m.diff (b • u) =
      koszulSeqDifferential f b • u +
        CliffordAlgebra.involute (Q := (0 : QuadraticForm Q (Fin n → Q))) b • m.diff u := by
  induction b using DirectSum.Decomposition.inductionOn (koszulGrading Q (Fin n → Q)) with
  | zero => simp
  | add b₁ b₂ hb₁ hb₂ => simp only [add_smul, map_add, hb₁, hb₂]; abel
  | @homogeneous p b =>
    rw [TauCeti.rowFiniteTwistedDifferential_smul m.toRowFinite.m (isDGAlgebra_koszulSeq f) b.2,
      involute_of_mem_koszulGrading b.2, smul_assoc]

/-- Graded Leibniz rule for `m.diff` under left multiplication by a homogeneous element of
`koszulGrading Q (Fin n → Q) p`. -/
theorem diff_smul_of_mem_koszulGrading (m : KoszulTwistingCocycle Q f P ind) {p : ℤ}
    {b : _root_.ExteriorAlgebra Q (Fin n → Q)} (hb : b ∈ koszulGrading Q (Fin n → Q) p)
    (u : P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) :
    m.diff (b • u) = koszulSeqDifferential f b • u + p.negOnePow • (b • m.diff u) :=
  TauCeti.rowFiniteTwistedDifferential_smul m.toRowFinite.m (isDGAlgebra_koszulSeq f) hb u

/-- `m.diff` shifts `semifreeGrading` by `+1`. -/
theorem diff_mem_semifreeGrading (m : KoszulTwistingCocycle Q f P ind) {q : ℤ}
    {u : P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)} (hu : u ∈ semifreeGrading Q n ind q) :
    m.diff u ∈ semifreeGrading Q n ind (q + 1) :=
  TauCeti.rowFiniteTwistedDifferential_mem_totalGrading m.toRowFinite.m
    (isDGAlgebra_koszulSeq f) m.toRowFinite.mem_graded hu

/-- `m.diff` squares to `0` on every vector. -/
@[simp, grind =] theorem diff_diff (m : KoszulTwistingCocycle Q f P ind)
    (u : P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) : m.diff (m.diff u) = 0 :=
  m.toRowFinite.differential_sq_zero (isDGAlgebra_koszulSeq f) u

/-- Composition `m.diff ∘ m.diff` vanishes. -/
@[simp, grind =] theorem diff_comp_diff (m : KoszulTwistingCocycle Q f P ind) :
    m.diff.comp m.diff = 0 := LinearMap.ext fun u ↦ m.diff_diff u

/-! #### Single-stage cell attachment -/

private lemma sumElim_natCast {C : Type*} (ind : P → ℕ) (r : ℕ) (z : P ⊕ C) :
    ((Sum.elim ind (fun _ ↦ r + 1) z : ℕ) : ℤ) =
      Sum.elim (fun x ↦ (ind x : ℤ)) (fun _ ↦ ((r + 1 : ℕ) : ℤ)) z := by
  cases z <;> rfl

/-- Attach generators `C` of index `r + 1` along prescribed degree-`(-r)` cocycles `α c` of
`m.diff`. -/
@[expose] noncomputable def attach {C : Type*} (m : KoszulTwistingCocycle Q f P ind) (r : ℕ)
    (α : C → (P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)))
    (hα_mem : ∀ c, α c ∈ semifreeGrading Q n ind (-(r : ℤ)))
    (hα_diff : ∀ c, m.diff (α c) = 0) :
    KoszulTwistingCocycle Q f (P ⊕ C) (Sum.elim ind fun _ ↦ r + 1) where
  toRowFinite :=
    let m' := m.toRowFinite.attach (indQ := fun _ : C ↦ ((r + 1 : ℕ) : ℤ)) α
      (fun c y ↦ by
        convert (mem_semifreeGrading_iff.mp (hα_mem c)) y using 2; push_cast; ring)
      hα_diff
    { m := m'.m
      mem_graded := fun z w ↦ by simpa only [sumElim_natCast] using m'.mem_graded z w
      twisting := fun z ↦ by simpa only [sumElim_natCast] using m'.twisting z }

/-- The row of an old generator `Sum.inl x` in `m.attach` is
`Finsupp.mapDomain Sum.inl (m.entry x)`. -/
@[simp, grind =] theorem attach_entry_inl {C : Type*} (m : KoszulTwistingCocycle Q f P ind) (r : ℕ)
    (α : C → (P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)))
    (hα_mem : ∀ c, α c ∈ semifreeGrading Q n ind (-(r : ℤ)))
    (hα_diff : ∀ c, m.diff (α c) = 0) (x : P) :
    (m.attach r α hα_mem hα_diff).entry (Sum.inl x) = Finsupp.mapDomain Sum.inl (m.entry x) :=
  TauCeti.RowFiniteTwistingCocycle.attach_m_inl m.toRowFinite _ hα_diff x

/-- The row of an attached generator `Sum.inr c` in `m.attach` is
`Finsupp.mapDomain Sum.inl (α c)`. -/
@[simp, grind =] theorem attach_entry_inr {C : Type*} (m : KoszulTwistingCocycle Q f P ind) (r : ℕ)
    (α : C → (P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)))
    (hα_mem : ∀ c, α c ∈ semifreeGrading Q n ind (-(r : ℤ)))
    (hα_diff : ∀ c, m.diff (α c) = 0) (c : C) :
    (m.attach r α hα_mem hα_diff).entry (Sum.inr c) = Finsupp.mapDomain Sum.inl (α c) :=
  TauCeti.RowFiniteTwistingCocycle.attach_m_inr m.toRowFinite _ hα_diff c

/-- Inclusion `Finsupp.mapDomain Sum.inl` intertwines `m.diff` with the differential of
`m.attach`. -/
@[simp, grind =] theorem attach_diff_mapDomain_inl {C : Type*}
    (m : KoszulTwistingCocycle Q f P ind) (r : ℕ)
    (α : C → (P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)))
    (hα_mem : ∀ c, α c ∈ semifreeGrading Q n ind (-(r : ℤ)))
    (hα_diff : ∀ c, m.diff (α c) = 0) (u : P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) :
    (m.attach r α hα_mem hα_diff).diff (Finsupp.mapDomain Sum.inl u) =
      Finsupp.mapDomain Sum.inl (m.diff u) :=
  TauCeti.RowFiniteTwistingCocycle.attach_differential_mapDomain_inl m.toRowFinite _ hα_diff u

/-- Applying the differential of `m.attach` to `Finsupp.single (Sum.inr c) 1` produces
`Finsupp.mapDomain Sum.inl (α c)`. -/
@[grind =] theorem attach_diff_single_inr_one {C : Type*}
    (m : KoszulTwistingCocycle Q f P ind) (r : ℕ)
    (α : C → (P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)))
    (hα_mem : ∀ c, α c ∈ semifreeGrading Q n ind (-(r : ℤ)))
    (hα_diff : ∀ c, m.diff (α c) = 0) (c : C) :
    (m.attach r α hα_mem hα_diff).diff (Finsupp.single (Sum.inr c) 1) =
      Finsupp.mapDomain Sum.inl (α c) :=
  TauCeti.RowFiniteTwistingCocycle.attach_differential_single_inr_one m.toRowFinite _ hα_diff
    (isDGAlgebra_koszulSeq f) c

end KoszulTwistingCocycle

end

end SemifreeModule

/-! ### 4. Semifree Augmentations and Semifree Resolutions -/

section AugmentationsAndResolutions

variable {Q : Type*} [CommRing Q] {n : ℕ} {f : Fin n → Q} {P : Type*} {ind : P → ℕ}
  {M : Type*} [AddCommGroup M] [Module Q M]

/-- An augmentation of a twisted semifree module `m` onto a `Q`-module `M` (viewed as a DG
`E`-module concentrated in degree `0`). -/
structure IsSemifreeAugmentation (m : KoszulTwistingCocycle Q f P ind)
    (ε : (P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) →ₗ[Q] M) : Prop where
  /-- Left `ExteriorAlgebra` action acts via `koszulScalarProj Q n`. -/
  map_smul_koszul : ∀ (b : _root_.ExteriorAlgebra Q (Fin n → Q)) u,
    ε (b • u) = (koszulScalarProj Q n b) • ε u
  /-- Generators of strictly positive index vanish under `ε`. -/
  map_single_of_ind_ne_zero : ∀ x : P, ind x ≠ 0 → ε (Finsupp.single x 1) = 0
  /-- `ε` vanishes on the image of `m.diff`. -/
  map_diff : ∀ u, ε (m.diff u) = 0

/-- Equational characterization of `IsSemifreeAugmentation`. -/
@[grind =] theorem isSemifreeAugmentation_iff (m : KoszulTwistingCocycle Q f P ind)
    (ε : (P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) →ₗ[Q] M) :
    IsSemifreeAugmentation m ε ↔
      (∀ (b : _root_.ExteriorAlgebra Q (Fin n → Q)) u,
        ε (b • u) = (koszulScalarProj Q n b) • ε u) ∧
      (∀ x : P, ind x ≠ 0 → ε (Finsupp.single x 1) = 0) ∧ (∀ u, ε (m.diff u) = 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Every semifree augmentation vanishes on homogeneous elements of nonzero total degree. -/
theorem IsSemifreeAugmentation.eq_zero_of_mem_ne_zero {m : KoszulTwistingCocycle Q f P ind}
    {ε : (P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) →ₗ[Q] M}
    (hε : IsSemifreeAugmentation m ε) {q : ℤ} (hq : q ≠ 0)
    {u : P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)} (hu : u ∈ semifreeGrading Q n ind q) :
    ε u = 0 := by
  classical
  rw [← Finsupp.sum_single u, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [← Finsupp.smul_single_one x (u x), hε.map_smul_koszul]
  rcases eq_or_ne (ind x) 0 with hix | hix
  · rw [koszulScalarProj_eq_zero_of_mem_ne_zero (by omega) (mem_semifreeGrading_iff.mp hu x),
      zero_smul]
  · rw [hε.map_single_of_ind_ne_zero x hix, smul_zero]

/-- A **semifree Koszul resolution** of a `Q`-module `M`: an augmentation `(m, ε)` that induces
a surjection on degree `0` and is exact in degree `0` and all strictly negative degrees. -/
structure IsSemifreeResolution (m : KoszulTwistingCocycle Q f P ind)
    (ε : (P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) →ₗ[Q] M) : Prop
    extends IsSemifreeAugmentation m ε where
  /-- Every element of `M` lifts to degree `0`. -/
  surjective_zero : ∀ v : M, ∃ z ∈ semifreeGrading Q n ind 0, ε z = v
  /-- Every degree-`0` cycle in `ker ε` is a boundary from degree `-1`. -/
  exact_zero : ∀ z ∈ semifreeGrading Q n ind 0, ε z = 0 →
    ∃ w ∈ semifreeGrading Q n ind (-1), m.diff w = z
  /-- Every cocycle in strictly negative degree `q < 0` is a boundary from degree `q - 1`. -/
  exact_neg : ∀ q : ℤ, q < 0 → ∀ z ∈ semifreeGrading Q n ind q, m.diff z = 0 →
    ∃ w ∈ semifreeGrading Q n ind (q - 1), m.diff w = z

/-- Equational characterization of `IsSemifreeResolution`. -/
@[grind =] theorem isSemifreeResolution_iff (m : KoszulTwistingCocycle Q f P ind)
    (ε : (P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) →ₗ[Q] M) :
    IsSemifreeResolution m ε ↔
      IsSemifreeAugmentation m ε ∧
      (∀ v : M, ∃ z ∈ semifreeGrading Q n ind 0, ε z = v) ∧
      (∀ z ∈ semifreeGrading Q n ind 0, ε z = 0 →
        ∃ w ∈ semifreeGrading Q n ind (-1), m.diff w = z) ∧
      (∀ q : ℤ, q < 0 → ∀ z ∈ semifreeGrading Q n ind q, m.diff z = 0 →
        ∃ w ∈ semifreeGrading Q n ind (q - 1), m.diff w = z) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- The augmentation map of any semifree resolution is surjective. -/
theorem IsSemifreeResolution.surjective {m : KoszulTwistingCocycle Q f P ind}
    {ε : (P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) →ₗ[Q] M}
    (hres : IsSemifreeResolution m ε) : Function.Surjective ε := fun v ↦
  let ⟨z, _, hz⟩ := hres.surjective_zero v; ⟨z, hz⟩

end AugmentationsAndResolutions

/-! ### 5. Interior Contractions and Semifree Eisenbud–Gulliksen Operators -/

section ContractionsAndChiOperators

/-- The `i`-th interior contraction `θ_i = -contractLeft (LinearMap.proj i)` on
`ExteriorAlgebra Q (Fin n → Q)`, acting as a graded `Q`-derivation of cohomological degree `+1`
sending `koszulBasisGen Q j` to `-δ_{ij}`. -/
@[expose] noncomputable def koszulContraction (Q : Type*) [CommRing Q] {n : ℕ} (i : Fin n) :
    _root_.ExteriorAlgebra Q (Fin n → Q) →ₗ[Q] _root_.ExteriorAlgebra Q (Fin n → Q) :=
  -CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm Q (Fin n → Q))) (LinearMap.proj i)

/-- Definitional unfolding of `koszulContraction`. -/
theorem koszulContraction_def (Q : Type*) [CommRing Q] {n : ℕ} (i : Fin n) :
    koszulContraction Q i =
      -CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm Q (Fin n → Q))) (LinearMap.proj i) :=
  rfl

/-- `koszulContraction Q i` annihilates `1`. -/
@[simp, grind =] theorem koszulContraction_one (Q : Type*) [CommRing Q] {n : ℕ} (i : Fin n) :
    koszulContraction Q i 1 = 0 := by
  rw [koszulContraction_def, LinearMap.neg_apply, CliffordAlgebra.contractLeft_one, neg_zero]

/-- `koszulContraction Q i` annihilates embedded scalars `algebraMap Q _ r`. -/
@[simp, grind =] theorem koszulContraction_algebraMap (Q : Type*) [CommRing Q] {n : ℕ}
    (i : Fin n) (r : Q) :
    koszulContraction Q i (algebraMap Q (_root_.ExteriorAlgebra Q (Fin n → Q)) r) = 0 := by
  rw [koszulContraction_def, LinearMap.neg_apply, CliffordAlgebra.contractLeft_algebraMap, neg_zero]

/-- `koszulContraction Q i` sends an exterior generator `ι Q v` to `-algebraMap Q _ (v i)`. -/
@[simp, grind =] theorem koszulContraction_ι (Q : Type*) [CommRing Q] {n : ℕ} (i : Fin n)
    (v : Fin n → Q) :
    koszulContraction Q i (_root_.ExteriorAlgebra.ι Q v) =
      -algebraMap Q (_root_.ExteriorAlgebra Q (Fin n → Q)) (v i) := by
  rw [koszulContraction_def, LinearMap.neg_apply, CliffordAlgebra.contractLeft_ι,
    LinearMap.proj_apply]

/-- `koszulContraction Q i` sends `koszulBasisGen Q j` to `-1` when `i = j` and `0` otherwise. -/
@[simp, grind =] theorem koszulContraction_basisGen (Q : Type*) [CommRing Q] {n : ℕ}
    (i j : Fin n) :
    koszulContraction Q i (koszulBasisGen Q j) = if i = j then -1 else 0 := by
  rw [koszulBasisGen_def, koszulContraction_ι]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

/-- `koszulContraction Q i` sends `koszulBasisGen Q i` to `-1`. -/
theorem koszulContraction_basisGen_self (Q : Type*) [CommRing Q] {n : ℕ} (i : Fin n) :
    koszulContraction Q i (koszulBasisGen Q i) = -1 := by simp

section
variable {Q : Type*} [CommRing Q]

/-- `koszulContraction Q i` vanishes on `koszulBasisGen Q j` whenever `i ≠ j`. -/
theorem koszulContraction_basisGen_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    koszulContraction Q i (koszulBasisGen Q j) = 0 := by simp [hij]

/-- Graded Leibniz rule for `koszulContraction Q i` via `CliffordAlgebra.involute`. -/
theorem koszulContraction_mul {n : ℕ} (i : Fin n)
    (a b : _root_.ExteriorAlgebra Q (Fin n → Q)) :
    koszulContraction Q i (a * b) =
      koszulContraction Q i a * b +
        CliffordAlgebra.involute (Q := (0 : QuadraticForm Q (Fin n → Q))) a *
          koszulContraction Q i b := by
  simp only [koszulContraction_def, LinearMap.neg_apply, CliffordAlgebra.contractLeft_mul, neg_add,
    neg_mul, mul_neg]

/-- Graded Leibniz rule for `koszulContraction Q i` on homogeneous elements of `koszulGrading`. -/
theorem koszulContraction_leibniz {n : ℕ} (i : Fin n) {p : ℤ}
    {a : _root_.ExteriorAlgebra Q (Fin n → Q)} (ha : a ∈ koszulGrading Q (Fin n → Q) p)
    (b : _root_.ExteriorAlgebra Q (Fin n → Q)) :
    koszulContraction Q i (a * b) =
      koszulContraction Q i a * b + p.negOnePow • (a * koszulContraction Q i b) := by
  rw [koszulContraction_mul, involute_of_mem_koszulGrading ha, Units.smul_def,
    ← Int.cast_smul_eq_zsmul Q, smul_mul_assoc, Int.cast_smul_eq_zsmul, ← Units.smul_def]

/-- `koszulContraction Q i` shifts `koszulGrading Q (Fin n → Q)` by `+1`. -/
theorem koszulContraction_mem_koszulGrading {n : ℕ} (i : Fin n) {p : ℤ}
    {a : _root_.ExteriorAlgebra Q (Fin n → Q)} (ha : a ∈ koszulGrading Q (Fin n → Q) p) :
    koszulContraction Q i a ∈ koszulGrading Q (Fin n → Q) (p + 1) := by
  rw [koszulContraction_def, LinearMap.neg_apply, ← koszulDGDifferential_def]
  have hmem := (isDGAlgebra_koszul (LinearMap.proj i)).map_mem ha
  exact Submodule.neg_mem _ hmem

/-- `CliffordAlgebra.involute` anticommutes with `koszulContraction Q i`. -/
theorem koszulContraction_involute {n : ℕ} (i : Fin n)
    (a : _root_.ExteriorAlgebra Q (Fin n → Q)) :
    CliffordAlgebra.involute (Q := (0 : QuadraticForm Q (Fin n → Q))) (koszulContraction Q i a) =
      -koszulContraction Q i
        (CliffordAlgebra.involute (Q := (0 : QuadraticForm Q (Fin n → Q))) a) := by
  rw [koszulContraction_def, LinearMap.neg_apply, map_neg, CliffordAlgebra.involute_contractLeft,
    neg_neg, LinearMap.neg_apply, neg_neg]

/-- `koszulContraction Q i` squares to `0`. -/
@[simp, grind =] theorem koszulContraction_sq_zero {n : ℕ} (i : Fin n)
    (a : _root_.ExteriorAlgebra Q (Fin n → Q)) :
    koszulContraction Q i (koszulContraction Q i a) = 0 := by
  simp only [koszulContraction_def, LinearMap.neg_apply, map_neg, neg_neg,
    CliffordAlgebra.contractLeft_contractLeft]

/-- Interior contractions `koszulContraction Q i` and `koszulContraction Q j` anticommute. -/
theorem koszulContraction_anticomm {n : ℕ} (i j : Fin n)
    (a : _root_.ExteriorAlgebra Q (Fin n → Q)) :
    koszulContraction Q i (koszulContraction Q j a) +
      koszulContraction Q j (koszulContraction Q i a) = 0 := by
  simp only [koszulContraction_def, LinearMap.neg_apply, map_neg, neg_neg]
  rw [CliffordAlgebra.contractLeft_comm, neg_add_cancel]

/-- `koszulSeqDifferential f` and `koszulContraction Q i` anticommute. -/
theorem koszulSeqDifferential_koszulContraction_add {n : ℕ} (f : Fin n → Q) (i : Fin n)
    (a : _root_.ExteriorAlgebra Q (Fin n → Q)) :
    koszulSeqDifferential f (koszulContraction Q i a) +
      koszulContraction Q i (koszulSeqDifferential f a) = 0 := by
  rw [koszulSeqDifferential_def, koszulDGDifferential_def, koszulContraction_def,
    LinearMap.neg_apply, map_neg, LinearMap.neg_apply, CliffordAlgebra.contractLeft_comm, neg_neg,
    add_neg_cancel]

end

/-- Pointwise interior contraction `θ̃_i` on the semifree module
`P →₀ ExteriorAlgebra Q (Fin n → Q)` applying `koszulContraction Q i` to each coordinate. -/
@[expose] noncomputable def semifreeContraction (Q : Type*) [CommRing Q] {n : ℕ} (P : Type*)
    (i : Fin n) :
    (P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) →ₗ[Q]
      (P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) :=
  Finsupp.mapRange.linearMap (koszulContraction Q i)

/-- Definitional unfolding of `semifreeContraction`. -/
theorem semifreeContraction_def (Q : Type*) [CommRing Q] {n : ℕ} (P : Type*) (i : Fin n) :
    semifreeContraction Q P i = Finsupp.mapRange.linearMap (koszulContraction Q i) := rfl

section
variable {Q : Type*} [CommRing Q] {n : ℕ} {P : Type*}

/-- Coordinate evaluation of `semifreeContraction Q P i`. -/
@[simp, grind =] theorem semifreeContraction_apply (i : Fin n)
    (u : P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) (x : P) :
    semifreeContraction Q P i u x = koszulContraction Q i (u x) := by
  rw [semifreeContraction_def, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply]

/-- `semifreeContraction Q P i` acts on `Finsupp.single x a` by contracting the coefficient `a`. -/
@[simp, grind =] theorem semifreeContraction_single (i : Fin n) (x : P)
    (a : _root_.ExteriorAlgebra Q (Fin n → Q)) :
    semifreeContraction Q P i (Finsupp.single x a) =
      Finsupp.single x (koszulContraction Q i a) := by
  rw [semifreeContraction_def, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]

/-- `semifreeContraction Q P i` shifts `semifreeGrading Q n ind` by `+1`. -/
theorem semifreeContraction_mem_semifreeGrading {ind : P → ℕ} (i : Fin n) {q : ℤ}
    {u : P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)} (hu : u ∈ semifreeGrading Q n ind q) :
    semifreeContraction Q P i u ∈ semifreeGrading Q n ind (q + 1) :=
  mem_semifreeGrading_iff.mpr fun x ↦ by
    rw [semifreeContraction_apply, add_right_comm]
    exact koszulContraction_mem_koszulGrading i (mem_semifreeGrading_iff.mp hu x)

/-- Graded Leibniz rule for `semifreeContraction Q P i` under left multiplication by an element of
`ExteriorAlgebra Q (Fin n → Q)`. -/
theorem semifreeContraction_smul (i : Fin n)
    (b : _root_.ExteriorAlgebra Q (Fin n → Q))
    (u : P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) :
    semifreeContraction Q P i (b • u) =
      koszulContraction Q i b • u +
        CliffordAlgebra.involute (Q := (0 : QuadraticForm Q (Fin n → Q))) b •
          semifreeContraction Q P i u := by
  ext x
  simp only [semifreeContraction_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    koszulContraction_mul]

/-- `semifreeContraction Q P i` anticommutes with coordinatewise grade involution. -/
theorem semifreeContraction_involute_pointwise (i : Fin n)
    (u : P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) :
    (semifreeContraction Q P i u).mapRange
        (CliffordAlgebra.involute (Q := (0 : QuadraticForm Q (Fin n → Q)))) (map_zero _) =
      -semifreeContraction Q P i
        (u.mapRange (CliffordAlgebra.involute (Q := (0 : QuadraticForm Q (Fin n → Q))))
          (map_zero _)) := by
  ext x; simp [koszulContraction_involute]

/-- `semifreeContraction Q P i` squares to `0` on every vector. -/
@[simp, grind =] theorem semifreeContraction_sq_zero (i : Fin n)
    (u : P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) :
    semifreeContraction Q P i (semifreeContraction Q P i u) = 0 := by
  ext x; simp

/-- Interior contractions `semifreeContraction Q P i` and `semifreeContraction Q P j`
anticommute. -/
theorem semifreeContraction_anticomm (i j : Fin n)
    (u : P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) :
    semifreeContraction Q P i (semifreeContraction Q P j u) +
      semifreeContraction Q P j (semifreeContraction Q P i u) = 0 := by
  ext x; simp [koszulContraction_anticomm]

end

namespace KoszulTwistingCocycle

section
variable {Q : Type*} [CommRing Q] {n : ℕ} {f : Fin n → Q} {P : Type*} {ind : P → ℕ}

/-- The `i`-th semifree Eisenbud–Gulliksen cohomology operator
`χ_i^m = D_m ∘ θ̃_i + θ̃_i ∘ D_m` of cohomological degree `+2` on
`P →₀ ExteriorAlgebra Q (Fin n → Q)`. -/
@[expose] noncomputable def chiOp (m : KoszulTwistingCocycle Q f P ind) (i : Fin n) :
    (P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) →ₗ[Q]
      (P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) :=
  m.diff.comp (semifreeContraction Q P i) + (semifreeContraction Q P i).comp m.diff

/-- Definitional unfolding of `KoszulTwistingCocycle.chiOp`. -/
theorem chiOp_def (m : KoszulTwistingCocycle Q f P ind) (i : Fin n) :
    m.chiOp i =
      m.diff.comp (semifreeContraction Q P i) + (semifreeContraction Q P i).comp m.diff := rfl

/-- Evaluation of `m.chiOp i` as the anticommutator of `m.diff` and `semifreeContraction Q P i`. -/
theorem chiOp_apply (m : KoszulTwistingCocycle Q f P ind) (i : Fin n)
    (u : P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) :
    m.chiOp i u =
      m.diff (semifreeContraction Q P i u) + semifreeContraction Q P i (m.diff u) := rfl

/-- Scalar-action formula `m.chiOp i (Finsupp.single x a) = a • semifreeContraction Q P i
(m.entry x)` for any coefficient `a`. -/
theorem chiOp_single_eq_smul (m : KoszulTwistingCocycle Q f P ind) (i : Fin n) (x : P)
    (a : _root_.ExteriorAlgebra Q (Fin n → Q)) :
    m.chiOp i (Finsupp.single x a) = a • semifreeContraction Q P i (m.entry x) := by
  have h0 : Finsupp.single x (koszulSeqDifferential f (koszulContraction Q i a)) +
      Finsupp.single x (koszulContraction Q i (koszulSeqDifferential f a)) = 0 := by
    rw [← Finsupp.single_add, koszulSeqDifferential_koszulContraction_add, Finsupp.single_zero]
  rw [chiOp_apply, semifreeContraction_single, m.diff_single_eq_add_smul,
    m.diff_single_eq_add_smul, map_add, semifreeContraction_single, semifreeContraction_smul,
    koszulContraction_involute, CliffordAlgebra.involute_involute, neg_smul]
  conv_rhs => rw [← zero_add (a • semifreeContraction Q P i (m.entry x)), ← h0]
  abel

/-- Explicit cocycle-row formula for `m.chiOp i` on any elementary vector `Finsupp.single x a`. -/
@[simp, grind =] theorem chiOp_single (m : KoszulTwistingCocycle Q f P ind) (i : Fin n) (x : P)
    (a : _root_.ExteriorAlgebra Q (Fin n → Q)) :
    m.chiOp i (Finsupp.single x a) =
      (m.entry x).sum fun y mxy ↦ Finsupp.single y (a * koszulContraction Q i mxy) := by
  rw [m.chiOp_single_eq_smul, ← sum_single_mul, semifreeContraction_def,
    Finsupp.mapRange.linearMap_apply, Finsupp.sum_mapRange_index (fun _ ↦ by simp)]

/-- Evaluating `m.chiOp i` on a unit generator `Finsupp.single x 1` applies
`semifreeContraction Q P i` to the twisting row `m.entry x`. -/
@[simp high, grind =] theorem chiOp_single_one (m : KoszulTwistingCocycle Q f P ind) (i : Fin n)
    (x : P) :
    m.chiOp i (Finsupp.single x 1) = semifreeContraction Q P i (m.entry x) := by
  rw [m.chiOp_single_eq_smul, one_smul]

/-- `m.chiOp i` is left `ExteriorAlgebra Q (Fin n → Q)`-linear. -/
theorem chiOp_smul (m : KoszulTwistingCocycle Q f P ind) (i : Fin n)
    (b : _root_.ExteriorAlgebra Q (Fin n → Q))
    (u : P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) :
    m.chiOp i (b • u) = b • m.chiOp i u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ hu₁ hu₂ => simp only [smul_add, map_add, hu₁, hu₂]
  | single x a =>
    rw [Finsupp.smul_single, smul_eq_mul, m.chiOp_single_eq_smul, m.chiOp_single_eq_smul, mul_smul]

/-- `m.chiOp i` shifts `semifreeGrading Q n ind` by `+2`. -/
theorem chiOp_mem_semifreeGrading (m : KoszulTwistingCocycle Q f P ind) (i : Fin n) {q : ℤ}
    {u : P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)} (hu : u ∈ semifreeGrading Q n ind q) :
    m.chiOp i u ∈ semifreeGrading Q n ind (q + 2) := by
  rw [m.chiOp_apply, show q + 2 = (q + 1) + 1 by ring]
  exact add_mem (m.diff_mem_semifreeGrading (semifreeContraction_mem_semifreeGrading i hu))
    (semifreeContraction_mem_semifreeGrading i (m.diff_mem_semifreeGrading hu))

/-- `m.chiOp i` commutes with the twisted differential `m.diff`. -/
theorem diff_chiOp (m : KoszulTwistingCocycle Q f P ind) (i : Fin n)
    (u : P →₀ _root_.ExteriorAlgebra Q (Fin n → Q)) :
    m.diff (m.chiOp i u) = m.chiOp i (m.diff u) := by
  rw [m.chiOp_apply, m.chiOp_apply, map_add, m.diff_diff, zero_add, m.diff_diff, map_zero, add_zero]

/-- Operator-level commutation `m.diff ∘ m.chiOp i = m.chiOp i ∘ m.diff`. -/
theorem chiOp_comp_diff (m : KoszulTwistingCocycle Q f P ind) (i : Fin n) :
    m.diff.comp (m.chiOp i) = (m.chiOp i).comp m.diff :=
  LinearMap.ext fun u ↦ m.diff_chiOp i u

end

/-- Every Eisenbud–Gulliksen operator on the zero twisting cocycle vanishes identically. -/
@[simp, grind =] theorem zero_chiOp (Q : Type*) [CommRing Q] {n : ℕ} (f : Fin n → Q)
    (P : Type*) (ind : P → ℕ) (i : Fin n) :
    (KoszulTwistingCocycle.zero Q f P ind).chiOp i = 0 :=
  LinearMap.ext fun u ↦ by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ hu₁ hu₂ => simp [hu₁, hu₂]
    | single x a =>
      rw [LinearMap.zero_apply, (KoszulTwistingCocycle.zero Q f P ind).chiOp_single_eq_smul,
        zero_entry, map_zero, smul_zero]

end KoszulTwistingCocycle

end ContractionsAndChiOperators

/-! ### 6. Non-Vacuity Witness -/

section Witnesses

/-- Concrete non-vacuity witness over `ℤ` (`n = 1`, `f = ![0]`, `P = Bool`,
`ind = fun b ↦ if b then 0 else 2`): the two-cell twisting cocycle sending `false` to
`Finsupp.single true (-koszulBasisGen ℤ 0)` satisfies
`m.chiOp 0 (Finsupp.single false 1) = Finsupp.single true 1 ≠ 0`. -/
theorem int_zero_boolCocycle_chiOp_nontrivial :
    ∃ m : KoszulTwistingCocycle ℤ (![0] : Fin 1 → ℤ) Bool (fun b ↦ if b then 0 else 2),
      m.entry false true = -koszulBasisGen ℤ (0 : Fin 1) ∧
      m.chiOp 0 (Finsupp.single false 1) = Finsupp.single true 1 ∧
      (Finsupp.single true 1 : Bool →₀ _root_.ExteriorAlgebra ℤ (Fin 1 → ℤ)) ≠ 0 := by
  let m : KoszulTwistingCocycle ℤ (![0] : Fin 1 → ℤ) Bool (fun b ↦ if b then 0 else 2) :=
    .ofEntry
      (fun b ↦ if b then 0 else Finsupp.single true (-koszulBasisGen ℤ (0 : Fin 1)))
      (fun x y ↦ by
        cases x <;> cases y
        · simp
        · simpa using neg_mem (koszulBasisGen_mem ℤ (0 : Fin 1))
        · simp
        · simp)
      (fun x z ↦ by
        cases x
        · change koszulSeqDifferential ![0]
              (Finsupp.single true (-koszulBasisGen ℤ (0 : Fin 1)) z) +
            (Finsupp.single true (-koszulBasisGen ℤ (0 : Fin 1))).sum
              (fun y mxy ↦ (((if y then 0 else 2 : ℕ) : ℤ) - 2 + 1).negOnePow •
                (mxy * (if y then 0 else
                  Finsupp.single true (-koszulBasisGen ℤ (0 : Fin 1))) z)) = 0
          rw [Finsupp.sum_single_index (by simp)]
          cases z <;> simp
        · simp)
  refine ⟨m, by simp [m], ?_, fun h0 ↦ ?_⟩
  · rw [m.chiOp_single_one]
    simp [m]
  · have htrue : (Finsupp.single true (1 : _root_.ExteriorAlgebra ℤ (Fin 1 → ℤ))) true = 0 := by
      rw [h0]; rfl
    rw [Finsupp.single_eq_same] at htrue
    have hproj := congrArg (koszulScalarProj ℤ 1) htrue
    rw [map_one, map_zero] at hproj
    exact one_ne_zero hproj

end Witnesses

end PaperLib.CohomologicalSupport

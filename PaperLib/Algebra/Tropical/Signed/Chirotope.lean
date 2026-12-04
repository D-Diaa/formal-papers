module

public import PaperLib.Algebra.Tropical.Signed.Basic
public import PaperLib.Combinatorics.Polytope.MatchingField.Basic

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Signed Tropical Chirotopes, Spanned Hyperplanes, and Coherent Matching Field Bounds

Real and signed tropical chirotopes (labeled order types), min-general position, uniqueness of
spanned signed max-tropical hyperplanes, logarithmic limit realizability via coordinatewise
monomial lifts, coherent matching field factorization, and the finite upper bound on signed
tropical labeled order types.

## Main definitions

- `PaperLib.SignedTropical.Chirotope`, `PaperLib.SignedTropical.Chirotope.evalTuple`: ambient
  type of uniform sign maps on `(d + 1)`-element row subsets (without Grassmann-Plücker relations)
  and alternating evaluation on injective `(d + 1)`-tuples.
- `PaperLib.SignedTropical.realHomogenizedMatrix`, `PaperLib.SignedTropical.IsRealGeneralPosition`,
  `PaperLib.SignedTropical.realChirotope`, `PaperLib.SignedTropical.realOrderTypes`: real
  homogenized matrices, real general position, real chirotopes, and real labeled order types.
- `PaperLib.SignedTropical.homogenizedMatrix`, `PaperLib.SignedTropical.IsSignedMinGeneralPosition`:
  signed tropical homogenized matrices and min-general position.
- `PaperLib.SignedTropical.spannedSignedApex`,
  `PaperLib.SignedTropical.spannedSignedMaxTropHyperplane`: apex and affine signed max-tropical
  hyperplane spanned by `d` points in min-general position.
- `PaperLib.SignedTropical.signedTropChirotope`, `PaperLib.SignedTropical.signedTropOrderTypes`,
  `PaperLib.SignedTropical.liftPointSeq`: signed tropical chirotopes, signed tropical labeled order
  types, and coordinatewise monomial lifts.
- `PaperLib.SignedTropical.examplePointsMinGP`, `PaperLib.SignedTropical.examplePointsDegenerate`:
  concrete `n = 2, d = 1` non-vacuity and degeneracy point configurations.

## Main results

- `PaperLib.SignedTropical.Chirotope.evalTuple_eq_mul`,
  `PaperLib.SignedTropical.Chirotope.evalTuple_orderEmbOfFin`,
  `PaperLib.SignedTropical.Chirotope.evalTuple_comp_perm`: alternating evaluation properties of
  chirotopes.
- `PaperLib.SignedTropical.IsSignedMinGeneralPosition.homogenizedMatrix_ne_zero`,
  `PaperLib.SignedTropical.IsSignedMinGeneralPosition.apply_ne_zero`,
  `PaperLib.SignedTropical.IsSignedMinGeneralPosition.submatrix_maximal_nonsingular`,
  `PaperLib.SignedTropical.IsSignedMinGeneralPosition.submatrix_col_succAbove_nonsingular`,
  `PaperLib.SignedTropical.IsSignedMinGeneralPosition.comp_injective`: non-vanishing, maximal and
  codimension-one minor non-singularity, and subsequence invariance for min-general position.
- `PaperLib.SignedTropical.spannedSignedApex_ne_zero`,
  `PaperLib.SignedTropical.mem_spannedSignedMaxTropHyperplane`,
  `PaperLib.SignedTropical.spannedSignedApex_unique`,
  `PaperLib.SignedTropical.signedMaxTropHyperplaneAffine_eq_spanned`: existence and uniqueness of
  the signed max-tropical hyperplane spanned by `d` points in min-general position.
- `PaperLib.SignedTropical.signedTropChirotope_coe_eq_signVal`,
  `PaperLib.SignedTropical.Chirotope.evalTuple_signedTropChirotope`: sign characterization of
  signed tropical chirotopes.
- `PaperLib.SignedTropical.exists_monomialLift_realGeneralPosition_and_chirotope_eq`,
  `PaperLib.SignedTropical.signedTropOrderTypes_subset_realOrderTypes`: logarithmic limit
  realizability and inclusion of signed tropical order types inside real order types.
- `PaperLib.SignedTropical.exists_cmf_realizing_signedTropChirotope`,
  `PaperLib.SignedTropical.card_signedTropOrderTypes_le`: coherent matching field factorization
  and finite upper bound `2 ^ (d * (n - d)) * (coherentMatchingFields n (d + 1)).card`.
- `PaperLib.SignedTropical.isSignedMinGeneralPosition_examplePointsMinGP`,
  `PaperLib.SignedTropical.one_le_card_signedTropOrderTypes_two_one`,
  `PaperLib.SignedTropical.not_isSignedMinGeneralPosition_examplePointsDegenerate`,
  `PaperLib.SignedTropical.not_isRealGeneralPosition_const_two_one`: concrete `n = 2, d = 1`
  non-vacuity and degeneracy witnesses.

## References

* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*,
  Cambridge University Press, 1993.
* M. Akian, S. Gaubert, A. Guterman, *Tropical Cramer determinants revisited*, Contemp. Math. 616
  (2014), 1–45, `doi:10.1090/conm/616/12324`.
* D. Maclagan, B. Sturmfels, *Introduction to Tropical Geometry*, AMS, 2015,
  `doi:10.1090/gsm/161`.
* B. Sturmfels, A. Zelevinsky, *Maximal minors and their leading terms*, Adv. Math. 98 (1993),
  65–112, `doi:10.1006/aima.1993.1013`.
-/

public section

open scoped BigOperators
open Filter

namespace PaperLib

namespace SignedTropical

/-! ### Helper Lemmas on Row Permutations and Ordered Subsets -/

private lemma signedTropDet_submatrix_perm_left {R : Type*} [LinearOrder R] [AddCommMonoid R]
    [IsOrderedCancelAddMonoid R] {q : Type*} [Fintype q] [DecidableEq q]
    (A : Matrix q q (SignedTropical R)) (e : Equiv.Perm q) :
    PaperLib.Matrix.signedTropDet (A.submatrix e id) =
      SignedTropical.of (Equiv.Perm.sign e) 0 * PaperLib.Matrix.signedTropDet A := by
  have heq : PaperLib.Matrix.signedTropDetTerm (A.submatrix e id) =
      (fun τ ↦
        SignedTropical.of (Equiv.Perm.sign e) 0 * PaperLib.Matrix.signedTropDetTerm A τ) ∘
        (Equiv.mulRight e⁻¹) := funext fun σ ↦ by
    simp only [Function.comp_apply, PaperLib.Matrix.signedTropDetTerm_def, Matrix.submatrix_apply,
      id_eq]
    have hprod : ∏ k : q, A (e k) (σ k) = ∏ k : q, A k ((σ * e⁻¹) k) :=
      Fintype.prod_equiv e _ _ fun k ↦ by simp [Equiv.Perm.mul_apply]
    have hsign : Equiv.Perm.sign σ = Equiv.Perm.sign e * Equiv.Perm.sign (σ * e⁻¹) := by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, mul_left_comm, Int.units_mul_self, mul_one]
    rw [hprod, hsign, ← mul_assoc, of_mul_of, zero_add]
    rfl
  rw [PaperLib.Matrix.signedTropDet_def, PaperLib.Matrix.signedTropDet_def, heq,
    tropSum_congr_equiv (Equiv.mulRight e⁻¹), tropSum_smul]

private lemma isSignedTropNonsingular_submatrix_perm_left {R : Type*} [LinearOrder R]
    [AddCommMonoid R] [IsOrderedCancelAddMonoid R] {q : Type*} [Fintype q] [DecidableEq q]
    (A : Matrix q q (SignedTropical R)) (e : Equiv.Perm q) :
    PaperLib.Matrix.IsSignedTropNonsingular (A.submatrix e id) ↔
      PaperLib.Matrix.IsSignedTropNonsingular A := by
  rw [PaperLib.Matrix.isSignedTropNonsingular_iff, PaperLib.Matrix.isSignedTropNonsingular_iff,
    signedTropDet_submatrix_perm_left]
  simp [mul_eq_zero]

private lemma exists_rowSubset_perm_of_injective {n k : ℕ} (f : Fin k → Fin n)
    (hf : Function.Injective f) :
    ∃ (I : RowSubset n k) (e : Equiv.Perm (Fin k)),
      ∀ i : Fin k, I.1.orderEmbOfFin I.2 (e i) = f i := by
  classical
  let S : Finset (Fin n) := Finset.univ.image f
  have hS : S.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let g : Fin k → Fin k := fun i ↦
    (S.orderIsoOfFin hS).symm ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  have hg : Function.Bijective g :=
    (Finite.injective_iff_bijective).mp fun i j hij ↦ by
      have hval := congrArg (fun a ↦ ((S.orderIsoOfFin hS a) : Fin n)) hij
      simp only [g, OrderIso.apply_symm_apply] at hval
      exact hf hval
  refine ⟨⟨S, hS⟩, Equiv.ofBijective g hg, fun i ↦ ?_⟩
  change ((S.orderIsoOfFin hS (g i)) : Fin n) = f i
  simp [g]

private lemma orderEmbOfFin_univ_eq_id {m : ℕ} (h : (Finset.univ : Finset (Fin m)).card = m) :
    ((Finset.univ : Finset (Fin m)).orderEmbOfFin h : Fin m → Fin m) = id :=
  (Finset.orderEmbOfFin_unique h (fun _ ↦ Finset.mem_univ _) fun _ _ hlt ↦ hlt).symm

private lemma orderEmbOfFin_erase_eq_succAbove {d : ℕ} (j : Fin (d + 1))
    (h : ((Finset.univ : Finset (Fin (d + 1))).erase j).card = d) :
    (((Finset.univ : Finset (Fin (d + 1))).erase j).orderEmbOfFin h : Fin d → Fin (d + 1)) =
      j.succAbove :=
  (Finset.orderEmbOfFin_unique h
    (fun i ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne j i, Finset.mem_univ _⟩)
    (Fin.strictMono_succAbove j)).symm

/-! ### Real Chirotopes and Labeled Order Types -/

/-- The ambient type of uniform sign maps on `(d + 1)`-element row subsets of `Fin n`
(identifying each subset with its increasing tuple), used to represent chirotopes (labeled order
types) of `n` points in dimension `d` without imposing Grassmann-Plücker relations. -/
abbrev Chirotope (n d : ℕ) := RowSubset n (d + 1) → ℤˣ

/-- Alternating evaluation of a chirotope `χ : Chirotope n d` on any injective `(d + 1)`-tuple
`f : Fin (d + 1) → Fin n`, defined by sorting the image and multiplying by the permutation sign. -/
noncomputable def Chirotope.evalTuple {n d : ℕ} (χ : Chirotope n d)
    (f : Fin (d + 1) → Fin n) (hf : Function.Injective f) : ℤˣ := by
  classical
  let S : Finset (Fin n) := Finset.univ.image f
  have hS : S.card = d + 1 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let g : Fin (d + 1) → Fin (d + 1) := fun i ↦
    (S.orderIsoOfFin hS).symm ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  have hg : Function.Bijective g :=
    (Finite.injective_iff_bijective).mp fun i j hij ↦ by
      have hval := congrArg (fun a ↦ ((S.orderIsoOfFin hS a) : Fin n)) hij
      simp only [g, OrderIso.apply_symm_apply] at hval
      exact hf hval
  exact Equiv.Perm.sign (Equiv.ofBijective g hg) * χ ⟨S, hS⟩

/-- Characterization of `Chirotope.evalTuple`: whenever `I.1.orderEmbOfFin I.2 (e i) = f i` for a
row subset `I` and permutation `e`, `χ.evalTuple f hf = Equiv.Perm.sign e * χ I`. -/
theorem Chirotope.evalTuple_eq_mul {n d : ℕ} (χ : Chirotope n d)
    (f : Fin (d + 1) → Fin n) (hf : Function.Injective f)
    (I : RowSubset n (d + 1)) (e : Equiv.Perm (Fin (d + 1)))
    (hfe : ∀ i : Fin (d + 1), I.1.orderEmbOfFin I.2 (e i) = f i) :
    χ.evalTuple f hf = Equiv.Perm.sign e * χ I := by
  classical
  let S : Finset (Fin n) := Finset.univ.image f
  have hS : S.card = d + 1 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hSI : S = I.1 := by
    ext x
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; rw [← hfe i]; exact I.1.orderEmbOfFin_mem I.2 (e i)
    · intro hx
      obtain ⟨a, ha⟩ : x ∈ Set.range (I.1.orderEmbOfFin I.2) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      exact ⟨e.symm a, by rw [← hfe, Equiv.apply_symm_apply, ha]⟩
  have hsub : (⟨S, hS⟩ : RowSubset n (d + 1)) = I := Subtype.ext hSI
  let g : Fin (d + 1) → Fin (d + 1) := fun i ↦
    (S.orderIsoOfFin hS).symm ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  have hg : Function.Bijective g :=
    (Finite.injective_iff_bijective).mp fun i j hij ↦ by
      have hval := congrArg (fun a ↦ ((S.orderIsoOfFin hS a) : Fin n)) hij
      simp only [g, OrderIso.apply_symm_apply] at hval
      exact hf hval
  have heq_perm : Equiv.ofBijective g hg = e := by
    ext i
    have h1 : S.orderEmbOfFin hS (Equiv.ofBijective g hg i) = f i := by
      change ((S.orderIsoOfFin hS (g i)) : Fin n) = f i; simp [g]
    have h2 : S.orderEmbOfFin hS = I.1.orderEmbOfFin I.2 := by
      ext a
      have hord : (fun b ↦ I.1.orderEmbOfFin I.2 b) = S.orderEmbOfFin hS :=
        Finset.orderEmbOfFin_unique hS (fun b ↦ by rw [hSI]; exact I.1.orderEmbOfFin_mem I.2 b)
          (I.1.orderEmbOfFin I.2).strictMono
      exact congrArg Fin.val (congrFun hord a).symm
    rw [h2] at h1
    exact congrArg Fin.val ((I.1.orderEmbOfFin I.2).injective (h1.trans (hfe i).symm))
  change Equiv.Perm.sign (Equiv.ofBijective g hg) * χ ⟨S, hS⟩ = Equiv.Perm.sign e * χ I
  rw [heq_perm, hsub]

/-- Evaluating a chirotope on the increasing enumeration of a `(d + 1)`-subset `I` recovers `χ I`.
-/
@[simp]
theorem Chirotope.evalTuple_orderEmbOfFin {n d : ℕ} (χ : Chirotope n d)
    (I : RowSubset n (d + 1)) :
    χ.evalTuple (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2).injective = χ I :=
  (Chirotope.evalTuple_eq_mul χ _ _ I 1 (fun _ ↦ rfl)).trans (by simp)

/-- `Chirotope.evalTuple` is alternating under permuting the tuple indices. -/
theorem Chirotope.evalTuple_comp_perm {n d : ℕ} (χ : Chirotope n d)
    (f : Fin (d + 1) → Fin n) (hf : Function.Injective f) (σ : Equiv.Perm (Fin (d + 1))) :
    χ.evalTuple (f ∘ σ) (hf.comp σ.injective) = Equiv.Perm.sign σ * χ.evalTuple f hf := by
  obtain ⟨I, e, hfe⟩ := exists_rowSubset_perm_of_injective f hf
  rw [Chirotope.evalTuple_eq_mul χ f hf I e hfe,
    Chirotope.evalTuple_eq_mul χ (f ∘ σ) (hf.comp σ.injective) I (e * σ)
      (fun i ↦ by simpa [Equiv.Perm.mul_apply] using hfe (σ i)),
    Equiv.Perm.sign_mul]
  ac_rfl

/-- The real homogenized `n × (d + 1)` matrix of an `n`-point configuration `p : Fin n → Fin d → ℝ`,
whose `i`-th row is `(p i, 1)`. -/
@[expose] def realHomogenizedMatrix {n d : ℕ} (p : Fin n → Fin d → ℝ) :
    Matrix (Fin n) (Fin (d + 1)) ℝ :=
  _root_.Matrix.of fun i ↦ Fin.snoc (p i) (1 : ℝ)

lemma realHomogenizedMatrix_def {n d : ℕ} (p : Fin n → Fin d → ℝ) :
    realHomogenizedMatrix p = _root_.Matrix.of fun i ↦ Fin.snoc (p i) (1 : ℝ) := rfl

@[simp]
lemma realHomogenizedMatrix_castSucc {n d : ℕ} (p : Fin n → Fin d → ℝ) (i : Fin n) (j : Fin d) :
    realHomogenizedMatrix p i j.castSucc = p i j := by
  simp [realHomogenizedMatrix]

@[simp]
lemma realHomogenizedMatrix_last {n d : ℕ} (p : Fin n → Fin d → ℝ) (i : Fin n) :
    realHomogenizedMatrix p i (Fin.last d) = 1 := by
  simp [realHomogenizedMatrix]

/-- A real point configuration `p : Fin n → Fin d → ℝ` is in general position if every
`(d + 1) × (d + 1)` minor of its homogenized matrix is nonzero. -/
def IsRealGeneralPosition {n d : ℕ} (p : Fin n → Fin d → ℝ) : Prop :=
  ∀ I : RowSubset n (d + 1),
    ((realHomogenizedMatrix p).submatrix (I.1.orderEmbOfFin I.2) id).det ≠ 0

lemma isRealGeneralPosition_def {n d : ℕ} (p : Fin n → Fin d → ℝ) :
    IsRealGeneralPosition p ↔
      ∀ I : RowSubset n (d + 1),
        ((realHomogenizedMatrix p).submatrix (I.1.orderEmbOfFin I.2) id).det ≠ 0 := Iff.rfl

/-- The real chirotope of `p : Fin n → Fin d → ℝ`, assigning `+1` when the corresponding
`(d + 1) × (d + 1)` minor is strictly positive and `-1` otherwise. -/
noncomputable def realChirotope {n d : ℕ} (p : Fin n → Fin d → ℝ) : Chirotope n d :=
  fun I ↦
    if 0 < ((realHomogenizedMatrix p).submatrix (I.1.orderEmbOfFin I.2) id).det then 1 else -1

lemma realChirotope_apply {n d : ℕ} (p : Fin n → Fin d → ℝ) (I : RowSubset n (d + 1)) :
    realChirotope p I =
      if 0 < ((realHomogenizedMatrix p).submatrix (I.1.orderEmbOfFin I.2) id).det then 1 else -1 :=
  by rfl

/-- The finite set of all real labeled order types (realizable chirotopes) of `n` points in
`Fin d → ℝ` in general position. -/
noncomputable def realOrderTypes (n d : ℕ) : Finset (Chirotope n d) := by
  classical
  exact Finset.univ.filter fun χ ↦ ∃ p : Fin n → Fin d → ℝ,
    IsRealGeneralPosition p ∧ realChirotope p = χ

lemma mem_realOrderTypes {n d : ℕ} {χ : Chirotope n d} :
    χ ∈ realOrderTypes n d ↔
      ∃ p : Fin n → Fin d → ℝ, IsRealGeneralPosition p ∧ realChirotope p = χ := by
  classical simp [realOrderTypes]

/-! ### Signed Tropical Min-General Position and Spanned Hyperplanes -/

/-- The homogenized `n × (d + 1)` matrix of a signed tropical point sequence
`q : Fin n → Fin d → SignedTropical ℝ`, whose `i`-th row is `homogenize (q i)`. -/
@[expose] def homogenizedMatrix {n d : ℕ} (q : Fin n → Fin d → SignedTropical ℝ) :
    Matrix (Fin n) (Fin (d + 1)) (SignedTropical ℝ) :=
  _root_.Matrix.of fun i j ↦ homogenize (q i) j

lemma homogenizedMatrix_def {n d : ℕ} (q : Fin n → Fin d → SignedTropical ℝ) :
    homogenizedMatrix q = _root_.Matrix.of fun i j ↦ homogenize (q i) j := rfl

lemma homogenizedMatrix_apply {n d : ℕ} (q : Fin n → Fin d → SignedTropical ℝ)
    (i : Fin n) (j : Fin (d + 1)) :
    homogenizedMatrix q i j = homogenize (q i) j := rfl

@[simp]
lemma homogenizedMatrix_castSucc {n d : ℕ} (q : Fin n → Fin d → SignedTropical ℝ)
    (i : Fin n) (j : Fin d) :
    homogenizedMatrix q i j.castSucc = q i j := by
  simp [homogenizedMatrix_apply]

@[simp]
lemma homogenizedMatrix_last {n d : ℕ} (q : Fin n → Fin d → SignedTropical ℝ) (i : Fin n) :
    homogenizedMatrix q i (Fin.last d) = 1 := by
  simp [homogenizedMatrix_apply]

/-- A signed tropical point sequence `q : Fin n → Fin d → SignedTropical ℝ` is in min-general
position if every square submatrix of its homogenized matrix is signed-tropically non-singular. -/
def IsSignedMinGeneralPosition {n d : ℕ} (q : Fin n → Fin d → SignedTropical ℝ) : Prop :=
  ∀ (k : ℕ) (K : Finset (Fin n)) (hK : K.card = k)
    (J : Finset (Fin (d + 1))) (hJ : J.card = k),
    PaperLib.Matrix.IsSignedTropNonsingular
      ((homogenizedMatrix q).submatrix (K.orderEmbOfFin hK) (J.orderEmbOfFin hJ))

lemma isSignedMinGeneralPosition_def {n d : ℕ} (q : Fin n → Fin d → SignedTropical ℝ) :
    IsSignedMinGeneralPosition q ↔
      ∀ (k : ℕ) (K : Finset (Fin n)) (hK : K.card = k)
        (J : Finset (Fin (d + 1))) (hJ : J.card = k),
        PaperLib.Matrix.IsSignedTropNonsingular
          ((homogenizedMatrix q).submatrix (K.orderEmbOfFin hK) (J.orderEmbOfFin hJ)) := Iff.rfl

/-- Every entry of the homogenized matrix of a point sequence in min-general position is nonzero. -/
theorem IsSignedMinGeneralPosition.homogenizedMatrix_ne_zero {n d : ℕ}
    {q : Fin n → Fin d → SignedTropical ℝ} (hq : IsSignedMinGeneralPosition q)
    (i : Fin n) (j : Fin (d + 1)) :
    homogenizedMatrix q i j ≠ 0 := by
  have h1 := hq 1 {i} (Finset.card_singleton i) {j} (Finset.card_singleton j)
  have hi : ({i} : Finset (Fin n)).orderEmbOfFin (Finset.card_singleton i) 0 = i :=
    Finset.mem_singleton.mp (({i} : Finset (Fin n)).orderEmbOfFin_mem (Finset.card_singleton i) 0)
  have hj : ({j} : Finset (Fin (d + 1))).orderEmbOfFin (Finset.card_singleton j) 0 = j :=
    Finset.mem_singleton.mp
      (({j} : Finset (Fin (d + 1))).orderEmbOfFin_mem (Finset.card_singleton j) 0)
  intro hzero
  apply (PaperLib.Matrix.isSignedTropNonsingular_iff_not_isBalancedSum _).mp h1
  rw [isBalancedSum_def]
  refine Or.inl fun σ ↦ ?_
  have hσ0 : σ 0 = 0 := Subsingleton.elim _ _
  rw [PaperLib.Matrix.signedTropDetTerm_def, Fin.prod_univ_one, Matrix.submatrix_apply, hi, hσ0,
    hj, hzero, mul_zero]

/-- Every affine coordinate of a point sequence in min-general position is nonzero. -/
theorem IsSignedMinGeneralPosition.apply_ne_zero {n d : ℕ}
    {q : Fin n → Fin d → SignedTropical ℝ} (hq : IsSignedMinGeneralPosition q)
    (i : Fin n) (j : Fin d) : q i j ≠ 0 := by
  simpa using hq.homogenizedMatrix_ne_zero i j.castSucc

/-- Every maximal `(d + 1) × (d + 1)` row-submatrix of the homogenized matrix of a sequence in
min-general position is signed-tropically non-singular. -/
theorem IsSignedMinGeneralPosition.submatrix_maximal_nonsingular {n d : ℕ}
    {q : Fin n → Fin d → SignedTropical ℝ} (hq : IsSignedMinGeneralPosition q)
    (I : RowSubset n (d + 1)) :
    PaperLib.Matrix.IsSignedTropNonsingular
      ((homogenizedMatrix q).submatrix (I.1.orderEmbOfFin I.2) id) := by
  have huniv : (Finset.univ : Finset (Fin (d + 1))).card = d + 1 := by simp
  have h := hq (d + 1) I.1 I.2 Finset.univ huniv
  rwa [orderEmbOfFin_univ_eq_id huniv] at h

/-- For `d` points in min-general position, every `d × d` column-deletion minor of the homogenized
matrix is signed-tropically non-singular. -/
theorem IsSignedMinGeneralPosition.submatrix_col_succAbove_nonsingular {d : ℕ}
    {q : Fin d → Fin d → SignedTropical ℝ} (hq : IsSignedMinGeneralPosition q)
    (j : Fin (d + 1)) :
    PaperLib.Matrix.IsSignedTropNonsingular ((homogenizedMatrix q).submatrix id j.succAbove) := by
  have huniv : (Finset.univ : Finset (Fin d)).card = d := by simp
  have herase : ((Finset.univ : Finset (Fin (d + 1))).erase j).card = d := by simp
  have h := hq d Finset.univ huniv (Finset.univ.erase j) herase
  rwa [orderEmbOfFin_univ_eq_id huniv, orderEmbOfFin_erase_eq_succAbove j herase] at h

/-- Min-general position is preserved under restriction along any injective index map `f`. -/
theorem IsSignedMinGeneralPosition.comp_injective {m n d : ℕ}
    {q : Fin n → Fin d → SignedTropical ℝ} (hq : IsSignedMinGeneralPosition q)
    {f : Fin m → Fin n} (hf : Function.Injective f) :
    IsSignedMinGeneralPosition (q ∘ f) := by
  intro k K hK J hJ
  obtain ⟨S, e, hSe⟩ := exists_rowSubset_perm_of_injective (f ∘ K.orderEmbOfFin hK)
    (hf.comp (K.orderEmbOfFin hK).injective)
  have hsub : (homogenizedMatrix (q ∘ f)).submatrix (K.orderEmbOfFin hK) (J.orderEmbOfFin hJ) =
      ((homogenizedMatrix q).submatrix (S.1.orderEmbOfFin S.2) (J.orderEmbOfFin hJ)).submatrix
        e id := by
    ext r c
    simp only [Matrix.submatrix_apply, id_eq, homogenizedMatrix_apply, Function.comp_apply]
    rw [hSe r]; rfl
  rw [hsub, isSignedTropNonsingular_submatrix_perm_left]
  exact hq k S.1 S.2 J hJ

/-- The apex of the signed max-tropical hyperplane spanned by `d` points
`q : Fin d → Fin d → SignedTropical ℝ`, defined as the coordinatewise inverse of the signed
tropical Cramer vector of `homogenizedMatrix q`. -/
noncomputable def spannedSignedApex {d : ℕ} (q : Fin d → Fin d → SignedTropical ℝ) :
    Fin (d + 1) → SignedTropical ℝ :=
  fun j ↦ (PaperLib.Matrix.signedTropCramerVec (homogenizedMatrix q) j)⁻¹

lemma spannedSignedApex_apply {d : ℕ} (q : Fin d → Fin d → SignedTropical ℝ) (j : Fin (d + 1)) :
    spannedSignedApex q j = (PaperLib.Matrix.signedTropCramerVec (homogenizedMatrix q) j)⁻¹ := by
  rfl

/-- The affine signed max-tropical hyperplane spanned by `d` points
`q : Fin d → Fin d → SignedTropical ℝ`. -/
@[expose] noncomputable def spannedSignedMaxTropHyperplane {d : ℕ}
    (q : Fin d → Fin d → SignedTropical ℝ) : Set (Fin d → SignedTropical ℝ) :=
  signedMaxTropHyperplaneAffine (spannedSignedApex q)

lemma spannedSignedMaxTropHyperplane_def {d : ℕ} (q : Fin d → Fin d → SignedTropical ℝ) :
    spannedSignedMaxTropHyperplane q = signedMaxTropHyperplaneAffine (spannedSignedApex q) :=
  rfl

/-- Scaling the apex by a nonzero signed tropical scalar preserves the affine signed max-tropical
hyperplane. -/
theorem signedMaxTropHyperplaneAffine_smul {d : ℕ} {c : SignedTropical ℝ} (hc : c ≠ 0)
    (w : Fin (d + 1) → SignedTropical ℝ) :
    signedMaxTropHyperplaneAffine (fun j ↦ c * w j) = signedMaxTropHyperplaneAffine w := by
  ext x
  rw [mem_signedMaxTropHyperplaneAffine_iff, mem_signedMaxTropHyperplane_iff,
    mem_signedMaxTropHyperplaneAffine_iff, mem_signedMaxTropHyperplane_iff]
  have hfun : (fun j : Fin (d + 1) ↦ (c * w j)⁻¹ * homogenize x j) =
      fun j ↦ c⁻¹ * ((w j)⁻¹ * homogenize x j) := funext fun j ↦ by
    rw [mul_inv]; ac_rfl
  rw [hfun, isBalancedSum_smul (inv_ne_zero hc)]

/-- Every coordinate of `spannedSignedApex q` is nonzero when `q` is in min-general position. -/
theorem spannedSignedApex_ne_zero {d : ℕ} {q : Fin d → Fin d → SignedTropical ℝ}
    (hq : IsSignedMinGeneralPosition q) (j : Fin (d + 1)) :
    spannedSignedApex q j ≠ 0 :=
  inv_ne_zero (PaperLib.Matrix.signedTropCramerVec_ne_zero (homogenizedMatrix q)
    hq.submatrix_col_succAbove_nonsingular j)

/-- Every point `q i` of a `d`-point sequence in min-general position lies on
`spannedSignedMaxTropHyperplane q`. -/
theorem mem_spannedSignedMaxTropHyperplane {d : ℕ} {q : Fin d → Fin d → SignedTropical ℝ}
    (hq : IsSignedMinGeneralPosition q) (i : Fin d) :
    q i ∈ spannedSignedMaxTropHyperplane q := by
  rw [spannedSignedMaxTropHyperplane_def, mem_signedMaxTropHyperplaneAffine_iff,
    mem_signedMaxTropHyperplane_iff]
  have hfun : (fun j : Fin (d + 1) ↦ (spannedSignedApex q j)⁻¹ * homogenize (q i) j) =
      fun j ↦
        homogenizedMatrix q i j * PaperLib.Matrix.signedTropCramerVec (homogenizedMatrix q) j :=
    funext fun j ↦ by rw [spannedSignedApex_apply, inv_inv, homogenizedMatrix_apply, mul_comm]
  rw [hfun]
  exact PaperLib.Matrix.signedTropCramerVec_isBalanced (homogenizedMatrix q)
    hq.submatrix_col_succAbove_nonsingular i

/-- Uniqueness of the apex of a signed max-tropical hyperplane containing `d` points in min-general
position: any all-nonzero apex `w` whose hyperplane contains every `q i` is a nonzero signed
tropical scalar multiple of `spannedSignedApex q`. -/
theorem spannedSignedApex_unique {d : ℕ} {q : Fin d → Fin d → SignedTropical ℝ}
    (hq : IsSignedMinGeneralPosition q) {w : Fin (d + 1) → SignedTropical ℝ}
    (hw : ∀ j, w j ≠ 0) (hmem : ∀ i : Fin d, q i ∈ signedMaxTropHyperplaneAffine w) :
    ∃ c : SignedTropical ℝ, c ≠ 0 ∧ ∀ j, w j = c * spannedSignedApex q j := by
  have hbal : ∀ i : Fin d,
      IsBalancedSum fun j : Fin (d + 1) ↦ homogenizedMatrix q i j * (w j)⁻¹ := fun i ↦ by
    have hi := (mem_signedMaxTropHyperplaneAffine_iff w (q i)).mp (hmem i)
    rw [mem_signedMaxTropHyperplane_iff] at hi
    convert hi using 1
    funext j; rw [homogenizedMatrix_apply, mul_comm]
  obtain ⟨c₀, hc₀, hcy⟩ := PaperLib.Matrix.signedTropCramerVec_unique (homogenizedMatrix q)
    hq.submatrix_col_succAbove_nonsingular (fun j ↦ (w j)⁻¹) ⟨0, inv_ne_zero (hw 0)⟩ hbal
  refine ⟨c₀⁻¹, inv_ne_zero hc₀, fun j ↦ ?_⟩
  have hj := congrArg Inv.inv (hcy j)
  rw [inv_inv, mul_inv] at hj
  exact hj

/-- Any signed max-tropical hyperplane with all-nonzero apex containing `d` points in min-general
position coincides with `spannedSignedMaxTropHyperplane q`. -/
theorem signedMaxTropHyperplaneAffine_eq_spanned {d : ℕ} {q : Fin d → Fin d → SignedTropical ℝ}
    (hq : IsSignedMinGeneralPosition q) {w : Fin (d + 1) → SignedTropical ℝ}
    (hw : ∀ j, w j ≠ 0) (hmem : ∀ i : Fin d, q i ∈ signedMaxTropHyperplaneAffine w) :
    signedMaxTropHyperplaneAffine w = spannedSignedMaxTropHyperplane q := by
  obtain ⟨c, hc, hcw⟩ := spannedSignedApex_unique hq hw hmem
  rw [spannedSignedMaxTropHyperplane_def,
    show w = fun j ↦ c * spannedSignedApex q j from funext hcw]
  exact signedMaxTropHyperplaneAffine_smul hc (spannedSignedApex q)

/-! ### Signed Tropical Chirotopes and Labeled Order Types -/

/-- The signed tropical chirotope of `q : Fin n → Fin d → SignedTropical ℝ`, assigning `+1` when
the corresponding `(d + 1) × (d + 1)` signed tropical minor has sign `+1` and `-1` otherwise. -/
noncomputable def signedTropChirotope {n d : ℕ} (q : Fin n → Fin d → SignedTropical ℝ) :
    Chirotope n d :=
  fun I ↦
    if (PaperLib.Matrix.signedTropDet
        ((homogenizedMatrix q).submatrix (I.1.orderEmbOfFin I.2) id)).signVal = 1
    then 1 else -1

lemma signedTropChirotope_apply {n d : ℕ} (q : Fin n → Fin d → SignedTropical ℝ)
    (I : RowSubset n (d + 1)) :
    signedTropChirotope q I =
      if (PaperLib.Matrix.signedTropDet
          ((homogenizedMatrix q).submatrix (I.1.orderEmbOfFin I.2) id)).signVal = 1
      then 1 else -1 := by rfl

/-- When `q` is in min-general position, the integer value of `signedTropChirotope q I` equals the
`signVal` of the corresponding `(d + 1) × (d + 1)` signed tropical minor. -/
theorem signedTropChirotope_coe_eq_signVal {n d : ℕ} {q : Fin n → Fin d → SignedTropical ℝ}
    (hq : IsSignedMinGeneralPosition q) (I : RowSubset n (d + 1)) :
    (signedTropChirotope q I : ℤ) =
      (PaperLib.Matrix.signedTropDet
        ((homogenizedMatrix q).submatrix (I.1.orderEmbOfFin I.2) id)).signVal := by
  have hne := (PaperLib.Matrix.isSignedTropNonsingular_iff _).mp
    (hq.submatrix_maximal_nonsingular I)
  rcases signVal_eq_one_or_neg_one hne with h1 | hm1
  · simp [signedTropChirotope_apply, h1]
  · simp [signedTropChirotope_apply, hm1]

/-- For a point sequence `q` in min-general position, evaluating `signedTropChirotope q` on any
injective `(d + 1)`-tuple `f` gives the sign of the signed tropical determinant of the rows indexed
by `f`. -/
theorem Chirotope.evalTuple_signedTropChirotope {n d : ℕ} {q : Fin n → Fin d → SignedTropical ℝ}
    (hq : IsSignedMinGeneralPosition q) (f : Fin (d + 1) → Fin n) (hf : Function.Injective f) :
    ((signedTropChirotope q).evalTuple f hf : ℤ) =
      (PaperLib.Matrix.signedTropDet ((homogenizedMatrix q).submatrix f id)).signVal := by
  obtain ⟨S, e, hSe⟩ := exists_rowSubset_perm_of_injective f hf
  have hsub : (homogenizedMatrix q).submatrix f id =
      ((homogenizedMatrix q).submatrix (S.1.orderEmbOfFin S.2) id).submatrix e id := by
    ext r c
    simp only [Matrix.submatrix_apply, id_eq]
    rw [hSe r]
  rw [hsub, signedTropDet_submatrix_perm_left, signVal_mul, signVal_of,
    ← signedTropChirotope_coe_eq_signVal hq S,
    Chirotope.evalTuple_eq_mul (signedTropChirotope q) f hf S e hSe, Units.val_mul]

/-- The finite set of all signed tropical labeled order types of `n` points in
`Fin d → SignedTropical ℝ` in min-general position. -/
noncomputable def signedTropOrderTypes (n d : ℕ) : Finset (Chirotope n d) := by
  classical
  exact Finset.univ.filter fun χ ↦ ∃ q : Fin n → Fin d → SignedTropical ℝ,
    IsSignedMinGeneralPosition q ∧ signedTropChirotope q = χ

lemma mem_signedTropOrderTypes {n d : ℕ} {χ : Chirotope n d} :
    χ ∈ signedTropOrderTypes n d ↔
      ∃ q : Fin n → Fin d → SignedTropical ℝ,
        IsSignedMinGeneralPosition q ∧ signedTropChirotope q = χ := by
  classical simp [signedTropOrderTypes]

/-! ### Logarithmic Limit Realizability -/

/-- Coordinatewise monomial lift of a signed tropical point sequence `q` at base `t : ℝ`. -/
@[expose] noncomputable def liftPointSeq {n d : ℕ} (t : ℝ)
    (q : Fin n → Fin d → SignedTropical ℝ) : Fin n → Fin d → ℝ :=
  fun i j ↦ (q i j).monomialLift t

lemma liftPointSeq_apply {n d : ℕ} (t : ℝ) (q : Fin n → Fin d → SignedTropical ℝ)
    (i : Fin n) (j : Fin d) :
    liftPointSeq t q i j = (q i j).monomialLift t := rfl

lemma realHomogenizedMatrix_liftPointSeq {n d : ℕ} (t : ℝ)
    (q : Fin n → Fin d → SignedTropical ℝ) :
    realHomogenizedMatrix (liftPointSeq t q) =
      _root_.Matrix.of fun i j ↦ (homogenizedMatrix q i j).monomialLift t := by
  ext i j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp [monomialLift_one]
  · simp [liftPointSeq_apply]

/-- Logarithmic limit realizability: for any signed tropical point sequence `q` in min-general
position, there exists `T > 1` such that for all `t > T`, the coordinatewise monomial lift
`liftPointSeq t q` is in real general position and has real chirotope equal to
`signedTropChirotope q`. -/
theorem exists_monomialLift_realGeneralPosition_and_chirotope_eq {n d : ℕ}
    {q : Fin n → Fin d → SignedTropical ℝ} (hq : IsSignedMinGeneralPosition q) :
    ∃ T : ℝ, 1 < T ∧ ∀ t : ℝ, T < t →
      IsRealGeneralPosition (liftPointSeq t q) ∧
        realChirotope (liftPointSeq t q) = signedTropChirotope q := by
  have hev_all : ∀ I : RowSubset n (d + 1), ∀ᶠ t : ℝ in atTop,
      ((PaperLib.Matrix.signedTropDet
          ((homogenizedMatrix q).submatrix (I.1.orderEmbOfFin I.2) id)).signVal = 1 →
        0 < ((realHomogenizedMatrix (liftPointSeq t q)).submatrix
          (I.1.orderEmbOfFin I.2) id).det) ∧
      ((PaperLib.Matrix.signedTropDet
          ((homogenizedMatrix q).submatrix (I.1.orderEmbOfFin I.2) id)).signVal = -1 →
        ((realHomogenizedMatrix (liftPointSeq t q)).submatrix
          (I.1.orderEmbOfFin I.2) id).det < 0) ∧
      ((realHomogenizedMatrix (liftPointSeq t q)).submatrix
        (I.1.orderEmbOfFin I.2) id).det ≠ 0 := by
    intro I
    obtain ⟨_, _, hsign, _⟩ := PaperLib.Matrix.eventually_det_monomialLift_sign_one
      ((homogenizedMatrix q).submatrix (I.1.orderEmbOfFin I.2) id)
      (hq.submatrix_maximal_nonsingular I)
    filter_upwards [hsign] with t ht
    have hmat : (realHomogenizedMatrix (liftPointSeq t q)).submatrix
        (I.1.orderEmbOfFin I.2) id =
        _root_.Matrix.of fun r c ↦
          (((homogenizedMatrix q).submatrix (I.1.orderEmbOfFin I.2) id) r c).monomialLift t := by
      rw [realHomogenizedMatrix_liftPointSeq]; ext r c; rfl
    rwa [hmat]
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr hev_all)
  refine ⟨max a 2, lt_of_lt_of_le (by norm_num) (le_max_right a 2), fun t ht ↦ ?_⟩
  have hat : a ≤ t := le_trans (le_max_left a 2) ht.le
  refine ⟨fun I ↦ (ha t hat I).2.2, funext fun I ↦ ?_⟩
  obtain ⟨hpos, hneg, _⟩ := ha t hat I
  have hne := (PaperLib.Matrix.isSignedTropNonsingular_iff _).mp
    (hq.submatrix_maximal_nonsingular I)
  rcases signVal_eq_one_or_neg_one hne with h1 | hm1
  · simp [realChirotope_apply, signedTropChirotope_apply, h1, hpos h1]
  · have hnotpos : ¬ (0 < ((realHomogenizedMatrix (liftPointSeq t q)).submatrix
        (I.1.orderEmbOfFin I.2) id).det) := not_lt.mpr (hneg hm1).le
    simp [realChirotope_apply, signedTropChirotope_apply, hm1, hnotpos]

/-- Every signed tropical labeled order type is realizable as a real labeled order type. -/
theorem signedTropOrderTypes_subset_realOrderTypes (n d : ℕ) :
    signedTropOrderTypes n d ⊆ realOrderTypes n d := by
  intro χ hχ
  obtain ⟨q, hq, rfl⟩ := mem_signedTropOrderTypes.mp hχ
  obtain ⟨T, _, hreal⟩ := exists_monomialLift_realGeneralPosition_and_chirotope_eq hq
  obtain ⟨hgp, hch⟩ := hreal (T + 1) (by linarith)
  exact mem_realOrderTypes.mpr ⟨liftPointSeq (T + 1) q, hgp, hch⟩

/-! ### Coherent Matching Field Factorization and Finite Upper Bound -/

private lemma exists_generic_real_preserving_lt {n r : ℕ} (W : Matrix (Fin n) (Fin r) ℝ) :
    ∃ W' : Matrix (Fin n) (Fin r) ℝ,
      PaperLib.Matrix.IsTropGeneric (W'.map WithBot.some) ∧
      ∀ (I : RowSubset n r) (σ τ : Equiv.Perm (Fin r)),
        ∑ a : Fin r, W (I.1.orderEmbOfFin I.2 a) (σ a) <
          ∑ a : Fin r, W (I.1.orderEmbOfFin I.2 a) (τ a) →
        ∑ a : Fin r, W' (I.1.orderEmbOfFin I.2 a) (σ a) <
          ∑ a : Fin r, W' (I.1.orderEmbOfFin I.2 a) (τ a) := by
  classical
  let O : Set (Fin n × Fin r → ℝ) :=
    ⋂ (I : RowSubset n r),
    ⋂ (σ : Equiv.Perm (Fin r)),
    ⋂ (τ : Equiv.Perm (Fin r)),
    ⋂ (_ : ∑ a : Fin r, W (I.1.orderEmbOfFin I.2 a) (σ a) <
           ∑ a : Fin r, W (I.1.orderEmbOfFin I.2 a) (τ a)),
      {w | ∑ a : Fin r, w (I.1.orderEmbOfFin I.2 a, σ a) <
           ∑ a : Fin r, w (I.1.orderEmbOfFin I.2 a, τ a)}
  have hO_open : IsOpen O :=
    isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt (continuous_finsetSum Finset.univ fun _ _ ↦ continuous_apply _)
        (continuous_finsetSum Finset.univ fun _ _ ↦ continuous_apply _)
  have hW_mem : (fun x : Fin n × Fin r ↦ W x.1 x.2) ∈ O := by
    simp only [O, Set.mem_iInter, Set.mem_ofPred_eq]
    exact fun _ _ _ h ↦ h
  let Pair :=
    {p : RowSubset n r × Equiv.Perm (Fin r) × Equiv.Perm (Fin r) // p.2.1 ≠ p.2.2}
  let eIdx : Fin (Fintype.card Pair) ≃ Pair := (Fintype.equivFin Pair).symm
  let coeff : Pair → (Fin n × Fin r → ℝ) := fun p x ↦
    (∑ a : Fin r, if (p.1.1.1.orderEmbOfFin p.1.1.2 a, p.1.2.1 a) = x then (1 : ℝ) else 0) -
    (∑ a : Fin r, if (p.1.1.1.orderEmbOfFin p.1.1.2 a, p.1.2.2 a) = x then (1 : ℝ) else 0)
  have hcoeff_ne : ∀ p : Pair, coeff p ≠ 0 := fun ⟨⟨I, σ, τ⟩, hne⟩ hzero ↦ by
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin r, σ a₀ ≠ τ a₀ := by
      by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
    let x₀ : Fin n × Fin r := (I.1.orderEmbOfFin I.2 a₀, σ a₀)
    have hval := congrFun hzero x₀
    dsimp only [coeff, Pi.zero_apply] at hval
    have hs1 : (∑ a : Fin r,
        if (I.1.orderEmbOfFin I.2 a, σ a) = x₀ then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single a₀]
      · simp [x₀]
      · intro a _ hane
        exact ite_eq_right fun h ↦ hane ((I.1.orderEmbOfFin I.2).injective (Prod.mk.inj h).1)
      · intro h; exact absurd (Finset.mem_univ a₀) h
    have hs2 : (∑ a : Fin r,
        if (I.1.orderEmbOfFin I.2 a, τ a) = x₀ then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ ite_eq_right fun h ↦ by
        have haeq := (I.1.orderEmbOfFin I.2).injective (Prod.mk.inj h).1
        have hjeq : τ a = σ a₀ := (Prod.mk.inj h).2
        rw [haeq] at hjeq; exact ha₀ hjeq.symm
    linarith
  obtain ⟨w, hwO, hwavoid⟩ := MatchingField.exists_mem_open_forall_affine_ne_zero hO_open
    ⟨_, hW_mem⟩ (fun i ↦ coeff (eIdx i)) (fun i ↦ hcoeff_ne (eIdx i)) (fun _ ↦ 0)
  let W' : Matrix (Fin n) (Fin r) ℝ := _root_.Matrix.of fun i j ↦ w (i, j)
  refine ⟨W', ?_, fun I σ τ hlt ↦ ?_⟩
  · rw [PaperLib.Matrix.isTropGeneric_def]
    intro I hI
    let fwt : Equiv.Perm (Fin r) → ℝ := fun σ ↦
      ∑ a : Fin r, W' (I.orderEmbOfFin hI a) (σ a)
    obtain ⟨σmax, _, hσmax⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Equiv.Perm (Fin r))) fwt ⟨1, Finset.mem_univ 1⟩
    have hsum_coe : ∀ σ : Equiv.Perm (Fin r),
        ∑ a : Fin r, (W'.map WithBot.some).submatrix (I.orderEmbOfFin hI) id a (σ a) =
          (fwt σ : WithBot ℝ) := fun σ ↦ by simp [fwt, WithBot.coe_sum]
    rw [PaperLib.Matrix.isTropNonsingular_iff]
    refine ⟨σmax, by rw [hsum_coe]; exact WithBot.coe_ne_bot, fun τ hne ↦ ?_⟩
    rw [hsum_coe, hsum_coe, WithBot.coe_lt_coe]
    refine lt_of_le_of_ne (hσmax τ (Finset.mem_univ τ)) fun heq ↦ ?_
    let p : Pair := ⟨⟨⟨I, hI⟩, τ, σmax⟩, hne⟩
    have hne0 := hwavoid (eIdx.symm p)
    rw [Equiv.apply_symm_apply, add_zero] at hne0
    have hterm : ∀ σ : Equiv.Perm (Fin r),
        ∑ x : Fin n × Fin r,
          (∑ a : Fin r,
            if (I.orderEmbOfFin hI a, σ a) = x then (1 : ℝ) else 0) * w x = fwt σ := fun σ ↦ by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single (I.orderEmbOfFin hI a, σ a)]
      · simp [W']
      · intro x _ hx; rw [ite_eq_right (fun h ↦ hx h.symm), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hlin : ∑ x : Fin n × Fin r, coeff p x * w x = fwt τ - fwt σmax := by
      dsimp only [coeff, p]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [hterm τ, hterm σmax]
    rw [hlin, heq, sub_self] at hne0
    exact hne0 rfl
  · simp only [O, Set.mem_iInter, Set.mem_ofPred_eq] at hwO
    exact hwO I σ τ hlt

/-- Coherent matching field factorization: for every signed tropical point sequence `q` in
min-general position, there exists a coherent matching field `Λ` of type `(n, d + 1)` such that
for every `(d + 1)`-subset `I`, `Λ I` achieves the maximal modulus among all determinant terms of
the submatrix indexed by `I`, and the chirotope sign `signedTropChirotope q I` equals the sign of
that term. -/
theorem exists_cmf_realizing_signedTropChirotope {n d : ℕ}
    {q : Fin n → Fin d → SignedTropical ℝ} (hq : IsSignedMinGeneralPosition q) :
    ∃ Λ ∈ MatchingField.coherentMatchingFields n (d + 1), ∀ I : RowSubset n (d + 1),
      (PaperLib.Matrix.signedTropDetTerm
          ((homogenizedMatrix q).submatrix (I.1.orderEmbOfFin I.2) id) (Λ I)).modulus =
        maxModulus
          (PaperLib.Matrix.signedTropDetTerm
            ((homogenizedMatrix q).submatrix (I.1.orderEmbOfFin I.2) id)) ∧
      (signedTropChirotope q I : ℤ) =
        (Equiv.Perm.sign (Λ I) : ℤ) *
          ∏ a : Fin (d + 1),
            (homogenizedMatrix q (I.1.orderEmbOfFin I.2 a) (Λ I a)).signVal := by
  let W : Matrix (Fin n) (Fin (d + 1)) ℝ :=
    _root_.Matrix.of fun i j ↦ WithBot.unbotD 0 (homogenizedMatrix q i j).modulus
  have hW_coe : ∀ (i : Fin n) (j : Fin (d + 1)),
      ((W i j : ℝ) : WithBot ℝ) = (homogenizedMatrix q i j).modulus := fun i j ↦ by
    have hne : (homogenizedMatrix q i j).modulus ≠ ⊥ :=
      mt eq_zero_iff_modulus_eq_bot.mpr (hq.homogenizedMatrix_ne_zero i j)
    dsimp only [W, _root_.Matrix.of_apply]
    cases hm : (homogenizedMatrix q i j).modulus with
    | bot => exact absurd hm hne
    | coe x => rfl
  have hterm_mod : ∀ (I : RowSubset n (d + 1)) (σ : Equiv.Perm (Fin (d + 1))),
      (PaperLib.Matrix.signedTropDetTerm
          ((homogenizedMatrix q).submatrix (I.1.orderEmbOfFin I.2) id) σ).modulus =
        ((∑ a : Fin (d + 1), W (I.1.orderEmbOfFin I.2 a) (σ a) : ℝ) : WithBot ℝ) := fun I σ ↦ by
    rw [PaperLib.Matrix.signedTropDetTerm_def, modulus_mul, modulus_of, modulus_prod,
      WithBot.coe_sum]
    have hsum : ∑ a : Fin (d + 1),
        (((homogenizedMatrix q).submatrix (I.1.orderEmbOfFin I.2) id) a (σ a)).modulus =
        ∑ a : Fin (d + 1), ((W (I.1.orderEmbOfFin I.2 a) (σ a) : ℝ) : WithBot ℝ) :=
      Finset.sum_congr rfl fun a _ ↦ (hW_coe (I.1.orderEmbOfFin I.2 a) (σ a)).symm
    rw [hsum, ← WithBot.coe_sum, ← WithBot.coe_add, zero_add]
  obtain ⟨W', hW'_gen, hW'_lt⟩ := exists_generic_real_preserving_lt W
  let Λ : MatchingField n (d + 1) := MatchingField.matchingFieldOfGeneric hW'_gen
  have hΛ_real := MatchingField.matchingFieldOfGeneric_isRealizedBy hW'_gen
  refine ⟨Λ, MatchingField.mem_coherentMatchingFields.mpr
    (MatchingField.matchingFieldOfGeneric_isCoherent hW'_gen), fun I ↦ ?_⟩
  have hmax_W : ∀ τ : Equiv.Perm (Fin (d + 1)),
      ∑ a : Fin (d + 1), W (I.1.orderEmbOfFin I.2 a) (τ a) ≤
        ∑ a : Fin (d + 1), W (I.1.orderEmbOfFin I.2 a) (Λ I a) := fun τ ↦ by
    by_contra hlt
    push Not at hlt
    have hne : τ ≠ Λ I := fun h ↦ lt_irrefl _ (h ▸ hlt)
    have hw_lt := hW'_lt I (Λ I) τ hlt
    have hΛ_gt := (hΛ_real I).2 τ hne
    rw [MatchingField.matchingWeight_map_some, MatchingField.matchingWeight_map_some,
      WithBot.coe_lt_coe] at hΛ_gt
    exact lt_asymm hw_lt hΛ_gt
  have hmax_mod :
      (PaperLib.Matrix.signedTropDetTerm
          ((homogenizedMatrix q).submatrix (I.1.orderEmbOfFin I.2) id) (Λ I)).modulus =
        maxModulus
          (PaperLib.Matrix.signedTropDetTerm
            ((homogenizedMatrix q).submatrix (I.1.orderEmbOfFin I.2) id)) := by
    apply le_antisymm (modulus_le_maxModulus _ (Λ I))
    rw [maxModulus_def]
    refine Finset.sup_le fun τ _ ↦ ?_
    rw [hterm_mod I τ, hterm_mod I (Λ I), WithBot.coe_le_coe]
    exact hmax_W τ
  refine ⟨hmax_mod, ?_⟩
  have hnb := (PaperLib.Matrix.isSignedTropNonsingular_iff_not_isBalancedSum _).mp
    (hq.submatrix_maximal_nonsingular I)
  have hdet_eq :
      PaperLib.Matrix.signedTropDet ((homogenizedMatrix q).submatrix (I.1.orderEmbOfFin I.2) id) =
        PaperLib.Matrix.signedTropDetTerm
          ((homogenizedMatrix q).submatrix (I.1.orderEmbOfFin I.2) id) (Λ I) := by
    rw [PaperLib.Matrix.signedTropDet_def]
    exact tropSum_eq_of_not_isBalancedSum hnb (Λ I) hmax_mod rfl
  rw [signedTropChirotope_coe_eq_signVal hq I, hdet_eq, PaperLib.Matrix.signedTropDetTerm_def,
    signVal_mul, signVal_of, signVal_prod]
  rfl

private def chirotopeOfCMFSigns {n d : ℕ}
    (p : (_ : MatchingField n (d + 1)) × (Fin n × Fin d → ℤˣ)) : Chirotope n d :=
  fun I ↦
    Equiv.Perm.sign (p.1 I) *
      ∏ a : Fin (d + 1),
        Fin.lastCases (1 : ℤˣ) (fun j ↦ p.2 (I.1.orderEmbOfFin I.2 a, j)) (p.1 I a)

private lemma card_int_units : Fintype.card ℤˣ = 2 := by
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext u; simp [Int.units_eq_one_or u]
  rw [← Finset.card_univ, huniv, Finset.card_pair (by decide : (1 : ℤˣ) ≠ -1)]

/-- Finite upper bound on the number of signed tropical labeled order types: for `d + 1 ≤ n`,
`(signedTropOrderTypes n d).card ≤ 2 ^ (d * (n - d)) * (coherentMatchingFields n (d + 1)).card`. -/
theorem card_signedTropOrderTypes_le {n d : ℕ} (hdn : d + 1 ≤ n) :
    (signedTropOrderTypes n d).card ≤
      2 ^ (d * (n - d)) * (MatchingField.coherentMatchingFields n (d + 1)).card := by
  classical
  let CM := MatchingField.coherentMatchingFields n (d + 1)
  let affineSupp : MatchingField n (d + 1) → Finset (Fin n × Fin d) := fun Λ ↦
    Finset.univ.filter fun p : Fin n × Fin d ↦ (p.1, p.2.castSucc) ∈ Λ.support
  let signPat : MatchingField n (d + 1) → Finset (Fin n × Fin d → ℤˣ) := fun Λ ↦
    Finset.univ.filter fun s : Fin n × Fin d → ℤˣ ↦ ∀ p, p ∉ affineSupp Λ → s p = 1
  have hcard_supp : ∀ Λ ∈ CM, (affineSupp Λ).card = d * (n - d) := by
    intro Λ hΛ
    have hΛcoh := MatchingField.mem_coherentMatchingFields.mp hΛ
    have hbij : (affineSupp Λ).card =
        ((Finset.univ : Finset (Fin d)).sigma fun k ↦ Λ.colSupport k.castSucc).card := by
      refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
      · intro p hp
        simp only [affineSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, MatchingField.mem_colSupport]
        exact (MatchingField.mem_support Λ _).mp hp
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (eq_of_heq (Sigma.ext_iff.mp heq).2) (congrArg Sigma.fst heq)
      · rintro ⟨k, i⟩ hki
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and,
          MatchingField.mem_colSupport] at hki
        exact ⟨(i, k), by
          simp only [affineSupp, Finset.mem_filter, Finset.mem_univ, true_and,
            MatchingField.mem_support]
          exact hki, rfl⟩
    rw [hbij, Finset.card_sigma]
    have hcol : ∀ k : Fin d, (Λ.colSupport k.castSucc).card = n - d := fun k ↦ by
      have h := MatchingField.card_colSupport_eq hdn hΛcoh k.castSucc
      omega
    simp [hcol]
  have hcard_pat : ∀ Λ ∈ CM, (signPat Λ).card = 2 ^ (d * (n - d)) := by
    intro Λ hΛ
    have hbij : (signPat Λ).card = (Finset.univ : Finset (affineSupp Λ → ℤˣ)).card := by
      refine Finset.card_bij (fun s _ ↦ fun p : affineSupp Λ ↦ s p.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro s₁ h₁ s₂ h₂ heq
        simp only [signPat, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        funext p
        by_cases hp : p ∈ affineSupp Λ
        · exact congrFun heq ⟨p, hp⟩
        · rw [h₁ p hp, h₂ p hp]
      · intro g _
        refine ⟨fun p ↦ if hp : p ∈ affineSupp Λ then g ⟨p, hp⟩ else 1, ?_, ?_⟩
        · simp only [signPat, Finset.mem_filter, Finset.mem_univ, true_and]
          intro p hp; exact dite_eq_right hp
        · funext ⟨p, hp⟩; exact dite_eq_left hp
    rw [hbij, Finset.card_univ, Fintype.card_fun, card_int_units, Fintype.card_coe,
      hcard_supp Λ hΛ]
  let T : Finset ((_ : MatchingField n (d + 1)) × (Fin n × Fin d → ℤˣ)) := CM.sigma signPat
  have hsub : signedTropOrderTypes n d ⊆ T.image chirotopeOfCMFSigns := by
    intro χ hχ
    obtain ⟨q, hq, rfl⟩ := mem_signedTropOrderTypes.mp hχ
    obtain ⟨Λ, hΛ, hΛ_spec⟩ := exists_cmf_realizing_signedTropChirotope hq
    let s : Fin n × Fin d → ℤˣ := fun p ↦
      if p ∈ affineSupp Λ then (if (q p.1 p.2).signVal = 1 then 1 else -1) else 1
    have hs_mem : s ∈ signPat Λ := by
      simp only [signPat, Finset.mem_filter, Finset.mem_univ, true_and]
      intro p hp; exact ite_eq_right hp
    refine Finset.mem_image.mpr ⟨⟨Λ, s⟩, Finset.mem_sigma.mpr ⟨hΛ, hs_mem⟩, funext fun I ↦ ?_⟩
    apply Units.ext
    rw [(hΛ_spec I).2]
    simp only [chirotopeOfCMFSigns, Units.val_mul]
    congr 1
    change (Units.coeHom ℤ) (∏ a : Fin (d + 1),
        Fin.lastCases (1 : ℤˣ) (fun j ↦ s (I.1.orderEmbOfFin I.2 a, j)) (Λ I a)) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    change ((Fin.lastCases (1 : ℤˣ) (fun j ↦ s (I.1.orderEmbOfFin I.2 a, j)) (Λ I a) : ℤˣ) : ℤ) = _
    have hedge : (I.1.orderEmbOfFin I.2 a, Λ I a) ∈ Λ.support :=
      (MatchingField.mem_support Λ _).mpr
        ⟨I, (MatchingField.mem_edges_iff Λ I _ _).mpr ⟨a, rfl, rfl⟩⟩
    generalize hj : Λ I a = j
    rw [hj] at hedge
    revert hedge
    refine Fin.lastCases (fun _ ↦ by simp) (fun k hedge ↦ ?_) j
    · have hp_mem : (I.1.orderEmbOfFin I.2 a, k) ∈ affineSupp Λ := by
        simp only [affineSupp, Finset.mem_filter, Finset.mem_univ, true_and]; exact hedge
      simp only [Fin.lastCases_castSucc, homogenizedMatrix_apply, homogenize_castSucc]
      have hne := hq.apply_ne_zero (I.1.orderEmbOfFin I.2 a) k
      rcases signVal_eq_one_or_neg_one hne with h1 | hm1
      · simp [s, hp_mem, h1]
      · simp [s, hp_mem, hm1]
  calc (signedTropOrderTypes n d).card
      ≤ (T.image chirotopeOfCMFSigns).card := Finset.card_le_card hsub
    _ ≤ T.card := Finset.card_image_le
    _ = ∑ Λ ∈ CM, (signPat Λ).card := Finset.card_sigma CM signPat
    _ = ∑ _Λ ∈ CM, 2 ^ (d * (n - d)) := Finset.sum_congr rfl fun Λ hΛ ↦ hcard_pat Λ hΛ
    _ = 2 ^ (d * (n - d)) * CM.card := by simp [mul_comm]

/-! ### Non-Vacuity Witnesses (`n = 2, d = 1`) -/

/-- Explicit 2-point configuration in `Fin 1 → SignedTropical ℝ` in min-general position:
`q 0 = (pos 0)` and `q 1 = (pos 1)`. -/
@[expose] def examplePointsMinGP : Fin 2 → Fin 1 → SignedTropical ℝ :=
  fun i _ ↦ if i = 0 then pos 0 else pos 1

private lemma perm_fin_two_cases (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  by_cases h : σ 0 = 0
  · left
    ext x
    fin_cases x
    · exact congrArg Fin.val h
    · have h1 : σ 1 ≠ 0 := fun h0 ↦ absurd (σ.injective (h0.trans h.symm)) (by decide)
      have hv : (σ 1).1 ≠ 0 := fun hz ↦ h1 (Fin.ext hz)
      have := (σ 1).isLt; change (σ 1).1 = 1; omega
  · right
    have h0 : σ 0 = 1 :=
      Fin.ext (by have := (σ 0).isLt; have : (σ 0).1 ≠ 0 := fun hz ↦ h (Fin.ext hz); omega)
    ext x
    fin_cases x
    · exact congrArg Fin.val h0
    · have h1 : σ 1 ≠ 1 := fun h1' ↦ absurd (σ.injective (h1'.trans h0.symm)) (by decide)
      have hv : (σ 1).1 ≠ 1 := fun ho ↦ h1 (Fin.ext ho)
      have := (σ 1).isLt; change (σ 1).1 = 0; omega

private lemma examplePointsMinGP_homogenized_ne_zero (r c : Fin 2) :
    homogenizedMatrix examplePointsMinGP r c ≠ 0 := by
  rw [homogenizedMatrix_apply]
  refine Fin.lastCases (by rw [homogenize_last]; exact one_ne_zero) (fun j ↦ ?_) c
  rw [homogenize_castSucc]
  fin_cases r <;> simp [examplePointsMinGP, eq_zero_iff_signVal_eq_zero]

/-- Non-vacuity positive witness: `examplePointsMinGP` is in signed tropical min-general position.
-/
theorem isSignedMinGeneralPosition_examplePointsMinGP :
    IsSignedMinGeneralPosition examplePointsMinGP := by
  intro k K hK J hJ
  have hk2 : k ≤ 2 := by rw [← hK]; exact le_trans (Finset.card_le_univ K) (by simp)
  match k with
  | 0 =>
    refine PaperLib.Matrix.isSignedTropNonsingular_of_unique_max_modulus _ (σ₀ := 1)
      (fun i ↦ i.elim0) (fun σ hne ↦ (hne (Subsingleton.elim _ _)).elim)
  | 1 =>
    refine PaperLib.Matrix.isSignedTropNonsingular_of_unique_max_modulus _ (σ₀ := 1)
      (fun i ↦ examplePointsMinGP_homogenized_ne_zero _ _)
      (fun σ hne ↦ (hne (Subsingleton.elim _ _)).elim)
  | 2 =>
    have hKeq : K = Finset.univ := Finset.eq_univ_of_card K (by simp [hK])
    have hJeq : J = Finset.univ := Finset.eq_univ_of_card J (by simp [hJ])
    subst hKeq hJeq
    rw [orderEmbOfFin_univ_eq_id hK]
    refine PaperLib.Matrix.isSignedTropNonsingular_of_unique_max_modulus _ (σ₀ := Equiv.swap 0 1)
      (fun i ↦ examplePointsMinGP_homogenized_ne_zero _ _) (fun σ hne ↦ ?_)
    rcases perm_fin_two_cases σ with rfl | rfl
    · simp only [Fin.sum_univ_two, Matrix.submatrix_apply, id_eq, homogenizedMatrix_apply,
        Equiv.Perm.coe_one, Equiv.swap_apply_left, Equiv.swap_apply_right]
      have h00 : (homogenize (examplePointsMinGP 0) (0 : Fin 2)).modulus =
          ((0 : ℝ) : WithBot ℝ) := by
        change (homogenize (examplePointsMinGP 0) (0 : Fin 1).castSucc).modulus = _
        rw [homogenize_castSucc]; simp [examplePointsMinGP]
      have h01 : (homogenize (examplePointsMinGP 0) (1 : Fin 2)).modulus =
          ((0 : ℝ) : WithBot ℝ) := by
        change (homogenize (examplePointsMinGP 0) (Fin.last 1)).modulus = _
        rw [homogenize_last]; simp
      have h10 : (homogenize (examplePointsMinGP 1) (0 : Fin 2)).modulus =
          ((1 : ℝ) : WithBot ℝ) := by
        change (homogenize (examplePointsMinGP 1) (0 : Fin 1).castSucc).modulus = _
        rw [homogenize_castSucc]; simp [examplePointsMinGP]
      have h11 : (homogenize (examplePointsMinGP 1) (1 : Fin 2)).modulus =
          ((0 : ℝ) : WithBot ℝ) := by
        change (homogenize (examplePointsMinGP 1) (Fin.last 1)).modulus = _
        rw [homogenize_last]; simp
      rw [h00, h01, h10, h11, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_lt_coe]
      norm_num
    · exact absurd rfl hne
  | k + 3 => omega

/-- Non-vacuity witness: there is at least one signed tropical labeled order type for
`n = 2, d = 1`. -/
theorem one_le_card_signedTropOrderTypes_two_one :
    1 ≤ (signedTropOrderTypes 2 1).card :=
  Finset.one_le_card.mpr ⟨signedTropChirotope examplePointsMinGP,
    mem_signedTropOrderTypes.mpr
      ⟨examplePointsMinGP, isSignedMinGeneralPosition_examplePointsMinGP, rfl⟩⟩

/-- Explicit degenerate 2-point configuration in `Fin 1 → SignedTropical ℝ` whose coordinates are
all nonzero (`pos 0`) yet whose homogenized matrix has a balanced `2 × 2` determinant. -/
@[expose] def examplePointsDegenerate : Fin 2 → Fin 1 → SignedTropical ℝ :=
  fun _ _ ↦ pos 0

/-- Negative witness: `examplePointsDegenerate` is not in signed tropical min-general position. -/
theorem not_isSignedMinGeneralPosition_examplePointsDegenerate :
    ¬ IsSignedMinGeneralPosition examplePointsDegenerate := by
  intro hgp
  have h2 := hgp.submatrix_maximal_nonsingular
    ⟨Finset.univ, (by decide : (Finset.univ : Finset (Fin 2)).card = 2)⟩
  apply (PaperLib.Matrix.isSignedTropNonsingular_iff_not_isBalancedSum _).mp h2
  have huniv : ((Finset.univ : Finset (Fin 2)).orderEmbOfFin
      (by decide : (Finset.univ : Finset (Fin 2)).card = 2) : Fin 2 → Fin 2) = id :=
    orderEmbOfFin_univ_eq_id _
  set A := (homogenizedMatrix examplePointsDegenerate).submatrix
    ((Finset.univ : Finset (Fin 2)).orderEmbOfFin
      (by decide : (Finset.univ : Finset (Fin 2)).card = 2)) id
  have hentry : ∀ i j : Fin 2, A i j = pos 0 := fun i j ↦ by
    simp only [A, Matrix.submatrix_apply, huniv, id_eq, homogenizedMatrix_apply]
    fin_cases j
    · change homogenize (examplePointsDegenerate i) (0 : Fin 1).castSucc = pos 0
      rw [homogenize_castSucc]; rfl
    · change homogenize (examplePointsDegenerate i) (Fin.last 1) = pos 0
      rw [homogenize_last]; rfl
  have hterm1 : PaperLib.Matrix.signedTropDetTerm A 1 = pos 0 := by
    rw [PaperLib.Matrix.signedTropDetTerm_def, Fin.prod_univ_two, hentry, hentry]
    exact ext_signVal_modulus (by simp) (by simp)
  have htermS : PaperLib.Matrix.signedTropDetTerm A (Equiv.swap 0 1) = neg 0 := by
    rw [PaperLib.Matrix.signedTropDetTerm_def, Fin.prod_univ_two, hentry, hentry,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    exact ext_signVal_modulus (by simp) (by simp)
  have hmax : maxModulus (PaperLib.Matrix.signedTropDetTerm A) = ((0 : ℝ) : WithBot ℝ) := by
    rw [maxModulus_def]
    exact le_antisymm
      (Finset.sup_le fun σ _ ↦ by
        rcases perm_fin_two_cases σ with rfl | rfl <;> simp [hterm1, htermS])
      (by
        simpa [maxModulus_def, hterm1] using
          modulus_le_maxModulus (PaperLib.Matrix.signedTropDetTerm A) 1)
  rw [isBalancedSum_def]
  exact Or.inr ⟨⟨1, by rw [hterm1, hmax]; rfl, by rw [hterm1]; rfl⟩,
    ⟨Equiv.swap 0 1, by rw [htermS, hmax]; rfl, by rw [htermS]; rfl⟩⟩

/-- Negative witness for real general position: two coinciding points in `ℝ` are not in real
general position. -/
theorem not_isRealGeneralPosition_const_two_one :
    ¬ IsRealGeneralPosition (fun (_ : Fin 2) (_ : Fin 1) ↦ (0 : ℝ)) := by
  intro hgp
  have hdet := hgp ⟨Finset.univ, (by decide : (Finset.univ : Finset (Fin 2)).card = 2)⟩
  have hrow : ∀ i j : Fin 2,
      ((realHomogenizedMatrix (fun (_ : Fin 2) (_ : Fin 1) ↦ (0 : ℝ))).submatrix
        ((Finset.univ : Finset (Fin 2)).orderEmbOfFin
          (by decide : (Finset.univ : Finset (Fin 2)).card = 2)) id) i j =
      if j = 0 then (0 : ℝ) else 1 := fun i j ↦ by
    simp only [Matrix.submatrix_apply, id_eq]
    fin_cases j
    · change realHomogenizedMatrix (fun (_ : Fin 2) (_ : Fin 1) ↦ (0 : ℝ)) _ (0 : Fin 1).castSucc
        = 0
      rw [realHomogenizedMatrix_castSucc]
    · change realHomogenizedMatrix (fun (_ : Fin 2) (_ : Fin 1) ↦ (0 : ℝ)) _ (Fin.last 1) = 1
      rw [realHomogenizedMatrix_last]
  apply hdet
  rw [Matrix.det_fin_two, hrow 0 0, hrow 1 1, hrow 0 1, hrow 1 0]
  norm_num

end SignedTropical

end PaperLib

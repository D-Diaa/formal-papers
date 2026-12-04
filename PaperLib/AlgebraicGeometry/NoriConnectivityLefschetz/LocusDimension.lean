/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.KernelLocus
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.VeroneseShear

/-!
# Singular Hull Dimension Bounds

Defines the singular convex hulls (`singHullV`, `singHullHOut`, `singHullHInA`, `singHullHInB`) and
singular loci (`singLocusV`, `singLocusH`) in the base-hyperplane splitting coordinates and proves
their `CoveredByDiff (closure _)` dimension bounds using
`AlgebraicGeometry.coveredByDiff_closure_complex_kernel_rational_locus` and
`AlgebraicGeometry.exists_homog_pderiv_eq`.

## Main declarations

* `AlgebraicGeometry.singHullV`, `AlgebraicGeometry.singHullHOut`,
  `AlgebraicGeometry.singHullHInA`, `AlgebraicGeometry.singHullHInB`,
  `AlgebraicGeometry.mem_singHullV_iff`, `AlgebraicGeometry.mem_singHullHOut_iff`,
  `AlgebraicGeometry.mem_singHullHInA_iff`, `AlgebraicGeometry.singHullHInB_subset_singHullHInA`:
  singular Veronese convex hulls in ambient and hyperplane-slice coordinates.
* `AlgebraicGeometry.singLocusV`, `AlgebraicGeometry.singLocusH`,
  `AlgebraicGeometry.mem_singLocusV_iff`, `AlgebraicGeometry.mem_singLocusH_iff`,
  `AlgebraicGeometry.isClosed_singLocusV`, `AlgebraicGeometry.isClosed_singLocusH`: closed
  singular loci in split ambient and hyperplane coordinates.
* `AlgebraicGeometry.coveredByDiff_closure_singHullV`,
  `AlgebraicGeometry.coveredByDiff_closure_singHullHOut`,
  `AlgebraicGeometry.coveredByDiff_closure_singHullHInA`,
  `AlgebraicGeometry.coveredByDiff_closure_singHullHInB`,
  `AlgebraicGeometry.coveredByDiff_singLocusV`, `AlgebraicGeometry.coveredByDiff_singLocusH`:
  dimension bounds for the closures of singular convex hulls and real codimension `≥ 2` bounds for
  the ambient and hyperplane singular loci.
-/

public section

noncomputable section

open CategoryTheory Limits Topology
open scoped Matrix

namespace AlgebraicGeometry

/-! ### Singular Hulls and Dimension Bounds -/

section SingularHulls

/-- Singular convex hull over `V = BaseFib h × RestHyp N d` spanned by `k` distinct points. -/
def singHullV (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M k : ℕ) :
    Set ((BaseFib h × RestHyp N d) × VerAmb N M) :=
  { q | ∃ (p : Fin k → (projectiveSpace ℂ N).Analytification ℂ) (w : Fin k → ℝ),
    Function.Injective p ∧ (∀ a, isSingularAt (tupleOfSplit q.1) (p a)) ∧
    (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧ q.2 = ∑ a, w a • veroneseEmbed N M (p a) }

/-- Outer singular convex hull over `RestHyp N d` spanned by `k` distinct singular points all
distinct from `basePoint N`. -/
def singHullHOut (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M k : ℕ) :
    Set (RestHyp N d × VerAmb N M) :=
  { q | ∃ (p : Fin k → (projectiveSpace ℂ N).Analytification ℂ) (w : Fin k → ℝ),
    Function.Injective p ∧ (∀ a, p a ≠ basePoint N) ∧
    (∀ a, isSingularAt (tupleOfSplit (0, q.1)) (p a)) ∧
    (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧ q.2 = ∑ a, w a • veroneseEmbed N M (p a) }

/-- Inner type-A singular convex hull over `RestHyp N d` spanned by `k` distinct singular points
including `basePoint N`. -/
def singHullHInA (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M k : ℕ) :
    Set (RestHyp N d × VerAmb N M) :=
  { q | ∃ (p : Fin k → (projectiveSpace ℂ N).Analytification ℂ) (w : Fin k → ℝ),
    Function.Injective p ∧ (∃ a₀, p a₀ = basePoint N) ∧
    (∀ a, isSingularAt (tupleOfSplit (0, q.1)) (p a)) ∧
    (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧ q.2 = ∑ a, w a • veroneseEmbed N M (p a) }

/-- Inner type-B singular convex hull over `RestHyp N d`: `basePoint N` is singular and `y` lies in
the convex hull of `k` distinct singular points away from `basePoint N`. -/
def singHullHInB (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M k : ℕ) :
    Set (RestHyp N d × VerAmb N M) :=
  { q | isSingularAt (tupleOfSplit (0, q.1)) (basePoint N) ∧ q ∈ singHullHOut N d M k }

/-- Membership characterization for `singHullV N d M k` as a convex combination of Veronese images
of `k` distinct singular points of `tupleOfSplit q.1`. -/
lemma mem_singHullV_iff {N h M k : ℕ} {d : Fin h → ℕ}
    {q : (BaseFib h × RestHyp N d) × VerAmb N M} :
    q ∈ singHullV N d M k ↔
      ∃ (p : Fin k → (projectiveSpace ℂ N).Analytification ℂ) (w : Fin k → ℝ),
        Function.Injective p ∧ (∀ a, isSingularAt (tupleOfSplit q.1) (p a)) ∧
        (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧ q.2 = ∑ a, w a • veroneseEmbed N M (p a) := by
  rfl

/-- Membership characterization for `singHullHOut N d M k` as a convex combination of Veronese
images of `k` distinct singular points of `tupleOfSplit (0, q.1)` away from `basePoint N`. -/
lemma mem_singHullHOut_iff {N h M k : ℕ} {d : Fin h → ℕ} {q : RestHyp N d × VerAmb N M} :
    q ∈ singHullHOut N d M k ↔
      ∃ (p : Fin k → (projectiveSpace ℂ N).Analytification ℂ) (w : Fin k → ℝ),
        Function.Injective p ∧ (∀ a, p a ≠ basePoint N) ∧
        (∀ a, isSingularAt (tupleOfSplit (0, q.1)) (p a)) ∧
        (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧ q.2 = ∑ a, w a • veroneseEmbed N M (p a) := by
  rfl

/-- Membership characterization for `singHullHInA N d M k` as a convex combination of Veronese
images of `k` distinct singular points of `tupleOfSplit (0, q.1)` including `basePoint N`. -/
lemma mem_singHullHInA_iff {N h M k : ℕ} {d : Fin h → ℕ} {q : RestHyp N d × VerAmb N M} :
    q ∈ singHullHInA N d M k ↔
      ∃ (p : Fin k → (projectiveSpace ℂ N).Analytification ℂ) (w : Fin k → ℝ),
        Function.Injective p ∧ (∃ a₀, p a₀ = basePoint N) ∧
        (∀ a, isSingularAt (tupleOfSplit (0, q.1)) (p a)) ∧
        (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧ q.2 = ∑ a, w a • veroneseEmbed N M (p a) := by
  rfl

/-- Closed singular locus in `V = BaseFib h × RestHyp N d`. -/
def singLocusV (N : ℕ) {h : ℕ} (d : Fin h → ℕ) : Set (BaseFib h × RestHyp N d) :=
  (tupleSplitHomeo N d '' smoothCompleteIntersectionLocus N d)ᶜ

/-- Closed singular locus in `RestHyp N d`. -/
def singLocusH (N : ℕ) {h : ℕ} (d : Fin h → ℕ) : Set (RestHyp N d) :=
  (sliceSet (tupleSplitHomeo N d '' smoothCompleteIntersectionLocus N d))ᶜ

/-- A split coordinate pair `v : BaseFib h × RestHyp N d` lies in `singLocusV N d` iff
`tupleOfSplit v` lies outside `smoothCompleteIntersectionLocus N d`. -/
@[simp]
lemma mem_singLocusV_iff {N h : ℕ} {d : Fin h → ℕ} {v : BaseFib h × RestHyp N d} :
    v ∈ singLocusV N d ↔ tupleOfSplit v ∉ smoothCompleteIntersectionLocus N d := by
  change v ∉ tupleSplitHomeo N d '' smoothCompleteIntersectionLocus N d ↔ _
  constructor
  · intro hnot hmem; exact hnot ⟨tupleOfSplit v, hmem, tupleSplitHomeo_tupleOfSplit v⟩
  · rintro hnot ⟨F, hF, rfl⟩; exact hnot (by rwa [tupleOfSplit_tupleSplitHomeo])

/-- A hyperplane point `x : RestHyp N d` lies in `singLocusH N d` iff `tupleOfSplit (0, x)` lies
outside `smoothCompleteIntersectionLocus N d`. -/
@[simp]
lemma mem_singLocusH_iff {N h : ℕ} {d : Fin h → ℕ} {x : RestHyp N d} :
    x ∈ singLocusH N d ↔ tupleOfSplit (0, x) ∉ smoothCompleteIntersectionLocus N d := by
  change x ∉ sliceSet (tupleSplitHomeo N d '' smoothCompleteIntersectionLocus N d) ↔ _
  rw [sliceSet_image_tupleSplitHomeo]; rfl

/-- For `h ≤ N` and positive multidegree `d`, `singLocusV N d` is closed in
`BaseFib h × RestHyp N d`. -/
lemma isClosed_singLocusV {N h : ℕ} {d : Fin h → ℕ} (hN : h ≤ N) (hd : ∀ j, 1 ≤ d j) :
    IsClosed (singLocusV N d) :=
  ((tupleSplitHomeo N d).isOpenMap _ (isOpen_smoothCompleteIntersectionLocus hN hd)).isClosed_compl

/-- For `h ≤ N` and positive multidegree `d`, `singLocusH N d` is closed in `RestHyp N d`. -/
lemma isClosed_singLocusH {N h : ℕ} {d : Fin h → ℕ} (hN : h ≤ N) (hd : ∀ j, 1 ≤ d j) :
    IsClosed (singLocusH N d) :=
  (isOpen_sliceSet ((tupleSplitHomeo N d).isOpenMap _
    (isOpen_smoothCompleteIntersectionLocus hN hd))).isClosed_compl

/-- Every point of `singHullHInB N d M k` lies in `singHullHInA N d M (k + 1)` by prepending
`basePoint N` with barycentric weight `0`. -/
lemma singHullHInB_subset_singHullHInA (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M k : ℕ) :
    singHullHInB N d M k ⊆ singHullHInA N d M (k + 1) := by
  rintro ⟨x, y⟩ ⟨hbase, p, w, hp, hpne, hsing, hw0, hwsum, hy⟩
  refine ⟨Fin.cons (basePoint N) p, Fin.cons 0 w, ?_, ⟨0, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
    · rfl
    · exact absurd (by simpa using hab.symm) (hpne b')
    · exact absurd (by simpa using hab) (hpne a')
    · exact congrArg Fin.succ (hp (by simpa using hab))
  · intro a; refine Fin.cases hbase hsing a
  · intro a; refine Fin.cases le_rfl hw0 a
  · rw [Fin.sum_univ_succ, Fin.cons_zero, zero_add]; exact hwsum
  · rw [Fin.sum_univ_succ, Fin.cons_zero, zero_smul, zero_add]; exact hy

/-- Existence of a normalized covector `λ` (`λ j₀ = 1`) annihilating the Jacobian at a singular
point. -/
private lemma exists_normalized_covec_of_isSingularAt {N h' : ℕ} {d : Fin (h' + 1) → ℕ}
    {F : HomogTupleSpace N d} {z : Fin (N + 1) → ℂ} (hz : z ≠ 0)
    (hsing : isSingularAt F (projPointOfVec z hz)) :
    (∀ j : Fin (h' + 1), MvPolynomial.aeval z (F.component j).1 = 0) ∧
    ∃ (j₀ : Fin (h' + 1)) (μ : Fin h' → ℂ),
      ∀ i : Fin (N + 1),
        ∑ j : Fin (h' + 1), Fin.insertNth (α := fun _ ↦ ℂ) j₀ 1 μ j *
          MvPolynomial.aeval z (MvPolynomial.pderiv i (F.component j).1) = 0 := by
  obtain ⟨hval, hrank⟩ := (isSingularAt_projPointOfVec_iff F hz).1 hsing
  refine ⟨hval, ?_⟩
  let M : Matrix (Fin (h' + 1)) (Fin (N + 1)) ℂ := homogTupleJacobian F z
  have hrankT : Mᵀ.rank < h' + 1 := by rwa [Matrix.rank_transpose]
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker Mᵀ.mulVecLin) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    change Mᵀ.rank + Module.finrank ℂ (LinearMap.ker Mᵀ.mulVecLin) = h' + 1 at hrn
    omega
  have hker_ne : LinearMap.ker Mᵀ.mulVecLin ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hv0
  let lam : Fin (h' + 1) → ℂ := (v j₀)⁻¹ • v
  have hlam_j₀ : lam j₀ = 1 := by simp [lam, inv_mul_cancel₀ hj₀]
  let μ : Fin h' → ℂ := Fin.removeNth j₀ lam
  have hlam_eq : Fin.insertNth (α := fun _ ↦ ℂ) j₀ 1 μ = lam := by
    ext j
    refine Fin.succAboveCases (i := j₀) ?_ ?_ j
    · simp [hlam_j₀]
    · intro r; simp [μ, Fin.removeNth]
  refine ⟨j₀, μ, fun i ↦ ?_⟩
  rw [hlam_eq]
  have hMi : (Mᵀ *ᵥ v) i = 0 := congrFun (LinearMap.mem_ker.1 hv_mem) i
  have hMi' : ∑ j : Fin (h' + 1), M j i * v j = 0 := by
    simpa [Matrix.mulVec, dotProduct] using hMi
  calc
    ∑ j : Fin (h' + 1), lam j * MvPolynomial.aeval z (MvPolynomial.pderiv i (F.component j).1)
      = (v j₀)⁻¹ * ∑ j : Fin (h' + 1), M j i * v j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [lam, Pi.smul_apply, smul_eq_mul, M, homogTupleJacobian_apply]
        ring
    _ = 0 := by rw [hMi', mul_zero]

/-- **Unified surjectivity lemma**: given `k` pairwise non-collinear nonzero vectors `z` with
chart indices `ι` (`z a (ι a) = 1`) and normalized covectors `λ` (`λ a (j₀ a) = 1`),
if `∀ j, 1 ≤ d j ∧ 2 * k ≤ d j + 1`, then the joint evaluation + covector-Jacobian map on
`HomogTupleSpace N d` is surjective onto `(Fin k → Fin h → ℂ) × (Fin k → Fin N → ℂ)`. -/
private lemma exists_homogTuple_eval_and_covec_eq {N h k : ℕ} {d : Fin h → ℕ}
    (hd1 : ∀ j, 1 ≤ d j) (hdk : ∀ j, 2 * k ≤ d j + 1)
    (z : Fin k → Fin (N + 1) → ℂ) (hz : ∀ a, z a ≠ 0)
    (hnc : ∀ a b, a ≠ b → ∀ c : ℂ, z a ≠ c • z b)
    (ι : Fin k → Fin (N + 1)) (hz1 : ∀ a, z a (ι a) = 1)
    (lam : Fin k → Fin h → ℂ) (j₀ : Fin k → Fin h) (hlam1 : ∀ a, lam a (j₀ a) = 1)
    (u : Fin k → Fin h → ℂ) (v : Fin k → Fin N → ℂ) :
    ∃ F : HomogTupleSpace N d,
      (∀ a j, MvPolynomial.aeval (z a) (F.component j).1 = u a j) ∧
      (∀ a r, ∑ j : Fin h, lam a j *
        MvPolynomial.aeval (z a) (MvPolynomial.pderiv ((ι a).succAbove r) (F.component j).1) =
          v a r) := by
  classical
  let w' : Fin h → Fin k → Fin (N + 1) → ℂ := fun j a ↦
    if j = j₀ a then
      Fin.insertNth (ι a)
        ((d j : ℂ) * u a j - ∑ r : Fin N, z a ((ι a).succAbove r) * v a r) (v a)
    else
      Fin.insertNth (ι a) ((d j : ℂ) * u a j) 0
  have hcomp : ∀ j : Fin h,
      ∃ P : MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ (d j),
        ∀ a i, MvPolynomial.aeval (z a) (MvPolynomial.pderiv i P.1) = w' j a i := fun j ↦
    exists_homog_pderiv_eq (hd1 j) (hdk j) z hz hnc (w' j)
  choose F hF using hcomp
  refine ⟨F, ?_, ?_⟩
  · intro a j
    have hhom := (MvPolynomial.mem_homogeneousSubmodule (d j) _).1 (F j).2
    have heul := congrArg (MvPolynomial.aeval (z a)) hhom.sum_X_mul_pderiv
    simp only [map_sum, map_mul, MvPolynomial.aeval_X, nsmul_eq_mul, map_natCast, hF j a] at heul
    have hsum : ∑ i : Fin (N + 1), z a i * w' j a i = (d j : ℂ) * u a j := by
      rw [Fin.sum_univ_succAbove (fun i ↦ z a i * w' j a i) (ι a)]
      by_cases hj : j = j₀ a
      · simp only [w', hj, ↓reduceIte, Fin.insertNth_apply_same, hz1 a, one_mul,
          Fin.insertNth_apply_succAbove]
        ring
      · simp only [w', hj, ↓reduceIte, Fin.insertNth_apply_same, hz1 a, one_mul,
          Fin.insertNth_apply_succAbove, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hsum] at heul
    have hdj : (d j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hd1 j; omega)
    exact mul_left_cancel₀ hdj heul.symm
  · intro a r
    have hFc : ∀ j, (HomogTupleSpace.component F j).1 = (F j).1 := fun _ ↦ rfl
    simp_rw [hFc, hF]
    rw [Finset.sum_eq_single (j₀ a)]
    · simp [w', Fin.insertNth_apply_succAbove, hlam1 a]
    · intro j _ hj
      simp [w', hj]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Shared rational-function builder for a Veronese barycenter
`∑ a, w a • hermitianVeroneseVec N M (z a)` with common denominator
`∏ a, (∑ i, (Re z_a_i)^2 + (Im z_a_i)^2)^M`. -/
private def veroneseBaryRational {PIdx : Type 0} {N M k' : ℕ}
    (zPoly : Fin (k' + 1) → Fin (N + 1) → CPoly PIdx)
    (wPoly : Fin (k' + 1) → MvPolynomial PIdx ℝ) :
    (VeroneseIdx N M → MvPolynomial PIdx ℝ) × MvPolynomial PIdx ℝ :=
  let D : Fin (k' + 1) → MvPolynomial PIdx ℝ := fun a ↦
    (∑ i : Fin (N + 1), ((zPoly a i).1 ^ 2 + (zPoly a i).2 ^ 2)) ^ M
  let yDen : MvPolynomial PIdx ℝ := ∏ a : Fin (k' + 1), D a
  let yNum : VeroneseIdx N M → MvPolynomial PIdx ℝ := fun ⟨α, β, b⟩ ↦
    ∑ a : Fin (k' + 1),
      let ent := cpolyMul (cpolyMonom (zPoly a) α) (cpolyConj (cpolyMonom (zPoly a) β))
      wPoly a * (if b = 0 then ent.1 else ent.2) *
        ∏ c ∈ Finset.univ.erase a, D c
  (yNum, yDen)

private lemma veroneseBaryRational_spec {PIdx : Type 0} {N M k' : ℕ}
    (zPoly : Fin (k' + 1) → Fin (N + 1) → CPoly PIdx)
    (wPoly : Fin (k' + 1) → MvPolynomial PIdx ℝ)
    (u : PIdx → ℝ)
    (hz : ∀ a : Fin (k' + 1), (fun i ↦ cpolyEval u (zPoly a i)) ≠ 0) :
    MvPolynomial.aeval u (veroneseBaryRational (M := M) zPoly wPoly).2 ≠ 0 ∧
    ∀ idx : VeroneseIdx N M,
      (∑ a : Fin (k' + 1), MvPolynomial.aeval u (wPoly a) •
        hermitianVeroneseVec N M (fun i ↦ cpolyEval u (zPoly a i))) idx =
      MvPolynomial.aeval u ((veroneseBaryRational (M := M) zPoly wPoly).1 idx) /
        MvPolynomial.aeval u (veroneseBaryRational (M := M) zPoly wPoly).2 := by
  let zVal : Fin (k' + 1) → Fin (N + 1) → ℂ := fun a i ↦ cpolyEval u (zPoly a i)
  have hDval : ∀ a : Fin (k' + 1),
      MvPolynomial.aeval u ((∑ i : Fin (N + 1), ((zPoly a i).1 ^ 2 + (zPoly a i).2 ^ 2)) ^ M) =
        vecNormSq (zVal a) ^ M := fun a ↦ by
    simp [vecNormSq_eq_sum, zVal]
  have hDpos : ∀ a : Fin (k' + 1), 0 < vecNormSq (zVal a) ^ M := fun a ↦
    pow_pos (vecNormSq_pos (hz a)) M
  have hDen_val : MvPolynomial.aeval u (veroneseBaryRational (M := M) zPoly wPoly).2 =
      ∏ a : Fin (k' + 1), vecNormSq (zVal a) ^ M := by
    simp [veroneseBaryRational, map_prod, hDval]
  have hDen_ne : MvPolynomial.aeval u (veroneseBaryRational (M := M) zPoly wPoly).2 ≠ 0 := by
    rw [hDen_val]; exact Finset.prod_ne_zero_iff.2 fun a _ ↦ (hDpos a).ne'
  refine ⟨hDen_ne, fun ⟨α, β, b⟩ ↦ ?_⟩
  rw [hDen_val]
  simp only [veroneseBaryRational, map_sum, map_mul, map_prod, hDval, Finset.sum_div,
    WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsplit : ∏ c : Fin (k' + 1), vecNormSq (zVal c) ^ M =
      vecNormSq (zVal a) ^ M * ∏ c ∈ Finset.univ.erase a, vecNormSq (zVal c) ^ M :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)).symm
  have hrest_ne : ∏ c ∈ Finset.univ.erase a, vecNormSq (zVal c) ^ M ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun c _ ↦ (hDpos c).ne'
  rw [hsplit, mul_div_mul_right _ _ hrest_ne]
  have hent : cpolyEval u (cpolyMul (cpolyMonom (zPoly a) α)
        (cpolyConj (cpolyMonom (zPoly a) β))) =
      (∏ i : Fin (N + 1), zVal a i ^ α.1 i) *
        starRingEnd ℂ (∏ i : Fin (N + 1), zVal a i ^ β.1 i) := by
    rw [cpolyEval_mul, cpolyEval_conj, cpolyEval_cpolyMonom, cpolyEval_cpolyMonom,
      MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
    simp only [map_one, one_mul, zVal]
  have hdiv_re : (veroneseEntry (zVal a) α β).re =
      (cpolyEval u (cpolyMul (cpolyMonom (zPoly a) α)
        (cpolyConj (cpolyMonom (zPoly a) β)))).re / vecNormSq (zVal a) ^ M := by
    rw [veroneseEntry_eq, ← hent, Complex.div_ofReal_re]
  have hdiv_im : (veroneseEntry (zVal a) α β).im =
      (cpolyEval u (cpolyMul (cpolyMonom (zPoly a) α)
        (cpolyConj (cpolyMonom (zPoly a) β)))).im / vecNormSq (zVal a) ^ M := by
    rw [veroneseEntry_eq, ← hent, Complex.div_ofReal_im]
  fin_cases b
  · change MvPolynomial.aeval u (wPoly a) * (hermitianVeroneseVec N M (zVal a)) (α, β, 0) = _
    rw [hermitianVeroneseVec_apply_zero, hdiv_re, cpolyEval_re]
    simp only [Fin.mk_zero, ↓reduceIte, div_eq_mul_inv]; ring
  · change MvPolynomial.aeval u (wPoly a) * (hermitianVeroneseVec N M (zVal a)) (α, β, 1) = _
    rw [hermitianVeroneseVec_apply_one, hdiv_im, cpolyEval_im]
    simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, div_eq_mul_inv]
    ring

/-- Helper: evaluate a homogeneous polynomial `F` and its partial derivatives as sums over
`TotalMonomIdx N d`. -/
private lemma aeval_totalCoeff_sum {N h : ℕ} {d : Fin h → ℕ} (c : TotalMonomIdx N d → ℂ)
    (z : Fin (N + 1) → ℂ) (j : Fin h) :
    MvPolynomial.aeval z ((tupleOfSplit (totalToSplitCLE N d c)).component j).1 =
      ∑ p : TotalMonomIdx N d,
        (if p.1 = j then MvPolynomial.aeval z (MvPolynomial.monomial p.2.1 (1 : ℂ)) else 0) *
          c p := by
  rw [tupleOfSplit_component_eq_sum, map_sum, Fintype.sum_sigma]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [↓reduceIte, ContinuousLinearEquiv.symm_apply_apply,
      MvPolynomial.aeval_monomial, map_one, one_mul, Algebra.algebraMap_self, RingHom.id_apply,
      mul_comm]
  · intro j' _ hj'; exact Finset.sum_eq_zero fun s _ ↦ by simp [hj']
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma pderiv_totalCoeff_sum {N h : ℕ} {d : Fin h → ℕ} (c : TotalMonomIdx N d → ℂ)
    (z : Fin (N + 1) → ℂ) (i : Fin (N + 1)) (lam : Fin h → ℂ) :
    ∑ j : Fin h, lam j *
      MvPolynomial.aeval z
        (MvPolynomial.pderiv i ((tupleOfSplit (totalToSplitCLE N d c)).component j).1) =
      ∑ p : TotalMonomIdx N d,
        (lam p.1 * MvPolynomial.aeval z
          (MvPolynomial.pderiv i (MvPolynomial.monomial p.2.1 (1 : ℂ)))) *
          c p := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tupleOfSplit_component_eq_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [ContinuousLinearEquiv.symm_apply_apply, MvPolynomial.pderiv_monomial,
    MvPolynomial.pderiv_monomial, one_mul, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

private lemma aeval_restCoeff_sum {N h : ℕ} {d : Fin h → ℕ} (x : RestHyp N d)
    (z : Fin (N + 1) → ℂ) (j : Fin h) :
    MvPolynomial.aeval z ((tupleOfSplit (0, x)).component j).1 =
      ∑ r : RestMonomIdx N d,
        (if r.1.1 = j then MvPolynomial.aeval z (MvPolynomial.monomial r.1.2.1 (1 : ℂ)) else 0) *
          x r := by
  have h1 := aeval_totalCoeff_sum ((totalToSplitCLE N d).symm (0, x)) z j
  rw [ContinuousLinearEquiv.apply_symm_apply] at h1
  rw [h1]
  let S : Finset (TotalMonomIdx N d) := Finset.univ.filter fun p ↦ p.2 ≠ baseMonom N (d p.1)
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [Finset.sum_subtype S (p := fun p ↦ p.2 ≠ baseMonom N (d p.1)) (fun _ ↦ by simp [S])]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [totalToSplitCLE_symm_apply_rest]
  · intro p _ hp
    have hbase : p.2 = baseMonom N (d p.1) := by
      simpa [S] using hp
    have h0 : (totalToSplitCLE N d).symm (0, x) p = 0 := by
      rcases p with ⟨j, m⟩; dsimp only at hbase; subst hbase
      exact totalToSplitCLE_symm_apply_base (0, x) j
    rw [h0, mul_zero]

private lemma pderiv_restCoeff_sum {N h : ℕ} {d : Fin h → ℕ} (x : RestHyp N d)
    (z : Fin (N + 1) → ℂ) (i : Fin (N + 1)) (lam : Fin h → ℂ) :
    ∑ j : Fin h, lam j *
      MvPolynomial.aeval z (MvPolynomial.pderiv i ((tupleOfSplit (0, x)).component j).1) =
      ∑ r : RestMonomIdx N d,
        (lam r.1.1 *
          MvPolynomial.aeval z (MvPolynomial.pderiv i (MvPolynomial.monomial r.1.2.1 (1 : ℂ)))) *
          x r := by
  have h1 := pderiv_totalCoeff_sum ((totalToSplitCLE N d).symm (0, x)) z i lam
  rw [ContinuousLinearEquiv.apply_symm_apply] at h1
  rw [h1]
  let S : Finset (TotalMonomIdx N d) := Finset.univ.filter fun p ↦ p.2 ≠ baseMonom N (d p.1)
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [Finset.sum_subtype S (p := fun p ↦ p.2 ≠ baseMonom N (d p.1)) (fun _ ↦ by simp [S])]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [totalToSplitCLE_symm_apply_rest]
  · intro p _ hp
    have hbase : p.2 = baseMonom N (d p.1) := by simpa [S] using hp
    have h0 : (totalToSplitCLE N d).symm (0, x) p = 0 := by
      rcases p with ⟨j, m⟩; dsimp only at hbase; subst hbase
      exact totalToSplitCLE_symm_apply_base (0, x) j
    rw [h0, mul_zero]

/-- Complex polynomial vector with `1` at coordinate `i` and variable pairs `(varRe r, varIm r)`
elsewhere. -/
private def chartVarCPoly {PIdx : Type 0} {n : ℕ} (i : Fin (n + 1))
    (varRe varIm : Fin n → PIdx) : Fin (n + 1) → CPoly PIdx :=
  Fin.insertNth (α := fun _ ↦ CPoly PIdx) i cpolyOne fun r ↦
    (MvPolynomial.X (varRe r), MvPolynomial.X (varIm r))

private lemma cpolyEval_chartVarCPoly {PIdx : Type 0} {n : ℕ} (u : PIdx → ℝ)
    (i : Fin (n + 1)) (varRe varIm : Fin n → PIdx) (v : Fin n → ℂ)
    (hre : ∀ r, u (varRe r) = (v r).re) (him : ∀ r, u (varIm r) = (v r).im) (j : Fin (n + 1)) :
    cpolyEval u (chartVarCPoly i varRe varIm j) =
      Fin.insertNth (α := fun _ ↦ ℂ) i 1 v j := by
  refine Fin.succAboveCases (i := i) ?_ ?_ j
  · simp [chartVarCPoly]
  · intro r; apply Complex.ext <;> simp [chartVarCPoly, hre, him]

private def covecChartCPoly {A : Type 0} {k' h' : ℕ}
    (j₀ : Fin (k' + 1) → Fin (h' + 1)) (m : Fin (k' + 1)) :
    Fin (h' + 1) → CPoly (A ⊕ (Fin (k' + 1) × Fin h' × Fin 2) ⊕ Fin k') :=
  chartVarCPoly (j₀ m)
    (fun r ↦ Sum.inr (Sum.inl (m, r, 0))) (fun r ↦ Sum.inr (Sum.inl (m, r, 1)))

private lemma cpolyEval_covecChartCPoly {A : Type 0} {k' h' : ℕ}
    (j₀ : Fin (k' + 1) → Fin (h' + 1)) (u : A ⊕ (Fin (k' + 1) × Fin h' × Fin 2) ⊕ Fin k' → ℝ)
    (μ : Fin (k' + 1) → Fin h' → ℂ)
    (hre : ∀ m r, u (Sum.inr (Sum.inl (m, r, 0))) = (μ m r).re)
    (him : ∀ m r, u (Sum.inr (Sum.inl (m, r, 1))) = (μ m r).im)
    (m : Fin (k' + 1)) (j : Fin (h' + 1)) :
    cpolyEval u (covecChartCPoly j₀ m j) =
      Fin.insertNth (α := fun _ ↦ ℂ) (j₀ m) 1 (μ m) j :=
  cpolyEval_chartVarCPoly u (j₀ m) _ _ (μ m) (hre m) (him m) j

private def baryWeightPoly {A B : Type 0} {k' : ℕ} :
    Fin (k' + 1) → MvPolynomial (A ⊕ B ⊕ Fin k') ℝ :=
  Fin.snoc (fun s : Fin k' ↦ MvPolynomial.X (Sum.inr (Sum.inr s)))
    (1 - ∑ s : Fin k', MvPolynomial.X (Sum.inr (Sum.inr s)))

private lemma aeval_baryWeightPoly {A B : Type 0} {k' : ℕ} (u : A ⊕ B ⊕ Fin k' → ℝ)
    (w : Fin (k' + 1) → ℝ) (hw : ∑ m, w m = 1)
    (hu : ∀ s : Fin k', u (Sum.inr (Sum.inr s)) = w s.castSucc) (m : Fin (k' + 1)) :
    MvPolynomial.aeval u (baryWeightPoly (A := A) (B := B) m) = w m := by
  refine Fin.lastCases ?_ ?_ m
  · simp only [baryWeightPoly, Fin.snoc_last, map_sub, map_one, map_sum, MvPolynomial.aeval_X, hu]
    have hsum := Fin.sum_univ_castSucc w
    linarith
  · intro s; simp [baryWeightPoly, hu]

/-- Surjectivity of a complex linear map `(ι → ℂ) → (RIdx → ℂ)` implies `card RIdx ≤ card ι`. -/
private lemma card_le_of_complex_surj {ι RIdx : Type 0} [Fintype ι] [Fintype RIdx]
    (M : RIdx → ι → ℂ)
    (hsurj : Function.Surjective (fun c : ι → ℂ ↦ fun eq : RIdx ↦ ∑ p : ι, M eq p * c p)) :
    Fintype.card RIdx ≤ Fintype.card ι := by
  let f : (ι → ℂ) →ₗ[ℂ] (RIdx → ℂ) :=
    { toFun := fun c eq ↦ ∑ p : ι, M eq p * c p
      map_add' := fun c₁ c₂ ↦ funext fun eq ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun s c ↦ funext fun eq ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by ring }
  have hle := LinearMap.finrank_le_finrank_of_surjective (f := f) hsurj
  simpa [Module.finrank_pi_fintype, Module.finrank_self] using hle

/-- Apply `coveredByDiff_closure_complex_kernel_rational_locus` and rewrite the dimension using
`Fintype.card RIdx ≤ Fintype.card ι` (valid whenever `T` is nonempty). -/
private lemma coveredByDiff_closure_of_complex_kernel_dim
    {ι PIdx RIdx LIdx : Type 0} [Fintype ι] [Fintype PIdx] [Fintype RIdx] [Fintype LIdx]
    {m : ℕ} (C : RIdx → ι → CPoly PIdx)
    (yNum : LIdx → MvPolynomial PIdx ℝ) (yDen : MvPolynomial PIdx ℝ)
    (T : Set ((ι → ℂ) × (LIdx → ℝ)))
    (hcond : ∀ q ∈ T, ∃ u : PIdx → ℝ,
      MvPolynomial.aeval u yDen ≠ 0 ∧
      Function.Surjective (fun c : ι → ℂ ↦ fun eq : RIdx ↦ ∑ p : ι, cpolyEval u (C eq p) * c p) ∧
      (∀ eq : RIdx, ∑ p : ι, cpolyEval u (C eq p) * q.1 p = 0) ∧
      (∀ l : LIdx, q.2 l = MvPolynomial.aeval u (yNum l) / MvPolynomial.aeval u yDen))
    (hdim : Fintype.card RIdx ≤ Fintype.card ι →
      Fintype.card PIdx + (2 * Fintype.card ι - 2 * Fintype.card RIdx) = m) :
    CoveredByDiff (closure T) m := by
  by_cases hEmpty : T = ∅
  · rw [hEmpty, closure_empty]; exact coveredByDiff_empty _ _
  · obtain ⟨q₀, hq₀⟩ := Set.nonempty_iff_ne_empty.2 hEmpty
    obtain ⟨u₀, _, hsurj₀, _, _⟩ := hcond q₀ hq₀
    have hRle := card_le_of_complex_surj (fun eq p ↦ cpolyEval u₀ (C eq p)) hsurj₀
    have hcov := coveredByDiff_closure_complex_kernel_rational_locus C yNum yDen T hcond
    rwa [hdim hRle] at hcov

private lemma coveredByDiff_closure_of_iUnion_equiv {E E' ChartIdx : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [Finite ChartIdx] {m : ℕ} (eAmb : E ≃L[ℝ] E') (T : ChartIdx → Set E) (S : Set E')
    (hTcov : ∀ ch, CoveredByDiff (closure (T ch)) m)
    (hsub : S ⊆ ⋃ ch : ChartIdx, eAmb.toHomeomorph '' T ch) :
    CoveredByDiff (closure S) m := by
  have hcl : closure S ⊆ ⋃ ch : ChartIdx, eAmb.toHomeomorph '' closure (T ch) := by
    refine closure_minimal (hsub.trans ?_) ?_
    · exact Set.iUnion_mono fun ch ↦ Set.image_mono subset_closure
    · exact isClosed_iUnion_of_finite fun ch ↦
        eAmb.toHomeomorph.isClosed_image.2 isClosed_closure
  exact (CoveredByDiff.iUnion fun ch ↦
    (hTcov ch).image_continuousLinearMap eAmb.toContinuousLinearMap).mono hcl

/-- Every point of `(ℙ^N_ℂ)^{an}` lies in some standard affine chart. -/
private lemma exists_chart_of_projPoint {N : ℕ}
    (p : (projectiveSpace ℂ N).Analytification ℂ) :
    ∃ (i : Fin (N + 1)) (a : Fin N → ℂ), projectiveSpaceChartEmbedding ℂ N i a = p := by
  have hm : p ∈ ⋃ i : Fin (N + 1), Set.range (projectiveSpaceChartEmbedding ℂ N i) := by
    rw [iUnion_range_projectiveSpaceChartEmbedding ℂ N]; exact Set.mem_univ _
  exact Set.mem_iUnion.1 hm

/-- **Dimension bound for `singHullV`**: for `1 ≤ h`, `1 ≤ k`, and `∀ j, 2 * k ≤ d j`,
`CoveredByDiff (closure (singHullV N d M k)) (Module.finrank ℝ (BaseFib h × RestHyp N d) - k - 1)`.
-/
theorem coveredByDiff_closure_singHullV {N h M k : ℕ} {d : Fin h → ℕ}
    (hh : 1 ≤ h) (hk : 1 ≤ k) (hd : ∀ j, 2 * k ≤ d j) :
    CoveredByDiff (closure (singHullV N d M k))
      (Module.finrank ℝ (BaseFib h × RestHyp N d) - k - 1) := by
  classical
  obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let PIdx := (Fin (k' + 1) × Fin N × Fin 2) ⊕ (Fin (k' + 1) × Fin h' × Fin 2) ⊕ Fin k'
  let RIdx := (Fin (k' + 1) × Fin (h' + 1)) ⊕ (Fin (k' + 1) × Fin N)
  let ChartIdx := (Fin (k' + 1) → Fin (N + 1)) × (Fin (k' + 1) → Fin (h' + 1))
  let eAmb : ((TotalMonomIdx N d → ℂ) × (VeroneseIdx N M → ℝ)) ≃L[ℝ]
      ((BaseFib (h' + 1) × RestHyp N d) × VerAmb N M) :=
    (totalToSplitCLE N d).prodCongr
      (WithLp.linearEquiv 2 ℝ (VeroneseIdx N M → ℝ)).symm.toContinuousLinearEquiv
  let T : ChartIdx → Set ((TotalMonomIdx N d → ℂ) × (VeroneseIdx N M → ℝ)) := fun ⟨ι, j₀⟩ ↦
    { q | ∃ (a : Fin (k' + 1) → Fin N → ℂ) (μ : Fin (k' + 1) → Fin h' → ℂ) (w : Fin (k' + 1) → ℝ),
      let z : Fin (k' + 1) → Fin (N + 1) → ℂ := fun m ↦ Fin.insertNth (ι m) 1 (a m)
      let lam : Fin (k' + 1) → Fin (h' + 1) → ℂ := fun m ↦ Fin.insertNth (j₀ m) 1 (μ m)
      (∀ m₁ m₂, m₁ ≠ m₂ → ∀ c : ℂ, z m₁ ≠ c • z m₂) ∧
      (∀ m j, MvPolynomial.aeval (z m)
        ((tupleOfSplit (totalToSplitCLE N d q.1)).component j).1 = 0) ∧
      (∀ m r, ∑ j : Fin (h' + 1), lam m j *
        MvPolynomial.aeval (z m)
          (MvPolynomial.pderiv ((ι m).succAbove r)
            ((tupleOfSplit (totalToSplitCLE N d q.1)).component j).1) = 0) ∧
      (∑ m, w m = 1) ∧
      (∀ idx : VeroneseIdx N M, q.2 idx =
        (∑ m, w m • hermitianVeroneseVec N M (z m)) idx) }
  have hTcov : ∀ ch : ChartIdx,
      CoveredByDiff (closure (T ch))
        (Module.finrank ℝ (BaseFib (h' + 1) × RestHyp N d) - (k' + 1) - 1) := by
    rintro ⟨ι, j₀⟩
    let zPoly : Fin (k' + 1) → Fin (N + 1) → CPoly PIdx := fun m ↦
      chartVarCPoly (ι m) (fun r ↦ Sum.inl (m, r, 0)) (fun r ↦ Sum.inl (m, r, 1))
    let lamPoly : Fin (k' + 1) → Fin (h' + 1) → CPoly PIdx := covecChartCPoly j₀
    let wPoly : Fin (k' + 1) → MvPolynomial PIdx ℝ := baryWeightPoly
    let C : RIdx → TotalMonomIdx N d → CPoly PIdx := fun eq p ↦
      match eq with
      | Sum.inl (m, j) => if p.1 = j then cpolyMonom (zPoly m) p.2.1 else cpolyZero
      | Sum.inr (m, r) => cpolyMul (lamPoly m p.1)
          (cpolyPderivMonom (zPoly m) ((ι m).succAbove r) p.2.1)
    let byRat := veroneseBaryRational (M := M) zPoly wPoly
    have hcond : ∀ q ∈ T (ι, j₀), ∃ u : PIdx → ℝ,
        MvPolynomial.aeval u byRat.2 ≠ 0 ∧
        Function.Surjective (fun c : TotalMonomIdx N d → ℂ ↦ fun eq : RIdx ↦
          ∑ p : TotalMonomIdx N d, cpolyEval u (C eq p) * c p) ∧
        (∀ eq : RIdx, ∑ p : TotalMonomIdx N d, cpolyEval u (C eq p) * q.1 p = 0) ∧
        (∀ idx : VeroneseIdx N M, q.2 idx =
          MvPolynomial.aeval u (byRat.1 idx) / MvPolynomial.aeval u byRat.2) := by
      rintro ⟨c, y⟩ ⟨a, μ, w, hnc, hval, hjac, hwsum, hy⟩
      let u : PIdx → ℝ := fun idx ↦
        match idx with
        | Sum.inl (m, r, b) => if b = 0 then (a m r).re else (a m r).im
        | Sum.inr (Sum.inl (m, r, b)) => if b = 0 then (μ m r).re else (μ m r).im
        | Sum.inr (Sum.inr s) => w s.castSucc
      have hz_eval : ∀ m i,
          cpolyEval u (zPoly m i) = Fin.insertNth (α := fun _ ↦ ℂ) (ι m) 1 (a m) i := fun m ↦
        cpolyEval_chartVarCPoly u (ι m) _ _ (a m) (fun _ ↦ rfl) (fun _ ↦ rfl)
      have hlam_eval := cpolyEval_covecChartCPoly j₀ u μ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      have hw_eval : ∀ m, MvPolynomial.aeval u (wPoly m) = w m :=
        aeval_baryWeightPoly u w hwsum (fun _ ↦ rfl)
      have hC_eval : ∀ (c' : TotalMonomIdx N d → ℂ) (eq : RIdx),
          ∑ p : TotalMonomIdx N d, cpolyEval u (C eq p) * c' p =
            match eq with
            | Sum.inl (m, j) =>
              MvPolynomial.aeval (Fin.insertNth (ι m) 1 (a m))
                ((tupleOfSplit (totalToSplitCLE N d c')).component j).1
            | Sum.inr (m, r) =>
              ∑ j : Fin (h' + 1), Fin.insertNth (α := fun _ ↦ ℂ) (j₀ m) 1 (μ m) j *
                MvPolynomial.aeval (Fin.insertNth (ι m) 1 (a m))
                  (MvPolynomial.pderiv ((ι m).succAbove r)
                    ((tupleOfSplit (totalToSplitCLE N d c')).component j).1) := by
        intro c' eq
        cases eq with
        | inl mj =>
          rcases mj with ⟨m, j⟩
          dsimp only
          rw [aeval_totalCoeff_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hp : p.1 = j
          · simp only [C, hp, ↓reduceIte, cpolyEval_cpolyMonom]
            have hfun : (fun i ↦ cpolyEval u (zPoly m i)) = Fin.insertNth (ι m) 1 (a m) :=
              funext (hz_eval m)
            rw [hfun]
          · simp [C, hp, cpolyEval_zero]
        | inr mr =>
          rcases mr with ⟨m, r⟩
          dsimp only
          rw [pderiv_totalCoeff_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [C, lamPoly, cpolyEval_mul, hlam_eval, cpolyEval_cpolyPderivMonom]
          have hfun : (fun i ↦ cpolyEval u (zPoly m i)) = Fin.insertNth (ι m) 1 (a m) :=
            funext (hz_eval m)
          rw [hfun]
      have hrat := veroneseBaryRational_spec (M := M) zPoly wPoly u fun m ↦ by
        have hfun : (fun i ↦ cpolyEval u (zPoly m i)) = Fin.insertNth (ι m) 1 (a m) :=
          funext (hz_eval m)
        rw [hfun]; exact insertNth_one_ne_zero (ι m) (a m)
      refine ⟨u, hrat.1, ?_, ?_, ?_⟩
      · intro target
        obtain ⟨F, hFval, hFjac⟩ := exists_homogTuple_eval_and_covec_eq (d := d) (k := k' + 1)
          (fun j ↦ by have := hd j; omega) (fun j ↦ by have := hd j; omega)
          (fun m ↦ Fin.insertNth (ι m) 1 (a m)) (fun m ↦ insertNth_one_ne_zero (ι m) (a m)) hnc
          ι (fun m ↦ Fin.insertNth_apply_same (α := fun _ ↦ ℂ) (ι m) 1 (a m))
          (fun m ↦ Fin.insertNth (j₀ m) 1 (μ m)) j₀
          (fun m ↦ Fin.insertNth_apply_same (α := fun _ ↦ ℂ) (j₀ m) 1 (μ m))
          (fun m j ↦ target (Sum.inl (m, j))) (fun m r ↦ target (Sum.inr (m, r)))
        refine ⟨(totalToSplitCLE N d).symm (tupleSplitHomeo N d F), funext fun eq ↦ ?_⟩
        dsimp only
        rw [hC_eval, ContinuousLinearEquiv.apply_symm_apply, tupleOfSplit_tupleSplitHomeo]
        cases eq with
        | inl mj => exact hFval mj.1 mj.2
        | inr mr => exact hFjac mr.1 mr.2
      · intro eq
        rw [hC_eval]
        cases eq with
        | inl mj => exact hval mj.1 mj.2
        | inr mr => exact hjac mr.1 mr.2
      · intro idx
        rw [hy idx, ← hrat.2 idx]
        have hsum_eq :
            ∑ m : Fin (k' + 1), w m • hermitianVeroneseVec N M (Fin.insertNth (ι m) 1 (a m)) =
            ∑ m : Fin (k' + 1), MvPolynomial.aeval u (wPoly m) •
              hermitianVeroneseVec N M (fun i ↦ cpolyEval u (zPoly m i)) :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [hw_eval m, show (fun i ↦ cpolyEval u (zPoly m i)) = Fin.insertNth (ι m) 1 (a m)
              from funext (hz_eval m)]
        rw [hsum_eq]
    refine coveredByDiff_closure_of_complex_kernel_dim C byRat.1 byRat.2 (T (ι, j₀)) hcond ?_
    intro hRle
    have hcardP : Fintype.card PIdx = (k' + 1) * N * 2 + (k' + 1) * h' * 2 + k' := by
      simp only [PIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
    have hcardR : Fintype.card RIdx = (k' + 1) * (h' + 1) + (k' + 1) * N := by
      simp only [RIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hmul : (k' + 1) * (h' + 1) = (k' + 1) * h' + (k' + 1) := by ring
    rw [finrank_prod_split_eq_card_total, hcardP, hcardR]
    rw [hcardR] at hRle
    have h1 : 2 * ((k' + 1) * (h' + 1) + (k' + 1) * N) ≤ 2 * Fintype.card (TotalMonomIdx N d) :=
      Nat.mul_le_mul_left 2 hRle
    omega
  have hsub : singHullV N d M (k' + 1) ⊆ ⋃ ch : ChartIdx, eAmb.toHomeomorph '' T ch := by
    rintro ⟨v, y⟩ ⟨p, w, hp, hsing, _, hwsum, hy⟩
    have hchart : ∀ m : Fin (k' + 1), ∃ (i : Fin (N + 1)) (a : Fin N → ℂ),
        projectiveSpaceChartEmbedding ℂ N i a = p m := fun m ↦ exists_chart_of_projPoint (p m)
    choose ι a ha using hchart
    have hcovec : ∀ m : Fin (k' + 1),
        (∀ j, MvPolynomial.aeval (Fin.insertNth (ι m) 1 (a m))
          ((tupleOfSplit v).component j).1 = 0) ∧
        ∃ (j₀ : Fin (h' + 1)) (μ : Fin h' → ℂ), ∀ i : Fin (N + 1),
          ∑ j : Fin (h' + 1), Fin.insertNth (α := fun _ ↦ ℂ) j₀ 1 μ j *
            MvPolynomial.aeval (Fin.insertNth (ι m) 1 (a m))
              (MvPolynomial.pderiv i ((tupleOfSplit v).component j).1) = 0 := fun m ↦ by
      apply exists_normalized_covec_of_isSingularAt (insertNth_one_ne_zero (ι m) (a m))
      rw [projPointOfVec_insertNth, ha m]; exact hsing m
    choose hval hcovec' using hcovec
    choose j₀ μ hμ using hcovec'
    refine Set.mem_iUnion.2 ⟨(ι, j₀), eAmb.symm (v, y), ?_, eAmb.apply_symm_apply _⟩
    refine ⟨a, μ, w, ?_, ?_, ?_, hwsum, ?_⟩
    · intro m₁ m₂ hm t heq
      dsimp only at heq
      by_cases ht : t = 0
      · exact insertNth_one_ne_zero (ι m₁) (a m₁) (by rw [heq, ht, zero_smul])
      · apply hm; apply hp
        rw [← ha m₁, ← ha m₂, ← projPointOfVec_insertNth, ← projPointOfVec_insertNth,
          projPointOfVec_eq_iff]
        exact ⟨t, ht, heq⟩
    · intro m j
      change MvPolynomial.aeval _
        ((tupleOfSplit (totalToSplitCLE N d ((totalToSplitCLE N d).symm v))).component j).1 = 0
      rw [ContinuousLinearEquiv.apply_symm_apply]; exact hval m j
    · intro m r
      change ∑ j, _ * MvPolynomial.aeval _ (MvPolynomial.pderiv _
        ((tupleOfSplit (totalToSplitCLE N d ((totalToSplitCLE N d).symm v))).component j).1) = 0
      rw [ContinuousLinearEquiv.apply_symm_apply]; exact hμ m ((ι m).succAbove r)
    · intro idx
      dsimp only at hy
      change y idx = _
      rw [hy]
      have hsum : ∑ m, w m • veroneseEmbed N M (p m) =
          ∑ m, w m • hermitianVeroneseVec N M (Fin.insertNth (ι m) 1 (a m)) :=
        Finset.sum_congr rfl fun m _ ↦ by
          rw [← ha m, ← projPointOfVec_insertNth, veroneseEmbed_projPointOfVec]
      rw [hsum]
  exact coveredByDiff_closure_of_iUnion_equiv eAmb T _ hTcov hsub

/-- **Dimension bound for `singHullHOut`**: for `1 ≤ h`, `1 ≤ k`, and `∀ j, 2 * (k + 1) ≤ d j`,
`CoveredByDiff (closure (singHullHOut N d M k)) (finrank ℝ (RestHyp N d) - k - 1)`. -/
theorem coveredByDiff_closure_singHullHOut {N h M k : ℕ} {d : Fin h → ℕ}
    (hh : 1 ≤ h) (hk : 1 ≤ k) (hd : ∀ j, 2 * (k + 1) ≤ d j) :
    CoveredByDiff (closure (singHullHOut N d M k))
      (Module.finrank ℝ (RestHyp N d) - k - 1) := by
  classical
  obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let PIdx := (Fin (k' + 1) × Fin N × Fin 2) ⊕ (Fin (k' + 1) × Fin h' × Fin 2) ⊕ Fin k'
  let RIdx := (Fin (k' + 1) × Fin (h' + 1)) ⊕ (Fin (k' + 1) × Fin N)
  let ChartIdx := (Fin (k' + 1) → Fin (N + 1)) × (Fin (k' + 1) → Fin (h' + 1))
  let eAmb : (RestHyp N d × (VeroneseIdx N M → ℝ)) ≃L[ℝ] (RestHyp N d × VerAmb N M) :=
    (ContinuousLinearEquiv.refl ℝ (RestHyp N d)).prodCongr
      (WithLp.linearEquiv 2 ℝ (VeroneseIdx N M → ℝ)).symm.toContinuousLinearEquiv
  let T : ChartIdx → Set (RestHyp N d × (VeroneseIdx N M → ℝ)) := fun ⟨ι, j₀⟩ ↦
    { q | ∃ (a : Fin (k' + 1) → Fin N → ℂ) (μ : Fin (k' + 1) → Fin h' → ℂ) (w : Fin (k' + 1) → ℝ),
      let z : Fin (k' + 1) → Fin (N + 1) → ℂ := fun m ↦ Fin.insertNth (ι m) 1 (a m)
      let lam : Fin (k' + 1) → Fin (h' + 1) → ℂ := fun m ↦ Fin.insertNth (j₀ m) 1 (μ m)
      (∀ m₁ m₂, m₁ ≠ m₂ → ∀ c : ℂ, z m₁ ≠ c • z m₂) ∧
      (∀ m, ∀ c : ℂ, z m ≠ c • baseVec N) ∧
      (∀ m j, MvPolynomial.aeval (z m) ((tupleOfSplit (0, q.1)).component j).1 = 0) ∧
      (∀ m r, ∑ j : Fin (h' + 1), lam m j *
        MvPolynomial.aeval (z m)
          (MvPolynomial.pderiv ((ι m).succAbove r) ((tupleOfSplit (0, q.1)).component j).1) = 0) ∧
      (∑ m, w m = 1) ∧
      (∀ idx : VeroneseIdx N M, q.2 idx = (∑ m, w m • hermitianVeroneseVec N M (z m)) idx) }
  have hTcov : ∀ ch : ChartIdx,
      CoveredByDiff (closure (T ch)) (Module.finrank ℝ (RestHyp N d) - (k' + 1) - 1) := by
    rintro ⟨ι, j₀⟩
    let zPoly : Fin (k' + 1) → Fin (N + 1) → CPoly PIdx := fun m ↦
      chartVarCPoly (ι m) (fun r ↦ Sum.inl (m, r, 0)) (fun r ↦ Sum.inl (m, r, 1))
    let lamPoly : Fin (k' + 1) → Fin (h' + 1) → CPoly PIdx := covecChartCPoly j₀
    let wPoly : Fin (k' + 1) → MvPolynomial PIdx ℝ := baryWeightPoly
    let C : RIdx → RestMonomIdx N d → CPoly PIdx := fun eq r ↦
      match eq with
      | Sum.inl (m, j) => if r.1.1 = j then cpolyMonom (zPoly m) r.1.2.1 else cpolyZero
      | Sum.inr (m, s) => cpolyMul (lamPoly m r.1.1)
          (cpolyPderivMonom (zPoly m) ((ι m).succAbove s) r.1.2.1)
    let byRat := veroneseBaryRational (M := M) zPoly wPoly
    have hcond : ∀ q ∈ T (ι, j₀), ∃ u : PIdx → ℝ,
        MvPolynomial.aeval u byRat.2 ≠ 0 ∧
        Function.Surjective (fun x : RestHyp N d ↦ fun eq : RIdx ↦
          ∑ r : RestMonomIdx N d, cpolyEval u (C eq r) * x r) ∧
        (∀ eq : RIdx, ∑ r : RestMonomIdx N d, cpolyEval u (C eq r) * q.1 r = 0) ∧
        (∀ idx : VeroneseIdx N M, q.2 idx =
          MvPolynomial.aeval u (byRat.1 idx) / MvPolynomial.aeval u byRat.2) := by
      rintro ⟨x, y⟩ ⟨a, μ, w, hnc, hnc0, hval, hjac, hwsum, hy⟩
      let u : PIdx → ℝ := fun idx ↦
        match idx with
        | Sum.inl (m, r, b) => if b = 0 then (a m r).re else (a m r).im
        | Sum.inr (Sum.inl (m, r, b)) => if b = 0 then (μ m r).re else (μ m r).im
        | Sum.inr (Sum.inr s) => w s.castSucc
      have hz_eval : ∀ m i,
          cpolyEval u (zPoly m i) = Fin.insertNth (α := fun _ ↦ ℂ) (ι m) 1 (a m) i := fun m ↦
        cpolyEval_chartVarCPoly u (ι m) _ _ (a m) (fun _ ↦ rfl) (fun _ ↦ rfl)
      have hlam_eval := cpolyEval_covecChartCPoly j₀ u μ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      have hw_eval : ∀ m, MvPolynomial.aeval u (wPoly m) = w m :=
        aeval_baryWeightPoly u w hwsum (fun _ ↦ rfl)
      have hC_eval : ∀ (x' : RestHyp N d) (eq : RIdx),
          ∑ r : RestMonomIdx N d, cpolyEval u (C eq r) * x' r =
            match eq with
            | Sum.inl (m, j) =>
              MvPolynomial.aeval (Fin.insertNth (ι m) 1 (a m))
                ((tupleOfSplit (0, x')).component j).1
            | Sum.inr (m, s) =>
              ∑ j : Fin (h' + 1), Fin.insertNth (α := fun _ ↦ ℂ) (j₀ m) 1 (μ m) j *
                MvPolynomial.aeval (Fin.insertNth (ι m) 1 (a m))
                  (MvPolynomial.pderiv ((ι m).succAbove s)
                    ((tupleOfSplit (0, x')).component j).1) := by
        intro x' eq
        cases eq with
        | inl mj =>
          rcases mj with ⟨m, j⟩
          dsimp only
          rw [aeval_restCoeff_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases hr : r.1.1 = j
          · simp only [C, hr, ↓reduceIte, cpolyEval_cpolyMonom]
            rw [show (fun i ↦ cpolyEval u (zPoly m i)) = Fin.insertNth (ι m) 1 (a m)
              from funext (hz_eval m)]
          · simp [C, hr, cpolyEval_zero]
        | inr ms =>
          rcases ms with ⟨m, s⟩
          dsimp only
          rw [pderiv_restCoeff_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [C, lamPoly, cpolyEval_mul, hlam_eval, cpolyEval_cpolyPderivMonom]
          rw [show (fun i ↦ cpolyEval u (zPoly m i)) = Fin.insertNth (ι m) 1 (a m)
            from funext (hz_eval m)]
      have hrat := veroneseBaryRational_spec (M := M) zPoly wPoly u fun m ↦ by
        rw [show (fun i ↦ cpolyEval u (zPoly m i)) = Fin.insertNth (ι m) 1 (a m)
          from funext (hz_eval m)]
        exact insertNth_one_ne_zero (ι m) (a m)
      refine ⟨u, hrat.1, ?_, ?_, ?_⟩
      · intro target
        let zExt : Fin (k' + 2) → Fin (N + 1) → ℂ :=
          Fin.cons (baseVec N) (fun m ↦ Fin.insertNth (ι m) 1 (a m))
        let ιExt : Fin (k' + 2) → Fin (N + 1) := Fin.cons 0 ι
        let lamExt : Fin (k' + 2) → Fin (h' + 1) → ℂ :=
          Fin.cons (fun _ ↦ 1) (fun m ↦ Fin.insertNth (j₀ m) 1 (μ m))
        let j₀Ext : Fin (k' + 2) → Fin (h' + 1) := Fin.cons 0 j₀
        have hzExt : ∀ m, zExt m ≠ 0 :=
          Fin.cases (baseVec_ne_zero N) fun m ↦ insertNth_one_ne_zero (ι m) (a m)
        have hncExt : ∀ m₁ m₂, m₁ ≠ m₂ → ∀ c : ℂ, zExt m₁ ≠ c • zExt m₂ := by
          intro m₁ m₂ hm c heq
          rcases Fin.eq_zero_or_eq_succ m₁ with rfl | ⟨m₁', rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ m₂ with rfl | ⟨m₂', rfl⟩
          · exact hm rfl
          · simp only [zExt, Fin.cons_zero, Fin.cons_succ] at heq
            by_cases hc : c = 0
            · exact baseVec_ne_zero N (by rw [heq, hc, zero_smul])
            · exact hnc0 m₂' c⁻¹ (by dsimp only; rw [heq, inv_smul_smul₀ hc])
          · simp only [zExt, Fin.cons_zero, Fin.cons_succ] at heq
            exact hnc0 m₁' c heq
          · simp only [zExt, Fin.cons_succ] at heq
            exact hnc m₁' m₂' (fun h' ↦ hm (congrArg Fin.succ h')) c heq
        obtain ⟨F, hFval, hFjac⟩ := exists_homogTuple_eval_and_covec_eq (d := d) (k := k' + 2)
          (fun j ↦ by have := hd j; omega) (fun j ↦ by have := hd j; omega)
          zExt hzExt hncExt ιExt
          (fun m ↦ by
            rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨m', rfl⟩
            · simp [zExt, ιExt, baseVec_zero]
            · simp [zExt, ιExt, Fin.insertNth_apply_same])
          lamExt j₀Ext
          (fun m ↦ by
            rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨m', rfl⟩
            · simp [lamExt, j₀Ext]
            · simp [lamExt, j₀Ext, Fin.insertNth_apply_same])
          (Fin.cons 0 fun m j ↦ target (Sum.inl (m, j)))
          (Fin.cons 0 fun m s ↦ target (Sum.inr (m, s)))
        have hFbase : F ∈ baseZeroHyperplane N d :=
          (mem_baseZeroHyperplane_iff F).2 fun j ↦ hFval 0 j
        have hF0 : (tupleSplitHomeo N d F).1 = 0 := (tupleSplitHomeo_fst_eq_zero_iff F).2 hFbase
        have hFeq : tupleOfSplit (0, (tupleSplitHomeo N d F).2) = F := by
          rw [← hF0, Prod.mk.eta, tupleOfSplit_tupleSplitHomeo]
        refine ⟨(tupleSplitHomeo N d F).2, funext fun eq ↦ ?_⟩
        dsimp only
        rw [hC_eval, hFeq]
        cases eq with
        | inl mj => exact hFval mj.1.succ mj.2
        | inr ms => exact hFjac ms.1.succ ms.2
      · intro eq
        rw [hC_eval]
        cases eq with
        | inl mj => exact hval mj.1 mj.2
        | inr ms => exact hjac ms.1 ms.2
      · intro idx
        rw [hy idx, ← hrat.2 idx]
        have hsum_eq :
            ∑ m : Fin (k' + 1), w m • hermitianVeroneseVec N M (Fin.insertNth (ι m) 1 (a m)) =
            ∑ m : Fin (k' + 1), MvPolynomial.aeval u (wPoly m) •
              hermitianVeroneseVec N M (fun i ↦ cpolyEval u (zPoly m i)) :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [hw_eval m, show (fun i ↦ cpolyEval u (zPoly m i)) = Fin.insertNth (ι m) 1 (a m)
              from funext (hz_eval m)]
        rw [hsum_eq]
    refine coveredByDiff_closure_of_complex_kernel_dim C byRat.1 byRat.2 (T (ι, j₀)) hcond ?_
    intro hRle
    have hcardP : Fintype.card PIdx = (k' + 1) * N * 2 + (k' + 1) * h' * 2 + k' := by
      simp only [PIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
    have hcardR : Fintype.card RIdx = (k' + 1) * (h' + 1) + (k' + 1) * N := by
      simp only [RIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hmul : (k' + 1) * (h' + 1) = (k' + 1) * h' + (k' + 1) := by ring
    rw [finrank_RestHyp, hcardP, hcardR]
    rw [hcardR] at hRle
    have h1 : 2 * ((k' + 1) * (h' + 1) + (k' + 1) * N) ≤ 2 * Fintype.card (RestMonomIdx N d) :=
      Nat.mul_le_mul_left 2 hRle
    omega
  have hsub : singHullHOut N d M (k' + 1) ⊆ ⋃ ch : ChartIdx, eAmb.toHomeomorph '' T ch := by
    rintro ⟨x, y⟩ ⟨p, w, hp, hpne, hsing, _, hwsum, hy⟩
    have hchart : ∀ m : Fin (k' + 1), ∃ (i : Fin (N + 1)) (a : Fin N → ℂ),
        projectiveSpaceChartEmbedding ℂ N i a = p m := fun m ↦ exists_chart_of_projPoint (p m)
    choose ι a ha using hchart
    have hcovec : ∀ m : Fin (k' + 1),
        (∀ j, MvPolynomial.aeval (Fin.insertNth (ι m) 1 (a m))
          ((tupleOfSplit (0, x)).component j).1 = 0) ∧
        ∃ (j₀ : Fin (h' + 1)) (μ : Fin h' → ℂ), ∀ i : Fin (N + 1),
          ∑ j : Fin (h' + 1), Fin.insertNth (α := fun _ ↦ ℂ) j₀ 1 μ j *
            MvPolynomial.aeval (Fin.insertNth (ι m) 1 (a m))
              (MvPolynomial.pderiv i ((tupleOfSplit (0, x)).component j).1) = 0 := fun m ↦ by
      apply exists_normalized_covec_of_isSingularAt (insertNth_one_ne_zero (ι m) (a m))
      rw [projPointOfVec_insertNth, ha m]; exact hsing m
    choose hval hcovec' using hcovec
    choose j₀ μ hμ using hcovec'
    refine Set.mem_iUnion.2 ⟨(ι, j₀), eAmb.symm (x, y), ?_, eAmb.apply_symm_apply _⟩
    refine ⟨a, μ, w, ?_, ?_, hval, fun m r ↦ hμ m ((ι m).succAbove r), hwsum, ?_⟩
    · intro m₁ m₂ hm t heq
      dsimp only at heq
      by_cases ht : t = 0
      · exact insertNth_one_ne_zero (ι m₁) (a m₁) (by rw [heq, ht, zero_smul])
      · apply hm; apply hp
        rw [← ha m₁, ← ha m₂, ← projPointOfVec_insertNth, ← projPointOfVec_insertNth,
          projPointOfVec_eq_iff]
        exact ⟨t, ht, heq⟩
    · intro m t heq
      dsimp only at heq
      by_cases ht : t = 0
      · exact insertNth_one_ne_zero (ι m) (a m) (by rw [heq, ht, zero_smul])
      · apply hpne m
        rw [← ha m, ← projPointOfVec_insertNth, basePoint_eq_projPointOfVec, projPointOfVec_eq_iff]
        exact ⟨t, ht, heq⟩
    · intro idx
      dsimp only at hy
      change y idx = _
      rw [hy]
      have hsum : ∑ m, w m • veroneseEmbed N M (p m) =
          ∑ m, w m • hermitianVeroneseVec N M (Fin.insertNth (ι m) 1 (a m)) :=
        Finset.sum_congr rfl fun m _ ↦ by
          rw [← ha m, ← projPointOfVec_insertNth, veroneseEmbed_projPointOfVec]
      rw [hsum]
  exact coveredByDiff_closure_of_iUnion_equiv eAmb T _ hTcov hsub

/-- **Dimension bound for `singHullHInA`**: for `1 ≤ h ≤ N`, `1 ≤ k`, and `∀ j, 2 * k ≤ d j`,
`CoveredByDiff (closure (singHullHInA N d M k)) (finrank ℝ (RestHyp N d) - 2 * (N - h) - k - 1)`. -/
theorem coveredByDiff_closure_singHullHInA {N h M k : ℕ} {d : Fin h → ℕ}
    (hh : 1 ≤ h) (hN : h ≤ N) (hk : 1 ≤ k) (hd : ∀ j, 2 * k ≤ d j) :
    CoveredByDiff (closure (singHullHInA N d M k))
      (Module.finrank ℝ (RestHyp N d) - 2 * (N - h) - k - 1) := by
  classical
  obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let PIdx := (Fin k' × Fin N × Fin 2) ⊕ (Fin (k' + 1) × Fin h' × Fin 2) ⊕ Fin k'
  let RIdx := Fin N ⊕ (Fin k' × Fin (h' + 1)) ⊕ (Fin k' × Fin N)
  let ChartIdx := (Fin k' → Fin (N + 1)) × (Fin (k' + 1) → Fin (h' + 1))
  let eAmb : (RestHyp N d × (VeroneseIdx N M → ℝ)) ≃L[ℝ] (RestHyp N d × VerAmb N M) :=
    (ContinuousLinearEquiv.refl ℝ (RestHyp N d)).prodCongr
      (WithLp.linearEquiv 2 ℝ (VeroneseIdx N M → ℝ)).symm.toContinuousLinearEquiv
  let T : ChartIdx → Set (RestHyp N d × (VeroneseIdx N M → ℝ)) := fun ⟨ι, j₀⟩ ↦
    { q | ∃ (a : Fin k' → Fin N → ℂ) (μ : Fin (k' + 1) → Fin h' → ℂ) (w : Fin (k' + 1) → ℝ),
      let z : Fin (k' + 1) → Fin (N + 1) → ℂ :=
        Fin.cons (baseVec N) (fun m ↦ Fin.insertNth (ι m) 1 (a m))
      let lam : Fin (k' + 1) → Fin (h' + 1) → ℂ := fun m ↦ Fin.insertNth (j₀ m) 1 (μ m)
      (∀ m₁ m₂, m₁ ≠ m₂ → ∀ c : ℂ, z m₁ ≠ c • z m₂) ∧
      (∀ s : Fin N, ∑ j : Fin (h' + 1), lam 0 j *
        MvPolynomial.aeval (baseVec N)
          (MvPolynomial.pderiv s.succ ((tupleOfSplit (0, q.1)).component j).1) = 0) ∧
      (∀ m : Fin k', ∀ j,
        MvPolynomial.aeval (z m.succ) ((tupleOfSplit (0, q.1)).component j).1 = 0) ∧
      (∀ m : Fin k', ∀ s : Fin N, ∑ j : Fin (h' + 1), lam m.succ j *
        MvPolynomial.aeval (z m.succ)
          (MvPolynomial.pderiv ((ι m).succAbove s)
            ((tupleOfSplit (0, q.1)).component j).1) = 0) ∧
      (∑ m, w m = 1) ∧
      (∀ idx : VeroneseIdx N M, q.2 idx = (∑ m, w m • hermitianVeroneseVec N M (z m)) idx) }
  have hTcov : ∀ ch : ChartIdx,
      CoveredByDiff (closure (T ch))
        (Module.finrank ℝ (RestHyp N d) - 2 * (N - (h' + 1)) - (k' + 1) - 1) := by
    rintro ⟨ι, j₀⟩
    let baseVecPoly : Fin (N + 1) → CPoly PIdx :=
      Fin.insertNth (α := fun _ ↦ CPoly PIdx) 0 cpolyOne (fun _ ↦ cpolyZero)
    let zPoly : Fin (k' + 1) → Fin (N + 1) → CPoly PIdx :=
      Fin.cons baseVecPoly fun m ↦
        chartVarCPoly (ι m) (fun r ↦ Sum.inl (m, r, 0)) (fun r ↦ Sum.inl (m, r, 1))
    let lamPoly : Fin (k' + 1) → Fin (h' + 1) → CPoly PIdx := covecChartCPoly j₀
    let wPoly : Fin (k' + 1) → MvPolynomial PIdx ℝ := baryWeightPoly
    let C : RIdx → RestMonomIdx N d → CPoly PIdx := fun eq r ↦
      match eq with
      | Sum.inl s => cpolyMul (lamPoly 0 r.1.1) (cpolyPderivMonom baseVecPoly s.succ r.1.2.1)
      | Sum.inr (Sum.inl (m, j)) =>
        if r.1.1 = j then cpolyMonom (zPoly m.succ) r.1.2.1 else cpolyZero
      | Sum.inr (Sum.inr (m, s)) => cpolyMul (lamPoly m.succ r.1.1)
          (cpolyPderivMonom (zPoly m.succ) ((ι m).succAbove s) r.1.2.1)
    let byRat := veroneseBaryRational (M := M) zPoly wPoly
    have hcond : ∀ q ∈ T (ι, j₀), ∃ u : PIdx → ℝ,
        MvPolynomial.aeval u byRat.2 ≠ 0 ∧
        Function.Surjective (fun x : RestHyp N d ↦ fun eq : RIdx ↦
          ∑ r : RestMonomIdx N d, cpolyEval u (C eq r) * x r) ∧
        (∀ eq : RIdx, ∑ r : RestMonomIdx N d, cpolyEval u (C eq r) * q.1 r = 0) ∧
        (∀ idx : VeroneseIdx N M, q.2 idx =
          MvPolynomial.aeval u (byRat.1 idx) / MvPolynomial.aeval u byRat.2) := by
      rintro ⟨x, y⟩ ⟨a, μ, w, hnc, hjac0, hval, hjac, hwsum, hy⟩
      let z : Fin (k' + 1) → Fin (N + 1) → ℂ :=
        Fin.cons (baseVec N) (fun m ↦ Fin.insertNth (ι m) 1 (a m))
      let u : PIdx → ℝ := fun idx ↦
        match idx with
        | Sum.inl (m, r, b) => if b = 0 then (a m r).re else (a m r).im
        | Sum.inr (Sum.inl (m, r, b)) => if b = 0 then (μ m r).re else (μ m r).im
        | Sum.inr (Sum.inr s) => w s.castSucc
      have hbase_eval : ∀ i, cpolyEval u (baseVecPoly i) = baseVec N i := fun i ↦ by
        refine Fin.succAboveCases (i := 0) ?_ ?_ i
        · simp [baseVecPoly, baseVec_zero, cpolyEval_one]
        · intro r; simp [baseVecPoly, baseVec_succ_eq_zero, cpolyEval_zero]
      have hz_eval : ∀ m i, cpolyEval u (zPoly m i) = z m i := fun m i ↦ by
        rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨m', rfl⟩
        · simp only [zPoly, z, Fin.cons_zero]; exact hbase_eval i
        · simp only [zPoly, z, Fin.cons_succ]
          exact cpolyEval_chartVarCPoly u (ι m') _ _ (a m') (fun _ ↦ rfl) (fun _ ↦ rfl) i
      have hlam_eval := cpolyEval_covecChartCPoly j₀ u μ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      have hw_eval : ∀ m, MvPolynomial.aeval u (wPoly m) = w m :=
        aeval_baryWeightPoly u w hwsum (fun _ ↦ rfl)
      have hC_eval : ∀ (x' : RestHyp N d) (eq : RIdx),
          ∑ r : RestMonomIdx N d, cpolyEval u (C eq r) * x' r =
            match eq with
            | Sum.inl s =>
              ∑ j : Fin (h' + 1), Fin.insertNth (α := fun _ ↦ ℂ) (j₀ 0) 1 (μ 0) j *
                MvPolynomial.aeval (baseVec N)
                  (MvPolynomial.pderiv s.succ ((tupleOfSplit (0, x')).component j).1)
            | Sum.inr (Sum.inl (m, j)) =>
              MvPolynomial.aeval (z m.succ) ((tupleOfSplit (0, x')).component j).1
            | Sum.inr (Sum.inr (m, s)) =>
              ∑ j : Fin (h' + 1), Fin.insertNth (α := fun _ ↦ ℂ) (j₀ m.succ) 1 (μ m.succ) j *
                MvPolynomial.aeval (z m.succ)
                  (MvPolynomial.pderiv ((ι m).succAbove s)
                    ((tupleOfSplit (0, x')).component j).1) := by
        intro x' eq
        rcases eq with s | ⟨m, j⟩ | ⟨m, s⟩
        · dsimp only
          rw [pderiv_restCoeff_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [C, lamPoly, cpolyEval_mul, hlam_eval, cpolyEval_cpolyPderivMonom]
          rw [show (fun i ↦ cpolyEval u (baseVecPoly i)) = baseVec N from funext hbase_eval]
        · dsimp only
          rw [aeval_restCoeff_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases hr : r.1.1 = j
          · simp only [C, hr, ↓reduceIte, cpolyEval_cpolyMonom]
            rw [show (fun i ↦ cpolyEval u (zPoly m.succ i)) = z m.succ
              from funext (hz_eval m.succ)]
          · simp [C, hr, cpolyEval_zero]
        · dsimp only
          rw [pderiv_restCoeff_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [C, lamPoly, cpolyEval_mul, hlam_eval, cpolyEval_cpolyPderivMonom]
          rw [show (fun i ↦ cpolyEval u (zPoly m.succ i)) = z m.succ
            from funext (hz_eval m.succ)]
      have hrat := veroneseBaryRational_spec (M := M) zPoly wPoly u fun m ↦ by
        rw [show (fun i ↦ cpolyEval u (zPoly m i)) = z m from funext (hz_eval m)]
        exact Fin.cases (baseVec_ne_zero N) (fun m' ↦ insertNth_one_ne_zero (ι m') (a m')) m
      refine ⟨u, hrat.1, ?_, ?_, ?_⟩
      · intro target
        obtain ⟨F, hFval, hFjac⟩ := exists_homogTuple_eval_and_covec_eq (d := d) (k := k' + 1)
          (fun j ↦ by have := hd j; omega) (fun j ↦ by have := hd j; omega)
          z (Fin.cases (baseVec_ne_zero N) fun m' ↦ insertNth_one_ne_zero (ι m') (a m')) hnc
          (Fin.cons 0 ι)
          (fun m ↦ by
            rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨m', rfl⟩
            · simp [z, baseVec_zero]
            · simp [z, Fin.insertNth_apply_same])
          (fun m ↦ Fin.insertNth (j₀ m) 1 (μ m)) j₀
          (fun m ↦ Fin.insertNth_apply_same (α := fun _ ↦ ℂ) (j₀ m) 1 (μ m))
          (Fin.cons 0 fun m j ↦ target (Sum.inr (Sum.inl (m, j))))
          (Fin.cons (fun s ↦ target (Sum.inl s)) fun m s ↦ target (Sum.inr (Sum.inr (m, s))))
        have hFbase : F ∈ baseZeroHyperplane N d :=
          (mem_baseZeroHyperplane_iff F).2 fun j ↦ hFval 0 j
        have hF0 : (tupleSplitHomeo N d F).1 = 0 := (tupleSplitHomeo_fst_eq_zero_iff F).2 hFbase
        have hFeq : tupleOfSplit (0, (tupleSplitHomeo N d F).2) = F := by
          rw [← hF0, Prod.mk.eta, tupleOfSplit_tupleSplitHomeo]
        refine ⟨(tupleSplitHomeo N d F).2, funext fun eq ↦ ?_⟩
        dsimp only
        rw [hC_eval, hFeq]
        rcases eq with s | ⟨m, j⟩ | ⟨m, s⟩
        · simpa [z, Fin.succAbove_zero] using hFjac 0 s
        · exact hFval m.succ j
        · exact hFjac m.succ s
      · intro eq
        rw [hC_eval]
        rcases eq with s | ⟨m, j⟩ | ⟨m, s⟩
        · exact hjac0 s
        · exact hval m j
        · exact hjac m s
      · intro idx
        rw [hy idx, ← hrat.2 idx]
        have hsum_eq : ∑ m : Fin (k' + 1), w m • hermitianVeroneseVec N M (z m) =
            ∑ m : Fin (k' + 1), MvPolynomial.aeval u (wPoly m) •
              hermitianVeroneseVec N M (fun i ↦ cpolyEval u (zPoly m i)) :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [hw_eval m, show (fun i ↦ cpolyEval u (zPoly m i)) = z m from funext (hz_eval m)]
        rw [hsum_eq]
    refine coveredByDiff_closure_of_complex_kernel_dim C byRat.1 byRat.2 (T (ι, j₀)) hcond ?_
    intro hRle
    have hcardP : Fintype.card PIdx = k' * N * 2 + (k' + 1) * h' * 2 + k' := by
      simp only [PIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
    have hcardR : Fintype.card RIdx = N + (k' * (h' + 1) + k' * N) := by
      simp only [RIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hmul1 : (k' + 1) * h' = k' * h' + h' := by ring
    have hmul2 : k' * (h' + 1) = k' * h' + k' := by ring
    rw [finrank_RestHyp, hcardP, hcardR]
    rw [hcardR] at hRle
    have h1 : 2 * (N + (k' * (h' + 1) + k' * N)) ≤ 2 * Fintype.card (RestMonomIdx N d) :=
      Nat.mul_le_mul_left 2 hRle
    omega
  have hsub : singHullHInA N d M (k' + 1) ⊆ ⋃ ch : ChartIdx, eAmb.toHomeomorph '' T ch := by
    rintro ⟨x, y⟩ ⟨p, w, hp, ⟨a₀, ha₀⟩, hsing, _, hwsum, hy⟩
    dsimp only at hy
    let σsw : Equiv.Perm (Fin (k' + 1)) := Equiv.swap 0 a₀
    let p' : Fin (k' + 1) → (projectiveSpace ℂ N).Analytification ℂ := p ∘ σsw
    let w' : Fin (k' + 1) → ℝ := w ∘ σsw
    have hp'_inj : Function.Injective p' := hp.comp σsw.injective
    have hp'_0 : p' 0 = basePoint N := by simp [p', σsw, ha₀]
    have hsing' : ∀ m, isSingularAt (tupleOfSplit (0, x)) (p' m) := fun m ↦ hsing (σsw m)
    have hw'_sum : ∑ m, w' m = 1 := by
      change ∑ m, w (σsw m) = 1
      rw [Equiv.sum_comp σsw w]; exact hwsum
    have hy' : y = ∑ m, w' m • veroneseEmbed N M (p' m) := by
      change y = ∑ m, w (σsw m) • veroneseEmbed N M (p (σsw m))
      rw [Equiv.sum_comp σsw (fun m ↦ w m • veroneseEmbed N M (p m))]; exact hy
    have hchart : ∀ m : Fin k', ∃ (i : Fin (N + 1)) (a : Fin N → ℂ),
        projectiveSpaceChartEmbedding ℂ N i a = p' m.succ :=
      fun m ↦ exists_chart_of_projPoint (p' m.succ)
    choose ι a ha using hchart
    let z : Fin (k' + 1) → Fin (N + 1) → ℂ :=
      Fin.cons (baseVec N) (fun m ↦ Fin.insertNth (ι m) 1 (a m))
    have hz_ne : ∀ m, z m ≠ 0 :=
      Fin.cases (baseVec_ne_zero N) fun m ↦ insertNth_one_ne_zero (ι m) (a m)
    have hzp : ∀ m, projPointOfVec (z m) (hz_ne m) = p' m :=
      Fin.cases (by
        change projPointOfVec (baseVec N) (baseVec_ne_zero N) = p' 0
        rw [← basePoint_eq_projPointOfVec, hp'_0]) fun m ↦ by
        simp [z, projPointOfVec_insertNth, ha m]
    have hcovec : ∀ m : Fin (k' + 1),
        (∀ j, MvPolynomial.aeval (z m) ((tupleOfSplit (0, x)).component j).1 = 0) ∧
        ∃ (j₀ : Fin (h' + 1)) (μ : Fin h' → ℂ), ∀ i : Fin (N + 1),
          ∑ j : Fin (h' + 1), Fin.insertNth (α := fun _ ↦ ℂ) j₀ 1 μ j *
            MvPolynomial.aeval (z m)
              (MvPolynomial.pderiv i ((tupleOfSplit (0, x)).component j).1) = 0 := fun m ↦ by
      apply exists_normalized_covec_of_isSingularAt (hz_ne m)
      rw [hzp m]; exact hsing' m
    choose hval hcovec' using hcovec
    choose j₀ μ hμ using hcovec'
    refine Set.mem_iUnion.2 ⟨(ι, j₀), eAmb.symm (x, y), ?_, eAmb.apply_symm_apply _⟩
    refine ⟨a, μ, w', ?_, fun s ↦ hμ 0 s.succ, fun m j ↦ hval m.succ j,
      fun m s ↦ hμ m.succ ((ι m).succAbove s), hw'_sum, ?_⟩
    · intro m₁ m₂ hm t heq
      change z m₁ = t • z m₂ at heq
      by_cases ht : t = 0
      · exact hz_ne m₁ (by rw [heq, ht, zero_smul])
      · apply hm; apply hp'_inj
        rw [← hzp m₁, ← hzp m₂, projPointOfVec_eq_iff]
        exact ⟨t, ht, heq⟩
    · intro idx
      change y idx = _
      rw [hy']
      have hsum :
          ∑ m, w' m • veroneseEmbed N M (p' m) =
          ∑ m, w' m • hermitianVeroneseVec N M (z m) :=
        Finset.sum_congr rfl fun m _ ↦ by
          rw [← hzp m, veroneseEmbed_projPointOfVec (hz_ne m)]
      rw [hsum]
  exact coveredByDiff_closure_of_iUnion_equiv eAmb T _ hTcov hsub

/-- **Dimension bound for `singHullHInB`**: for `1 ≤ h ≤ N` and `∀ j, 2 * (k + 1) ≤ d j`,
`CoveredByDiff (closure (singHullHInB N d M k))` holds in dimension
`Module.finrank ℝ (RestHyp N d) - 2 * (N - h) - (k + 1) - 1`. -/
theorem coveredByDiff_closure_singHullHInB {N h M k : ℕ} {d : Fin h → ℕ}
    (hh : 1 ≤ h) (hN : h ≤ N) (hd : ∀ j, 2 * (k + 1) ≤ d j) :
    CoveredByDiff (closure (singHullHInB N d M k))
      (Module.finrank ℝ (RestHyp N d) - 2 * (N - h) - (k + 1) - 1) :=
  (coveredByDiff_closure_singHullHInA (M := M) hh hN (Nat.succ_pos k) hd).mono
    (closure_mono (singHullHInB_subset_singHullHInA N d M k))

/-- **Codimension `≥ 2` bound for `singLocusV`**: when `1 ≤ h ≤ N` and `∀ j, 2 ≤ d j`. -/
theorem coveredByDiff_singLocusV {N h : ℕ} {d : Fin h → ℕ}
    (hh : 1 ≤ h) (hN : h ≤ N) (hd : ∀ j, 2 ≤ d j) :
    CoveredByDiff (singLocusV N d) (Module.finrank ℝ (BaseFib h × RestHyp N d) - 2) := by
  have hcov := coveredByDiff_closure_singHullV (N := N) (M := 0) (k := 1) hh le_rfl
    (fun j ↦ by have := hd j; omega)
  have hsub : singLocusV N d ⊆ Prod.fst '' closure (singHullV N d 0 1) := by
    intro v hv
    rw [mem_singLocusV_iff, mem_smoothCompleteIntersectionLocus_iff_not_exists_isSingularAt
      hN (fun j ↦ by have := hd j; omega)] at hv
    push Not at hv
    obtain ⟨p, hp⟩ := hv
    refine ⟨(v, veroneseEmbed N 0 p), subset_closure ?_, rfl⟩
    exact ⟨fun _ ↦ p, fun _ ↦ 1, fun a b _ ↦ Subsingleton.elim a b, fun _ ↦ hp,
      fun _ ↦ zero_le_one, by simp, by simp⟩
  have hdim : Module.finrank ℝ (BaseFib h × RestHyp N d) - 1 - 1 =
      Module.finrank ℝ (BaseFib h × RestHyp N d) - 2 := by omega
  rw [hdim] at hcov
  exact (hcov.image_continuousLinearMap (ContinuousLinearMap.fst ℝ _ _)).mono hsub

/-- **Codimension `≥ 2` bound for `singLocusH`**: when `1 ≤ h ≤ N` and `∀ j, 4 ≤ d j`. -/
theorem coveredByDiff_singLocusH {N h : ℕ} {d : Fin h → ℕ}
    (hh : 1 ≤ h) (hN : h ≤ N) (hd : ∀ j, 4 ≤ d j) :
    CoveredByDiff (singLocusH N d) (Module.finrank ℝ (RestHyp N d) - 2) := by
  have hcovOut := coveredByDiff_closure_singHullHOut (N := N) (d := d) (M := 0) (k := 1) hh le_rfl
    (fun j ↦ by have := hd j; omega)
  have hcovIn := coveredByDiff_closure_singHullHInA (N := N) (d := d) (M := 0) (k := 1) hh hN le_rfl
    (fun j ↦ by have := hd j; omega)
  have hdimOut : Module.finrank ℝ (RestHyp N d) - 1 - 1 = Module.finrank ℝ (RestHyp N d) - 2 := by
    omega
  rw [hdimOut] at hcovOut
  have hcovIn' : CoveredByDiff (closure (singHullHInA N d 0 1))
      (Module.finrank ℝ (RestHyp N d) - 2) :=
    hcovIn.mono_dim (by omega)
  have hsub : singLocusH N d ⊆
      Prod.fst '' closure (singHullHOut N d 0 1) ∪ Prod.fst '' closure (singHullHInA N d 0 1) := by
    intro x hx
    rw [mem_singLocusH_iff, mem_smoothCompleteIntersectionLocus_iff_not_exists_isSingularAt
      hN (fun j ↦ by have := hd j; omega)] at hx
    push Not at hx
    obtain ⟨p, hp⟩ := hx
    by_cases hpb : p = basePoint N
    · exact Or.inr ⟨(x, veroneseEmbed N 0 p), subset_closure
        ⟨fun _ ↦ p, fun _ ↦ 1, fun a b _ ↦ Subsingleton.elim a b, ⟨0, hpb⟩, fun _ ↦ hp,
          fun _ ↦ zero_le_one, by simp, by simp⟩, rfl⟩
    · exact Or.inl ⟨(x, veroneseEmbed N 0 p), subset_closure
        ⟨fun _ ↦ p, fun _ ↦ 1, fun a b _ ↦ Subsingleton.elim a b, fun _ ↦ hpb, fun _ ↦ hp,
          fun _ ↦ zero_le_one, by simp, by simp⟩, rfl⟩
  exact ((hcovOut.image_continuousLinearMap (ContinuousLinearMap.fst ℝ _ _)).union
    (hcovIn'.image_continuousLinearMap (ContinuousLinearMap.fst ℝ _ _))).mono hsub

end SingularHulls

end AlgebraicGeometry

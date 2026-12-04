module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.JacobianLocus

import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# `GL_{N+1}(ℂ)` Pullback Action and Hermite Gradient Interpolation

Constructs the continuous `GL_{N+1}(ℂ)` pullback action on `HomogTupleSpace N d`, shows it
preserves `smoothCompleteIntersectionLocus N d` and acts equivariantly on projective zero loci,
and establishes Hermite pure-gradient interpolation for homogeneous polynomials of degree
`D ≥ max 1 (2 * r - 1)`.

## Main declarations

* `AlgebraicGeometry.homogPolyPullback`, `AlgebraicGeometry.aeval_homogPolyPullback`,
  `AlgebraicGeometry.homogPolyPullback_isHomogeneous`, `AlgebraicGeometry.homogPolyPullback_one`,
  `AlgebraicGeometry.homogPolyPullback_mul`.
* `AlgebraicGeometry.homogTuplePullback`, `AlgebraicGeometry.homogTuplePullback_component`,
  `AlgebraicGeometry.homogTuplePullback_one`, `AlgebraicGeometry.homogTuplePullback_mul`,
  `AlgebraicGeometry.homogTupleJacobian_pullback`,
  `AlgebraicGeometry.continuous_homogTuplePullback`,
  `AlgebraicGeometry.homogTuplePullback_mem_smoothCompleteIntersectionLocus_iff`,
  `AlgebraicGeometry.projPointOfVec_mem_projectiveZeroLocus_pullback_iff`.
* `AlgebraicGeometry.exists_homog_pderiv_eq`.
-/

public section

open AlgebraicGeometry MvPolynomial TopologicalSpace Topology

namespace AlgebraicGeometry

/-! ### Continuous `GL_{N+1}(ℂ)` pullback action -/

section GLAction

/-- Pullback of a polynomial `p ∈ ℂ[Z₀, …, Z_N]` by a matrix
`A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ`, sending `Z_i ↦ ∑ k, A i k * Z_k`. -/
noncomputable def homogPolyPullback {N : ℕ}
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    MvPolynomial (Fin (N + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (N + 1)) ℂ :=
  MvPolynomial.aeval fun i ↦ ∑ k : Fin (N + 1), MvPolynomial.C (A i k) * MvPolynomial.X k

/-- Evaluating the matrix pullback `homogPolyPullback A p` at `z` equals evaluating `p` at
`A *ᵥ z`. -/
@[simp]
theorem aeval_homogPolyPullback {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (z : Fin (N + 1) → ℂ) (p : MvPolynomial (Fin (N + 1)) ℂ) :
    MvPolynomial.aeval z (homogPolyPullback A p) = MvPolynomial.aeval (A.mulVec z) p := by
  have hcomp : (MvPolynomial.aeval z).comp (homogPolyPullback A) =
      MvPolynomial.aeval (A.mulVec z) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [homogPolyPullback, Matrix.mulVec, dotProduct]
  exact AlgHom.congr_fun hcomp p

/-- Linear coordinate pullback preserves homogeneity of every degree `k`. -/
theorem homogPolyPullback_isHomogeneous {N k : ℕ}
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) {p : MvPolynomial (Fin (N + 1)) ℂ}
    (hp : p.IsHomogeneous k) : (homogPolyPullback A p).IsHomogeneous k := by
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hdeg : s.degree = k := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hs)
  rw [homogPolyPullback, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (by simp)]
  have hlin (i : Fin (N + 1)) :
      (∑ r : Fin (N + 1), MvPolynomial.C (A i r) * MvPolynomial.X r).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun r _ ↦ by
      simpa only [zero_add] using
        (MvPolynomial.isHomogeneous_C (Fin (N + 1)) (A i r)).mul (MvPolynomial.isHomogeneous_X ℂ r)
  have hprod :
      (∏ i : Fin (N + 1),
        (∑ r : Fin (N + 1), MvPolynomial.C (A i r) * MvPolynomial.X r) ^ s i).IsHomogeneous
        (∑ i : Fin (N + 1), s i) :=
    MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i ↦ (∑ r : Fin (N + 1), MvPolynomial.C (A i r) * MvPolynomial.X r) ^ s i)
      (fun i ↦ s i) (fun i _ ↦ by simpa using (hlin i).pow (s i))
  rw [← Finsupp.degree_eq_sum, hdeg] at hprod
  simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin (N + 1)) (p.coeff s)).mul hprod

/-- Pulling back a polynomial by the identity matrix fixes it. -/
@[simp]
theorem homogPolyPullback_one {N : ℕ} (p : MvPolynomial (Fin (N + 1)) ℂ) :
    homogPolyPullback (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) p = p := by
  have hcomp : homogPolyPullback (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [homogPolyPullback, Matrix.one_apply]
  exact AlgHom.congr_fun hcomp p

/-- Contravariant functoriality of `homogPolyPullback` under matrix multiplication. -/
theorem homogPolyPullback_mul {N : ℕ}
    (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (p : MvPolynomial (Fin (N + 1)) ℂ) :
    homogPolyPullback B (homogPolyPullback A p) = homogPolyPullback (A * B) p := by
  have hcomp : (homogPolyPullback B).comp (homogPolyPullback A) = homogPolyPullback (A * B) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, homogPolyPullback, MvPolynomial.aeval_X, map_sum, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Finset.mul_sum, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (mul_assoc _ _ _).symm
  exact AlgHom.congr_fun hcomp p

/-- Pullback action of matrices on `HomogTupleSpace N d`. -/
noncomputable def homogTuplePullback {N h : ℕ} {d : Fin h → ℕ}
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (F : HomogTupleSpace N d) :
    HomogTupleSpace N d :=
  fun j ↦ ⟨homogPolyPullback A (F.component j).1,
    (MvPolynomial.mem_homogeneousSubmodule (d j) _).mpr
      (homogPolyPullback_isHomogeneous A
        ((MvPolynomial.mem_homogeneousSubmodule (d j) _).mp (F.component j).2))⟩

/-- The `j`-th polynomial component of `homogTuplePullback A F` is
`homogPolyPullback A (F.component j).1`. -/
@[simp]
theorem homogTuplePullback_component {N h : ℕ} {d : Fin h → ℕ}
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (F : HomogTupleSpace N d) (j : Fin h) :
    ((homogTuplePullback A F).component j).1 = homogPolyPullback A (F.component j).1 := by
  rfl

/-- Pulling back a homogeneous polynomial tuple by the identity matrix fixes it. -/
@[simp]
theorem homogTuplePullback_one {N h : ℕ} {d : Fin h → ℕ} (F : HomogTupleSpace N d) :
    homogTuplePullback (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) F = F := by
  funext j
  exact Subtype.ext (homogPolyPullback_one (F.component j).1)

/-- Contravariant functoriality of `homogTuplePullback` under matrix multiplication. -/
theorem homogTuplePullback_mul {N h : ℕ} {d : Fin h → ℕ}
    (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (F : HomogTupleSpace N d) :
    homogTuplePullback B (homogTuplePullback A F) = homogTuplePullback (A * B) F := by
  funext j
  exact Subtype.ext (homogPolyPullback_mul A B (F.component j).1)

/-- Chain rule for `pderiv` of `homogPolyPullback`. -/
private theorem pderiv_homogPolyPullback {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (k : Fin (N + 1)) (p : MvPolynomial (Fin (N + 1)) ℂ) :
    MvPolynomial.pderiv k (homogPolyPullback A p) =
      ∑ r : Fin (N + 1), MvPolynomial.C (A r k) *
        homogPolyPullback A (MvPolynomial.pderiv r p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [homogPolyPullback]
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hXi : MvPolynomial.pderiv k (homogPolyPullback A (MvPolynomial.X i)) =
        MvPolynomial.C (A i k) := by
      simp [homogPolyPullback, MvPolynomial.pderiv_X, Pi.single_apply]
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, hXi, map_add,
      MvPolynomial.pderiv_X, Pi.single_apply, apply_ite (homogPolyPullback A), map_zero,
      mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.mul_sum]
    have hfirst : ∑ r : Fin (N + 1), (if i = r then MvPolynomial.C (A r k) * homogPolyPullback A p
        else 0) = MvPolynomial.C (A i k) * homogPolyPullback A p := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hri
        simp [hri.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hfirst, mul_comm (homogPolyPullback A p)]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ mul_left_comm _ _ _

/-- Chain rule for the Jacobian matrix of `homogTuplePullback A F` at `z`. -/
theorem homogTupleJacobian_pullback {N h : ℕ} {d : Fin h → ℕ}
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (F : HomogTupleSpace N d)
    (z : Fin (N + 1) → ℂ) :
    homogTupleJacobian (homogTuplePullback A F) z =
      homogTupleJacobian F (A.mulVec z) * A := by
  ext j k
  simp only [homogTupleJacobian_apply, homogTuplePullback_component,
    pderiv_homogPolyPullback, map_sum, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply, aeval_homogPolyPullback, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- `homogTuplePullback` is jointly continuous in `(A, F)`. -/
theorem continuous_homogTuplePullback {N h : ℕ} {d : Fin h → ℕ} :
    Continuous (fun p : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ × HomogTupleSpace N d ↦
      homogTuplePullback p.1 p.2) := by
  rw [← (homogTupleSpaceHomeomorphCoeff N d).comp_continuous_iff]
  rw [continuous_pi_iff]; intro j
  rw [continuous_pi_iff]; intro t
  have heq : (fun p : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ × HomogTupleSpace N d ↦
      homogTupleSpaceHomeomorphCoeff N d (homogTuplePullback p.1 p.2) j t) =
      fun p ↦ ∑ s : HomogMonomialIndex N (d j),
        homogTupleSpaceHomeomorphCoeff N d p.2 j s *
          (homogPolyPullback p.1 (MvPolynomial.monomial s.1 1)).coeff t.1 := by
    ext ⟨A, F⟩
    rw [homogTupleSpaceHomeomorphCoeff_apply]
    change (homogPolyPullback A (F.component j).1).coeff t.1 = _
    have hrec := (homogSubmoduleEquivCoeff N (d j)).symm_apply_apply (F.component j)
    have hval := congrArg (fun q ↦ (homogPolyPullback A q.1).coeff t.1) hrec
    rw [← hval, homogSubmoduleEquivCoeff_symm_apply, map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [homogSubmoduleEquivCoeff_apply, ← homogTupleSpaceHomeomorphCoeff_apply]
    have hmon : MvPolynomial.monomial s.1 (homogTupleSpaceHomeomorphCoeff N d F j s) =
        MvPolynomial.C (homogTupleSpaceHomeomorphCoeff N d F j s) *
          MvPolynomial.monomial s.1 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hmon, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
      MvPolynomial.coeff_C_mul]
  change Continuous (fun p : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ × HomogTupleSpace N d ↦
    homogTupleSpaceHomeomorphCoeff N d (homogTuplePullback p.1 p.2) j t)
  rw [heq]
  refine continuous_finsetSum _ fun s _ ↦ Continuous.mul ?_ ?_
  · exact ((continuous_apply s).comp ((continuous_apply j).comp
      ((homogTupleSpaceHomeomorphCoeff N d).continuous.comp continuous_snd)))
  · have hcoeff_cont : ∀ (q : MvPolynomial (Fin (N + 1)) ℂ) (u : Fin (N + 1) →₀ ℕ),
        Continuous (fun A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ ↦
          (homogPolyPullback A q).coeff u) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c =>
        intro u
        have hC : ∀ A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ,
            (homogPolyPullback A (MvPolynomial.C c)).coeff u = (MvPolynomial.C c).coeff u := by
          intro A
          rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
        simp_rw [hC]
        exact continuous_const
      | add p₁ p₂ h₁ h₂ =>
        intro u
        have hadd : ∀ A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ,
            (homogPolyPullback A (p₁ + p₂)).coeff u =
              (homogPolyPullback A p₁).coeff u + (homogPolyPullback A p₂).coeff u := fun A ↦ by
          rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        simp_rw [hadd]
        exact (h₁ u).add (h₂ u)
      | mul_X p i hp =>
        intro u
        have hX : ∀ A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ,
            homogPolyPullback A (MvPolynomial.X i) =
              ∑ k : Fin (N + 1), MvPolynomial.C (A i k) * MvPolynomial.X k := fun A ↦ by
          simp [homogPolyPullback]
        simp_rw [map_mul, hX, Finset.mul_sum, MvPolynomial.coeff_sum]
        refine continuous_finsetSum _ fun k _ ↦ ?_
        have hterm (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
            (homogPolyPullback A p * (MvPolynomial.C (A i k) * MvPolynomial.X k)).coeff u =
              A i k * if k ∈ u.support then
                (homogPolyPullback A p).coeff (u - Finsupp.single k 1) else 0 := by
          rw [mul_left_comm, MvPolynomial.coeff_C_mul]
          congr 1
          by_cases hk : k ∈ u.support
          · simp only [hk, ↓reduceIte]
            have hle : Finsupp.single k 1 ≤ u :=
              Finsupp.single_le_iff.mpr
                (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk))
            have hadd := tsub_add_cancel_of_le hle
            conv_lhs => rw [← hadd]
            exact MvPolynomial.coeff_mul_X _ k _
          · simp only [hk, ↓reduceIte]
            have hu0 : u k = 0 := Finsupp.notMem_support_iff.mp hk
            rw [MvPolynomial.coeff_mul, Finset.sum_eq_zero]
            intro x hx
            rw [Finset.mem_antidiagonal] at hx
            by_cases hx2 : x.2 = Finsupp.single k 1
            · have := congrFun (congrArg DFunLike.coe hx) k
              simp [hx2, hu0] at this
            · simp [MvPolynomial.coeff_X, Ne.symm hx2]
        simp_rw [hterm]
        refine Continuous.mul (continuous_id.matrix_elem i k) ?_
        split_ifs
        · exact hp _
        · exact continuous_const
    exact (hcoeff_cont (MvPolynomial.monomial s.1 1) t.1).comp continuous_fst

/-- Invertible linear coordinate changes preserve `smoothCompleteIntersectionLocus N d`. -/
theorem homogTuplePullback_mem_smoothCompleteIntersectionLocus_iff {N h : ℕ} {d : Fin h → ℕ}
    (hN : h ≤ N) (hd : ∀ j, 1 ≤ d j) (g : GL (Fin (N + 1)) ℂ) (F : HomogTupleSpace N d) :
    homogTuplePullback g.1 F ∈ smoothCompleteIntersectionLocus N d ↔
      F ∈ smoothCompleteIntersectionLocus N d := by
  have hdet : g.1.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit)
  have hmul_ne (z : Fin (N + 1) → ℂ) (hz : z ≠ 0) : g.1.mulVec z ≠ 0 := fun h0 ↦ hz <| by
    have := congrArg (g⁻¹.1.mulVec) h0
    simpa [Matrix.mulVec_mulVec] using this
  rw [mem_smoothCompleteIntersectionLocus_iff_jacobian hN hd,
    mem_smoothCompleteIntersectionLocus_iff_jacobian hN hd]
  constructor
  · intro hF z hz0 hz
    let w := g⁻¹.1.mulVec z
    have hw0 : w ≠ 0 := fun h0 ↦ hz0 <| by
      have := congrArg g.1.mulVec h0
      simpa [w, Matrix.mulVec_mulVec] using this
    have hgw : g.1.mulVec w = z := by simp [w, Matrix.mulVec_mulVec]
    have hw : ∀ j, MvPolynomial.aeval w ((homogTuplePullback g.1 F).component j).1 = 0 := fun j ↦ by
      change MvPolynomial.aeval w (homogPolyPullback g.1 (F.component j).1) = 0
      rw [aeval_homogPolyPullback, hgw]
      exact hz j
    have hr := hF w hw0 hw
    rw [homogTupleJacobian_pullback, hgw, Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hdet] at hr
    exact hr
  · intro hF z hz0 hz
    rw [homogTupleJacobian_pullback, Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hdet]
    refine hF (g.1.mulVec z) (hmul_ne z hz0) fun j ↦ ?_
    simpa [homogTuplePullback_component, aeval_homogPolyPullback] using hz j

/-- Zero-locus equivariance under `homogTuplePullback`. -/
theorem projPointOfVec_mem_projectiveZeroLocus_pullback_iff {N h : ℕ} {d : Fin h → ℕ}
    (g : GL (Fin (N + 1)) ℂ) (F : HomogTupleSpace N d)
    {z : Fin (N + 1) → ℂ} (hz : z ≠ 0) :
    projPointOfVec z hz ∈ projectiveZeroLocus (homogTuplePullback g.1 F) ↔
      projPointOfVec (g.1.mulVec z) (fun h0 ↦ hz <| by
        have := congrArg g⁻¹.1.mulVec h0
        simpa [Matrix.mulVec_mulVec] using this) ∈ projectiveZeroLocus F := by
  rw [projPointOfVec_mem_projectiveZeroLocus_iff, projPointOfVec_mem_projectiveZeroLocus_iff]
  simp only [homogTuplePullback_component, aeval_homogPolyPullback]

end GLAction

/-! ### Hermite pure-gradient interpolation -/

section GradientInterpolation

private theorem exists_linearForm_one_zero {N : ℕ} {u v : Fin (N + 1) → ℂ}
    (hv : v ≠ 0) (hnc : ∀ c : ℂ, u ≠ c • v) :
    ∃ L : MvPolynomial (Fin (N + 1)) ℂ, L.IsHomogeneous 1 ∧
      MvPolynomial.aeval u L = 1 ∧ MvPolynomial.aeval v L = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  simp only [Pi.zero_apply] at hi
  have hex : ∃ k : Fin (N + 1), u k * v i - u i * v k ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hnc (u i / v i)
    ext k
    simp only [Pi.smul_apply, smul_eq_mul]
    have hk : u k * v i = u i * v k := sub_eq_zero.mp (hall k)
    rw [div_mul_eq_mul_div, eq_div_iff hi]
    exact hk
  obtain ⟨k, hdet⟩ := hex
  let c₁ : ℂ := v i / (u k * v i - u i * v k)
  let c₂ : ℂ := -(v k) / (u k * v i - u i * v k)
  refine ⟨MvPolynomial.C c₁ * MvPolynomial.X k + MvPolynomial.C c₂ * MvPolynomial.X i,
    ?_, ?_, ?_⟩
  · have h1 : (MvPolynomial.C c₁ * MvPolynomial.X k).IsHomogeneous 1 := by
      simpa only [zero_add] using
        (MvPolynomial.isHomogeneous_C _ c₁).mul (MvPolynomial.isHomogeneous_X ℂ k)
    have h2 : (MvPolynomial.C c₂ * MvPolynomial.X i).IsHomogeneous 1 := by
      simpa only [zero_add] using
        (MvPolynomial.isHomogeneous_C _ c₂).mul (MvPolynomial.isHomogeneous_X ℂ i)
    exact h1.add h2
  · simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Algebra.algebraMap_self, RingHom.id_apply, c₁, c₂]
    calc v i / (u k * v i - u i * v k) * u k + -v k / (u k * v i - u i * v k) * u i
        = (u k * v i - u i * v k) / (u k * v i - u i * v k) := by ring
      _ = 1 := div_self hdet
  · simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Algebra.algebraMap_self, RingHom.id_apply, c₁, c₂]
    ring

/-- **Hermite pure-gradient interpolation**: for `D ≥ max 1 (2 * r - 1)` and pairwise
non-collinear nonzero vectors `z : Fin r → Fin (N + 1) → ℂ`, the pure gradient evaluation map
`P ↦ (a, i) ↦ aeval (z a) (pderiv i P)` from degree-`D` homogeneous polynomials to
`Fin r → Fin (N + 1) → ℂ` is surjective. -/
theorem exists_homog_pderiv_eq {N r D : ℕ} (hD1 : 1 ≤ D) (hDr : 2 * r ≤ D + 1)
    (z : Fin r → Fin (N + 1) → ℂ) (hz : ∀ a, z a ≠ 0)
    (hnc : ∀ a b, a ≠ b → ∀ c : ℂ, z a ≠ c • z b)
    (w : Fin r → Fin (N + 1) → ℂ) :
    ∃ P : MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ D,
      ∀ a i, MvPolynomial.aeval (z a) (MvPolynomial.pderiv i P.1) = w a i := by
  classical
  have hsingle : ∀ a₀ : Fin r, ∃ P : MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ D,
      (∀ i, MvPolynomial.aeval (z a₀) (MvPolynomial.pderiv i P.1) = w a₀ i) ∧
      (∀ b, b ≠ a₀ → ∀ i, MvPolynomial.aeval (z b) (MvPolynomial.pderiv i P.1) = 0) := by
    intro a₀
    let S : Finset (Fin r) := Finset.univ.erase a₀
    have hcardS : S.card = r - 1 := by
      simp [S]
    have hchoose (b : { b : Fin r // b ∈ S }) :
        ∃ L : MvPolynomial (Fin (N + 1)) ℂ, L.IsHomogeneous 1 ∧
          MvPolynomial.aeval (z a₀) L = 1 ∧ MvPolynomial.aeval (z b.1) L = 0 :=
      exists_linearForm_one_zero (hz b.1) (hnc a₀ b.1 (Finset.ne_of_mem_erase b.2).symm)
    let L (b : Fin r) : MvPolynomial (Fin (N + 1)) ℂ :=
      if hb : b ∈ S then Classical.choose (hchoose ⟨b, hb⟩) else 1
    have hL_hom (b : Fin r) (hb : b ∈ S) : (L b).IsHomogeneous 1 := by
      rw [show L b = Classical.choose (hchoose ⟨b, hb⟩) from dite_eq_left_of_eq_true (eq_true hb)]
      exact (Classical.choose_spec (hchoose ⟨b, hb⟩)).1
    have hL_one (b : Fin r) (hb : b ∈ S) : MvPolynomial.aeval (z a₀) (L b) = 1 := by
      rw [show L b = Classical.choose (hchoose ⟨b, hb⟩) from dite_eq_left_of_eq_true (eq_true hb)]
      exact (Classical.choose_spec (hchoose ⟨b, hb⟩)).2.1
    have hL_zero (b : Fin r) (hb : b ∈ S) : MvPolynomial.aeval (z b) (L b) = 0 := by
      rw [show L b = Classical.choose (hchoose ⟨b, hb⟩) from dite_eq_left_of_eq_true (eq_true hb)]
      exact (Classical.choose_spec (hchoose ⟨b, hb⟩)).2.2
    let Q : MvPolynomial (Fin (N + 1)) ℂ := (∏ b ∈ S, L b) ^ 2
    have hQ_hom : Q.IsHomogeneous (2 * (r - 1)) := by
      have hprod : (∏ b ∈ S, L b).IsHomogeneous S.card := by
        simpa using MvPolynomial.IsHomogeneous.prod S L (fun _ ↦ 1) hL_hom
      simpa [Q, hcardS, mul_comm] using hprod.pow 2
    have hQ_one : MvPolynomial.aeval (z a₀) Q = 1 := by
      simp only [Q, map_pow, map_prod]
      rw [Finset.prod_eq_one hL_one, one_pow]
    have hQ_zero (b : Fin r) (hb : b ≠ a₀) : MvPolynomial.aeval (z b) Q = 0 := by
      have hbS : b ∈ S := Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩
      simp only [Q, map_pow, map_prod]
      rw [Finset.prod_eq_zero hbS (hL_zero b hbS), zero_pow (by decide)]
    have hQ_pderiv_zero (b : Fin r) (hb : b ≠ a₀) (i : Fin (N + 1)) :
        MvPolynomial.aeval (z b) (MvPolynomial.pderiv i Q) = 0 := by
      have hbS : b ∈ S := Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩
      have hp0 : MvPolynomial.aeval (z b) (∏ c ∈ S, L c) = 0 := by
        rw [map_prod]; exact Finset.prod_eq_zero hbS (hL_zero b hbS)
      simp only [Q, sq, Derivation.leibniz, map_add, map_mul, smul_eq_mul, hp0,
        zero_mul, add_zero]
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp (hz a₀)
    simp only [Pi.zero_apply] at hk₀
    let L₀ : MvPolynomial (Fin (N + 1)) ℂ := MvPolynomial.C (z a₀ k₀)⁻¹ * MvPolynomial.X k₀
    have hL₀_hom : L₀.IsHomogeneous 1 := by
      simpa only [zero_add] using
        (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X ℂ k₀)
    have hL₀_one : MvPolynomial.aeval (z a₀) L₀ = 1 := by
      simp only [L₀, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Algebra.algebraMap_self, RingHom.id_apply, inv_mul_cancel₀ hk₀]
    let m : ℕ := (D - 1) - 2 * (r - 1)
    have hm_add : 2 * (r - 1) + m = D - 1 := by omega
    let R : MvPolynomial (Fin (N + 1)) ℂ := Q * L₀ ^ m
    have hR_hom : R.IsHomogeneous (D - 1) := by
      rw [← hm_add]
      exact hQ_hom.mul (by simpa using hL₀_hom.pow m)
    have hR_one : MvPolynomial.aeval (z a₀) R = 1 := by
      simp only [R, map_mul, map_pow, hQ_one, hL₀_one, one_pow, mul_one]
    have hR_zero (b : Fin r) (hb : b ≠ a₀) : MvPolynomial.aeval (z b) R = 0 := by
      simp only [R, map_mul, hQ_zero b hb, zero_mul]
    have hR_pderiv_zero (b : Fin r) (hb : b ≠ a₀) (i : Fin (N + 1)) :
        MvPolynomial.aeval (z b) (MvPolynomial.pderiv i R) = 0 := by
      simp only [R, Derivation.leibniz, map_add, map_mul, smul_eq_mul, hQ_zero b hb,
        hQ_pderiv_zero b hb i, mul_zero, zero_mul, add_zero]
    let c₀ : ℂ := (∑ i : Fin (N + 1), z a₀ i * w a₀ i) / (D : ℂ)
    let β : Fin (N + 1) → ℂ := fun i ↦
      w a₀ i - c₀ * MvPolynomial.aeval (z a₀) (MvPolynomial.pderiv i R)
    let M : MvPolynomial (Fin (N + 1)) ℂ :=
      ∑ i : Fin (N + 1), MvPolynomial.C (β i) * MvPolynomial.X i
    have hM_hom : M.IsHomogeneous 1 :=
      MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ by
        simpa only [zero_add] using
          (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X ℂ i)
    have hEulerR :
        ∑ i : Fin (N + 1), z a₀ i * MvPolynomial.aeval (z a₀) (MvPolynomial.pderiv i R) =
          ((D - 1 : ℕ) : ℂ) := by
      have he := congrArg (MvPolynomial.aeval (z a₀)) hR_hom.sum_X_mul_pderiv
      simp only [map_sum, map_mul, MvPolynomial.aeval_X, nsmul_eq_mul, map_natCast, hR_one,
        mul_one] at he
      exact he
    have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hM_val : MvPolynomial.aeval (z a₀) M = c₀ := by
      simp only [M, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Algebra.algebraMap_self, RingHom.id_apply, β, sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin (N + 1), w a₀ i * z a₀ i = (D : ℂ) * c₀ := by
        simp only [c₀]
        rw [mul_div_cancel₀ _ hD0]
        refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have h2 : ∑ i : Fin (N + 1),
          c₀ * MvPolynomial.aeval (z a₀) (MvPolynomial.pderiv i R) * z a₀ i =
          c₀ * ((D - 1 : ℕ) : ℂ) := by
        rw [← hEulerR, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, h2, Nat.cast_sub hD1, Nat.cast_one]
      ring
    have hM_pderiv (i : Fin (N + 1)) (u : Fin (N + 1) → ℂ) :
        MvPolynomial.aeval u (MvPolynomial.pderiv i M) = β i := by
      simp [M, MvPolynomial.pderiv_X, Pi.single_apply]
    refine ⟨⟨M * R, (MvPolynomial.mem_homogeneousSubmodule D _).mpr ?_⟩, fun i ↦ ?_,
      fun b hb i ↦ ?_⟩
    · have := hM_hom.mul hR_hom
      rwa [show 1 + (D - 1) = D by omega] at this
    · simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, hM_val, hR_one, hM_pderiv, β]
      ring
    · simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, hR_zero b hb,
        hR_pderiv_zero b hb i, mul_zero, zero_mul, add_zero]
  choose P hP_self hP_other using hsingle
  refine ⟨∑ a : Fin r, P a, fun a i ↦ ?_⟩
  rw [Submodule.coe_sum, map_sum, map_sum, Finset.sum_eq_single a]
  · exact hP_self a i
  · intro b _ hba
    exact hP_other b a hba.symm i
  · intro ha; exact absurd (Finset.mem_univ a) ha

end GradientInterpolation

end AlgebraicGeometry

end

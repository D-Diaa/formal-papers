module

public import PaperLib.Analysis.MvPolynomial.FunkHecke
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Harmonic Polynomial Spaces on Euclidean Balls and Orthogonal Projections

Develops finite-dimensional harmonic polynomial subspaces on Euclidean balls
$B_R = \mathrm{ball}(0, R) \subset \mathbb{R}^d$ and their $L^2(B_R)$-orthogonal projections:

1. **Bounded-degree harmonic polynomials** (`MvPolynomial.harmonicPolyLeSubmodule`): direct sum
   of homogeneous harmonic subspaces of degree $\le M$, with exact 3D dimension $(M + 1)^2$
   (`MvPolynomial.finrank_harmonicPolyLeSubmodule_fin_three`).
2. **Ball $L^2$ embedding and orthogonal projection**: linear map
   `MvPolynomial.ballEvalToLp`, injectivity on open balls of positive radius, closed finite-
   dimensional image `MvPolynomial.harmonicBallSubmodule`, orthogonal projection
   `MvPolynomial.harmonicBallProj`, and unique harmonic-polynomial lift
   `MvPolynomial.harmonicBallProjPoly`.

## Main declarations

* `MvPolynomial.harmonicPolyLeSubmodule`, `MvPolynomial.finrank_harmonicPolyLeSubmodule`,
  `MvPolynomial.finrank_harmonicPolyLeSubmodule_fin_three`
* `MvPolynomial.memLp_eval_ball`, `MvPolynomial.ballEvalToLp`,
  `MvPolynomial.coeFn_ballEvalToLp`, `MvPolynomial.ballEvalToLp_injective`
* `MvPolynomial.harmonicBallSubmodule`, `MvPolynomial.finrank_harmonicBallSubmodule_fin_three`
* `MvPolynomial.harmonicBallProj`, `MvPolynomial.coe_harmonicBallProj_apply`,
  `MvPolynomial.harmonicBallProjPoly`, `MvPolynomial.harmonicBallProjPoly_mem`,
  `MvPolynomial.ballEvalToLp_harmonicBallProjPoly`,
  `MvPolynomial.harmonicBallProjPoly_eq_of_inner_eq_zero`

## References

* S. Axler, P. Bourdon, and W. Ramey, *Harmonic Function Theory*, 2nd ed., Springer GTM 137
  (2001), Chapter 5.
-/

@[expose] public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set Filter TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology DirectSum

namespace MvPolynomial

/-! ### Section 1: Harmonic polynomials of bounded degree -/

section BoundedDegreeHarmonic

variable (σ : Type*) [Fintype σ]

/-- Subspace of real multivariate polynomials obtained as sums of harmonic homogeneous
polynomials of degree at most `M`. -/
def harmonicPolyLeSubmodule (M : ℕ) : Submodule ℝ (MvPolynomial σ ℝ) :=
  ⨆ m ∈ Finset.range (M + 1), harmonicSubmodule σ ℝ m

/-- Definitional unfolding of `MvPolynomial.harmonicPolyLeSubmodule`. -/
theorem harmonicPolyLeSubmodule_def (M : ℕ) :
    harmonicPolyLeSubmodule σ M = ⨆ m ∈ Finset.range (M + 1), harmonicSubmodule σ ℝ m := rfl

variable {σ}

/-- Every harmonic homogeneous polynomial of degree `m ≤ M` belongs to
`harmonicPolyLeSubmodule σ M`. -/
theorem mem_harmonicPolyLeSubmodule_of_mem_harmonicSubmodule {m M : ℕ} (hm : m ≤ M)
    {p : MvPolynomial σ ℝ} (hp : p ∈ harmonicSubmodule σ ℝ m) :
    p ∈ harmonicPolyLeSubmodule σ M := by
  rw [harmonicPolyLeSubmodule_def]
  exact Submodule.mem_iSup_of_mem m
    (Submodule.mem_iSup_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hp)

/-- Every element of `harmonicPolyLeSubmodule σ M` is annihilated by the polynomial Laplacian. -/
theorem laplacian_eq_zero_of_mem_harmonicPolyLeSubmodule {M : ℕ} {p : MvPolynomial σ ℝ}
    (hp : p ∈ harmonicPolyLeSubmodule σ M) : laplacian p = 0 := by
  rw [harmonicPolyLeSubmodule_def] at hp
  exact (iSup₂_le (α := Submodule ℝ (MvPolynomial σ ℝ))
    (f := fun m _ ↦ harmonicSubmodule σ ℝ m)
    (a := LinearMap.ker (laplacian (σ := σ) (R := ℝ)))
    fun _ _ _ hq ↦ LinearMap.mem_ker.mpr (mem_harmonicSubmodule_iff.mp hq).2) hp

/-- `harmonicPolyLeSubmodule σ M` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalHarmonicPolyLeSubmodule (M : ℕ) :
    FiniteDimensional ℝ (harmonicPolyLeSubmodule σ M) := by
  rw [harmonicPolyLeSubmodule_def,
    show (⨆ m ∈ Finset.range (M + 1), harmonicSubmodule σ ℝ m) =
      ⨆ m : ↥(Finset.range (M + 1)), harmonicSubmodule σ ℝ m from iSup_subtype']
  exact Submodule.finiteDimensional_iSup _

omit [Fintype σ] in
private lemma homogeneousSubmodule_iSupIndep :
    iSupIndep (homogeneousSubmodule σ ℝ) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hvsum i hi
  apply MvPolynomial.ext
  intro d
  by_cases hd : d ∈ (v i).support
  · have hcoeff : (∑ j ∈ s, v j).coeff d = 0 := by
      have := congrArg (fun p : MvPolynomial σ ℝ ↦ p.coeff d) hvsum
      simpa using this
    rw [coeff_sum] at hcoeff
    have hkill : ∀ j ∈ s, j ≠ i → (v j).coeff d = 0 := by
      intro j hj hji
      by_contra hne
      exact hji ((hv j hj hne).symm.trans (hv i hi (mem_support_iff.mp hd)))
    rw [Finset.sum_eq_single i hkill (fun h ↦ absurd hi h)] at hcoeff
    simpa using hcoeff
  · simpa using Finsupp.notMem_support_iff.mp hd

private lemma harmonicSubmodule_iSupIndep :
    iSupIndep (harmonicSubmodule σ ℝ) :=
  homogeneousSubmodule_iSupIndep.mono fun m ↦ harmonicSubmodule_le_homogeneousSubmodule m

/-- Exact dimension of `harmonicPolyLeSubmodule σ M` as the sum of homogeneous harmonic
dimensions over degrees `0 ≤ m ≤ M`. -/
theorem finrank_harmonicPolyLeSubmodule (M : ℕ) :
    Module.finrank ℝ (harmonicPolyLeSubmodule σ M) =
      ∑ m ∈ Finset.range (M + 1), Module.finrank ℝ (harmonicSubmodule σ ℝ m) := by
  classical
  rw [harmonicPolyLeSubmodule_def]
  let A : ↥(Finset.range (M + 1)) → Submodule ℝ (MvPolynomial σ ℝ) :=
    fun m ↦ harmonicSubmodule σ ℝ m
  have hind : iSupIndep A := harmonicSubmodule_iSupIndep.comp Subtype.coe_injective
  have hinj : Function.Injective (DirectSum.coeLinearMap A) := by
    change Function.Injective (DFinsupp.lsum ℕ fun m ↦ (A m).subtype)
    exact hind.dfinsupp_lsum_injective
  have heq : (⨆ m ∈ Finset.range (M + 1), harmonicSubmodule σ ℝ m) = ⨆ m, A m := by
    simp only [iSup_subtype', A]
  let e : (⨁ m, A m) ≃ₗ[ℝ] ↥(⨆ m, A m) :=
    (LinearEquiv.ofInjective (DirectSum.coeLinearMap A) hinj).trans
      (LinearEquiv.ofEq _ _ DirectSum.range_coeLinearMap)
  rw [heq, ← e.finrank_eq, Module.finrank_directSum]
  simpa [A] using Finset.sum_coe_sort (Finset.range (M + 1))
    (fun m ↦ Module.finrank ℝ (harmonicSubmodule σ ℝ m))

/-- In three spatial dimensions (`σ = Fin 3`), the space of harmonic polynomials of degree at
most `M` has dimension `(M + 1) ^ 2`. -/
theorem finrank_harmonicPolyLeSubmodule_fin_three (M : ℕ) :
    Module.finrank ℝ (harmonicPolyLeSubmodule (Fin 3) M) = (M + 1) ^ 2 := by
  rw [finrank_harmonicPolyLeSubmodule]
  simp_rw [finrank_harmonicSubmodule_fin_three]
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end BoundedDegreeHarmonic

/-! ### Section 2: Ball $L^2$ embedding and orthogonal projection onto $\mathcal{H}_M(B_R)$ -/

section BallProjection

variable (σ : Type*)

private lemma continuous_eval_euclideanSpace (p : MvPolynomial σ ℝ) :
    Continuous fun x : EuclideanSpace ℝ σ ↦ eval (fun i ↦ x i) p := by
  have hpi : Continuous fun x : EuclideanSpace ℝ σ ↦ (fun i : σ ↦ x i) :=
    continuous_pi fun i ↦ (EuclideanSpace.proj i).continuous
  exact (MvPolynomial.continuous_eval (σ := σ) (X := ℝ) p).comp hpi

variable [Fintype σ]

/-- Every multivariate polynomial `p` evaluates to an element of `L²(ball 0 R)`. -/
theorem memLp_eval_ball (R : ℝ) (p : MvPolynomial σ ℝ) :
    MemLp (fun x : EuclideanSpace ℝ σ ↦ eval (fun i ↦ x i) p) 2
      ((volume : Measure (EuclideanSpace ℝ σ)).restrict (ball (0 : EuclideanSpace ℝ σ) R)) := by
  have hc : ContinuousOn (fun x : EuclideanSpace ℝ σ ↦ eval (fun i ↦ x i) p)
      (closedBall (0 : EuclideanSpace ℝ σ) R) :=
    (continuous_eval_euclideanSpace σ p).continuousOn
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ σ) R).exists_bound_of_continuousOn hc
  have hfin : IsFiniteMeasure
      ((volume : Measure (EuclideanSpace ℝ σ)).restrict (ball (0 : EuclideanSpace ℝ σ) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact MemLp.of_bound
    ((continuous_eval_euclideanSpace σ p).continuousOn.aestronglyMeasurable measurableSet_ball)
    (max C 0) <|
    (ae_restrict_mem measurableSet_ball).mono fun x hx ↦
      (hC x (ball_subset_closedBall hx)).trans (le_max_left _ _)

/-- Linear map embedding real multivariate polynomials into $L^2(B_R)$ by evaluation. -/
def ballEvalToLp (R : ℝ) :
    MvPolynomial σ ℝ →ₗ[ℝ]
      Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ σ)).restrict
        (ball (0 : EuclideanSpace ℝ σ) R)) where
  toFun p := (memLp_eval_ball σ R p).toLp _
  map_add' p q := by
    apply Lp.ext
    filter_upwards [(memLp_eval_ball σ R (p + q)).coeFn_toLp,
      Lp.coeFn_add ((memLp_eval_ball σ R p).toLp _) ((memLp_eval_ball σ R q).toLp _),
      (memLp_eval_ball σ R p).coeFn_toLp, (memLp_eval_ball σ R q).coeFn_toLp]
      with x h1 hadd hp hq
    rw [h1, hadd, Pi.add_apply, hp, hq, map_add]
  map_smul' c p := by
    apply Lp.ext
    filter_upwards [(memLp_eval_ball σ R (c • p)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_eval_ball σ R p).toLp _),
      (memLp_eval_ball σ R p).coeFn_toLp] with x h1 hsmul hp
    rw [RingHom.id_apply, h1, hsmul, Pi.smul_apply, smul_eq_mul, hp, smul_eq_C_mul, map_mul,
      eval_C]

variable {σ}

/-- Almost everywhere on `ball 0 R`, `ballEvalToLp σ R p` agrees with pointwise evaluation
of `p`. -/
theorem coeFn_ballEvalToLp (R : ℝ) (p : MvPolynomial σ ℝ) :
    (ballEvalToLp σ R p : EuclideanSpace ℝ σ → ℝ) =ᵐ[
        volume.restrict (ball (0 : EuclideanSpace ℝ σ) R)]
      fun x ↦ eval (fun i ↦ x i) p :=
  (memLp_eval_ball σ R p).coeFn_toLp

/-- On any ball of positive radius `0 < R`, polynomial restriction to `L²(B_R)` is injective. -/
theorem ballEvalToLp_injective {R : ℝ} (hR : 0 < R) :
    Function.Injective (ballEvalToLp σ R) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hae : (fun x : EuclideanSpace ℝ σ ↦ eval (fun i ↦ x i) p) =ᵐ[
      volume.restrict (ball (0 : EuclideanSpace ℝ σ) R)] 0 := by
    filter_upwards [coeFn_ballEvalToLp R p, Lp.ext_iff.mp hp,
      Lp.coeFn_zero ℝ 2 (volume.restrict (ball (0 : EuclideanSpace ℝ σ) R))]
      with x h1 h2 h0
    simp only [h1, h0, Pi.zero_apply] at h2
    exact h2
  have hball : ∀ x ∈ ball (0 : EuclideanSpace ℝ σ) R, eval (fun i ↦ x i) p = 0 := by
    intro x hx
    by_contra hne
    have hcont : ContinuousAt (fun z : EuclideanSpace ℝ σ ↦ eval (fun i ↦ z i) p) x :=
      (continuous_eval_euclideanSpace σ p).continuousAt
    have hne_nhds : ∀ᶠ z in 𝓝 x, eval (fun i ↦ z i) p ≠ 0 :=
      hcont.eventually_ne hne
    obtain ⟨U, hUsub, hUopen, hUx⟩ :=
      _root_.mem_nhds_iff.mp (Filter.inter_mem hne_nhds (isOpen_ball.mem_nhds hx))
    have hvol_pos : 0 < (volume : Measure (EuclideanSpace ℝ σ)) (U ∩ ball 0 R) :=
      (hUopen.inter isOpen_ball).measure_pos volume ⟨x, hUx, hx⟩
    have hnull : (volume.restrict (ball (0 : EuclideanSpace ℝ σ) R)) (U ∩ ball 0 R) = 0 := by
      refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.mp hae)
      exact (hUsub hz.1).1
    rw [Measure.restrict_apply (hUopen.inter isOpen_ball).measurableSet, inter_assoc, inter_self]
      at hnull
    exact hvol_pos.ne' hnull
  have hall : ∀ y : σ → ℝ, eval y p = 0 := by
    intro y
    let yE : EuclideanSpace ℝ σ := WithLp.toLp 2 y
    let Q : Polynomial ℝ := aeval (fun i ↦ Polynomial.C (y i) * Polynomial.X) p
    have hQeval_gen (q : MvPolynomial σ ℝ) (t : ℝ) :
        (aeval (fun i ↦ Polynomial.C (y i) * Polynomial.X) q).eval t =
          eval (fun i ↦ t * y i) q := by
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X q i hq =>
        simp only [map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, hq, eval_X]
        ring
    have hQeval (t : ℝ) : Q.eval t = eval (fun i ↦ t * y i) p := hQeval_gen p t
    have hsmall : ∀ t : ℝ, |t| * ‖yE‖ < R → Q.eval t = 0 := fun t ht ↦ by
      rw [hQeval]
      have hmem : t • yE ∈ ball (0 : EuclideanSpace ℝ σ) R := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
        exact ht
      simpa [yE, smul_eq_mul] using hball (t • yE) hmem
    have hQzero : Q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have hroots : Set.Ioo (-(R / (‖yE‖ + 1))) (R / (‖yE‖ + 1)) ⊆
          {t : ℝ | Q.IsRoot t} := by
        intro t ht
        rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
        refine hsmall t ?_
        have hlt : |t| < R / (‖yE‖ + 1) := abs_lt.mpr ht
        rcases eq_or_ne ‖yE‖ 0 with h0 | h0
        · simp [h0, hR]
        · have hypos : 0 < ‖yE‖ := norm_pos_iff.mpr (by simpa using h0)
          calc |t| * ‖yE‖
              < (R / (‖yE‖ + 1)) * ‖yE‖ := mul_lt_mul_of_pos_right hlt hypos
            _ ≤ (R / (‖yE‖ + 1)) * (‖yE‖ + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (div_pos hR (by positivity)).le
            _ = R := div_mul_cancel₀ _ (by positivity)
      have hinf : (Set.Ioo (-(R / (‖yE‖ + 1))) (R / (‖yE‖ + 1))).Infinite :=
        Set.Ioo_infinite (by
          have : 0 < R / (‖yE‖ + 1) := div_pos hR (by positivity)
          linarith)
      exact hinf.mono hroots
    simpa [one_mul, hQzero] using (hQeval 1).symm
  exact MvPolynomial.funext fun y ↦ by simp [hall y]

variable (σ)

/-- Finite-dimensional subspace $\mathcal{H}_M(B_R) \subset L^2(B_R)$ of harmonic polynomials
of degree at most `M`. -/
def harmonicBallSubmodule (R : ℝ) (M : ℕ) :
    Submodule ℝ
      (Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ σ)).restrict
        (ball (0 : EuclideanSpace ℝ σ) R))) :=
  (harmonicPolyLeSubmodule σ M).map (ballEvalToLp σ R)

/-- Definitional unfolding of `MvPolynomial.harmonicBallSubmodule`. -/
theorem harmonicBallSubmodule_def (R : ℝ) (M : ℕ) :
    harmonicBallSubmodule σ R M = (harmonicPolyLeSubmodule σ M).map (ballEvalToLp σ R) := rfl

variable {σ}

/-- Membership characterization for `MvPolynomial.harmonicBallSubmodule`. -/
theorem mem_harmonicBallSubmodule_iff {R : ℝ} {M : ℕ}
    {f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ σ)).restrict
      (ball (0 : EuclideanSpace ℝ σ) R))} :
    f ∈ harmonicBallSubmodule σ R M ↔
      ∃ p ∈ harmonicPolyLeSubmodule σ M, ballEvalToLp σ R p = f := Iff.rfl

/-- `harmonicBallSubmodule σ R M` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalHarmonicBallSubmodule (R : ℝ) (M : ℕ) :
    FiniteDimensional ℝ (harmonicBallSubmodule σ R M) := by
  rw [harmonicBallSubmodule_def]
  exact Module.Finite.map (harmonicPolyLeSubmodule σ M) (ballEvalToLp σ R)

/-- `harmonicBallSubmodule σ R M` is complete, hence admits orthogonal projection. -/
instance instCompleteSpaceHarmonicBallSubmodule (R : ℝ) (M : ℕ) :
    CompleteSpace (harmonicBallSubmodule σ R M) :=
  FiniteDimensional.completeSpace ℝ _

/-- Exact dimension of `harmonicBallSubmodule (Fin 3) R M` for any `R > 0`:
$\dim \mathcal{H}_M(B_R) = (M + 1)^2$. -/
theorem finrank_harmonicBallSubmodule_fin_three {R : ℝ} (hR : 0 < R) (M : ℕ) :
    Module.finrank ℝ (harmonicBallSubmodule (Fin 3) R M) = (M + 1) ^ 2 := by
  rw [harmonicBallSubmodule_def,
    ((harmonicPolyLeSubmodule (Fin 3) M).equivMapOfInjective (ballEvalToLp (Fin 3) R)
      (ballEvalToLp_injective hR)).symm.finrank_eq,
    finrank_harmonicPolyLeSubmodule_fin_three]

variable (σ)

/-- $L^2(B_R)$-orthogonal projection $\Pi_{\mathrm{harm},M}^R$ onto
`harmonicBallSubmodule σ R M`. -/
def harmonicBallProj (R : ℝ) (M : ℕ) :
    Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ σ)).restrict
        (ball (0 : EuclideanSpace ℝ σ) R)) →L[ℝ]
      harmonicBallSubmodule σ R M :=
  (harmonicBallSubmodule σ R M).orthogonalProjectionOnto

variable {σ}

/-- Definitional unfolding of `MvPolynomial.harmonicBallProj`. -/
theorem harmonicBallProj_def (R : ℝ) (M : ℕ) :
    harmonicBallProj σ R M = (harmonicBallSubmodule σ R M).orthogonalProjectionOnto := rfl

/-- Coercing `harmonicBallProj σ R M f` to `L²(B_R)` equals
`(harmonicBallSubmodule σ R M).starProjection f`. -/
@[simp]
theorem coe_harmonicBallProj_apply (R : ℝ) (M : ℕ)
    (f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ σ)).restrict
      (ball (0 : EuclideanSpace ℝ σ) R))) :
    (harmonicBallProj σ R M f : Lp ℝ 2 _) =
      (harmonicBallSubmodule σ R M).starProjection f := by
  rw [harmonicBallProj_def, Submodule.coe_orthogonalProjectionOnto_apply]

/-- Polynomial lift of the orthogonal projection `harmonicBallProj σ R M f`: when `0 < R`,
the unique harmonic polynomial of degree at most `M` whose restriction to `B_R` equals
`harmonicBallProj σ R M f`. -/
def harmonicBallProjPoly (R : ℝ) (M : ℕ)
    (f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ σ)).restrict
      (ball (0 : EuclideanSpace ℝ σ) R))) :
    MvPolynomial σ ℝ :=
  Classical.choose (mem_harmonicBallSubmodule_iff.mp (harmonicBallProj σ R M f).2)

/-- `harmonicBallProjPoly R M f` lies in `harmonicPolyLeSubmodule σ M`. -/
theorem harmonicBallProjPoly_mem {R : ℝ} (M : ℕ)
    (f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ σ)).restrict
      (ball (0 : EuclideanSpace ℝ σ) R))) :
    harmonicBallProjPoly R M f ∈ harmonicPolyLeSubmodule σ M :=
  (Classical.choose_spec (mem_harmonicBallSubmodule_iff.mp (harmonicBallProj σ R M f).2)).1

/-- Embedding `harmonicBallProjPoly R M f` into $L^2(B_R)$ yields `harmonicBallProj σ R M f`. -/
@[simp]
theorem ballEvalToLp_harmonicBallProjPoly (R : ℝ) (M : ℕ)
    (f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ σ)).restrict
      (ball (0 : EuclideanSpace ℝ σ) R))) :
    ballEvalToLp σ R (harmonicBallProjPoly R M f) =
      (harmonicBallProj σ R M f : Lp ℝ 2 _) :=
  (Classical.choose_spec (mem_harmonicBallSubmodule_iff.mp (harmonicBallProj σ R M f).2)).2

/-- On `0 < R`, `harmonicBallProjPoly R M f` is uniquely determined in
`harmonicPolyLeSubmodule σ M` by orthogonality
`⟪f - ballEvalToLp σ R q, ballEvalToLp σ R p⟫ = 0` for all `p ∈ harmonicPolyLeSubmodule σ M`. -/
theorem harmonicBallProjPoly_eq_of_inner_eq_zero {R : ℝ} (hR : 0 < R) {M : ℕ}
    {f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ σ)).restrict
      (ball (0 : EuclideanSpace ℝ σ) R))}
    {q : MvPolynomial σ ℝ} (hq : q ∈ harmonicPolyLeSubmodule σ M)
    (horth : ∀ p ∈ harmonicPolyLeSubmodule σ M,
      ⟪f - ballEvalToLp σ R q, ballEvalToLp σ R p⟫ = 0) :
    harmonicBallProjPoly R M f = q := by
  apply ballEvalToLp_injective hR
  rw [ballEvalToLp_harmonicBallProjPoly, coe_harmonicBallProj_apply]
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := harmonicBallSubmodule σ R M) (mem_harmonicBallSubmodule_iff.mpr ⟨q, hq, rfl⟩)
    fun w hw ↦ by
      rcases mem_harmonicBallSubmodule_iff.mp hw with ⟨p, hp, rfl⟩
      exact horth p hp

end BallProjection

end MvPolynomial

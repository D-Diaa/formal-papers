module
public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs
import PaperLib.Geometry.GeometricFlow.HypChartArea
import PaperLib.Geometry.GeometricFlow.HypFlowVariation
import PaperLib.Geometry.SpaceForm.Quermassintegral.BeltramiBoost
import PaperLib.Geometry.SpaceForm.Quermassintegral.ModelBalls
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Space-Form Quermassintegrals: Curvature Continuity, Integral Rigidity, and Totally Umbilic Domains

Foundational differential-geometric and geometric-measure-theoretic results (under standard Lean
axioms) for smooth bounded domains `K ⊂ ℍ^{n+1} ⊂ ℝ^{n+1, 1}`:

* Continuity of the normalized elementary symmetric curvature functions
  `p ↦ normElemSymm k (hypPrincipalCurvatures K p)` on `frontier K` via the characteristic
  polynomial of the local Weingarten matrix $G(y)^{-1} B(y)$.
* Boundary Hausdorff integral vanishing rigidity: a continuous nonnegative integrable function on
  `frontier K` with zero `μHE[n]`-integral vanishes pointwise everywhere on `frontier K`.
* Classification of compact connected smooth totally umbilic hypersurfaces in $\mathbb{H}^{n+1}$
  ($n \ge 2$): every smooth bounded domain `K ⊂ ℍ^{n+1}` with connected totally umbilic boundary
  is a hyperbolic geodesic ball (`IsHypGeodesicBall K`).

## Main results

* `PaperLib.SpaceForm.continuousOn_normElemSymm_hypPrincipalCurvatures`: continuity of
  `normElemSymm k ∘ hypPrincipalCurvatures K` on `frontier K`.
* `PaperLib.SpaceForm.eq_zero_of_setIntegral_frontier_eq_zero`: pointwise vanishing on `frontier K`
  of continuous nonnegative functions with zero boundary `μHE[n]`-integral.
* `PaperLib.SpaceForm.isHypGeodesicBall_of_totallyUmbilic`: compact connected smooth domains in
  $\mathbb{H}^{n+1}$ ($n \ge 2$) with totally umbilic boundary are hyperbolic geodesic balls.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 2nd ed., Springer, New York, 2006.
* B. Andrews, Y. Hu, and H. Li, *"Harmonic mean curvature flow and geometric inequalities"*,
  Adv. Math. **375** (2020), 107393, DOI `10.1016/j.aim.2020.107393`.
-/

public section
open PaperLib.Geometry.GeometricFlow
noncomputable section

open Filter Function MeasureTheory Metric Module Set SpaceForm TauCeti
open scoped ENNReal Matrix Polynomial RealInnerProductSpace Topology

namespace PaperLib.SpaceForm

/-! ### 1. Characteristic Polynomial Coefficients and Elementary Symmetric Curvatures -/

private lemma prod_X_sub_C_natDegree_le {n : ℕ} (s : Finset (Fin n)) (d : Fin n → ℝ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (d i))).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hdeg : (Polynomial.X - Polynomial.C (d a)).natDegree ≤ 1 := by simp
    exact (Polynomial.natDegree_mul_le).trans (by omega)

private lemma coeff_prod_X_sub_C {n : ℕ} (s : Finset (Fin n)) (d : Fin n → ℝ) :
    ∀ k ≤ s.card,
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (d i))).coeff (s.card - k) =
        (-1 : ℝ) ^ k * ∑ t ∈ s.powersetCard k, ∏ i ∈ t, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k hk; have hk0 : k = 0 := by simpa using hk
             subst hk0; simp
  | insert a s ha ih =>
    intro k hk
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    rw [Finset.card_insert_of_notMem ha] at hk
    set P : ℝ[X] := ∏ i ∈ s, (Polynomial.X - Polynomial.C (d i))
    have hPdeg : P.natDegree ≤ s.card := prod_X_sub_C_natDegree_le s d
    cases k with
    | zero =>
      simp only [Nat.sub_zero, pow_zero, Finset.powersetCard_zero, Finset.sum_singleton,
        Finset.prod_empty, mul_one]
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      have hgt : P.coeff (s.card + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h0 := ih 0 (Nat.zero_le _)
      simp only [Nat.sub_zero, pow_zero, one_mul, Finset.powersetCard_zero, Finset.sum_singleton,
        Finset.prod_empty] at h0
      rw [h0, hgt, mul_zero, sub_zero]
    | succ k' =>
      have hk'_le : k' ≤ s.card := by omega
      rw [show s.card + 1 - (k' + 1) = s.card - k' by omega,
        Finset.powersetCard_succ_insert ha, Finset.sum_union]
      · rw [Finset.sum_image (fun t₁ ht₁ t₂ ht₂ h ↦ by
          have := congrArg (Finset.erase · a) h
          rwa [Finset.erase_insert (fun hmem ↦ ha ((Finset.mem_powersetCard.mp ht₁).1 hmem)),
            Finset.erase_insert (fun hmem ↦ ha ((Finset.mem_powersetCard.mp ht₂).1 hmem))] at this)]
        have hsum_img : ∑ t ∈ s.powersetCard k', ∏ i ∈ insert a t, d i =
            d a * ∑ t ∈ s.powersetCard k', ∏ i ∈ t, d i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [Finset.prod_insert (fun hmem ↦ ha ((Finset.mem_powersetCard.mp ht).1 hmem))]
        rw [hsum_img, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        by_cases hlt : k' < s.card
        · have hsub : s.card - k' = (s.card - (k' + 1)) + 1 := by omega
          rw [hsub, Polynomial.coeff_X_mul, ← hsub, ih (k' + 1) (by omega), ih k' hk'_le]; ring
        · have heq : k' = s.card := by omega
          subst heq
          have hempty : s.powersetCard (s.card + 1) = ∅ :=
            Finset.powersetCard_eq_empty.mpr (by omega)
          rw [Nat.sub_self, Polynomial.coeff_X_mul_zero, hempty, Finset.sum_empty, zero_add]
          have hih := ih s.card le_rfl; rw [Nat.sub_self] at hih; rw [hih]; ring
      · rw [Finset.disjoint_left]; intro t ht1 ht2
        rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
        exact ha ((Finset.mem_powersetCard.mp ht1).1 (Finset.mem_insert_self a u))

private lemma elemSymmCurv_eigenvalues_eq_charpoly_coeff {n k : ℕ} (hk : k ≤ n)
    {T : Module.End ℝ (EuclideanSpace ℝ (Fin n))} (hT : T.IsSymmetric) :
    elemSymmCurv k (hT.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))) =
      (-1 : ℝ) ^ k * T.charpoly.coeff (n - k) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n :=
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)
  let e := hT.eigenvectorBasis hfin
  have hmat : LinearMap.toMatrix e.toBasis e.toBasis T =
      Matrix.diagonal (hT.eigenvalues hfin) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    change e.toBasis.repr (T (e j)) i = _
    rw [hT.apply_eigenvectorBasis hfin j, map_smul, Finsupp.smul_apply, smul_eq_mul,
      show (hT.eigenvectorBasis hfin) j = e.toBasis j from rfl,
      e.toBasis.repr_self, Finsupp.single_apply]
    by_cases h : i = j <;> simp [h, eq_comm]
  have hcp : T.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (hT.eigenvalues hfin i)) := by
    rw [← LinearMap.charpoly_toMatrix T e.toBasis, hmat, Matrix.charpoly_diagonal]
  rw [hcp]
  have hcoeff := coeff_prod_X_sub_C (Finset.univ : Finset (Fin n)) (hT.eigenvalues hfin) k
    (by simpa using hk)
  simp only [Finset.card_univ, Fintype.card_fin] at hcoeff
  rw [hcoeff, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
    elemSymmCurv_def]

private lemma continuousOn_sum_real {α ι : Type*} [TopologicalSpace α] {S : Set α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun y ↦ ∑ i ∈ s, f i y) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_prod_poly_coeff {α ι : Type*} [TopologicalSpace α] {S : Set α}
    (s : Finset ι) (p : ι → α → ℝ[X])
    (hp : ∀ i ∈ s, ∀ d : ℕ, ContinuousOn (fun y ↦ (p i y).coeff d) S) :
    ∀ d : ℕ, ContinuousOn (fun y ↦ (∏ i ∈ s, p i y).coeff d) S := by
  classical
  induction s using Finset.induction_on with
  | empty => intro d; simp only [Finset.prod_empty]; exact continuousOn_const
  | insert a s ha ih =>
    intro d
    have ih' := ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))
    have ha' := hp a (Finset.mem_insert_self a s)
    have hEq : (fun y ↦ (∏ i ∈ insert a s, p i y).coeff d) =
        fun y ↦ ∑ x ∈ Finset.antidiagonal d, (p a y).coeff x.1 * (∏ i ∈ s, p i y).coeff x.2 := by
      ext y; rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    rw [hEq]
    exact continuousOn_sum_real _ _ fun x _ ↦ (ha' x.1).mul (ih' x.2)

private lemma continuousOn_charpoly_coeff {n : ℕ} {α : Type*} [TopologicalSpace α] {S : Set α}
    (A : α → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, ContinuousOn (fun y ↦ A y i j) S) (d : ℕ) :
    ContinuousOn (fun y ↦ (A y).charpoly.coeff d) S := by
  have hEq : (fun y ↦ (A y).charpoly.coeff d) =
      fun y ↦ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
        (∏ i : Fin n, (Matrix.charmatrix (A y)) (σ i) i).coeff d := by
    ext y
    rw [Matrix.charpoly, Matrix.det_apply]
    change Polynomial.lcoeff ℝ d _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change (Equiv.Perm.sign σ • ∏ i : Fin n, (Matrix.charmatrix (A y)) (σ i) i).coeff d = _
    rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul]
  rw [hEq]
  refine continuousOn_sum_real _ _ fun σ _ ↦ continuousOn_const.mul ?_
  refine continuousOn_prod_poly_coeff Finset.univ
    (fun i y ↦ (Matrix.charmatrix (A y)) (σ i) i) (fun i _ m ↦ ?_) d
  have hent : (fun y ↦ (Matrix.charmatrix (A y)) (σ i) i |>.coeff m) =
      fun y ↦ (if σ i = i then (Polynomial.X : ℝ[X]).coeff m else 0) -
        (Polynomial.C (A y (σ i) i)).coeff m := by
    ext y
    simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      Polynomial.coeff_sub]
    split_ifs <;> simp
  rw [hent]
  refine continuousOn_const.sub ?_
  by_cases hm : m = 0
  · subst hm; simpa using hA (σ i) i
  · have hzero : (fun y ↦ (Polynomial.C (A y (σ i) i)).coeff m) = fun _ ↦ 0 := by
      ext y; exact Polynomial.coeff_C_of_ne_zero hm
    rw [hzero]; exact continuousOn_const

/-! ### 2. Curvature Continuity and Boundary Integral Rigidity on Smooth Hyperbolic Domains -/

private lemma lorentzForm_pos_of_orth_hyp' {n : ℕ} {x u : DeSitterAmbient n}
    (hx : x ∈ TauCeti.hyperboloid (EuclideanAmbient n))
    (horth : TauCeti.lorentzForm x u = 0) (hu : u ≠ 0) :
    0 < TauCeti.lorentzForm u u := by
  have hx0 : 0 < x.1 := (TauCeti.mem_hyperboloid.mp hx).1
  have hnorm : ‖x.2‖ ^ 2 - x.1 ^ 2 = -1 := by
    have h := (TauCeti.mem_hyperboloid.mp hx).2; rw [TauCeti.minkowskiNormSq_def] at h; linarith
  have hxu : ⟪x.2, u.2⟫ = x.1 * u.1 := by
    have h := horth; rw [TauCeti.lorentzForm_apply] at h; linarith
  have hcs : (x.1 * u.1) ^ 2 ≤ ‖x.2‖ ^ 2 * ‖u.2‖ ^ 2 := by
    rw [← hxu, ← mul_pow, ← sq_abs ⟪x.2, u.2⟫]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]
  by_cases hu2 : u.2 = 0
  · have hu1 : u.1 = 0 := by
      have : x.1 * u.1 = 0 := by rw [← hxu, hu2, inner_zero_right]
      exact (mul_eq_zero.mp this).resolve_left hx0.ne'
    exact absurd (Prod.ext hu1 hu2) hu
  · have hpos : 0 < ‖u.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu2)
    nlinarith [sq_nonneg x.1, sq_nonneg u.1]

private lemma lorentzForm_fderiv_self_zero' {n : ℕ} {r : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n} (hy : y ∈ Metric.ball 0 r)
    (hφd : ContDiffOn ℝ ⊤ φ (Metric.ball 0 r)) {c : ℝ}
    (hconst : ∀ z ∈ Metric.ball 0 r, TauCeti.lorentzForm (φ z) (φ z) = c)
    (v : EuclideanSpace ℝ (Fin n)) : TauCeti.lorentzForm (φ y) (fderiv ℝ φ y v) = 0 := by
  have hφ_at : DifferentiableAt ℝ φ y :=
    (hφd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  have hfst : HasFDerivAt (fun z ↦ (φ z).1)
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanAmbient n)).comp (fderiv ℝ φ y)) y :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanAmbient n)).hasFDerivAt.comp y hφ_at.hasFDerivAt
  have hsnd : HasFDerivAt (fun z ↦ (φ z).2)
      ((ContinuousLinearMap.snd ℝ ℝ (EuclideanAmbient n)).comp (fderiv ℝ φ y)) y :=
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanAmbient n)).hasFDerivAt.comp y hφ_at.hasFDerivAt
  have hpair : HasFDerivAt (fun z ↦ TauCeti.lorentzForm (φ z) (φ z))
      ((TauCeti.lorentzForm (φ y)).comp (fderiv ℝ φ y) +
        (TauCeti.lorentzForm (φ y)).comp (fderiv ℝ φ y)) y := by
    have h1 := (hsnd.inner ℝ hsnd).sub (hfst.mul hfst)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦
      TauCeti.lorentzForm_apply _ _)).congr_fderiv ?_
    ext w; simp [TauCeti.lorentzForm_apply, real_inner_comm]; ring
  have hzero : HasFDerivAt (fun z ↦ TauCeti.lorentzForm (φ z) (φ z)) 0 y :=
    (hasFDerivAt_const (𝕜 := ℝ) c y).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) hconst)
  have hval := congrFun (congrArg DFunLike.coe (hpair.unique hzero)) v
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply] at hval; linarith

private lemma lorentzForm_symm' {n : ℕ} (u v : DeSitterAmbient n) :
    TauCeti.lorentzForm u v = TauCeti.lorentzForm v u := by
  simp [TauCeti.lorentzForm_apply, real_inner_comm, mul_comm]

private lemma lorentzForm_sum_smul {n : ℕ} (c d : Fin n → ℝ) (u v : Fin n → DeSitterAmbient n) :
    TauCeti.lorentzForm (∑ a, c a • u a) (∑ b, d b • v b) =
      ∑ a, ∑ b, c a * d b * TauCeti.lorentzForm (u a) (v b) := by
  rw [map_sum]
  refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans Finset.sum_comm
  rw [map_smul, map_sum, sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul]; ring

private lemma charpoly_lorentzWeingarten_shift {n : ℕ} {K : Set (HypAmbient n)}
    {r₀ δ₀ : ℝ} (hδ₀ : 0 < δ₀) {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    (hφd : ContDiffOn ℝ ⊤ φ (Metric.ball 0 r₀)) (hνd : ContDiffOn ℝ ⊤ ν (Metric.ball 0 r₀))
    (hunit : ∀ y ∈ Metric.ball 0 r₀, φ y ∈ TauCeti.hyperboloid (EuclideanAmbient n) ∧
      TauCeti.lorentzForm (ν y) (ν y) = 1 ∧ TauCeti.lorentzForm (φ y) (ν y) = 0 ∧
      ∀ v, TauCeti.lorentzForm (fderiv ℝ φ y v) (ν y) = 0)
    (hmem : ∀ y ∈ Metric.ball 0 r₀, ∀ s ∈ Ioo (-δ₀) δ₀, ∀ x : HypAmbient n,
      (x.toHyperboloid : DeSitterAmbient n) = Real.cosh s • φ y + Real.sinh s • ν y →
        (x ∈ K ↔ s ≤ 0))
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ Metric.ball 0 r₀)
    (hgram : lorentzGramDet (fderiv ℝ φ y₀) ≠ 0) :
    let q : HypAmbient n := hypOfMem (φ y₀) (hunit y₀ hy₀).1
    let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
      TauCeti.lorentzForm (fderiv ℝ φ y₀ (EuclideanSpace.single i 1))
        (fderiv ℝ φ y₀ (EuclideanSpace.single j 1))
    let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
      TauCeti.lorentzForm (fderiv ℝ ν y₀ (EuclideanSpace.single i 1))
        (fderiv ℝ φ y₀ (EuclideanSpace.single j 1))
    ∀ k ≤ n, elemSymmCurv k (hypPrincipalCurvatures K q) =
      (-1 : ℝ) ^ k * (G⁻¹ * B).charpoly.coeff (n - k) := by
  intro q G B k hk
  obtain ⟨M, hIso, hc_shift, _⟩ := isHypBoundaryChart_shift hδ₀ hφd hνd hunit hmem hy₀
    (injective_of_lorentzGramDet_ne_zero hgram)
  set φ' : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n := fun z ↦ φ (y₀ + M z)
  set ν' : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n := fun z ↦ ν (y₀ + M z)
  have hφ'_cd : ContDiffAt ℝ 2 φ' 0 := by
    have h1 : ContDiffAt ℝ ⊤ φ (y₀ + M 0) := by
      rw [map_zero, add_zero]; exact hφd.contDiffAt (Metric.isOpen_ball.mem_nhds hy₀)
    exact (h1.comp 0 (contDiffAt_const.add M.contDiff.contDiffAt)).of_le (by simp)
  have hSymm : (lorentzWeingarten φ' (ν' 0)).IsSymmetric :=
    isSymmetric_lorentzWeingarten hφ'_cd (ν' 0)
  rw [hypPrincipalCurvatures_eq_of_isHypBoundaryChart hc_shift hSymm,
    elemSymmCurv_eigenvalues_eq_charpoly_coeff hk hSymm]
  suffices hcp : (lorentzWeingarten φ' (ν' 0)).charpoly = (G⁻¹ * B).charpoly by rw [hcp]
  have hlin : HasFDerivAt (fun z ↦ y₀ + M z) (M : EuclideanSpace ℝ (Fin n) →L[ℝ] _) 0 := by
    have h := (hasFDerivAt_const y₀ (0 : EuclideanSpace ℝ (Fin n))).add M.hasFDerivAt
    rwa [zero_add] at h
  have hfd_φ' : fderiv ℝ φ' 0 = (fderiv ℝ φ y₀).comp (M : EuclideanSpace ℝ (Fin n) →L[ℝ] _) := by
    have h1 : HasFDerivAt φ (fderiv ℝ φ y₀) (y₀ + M 0) := by
      rw [map_zero, add_zero]
      exact ((hφd.contDiffAt (Metric.isOpen_ball.mem_nhds hy₀)).differentiableAt
        (by simp)).hasFDerivAt
    exact (h1.comp 0 hlin).fderiv
  have hfd_ν' : fderiv ℝ ν' 0 = (fderiv ℝ ν y₀).comp (M : EuclideanSpace ℝ (Fin n) →L[ℝ] _) := by
    have h1 : HasFDerivAt ν (fderiv ℝ ν y₀) (y₀ + M 0) := by
      rw [map_zero, add_zero]
      exact ((hνd.contDiffAt (Metric.isOpen_ball.mem_nhds hy₀)).differentiableAt
        (by simp)).hasFDerivAt
    exact (h1.comp 0 hlin).fderiv
  have hwein := fderiv_hypNormal_of_chart hc_shift
  let std := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let P : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix std std M.toLinearMap
  have hstd : ∀ a : Fin n, std a = EuclideanSpace.single a (1 : ℝ) := fun a ↦ by
    ext b; simp [std, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
  have hM_single : ∀ i : Fin n,
      M (EuclideanSpace.single i 1) = ∑ a : Fin n, P a i • EuclideanSpace.single a 1 := fun i ↦ by
    have h := (std.sum_repr (M (std i))).symm
    simp only [hstd] at h
    refine h.trans (Finset.sum_congr rfl fun a _ ↦ ?_)
    dsimp only [P]; rw [LinearMap.toMatrix_apply, hstd]; rfl
  have hG_id : Pᵀ * G * P = 1 := by
    ext i j
    have h1 := hIso (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    rw [EuclideanSpace.inner_single_left, PiLp.single_apply] at h1
    simp only [map_one, one_mul] at h1
    rw [Matrix.one_apply, Matrix.mul_apply]
    have hsum : TauCeti.lorentzForm (fderiv ℝ φ y₀ (M (EuclideanSpace.single i 1)))
        (fderiv ℝ φ y₀ (M (EuclideanSpace.single j 1))) =
        ∑ x : Fin n, (Pᵀ * G) i x * P x j := by
      have hL : ∀ k : Fin n, fderiv ℝ φ y₀ (M (EuclideanSpace.single k 1)) =
          ∑ a : Fin n, P a k • fderiv ℝ φ y₀ (EuclideanSpace.single a 1) := fun k ↦ by
        rw [hM_single k, map_sum]; refine Finset.sum_congr rfl fun a _ ↦ map_smul _ _ _
      rw [hL i, hL j, lorentzForm_sum_smul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Matrix.transpose_apply, G, Matrix.of_apply]; ring
    rw [← hsum, h1]
  have hG_inv : G⁻¹ = P * Pᵀ := by
    have hdetP : IsUnit P.det := by
      have h1 : (Pᵀ * G * P).det = 1 := by rw [hG_id, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h1
      exact isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at h1
    have hPtinv := Matrix.nonsing_inv_mul Pᵀ (by simpa [Matrix.det_transpose] using hdetP)
    exact Matrix.inv_eq_right_inv (by
      calc G * (P * Pᵀ) = (Pᵀ)⁻¹ * (Pᵀ * G * P) * Pᵀ := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (Pᵀ)⁻¹ Pᵀ, hPtinv, Matrix.one_mul]
        _ = (Pᵀ)⁻¹ * Pᵀ := by rw [hG_id, Matrix.mul_one]
        _ = 1 := hPtinv)
  have hT_mat : LinearMap.toMatrix std std (lorentzWeingarten φ' (ν' 0)) = Pᵀ * B * P := by
    ext i j
    have hlhs : LinearMap.toMatrix std std (lorentzWeingarten φ' (ν' 0)) i j =
        ⟪lorentzWeingarten φ' (ν' 0) (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫ := by
      rw [hSymm (EuclideanSpace.single i 1) (EuclideanSpace.single j 1), real_inner_comm,
        LinearMap.toMatrix_apply, hstd j, EuclideanSpace.inner_single_right]
      simp [std, EuclideanSpace.basisFun_repr]
    have h2 : ⟪lorentzWeingarten φ' (ν' 0) (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫ =
        TauCeti.lorentzForm (fderiv ℝ ν' 0 (EuclideanSpace.single i 1))
          (fderiv ℝ φ' 0 (EuclideanSpace.single j 1)) := by
      rw [hwein, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
      have h3 := hIso (lorentzWeingarten φ' (ν' 0) (EuclideanSpace.single i 1))
        (EuclideanSpace.single j 1)
      rw [hfd_φ']; exact h3.symm
    rw [hlhs, h2, hfd_ν', hfd_φ', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    change TauCeti.lorentzForm (fderiv ℝ ν y₀ (M (EuclideanSpace.single i 1)))
        (fderiv ℝ φ y₀ (M (EuclideanSpace.single j 1))) = _
    have hL1 : fderiv ℝ ν y₀ (M (EuclideanSpace.single i 1)) =
        ∑ a : Fin n, P a i • fderiv ℝ ν y₀ (EuclideanSpace.single a 1) := by
      rw [hM_single i, map_sum]; refine Finset.sum_congr rfl fun a _ ↦ map_smul _ _ _
    have hL2 : fderiv ℝ φ y₀ (M (EuclideanSpace.single j 1)) =
        ∑ a : Fin n, P a j • fderiv ℝ φ y₀ (EuclideanSpace.single a 1) := by
      rw [hM_single j, map_sum]; refine Finset.sum_congr rfl fun a _ ↦ map_smul _ _ _
    rw [hL1, hL2, lorentzForm_sum_smul, Finset.sum_comm, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Matrix.transpose_apply, B, Matrix.of_apply]; ring
  rw [← LinearMap.charpoly_toMatrix (lorentzWeingarten φ' (ν' 0)) std, hT_mat, hG_inv,
    Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]

/-- For every smooth bounded hyperbolic domain `K ⊂ ℍ^{n+1}` and `k ≤ n`, the normalized
elementary symmetric curvature `p ↦ normElemSymm k (hypPrincipalCurvatures K p)` is
continuous on `frontier K` (under standard Lean axioms). -/
theorem continuousOn_normElemSymm_hypPrincipalCurvatures {n k : ℕ} (hk : k ≤ n)
    {K : Set (HypAmbient n)} (hK : IsSmoothHypDomain K) :
    ContinuousOn (fun p ↦ normElemSymm k (hypPrincipalCurvatures K p)) (frontier K) := by
  intro p hp
  obtain ⟨φ, ν, hc⟩ := hK.2.2 p hp
  obtain ⟨r, δ, _, Ψ, hr, hδ, _, hφd, hνd, hIso, _, hmem, _, hΨ_cd, hΨ_p, _, hΨ_fr, hunit⟩ :=
    exists_hypChart_tubular_frontier hc
  have hcontH := HyperbolicSpace.continuous_coe_toHyperboloid (n + 1) (-1)
  let yx : HypAmbient n → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (Ψ (x.toHyperboloid : DeSitterAmbient n)).1.1
  have hyx_cont : ContinuousAt yx p := (continuousAt_fst.comp continuousAt_fst).comp
    (ContinuousAt.comp (g := Ψ) (f := fun x : HypAmbient n ↦ (x.toHyperboloid : DeSitterAmbient n))
      hΨ_cd.continuousAt hcontH.continuousAt)
  have hyx_p : yx p = 0 := by simp [yx, hΨ_p]
  have hfd_φ_cont : ContinuousOn (fderiv ℝ φ) (Metric.ball 0 r) :=
    (hφd.fderiv_of_isOpen Metric.isOpen_ball (by simp : (1 : WithTop ℕ∞) + 1 ≤ ⊤)).continuousOn
  have hfd_ν_cont : ContinuousOn (fderiv ℝ ν) (Metric.ball 0 r) :=
    (hνd.fderiv_of_isOpen Metric.isOpen_ball (by simp : (1 : WithTop ℕ∞) + 1 ≤ ⊤)).continuousOn
  have hgram_ev : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), lorentzGramDet (fderiv ℝ φ z) ≠ 0 :=
    ((continuous_lorentzGramDet n).continuousAt.comp
      (hfd_φ_cont.continuousAt (Metric.ball_mem_nhds 0 hr))).eventually
      (by dsimp only [Function.comp_apply]; rw [lorentzGramDet_of_orthonormal hIso]
          exact isOpen_ne.mem_nhds one_ne_zero)
  let G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun z ↦
    Matrix.of fun i j ↦ TauCeti.lorentzForm (fderiv ℝ φ z (EuclideanSpace.single i 1))
      (fderiv ℝ φ z (EuclideanSpace.single j 1))
  let B : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun z ↦
    Matrix.of fun i j ↦ TauCeti.lorentzForm (fderiv ℝ ν z (EuclideanSpace.single i 1))
      (fderiv ℝ φ z (EuclideanSpace.single j 1))
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    ((-1 : ℝ) ^ k * ((G z)⁻¹ * B z).charpoly.coeff (n - k)) / (Nat.choose n k : ℝ)
  have hloc : (fun x ↦ normElemSymm k (hypPrincipalCurvatures K x)) =ᶠ[𝓝[frontier K] p]
      fun x ↦ F (yx x) := by
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [hΨ_fr, hyx_cont.eventually (by rw [hyx_p]; exact hgram_ev),
      hyx_cont.eventually (by rw [hyx_p]; exact Metric.ball_mem_nhds 0 hr)] with
      x hx_fr hgram_x hyx_ball hx_mem
    obtain ⟨_, _, hxeq⟩ := hx_fr hx_mem
    have hx_ofMem : hypOfMem (φ (yx x)) (hunit (yx x) hyx_ball).1 = x :=
      hypAmbient_ext_toHyperboloid ((coe_toHyperboloid_hypOfMem _).trans hxeq.symm)
    rw [normElemSymm_def]
    conv_lhs => rw [← hx_ofMem]
    have hcp := charpoly_lorentzWeingarten_shift hδ hφd hνd hunit
      (fun y hy s hs z hz ↦ (hmem y hy s hs z hz).2) hyx_ball hgram_x k hk
    rw [hcp]
  have hG_cont : ∀ i j, ContinuousAt (fun z ↦ G z i j) 0 := fun i j ↦ by
    have h1 : ContinuousAt (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single i 1)) 0 :=
      (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1)).continuous.continuousAt.comp
        (hfd_φ_cont.continuousAt (Metric.ball_mem_nhds 0 hr))
    have h2 : ContinuousAt (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single j 1)) 0 :=
      (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single j 1)).continuous.continuousAt.comp
        (hfd_φ_cont.continuousAt (Metric.ball_mem_nhds 0 hr))
    have hEq : (fun z ↦ G z i j) = fun z ↦
        ⟪(fderiv ℝ φ z (EuclideanSpace.single i 1)).2,
          (fderiv ℝ φ z (EuclideanSpace.single j 1)).2⟫ -
        (fderiv ℝ φ z (EuclideanSpace.single i 1)).1 *
          (fderiv ℝ φ z (EuclideanSpace.single j 1)).1 :=
      funext fun z ↦ TauCeti.lorentzForm_apply _ _
    rw [hEq]
    exact (h1.snd.inner h2.snd).sub (h1.fst.mul h2.fst)
  have hB_cont : ∀ i j, ContinuousAt (fun z ↦ B z i j) 0 := fun i j ↦ by
    have h1 : ContinuousAt (fun z ↦ fderiv ℝ ν z (EuclideanSpace.single i 1)) 0 :=
      (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1)).continuous.continuousAt.comp
        (hfd_ν_cont.continuousAt (Metric.ball_mem_nhds 0 hr))
    have h2 : ContinuousAt (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single j 1)) 0 :=
      (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single j 1)).continuous.continuousAt.comp
        (hfd_φ_cont.continuousAt (Metric.ball_mem_nhds 0 hr))
    have hEq : (fun z ↦ B z i j) = fun z ↦
        ⟪(fderiv ℝ ν z (EuclideanSpace.single i 1)).2,
          (fderiv ℝ φ z (EuclideanSpace.single j 1)).2⟫ -
        (fderiv ℝ ν z (EuclideanSpace.single i 1)).1 *
          (fderiv ℝ φ z (EuclideanSpace.single j 1)).1 :=
      funext fun z ↦ TauCeti.lorentzForm_apply _ _
    rw [hEq]
    exact (h1.snd.inner h2.snd).sub (h1.fst.mul h2.fst)
  have hG_mat_cont : ContinuousAt G 0 :=
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ hG_cont i j
  have hG0_ne : (G 0).det ≠ 0 := by
    rw [show (G 0).det = lorentzGramDet (fderiv ℝ φ 0) by rw [lorentzGramDet_def],
      lorentzGramDet_of_orthonormal hIso]; exact one_ne_zero
  have hGinv_cont : ContinuousAt (fun z ↦ (G z)⁻¹) 0 := by
    have hEq : (fun z ↦ (G z)⁻¹) = fun z ↦ ((G z).det)⁻¹ • (G z).adjugate := by
      ext z; simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hEq]
    exact (((continuous_id.matrix_det.continuousAt.comp hG_mat_cont).inv₀ hG0_ne).smul
      (continuous_id.matrix_adjugate.continuousAt.comp hG_mat_cont))
  have hB_mat_cont : ContinuousAt B 0 :=
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ hB_cont i j
  have hW_cont : ContinuousAt (fun z ↦ (G z)⁻¹ * B z) 0 := hGinv_cont.mul hB_mat_cont
  have hF_cont : ContinuousAt F 0 := by
    have hcp_cont : ContinuousAt (fun z ↦ ((G z)⁻¹ * B z).charpoly.coeff (n - k)) 0 := by
      have h1 : ContinuousOn (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.charpoly.coeff (n - k)) univ :=
        continuousOn_charpoly_coeff id (fun i j ↦ (continuous_apply j |>.comp
          (continuous_apply i)).continuousOn) (n - k)
      exact (h1.continuousAt Filter.univ_mem).comp hW_cont
    exact (continuousAt_const.mul hcp_cont).div_const _
  have hF_yx : ContinuousAt (fun x ↦ F (yx x)) p := by
    have hF_at : ContinuousAt F (yx p) := by rwa [hyx_p]
    exact hF_at.comp hyx_cont
  exact hF_yx.continuousWithinAt.congr_of_eventuallyEq hloc (hloc.self_of_nhdsWithin hp)

/-- **Boundary Hausdorff integral vanishing rigidity** (under standard Lean axioms): if
`K ⊂ ℍ^{n+1}` is a smooth bounded domain and `f : HypAmbient n → ℝ` is continuous on `frontier K`,
nonnegative on `frontier K`, integrable on `frontier K` with respect to `μHE[n]`, and satisfies
`∫ p in frontier K, f p ∂μHE[n] = 0`, then `f p = 0` for every `p ∈ frontier K`. -/
theorem eq_zero_of_setIntegral_frontier_eq_zero {n : ℕ} {K : Set (HypAmbient n)}
    (hK : IsSmoothHypDomain K) {f : HypAmbient n → ℝ} (hf_cont : ContinuousOn f (frontier K))
    (hf_nn : ∀ p ∈ frontier K, 0 ≤ f p) (hf_int : IntegrableOn f (frontier K) μHE[n])
    (hzero : ∫ p in frontier K, f p ∂(μHE[n] : Measure (HypAmbient n)) = 0) :
    ∀ p ∈ frontier K, f p = 0 := by
  classical
  have hae : f =ᵐ[μHE[n].restrict (frontier K)] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_frontier hf_nn) hf_int).mp hzero
  intro p₀ hp₀; by_contra hne
  have hpos : 0 < f p₀ := lt_of_le_of_ne (hf_nn p₀ hp₀) (Ne.symm hne)
  obtain ⟨φ, ν, hc⟩ := hK.2.2 p₀ hp₀
  obtain ⟨r, δ, _, _, hr, hδ, hφ0, hφd, _, hIso, huniq, hmem, hfr_mem, _, _, _, _, hunit⟩ :=
    exists_hypChart_tubular_frontier hc
  let φH : EuclideanSpace ℝ (Fin n) → HypAmbient n := fun y ↦
    if hy : y ∈ Metric.ball 0 r then hypOfMem (φ y) (hunit y hy).1 else p₀
  have hφH_eq : ∀ y ∈ Metric.ball 0 r, (φH y).toHyperboloid.1 = φ y := fun y hy ↦ by
    dsimp only [φH]; rw [dite_eq_left hy]; exact coe_toHyperboloid_hypOfMem (hunit y hy).1
  have hφH_fr : ∀ y ∈ Metric.ball 0 r, φH y ∈ frontier K := fun y hy ↦ by
    dsimp only [φH]; rw [dite_eq_left hy]; exact hfr_mem y hy (hunit y hy).1
  have hφH0 : φH 0 = p₀ :=
    hypAmbient_ext_toHyperboloid ((hφH_eq 0 (Metric.mem_ball_self hr)).trans hφ0)
  have hφ_inj : InjOn φ (Metric.ball 0 r) := by
    intro y₁ hy₁ y₂ hy₂ heq
    have hmem1 := hmem y₁ hy₁ 0 ⟨neg_lt_zero.mpr hδ, hδ⟩ (φH y₁)
      (by rw [Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul, add_zero]; exact hφH_eq y₁ hy₁)
    obtain ⟨q, _, hq_uniq⟩ := huniq (φH y₁) hmem1.1
    have h1 : (y₁, (0 : ℝ)) = q := hq_uniq (y₁, 0) ⟨⟨hy₁, neg_lt_zero.mpr hδ, hδ⟩,
      by rw [Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul, add_zero]; exact hφH_eq y₁ hy₁⟩
    have h2 : (y₂, (0 : ℝ)) = q := hq_uniq (y₂, 0) ⟨⟨hy₂, neg_lt_zero.mpr hδ, hδ⟩,
      by rw [Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul, add_zero, ← heq]
         exact hφH_eq y₁ hy₁⟩
    exact congrArg Prod.fst (h1.trans h2.symm)
  have hφH_cont : ContinuousOn φH (Metric.ball 0 r) := by
    have h1 : ContinuousOn (fun y ↦
        (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).symm (φ y).2) (Metric.ball 0 r) :=
      (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).symm.continuous.comp_continuousOn
        (continuous_snd.comp_continuousOn hφd.continuousOn)
    refine h1.congr fun y hy ↦ ?_
    rw [← (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).symm_apply_apply (φH y),
      HyperbolicSpace.homeomorphEuclidean_apply, hφH_eq y hy]
  have hgram_cont : ContinuousAt (fun y ↦ lorentzGramDet (fderiv ℝ φ y)) 0 :=
    (continuous_lorentzGramDet n).continuousAt.comp
      (((hφd.fderiv_of_isOpen Metric.isOpen_ball
        (by simp : (1 : WithTop ℕ∞) + 1 ≤ ⊤)).continuousOn).continuousAt
        (Metric.ball_mem_nhds 0 hr))
  have hcomp_cont : ContinuousAt (fun y ↦ f (φH y)) 0 :=
    (hf_cont.comp hφH_cont hφH_fr).continuousAt (Metric.ball_mem_nhds 0 hr)
  have hev : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      f p₀ / 2 < f (φH y) ∧ (1 / 2 : ℝ) < lorentzGramDet (fderiv ℝ φ y) :=
    (hcomp_cont.eventually (Ioi_mem_nhds (by dsimp only; rw [hφH0]; linarith))).and
      (hgram_cont.eventually (Ioi_mem_nhds (by
        dsimp only; rw [lorentzGramDet_of_orthonormal hIso]; norm_num)))
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.eventually_nhds_iff.mp hev
  let ρ : ℝ := min (r₂ / 2) (r / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos hr₂) (half_pos hr)
  have hρ_lt_r : ρ < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  have hρ_lt_r₂ : ρ < r₂ := (min_le_left _ _).trans_lt (half_lt_self hr₂)
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 ρ
  have hB_sub_r : B ⊆ Metric.ball 0 r := Metric.closedBall_subset_ball hρ_lt_r
  have hB_sub_r₂ : B ⊆ Metric.ball 0 r₂ := Metric.closedBall_subset_ball hρ_lt_r₂
  have hS_sub_fr : φH '' B ⊆ frontier K := by
    rintro _ ⟨y, hy, rfl⟩; exact hφH_fr y (hB_sub_r hy)
  have hS_compact : IsCompact (φH '' B) :=
    (isCompact_closedBall 0 ρ).image_of_continuousOn (hφH_cont.mono hB_sub_r)
  have hS_meas : MeasurableSet (φH '' B) := hS_compact.isClosed.measurableSet
  let g : HypAmbient n → ℝ≥0∞ := (φH '' B).indicator (fun _ ↦ ENNReal.ofReal (f p₀ / 2))
  have hg_meas : Measurable g := measurable_const.indicator hS_meas
  have hlint_zero : ∫⁻ p in φH '' B, g p ∂(μHE[n] : Measure (HypAmbient n)) = 0 := by
    have hle : ∫⁻ p in φH '' B, g p ∂(μHE[n] : Measure (HypAmbient n)) ≤
        ∫⁻ p in frontier K, ENNReal.ofReal (f p) ∂(μHE[n] : Measure (HypAmbient n)) := by
      refine (MeasureTheory.lintegral_mono_set hS_sub_fr).trans' ?_
      refine MeasureTheory.setLIntegral_mono_ae' hS_meas ?_
      filter_upwards with p hp
      rcases hp with ⟨y, hy, rfl⟩
      simp only [g, Set.indicator_of_mem (Set.mem_image_of_mem φH hy)]
      exact ENNReal.ofReal_le_ofReal (hr₂_sub (hB_sub_r₂ hy)).1.le
    have hfr_zero :
        ∫⁻ p in frontier K, ENNReal.ofReal (f p) ∂(μHE[n] : Measure (HypAmbient n)) = 0 :=
      (MeasureTheory.lintegral_eq_zero_iff'
        (hf_int.aestronglyMeasurable.aemeasurable).ennreal_ofReal).mpr
        (by filter_upwards [hae] with p hp; simp [hp])
    exact le_antisymm (hle.trans_eq hfr_zero) bot_le
  have harea := lintegral_image_hypChart hρ_pos hρ_lt_r hφd hφ_inj
    (fun y hy ↦ (hunit y hy).1) hφH_eq measurableSet_closedBall subset_rfl hg_meas
  rw [hlint_zero] at harea
  have hpos_rhs : (0 : ℝ≥0∞) <
      ∫⁻ y in B, g (φH y) * ENNReal.ofReal (Real.sqrt (lorentzGramDet (fderiv ℝ φ y))) ∂volume := by
    have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (f p₀ / 2) * ENNReal.ofReal (Real.sqrt (1 / 2)) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hpos)).ne'
        (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by norm_num))).ne'
    have hvol_pos : (0 : ℝ≥0∞) < volume B :=
      lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hρ_pos))
        (MeasureTheory.measure_mono Metric.ball_subset_closedBall)
    calc (0 : ℝ≥0∞) <
          (ENNReal.ofReal (f p₀ / 2) * ENNReal.ofReal (Real.sqrt (1 / 2))) * volume B :=
          ENNReal.mul_pos hc_pos.ne' hvol_pos.ne'
      _ = ∫⁻ _ in B, ENNReal.ofReal (f p₀ / 2) * ENNReal.ofReal (Real.sqrt (1 / 2)) ∂volume := by
          rw [MeasureTheory.setLIntegral_const]
      _ ≤ ∫⁻ y in B,
            g (φH y) * ENNReal.ofReal (Real.sqrt (lorentzGramDet (fderiv ℝ φ y))) ∂volume := by
          refine MeasureTheory.setLIntegral_mono' measurableSet_closedBall fun y hy ↦ ?_
          simp only [g, Set.indicator_of_mem (Set.mem_image_of_mem φH hy)]
          gcongr
          exact (hr₂_sub (hB_sub_r₂ hy)).2.le
  exact hpos_rhs.ne harea

/-! ### 3. Classification of Totally Umbilic Smooth Hyperbolic Domains -/

private lemma isScalar_of_eigenvalues_const {n : ℕ}
    {T : Module.End ℝ (EuclideanSpace ℝ (Fin n))} (hT : T.IsSymmetric)
    {c : ℝ} (hc : ∀ i : Fin n,
      hT.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i = c) :
    T = c • LinearMap.id := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n :=
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)
  let e := hT.eigenvectorBasis hfin
  refine e.toBasis.ext fun i ↦ ?_
  change T (e i) = c • e i
  rw [hT.apply_eigenvectorBasis hfin i, hc i]; rfl

private lemma totallyUmbilic_const_on_chart {n : ℕ} (hn : 2 ≤ n) {K : Set (HypAmbient n)}
    {p : HypAmbient n} {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    (hc : IsHypBoundaryChart K p φ ν)
    (humb : ∀ q ∈ frontier K, ∀ i j : Fin n,
      hypPrincipalCurvatures K q i = hypPrincipalCurvatures K q j) :
    ∃ U_fr : Set (HypAmbient n), IsOpen U_fr ∧ p ∈ U_fr ∧
      let lam₀ := hypPrincipalCurvatures K p ⟨0, by omega⟩
      ∀ q ∈ U_fr ∩ frontier K,
        hypPrincipalCurvatures K q ⟨0, by omega⟩ = lam₀ ∧
        hypUnitNormal K q - lam₀ • (q.toHyperboloid : DeSitterAmbient n) =
          hypUnitNormal K p - lam₀ • (p.toHyperboloid : DeSitterAmbient n) := by
  classical
  obtain ⟨r, δ, _, Ψ, hr, hδ, hφ0, hφd, hνd, hIso, _, hmem, hfr_mem,
      hΨ_cd, hΨ_p, _, hΨ_fr, hunit⟩ := exists_hypChart_tubular_frontier hc
  have hfd_φ_cont : ContinuousOn (fderiv ℝ φ) (Metric.ball 0 r) :=
    (hφd.fderiv_of_isOpen Metric.isOpen_ball (by simp : (1 : WithTop ℕ∞) + 1 ≤ ⊤)).continuousOn
  have hgram_ev : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), lorentzGramDet (fderiv ℝ φ z) ≠ 0 :=
    ((continuous_lorentzGramDet n).continuousAt.comp
      (hfd_φ_cont.continuousAt (Metric.ball_mem_nhds 0 hr))).eventually
      (by dsimp only [Function.comp_apply]; rw [lorentzGramDet_of_orthonormal hIso]
          exact isOpen_ne.mem_nhds one_ne_zero)
  obtain ⟨r₁, hr₁, hr₁_gram⟩ :=
    Metric.eventually_nhds_iff.mp (hgram_ev.and (Metric.ball_mem_nhds 0 hr))
  have hr₁_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ Metric.ball 0 r :=
    fun z hz ↦ (hr₁_gram hz).2
  let i₀ : Fin n := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  let lam : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    if hz : z ∈ Metric.ball 0 r then
      hypPrincipalCurvatures K (hypOfMem (φ z) (hunit z hz).1) i₀
    else 0
  have hfd_eq : ∀ z ∈ Metric.ball 0 r₁, fderiv ℝ ν z = lam z • fderiv ℝ φ z := by
    intro z hz
    have hzr : z ∈ Metric.ball 0 r := hr₁_sub hz
    have hdet : lorentzGramDet (fderiv ℝ φ z) ≠ 0 := (hr₁_gram hz).1
    obtain ⟨M, _, hc_shift, _⟩ := isHypBoundaryChart_shift hδ hφd hνd hunit
      (fun y hy s hs x hx ↦ (hmem y hy s hs x hx).2) hzr (injective_of_lorentzGramDet_ne_zero hdet)
    set φ' : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n := fun w ↦ φ (z + M w)
    set ν' : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n := fun w ↦ ν (z + M w)
    have hφ'_cd : ContDiffAt ℝ 2 φ' 0 := by
      have h1 : ContDiffAt ℝ ⊤ φ (z + M 0) := by
        rw [map_zero, add_zero]; exact hφd.contDiffAt (Metric.isOpen_ball.mem_nhds hzr)
      exact (h1.comp 0 (contDiffAt_const.add M.contDiff.contDiffAt)).of_le (by simp)
    have hSymm : (lorentzWeingarten φ' (ν' 0)).IsSymmetric :=
      isSymmetric_lorentzWeingarten hφ'_cd (ν' 0)
    have hq_fr : hypOfMem (φ z) (hunit z hzr).1 ∈ frontier K := hfr_mem z hzr (hunit z hzr).1
    have hscalar : lorentzWeingarten φ' (ν' 0) = lam z • LinearMap.id := by
      refine isScalar_of_eigenvalues_const hSymm fun i ↦ ?_
      rw [← congrFun (hypPrincipalCurvatures_eq_of_isHypBoundaryChart hc_shift hSymm) i]
      dsimp only [lam]; rw [dite_eq_left hzr]
      exact humb _ hq_fr i i₀
    have hwein := fderiv_hypNormal_of_chart hc_shift
    rw [hscalar] at hwein
    have hlin : HasFDerivAt (fun w ↦ z + M w) (M : EuclideanSpace ℝ (Fin n) →L[ℝ] _) 0 := by
      have h := (hasFDerivAt_const z (0 : EuclideanSpace ℝ (Fin n))).add M.hasFDerivAt
      rwa [zero_add] at h
    have hfd_φ' : fderiv ℝ φ' 0 = (fderiv ℝ φ z).comp (M : EuclideanSpace ℝ (Fin n) →L[ℝ] _) := by
      have h1 : HasFDerivAt φ (fderiv ℝ φ z) (z + M 0) := by
        rw [map_zero, add_zero]
        exact ((hφd.contDiffAt (Metric.isOpen_ball.mem_nhds hzr)).differentiableAt
          (by simp)).hasFDerivAt
      exact (h1.comp 0 hlin).fderiv
    have hfd_ν' : fderiv ℝ ν' 0 = (fderiv ℝ ν z).comp (M : EuclideanSpace ℝ (Fin n) →L[ℝ] _) := by
      have h1 : HasFDerivAt ν (fderiv ℝ ν z) (z + M 0) := by
        rw [map_zero, add_zero]
        exact ((hνd.contDiffAt (Metric.isOpen_ball.mem_nhds hzr)).differentiableAt
          (by simp)).hasFDerivAt
      exact (h1.comp 0 hlin).fderiv
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h3 := congrFun (congrArg DFunLike.coe hwein) (M.symm v)
    rw [hfd_ν', hfd_φ'] at h3
    simpa [LinearMap.toContinuousLinearMap] using h3
  have hden_pos : ∀ z ∈ Metric.ball 0 r₁,
      0 < TauCeti.lorentzForm (fderiv ℝ φ z e₀) (fderiv ℝ φ z e₀) := by
    intro z hz
    have hzr := hr₁_sub hz
    have hinj := injective_of_lorentzGramDet_ne_zero (hr₁_gram hz).1
    have hne : fderiv ℝ φ z e₀ ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i₀)
        (hinj (h0.trans (map_zero _).symm))
      simp [e₀] at h1
    have horth : TauCeti.lorentzForm (φ z) (fderiv ℝ φ z e₀) = 0 :=
      lorentzForm_fderiv_self_zero' hzr hφd (c := -1)
        (fun w hw ↦ by
          have h := (TauCeti.mem_hyperboloid.mp (hunit w hw).1).2
          rw [TauCeti.minkowskiNormSq_def] at h
          rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]; linarith) e₀
    exact lorentzForm_pos_of_orth_hyp' (hunit z hzr).1 horth hne
  have hlam_eq : ∀ z ∈ Metric.ball 0 r₁,
      lam z = TauCeti.lorentzForm (fderiv ℝ ν z e₀) (fderiv ℝ φ z e₀) /
        TauCeti.lorentzForm (fderiv ℝ φ z e₀) (fderiv ℝ φ z e₀) := fun z hz ↦ by
    rw [hfd_eq z hz, smul_apply, map_smul, smul_apply,
      smul_eq_mul, mul_div_cancel_right₀ _ (hden_pos z hz).ne']
  have hlam_cd : ContDiffOn ℝ 2 lam (Metric.ball 0 r₁) := by
    have hφ_cd : ContDiffOn ℝ ⊤ (fun z ↦ fderiv ℝ φ z e₀) (Metric.ball 0 r₁) :=
      (ContinuousLinearMap.apply ℝ _ e₀).contDiff.comp_contDiffOn
        ((hφd.mono hr₁_sub).fderiv_of_isOpen Metric.isOpen_ball
          (by simp : (1 : WithTop ℕ∞) + ⊤ ≤ ⊤))
    have hν_cd : ContDiffOn ℝ ⊤ (fun z ↦ fderiv ℝ ν z e₀) (Metric.ball 0 r₁) :=
      (ContinuousLinearMap.apply ℝ _ e₀).contDiff.comp_contDiffOn
        ((hνd.mono hr₁_sub).fderiv_of_isOpen Metric.isOpen_ball
          (by simp : (1 : WithTop ℕ∞) + ⊤ ≤ ⊤))
    have hnum : ContDiffOn ℝ ⊤ (fun z ↦
        TauCeti.lorentzForm (fderiv ℝ ν z e₀) (fderiv ℝ φ z e₀)) (Metric.ball 0 r₁) := by
      rw [show (fun z ↦ TauCeti.lorentzForm (fderiv ℝ ν z e₀) (fderiv ℝ φ z e₀)) =
          fun z ↦ ⟪(fderiv ℝ ν z e₀).2, (fderiv ℝ φ z e₀).2⟫ -
            (fderiv ℝ ν z e₀).1 * (fderiv ℝ φ z e₀).1 from
        funext fun z ↦ TauCeti.lorentzForm_apply _ _]
      exact (hν_cd.snd.inner ℝ hφ_cd.snd).sub (hν_cd.fst.mul hφ_cd.fst)
    have hden : ContDiffOn ℝ ⊤ (fun z ↦
        TauCeti.lorentzForm (fderiv ℝ φ z e₀) (fderiv ℝ φ z e₀)) (Metric.ball 0 r₁) := by
      rw [show (fun z ↦ TauCeti.lorentzForm (fderiv ℝ φ z e₀) (fderiv ℝ φ z e₀)) =
          fun z ↦ ⟪(fderiv ℝ φ z e₀).2, (fderiv ℝ φ z e₀).2⟫ -
            (fderiv ℝ φ z e₀).1 * (fderiv ℝ φ z e₀).1 from
        funext fun z ↦ TauCeti.lorentzForm_apply _ _]
      exact (hφ_cd.snd.inner ℝ hφ_cd.snd).sub (hφ_cd.fst.mul hφ_cd.fst)
    exact ((hnum.div hden fun z hz ↦ (hden_pos z hz).ne').of_le (by simp)).congr hlam_eq
  have hlam_deriv_zero : ∀ z ∈ Metric.ball 0 r₁, fderiv ℝ lam z = 0 := by
    intro z hz
    have hzr := hr₁_sub hz
    have hlam_at : DifferentiableAt ℝ lam z :=
      (hlam_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    have hφ2 : ContDiffAt ℝ 2 φ z :=
      (hφd.contDiffAt (Metric.isOpen_ball.mem_nhds hzr)).of_le (by simp)
    have hν2 : ContDiffAt ℝ 2 ν z :=
      (hνd.contDiffAt (Metric.isOpen_ball.mem_nhds hzr)).of_le (by simp)
    have hfd_φ_at : DifferentiableAt ℝ (fderiv ℝ φ) z :=
      ((hφd.contDiffAt (Metric.isOpen_ball.mem_nhds hzr)).fderiv_right
        (by simp : (1 : WithTop ℕ∞) + 1 ≤ ⊤)).differentiableAt (by simp)
    have hsymm : ∀ v w : EuclideanSpace ℝ (Fin n),
        fderiv ℝ lam z w • fderiv ℝ φ z v = fderiv ℝ lam z v • fderiv ℝ φ z w := by
      intro v w
      have hprod : HasFDerivAt (fun y ↦ lam y • fderiv ℝ φ y)
          (lam z • fderiv ℝ (fderiv ℝ φ) z +
            ContinuousLinearMap.smulRight (fderiv ℝ lam z) (fderiv ℝ φ z)) z :=
        hlam_at.hasFDerivAt.smul hfd_φ_at.hasFDerivAt
      have hν_eq : fderiv ℝ ν =ᶠ[𝓝 z] fun y ↦ lam y • fderiv ℝ φ y :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hfd_eq
      have h2ν : fderiv ℝ (fderiv ℝ ν) z =
          lam z • fderiv ℝ (fderiv ℝ φ) z +
            ContinuousLinearMap.smulRight (fderiv ℝ lam z) (fderiv ℝ φ z) :=
        (hprod.congr_of_eventuallyEq hν_eq).fderiv
      have hsym_ν := (hν2.isSymmSndFDerivAt (by simp)).eq w v
      have hsym_φ := (hφ2.isSymmSndFDerivAt (by simp)).eq w v
      rw [h2ν] at hsym_ν
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply] at hsym_ν
      rw [hsym_φ] at hsym_ν
      exact add_left_cancel hsym_ν
    ext w
    simp only [zero_apply]
    by_cases hw0 : w = 0
    · rw [hw0, map_zero]
    · have hinj := injective_of_lorentzGramDet_ne_zero (hr₁_gram hz).1
      have hne : ∃ v : EuclideanSpace ℝ (Fin n), ¬ ∃ c : ℝ, v = c • w := by
        by_contra hall; push Not at hall
        let i₁ : Fin n := ⟨1, by omega⟩
        rcases hall (EuclideanSpace.single i₀ 1) with ⟨c₀, hc₀⟩
        rcases hall (EuclideanSpace.single i₁ 1) with ⟨c₁, hc₁⟩
        have h01 : c₁ • EuclideanSpace.single i₀ (1 : ℝ) =
            c₀ • EuclideanSpace.single i₁ (1 : ℝ) := by
          rw [hc₀, hc₁, smul_smul, smul_smul, mul_comm]
        have hval1 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i₁) h01
        have hi01 : i₀ ≠ i₁ := fun h ↦ absurd (congrArg Fin.val h) (by dsimp [i₀, i₁]; omega)
        simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, ↓reduceIte,
          mul_one, hi01.symm, mul_zero] at hval1
        rw [← hval1, zero_smul] at hc₀
        have hbad := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i₀) hc₀
        simp at hbad
      rcases hne with ⟨v, hv⟩
      have hker : fderiv ℝ φ z (fderiv ℝ lam z w • v + (-(fderiv ℝ lam z v)) • w) = 0 := by
        rw [map_add, map_smul, map_smul, neg_smul, hsymm v w, add_neg_cancel]
      have hab : fderiv ℝ lam z w • v + (-(fderiv ℝ lam z v)) • w = 0 :=
        hinj (hker.trans (map_zero _).symm)
      by_contra ha
      refine hv ⟨-((fderiv ℝ lam z w)⁻¹ * (-(fderiv ℝ lam z v))), ?_⟩
      have h1 : fderiv ℝ lam z w • v = -((-(fderiv ℝ lam z v)) • w) :=
        eq_neg_of_add_eq_zero_left hab
      calc v = (fderiv ℝ lam z w)⁻¹ • (fderiv ℝ lam z w • v) := by rw [inv_smul_smul₀ ha]
        _ = (fderiv ℝ lam z w)⁻¹ • (-((-(fderiv ℝ lam z v)) • w)) := by rw [h1]
        _ = -((fderiv ℝ lam z w)⁻¹ * (-(fderiv ℝ lam z v))) • w := by
            rw [smul_neg, smul_smul, neg_smul]
  have hlam_const : ∀ z ∈ Metric.ball 0 r₁, lam z = lam 0 := fun z hz ↦
    Convex.is_const_of_fderivWithin_eq_zero (convex_ball 0 r₁)
      (fun y hy ↦ ((hlam_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt
        (by simp)).differentiableWithinAt)
      (fun y hy ↦ by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hy]; exact hlam_deriv_zero y hy)
      hz (Metric.mem_ball_self hr₁)
  have hc_const : ∀ z ∈ Metric.ball 0 r₁, ν z - lam 0 • φ z = ν 0 - lam 0 • φ 0 := fun z hz ↦
    Convex.is_const_of_fderivWithin_eq_zero (f := ν - lam 0 • φ) (convex_ball 0 r₁)
      (fun y hy ↦ (((hνd.contDiffAt (Metric.isOpen_ball.mem_nhds (hr₁_sub hy))).differentiableAt
        (by simp)).sub (((hφd.contDiffAt (Metric.isOpen_ball.mem_nhds
          (hr₁_sub hy))).differentiableAt (by simp)).const_smul (lam 0))).differentiableWithinAt)
      (fun y hy ↦ by
        have hyr := hr₁_sub hy
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hy]
        have hν_at := (hνd.contDiffAt (Metric.isOpen_ball.mem_nhds hyr)).differentiableAt (by simp)
        have hφ_at := (hφd.contDiffAt (Metric.isOpen_ball.mem_nhds hyr)).differentiableAt (by simp)
        have hfd := (hν_at.hasFDerivAt.sub (hφ_at.hasFDerivAt.const_smul (lam 0))).fderiv
        rw [hfd, hfd_eq y hy, hlam_const y hy, sub_self])
      hz (Metric.mem_ball_self hr₁)
  have hcontH := HyperbolicSpace.continuous_coe_toHyperboloid (n + 1) (-1)
  let yx : HypAmbient n → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (Ψ (x.toHyperboloid : DeSitterAmbient n)).1.1
  have hyx_cont : ContinuousAt yx p := (continuousAt_fst.comp continuousAt_fst).comp
    (ContinuousAt.comp (g := Ψ) (f := fun x : HypAmbient n ↦ (x.toHyperboloid : DeSitterAmbient n))
      hΨ_cd.continuousAt hcontH.continuousAt)
  have hyx_p : yx p = 0 := by simp [yx, hΨ_p]
  have hev_p : ∀ᶠ q in 𝓝 p, q ∈ frontier K →
      yx q ∈ Metric.ball 0 r₁ ∧ (q.toHyperboloid : DeSitterAmbient n) = φ (yx q) := by
    filter_upwards [hΨ_fr, hyx_cont.eventually (by rw [hyx_p]; exact Metric.ball_mem_nhds 0 hr₁)]
      with q hq_fr hq_ball hq_mem
    exact ⟨hq_ball, (hq_fr hq_mem).2.2⟩
  obtain ⟨U_fr, hU_sub, hU_open, hp_U⟩ := _root_.eventually_nhds_iff.mp hev_p
  refine ⟨U_fr, hU_open, hp_U, fun q ⟨hqU, hqfr⟩ ↦ ?_⟩
  obtain ⟨hyq_ball, hq_eq⟩ := hU_sub q hqU hqfr
  have hyq_r : yx q ∈ Metric.ball 0 r := hr₁_sub hyq_ball
  have hq_ofMem : hypOfMem (φ (yx q)) (hunit (yx q) hyq_r).1 = q :=
    hypAmbient_ext_toHyperboloid ((coe_toHyperboloid_hypOfMem _).trans hq_eq.symm)
  have hp_ofMem : hypOfMem (φ 0) (hunit 0 (Metric.mem_ball_self hr)).1 = p :=
    hypAmbient_ext_toHyperboloid ((coe_toHyperboloid_hypOfMem _).trans hφ0)
  have hlam0_eq : lam 0 = hypPrincipalCurvatures K p i₀ := by
    dsimp only [lam]; rw [dite_eq_left (Metric.mem_ball_self hr), hp_ofMem]
  have hlamq_eq : lam (yx q) = hypPrincipalCurvatures K q i₀ := by
    dsimp only [lam]; rw [dite_eq_left hyq_r, hq_ofMem]
  have hlam_q : hypPrincipalCurvatures K q i₀ = hypPrincipalCurvatures K p i₀ := by
    rw [← hlamq_eq, ← hlam0_eq, hlam_const (yx q) hyq_ball]
  obtain ⟨_, _, _, hnorm_q⟩ := isHypBoundaryChart_shift hδ hφd hνd hunit
    (fun y hy s hs x hx ↦ (hmem y hy s hs x hx).2) hyq_r
    (injective_of_lorentzGramDet_ne_zero (hr₁_gram hyq_ball).1)
  have hνq : hypUnitNormal K q = ν (yx q) := by conv_lhs => rw [← hq_ofMem]; exact hnorm_q
  have hνp : hypUnitNormal K p = ν 0 := hypUnitNormal_eq_of_isHypBoundaryChart hc
  refine ⟨hlam_q, ?_⟩
  rw [hνq, hνp, hq_eq, ← hφ0, ← hlam0_eq]
  exact hc_const (yx q) hyq_ball

private lemma exists_unit_orth_two {n : ℕ} (hn : 2 ≤ n) (a b : EuclideanAmbient n) :
    ∃ u : EuclideanAmbient n, ‖u‖ = 1 ∧ ⟪u, a⟫ = 0 ∧ ⟪u, b⟫ = 0 := by
  let S : Submodule ℝ (EuclideanAmbient n) := Submodule.span ℝ ({a, b} : Set (EuclideanAmbient n))
  have hfin_S : Module.finrank ℝ S ≤ 2 := by
    have h1 := finrank_span_le_card (R := ℝ) ({a, b} : Set (EuclideanAmbient n))
    have h2 : ({a, b} : Set (EuclideanAmbient n)).toFinset.card ≤ 2 := by
      simpa using Finset.card_insert_le a {b}
    exact h1.trans (by simpa using h2)
  have hfin_E : Module.finrank ℝ (EuclideanAmbient n) = n + 1 :=
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1)
  have hadd := Submodule.finrank_add_finrank_orthogonal S
  have hpos_orth : 0 < Module.finrank ℝ Sᗮ := by omega
  have hne : ∃ v : Sᗮ, v ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : Subsingleton Sᗮ := ⟨fun x y ↦ by rw [hall x, hall y]⟩
    have : Module.finrank ℝ Sᗮ = 0 := Module.finrank_zero_of_subsingleton
    omega
  rcases hne with ⟨⟨v, hv⟩, hvne⟩
  have hv0 : v ≠ 0 := fun h ↦ hvne (Subtype.ext h)
  refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  · rw [real_inner_smul_left, real_inner_comm]
    exact by rw [hv a (Submodule.subset_span (by simp)), mul_zero]
  · rw [real_inner_smul_left, real_inner_comm]
    exact by rw [hv b (Submodule.subset_span (by simp)), mul_zero]

private lemma exists_pt_in_interior_lorentzForm_ne {n : ℕ} (hn : 2 ≤ n)
    {K : Set (HypAmbient n)} {z : HypAmbient n} (hz : z ∈ interior K)
    {c : DeSitterAmbient n} (hc_ne : c ≠ 0) (lam₀ : ℝ) :
    ∃ z' ∈ interior K, TauCeti.lorentzForm c (z'.toHyperboloid : DeSitterAmbient n) ≠ lam₀ := by
  by_contra hall
  push Not at hall
  let H := HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)
  have hopen_euc : IsOpen (H.symm ⁻¹' interior K) := isOpen_interior.preimage H.symm.continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_euc (H z) (by simpa using hz)
  have hval : ∀ w ∈ Metric.ball (H z) ε,
      ⟪c.2, w⟫ - c.1 * Real.sqrt (1 + ‖w‖ ^ 2) = lam₀ := fun w hw ↦ by
    have h1 := hall (H.symm w) (hball hw)
    have hsymm := @HyperbolicSpace.coe_homeomorphEuclidean_symm_apply (n + 1) (-1) w
    rw [TauCeti.lorentzForm_apply, hsymm] at h1
    exact h1
  obtain ⟨u, hu_norm, hu_z, _⟩ := exists_unit_orth_two hn (H z) (H z)
  let v : EuclideanAmbient n := (ε / 2) • u
  have hv_norm : ‖v‖ = ε / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (half_pos hε).le, hu_norm, mul_one]
  have hv_pos : 0 < ‖v‖ := by rw [hv_norm]; exact half_pos hε
  have hp_mem : H z + v ∈ Metric.ball (H z) ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]; exact half_lt_self hε
  have hm_mem : H z - v ∈ Metric.ball (H z) ε := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hv_norm]
    exact half_lt_self hε
  have h0 := hval (H z) (Metric.mem_ball_self hε)
  have hp := hval (H z + v) hp_mem
  have hm := hval (H z - v) hm_mem
  have hv_orth : ⟪H z, v⟫ = 0 := by
    rw [real_inner_smul_right, real_inner_comm, hu_z, mul_zero]
  have hnp : ‖H z + v‖ ^ 2 = ‖H z‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, hv_orth]; ring
  have hnm : ‖H z - v‖ ^ 2 = ‖H z‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, hv_orth]; ring
  have hc1 : c.1 = 0 := by
    have hdiff : c.1 * (Real.sqrt (1 + (‖H z‖ ^ 2 + ‖v‖ ^ 2)) - Real.sqrt (1 + ‖H z‖ ^ 2)) = 0 := by
      rw [hnp] at hp; rw [hnm] at hm
      rw [inner_add_right] at hp; rw [inner_sub_right] at hm
      linarith
    have hlt : Real.sqrt (1 + ‖H z‖ ^ 2) < Real.sqrt (1 + (‖H z‖ ^ 2 + ‖v‖ ^ 2)) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_pos_of_pos hv_pos])
    exact (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hlt.ne')
  have hc2 : c.2 = 0 := by
    let t : ℝ := ε / (2 * (‖c.2‖ + 1))
    have ht_pos : 0 < t := by positivity
    have hmem : H z + t • c.2 ∈ Metric.ball (H z) ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      have h1 : ‖c.2‖ < ‖c.2‖ + 1 := lt_add_one _
      have h2 : t * ‖c.2‖ < t * (‖c.2‖ + 1) := mul_lt_mul_of_pos_left h1 ht_pos
      have h3 : t * (‖c.2‖ + 1) = ε / 2 := by
        dsimp only [t]; field_simp [(by positivity : ‖c.2‖ + 1 ≠ 0)]
      linarith [half_lt_self hε]
    have h1 := hval (H z + t • c.2) hmem
    rw [hc1, zero_mul, sub_zero, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at h1
    rw [hc1, zero_mul, sub_zero] at h0
    have hsq : ‖c.2‖ ^ 2 = 0 := by
      have : t * ‖c.2‖ ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left ht_pos.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact hc_ne (Prod.ext hc1 hc2)

private lemma not_compact_of_curve_avoids_frontier {n : ℕ} {K : Set (HypAmbient n)}
    (hK_comp : IsCompact K) {γ : ℝ → HypAmbient n} (hγ_cont : Continuous γ)
    (hγ0 : γ 0 ∈ K) (hγ_nfr : ∀ t ≥ 0, γ t ∉ frontier K)
    (hγ_unbdd : Tendsto (fun t ↦ ((γ t).toHyperboloid : DeSitterAmbient n).1) atTop atTop) :
    False := by
  have hK_bdd : ∃ M : ℝ, ∀ x ∈ K, ((x.toHyperboloid : DeSitterAmbient n).1) ≤ M := by
    have himg : IsCompact
        ((fun x : HypAmbient n ↦ (x.toHyperboloid : DeSitterAmbient n).1) '' K) :=
      hK_comp.image
        (continuous_fst.comp (HyperbolicSpace.continuous_coe_toHyperboloid (n + 1) (-1)))
    obtain ⟨M, hM⟩ := himg.isBounded.subset_closedBall 0
    refine ⟨M, fun x hx ↦ ?_⟩
    have h := Metric.mem_closedBall.mp (hM ⟨x, hx, rfl⟩)
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans h
  rcases hK_bdd with ⟨M, hM⟩
  obtain ⟨T, hT⟩ := (hγ_unbdd.eventually_gt_atTop M).exists_forall_of_atTop
  have hT_pos : 0 ≤ max T 0 := le_max_right T 0
  have hnot : γ (max T 0) ∉ K := fun hmem ↦
    not_lt.mpr (hM _ hmem) (hT (max T 0) (le_max_left T 0))
  have hconn : IsConnected (Icc (0 : ℝ) (max T 0)) := isConnected_Icc hT_pos
  have hsub : Icc (0 : ℝ) (max T 0) ⊆ (γ ⁻¹' interior K) ∪ (γ ⁻¹' (closure K)ᶜ) := by
    intro t ht
    by_cases hmem : γ t ∈ interior K
    · exact Or.inl hmem
    · right
      change γ t ∉ closure K
      intro hcl
      exact hγ_nfr t ht.1 ⟨hcl, hmem⟩
  have hdisj : Disjoint (γ ⁻¹' interior K) (γ ⁻¹' (closure K)ᶜ) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ ht2 (subset_closure (interior_subset ht1))
  have h1 : (Icc (0 : ℝ) (max T 0) ∩ γ ⁻¹' interior K).Nonempty := by
    refine ⟨0, ⟨le_rfl, hT_pos⟩, ?_⟩
    by_contra hni
    exact hγ_nfr 0 le_rfl ⟨subset_closure hγ0, hni⟩
  have h2 : (Icc (0 : ℝ) (max T 0) ∩ γ ⁻¹' (closure K)ᶜ).Nonempty :=
    ⟨max T 0, ⟨hT_pos, le_rfl⟩, by
      change γ (max T 0) ∉ closure K
      rwa [hK_comp.isClosed.closure_eq]⟩
  have hsub_left : Icc (0 : ℝ) (max T 0) ⊆ γ ⁻¹' interior K :=
    hconn.isPreconnected.subset_left_of_subset_union (isOpen_interior.preimage hγ_cont)
      (isClosed_closure.isOpen_compl.preimage hγ_cont) hdisj hsub h1
  rcases h2 with ⟨t, ht1, ht2⟩
  exact ht2 (subset_closure (interior_subset (hsub_left ht1)))

private lemma abs_gt_one_of_lorentz_const {n : ℕ} (hn : 2 ≤ n)
    {K : Set (HypAmbient n)} (hK_comp : IsCompact K) (hK_int : (interior K).Nonempty)
    (hfr_ne : (frontier K).Nonempty) {c : DeSitterAmbient n} {lam₀ : ℝ}
    (hc_norm : TauCeti.lorentzForm c c = 1 - lam₀ ^ 2)
    (hfr : ∀ p ∈ frontier K, TauCeti.lorentzForm c (p.toHyperboloid : DeSitterAmbient n) = lam₀) :
    1 < |lam₀| := by
  by_contra hle; push Not at hle
  suffices hmain : ∀ (c' : DeSitterAmbient n) (lam' : ℝ), 0 ≤ lam' → lam' ≤ 1 →
      TauCeti.lorentzForm c' c' = 1 - lam' ^ 2 →
      (∀ p ∈ frontier K, TauCeti.lorentzForm c' (p.toHyperboloid : DeSitterAmbient n) = lam') →
      False by
    rcases le_or_gt 0 lam₀ with hnn | hneg
    · exact hmain c lam₀ hnn (by rwa [abs_of_nonneg hnn] at hle) hc_norm hfr
    · exact hmain (-c) (-lam₀) (by linarith) (by rw [abs_of_neg hneg] at hle; linarith)
        (by simp only [map_neg, neg_apply, neg_neg, hc_norm]; ring)
        (fun p hp ↦ by simp only [map_neg, neg_apply, hfr p hp])
  intro c' lam' hlam_nn hlam_le hc'_norm hfr'
  have hc'_ne : c' ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc'_norm
    have h1 : lam' = 1 := by nlinarith
    rcases hfr_ne with ⟨p₀, hp₀⟩
    have := hfr' p₀ hp₀; rw [h0, map_zero, zero_apply] at this; linarith
  rcases hK_int with ⟨z₀, hz₀⟩
  obtain ⟨z, hz, hcz_ne⟩ := exists_pt_in_interior_lorentzForm_ne hn hz₀ hc'_ne lam'
  have hc'_sq : 0 ≤ ‖c'.2‖ ^ 2 - c'.1 ^ 2 := by
    have h := hc'_norm
    rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at h
    nlinarith
  have hc'2_ne : c'.2 ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_sub] at hc'_sq
    exact hc'_ne (Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c'.1])) h0)
  have horth_escape : (∀ t ≥ 0, Real.cosh t *
      TauCeti.lorentzForm c' (z.toHyperboloid : DeSitterAmbient n) ≠ lam') → False := by
    intro hne_all
    obtain ⟨u, hu_norm, hu_c, hu_z⟩ :=
      exists_unit_orth_two hn c'.2 (z.toHyperboloid : DeSitterAmbient n).2
    have hmem : ∀ t : ℝ, (Real.cosh t * (z.toHyperboloid : DeSitterAmbient n).1,
        Real.cosh t • (z.toHyperboloid : DeSitterAmbient n).2 + Real.sinh t • u) ∈
        TauCeti.hyperboloid (EuclideanAmbient n) := fun t ↦ by
      rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def]
      refine ⟨mul_pos (Real.cosh_pos t)
        (by rw [HyperbolicSpace.toHyperboloid_def]; exact z.val.time_pos), ?_⟩
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        hu_norm, mul_one, mul_pow, mul_pow, sq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm u _, hu_z, mul_zero,
        mul_zero, mul_zero, add_zero]
      nlinarith [hyp_time_sq z, Real.cosh_sq_sub_sinh_sq t]
    let γ : ℝ → HypAmbient n := fun t ↦ hypOfMem _ (hmem t)
    have hγ_cont : Continuous γ := by
      have hEq : γ = fun t : ℝ ↦ (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).symm
          (Real.cosh t • (z.toHyperboloid : DeSitterAmbient n).2 + Real.sinh t • u) :=
        funext fun t ↦ by
          rw [← (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).symm_apply_apply (γ t),
            HyperbolicSpace.homeomorphEuclidean_apply, coe_toHyperboloid_hypOfMem]
      rw [hEq]; fun_prop
    have hγ0 : γ 0 ∈ K := by
      have : γ 0 = z := hypAmbient_ext_toHyperboloid (by rw [coe_toHyperboloid_hypOfMem]; simp)
      rw [this]; exact interior_subset hz
    have hγ_nfr : ∀ t ≥ 0, γ t ∉ frontier K := fun t ht hmem_fr ↦ by
      have h1 := hfr' (γ t) hmem_fr
      have hu_c' : ⟪c'.2, u⟫ = 0 := (real_inner_comm _ _).trans hu_c
      rw [coe_toHyperboloid_hypOfMem, TauCeti.lorentzForm_apply, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, hu_c', mul_zero, add_zero] at h1
      exact hne_all t ht (by rw [TauCeti.lorentzForm_apply]; linarith)
    have hγ_unbdd : Tendsto (fun t ↦ ((γ t).toHyperboloid : DeSitterAmbient n).1) atTop atTop := by
      have hEq : (fun t ↦ ((γ t).toHyperboloid : DeSitterAmbient n).1) =
          fun t ↦ Real.cosh t * (z.toHyperboloid : DeSitterAmbient n).1 := by
        ext t; rw [coe_toHyperboloid_hypOfMem]
      rw [hEq]
      have hz1 : 0 < (z.toHyperboloid : DeSitterAmbient n).1 := by
        rw [HyperbolicSpace.toHyperboloid_def]; exact z.val.time_pos
      have hcosh_atTop : Tendsto Real.cosh atTop atTop :=
        Filter.tendsto_atTop_mono (fun t ↦ by rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)])
          (Real.tendsto_exp_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
      exact hcosh_atTop.atTop_mul_const hz1
    exact not_compact_of_curve_avoids_frontier hK_comp hγ_cont hγ0 hγ_nfr hγ_unbdd
  rcases lt_or_gt_of_ne hcz_ne with hlt | hgt
  · by_cases hlam0 : lam' = 0
    · exact horth_escape fun t _ ↦ by
        rw [hlam0] at hlt ⊢; exact (mul_neg_of_pos_of_neg (Real.cosh_pos t) hlt).ne
    · have hlam_pos : 0 < lam' := lt_of_le_of_ne hlam_nn (Ne.symm hlam0)
      let w : DeSitterAmbient n := (1, -(‖c'.2‖⁻¹ • c'.2))
      have hw_norm : ‖w.2‖ = 1 := by
        simp [w, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc'2_ne)]
      have hcw_le : TauCeti.lorentzForm c' w ≤ 0 := by
        rw [TauCeti.lorentzForm_apply]
        simp only [w, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, mul_one]
        have h1 : ‖c'.2‖⁻¹ * ‖c'.2‖ ^ 2 = ‖c'.2‖ := by
          rw [sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc'2_ne), one_mul]
        rw [h1]
        have hle_abs : |c'.1| ≤ ‖c'.2‖ := by
          have := sq_le_sq.mp (by linarith : c'.1 ^ 2 ≤ ‖c'.2‖ ^ 2)
          rwa [abs_of_nonneg (norm_nonneg _)] at this
        linarith [neg_abs_le c'.1]
      have hzw_neg : TauCeti.lorentzForm (z.toHyperboloid : DeSitterAmbient n) w < 0 := by
        rw [TauCeti.lorentzForm_apply]
        have hz1 : 0 < (z.toHyperboloid : DeSitterAmbient n).1 := by
          rw [HyperbolicSpace.toHyperboloid_def]; exact z.val.time_pos
        have hcs : ⟪(z.toHyperboloid : DeSitterAmbient n).2, w.2⟫ ≤
            ‖(z.toHyperboloid : DeSitterAmbient n).2‖ * ‖w.2‖ := real_inner_le_norm _ _
        rw [hw_norm, mul_one] at hcs
        have hlt_z : ‖(z.toHyperboloid : DeSitterAmbient n).2‖ <
            (z.toHyperboloid : DeSitterAmbient n).1 := by
          nlinarith [hyp_time_sq z, norm_nonneg (z.toHyperboloid : DeSitterAmbient n).2]
        simp only [w, mul_one]; linarith
      let D : ℝ → ℝ := fun t ↦ Real.sqrt (1 - 2 * max t 0 *
        TauCeti.lorentzForm (z.toHyperboloid : DeSitterAmbient n) w)
      have hD_ge_one : ∀ t : ℝ, 1 ≤ D t := fun t ↦ by
        simpa [D] using Real.sqrt_le_sqrt (by nlinarith [le_max_right t 0] :
          1 ≤ 1 - 2 * max t 0 * TauCeti.lorentzForm (z.toHyperboloid : DeSitterAmbient n) w)
      have hD_pos : ∀ t : ℝ, 0 < D t := fun t ↦ lt_of_lt_of_le zero_lt_one (hD_ge_one t)
      have hmem : ∀ t : ℝ, (D t)⁻¹ • ((z.toHyperboloid : DeSitterAmbient n) + max t 0 • w) ∈
          TauCeti.hyperboloid (EuclideanAmbient n) := fun t ↦ by
        rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def]
        have hz1 : 0 < (z.toHyperboloid : DeSitterAmbient n).1 := by
          rw [HyperbolicSpace.toHyperboloid_def]; exact z.val.time_pos
        refine ⟨mul_pos (inv_pos.mpr (hD_pos t)) (by simp [w]; linarith [le_max_right t 0]), ?_⟩
        have hnorm_a : TauCeti.lorentzForm ((z.toHyperboloid : DeSitterAmbient n) + max t 0 • w)
            ((z.toHyperboloid : DeSitterAmbient n) + max t 0 • w) = -(D t) ^ 2 := by
          have hz_sq : TauCeti.lorentzForm (z.toHyperboloid : DeSitterAmbient n)
              (z.toHyperboloid : DeSitterAmbient n) = -1 := by
            rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]; linarith [hyp_time_sq z]
          have hw_sq : TauCeti.lorentzForm w w = 0 := by
            rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq, hw_norm]; simp [w]
          simp only [map_add, map_smul, add_apply, smul_apply, hz_sq, hw_sq, lorentzForm_symm' w,
            smul_eq_mul]
          have hsq : (D t) ^ 2 = 1 - 2 * max t 0 *
              TauCeti.lorentzForm (z.toHyperboloid : DeSitterAmbient n) w :=
            Real.sq_sqrt (by nlinarith [le_max_right t 0])
          linarith
        have hsmul : TauCeti.lorentzForm
            ((D t)⁻¹ • ((z.toHyperboloid : DeSitterAmbient n) + max t 0 • w))
            ((D t)⁻¹ • ((z.toHyperboloid : DeSitterAmbient n) + max t 0 • w)) = -1 := by
          simp only [map_smul, smul_apply, hnorm_a, smul_eq_mul]
          field_simp [(hD_pos t).ne']
        rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at hsmul; linarith
      let γ : ℝ → HypAmbient n := fun t ↦ hypOfMem _ (hmem t)
      have hD_cont : Continuous D := by fun_prop
      have hγ_cont : Continuous γ := by
        have hEq : γ = fun t : ℝ ↦ (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).symm
            ((D t)⁻¹ • ((z.toHyperboloid : DeSitterAmbient n).2 + max t 0 • w.2)) :=
          funext fun t ↦ by
            rw [← (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).symm_apply_apply (γ t),
              HyperbolicSpace.homeomorphEuclidean_apply, coe_toHyperboloid_hypOfMem]; rfl
        rw [hEq]
        exact (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).symm.continuous.comp
          ((hD_cont.inv₀ fun t ↦ (hD_pos t).ne').smul (by fun_prop))
      have hγ0 : γ 0 ∈ K := by
        have : γ 0 = z := hypAmbient_ext_toHyperboloid (by
          rw [coe_toHyperboloid_hypOfMem]; simp [D])
        rw [this]; exact interior_subset hz
      have hγ_nfr : ∀ t ≥ 0, γ t ∉ frontier K := fun t ht hmem_fr ↦ by
        have h1 := hfr' (γ t) hmem_fr
        rw [coe_toHyperboloid_hypOfMem, map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul,
          max_eq_left ht] at h1
        have hlt_D : (D t)⁻¹ * (TauCeti.lorentzForm c' (z.toHyperboloid : DeSitterAmbient n) +
            t * TauCeti.lorentzForm c' w) < lam' := by
          rw [inv_mul_lt_iff₀ (hD_pos t)]; nlinarith [hD_ge_one t]
        linarith
      have hγ_unbdd :
          Tendsto (fun t ↦ ((γ t).toHyperboloid : DeSitterAmbient n).1) atTop atTop := by
        have hEq : (fun t ↦ ((γ t).toHyperboloid : DeSitterAmbient n).1) =
            fun t ↦ (D t)⁻¹ * ((z.toHyperboloid : DeSitterAmbient n).1 + max t 0) := by
          ext t; rw [coe_toHyperboloid_hypOfMem]; simp [w]; ring
        rw [hEq, Filter.tendsto_atTop_atTop]
        intro M
        let C : ℝ := 1 - 2 * TauCeti.lorentzForm (z.toHyperboloid : DeSitterAmbient n) w
        have hC_pos : 0 < C := by linarith
        refine ⟨max 1 (C * (max M 0 + 1) ^ 2), fun t ht ↦ ?_⟩
        have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
        have ht0 : 0 ≤ t := by linarith
        have hD_le : D t ≤ Real.sqrt (C * t) :=
          Real.sqrt_le_sqrt (by rw [max_eq_left ht0]; dsimp only [C]; nlinarith)
        have hz1 : 0 < (z.toHyperboloid : DeSitterAmbient n).1 := by
          rw [HyperbolicSpace.toHyperboloid_def]; exact z.val.time_pos
        have hnum : t ≤ (z.toHyperboloid : DeSitterAmbient n).1 + max t 0 := by
          rw [max_eq_left ht0]; linarith
        have hM_le : M ≤ t / Real.sqrt (C * t) := by
          have h1 : (max M 0 + 1) ^ 2 * (C * t) ≤ t ^ 2 := by
            have h2 : C * (max M 0 + 1) ^ 2 ≤ t := (le_max_right _ _).trans ht
            nlinarith
          have hsq : (max M 0 + 1) * Real.sqrt (C * t) ≤ t := by
            nlinarith [Real.sq_sqrt (by positivity : 0 ≤ C * t),
              Real.sqrt_nonneg (C * t), le_max_right M 0]
          rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
          nlinarith [le_max_left M 0, Real.sqrt_pos.mpr (by positivity : 0 < C * t)]
        calc M ≤ t / Real.sqrt (C * t) := hM_le
          _ ≤ ((z.toHyperboloid : DeSitterAmbient n).1 + max t 0) / D t :=
              div_le_div₀ (by linarith) hnum (hD_pos t) hD_le
          _ = (D t)⁻¹ * ((z.toHyperboloid : DeSitterAmbient n).1 + max t 0) := div_eq_inv_mul _ _
      exact not_compact_of_curve_avoids_frontier hK_comp hγ_cont hγ0 hγ_nfr hγ_unbdd
  · exact horth_escape fun t _ ↦ by nlinarith [Real.one_le_cosh t]

private lemma eq_closedBall_of_frontier_subset_sphere {n : ℕ} (hn : 1 ≤ n)
    {K : Set (HypAmbient n)} (hK_comp : IsCompact K) (hK_int : (interior K).Nonempty)
    {w₀ : HypAmbient n} {R : ℝ} (hR : 0 < R)
    (hfr_sub : frontier K ⊆ Metric.sphere w₀ R) :
    K = hypGeodesicBall w₀ R := by
  let iso : HypAmbient n ≃ᵢ HypAmbient n := beltramiBoostHyp (hypReflect w₀)
  let H := HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)
  let e : HypAmbient n ≃ₜ EuclideanAmbient n := iso.toHomeomorph.trans H
  have hiso_w₀ : iso w₀ = HyperbolicSpace.origin := hypAmbient_ext_toHyperboloid (by
    change (beltramiBoostHyp (hypReflect w₀) w₀).toHyperboloid.1 = _
    rw [coe_toHyperboloid_beltramiBoostHyp, ← beltramiBoost_origin_pt w₀,
      beltramiBoost_hypReflect_apply])
  have hdist_iff : ∀ x : HypAmbient n,
      Real.cosh (dist x w₀) = Real.sqrt (1 + ‖e x‖ ^ 2) := fun x ↦ by
    have h1 : dist x w₀ = dist (iso x) HyperbolicSpace.origin := by
      rw [← hiso_w₀]; exact (iso.dist_eq x w₀).symm
    rw [h1]
    have hc := HyperbolicSpace.cosh_sqrt_neg_mul_dist (by norm_num : (-1 : ℝ) < 0)
      (iso x) HyperbolicSpace.origin
    simp only [neg_neg, Real.sqrt_one, one_mul, HyperbolicSpace.coe_toHyperboloid_origin,
      TauCeti.lorentzForm_apply, inner_zero_right, mul_one, zero_sub, neg_neg] at hc
    have hsymm := @HyperbolicSpace.coe_homeomorphEuclidean_symm_apply (n + 1) (-1) (e x)
    have hsymm_eq : H.symm (e x) = iso x := H.symm_apply_apply (iso x)
    rw [hsymm_eq] at hsymm
    rw [hc, hsymm]
  have hsinh : 0 < Real.sinh R := Real.sinh_pos_iff.mpr hR
  have hcosh_eq : Real.cosh R = Real.sqrt (1 + Real.sinh R ^ 2) := by
    rw [show 1 + Real.sinh R ^ 2 = Real.cosh R ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq R],
      Real.sqrt_sq (Real.cosh_pos R).le]
  have hsm_cosh : StrictMonoOn Real.cosh (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) Real.continuous_cosh.continuousOn fun t ht ↦ by
      rw [interior_Ici] at ht; rw [Real.deriv_cosh]; exact Real.sinh_pos_iff.mpr ht
  have hlt_iff : ∀ x : HypAmbient n, dist x w₀ < R ↔ ‖e x‖ < Real.sinh R := fun x ↦ by
    rw [← hsm_cosh.lt_iff_lt dist_nonneg hR.le, hdist_iff x, hcosh_eq,
      Real.sqrt_lt_sqrt_iff (by positivity)]
    constructor <;> intro h <;> nlinarith [norm_nonneg (e x)]
  have hle_iff : ∀ x : HypAmbient n, dist x w₀ ≤ R ↔ ‖e x‖ ≤ Real.sinh R := fun x ↦ by
    rw [← hsm_cosh.le_iff_le dist_nonneg hR.le, hdist_iff x, hcosh_eq,
      Real.sqrt_le_sqrt_iff (by positivity)]
    constructor <;> intro h <;> nlinarith [norm_nonneg (e x)]
  have heq_iff : ∀ x : HypAmbient n, dist x w₀ = R ↔ ‖e x‖ = Real.sinh R := fun x ↦
    ⟨fun h ↦ le_antisymm ((hle_iff x).mp h.le) (by
      by_contra hlt; push Not at hlt; exact h.not_lt ((hlt_iff x).mpr hlt)),
     fun h ↦ le_antisymm ((hle_iff x).mpr h.le) (by
      by_contra hlt; push Not at hlt; exact h.not_lt ((hlt_iff x).mp hlt))⟩
  let S : Set (EuclideanAmbient n) := e '' K
  have hS_comp : IsCompact S := hK_comp.image e.continuous
  have hS_int : (interior S).Nonempty := by rw [← e.image_interior K]; exact hK_int.image e
  have hS_fr : frontier S ⊆ Metric.sphere (0 : EuclideanAmbient n) (Real.sinh R) := by
    intro y hy; rw [← e.image_frontier K] at hy; rcases hy with ⟨x, hx, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right, ← heq_iff x]; exact hfr_sub hx
  have hS_sub : S ⊆ Metric.closedBall 0 (Real.sinh R) := by
    have hrank : 1 < Module.rank ℝ (EuclideanAmbient n) := by
      have hfin : Module.finrank ℝ (EuclideanAmbient n) = n + 1 :=
        finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1)
      rw [← Module.finrank_eq_rank, hfin]; exact_mod_cast (by omega : 1 < n + 1)
    have hext_conn : IsConnected ((Metric.closedBall (0 : EuclideanAmbient n) (Real.sinh R))ᶜ) := by
      have himg : (fun p : ℝ × EuclideanAmbient n ↦ p.1 • p.2) ''
          (Ioi (Real.sinh R) ×ˢ Metric.sphere (0 : EuclideanAmbient n) 1) =
          (Metric.closedBall (0 : EuclideanAmbient n) (Real.sinh R))ᶜ := by
        ext y; constructor
        · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
          rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (hsinh.trans ht).le, mem_sphere_zero_iff_norm.mp hu, mul_one]
          exact not_le.mpr ht
        · intro hy
          rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
          have hy_pos : 0 < ‖y‖ := hsinh.trans hy
          refine ⟨(‖y‖, ‖y‖⁻¹ • y), ⟨hy, ?_⟩, smul_inv_smul₀ hy_pos.ne' y⟩
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
      rw [← himg]
      exact (isConnected_Ioi.prod (isConnected_sphere hrank 0 zero_le_one)).image _
        (continuous_fst.smul continuous_snd).continuousOn
    have hext_disj_fr : Disjoint ((Metric.closedBall (0 : EuclideanAmbient n) (Real.sinh R))ᶜ)
        (frontier S) := Set.disjoint_left.mpr fun y hy1 hy2 ↦
      hy1 (Metric.sphere_subset_closedBall (hS_fr hy2))
    have hsub_u : (Metric.closedBall (0 : EuclideanAmbient n) (Real.sinh R))ᶜ ⊆
        interior S ∪ (closure S)ᶜ := fun y hy ↦ by
      by_cases hi : y ∈ interior S
      · exact Or.inl hi
      · right; intro hcl; exact Set.disjoint_left.mp hext_disj_fr hy ⟨hcl, hi⟩
    have hmeet_compl : ((Metric.closedBall (0 : EuclideanAmbient n) (Real.sinh R))ᶜ ∩
        (closure S)ᶜ).Nonempty := by
      obtain ⟨M, hM⟩ := hS_comp.isBounded.subset_closedBall 0
      let y : EuclideanAmbient n := (max M (Real.sinh R) + 1) • EuclideanSpace.single 0 1
      have hy_norm : ‖y‖ = max M (Real.sinh R) + 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [le_max_right M (Real.sinh R)])]; simp
      refine ⟨y, ?_, ?_⟩
      · rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, hy_norm]
        linarith [le_max_right M (Real.sinh R)]
      · rw [Set.mem_compl_iff, hS_comp.isClosed.closure_eq]; intro hyS
        have := Metric.mem_closedBall.mp (hM hyS)
        rw [dist_zero_right, hy_norm] at this; linarith [le_max_left M (Real.sinh R)]
    have hext_sub_compl : (Metric.closedBall (0 : EuclideanAmbient n) (Real.sinh R))ᶜ ⊆
        (closure S)ᶜ :=
      hext_conn.isPreconnected.subset_right_of_subset_union isOpen_interior
        isClosed_closure.isOpen_compl
        (Set.disjoint_left.mpr fun y hy1 hy2 ↦ hy2 (subset_closure (interior_subset hy1)))
        hsub_u hmeet_compl
    intro y hyS; by_contra hy_not; exact hext_sub_compl hy_not (subset_closure hyS)
  have hball_sub : Metric.ball (0 : EuclideanAmbient n) (Real.sinh R) ⊆ S := by
    have hball_conn : IsConnected (Metric.ball (0 : EuclideanAmbient n) (Real.sinh R)) :=
      (convex_ball 0 (Real.sinh R)).isConnected (Metric.nonempty_ball.mpr hsinh)
    have hball_disj_fr : Disjoint (Metric.ball (0 : EuclideanAmbient n) (Real.sinh R))
        (frontier S) := Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
      have h1 := Metric.mem_ball.mp hy1; have h2 := Metric.mem_sphere.mp (hS_fr hy2); linarith
    have hsub_u : Metric.ball (0 : EuclideanAmbient n) (Real.sinh R) ⊆
        interior S ∪ (closure S)ᶜ := fun y hy ↦ by
      by_cases hi : y ∈ interior S
      · exact Or.inl hi
      · right; intro hcl; exact Set.disjoint_left.mp hball_disj_fr hy ⟨hcl, hi⟩
    have hmeet_int :
        (Metric.ball (0 : EuclideanAmbient n) (Real.sinh R) ∩ interior S).Nonempty := by
      rcases hS_int with ⟨y, hy⟩
      refine ⟨y, ?_, hy⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hle : ‖y‖ ≤ Real.sinh R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hS_sub (interior_subset hy)
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      obtain ⟨ε, hε, hball_y⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
      have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at heq; linarith
      let y' : EuclideanAmbient n := (1 + ε / (2 * ‖y‖)) • y
      have hy'_mem : y' ∈ Metric.ball y ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : y' - y = (ε / (2 * ‖y‖)) • y := by simp only [y', add_smul, one_smul]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hcalc : ε / (2 * ‖y‖) * ‖y‖ = ε / 2 := by
          field_simp [norm_ne_zero_iff.mpr hy_ne]
        linarith
      have hy'_sub := hS_sub (interior_subset (hball_y hy'_mem))
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by positivity)] at hy'_sub
      have hpos : 0 < ε / (2 * ‖y‖) * ‖y‖ := by positivity
      linarith
    exact (hball_conn.isPreconnected.subset_left_of_subset_union isOpen_interior
      isClosed_closure.isOpen_compl
      (Set.disjoint_left.mpr fun y hy1 hy2 ↦ hy2 (subset_closure (interior_subset hy1)))
      hsub_u hmeet_int).trans interior_subset
  have hS_eq : S = Metric.closedBall 0 (Real.sinh R) :=
    Set.Subset.antisymm hS_sub
      ((closure_ball (0 : EuclideanAmbient n) hsinh.ne').symm ▸
        closure_minimal hball_sub hS_comp.isClosed)
  ext x
  rw [hypGeodesicBall_def, Metric.mem_closedBall, hle_iff x]
  have hx_mem : x ∈ K ↔ e x ∈ S :=
    ⟨fun h ↦ ⟨x, h, rfl⟩, fun ⟨y, hy, heq⟩ ↦ by rwa [← e.injective heq]⟩
  rw [hx_mem, hS_eq, Metric.mem_closedBall, dist_zero_right]

/-- **Classification of totally umbilic smooth hyperbolic domains** (under standard Lean axioms):
for $n \ge 2$, every smooth bounded domain `K ⊂ ℍ^{n+1}` with connected totally umbilic boundary
($\kappa_i(p) = \kappa_j(p)$ for all $p \in \partial K$ and $i, j \in \mathrm{Fin}\, n$) is a
hyperbolic geodesic ball. -/
theorem isHypGeodesicBall_of_totallyUmbilic {n : ℕ} (hn : 2 ≤ n)
    {K : Set (HypAmbient n)} (hK : IsSmoothHypDomain K) (hconn : IsConnected (frontier K))
    (humb : ∀ p ∈ frontier K, ∀ i j : Fin n,
      hypPrincipalCurvatures K p i = hypPrincipalCurvatures K p j) :
    IsHypGeodesicBall K := by
  let i₀ : Fin n := ⟨0, by omega⟩
  rcases hconn.nonempty with ⟨p₀, hp₀⟩
  let lam₀ : ℝ := hypPrincipalCurvatures K p₀ i₀
  let c₀ : DeSitterAmbient n := hypUnitNormal K p₀ - lam₀ • (p₀.toHyperboloid : DeSitterAmbient n)
  let A : Set (HypAmbient n) := {q ∈ frontier K |
    hypPrincipalCurvatures K q i₀ = lam₀ ∧
    hypUnitNormal K q - lam₀ • (q.toHyperboloid : DeSitterAmbient n) = c₀}
  have hglobal : ∀ q ∈ frontier K, q ∈ A := by
    have hloc_all : ∀ p ∈ frontier K, ∃ U : Set (HypAmbient n), IsOpen U ∧ p ∈ U ∧
        ∀ q ∈ U ∩ frontier K,
          hypPrincipalCurvatures K q i₀ = hypPrincipalCurvatures K p i₀ ∧
          hypUnitNormal K q - hypPrincipalCurvatures K p i₀ •
              (q.toHyperboloid : DeSitterAmbient n) =
            hypUnitNormal K p - hypPrincipalCurvatures K p i₀ •
              (p.toHyperboloid : DeSitterAmbient n) :=
      fun p hp ↦ by
        obtain ⟨φ, ν, hc⟩ := hK.2.2 p hp
        exact totallyUmbilic_const_on_chart hn hc humb
    let B : Set (HypAmbient n) := frontier K \ A
    let U : Set (HypAmbient n) := ⋃ (p : HypAmbient n) (hp : p ∈ A), (hloc_all p hp.1).choose
    let V : Set (HypAmbient n) := ⋃ (p : HypAmbient n) (hp : p ∈ B), (hloc_all p hp.1).choose
    have hUo : IsOpen U :=
      isOpen_iUnion fun p ↦ isOpen_iUnion fun hp ↦ (hloc_all p hp.1).choose_spec.1
    have hVo : IsOpen V :=
      isOpen_iUnion fun p ↦ isOpen_iUnion fun hp ↦ (hloc_all p hp.1).choose_spec.1
    have hUA : U ∩ frontier K = A := by
      ext q; constructor
      · rintro ⟨hqU, hqfr⟩
        rcases Set.mem_iUnion.mp hqU with ⟨p, hqU'⟩
        rcases Set.mem_iUnion.mp hqU' with ⟨hpA, hqUp⟩
        have hloc := (hloc_all p hpA.1).choose_spec.2.2 q ⟨hqUp, hqfr⟩
        refine ⟨hqfr, hloc.1.trans hpA.2.1, ?_⟩
        rw [← hpA.2.1, hloc.2, hpA.2.1, hpA.2.2]
      · intro hqA
        exact ⟨Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hqA, (hloc_all q hqA.1).choose_spec.2.1⟩⟩,
          hqA.1⟩
    have hVB : V ∩ frontier K = B := by
      ext q; constructor
      · rintro ⟨hqV, hqfr⟩
        rcases Set.mem_iUnion.mp hqV with ⟨p, hqV'⟩
        rcases Set.mem_iUnion.mp hqV' with ⟨hpB, hqVp⟩
        have hloc := (hloc_all p hpB.1).choose_spec.2.2 q ⟨hqVp, hqfr⟩
        refine ⟨hqfr, fun hqA ↦ hpB.2 ⟨hpB.1, hloc.1.symm.trans hqA.2.1, ?_⟩⟩
        rw [← hqA.2.1, hloc.1, ← hloc.2, ← hloc.1, hqA.2.1, hqA.2.2]
      · intro hqB
        exact ⟨Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hqB, (hloc_all q hqB.1).choose_spec.2.1⟩⟩,
          hqB.1⟩
    have hsub : frontier K ⊆ U ∪ V := fun q hq ↦ by
      by_cases hqA : q ∈ A
      · exact Or.inl (((Set.ext_iff.mp hUA q).mpr hqA).1)
      · exact Or.inr (((Set.ext_iff.mp hVB q).mpr ⟨hq, hqA⟩).1)
    have hdisj : Disjoint (frontier K ∩ U) (frontier K ∩ V) :=
      Set.disjoint_left.mpr fun q ⟨hqfr, hqU⟩ ⟨_, hqV⟩ ↦
        ((Set.ext_iff.mp hVB q).mp ⟨hqV, hqfr⟩).2 ((Set.ext_iff.mp hUA q).mp ⟨hqU, hqfr⟩)
    have hA_ne : (frontier K ∩ U).Nonempty :=
      ⟨p₀, hp₀, ((Set.ext_iff.mp hUA p₀).mpr ⟨hp₀, rfl, rfl⟩).1⟩
    have hsub_U : frontier K ⊆ U := by
      by_contra hnot; rcases Set.not_subset.mp hnot with ⟨q, hqfr, hqnotU⟩
      rcases hconn.isPreconnected U V hUo hVo hsub hA_ne
        ⟨q, hqfr, (hsub hqfr).resolve_left hqnotU⟩ with ⟨x, hxfr, hxU, hxV⟩
      exact Set.disjoint_left.mp hdisj ⟨hxfr, hxU⟩ ⟨hxfr, hxV⟩
    intro q hq; exact (Set.ext_iff.mp hUA q).mp ⟨hsub_U hq, hq⟩
  have hν_orth : ∀ p ∈ frontier K,
      TauCeti.lorentzForm (hypUnitNormal K p) (p.toHyperboloid : DeSitterAmbient n) = 0 := by
    intro p hp; obtain ⟨φ, ν, hc⟩ := hK.2.2 p hp
    have ⟨r, hr, _, _, _, _, _, hφ0, _, _, hunit, _⟩ := hc
    rw [hypUnitNormal_eq_of_isHypBoundaryChart hc, ← hφ0, lorentzForm_symm']
    exact (hunit 0 (Metric.mem_ball_self hr)).2.2.1
  have hp_sq_all : ∀ p : HypAmbient n, TauCeti.lorentzForm (p.toHyperboloid : DeSitterAmbient n)
      (p.toHyperboloid : DeSitterAmbient n) = -1 := fun p ↦ by
    rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]; linarith [hyp_time_sq p]
  have hfr_eq : ∀ p ∈ frontier K,
      TauCeti.lorentzForm c₀ (p.toHyperboloid : DeSitterAmbient n) = lam₀ := fun p hp ↦ by
    rw [← (hglobal p hp).2.2]
    simp only [map_sub, map_smul, sub_apply, smul_apply, hν_orth p hp, hp_sq_all p, smul_eq_mul]
    ring
  have hc₀_norm : TauCeti.lorentzForm c₀ c₀ = 1 - lam₀ ^ 2 := by
    have hνp₀ := lorentzForm_hypUnitNormal_self K p₀ (hK.2.2 p₀ hp₀)
    have hνp₀_l := hν_orth p₀ hp₀
    have hνp₀_r := (lorentzForm_symm' (p₀.toHyperboloid : DeSitterAmbient n) _).trans hνp₀_l
    dsimp only [c₀]; simp only [map_sub, map_smul, sub_apply, smul_apply, hνp₀, hνp₀_l, hνp₀_r,
      hp_sq_all p₀, smul_eq_mul]; ring
  have hlam_gt : 1 < |lam₀| :=
    abs_gt_one_of_lorentz_const hn hK.1 hK.2.1 hconn.nonempty hc₀_norm hfr_eq
  let σ : ℝ := if 0 < lam₀ then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_mul : σ * lam₀ = |lam₀| := by
    dsimp only [σ]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [neg_one_mul, abs_of_nonpos (not_lt.mp h)]
  let s : ℝ := Real.sqrt (lam₀ ^ 2 - 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith [sq_abs lam₀])
  have hs_sq : s ^ 2 = lam₀ ^ 2 - 1 := Real.sq_sqrt (by nlinarith [sq_abs lam₀])
  let wVec : DeSitterAmbient n := (-(σ * s⁻¹)) • c₀
  have hwVec_sq : TauCeti.lorentzForm wVec wVec = -1 := by
    dsimp only [wVec]; simp only [map_smul, smul_apply, hc₀_norm, smul_eq_mul]
    have : -(σ * s⁻¹) * (-(σ * s⁻¹) * (1 - lam₀ ^ 2)) = (σ ^ 2) * (1 - lam₀ ^ 2) / s ^ 2 := by
      field_simp [hs_pos.ne']
    rw [this, hσ_sq, one_mul, hs_sq]
    have hne : lam₀ ^ 2 - 1 ≠ 0 := by nlinarith [sq_abs lam₀]
    field_simp [hne]; ring
  have hwVec_fr : ∀ p ∈ frontier K,
      TauCeti.lorentzForm wVec (p.toHyperboloid : DeSitterAmbient n) = -(|lam₀| / s) := by
    intro p hp; dsimp only [wVec]; simp only [map_smul, smul_apply, hfr_eq p hp, smul_eq_mul]
    rw [show -(σ * s⁻¹) * lam₀ = -(σ * lam₀ / s) by ring, hσ_mul]
  have hwVec_tpos : 0 < wVec.1 := by
    have hnorm : wVec.1 ^ 2 = 1 + ‖wVec.2‖ ^ 2 := by
      have h := hwVec_sq; rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at h; linarith
    have hp₀_tpos : 0 < (p₀.toHyperboloid : DeSitterAmbient n).1 := by
      rw [HyperbolicSpace.toHyperboloid_def]; exact p₀.val.time_pos
    have hcs := abs_real_inner_le_norm wVec.2 (p₀.toHyperboloid : DeSitterAmbient n).2
    have h1 : ‖wVec.2‖ < |wVec.1| := by
      nlinarith [sq_abs wVec.1, norm_nonneg wVec.2, abs_nonneg wVec.1]
    have h2 : ‖(p₀.toHyperboloid : DeSitterAmbient n).2‖ <
        (p₀.toHyperboloid : DeSitterAmbient n).1 := by
      nlinarith [hyp_time_sq p₀, norm_nonneg (p₀.toHyperboloid : DeSitterAmbient n).2]
    have hneg : ⟪wVec.2, (p₀.toHyperboloid : DeSitterAmbient n).2⟫ -
        wVec.1 * (p₀.toHyperboloid : DeSitterAmbient n).1 < 0 := by
      have := hwVec_fr p₀ hp₀; rw [TauCeti.lorentzForm_apply] at this
      have hpos : 0 < |lam₀| / s := div_pos (by linarith) hs_pos
      linarith
    by_contra hle0; push Not at hle0
    have habs : |wVec.1| = -wVec.1 := abs_of_nonpos hle0
    have hprod : ‖wVec.2‖ * ‖(p₀.toHyperboloid : DeSitterAmbient n).2‖ <
        (-wVec.1) * (p₀.toHyperboloid : DeSitterAmbient n).1 := by
      nlinarith [norm_nonneg wVec.2, norm_nonneg (p₀.toHyperboloid : DeSitterAmbient n).2]
    linarith [neg_le_of_abs_le hcs]
  have hwVec_mem : wVec ∈ TauCeti.hyperboloid (EuclideanAmbient n) := by
    rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def]
    refine ⟨hwVec_tpos, ?_⟩
    rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at hwVec_sq; linarith
  let w₀ : HypAmbient n := hypOfMem wVec hwVec_mem
  have hratio_gt : 1 < |lam₀| / s := by
    rw [one_lt_div hs_pos]; have hsq : s ^ 2 < |lam₀| ^ 2 := by rw [hs_sq, sq_abs]; linarith
    nlinarith [abs_nonneg lam₀]
  let R : ℝ := Real.arcosh (|lam₀| / s)
  have hR_pos : 0 < R := by
    have h1 : Real.cosh 0 < Real.cosh R := by
      rw [Real.cosh_zero, Real.cosh_arcosh hratio_gt.le]; exact hratio_gt
    by_contra hle0; push Not at hle0
    rw [le_antisymm hle0 (Real.arcosh_nonneg hratio_gt.le)] at h1; exact lt_irrefl _ h1
  have hsm : StrictMonoOn Real.cosh (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) Real.continuous_cosh.continuousOn fun t ht ↦ by
      rw [interior_Ici] at ht; rw [Real.deriv_cosh]; exact Real.sinh_pos_iff.mpr ht
  have hfr_sub : frontier K ⊆ Metric.sphere w₀ R := fun p hp ↦ by
    rw [Metric.mem_sphere]
    have hc := HyperbolicSpace.cosh_sqrt_neg_mul_dist (by norm_num : (-1 : ℝ) < 0) p w₀
    simp only [neg_neg, Real.sqrt_one, one_mul] at hc
    rw [lorentzForm_symm', coe_toHyperboloid_hypOfMem, hwVec_fr p hp, neg_neg] at hc
    exact hsm.injOn dist_nonneg hR_pos.le (hc.trans (Real.cosh_arcosh hratio_gt.le).symm)
  exact ⟨w₀, R, hR_pos,
    eq_closedBall_of_frontier_subset_sphere (by omega) hK.1 hK.2.1 hR_pos hfr_sub⟩

end PaperLib.SpaceForm

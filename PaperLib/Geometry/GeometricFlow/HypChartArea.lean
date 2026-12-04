module

public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs
public import PaperLib.Geometry.SpaceForm.Quermassintegral.ModelBalls
public import TauCeti.Analysis.InnerProductSpace.NormDet

import PaperLib.Geometry.SpaceForm.Quermassintegral.BeltramiBoost
import PaperLib.Geometry.SpaceForm.Quermassintegral.BoundaryChart
import PaperLib.Geometry.SpaceForm.Quermassintegral.VariationalAlgebra
import PaperLib.Geometry.SpaceForm.RadialArea.Hyperbolic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Hyperbolic Chart Area Formula, Minkowski Cofactor Normal, and Shifted Boundary Charts

Differential-geometric and geometric-measure-theoretic infrastructure (under standard Lean axioms)
for smooth hypersurfaces in hyperbolic space $\mathbb{H}^{n+1} \subset \mathbb{R}^{n+1, 1}$:
Minkowski cofactor normals, Lorentzian Gram determinants, Weingarten derivatives and shifted
orthonormal boundary charts, and Hausdorff area formulas on hyperbolic and unit-sphere charts.

## Main definitions

* `PaperLib.SpaceForm.lorentzWedgeNormal`: Minkowski cofactor normal in $\mathbb{R}^{n+1, 1}$.
* `PaperLib.SpaceForm.lorentzGramDet`: Lorentzian Gram determinant of a linear map.

## Main results

* `PaperLib.SpaceForm.contDiff_lorentzWedgeNormal`,
  `PaperLib.SpaceForm.lorentzForm_lorentzWedgeNormal_eq_zero`,
  `PaperLib.SpaceForm.lorentzForm_lorentzWedgeNormal_pos`.
* `PaperLib.SpaceForm.lorentzGramDet_def`, `PaperLib.SpaceForm.lorentzGramDet_comp`,
  `PaperLib.SpaceForm.lorentzGramDet_of_orthonormal`.
* `PaperLib.SpaceForm.fderiv_hypNormal_of_chart`,
  `PaperLib.SpaceForm.injective_fderiv_hypNormal_of_chart`,
  `PaperLib.SpaceForm.hypUnitNormal_eq_of_isHypBoundaryChart`,
  `PaperLib.SpaceForm.isHypBoundaryChart_shift`.
* `PaperLib.SpaceForm.lintegral_image_hypChart`, `PaperLib.SpaceForm.setIntegral_image_hypChart`,
  `PaperLib.SpaceForm.lintegral_image_sphereTarget`,
  `PaperLib.SpaceForm.setIntegral_image_sphereTarget`.

## References

* H. Federer, *Geometric Measure Theory*, Springer, Berlin, 1969, Ch. 3.
* C. Gerhardt, *Curvature Problems*, International Press, Somerville, MA, 2006, Ch. 10.
* Y. Hu and H. Li, *Geometric inequalities for static convex domains in hyperbolic space*,
  Trans. Amer. Math. Soc. **375** (2022), no. 8, 5587–5615.
-/

public section
open PaperLib.Geometry.Hyperbolic
noncomputable section

open Filter Function MeasureTheory Metric Module Set SpaceForm TauCeti
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace PaperLib.SpaceForm

/-! ### 1. Minkowski Cofactor Normal and Lorentzian Gram Determinant in $\mathbb{R}^{n+1, 1}$ -/

private def toMinkVec {n : ℕ} (v : DeSitterAmbient n) : Fin (n + 2) → ℝ :=
  Fin.cons v.1 (fun i ↦ v.2 i)

private def minkAugMatrix {n : ℕ} (row0 : Fin (n + 2) → ℝ)
    (w : Fin (n + 1) → DeSitterAmbient n) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.of (Fin.cons row0 (fun a ↦ toMinkVec (w a)))

/-- Minkowski cofactor normal of `w` in $\mathbb{R}^{n+1, 1}$ with
`TauCeti.lorentzForm (lorentzWedgeNormal w) v = det [v; w]`. -/
def lorentzWedgeNormal {n : ℕ} (w : Fin (n + 1) → DeSitterAmbient n) : DeSitterAmbient n :=
  (-(minkAugMatrix (Pi.single (0 : Fin (n + 2)) (1 : ℝ)) w).det,
    WithLp.toLp 2 fun i : Fin (n + 1) ↦ (minkAugMatrix (Pi.single i.succ (1 : ℝ)) w).det)

private lemma lorentzForm_lorentzWedgeNormal_eq_det {n : ℕ}
    (w : Fin (n + 1) → DeSitterAmbient n) (v : DeSitterAmbient n) :
    TauCeti.lorentzForm (lorentzWedgeNormal w) v = (minkAugMatrix (toMinkVec v) w).det := by
  have hsingle : ∀ k : Fin (n + 2), (minkAugMatrix (Pi.single k (1 : ℝ)) w).det =
      (-1 : ℝ) ^ (k : ℕ) *
        ((minkAugMatrix (toMinkVec v) w).submatrix Fin.succ k.succAbove).det := fun k ↦ by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single k
      (fun j _ hjk ↦ by simp [minkAugMatrix, hjk]) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp only [minkAugMatrix, Matrix.of_apply, Fin.cons_zero, Pi.single_eq_same, mul_one]; congr 2
  conv_rhs => rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  rw [TauCeti.lorentzForm_apply, lorentzWedgeNormal, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct]; simp only [star_trivial, neg_mul, sub_neg_eq_add]; rw [add_comm, hsingle 0]
  refine congrArg₂ (· + ·)
    (by simp only [minkAugMatrix, Matrix.of_apply, Fin.cons_zero, toMinkVec]; ring)
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  change v.2 i * (minkAugMatrix (Pi.single i.succ (1 : ℝ)) w).det = _
  rw [hsingle i.succ]; simp only [minkAugMatrix, Matrix.of_apply, Fin.cons_zero, toMinkVec,
    Fin.cons_succ]; ring

/-- `lorentzWedgeNormal` is smooth (`ContDiff ℝ ⊤`) as a function of `w`. -/
theorem contDiff_lorentzWedgeNormal (n : ℕ) : ContDiff ℝ ⊤ (lorentzWedgeNormal (n := n)) := by
  let E := Fin (n + 1) → DeSitterAmbient n
  have hentry : ∀ (row0 : Fin (n + 2) → ℝ) (i j : Fin (n + 2)),
      ContDiff ℝ ⊤ (fun w : E ↦ minkAugMatrix row0 w i j) := fun row0 i j ↦
    Fin.cases (by change ContDiff ℝ ⊤ (fun _ : E ↦ row0 j); exact contDiff_const)
      (fun a ↦ Fin.cases (contDiff_fst.comp (contDiff_apply ℝ
        (fun _ : Fin (n + 1) ↦ DeSitterAmbient n) a))
        (fun k ↦ (EuclideanSpace.proj k).contDiff.comp (contDiff_snd.comp
          (contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ DeSitterAmbient n) a))) j) i
  have hdet : ∀ row0 : Fin (n + 2) → ℝ, ContDiff ℝ ⊤ (fun w : E ↦ (minkAugMatrix row0 w).det) := by
    intro row0; classical
    rw [show (fun w : E ↦ (minkAugMatrix row0 w).det) = fun w ↦ ∑ σ : Equiv.Perm (Fin (n + 2)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin (n + 2), minkAugMatrix row0 w (σ i) i by
      ext w; rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]]
    exact ContDiff.sum fun σ _ ↦ contDiff_const.mul <| Finset.induction_on Finset.univ
      (by simpa using contDiff_const) fun a t hat ih ↦ by
        simpa only [Finset.prod_insert hat] using (hentry row0 (σ a) a).mul ih
  exact (hdet _).neg.prodMk
    ((WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i ↦ hdet _))

/-- `lorentzWedgeNormal w` is Lorentz-orthogonal to every input vector `w a`. -/
theorem lorentzForm_lorentzWedgeNormal_eq_zero {n : ℕ}
    (w : Fin (n + 1) → DeSitterAmbient n) (a : Fin (n + 1)) :
    TauCeti.lorentzForm (lorentzWedgeNormal w) (w a) = 0 := by
  rw [lorentzForm_lorentzWedgeNormal_eq_det]
  exact Matrix.det_zero_of_row_eq (i := 0) (j := a.succ) (Fin.succ_ne_zero a).symm
    (by ext j; simp [minkAugMatrix])

private lemma lorentzForm_self_neg_one {n : ℕ} {x : DeSitterAmbient n}
    (hx : x ∈ TauCeti.hyperboloid (EuclideanAmbient n)) : TauCeti.lorentzForm x x = -1 := by
  have hm := (TauCeti.mem_hyperboloid.mp hx).2; rw [TauCeti.minkowskiNormSq_def] at hm
  rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]; linarith

private lemma lorentzForm_pos_of_orth_hyp {n : ℕ} {x u : DeSitterAmbient n}
    (hx : x ∈ TauCeti.hyperboloid (EuclideanAmbient n))
    (horth : TauCeti.lorentzForm x u = 0) (hu : u ≠ 0) : 0 < TauCeti.lorentzForm u u := by
  have hx_sq : x.1 ^ 2 - 1 = ‖x.2‖ ^ 2 := by
    have hm := (TauCeti.mem_hyperboloid.mp hx).2; rw [TauCeti.minkowskiNormSq_def] at hm; linarith
  have hxo : x.1 * u.1 = ⟪x.2, u.2⟫ := by rw [TauCeti.lorentzForm_apply] at horth; linarith
  rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]
  by_cases hu1 : u.1 = 0
  · rw [hu1]; nlinarith [norm_pos_iff.mpr (fun h0 ↦ hu (Prod.ext hu1 h0))]
  · have hsq : x.1 ^ 2 * u.1 ^ 2 ≤ ‖x.2‖ ^ 2 * ‖u.2‖ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hxo ▸ abs_real_inner_le_norm x.2 u.2) 2
      rwa [sq_abs, mul_pow, mul_pow] at this
    rw [← hx_sq] at hsq; nlinarith [sq_pos_of_ne_zero hu1, sq_nonneg ‖u.2‖]

/-- If `w 0` lies on the upper hyperboloid and `w 1, …, w n` are linearly independent and
Lorentz-orthogonal to `w 0`, then `lorentzWedgeNormal w` is strictly spacelike. -/
theorem lorentzForm_lorentzWedgeNormal_pos {n : ℕ} {w : Fin (n + 1) → DeSitterAmbient n}
    (hw0 : w 0 ∈ TauCeti.hyperboloid (EuclideanAmbient n))
    (horth : ∀ j : Fin n, TauCeti.lorentzForm (w 0) (w j.succ) = 0)
    (hli : LinearIndependent ℝ (fun j : Fin n ↦ w j.succ)) :
    0 < TauCeti.lorentzForm (lorentzWedgeNormal w) (lorentzWedgeNormal w) := by
  have hw_li : LinearIndependent ℝ w := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    have hc0 : c 0 = 0 := by
      have h := congrArg (TauCeti.lorentzForm (w 0)) hc
      rw [map_sum, map_zero, Fin.sum_univ_succ] at h
      simp only [map_smul, smul_eq_mul, lorentzForm_self_neg_one hw0, horth, mul_zero,
        Finset.sum_const_zero, add_zero] at h; linarith
    exact Fin.cases hc0 fun j ↦ by
      rw [Fin.sum_univ_succ, hc0, zero_smul, zero_add] at hc
      exact Fintype.linearIndependent_iff.mp hli (fun k ↦ c k.succ) hc j
  let toVecL : DeSitterAmbient n →ₗ[ℝ] (Fin (n + 2) → ℝ) :=
    { toFun := toMinkVec, map_add' := fun _ _ ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      map_smul' := fun _ _ ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i }
  have hv_li := hw_li.map' toVecL (LinearMap.ker_eq_bot.mpr fun _ _ h ↦
    Prod.ext (congrFun h 0) (by ext i; exact congrFun h i.succ))
  let S : Submodule ℝ (Fin (n + 2) → ℝ) := Submodule.span ℝ (Set.range (toVecL ∘ w))
  obtain ⟨u, huS⟩ : ∃ u : Fin (n + 2) → ℝ, u ∉ S := by
    by_contra hall; push Not at hall
    have hdim := congrArg (fun M : Submodule ℝ (Fin (n + 2) → ℝ) ↦ Module.finrank ℝ M)
      (eq_top_iff.mpr fun x _ ↦ hall x)
    rw [finrank_span_eq_card hv_li, finrank_top, Module.finrank_pi, Fintype.card_fin,
      Fintype.card_fin] at hdim; omega
  let v : DeSitterAmbient n := (u 0, WithLp.toLp 2 fun i : Fin (n + 1) ↦ u i.succ)
  have hcons_li : LinearIndependent ℝ (Fin.cons u (toVecL ∘ w)) :=
    Fintype.linearIndependent_iff.mpr fun c hc ↦ by
      rw [Fin.sum_univ_succ] at hc; simp only [Fin.cons_zero, Fin.cons_succ] at hc
      have hc0 : c 0 = 0 := by_contra fun hne ↦ huS <| by
        rw [show u = -(c 0)⁻¹ • ∑ a : Fin (n + 1), c a.succ • (toVecL ∘ w) a by
          rw [← inv_smul_smul₀ hne u, eq_neg_of_add_eq_zero_left hc, smul_neg, neg_smul]]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))
      exact Fin.cases hc0 fun a ↦ by
        rw [hc0, zero_smul, zero_add] at hc
        exact Fintype.linearIndependent_iff.mp hv_li (fun b ↦ c b.succ) hc a
  have hdet_ne : (minkAugMatrix (toMinkVec v) w).det ≠ 0 := by
    rw [show toMinkVec v = u by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.linearIndependent_row_iff_isUnit (A := minkAugMatrix u w)).mp hcons_li)).ne_zero
  exact lorentzForm_pos_of_orth_hyp hw0
    (by rw [TauCeti.lorentzForm_comm]; exact lorentzForm_lorentzWedgeNormal_eq_zero w 0) fun h0 ↦ by
      have h := lorentzForm_lorentzWedgeNormal_eq_det w v
      rw [h0, map_zero, zero_apply] at h; exact hdet_ne h.symm

/-- Lorentzian Gram determinant $\det(\langle L e_i, L e_j \rangle_L)_{i, j}$ of a continuous
linear map $L : \mathbb{R}^n \to \mathbb{R}^{n+1, 1}$. -/
def lorentzGramDet {n : ℕ} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] DeSitterAmbient n) : ℝ :=
  (Matrix.of fun i j : Fin n ↦
    TauCeti.lorentzForm (L (EuclideanSpace.single i 1)) (L (EuclideanSpace.single j 1))).det

theorem lorentzGramDet_def {n : ℕ} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] DeSitterAmbient n) :
    lorentzGramDet L = (Matrix.of fun i j : Fin n ↦
      TauCeti.lorentzForm (L (EuclideanSpace.single i 1))
        (L (EuclideanSpace.single j 1))).det := by rfl

/-- Change-of-basis formula for `lorentzGramDet`. -/
theorem lorentzGramDet_comp {n : ℕ} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] DeSitterAmbient n)
    (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    lorentzGramDet (L.comp M) = (LinearMap.det M.toLinearMap) ^ 2 * lorentzGramDet L := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let A : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix b b M.toLinearMap
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j : Fin n ↦
    TauCeti.lorentzForm (L (EuclideanSpace.single i 1)) (L (EuclideanSpace.single j 1))
  have hM_single : ∀ i : Fin n, M (EuclideanSpace.single i 1) =
      ∑ k : Fin n, A k i • EuclideanSpace.single k (1 : ℝ) := fun i ↦ by
    have hbi : ∀ k : Fin n, b k = EuclideanSpace.single k (1 : ℝ) := fun k ↦ by
      ext j; simp [b, EuclideanSpace.basisFun_apply]
    simpa only [hbi, A, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe] using
      (b.sum_repr (M (b i))).symm
  rw [lorentzGramDet_def, lorentzGramDet_def, show (Matrix.of fun i j : Fin n ↦
      TauCeti.lorentzForm ((L.comp M) (EuclideanSpace.single i 1))
        ((L.comp M) (EuclideanSpace.single j 1))) = Aᵀ * G * A by
    ext i j; simp only [Matrix.of_apply, ContinuousLinearMap.comp_apply, hM_single, map_sum,
      map_smul, sum_apply, smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, G]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix b M.toLinearMap]
  ring

/-- A Lorentz-orthonormal linear map has `lorentzGramDet L = 1`. -/
theorem lorentzGramDet_of_orthonormal {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] DeSitterAmbient n}
    (hIso : ∀ v w, TauCeti.lorentzForm (L v) (L w) = ⟪v, w⟫) : lorentzGramDet L = 1 := by
  rw [lorentzGramDet_def, show (Matrix.of fun i j : Fin n ↦
      TauCeti.lorentzForm (L (EuclideanSpace.single i 1)) (L (EuclideanSpace.single j 1))) = 1 by
    ext i j; rw [Matrix.of_apply, hIso, Matrix.one_apply]
    simpa only [EuclideanSpace.basisFun_apply] using
      orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal i j, Matrix.det_one]

/-! ### 2. Lorentzian Weingarten Derivative, Poincaré Isometry, and Shifted Charts -/

private lemma lorentzForm_lin_comb_sq {n : ℕ} {a b : ℝ} {x y : DeSitterAmbient n}
    (hxx : TauCeti.lorentzForm x x = -1) (hyy : TauCeti.lorentzForm y y = 1)
    (hxy : TauCeti.lorentzForm x y = 0) :
    TauCeti.lorentzForm (a • x + b • y) (a • x + b • y) = b ^ 2 - a ^ 2 := by
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hxx, hyy, hxy,
    TauCeti.lorentzForm_comm y x]; ring

private lemma mem_hyperboloid_cosh_sinh_aux {n : ℕ} {x ν : DeSitterAmbient n}
    (hx : x ∈ TauCeti.hyperboloid (EuclideanAmbient n))
    (hν : TauCeti.lorentzForm ν ν = 1) (hxν : TauCeti.lorentzForm x ν = 0) (s : ℝ) :
    Real.cosh s • x + Real.sinh s • ν ∈ TauCeti.hyperboloid (EuclideanAmbient n) := by
  have hx' := TauCeti.mem_hyperboloid.mp hx
  have hv_lor : TauCeti.lorentzForm (Real.cosh s • x + Real.sinh s • ν)
      (Real.cosh s • x + Real.sinh s • ν) = -1 := by
    rw [lorentzForm_lin_comb_sq (lorentzForm_self_neg_one hx) hν hxν]
    linarith [Real.cosh_sq_sub_sinh_sq s]
  have hν_lt : |ν.1| < x.1 := by_contra fun hge ↦ by
    push Not at hge
    have horth : x.1 * ν.1 = ⟪x.2, ν.2⟫ := by rw [TauCeti.lorentzForm_apply] at hxν; linarith
    have hν_sq : ν.1 ^ 2 + 1 = ‖ν.2‖ ^ 2 := by
      rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at hν; linarith
    have hx_sq : x.1 ^ 2 - 1 = ‖x.2‖ ^ 2 := by
      have hm := hx'.2; rw [TauCeti.minkowskiNormSq_def] at hm; linarith
    have hsq_le : x.1 ^ 2 * ν.1 ^ 2 ≤ ‖x.2‖ ^ 2 * ‖ν.2‖ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (horth ▸ abs_real_inner_le_norm x.2 ν.2) 2
      rwa [sq_abs, mul_pow, mul_pow] at this
    rw [← hx_sq, ← hν_sq] at hsq_le
    have hge2 : x.1 ^ 2 ≤ ν.1 ^ 2 := by
      have := pow_le_pow_left₀ hx'.1.le hge 2; rwa [sq_abs] at this
    nlinarith
  have hlt := neg_lt_of_abs_lt (show |Real.sinh s * ν.1| < Real.cosh s * x.1 by
    rw [abs_mul]; exact mul_lt_mul'' (by
      nlinarith [Real.cosh_sq_sub_sinh_sq s, Real.cosh_pos s, sq_abs (Real.sinh s)])
      hν_lt (abs_nonneg _) (abs_nonneg _))
  exact TauCeti.mem_hyperboloid.mpr ⟨by change 0 < Real.cosh s * x.1 + Real.sinh s * ν.1; linarith,
    by rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at hv_lor
       rw [TauCeti.minkowskiNormSq_def]; linarith⟩

private lemma hasFDerivAt_lorentzForm_pair {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {u v : V → DeSitterAmbient n} {du dv : V →L[ℝ] DeSitterAmbient n} {y : V}
    (hu : HasFDerivAt u du y) (hv : HasFDerivAt v dv y) :
    HasFDerivAt (fun z ↦ TauCeti.lorentzForm (u z) (v z))
      ((TauCeti.lorentzForm (u y)).comp dv + (TauCeti.lorentzForm (v y)).comp du) y := by
  have hu1 := (ContinuousLinearMap.fst ℝ ℝ (EuclideanAmbient n)).hasFDerivAt.comp y hu
  have hv1 := (ContinuousLinearMap.fst ℝ ℝ (EuclideanAmbient n)).hasFDerivAt.comp y hv
  have hu2 := (ContinuousLinearMap.snd ℝ ℝ (EuclideanAmbient n)).hasFDerivAt.comp y hu
  have hv2 := (ContinuousLinearMap.snd ℝ ℝ (EuclideanAmbient n)).hasFDerivAt.comp y hv
  refine (((hu2.inner ℝ hv2).sub (hu1.mul hv1)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ by
      simp [TauCeti.lorentzForm_apply])).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    fderivInnerCLM_apply, smul_eq_mul, TauCeti.lorentzForm_apply, Function.comp_apply,
    real_inner_comm (v y).2]; ring

private lemma lorentzForm_fderiv_self_zero {n : ℕ} {r : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n} (hy : y ∈ Metric.ball 0 r)
    (hφd : ContDiffOn ℝ ⊤ φ (Metric.ball 0 r)) {c : ℝ}
    (hconst : ∀ z ∈ Metric.ball 0 r, TauCeti.lorentzForm (φ z) (φ z) = c)
    (v : EuclideanSpace ℝ (Fin n)) : TauCeti.lorentzForm (φ y) (fderiv ℝ φ y v) = 0 := by
  have hhd := ((hφd.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hev : (fun z ↦ TauCeti.lorentzForm (φ z) (φ z)) =ᶠ[𝓝 y] fun _ ↦ c :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) hconst
  have h0 : fderiv ℝ (fun z ↦ TauCeti.lorentzForm (φ z) (φ z)) y = 0 := by rw [hev.fderiv_eq]; simp
  have hv := congrArg (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ F v)
    ((hasFDerivAt_lorentzForm_pair hhd hhd).fderiv.symm.trans h0)
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply] at hv; linarith

private lemma poincare_fderiv_inner_eq_lorentzForm {n : ℕ} {r : ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n} (hφd : ContDiffOn ℝ ⊤ φ (Metric.ball 0 r))
    (hφ_mem : ∀ z ∈ Metric.ball 0 r, φ z ∈ TauCeti.hyperboloid (EuclideanAmbient n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) :
    let ψ : EuclideanSpace ℝ (Fin n) → EuclideanAmbient n := fun z ↦ (1 + (φ z).1)⁻¹ • (φ z).2
    ∀ v w : EuclideanSpace ℝ (Fin n),
      ⟪((1 + (φ y).1) • fderiv ℝ ψ y) v, ((1 + (φ y).1) • fderiv ℝ ψ y) w⟫ =
        TauCeti.lorentzForm (fderiv ℝ φ y v) (fderiv ℝ φ y w) := by
  intro ψ v w
  have hx := TauCeti.mem_hyperboloid.mp (hφ_mem y hy)
  have h1x : 0 < 1 + (φ y).1 := by linarith [hx.1]
  have hx_sq : (φ y).1 ^ 2 - ‖(φ y).2‖ ^ 2 = 1 := by
    have hm := hx.2; rw [TauCeti.minkowskiNormSq_def] at hm; exact hm
  have hhdφ := ((hφd.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hφ_orth := lorentzForm_fderiv_self_zero hy hφd
    (fun z hz ↦ lorentzForm_self_neg_one (hφ_mem z hz))
  have hψ_fd : ∀ u : EuclideanSpace ℝ (Fin n), (1 + (φ y).1) • fderiv ℝ ψ y u =
      (fderiv ℝ φ y u).2 - ((1 + (φ y).1)⁻¹ * (fderiv ℝ φ y u).1) • (φ y).2 := fun u ↦ by
    have hd1 : HasFDerivAt (fun z ↦ (1 : ℝ) + (φ z).1)
        ((ContinuousLinearMap.fst ℝ ℝ (EuclideanAmbient n)).comp (fderiv ℝ φ y)) y :=
      ((hasFDerivAt_const (1 : ℝ) y).add ((ContinuousLinearMap.fst ℝ ℝ
        (EuclideanAmbient n)).hasFDerivAt.comp y hhdφ)).congr_fderiv (zero_add _)
    have hinv : HasFDerivAt (fun z ↦ (1 + (φ z).1)⁻¹)
        (-((1 + (φ y).1) ^ 2)⁻¹ •
          ((ContinuousLinearMap.fst ℝ ℝ (EuclideanAmbient n)).comp (fderiv ℝ φ y))) y :=
      ((hasDerivAt_inv h1x.ne').comp_hasFDerivAt y hd1).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp)
    have hv := congrArg (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanAmbient n ↦ F u)
      (hinv.smul
        ((ContinuousLinearMap.snd ℝ ℝ (EuclideanAmbient n)).hasFDerivAt.comp y hhdφ)).fderiv
    change fderiv ℝ ψ y u = _ at hv
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Function.comp_apply, smul_eq_mul] at hv
    rw [hv, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ h1x.ne', one_smul,
      show (1 + (φ y).1) * (-((1 + (φ y).1) ^ 2)⁻¹ * (fderiv ℝ φ y u).1) =
        -((1 + (φ y).1)⁻¹ * (fderiv ℝ φ y u).1) by field_simp [h1x.ne'],
      neg_smul, sub_eq_add_neg]
  have hvo : ∀ u, ⟪(φ y).2, (fderiv ℝ φ y u).2⟫ = (φ y).1 * (fderiv ℝ φ y u).1 := fun u ↦ by
    have h := hφ_orth u; rw [TauCeti.lorentzForm_apply] at h; linarith
  simp only [smul_apply, hψ_fd]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm (φ y).2 _, hvo, hvo, TauCeti.lorentzForm_apply,
    show ‖(φ y).2‖ ^ 2 = (φ y).1 ^ 2 - 1 by linarith]
  field_simp [h1x.ne']; ring

private lemma lorentzWeingarten_pos_and_det {n : ℕ} {K : Set (HypAmbient n)} {p : HypAmbient n}
    {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n} (hc : IsHypBoundaryChart K p φ ν)
    (hpos : ∀ i : Fin n, 0 < hypPrincipalCurvatures K p i) :
    (∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < ⟪lorentzWeingarten φ (ν 0) v, v⟫) ∧
      LinearMap.det (lorentzWeingarten φ (ν 0)) = ∏ i : Fin n, hypPrincipalCurvatures K p i := by
  have hc_copy := hc; rcases hc with ⟨r, hr, _, _, _, _, _, _, hφd, _, _, _, _, _⟩
  have hSymm := isSymmetric_lorentzWeingarten
    ((hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).of_le (by simp)) (ν 0)
  let b := hSymm.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  have hb_eig : ∀ i : Fin n, lorentzWeingarten φ (ν 0) (b i) =
      hypPrincipalCurvatures K p i • b i := fun i ↦ by
    change lorentzWeingarten φ (ν 0) (hSymm.eigenvectorBasis _ i) = _
    rw [hSymm.apply_eigenvectorBasis _ i, RCLike.ofReal_real_eq_id, id_eq,
      ← congrFun (hypPrincipalCurvatures_eq_of_isHypBoundaryChart hc_copy hSymm) i]
  refine ⟨fun v hv ↦ ?_, ?_⟩
  · obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, b.repr v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (b.repr.injective (by ext i; simpa using hall i))
    rw [show ⟪lorentzWeingarten φ (ν 0) v, v⟫ =
        ∑ i : Fin n, hypPrincipalCurvatures K p i * (b.repr v i) ^ 2 by
      conv_lhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul, hb_eig, sum_inner, inner_sum, inner_smul_left,
        inner_smul_right, starRingEnd_apply, star_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [b.orthonormal.2 hji, mul_zero, mul_zero])
        (fun hi ↦ absurd (Finset.mem_univ i) hi), real_inner_self_eq_norm_sq, b.orthonormal.1 i,
        one_pow, mul_one]; ring]
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hpos i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hpos i₀) (sq_pos_of_ne_zero hi₀)⟩
  · rw [← LinearMap.det_toMatrix b.toBasis, show LinearMap.toMatrix b.toBasis b.toBasis
        (lorentzWeingarten φ (ν 0)) =
        Matrix.diagonal (fun i : Fin n ↦ hypPrincipalCurvatures K p i) by
      ext i j; rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
      change b.repr (lorentzWeingarten φ (ν 0) (b j)) i = _
      rw [hb_eig j, map_smul, PiLp.smul_apply, smul_eq_mul, b.repr_apply_apply]
      by_cases hij : i = j
      · subst hij; rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · rw [b.orthonormal.2 hij, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hij],
      Matrix.det_diagonal]

/-- Lorentzian Weingarten derivative identity for a hyperbolic boundary chart. -/
theorem fderiv_hypNormal_of_chart {n : ℕ} {K : Set (HypAmbient n)} {p : HypAmbient n}
    {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n} (hc : IsHypBoundaryChart K p φ ν) :
    fderiv ℝ ν 0 =
      (fderiv ℝ φ 0).comp (LinearMap.toContinuousLinearMap (lorentzWeingarten φ (ν 0))) := by
  rcases hc with ⟨r, hr, _, _, _, _, _, _, hφd, hνd, hunit, hIso, _, _⟩
  let V := EuclideanSpace ℝ (Fin n); have hpr0 := hunit 0 (Metric.mem_ball_self hr)
  have hφ0_orth := lorentzForm_fderiv_self_zero (Metric.mem_ball_self hr) hφd
    (fun y hy ↦ lorentzForm_self_neg_one (hunit y hy).1)
  have hν0_orth := lorentzForm_fderiv_self_zero (Metric.mem_ball_self hr) hνd
    (fun y hy ↦ (hunit y hy).2.1)
  have hdφ0 := ((hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).differentiableAt (by simp)).hasFDerivAt
  have hdν0 := ((hνd.contDiffAt (Metric.ball_mem_nhds 0 hr)).differentiableAt (by simp)).hasFDerivAt
  have hφν_deriv : ∀ v : V, TauCeti.lorentzForm (φ 0) (fderiv ℝ ν 0 v) = 0 := fun v ↦ by
    have hev : (fun y ↦ TauCeti.lorentzForm (φ y) (ν y)) =ᶠ[𝓝 (0 : V)] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun y hy ↦ (hunit y hy).2.2.1
    have h0 : fderiv ℝ (fun y ↦ TauCeti.lorentzForm (φ y) (ν y)) 0 = 0 := by
      rw [hev.fderiv_eq]; simp
    have hv := congrArg (fun F : V →L[ℝ] ℝ ↦ F v)
      ((hasFDerivAt_lorentzForm_pair hdφ0 hdν0).fderiv.symm.trans h0)
    simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply,
      TauCeti.lorentzForm_comm (ν 0), hpr0.2.2.2 v, add_zero] at hv; exact hv
  have hW_inner : ∀ v w : V,
      TauCeti.lorentzForm (fderiv ℝ ν 0 v) (fderiv ℝ φ 0 w) = ⟪lorentzWeingarten φ (ν 0) v, w⟫ :=
    fun v w ↦ by
    have hev : (fun y ↦ TauCeti.lorentzForm (fderiv ℝ φ y w) (ν y)) =ᶠ[𝓝 (0 : V)] fun _ ↦ 0 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun y hy ↦ (hunit y hy).2.2.2 w
    have h0 : fderiv ℝ (fun y ↦ TauCeti.lorentzForm (fderiv ℝ φ y w) (ν y)) 0 = 0 := by
      rw [hev.fderiv_eq]; simp
    have hφ'0 := (((hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).fderiv_right
      (by simp : (1 : WithTop ℕ∞) + 1 ≤ ⊤)).differentiableAt (by simp)).hasFDerivAt
    have hd_ev := (ContinuousLinearMap.apply ℝ (DeSitterAmbient n) w).hasFDerivAt.comp 0 hφ'0
    have hv := congrArg (fun F : V →L[ℝ] ℝ ↦ F v)
      ((hasFDerivAt_lorentzForm_pair hd_ev hdν0).fderiv.symm.trans h0)
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      Function.comp_apply, zero_apply] at hv
    rw [inner_lorentzWeingarten_apply, map_neg, neg_apply,
      TauCeti.lorentzForm_comm (fderiv ℝ ν 0 v)]; linarith
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
  exact sub_eq_zero.mp (eq_zero_of_lorentzForm_orth_frame (a := φ 0) (b := ν 0)
    (F := fderiv ℝ φ 0) (lorentzForm_self_neg_one hpr0.1) hpr0.2.1 hpr0.2.2.1 hφ0_orth
    (fun u ↦ by rw [TauCeti.lorentzForm_comm]; exact hpr0.2.2.2 u) hIso
    (by rw [map_sub, sub_apply, TauCeti.lorentzForm_comm _ (φ 0), hφν_deriv v,
          TauCeti.lorentzForm_comm _ (φ 0), hφ0_orth, sub_self])
    (by rw [map_sub, sub_apply, TauCeti.lorentzForm_comm _ (ν 0), hν0_orth v,
          hpr0.2.2.2, sub_self])
    (fun w ↦ by rw [map_sub, sub_apply, hW_inner v w, hIso, sub_self]))

/-- If all hyperbolic principal curvatures at `p` are strictly positive, then `fderiv ℝ ν 0` is
injective for any hyperbolic boundary chart `IsHypBoundaryChart K p φ ν`. -/
theorem injective_fderiv_hypNormal_of_chart {n : ℕ} {K : Set (HypAmbient n)} {p : HypAmbient n}
    {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n} (hc : IsHypBoundaryChart K p φ ν)
    (hpos : ∀ i : Fin n, 0 < hypPrincipalCurvatures K p i) : Injective (fderiv ℝ ν 0) := by
  have hWpos := (lorentzWeingarten_pos_and_det hc hpos).1
  rw [fderiv_hypNormal_of_chart hc]; rcases hc with ⟨_, _, _, _, _, _, _, _, _, _, _, hIso, _, _⟩
  have hF_inj : Injective (fderiv ℝ φ 0) := fun u v huv ↦ sub_eq_zero.mp (inner_self_eq_zero.mp
    (by rw [← hIso, map_sub, huv, sub_self, map_zero]))
  have hW_inj : Injective (LinearMap.toContinuousLinearMap (lorentzWeingarten φ (ν 0))) :=
    fun u v huv ↦ by_contra fun hne ↦ by
      have hlt := hWpos (u - v) (sub_ne_zero.mpr hne)
      change lorentzWeingarten φ (ν 0) u = lorentzWeingarten φ (ν 0) v at huv
      rw [map_sub, sub_eq_zero.mpr huv, inner_zero_left] at hlt; exact lt_irrefl 0 hlt
  exact hF_inj.comp hW_inj

private lemma tubular_scale_eq_one {n : ℕ} {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    {y : EuclideanSpace ℝ (Fin n)} {s t : ℝ} {m : DeSitterAmbient n}
    (hm : m ∈ TauCeti.hyperboloid (EuclideanAmbient n)) (ht : 0 < t)
    (hφ : φ y ∈ TauCeti.hyperboloid (EuclideanAmbient n))
    (hν : TauCeti.lorentzForm (ν y) (ν y) = 1) (hφν : TauCeti.lorentzForm (φ y) (ν y) = 0)
    (hΦ : t • (Real.cosh s • φ y + Real.sinh s • ν y) = m) : t = 1 := by
  have hlor_c : TauCeti.lorentzForm (Real.cosh s • φ y + Real.sinh s • ν y)
      (Real.cosh s • φ y + Real.sinh s • ν y) = -1 := by
    rw [lorentzForm_lin_comb_sq (lorentzForm_self_neg_one hφ) hν hφν]
    linarith [Real.cosh_sq_sub_sinh_sq s]
  have h := congrArg (fun u ↦ TauCeti.lorentzForm u u) hΦ
  rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, hlor_c,
    lorentzForm_self_neg_one hm] at h; nlinarith

private lemma hypChart_tubular_hasFDerivAt {n : ℕ} {r : ℝ} (hr : 0 < r)
    {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    (hφd : ContDiffOn ℝ ⊤ φ (Metric.ball 0 r)) (hνd : ContDiffOn ℝ ⊤ ν (Metric.ball 0 r))
    (hunit : ∀ y ∈ Metric.ball 0 r, φ y ∈ TauCeti.hyperboloid (EuclideanAmbient n) ∧
      TauCeti.lorentzForm (ν y) (ν y) = 1 ∧ TauCeti.lorentzForm (φ y) (ν y) = 0 ∧
      ∀ v, TauCeti.lorentzForm (fderiv ℝ φ y v) (ν y) = 0)
    (hIso : ∀ v w, TauCeti.lorentzForm (fderiv ℝ φ 0 v) (fderiv ℝ φ 0 w) = ⟪v, w⟫) :
    let Dom := (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ
    let Φ : Dom → DeSitterAmbient n :=
      fun q ↦ q.2 • (Real.cosh q.1.2 • φ q.1.1 + Real.sinh q.1.2 • ν q.1.1)
    ∃ DΦ : Dom ≃L[ℝ] DeSitterAmbient n, ContDiffAt ℝ ⊤ Φ ((0, 0), 1) ∧
      HasFDerivAt Φ (DΦ : Dom →L[ℝ] DeSitterAmbient n) ((0, 0), 1) ∧
      ∀ dq : Dom, DΦ dq = fderiv ℝ φ 0 dq.1.1 + dq.1.2 • ν 0 + dq.2 • φ 0 := by
  intro Dom Φ; let a₀ : Dom := ((0, 0), 1)
  have hφ_cd := hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)
  have hν_cd := hνd.contDiffAt (Metric.ball_mem_nhds 0 hr)
  have hΦ_cd : ContDiffAt ℝ ⊤ Φ a₀ := contDiffAt_snd.smul
    (((Real.contDiff_cosh.contDiffAt.comp a₀ (contDiffAt_snd.comp a₀ contDiffAt_fst)).smul
      (hφ_cd.comp a₀ (contDiffAt_fst.comp a₀ contDiffAt_fst))).add
      ((Real.contDiff_sinh.contDiffAt.comp a₀ (contDiffAt_snd.comp a₀ contDiffAt_fst)).smul
        (hν_cd.comp a₀ (contDiffAt_fst.comp a₀ contDiffAt_fst))))
  let π11 : Dom →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ)
  let π12 : Dom →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ)
  let π2 : Dom →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ
  let DΦ_lin : Dom →L[ℝ] DeSitterAmbient n :=
    (fderiv ℝ φ 0).comp π11 + π12.smulRight (ν 0) + π2.smulRight (φ 0)
  have hΦ_deriv : HasFDerivAt Φ DΦ_lin a₀ := by
    refine (π2.hasFDerivAt.smul
      ((((Real.hasDerivAt_cosh (0 : ℝ)).comp_hasFDerivAt a₀ π12.hasFDerivAt).smul
        ((hφ_cd.differentiableAt (by simp)).hasFDerivAt.comp a₀ π11.hasFDerivAt)).add
        (((Real.hasDerivAt_sinh (0 : ℝ)).comp_hasFDerivAt a₀ π12.hasFDerivAt).smul
          ((hν_cd.differentiableAt (by simp)).hasFDerivAt.comp a₀ π11.hasFDerivAt)))).congr_fderiv
      (ContinuousLinearMap.ext fun dq ↦ ?_)
    change (1 : ℝ) • (Real.cosh 0 • fderiv ℝ φ 0 dq.1.1 + (Real.sinh 0 * dq.1.2) • φ 0 +
        (Real.sinh 0 • fderiv ℝ ν 0 dq.1.1 + (Real.cosh 0 * dq.1.2) • ν 0)) +
      dq.2 • (Real.cosh 0 • φ 0 + Real.sinh 0 • ν 0) =
      fderiv ℝ φ 0 dq.1.1 + dq.1.2 • ν 0 + dq.2 • φ 0
    simp [Real.cosh_zero, Real.sinh_zero]
  have hu0 := hunit 0 (Metric.mem_ball_self hr)
  have hφ0_orth := lorentzForm_fderiv_self_zero (Metric.mem_ball_self hr) hφd
    (fun y hy ↦ lorentzForm_self_neg_one (hunit y hy).1)
  have hDΦ_inj : Injective DΦ_lin := fun q₁ q₂ hq ↦ by
    have hdq_eq : fderiv ℝ φ 0 (q₁ - q₂).1.1 + (q₁ - q₂).1.2 • ν 0 + (q₁ - q₂).2 • φ 0 = 0 := by
      change DΦ_lin (q₁ - q₂) = 0; rw [map_sub, hq, sub_self]
    have h1 : (q₁ - q₂).2 = 0 := by
      have h := congrArg (TauCeti.lorentzForm (φ 0)) hdq_eq
      simp only [map_add, map_smul, map_zero, hφ0_orth, hu0.2.2.1, lorentzForm_self_neg_one hu0.1,
        smul_eq_mul, mul_zero, add_zero, zero_add] at h; linarith
    have h2 : (q₁ - q₂).1.2 = 0 := by
      have h := congrArg (TauCeti.lorentzForm (ν 0)) hdq_eq
      simp only [map_add, map_smul, map_zero, TauCeti.lorentzForm_comm (ν 0) (fderiv ℝ φ 0 _),
        hu0.2.2.2, hu0.2.1, TauCeti.lorentzForm_comm (ν 0) (φ 0), hu0.2.2.1, smul_eq_mul,
        mul_zero, zero_add, add_zero, mul_one] at h; exact h
    have h3 : (q₁ - q₂).1.1 = 0 := by
      rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero] at hdq_eq
      exact inner_self_eq_zero.mp (by rw [← hIso, hdq_eq, map_zero])
    exact sub_eq_zero.mp (Prod.ext (Prod.ext h3 h2) h1)
  have hdim_eq : Module.finrank ℝ Dom = Module.finrank ℝ (DeSitterAmbient n) := by
    change Module.finrank ℝ ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) =
      Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin (n + 1)))
    simp only [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]; omega
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq DΦ_lin.toLinearMap
      hDΦ_inj hdim_eq).toContinuousLinearEquiv,
    hΦ_cd, hΦ_deriv, fun _ ↦ rfl⟩

private lemma exists_hypChart_tubular_inv {n : ℕ} {K : Set (HypAmbient n)} {p : HypAmbient n}
    {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n} (hc : IsHypBoundaryChart K p φ ν) :
    let Dom := (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ
    ∃ (r δ : ℝ) (Ψ : DeSitterAmbient n → Dom),
      0 < r ∧ 0 < δ ∧ ContDiffOn ℝ ⊤ φ (Metric.ball 0 r) ∧ ContDiffOn ℝ ⊤ ν (Metric.ball 0 r) ∧
      (∀ v w, TauCeti.lorentzForm (fderiv ℝ φ 0 v) (fderiv ℝ φ 0 w) = ⟪v, w⟫) ∧
      ContDiffAt ℝ ⊤ Ψ (p.toHyperboloid : DeSitterAmbient n) ∧
      Ψ (p.toHyperboloid : DeSitterAmbient n) = ((0, 0), 1) ∧
      (∀ v : DeSitterAmbient n,
        (fderiv ℝ Ψ (p.toHyperboloid : DeSitterAmbient n) v).1.2 = TauCeti.lorentzForm v (ν 0)) ∧
      (∀ v : DeSitterAmbient n, TauCeti.lorentzForm v (φ 0) = 0 →
        TauCeti.lorentzForm v (ν 0) = 0 →
        fderiv ℝ φ 0 (fderiv ℝ Ψ (p.toHyperboloid : DeSitterAmbient n) v).1.1 = v) ∧
      (∀ᶠ m in 𝓝 (p.toHyperboloid : DeSitterAmbient n),
        ∀ hm : m ∈ TauCeti.hyperboloid (EuclideanAmbient n),
          (Ψ m).1.1 ∈ Metric.ball 0 r ∧ (Ψ m).1.2 ∈ Ioo (-δ) δ ∧
          m = Real.cosh (Ψ m).1.2 • φ (Ψ m).1.1 + Real.sinh (Ψ m).1.2 • ν (Ψ m).1.1 ∧
          (hypOfMem m hm ∈ K ↔ (Ψ m).1.2 ≤ 0)) ∧
      (∀ y ∈ Metric.ball 0 r, ∀ s ∈ Ioo (-δ) δ, ∀ x : HypAmbient n,
        (x.toHyperboloid : DeSitterAmbient n) = Real.cosh s • φ y + Real.sinh s • ν y →
          (x ∈ K ↔ s ≤ 0)) ∧
      (∀ y ∈ Metric.ball 0 r, φ y ∈ TauCeti.hyperboloid (EuclideanAmbient n) ∧
        TauCeti.lorentzForm (ν y) (ν y) = 1 ∧ TauCeti.lorentzForm (φ y) (ν y) = 0 ∧
        ∀ v, TauCeti.lorentzForm (fderiv ℝ φ y v) (ν y) = 0) := by
  intro Dom; rcases hc with ⟨r, hr, δ, hδ, _, _, _, hφ0, hφd, hνd, hunit, hIso, _, hmem⟩
  obtain ⟨DΦ, hΦ_cd, hΦ_hasDeriv, hDΦ_eq⟩ := hypChart_tubular_hasFDerivAt hr hφd hνd hunit hIso
  let Φ : Dom → DeSitterAmbient n :=
    fun q ↦ q.2 • (Real.cosh q.1.2 • φ q.1.1 + Real.sinh q.1.2 • ν q.1.1)
  let a₀ : Dom := ((0, 0), 1); let Ψ := hΦ_cd.localInverse hΦ_hasDeriv (by simp)
  have hΦa0 : Φ a₀ = (p.toHyperboloid : DeSitterAmbient n) := by
    simp [Φ, a₀, Real.cosh_zero, Real.sinh_zero, hφ0]
  have hΨ_cd : ContDiffAt ℝ ⊤ Ψ (p.toHyperboloid : DeSitterAmbient n) := by
    rw [← hΦa0]; exact hΦ_cd.to_localInverse hΦ_hasDeriv (by simp)
  have hΨ_right : ∀ᶠ m in 𝓝 (p.toHyperboloid : DeSitterAmbient n), Φ (Ψ m) = m := by
    rw [← hΦa0]; exact (hΦ_cd.hasStrictFDerivAt hΦ_hasDeriv (by simp)).eventually_right_inverse
  have hΨ_left := (hΦ_cd.hasStrictFDerivAt hΦ_hasDeriv (by simp)).eventually_left_inverse
  have hΨ_p : Ψ (p.toHyperboloid : DeSitterAmbient n) = a₀ := by
    rw [← hΦa0]; exact hΨ_left.self_of_nhds
  have hΨ_fderiv : fderiv ℝ Ψ (p.toHyperboloid : DeSitterAmbient n) =
      (DΦ.symm : DeSitterAmbient n →L[ℝ] Dom) := by
    have heq := ((show HasFDerivAt Ψ (fderiv ℝ Ψ (Φ a₀)) (Φ a₀) by
      rw [hΦa0]; exact (hΨ_cd.differentiableAt (by simp)).hasFDerivAt).comp a₀ hΦ_hasDeriv).unique
      ((hasFDerivAt_id a₀).congr_of_eventuallyEq hΨ_left)
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h1 := congrArg (fun L : Dom →L[ℝ] Dom ↦ L (DΦ.symm v)) heq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hΦa0] at h1
    simpa [DΦ.apply_symm_apply] using h1
  have hu0 := hunit 0 (Metric.mem_ball_self hr)
  have hφ0_orth : ∀ v, TauCeti.lorentzForm (fderiv ℝ φ 0 v) (φ 0) = 0 := fun v ↦ by
    rw [TauCeti.lorentzForm_comm]
    exact lorentzForm_fderiv_self_zero (Metric.mem_ball_self hr) hφd
      (fun y hy ↦ lorentzForm_self_neg_one (hunit y hy).1) v
  refine ⟨r, δ, Ψ, hr, hδ, hφd, hνd, hIso, hΨ_cd, hΨ_p, fun v ↦ ?_, fun v hvφ hvν ↦ ?_, ?_,
    fun y hy s hs x hx ↦ (hmem y hy s hs x hx).2, hunit⟩
  · rw [hΨ_fderiv]
    have h := congrArg (fun u ↦ TauCeti.lorentzForm u (ν 0))
      ((hDΦ_eq (DΦ.symm v)).symm.trans (DΦ.apply_symm_apply v))
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hu0.2.2.2, hu0.2.1,
      hu0.2.2.1, mul_zero, zero_add, add_zero, mul_one] at h; exact h
  · rw [hΨ_fderiv]; have hdv := (hDΦ_eq (DΦ.symm v)).symm.trans (DΦ.apply_symm_apply v)
    have hs0 : (DΦ.symm v).1.2 = 0 := by
      have h := congrArg (fun u ↦ TauCeti.lorentzForm u (ν 0)) hdv
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hu0.2.2.2, hu0.2.1,
        hu0.2.2.1, hvν, mul_zero, zero_add, add_zero, mul_one] at h; exact h
    have ht0 : (DΦ.symm v).2 = 0 := by
      have h := congrArg (fun u ↦ TauCeti.lorentzForm u (φ 0)) hdv
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hφ0_orth,
        TauCeti.lorentzForm_comm (ν 0) (φ 0), hu0.2.2.1, lorentzForm_self_neg_one hu0.1, hvφ,
        mul_zero, zero_add] at h; linarith
    simpa [hs0, ht0] using hdv
  · have ha := (continuousAt_fst.comp (continuousAt_fst.comp hΨ_cd.continuousAt)).eventually
      (by change Metric.ball 0 r ∈ 𝓝 (Ψ _).1.1; rw [hΨ_p]; exact Metric.ball_mem_nhds 0 hr)
    have hb := (continuousAt_snd.comp (continuousAt_fst.comp hΨ_cd.continuousAt)).eventually
      (by change Ioo (-δ) δ ∈ 𝓝 (Ψ _).1.2; rw [hΨ_p]; exact Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ)
    have hc' := (continuousAt_snd.comp hΨ_cd.continuousAt).eventually
      (by change {t : ℝ | 0 < t} ∈ 𝓝 (Ψ _).2; rw [hΨ_p]; exact lt_mem_nhds zero_lt_one)
    filter_upwards [ha, hb, hc', hΨ_right] with m hy hs hτpos hΦeq hm
    have hpr := hunit (Ψ m).1.1 hy
    have hτ1 : (Ψ m).2 = 1 := tubular_scale_eq_one hm hτpos hpr.1 hpr.2.1 hpr.2.2.1 hΦeq
    have hmeq : m = Real.cosh (Ψ m).1.2 • φ (Ψ m).1.1 + Real.sinh (Ψ m).1.2 • ν (Ψ m).1.1 := by
      have h := hΦeq.symm; dsimp only [Φ] at h; rwa [hτ1, one_smul] at h
    exact ⟨hy, hs, hmeq, (hmem (Ψ m).1.1 hy (Ψ m).1.2 hs (hypOfMem m hm)
      ((coe_toHyperboloid_hypOfMem hm).trans hmeq)).2⟩

private lemma eq_normal_or_neg_of_orth {n : ℕ} {K : Set (HypAmbient n)} {p : HypAmbient n}
    {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n} (hc : IsHypBoundaryChart K p φ ν)
    {w : DeSitterAmbient n} (hw1 : TauCeti.lorentzForm w w = 1)
    (hwφ : TauCeti.lorentzForm (φ 0) w = 0)
    (hwtan : ∀ v, TauCeti.lorentzForm (fderiv ℝ φ 0 v) w = 0) : w = ν 0 ∨ w = -(ν 0) := by
  rcases hc with ⟨r, hr, _, _, _, _, _, _, hφd, _, hunit, hIso, _, _⟩
  have hu0 := hunit 0 (Metric.mem_ball_self hr); let c : ℝ := TauCeti.lorentzForm w (ν 0)
  have hw_smul : w = c • ν 0 := sub_eq_zero.mp (eq_zero_of_lorentzForm_orth_frame
    (a := φ 0) (b := ν 0) (F := fderiv ℝ φ 0) (lorentzForm_self_neg_one hu0.1) hu0.2.1 hu0.2.2.1
    (lorentzForm_fderiv_self_zero (Metric.mem_ball_self hr) hφd
      (fun y hy ↦ lorentzForm_self_neg_one (hunit y hy).1))
    (fun v ↦ by rw [TauCeti.lorentzForm_comm]; exact hu0.2.2.2 v) hIso
    (by rw [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, TauCeti.lorentzForm_comm w,
          hwφ, TauCeti.lorentzForm_comm (ν 0), hu0.2.2.1, mul_zero, sub_self])
    (by rw [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hu0.2.1, mul_one, sub_self])
    (fun v ↦ by rw [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
          TauCeti.lorentzForm_comm w, hwtan v, TauCeti.lorentzForm_comm (ν 0), hu0.2.2.2 v,
          mul_zero, sub_self]))
  have hc_sq : c ^ 2 = 1 := by
    rw [hw_smul, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, hu0.2.1, mul_one] at hw1
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hc_sq.trans (one_pow 2).symm) with hc1 | hc1
  · exact Or.inl (by rw [hw_smul, hc1, one_smul])
  · exact Or.inr (by rw [hw_smul, hc1, neg_one_smul])

/-- Chart-independence of the hyperbolic outward unit normal: `hypUnitNormal K p = ν 0`. -/
theorem hypUnitNormal_eq_of_isHypBoundaryChart {n : ℕ} {K : Set (HypAmbient n)}
    {p : HypAmbient n} {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    (hc : IsHypBoundaryChart K p φ ν) : hypUnitNormal K p = ν 0 := by
  classical
  change (if h : ∃ φ' ν', IsHypBoundaryChart K p φ' ν' then h.choose_spec.choose 0 else 0) = ν 0
  split_ifs with hEx
  swap
  · exact absurd ⟨φ, ν, hc⟩ hEx
  set φ₁ := hEx.choose; set ν₁ := hEx.choose_spec.choose
  have hc₁ : IsHypBoundaryChart K p φ₁ ν₁ := hEx.choose_spec.choose_spec
  have hc₁_copy := hc₁
  rcases hc₁ with ⟨r₁, hr₁, δ₁, hδ₁, _, _, _, hφ₁0, hφ₁d, _, hunit₁, _, _, hmem₁⟩
  obtain ⟨r₂, δ₂, Ψ, hr₂, hδ₂, _, _, _, hΨ_cd, hΨ_p, hΨ_s, _, hΨ_mem, hmem₂, hunit₂⟩ :=
    exists_hypChart_tubular_inv hc
  have hu₁0 := hunit₁ 0 (Metric.mem_ball_self hr₁); have hu₂0 := hunit₂ 0 (Metric.mem_ball_self hr₂)
  have hφ₂0 : φ 0 = (p.toHyperboloid : DeSitterAmbient n) := by
    rcases hc with ⟨_, _, _, _, _, _, _, h, _, _, _, _, _, _⟩; exact h
  have hν_orth_tan : ∀ v : EuclideanSpace ℝ (Fin n),
      TauCeti.lorentzForm (fderiv ℝ φ₁ 0 v) (ν 0) = 0 := fun v ↦ by
    let σ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (Ψ (φ₁ y)).1.2
    have hφ₁_cd := hφ₁d.contDiffAt (Metric.ball_mem_nhds 0 hr₁)
    have hΨ_at : ContDiffAt ℝ ⊤ Ψ (φ₁ 0) := by rwa [hφ₁0]
    let π12 : ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ)
    have hσ_d := π12.hasFDerivAt.comp 0 ((hΨ_at.differentiableAt (by simp)).hasFDerivAt.comp 0
      (hφ₁_cd.differentiableAt (by simp)).hasFDerivAt)
    have hσ_le : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), σ y ≤ 0 := by
      filter_upwards [Metric.ball_mem_nhds 0 hr₁,
        hφ₁_cd.continuousAt.eventually (by rwa [hφ₁0] : ∀ᶠ m in 𝓝 (φ₁ 0), _)] with y hy1 hmy
      exact (hmy (hunit₁ y hy1).1).2.2.2.mp (((hmem₁ y hy1 0 ⟨neg_lt_zero.mpr hδ₁, hδ₁⟩
        (hypOfMem (φ₁ y) (hunit₁ y hy1).1) (by
          rw [coe_toHyperboloid_hypOfMem, Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul,
            add_zero])).2).mpr le_rfl)
    have h0 := (show IsLocalMax σ 0 from
      hσ_le.mono fun y hy ↦ by rwa [show σ 0 = 0 by simp [σ, hφ₁0, hΨ_p]]).fderiv_eq_zero
    have hv := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L v) (hσ_d.fderiv.symm.trans h0)
    change ((fderiv ℝ Ψ (φ₁ 0)) (fderiv ℝ φ₁ 0 v)).1.2 = 0 at hv; rwa [hφ₁0, hΨ_s] at hv
  rcases eq_normal_or_neg_of_orth hc₁_copy hu₂0.2.1 (by rw [hφ₁0, ← hφ₂0]; exact hu₂0.2.2.1)
      hν_orth_tan with h | h
  · exact h.symm
  · exfalso; let s := min (δ₁ / 2) (δ₂ / 2)
    have hs_pos : 0 < s := lt_min (half_pos hδ₁) (half_pos hδ₂)
    set xs : HypAmbient n :=
      hypOfMem _ (mem_hyperboloid_cosh_sinh_aux hu₁0.1 hu₁0.2.1 hu₁0.2.2.1 s)
    have hxs1 : (xs.toHyperboloid : DeSitterAmbient n) =
        Real.cosh s • φ₁ 0 + Real.sinh s • ν₁ 0 := coe_toHyperboloid_hypOfMem _
    have hxs2 : (xs.toHyperboloid : DeSitterAmbient n) =
        Real.cosh (-s) • φ 0 + Real.sinh (-s) • ν 0 := by
      rw [hxs1, hφ₁0, ← hφ₂0, h, Real.cosh_neg, Real.sinh_neg, smul_neg, neg_smul, neg_neg]
    have hout : xs ∉ K := by
      rw [(hmem₁ 0 (Metric.mem_ball_self hr₁) s ⟨by linarith [min_le_left (δ₁ / 2) (δ₂ / 2)],
        (min_le_left (δ₁ / 2) (δ₂ / 2)).trans_lt (by linarith)⟩ xs hxs1).2]; linarith
    exact hout ((hmem₂ 0 (Metric.mem_ball_self hr₂) (-s)
      ⟨by linarith [min_le_right (δ₁ / 2) (δ₂ / 2)],
        by linarith [min_le_right (δ₁ / 2) (δ₂ / 2)]⟩ xs hxs2).mpr (by linarith))

private lemma isHypBoundaryChart_of_orthonormal {n : ℕ} {K : Set (HypAmbient n)} {p : HypAmbient n}
    {r₁ δ₀ : ℝ} (hr₁ : 0 < r₁) (hδ₀ : 0 < δ₀) {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    (hφ0 : φ 0 = (p.toHyperboloid : DeSitterAmbient n))
    (hφd : ContDiffOn ℝ ⊤ φ (Metric.ball 0 r₁)) (hνd : ContDiffOn ℝ ⊤ ν (Metric.ball 0 r₁))
    (hunit : ∀ y ∈ Metric.ball 0 r₁, φ y ∈ TauCeti.hyperboloid (EuclideanAmbient n) ∧
      TauCeti.lorentzForm (ν y) (ν y) = 1 ∧ TauCeti.lorentzForm (φ y) (ν y) = 0 ∧
      ∀ v, TauCeti.lorentzForm (fderiv ℝ φ y v) (ν y) = 0)
    (hIso : ∀ v w, TauCeti.lorentzForm (fderiv ℝ φ 0 v) (fderiv ℝ φ 0 w) = ⟪v, w⟫)
    (hmem : ∀ y ∈ Metric.ball 0 r₁, ∀ s ∈ Ioo (-δ₀) δ₀, ∀ x : HypAmbient n,
      (x.toHyperboloid : DeSitterAmbient n) = Real.cosh s • φ y + Real.sinh s • ν y →
        (x ∈ K ↔ s ≤ 0)) : IsHypBoundaryChart K p φ ν := by
  obtain ⟨DΦ, hΦ_cd, hΦ_hasDeriv, _⟩ := hypChart_tubular_hasFDerivAt hr₁ hφd hνd hunit hIso
  let Dom := (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ
  let Φ : Dom → DeSitterAmbient n :=
    fun q ↦ q.2 • (Real.cosh q.1.2 • φ q.1.1 + Real.sinh q.1.2 • ν q.1.1)
  let a₀ : Dom := ((0, 0), 1); let e := hΦ_cd.toOpenPartialHomeomorph Φ hΦ_hasDeriv (by simp)
  have ha₀_src := hΦ_cd.mem_toOpenPartialHomeomorph_source hΦ_hasDeriv (by simp)
  obtain ⟨ε₁, hε₁, hball_src⟩ := Metric.isOpen_iff.mp e.open_source a₀ ha₀_src
  let r := min (r₁ / 2) (ε₁ / 3); let δ := min (δ₀ / 2) (ε₁ / 3); let τ := min (1 / 2) (ε₁ / 3)
  have hr : 0 < r := lt_min (half_pos hr₁) (by positivity)
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (by positivity)
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  let W : Set Dom := (Metric.ball 0 r ×ˢ Ioo (-δ) δ) ×ˢ Ioo (1 - τ) (1 + τ)
  have hW_sub : W ⊆ e.source := by
    rintro ⟨⟨y, s⟩, t⟩ ⟨⟨hy, hs⟩, ht⟩; refine hball_src ?_
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    have hy' : dist y 0 < ε₁ / 3 := (mem_ball.mp hy).trans_le (min_le_right _ _)
    have hs' : dist s 0 < ε₁ / 3 := by
      rw [Real.dist_eq, sub_zero]; exact (abs_lt.mpr hs).trans_le (min_le_right _ _)
    have ht' : dist t 1 < ε₁ / 3 := by
      rw [Real.dist_eq, abs_lt]; have hm : τ ≤ ε₁ / 3 := min_le_right _ _
      exact ⟨by linarith [ht.1, hm], by linarith [ht.2, hm]⟩
    exact (max_lt (max_lt hy' hs') ht').trans (by linarith)
  let U : Set (HypAmbient n) :=
    {x | (x.toHyperboloid : DeSitterAmbient n) ∈ e.target ∧
      e.symm (x.toHyperboloid : DeSitterAmbient n) ∈ W}
  have hcont_H := HyperbolicSpace.continuous_coe_toHyperboloid (n + 1) (-1)
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx ↦ by
    have hcomp : ContinuousAt (fun z : HypAmbient n ↦
        e.symm (z.toHyperboloid : DeSitterAmbient n)) x :=
      ContinuousAt.comp (g := e.symm)
        (f := fun z : HypAmbient n ↦ (z.toHyperboloid : DeSitterAmbient n))
        (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hx.1)) hcont_H.continuousAt
    filter_upwards [hcont_H.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hx.1),
      hcomp.preimage_mem_nhds
        (((Metric.isOpen_ball.prod isOpen_Ioo).prod isOpen_Ioo).mem_nhds hx.2)]
      with z hz1 hz2; exact ⟨hz1, hz2⟩
  have hΦ_val : ∀ y s, Φ ((y, s), 1) = Real.cosh s • φ y + Real.sinh s • ν y := fun _ _ ↦ by
    simp [Φ]
  have hrr₁ : r ≤ r₁ := by linarith [min_le_left (r₁ / 2) (ε₁ / 3)]
  refine ⟨r, hr, δ, hδ, U, hU_open, ?_, hφ0, hφd.mono (Metric.ball_subset_ball hrr₁),
    hνd.mono (Metric.ball_subset_ball hrr₁),
    fun y hy ↦ hunit y (Metric.ball_subset_ball hrr₁ hy), hIso, ?_, ?_⟩
  · have hp_eq : Φ a₀ = (p.toHyperboloid : DeSitterAmbient n) := by
      simp [Φ, a₀, Real.cosh_zero, Real.sinh_zero, hφ0]
    exact ⟨hp_eq ▸ e.map_source ha₀_src, by
      rw [← hp_eq]; change e.symm (e a₀) ∈ W; rw [e.left_inv ha₀_src]
      exact ⟨⟨Metric.mem_ball_self hr, ⟨by linarith, hδ⟩⟩, ⟨by linarith, by linarith⟩⟩⟩
  · intro x hx; set q := e.symm (x.toHyperboloid : DeSitterAmbient n)
    have hΦq : Φ q = (x.toHyperboloid : DeSitterAmbient n) := e.right_inv hx.1
    have hprq := hunit q.1.1 (Metric.ball_subset_ball hrr₁ hx.2.1.1)
    have hq2 := tubular_scale_eq_one x.toHyperboloid.2
      (by linarith [hx.2.2.1, min_le_left (1 / 2 : ℝ) (ε₁ / 3)]) hprq.1 hprq.2.1 hprq.2.2.1 hΦq
    refine ⟨q.1, ⟨hx.2.1, by have h1 := hΦq.symm; dsimp only [Φ] at h1; rwa [hq2, one_smul] at h1⟩,
      fun ⟨y', s'⟩ ⟨hy', hxs'⟩ ↦ ?_⟩
    have hmemW : ((y', s'), (1 : ℝ)) ∈ W := ⟨hy', ⟨by linarith, by linarith⟩⟩
    exact congrArg Prod.fst (e.injOn (hW_sub hmemW) (hW_sub hx.2)
      ((show Φ ((y', s'), 1) = (x.toHyperboloid : DeSitterAmbient n) by rw [hΦ_val, hxs']).trans
        hΦq.symm))
  · intro y hy s hs x hx
    have hmemW : ((y, s), (1 : ℝ)) ∈ W := ⟨⟨hy, hs⟩, ⟨by linarith, by linarith⟩⟩
    have hΦ' : Φ ((y, s), 1) = (x.toHyperboloid : DeSitterAmbient n) := by rw [hΦ_val, hx]
    refine ⟨⟨hΦ' ▸ e.map_source (hW_sub hmemW), by
      rw [← hΦ']; change e.symm (e ((y, s), 1)) ∈ W; rw [e.left_inv (hW_sub hmemW)]; exact hmemW⟩,
      hmem y (Metric.ball_subset_ball hrr₁ hy) s (Ioo_subset_Ioo
        (by linarith [min_le_left (δ₀ / 2) (ε₁ / 3)])
        (by linarith [min_le_left (δ₀ / 2) (ε₁ / 3)]) hs) x hx⟩

/-- Shifting a hyperbolic boundary chart to `y₀ ∈ Metric.ball 0 r₀` where `fderiv ℝ φ y₀` is
injective produces a reparametrized orthonormal `IsHypBoundaryChart` centered at
`q = hypOfMem (φ y₀) ...` with `hypUnitNormal K q = ν y₀`. -/
theorem isHypBoundaryChart_shift {n : ℕ} {K : Set (HypAmbient n)}
    {r₀ δ₀ : ℝ} (hδ₀ : 0 < δ₀) {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    (hφd : ContDiffOn ℝ ⊤ φ (Metric.ball 0 r₀)) (hνd : ContDiffOn ℝ ⊤ ν (Metric.ball 0 r₀))
    (hunit : ∀ y ∈ Metric.ball 0 r₀, φ y ∈ TauCeti.hyperboloid (EuclideanAmbient n) ∧
      TauCeti.lorentzForm (ν y) (ν y) = 1 ∧ TauCeti.lorentzForm (φ y) (ν y) = 0 ∧
      ∀ v, TauCeti.lorentzForm (fderiv ℝ φ y v) (ν y) = 0)
    (hmem : ∀ y ∈ Metric.ball 0 r₀, ∀ s ∈ Ioo (-δ₀) δ₀, ∀ x : HypAmbient n,
      (x.toHyperboloid : DeSitterAmbient n) = Real.cosh s • φ y + Real.sinh s • ν y →
        (x ∈ K ↔ s ≤ 0))
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ Metric.ball 0 r₀)
    (hinj : Injective (fderiv ℝ φ y₀)) :
    let q : HypAmbient n := hypOfMem (φ y₀) (hunit y₀ hy₀).1
    ∃ M : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ v w, TauCeti.lorentzForm (fderiv ℝ φ y₀ (M v)) (fderiv ℝ φ y₀ (M w)) = ⟪v, w⟫) ∧
      IsHypBoundaryChart K q (fun z ↦ φ (y₀ + M z)) (fun z ↦ ν (y₀ + M z)) ∧
      hypUnitNormal K q = ν y₀ := by
  intro q; let V := EuclideanSpace ℝ (Fin n)
  let ψ : V → EuclideanAmbient n := fun z ↦ (1 + (φ z).1)⁻¹ • (φ z).2
  have hpoinc := poincare_fderiv_inner_eq_lorentzForm hφd (fun z hz ↦ (hunit z hz).1) hy₀
  have hL_inj : Injective ((1 + (φ y₀).1) • fderiv ℝ ψ y₀) := fun u v huv ↦ by_contra fun hne ↦ by
    have h0 : TauCeti.lorentzForm (fderiv ℝ φ y₀ (u - v)) (fderiv ℝ φ y₀ (u - v)) = 0 := by
      rw [← hpoinc, map_sub, huv, sub_self, inner_zero_left]
    have hpos := lorentzForm_pos_of_orth_hyp (hunit y₀ hy₀).1
      (lorentzForm_fderiv_self_zero hy₀ hφd (fun z hz ↦ lorentzForm_self_neg_one (hunit z hz).1)
        (u - v)) fun hz ↦ hne (hinj (sub_eq_zero.mp (by rwa [map_sub] at hz)))
    linarith
  obtain ⟨M, hM_iso⟩ := orthonormalizeLinearMap ((1 + (φ y₀).1) • fderiv ℝ ψ y₀) hL_inj
  have hIsoM : ∀ v w : V,
      TauCeti.lorentzForm (fderiv ℝ φ y₀ (M v)) (fderiv ℝ φ y₀ (M w)) = ⟪v, w⟫ := fun v w ↦ by
    rw [← hpoinc]; exact hM_iso v w
  let cM : ℝ := ‖(M : V →L[ℝ] V)‖ + 1; have hcM : 0 < cM := by positivity
  let r₁ : ℝ := (r₀ - ‖y₀‖) / cM
  have hr₁ : 0 < r₁ := div_pos (sub_pos.mpr (mem_ball_zero_iff.mp hy₀)) hcM
  have hmaps : MapsTo (fun z : V ↦ y₀ + M z) (Metric.ball 0 r₁) (Metric.ball 0 r₀) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    have hMz : ‖M z‖ < r₀ - ‖y₀‖ := calc
      ‖M z‖ ≤ ‖(M : V →L[ℝ] V)‖ * ‖z‖ := M.toContinuousLinearMap.le_opNorm z
      _ ≤ cM * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
      _ < cM * r₁ := mul_lt_mul_of_pos_left hz hcM
      _ = r₀ - ‖y₀‖ := mul_div_cancel₀ _ hcM.ne'
    linarith [norm_add_le y₀ (M z)]
  have hfderiv_sh : ∀ z ∈ Metric.ball 0 r₁,
      fderiv ℝ (fun u ↦ φ (y₀ + M u)) z = (fderiv ℝ φ (y₀ + M z)).comp M.toContinuousLinearMap :=
    fun z hz ↦ (((hφd.contDiffAt (isOpen_ball.mem_nhds (hmaps hz))).differentiableAt
      (by simp)).hasFDerivAt.comp z (M.hasFDerivAt.const_add y₀)).fderiv
  have hcM : IsHypBoundaryChart K q (fun z ↦ φ (y₀ + M z)) (fun z ↦ ν (y₀ + M z)) :=
    isHypBoundaryChart_of_orthonormal hr₁ hδ₀
      (by simp only [map_zero, add_zero, q, coe_toHyperboloid_hypOfMem])
      (hφd.comp (contDiff_const.add M.toContinuousLinearMap.contDiff).contDiffOn hmaps)
      (hνd.comp (contDiff_const.add M.toContinuousLinearMap.contDiff).contDiffOn hmaps)
      (fun z hz ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := hunit (y₀ + M z) (hmaps hz)
        exact ⟨h1, h2, h3, fun v ↦ by rw [hfderiv_sh z hz]; exact h4 (M v)⟩)
      (fun v w ↦ by
        rw [hfderiv_sh 0 (Metric.mem_ball_self hr₁), ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, map_zero, add_zero]; exact hIsoM v w)
      (fun z hz s hs x hx ↦ hmem (y₀ + M z) (hmaps hz) s hs x hx)
  exact ⟨M, hIsoM, hcM, by simpa [map_zero,
    add_zero] using hypUnitNormal_eq_of_isHypBoundaryChart hcM⟩

/-! ### 3. Hausdorff Area Formulas on Hyperbolic Charts and $S^n$ Target Charts -/

private lemma exists_lipschitz_ext_on_closedBall {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r₂ r₁ : ℝ} (hr₂ : 0 < r₂) (hr₂₁ : r₂ < r₁)
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : ContDiffOn ℝ ⊤ f (Metric.ball 0 r₁)) :
    ∃ (fExt : EuclideanSpace ℝ (Fin n) → E) (C : ℝ≥0), LipschitzWith C fExt ∧
      ∀ y ∈ Metric.closedBall 0 r₂, fExt y = f y ∧ fderiv ℝ fExt y = fderiv ℝ f y := by
  classical
  let r₃ : ℝ := (r₂ + r₁) / 2; let r₄ : ℝ := (r₃ + r₁) / 2
  have hr₂₃ : r₂ < r₃ := by dsimp only [r₃]; linarith
  have hr₃₄ : r₃ < r₄ := by dsimp only [r₃, r₄]; linarith
  have hr₄₁ : r₄ < r₁ := by dsimp only [r₃, r₄]; linarith
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨r₃, r₄, by linarith, hr₃₄⟩
  let fExt : EuclideanSpace ℝ (Fin n) → E := fun y ↦ if y ∈ Metric.ball 0 r₁ then b y • f y else 0
  have hfExt_cd : ContDiff ℝ 1 fExt := contDiff_iff_contDiffAt.mpr fun x ↦ by
    by_cases hx : x ∈ Metric.ball 0 r₁
    · have hev : fExt =ᶠ[𝓝 x] fun y ↦ b y • f y :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ by
          dsimp only [fExt]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
      exact ((b.contDiff (n := (1 : ℕ∞))).contDiffAt.smul
        ((hf.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by simp))).congr_of_eventuallyEq hev
    · have hx4 : x ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₄)ᶜ := by
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
        rw [mem_ball_zero_iff, not_lt] at hx; linarith
      have hev : fExt =ᶠ[𝓝 x] fun _ ↦ (0 : E) :=
        Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hx4) fun y hy ↦ by
          rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
          simp [fExt, b.zero_of_le_dist (by rw [dist_zero_right]; exact hy.le)]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hsupp : HasCompactSupport fExt := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r₄) fun y hy ↦ by
      by_contra hnot; rw [mem_closedBall_zero_iff, not_le] at hnot
      exact hy (by simp [fExt, b.zero_of_le_dist (by rw [dist_zero_right]; exact hnot.le)])
  obtain ⟨M, hM⟩ := (hsupp.fderiv ℝ).exists_bound_of_continuous
    (hfExt_cd.continuous_fderiv (by simp))
  let C : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  refine ⟨fExt, C, lipschitzWith_of_nnNorm_fderiv_le (hfExt_cd.differentiable (by simp)) fun x ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hM x).trans (le_max_left _ _), fun y hy ↦ ?_⟩
  have hev : fExt =ᶠ[𝓝 y] f :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (Metric.closedBall_subset_ball hr₂₃ hy))
      fun z hz ↦ by
        have hz1 : z ∈ Metric.ball 0 r₁ := Metric.ball_subset_ball (by linarith) hz
        dsimp only [fExt]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hz1 h,
          b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), one_smul]
  exact ⟨hev.self_of_nhds, hev.fderiv_eq⟩

private def toPoincareH {n : ℕ} (p : HypAmbient n) : EuclideanAmbient n :=
  (hyperboloidToPoincare p.val).1

private lemma toPoincareH_eq {n : ℕ} (p : HypAmbient n) :
    toPoincareH p = (1 + (p.toHyperboloid : DeSitterAmbient n).1)⁻¹ •
      (p.toHyperboloid : DeSitterAmbient n).2 := by
  simp [toPoincareH, val_hyperboloidToPoincare, HyperbolicSpace.toHyperboloid_def]

private def poincareInvH {n : ℕ} (w : EuclideanAmbient n) : HypAmbient n :=
  if hw : ‖w‖ < 1 then
    ⟨hyperboloidToPoincare.symm (Metric.PoincareBall.ofBall ⟨w, mem_ball_zero_iff.mpr hw⟩)⟩
  else HyperbolicSpace.origin

private lemma poincareInvH_toPoincareH {n : ℕ} (p : HypAmbient n) :
    poincareInvH (toPoincareH p) = p := by
  have hw := (hyperboloidToPoincare p.val).norm_lt_one
  simp only [poincareInvH, toPoincareH, hw, ↓reduceDIte]; apply HyperbolicSpace.ext
  have h1 : Metric.PoincareBall.ofBall ⟨(hyperboloidToPoincare p.val).1,
      mem_ball_zero_iff.mpr hw⟩ = hyperboloidToPoincare p.val :=
    Metric.PoincareBall.toBall.injective (Subtype.ext rfl)
  rw [h1, hyperboloidToPoincare.symm_apply_apply]

private lemma continuous_toPoincareH (n : ℕ) : Continuous (toPoincareH (n := n)) := by
  rw [show toPoincareH = fun p : HypAmbient n ↦
      (1 + (p.toHyperboloid : DeSitterAmbient n).1)⁻¹ •
        (p.toHyperboloid : DeSitterAmbient n).2 from funext toPoincareH_eq]
  have hc := HyperbolicSpace.continuous_coe_toHyperboloid (n + 1) (-1)
  exact ((continuous_const.add (continuous_fst.comp hc)).inv₀ fun p ↦ by
    change 1 + (p.toHyperboloid : DeSitterAmbient n).1 ≠ 0
    rw [HyperbolicSpace.toHyperboloid_def]; linarith [p.val.time_pos]).smul
    (continuous_snd.comp hc)

private lemma continuousOn_poincareInvH {n : ℕ} {S : Set (EuclideanAmbient n)}
    (hS_ball : S ⊆ Metric.ball 0 1) : ContinuousOn (poincareInvH (n := n)) S := by
  have h1m : ∀ w ∈ S, 0 < 1 - ‖w‖ ^ 2 := fun w hw ↦ by
    have := mem_ball_zero_iff.mp (hS_ball hw); nlinarith [norm_nonneg w]
  have h1 : ContinuousOn (fun w : EuclideanAmbient n ↦
      (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).symm ((2 / (1 - ‖w‖ ^ 2)) • w)) S :=
    (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).symm.continuous.continuousOn.comp
      ((continuousOn_const.div (continuous_const.sub
        ((continuous_norm : Continuous fun w : EuclideanAmbient n ↦ ‖w‖).pow 2)).continuousOn
        fun w hw ↦ (h1m w hw).ne').smul (continuousOn_id (s := S))) (mapsTo_univ _ _)
  refine h1.congr fun w hw ↦ ?_
  have hlt := mem_ball_zero_iff.mp (hS_ball hw); have hpos := h1m w hw
  apply HyperbolicSpace.ext; apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  rw [← HyperbolicSpace.toHyperboloid_def, ← HyperbolicSpace.toHyperboloid_def,
    HyperbolicSpace.coe_homeomorphEuclidean_symm_apply]
  simp only [poincareInvH, hlt, ↓reduceDIte, HyperbolicSpace.toHyperboloid_def,
    val_hyperboloidToPoincare_symm, Metric.PoincareBall.toBall_ofBall]
  refine Prod.ext ?_ rfl
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_two hpos.le), mul_pow, show 1 +
      (2 / (1 - ‖w‖ ^ 2)) ^ 2 * ‖w‖ ^ 2 = ((1 + ‖w‖ ^ 2) / (1 - ‖w‖ ^ 2)) ^ 2 by
      field_simp [hpos.ne']; ring, Real.sqrt_sq (div_nonneg (by positivity) hpos.le)]

private lemma euclideanHausdorffMeasure_poincareInvH_image {n : ℕ} (k : ℕ)
    {S : Set (EuclideanAmbient n)} (hS : IsCompact S) (hS_ball : S ⊆ Metric.ball 0 1) :
    μHE[k] (poincareInvH '' S) =
      ∫⁻ w in S, ENNReal.ofReal ((2 / (1 - ‖w‖ ^ 2)) ^ k) ∂μHE[k] := by
  have h1m : ∀ w ∈ S, 0 < 1 - ‖w‖ ^ 2 := fun w hw ↦ by
    have := mem_ball_zero_iff.mp (hS_ball hw); nlinarith [norm_nonneg w]
  have hdist : ∀ {w₁ w₂ : EuclideanAmbient n}, ‖w₁‖ < 1 → ‖w₂‖ < 1 →
      dist (poincareInvH w₁) (poincareInvH w₂) =
        2 * Real.arsinh (dist w₁ w₂ / Real.sqrt ((1 - ‖w₁‖ ^ 2) * (1 - ‖w₂‖ ^ 2))) := by
    intro w₁ w₂ h₁ h₂
    rw [HyperbolicSpace.dist_eq_of_neg (by norm_num : (-1 : ℝ) < 0)]
    simp only [poincareInvH, h₁, h₂, ↓reduceDIte, neg_neg, Real.sqrt_one, div_one]
    set u₁ := Metric.PoincareBall.ofBall ⟨w₁, mem_ball_zero_iff.mpr h₁⟩
    set u₂ := Metric.PoincareBall.ofBall ⟨w₂, mem_ball_zero_iff.mpr h₂⟩
    have hd : dist (hyperboloidToPoincare.symm u₁)
        (hyperboloidToPoincare.symm u₂) = 2 * dist u₁ u₂ := by
      simpa only [Equiv.apply_symm_apply] using dist_hyperboloidToPoincare
        (hyperboloidToPoincare.symm u₁) (hyperboloidToPoincare.symm u₂)
    rw [hd, Metric.PoincareBall.dist_eq]; rfl
  refine euclideanHausdorffMeasure_conformal_eq_lintegral k hS
    (fun w₁ hw₁ w₂ hw₂ h ↦ by
      have h1 := congrArg toPoincareH h
      simpa [toPoincareH, poincareInvH, mem_ball_zero_iff.mp (hS_ball hw₁),
        mem_ball_zero_iff.mp (hS_ball hw₂)] using h1)
    (continuousOn_poincareInvH hS_ball)
    (continuousOn_const.div (continuous_const.sub
      ((continuous_norm : Continuous fun w : EuclideanAmbient n ↦ ‖w‖).pow 2)).continuousOn
      fun w hw ↦ (h1m w hw).ne') (fun w hw ↦ div_pos zero_lt_two (h1m w hw)) ?_
  intro ε hε p hp
  have h1p := h1m p hp; let lp := 2 / (1 - ‖p‖ ^ 2); have hlp : 0 < lp := div_pos zero_lt_two h1p
  let η := ε / (2 * (lp + ε / 2)); have hden_p : 0 < lp + ε / 2 := add_pos hlp (half_pos hε)
  have hη_pos : 0 < η := div_pos hε (by linarith)
  have htend : Tendsto (fun z : ℝ ↦ Real.arsinh z / z) (𝓝[>] 0) (𝓝 1) :=
    (((hasDerivAt_iff_tendsto_slope.mp (by simpa using Real.hasDerivAt_arsinh 0)).mono_left
      (nhdsWithin_mono 0 fun _ hz ↦ ne_of_gt hz)).congr' <|
        Filter.eventually_of_mem self_mem_nhdsWithin fun z (_ : 0 < z) ↦ by
          simp [slope, Real.arsinh_zero, div_eq_inv_mul])
  obtain ⟨δ₂, hδ₂, ha_spec⟩ := (Metric.tendsto_nhdsWithin_nhds.mp htend) η hη_pos
  let d : EuclideanAmbient n × EuclideanAmbient n → ℝ :=
    fun q ↦ Real.sqrt ((1 - ‖q.1‖ ^ 2) * (1 - ‖q.2‖ ^ 2))
  have hd_pp : d (p, p) = 1 - ‖p‖ ^ 2 := by dsimp only [d]; rw [← sq, Real.sqrt_sq h1p.le]
  have hd_c : ContinuousAt d (p, p) :=
    (((continuous_const.sub ((continuous_norm.comp continuous_fst).pow 2)).mul
      (continuous_const.sub ((continuous_norm.comp continuous_snd).pow 2))).sqrt).continuousAt
  obtain ⟨δ₁, hδ₁, hG_spec⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (fun q : EuclideanAmbient n × EuclideanAmbient n ↦ 2 / d q) (p, p) from
      continuousAt_const.div hd_c (by rw [hd_pp]; exact h1p.ne')) (ε / 2) (half_pos hε)
  obtain ⟨δ₃, hδ₃, hz_spec⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (fun q : EuclideanAmbient n × EuclideanAmbient n ↦ dist q.1 q.2 / d q)
      (p, p) from (continuous_fst.dist continuous_snd).continuousAt.div hd_c
        (by rw [hd_pp]; exact h1p.ne')) δ₂ hδ₂
  refine ⟨min δ₁ δ₃, lt_min hδ₁ hδ₃, fun x hx y hy ↦ ?_⟩
  have hG_bd := hG_spec (mem_ball.mp (show (x, y) ∈ Metric.ball (p, p) δ₁ by
    rw [← ball_prod_same]
    exact ⟨mem_ball.mpr ((mem_ball.mp hx.2).trans_le (min_le_left _ _)),
      mem_ball.mpr ((mem_ball.mp hy.2).trans_le (min_le_left _ _))⟩))
  rw [show 2 / d (p, p) = lp by rw [hd_pp], Real.dist_eq, abs_lt] at hG_bd
  rw [hdist (mem_ball_zero_iff.mp (hS_ball hx.1)) (mem_ball_zero_iff.mp (hS_ball hy.1))]
  by_cases hxy : x = y
  · subst hxy; simp
  · let z := dist x y / d (x, y)
    have hz_pos : 0 < z :=
      div_pos (dist_pos.mpr hxy) (Real.sqrt_pos.mpr (mul_pos (h1m x hx.1) (h1m y hy.1)))
    have hz_lt : z < δ₂ := by
      have h := hz_spec (mem_ball.mp (show (x, y) ∈ Metric.ball (p, p) δ₃ by
        rw [← ball_prod_same]
        exact ⟨mem_ball.mpr ((mem_ball.mp hx.2).trans_le (min_le_right _ _)),
          mem_ball.mpr ((mem_ball.mp hy.2).trans_le (min_le_right _ _))⟩))
      simp only [dist_self, zero_div, Real.dist_eq, sub_zero] at h; rwa [abs_of_pos hz_pos] at h
    have ha_bd := ha_spec hz_pos (by simpa [Real.dist_eq, abs_of_pos hz_pos] using hz_lt)
    rw [Real.dist_eq, abs_lt] at ha_bd
    have ha_le : Real.arsinh z ≤ z := by
      obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hz_pos
        Real.continuous_sinh.continuousOn fun v _ ↦ Real.hasDerivAt_sinh v
      rw [Real.sinh_zero, sub_zero, sub_zero, eq_div_iff hz_pos.ne'] at hξ
      simpa [Real.arsinh_sinh] using
        Real.arsinh_le_arsinh.mpr (by nlinarith [Real.one_le_cosh ξ] : z ≤ Real.sinh z)
    have ha_ge : (1 - η) * z ≤ Real.arsinh z := by
      linarith [(lt_div_iff₀ hz_pos).mp (by linarith [ha_bd.1] : 1 - η < Real.arsinh z / z)]
    have hGz : 2 * z = (2 / d (x, y)) * dist x y := by dsimp only [z]; ring
    have hη_mul : η * (2 / d (x, y)) ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left (by linarith [hG_bd.2] : 2 / d (x, y) ≤ lp + ε / 2)
        hη_pos.le).trans_eq
        (by dsimp only [η]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hden_p.ne'])
    change (lp - ε) * dist x y ≤ 2 * Real.arsinh z ∧ 2 * Real.arsinh z ≤ (lp + ε) * dist x y
    exact ⟨calc (lp - ε) * dist x y ≤ ((1 - η) * (2 / d (x, y))) * dist x y :=
          mul_le_mul_of_nonneg_right (by linarith [hG_bd.1, hη_mul]) dist_nonneg
      _ = 2 * ((1 - η) * z) := by rw [← mul_assoc, mul_assoc (1 - η), ← hGz]; ring
      _ ≤ 2 * Real.arsinh z := by linarith,
      calc 2 * Real.arsinh z ≤ 2 * z := by linarith
      _ = (2 / d (x, y)) * dist x y := hGz
      _ ≤ (lp + ε) * dist x y := mul_le_mul_of_nonneg_right (by linarith [hG_bd.2]) dist_nonneg⟩

private lemma setIntegral_eq_of_lintegral_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {φ : α → β} {B : Set α} {w : α → ℝ}
    (hB : MeasurableSet B) (hφ_meas : AEMeasurable φ (μ.restrict B))
    (hw_meas : AEMeasurable w (μ.restrict B)) (hw_nn : ∀ y ∈ B, 0 ≤ w y)
    (hlint : ∀ f : β → ℝ≥0∞, Measurable f →
      ∫⁻ p in φ '' B, f p ∂ν = ∫⁻ y in B, f (φ y) * ENNReal.ofReal (w y) ∂μ)
    {g : β → ℝ} (hg : Measurable g) :
    ∫ p in φ '' B, g p ∂ν = ∫ y in B, g (φ y) * w y ∂μ := by
  have hofReal : ∀ h : β → ℝ, Measurable h →
      ∫⁻ p in φ '' B, ENNReal.ofReal (h p) ∂ν =
        ∫⁻ y in B, ENNReal.ofReal (h (φ y) * w y) ∂μ := fun h hh ↦ by
    rw [hlint _ hh.ennreal_ofReal]
    exact setLIntegral_congr_fun hB fun y hy ↦ (ENNReal.ofReal_mul' (hw_nn y hy)).symm
  have hfin_iff : HasFiniteIntegral g (ν.restrict (φ '' B)) ↔
      HasFiniteIntegral (fun y ↦ g (φ y) * w y) (μ.restrict B) := by
    simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs]
    rw [hofReal (fun p ↦ |g p|) (continuous_abs.measurable.comp hg)]
    exact Eq.to_iff (congrArg (· < ⊤) (setLIntegral_congr_fun hB fun y hy ↦ by
      rw [abs_mul, abs_of_nonneg (hw_nn y hy)]))
  have hint_iff : IntegrableOn g (φ '' B) ν ↔ IntegrableOn (fun y ↦ g (φ y) * w y) B μ :=
    ⟨fun h ↦ ⟨((hg.comp_aemeasurable hφ_meas).mul hw_meas).aestronglyMeasurable, hfin_iff.mp h.2⟩,
      fun h ↦ ⟨hg.aestronglyMeasurable, hfin_iff.mpr h.2⟩⟩
  by_cases hint : IntegrableOn g (φ '' B) ν
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint_iff.mp hint),
      hofReal g hg, hofReal (fun p ↦ -g p) hg.neg]; simp only [neg_mul]
  · rw [integral_undef hint, integral_undef (fun h ↦ hint (hint_iff.mpr h))]

private lemma measurableSet_image_of_compact_injOn {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] {K B : Set X} (hK : IsCompact K) (hB_meas : MeasurableSet B) (hBK : B ⊆ K)
    {f : X → Y} (hf_cont : ContinuousOn f K) (hf_inj : InjOn f K) : MeasurableSet (f '' B) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let hhe : K ≃ₜ f '' K := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn f K hf_inj)
    ((continuousOn_iff_continuous_domRestrict.mp hf_cont).codRestrict
      fun x ↦ mem_image_of_mem f x.2)
  have hhe_coe : ∀ x : K, (hhe x : Y) = f x.1 := fun x ↦ by
    simp [hhe, Continuous.homeoOfEquivCompactToT2, Equiv.Set.imageOfInjOn]
  rw [show f '' B = ((↑) : f '' K → Y) '' (hhe '' (((↑) : K → X) ⁻¹' B)) by
    ext y; exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨hhe ⟨x, hBK hx⟩, mem_image_of_mem _ hx,
        (hhe_coe ⟨x, hBK hx⟩).trans h⟩,
      fun ⟨_, ⟨⟨x, hxK⟩, hxB, rfl⟩, h⟩ ↦ ⟨x, hxB, (hhe_coe ⟨x, hxK⟩).symm.trans h⟩⟩]
  exact (MeasurableEmbedding.subtype_coe
    (hK.image_of_continuousOn hf_cont).isClosed.measurableSet).measurableSet_image.mpr
    (hhe.toMeasurableEquiv.measurableSet_image.mpr (hB_meas.preimage measurable_subtype_coe))

/-- **Hausdorff area formula on hyperbolic charts (`ENNReal` lintegral form)**. -/
theorem lintegral_image_hypChart {n : ℕ} {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hr₂₁ : r₂ < r₁)
    {φ : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    {φH : EuclideanSpace ℝ (Fin n) → HypAmbient n}
    (hφd : ContDiffOn ℝ ⊤ φ (Metric.ball 0 r₁)) (hφ_inj : InjOn φ (Metric.ball 0 r₁))
    (hφ_mem : ∀ y ∈ Metric.ball 0 r₁, φ y ∈ TauCeti.hyperboloid (EuclideanAmbient n))
    (hφH : ∀ y ∈ Metric.ball 0 r₁, (φH y).toHyperboloid.1 = φ y)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB_meas : MeasurableSet B)
    (hB_sub : B ⊆ Metric.closedBall 0 r₂)
    {f : HypAmbient n → ℝ≥0∞} (hf_meas : Measurable f) :
    ∫⁻ p in φH '' B, f p ∂(μHE[n] : Measure (HypAmbient n)) =
      ∫⁻ y in B, f (φH y) * ENNReal.ofReal (Real.sqrt (lorentzGramDet (fderiv ℝ φ y)))
        ∂volume := by
  classical
  let ψ : EuclideanSpace ℝ (Fin n) → EuclideanAmbient n := fun y ↦ (1 + (φ y).1)⁻¹ • (φ y).2
  have hψ_eq : ∀ y ∈ Metric.ball 0 r₁, ψ y = toPoincareH (φH y) := fun y hy ↦ by
    rw [toPoincareH_eq, hφH y hy]
  have hψ_cd : ContDiffOn ℝ ⊤ ψ (Metric.ball 0 r₁) :=
    ((contDiffOn_const.add (contDiff_fst.comp_contDiffOn hφd)).inv fun y hy ↦ by
      change 1 + (φ y).1 ≠ 0; linarith [(TauCeti.mem_hyperboloid.mp (hφ_mem y hy)).1]).smul
      (contDiff_snd.comp_contDiffOn hφd)
  have hψ_inj : InjOn ψ (Metric.ball 0 r₁) := fun y₁ hy₁ y₂ hy₂ h ↦ by
    rw [hψ_eq y₁ hy₁, hψ_eq y₂ hy₂] at h
    have hp := congrArg poincareInvH h; rw [poincareInvH_toPoincareH,
      poincareInvH_toPoincareH] at hp
    exact hφ_inj hy₁ hy₂ (by rw [← hφH y₁ hy₁, ← hφH y₂ hy₂, hp])
  obtain ⟨ψExt, Cψ, hψExt_lip, hψExt_eq⟩ := exists_lipschitz_ext_on_closedBall hr₂ hr₂₁ hψ_cd
  have hB_ball : B ⊆ Metric.ball 0 r₁ := hB_sub.trans (Metric.closedBall_subset_ball hr₂₁)
  let S₀ : Set (EuclideanAmbient n) := ψ '' Metric.closedBall 0 r₂
  have hS₀_cpt : IsCompact S₀ := (isCompact_closedBall 0 r₂).image_of_continuousOn
    (hψ_cd.continuousOn.mono (Metric.closedBall_subset_ball hr₂₁))
  have hS₀_ball : S₀ ⊆ Metric.ball 0 1 := by
    rintro _ ⟨y, hy, rfl⟩; rw [hψ_eq y (Metric.closedBall_subset_ball hr₂₁ hy)]
    exact mem_ball_zero_iff.mpr (hyperboloidToPoincare (φH y).val).norm_lt_one
  have hS₀_fin : μHE[n] S₀ < ⊤ := by
    rw [show S₀ = ψExt '' Metric.closedBall 0 r₂ by
      ext w; exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, (hψExt_eq y hy).1.trans h⟩,
        fun ⟨y, hy, h⟩ ↦ ⟨y, hy, (hψExt_eq y hy).1.symm.trans h⟩⟩]
    have hlip_on : LipschitzOnWith Cψ ψExt (Metric.closedBall 0 r₂) := hψExt_lip.lipschitzOnWith
    refine (hlip_on.euclideanHausdorffMeasure_image_le n).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) ?_)
    rw [show (μHE[n] : Measure (EuclideanSpace ℝ (Fin n))) = volume by
      simpa [finrank_euclideanSpace_fin] using
        EuclideanSpace.euclideanHausdorffMeasure_eq_volume (d := n)]
    exact measure_closedBall_lt_top
  let wConf : EuclideanAmbient n → ℝ≥0∞ := fun w ↦ ENNReal.ofReal ((2 / (1 - ‖w‖ ^ 2)) ^ n)
  have hwConf_meas : Measurable wConf :=
    ((measurable_const.div
      (measurable_const.sub (continuous_norm.measurable.pow_const 2))).pow_const
      n).ennreal_ofReal
  let μ₁ : Measure (EuclideanAmbient n) :=
    ((μHE[n] : Measure (HypAmbient n)).restrict (poincareInvH '' S₀)).map toPoincareH
  let μ₂ : Measure (EuclideanAmbient n) :=
    ((μHE[n] : Measure (EuclideanAmbient n)).restrict S₀).withDensity wConf
  have hμ₁_eq_μ₂ : μ₁ = μ₂ := by
    have hμ₂_univ : μ₂ univ < ⊤ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      obtain ⟨M, hM⟩ := hS₀_cpt.exists_bound_of_continuousOn
        ((continuousOn_const.div (continuous_const.sub
          ((continuous_norm : Continuous fun w : EuclideanAmbient n ↦ ‖w‖).pow 2)).continuousOn
          fun w hw ↦ by
            have := mem_ball_zero_iff.mp (hS₀_ball hw)
            change 1 - ‖w‖ ^ 2 ≠ 0; nlinarith [norm_nonneg w]).pow n)
      exact (setLIntegral_mono' hS₀_cpt.isClosed.measurableSet fun w hw ↦
        ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM w hw))).trans_lt
        (by rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS₀_fin)
    have heq_closed : ∀ C : Set (EuclideanAmbient n), IsClosed C → μ₁ C = μ₂ C := fun C hC ↦ by
      rw [Measure.map_apply (continuous_toPoincareH n).measurable hC.measurableSet,
        Measure.restrict_apply (hC.measurableSet.preimage (continuous_toPoincareH n).measurable),
        withDensity_apply _ hC.measurableSet, Measure.restrict_restrict hC.measurableSet,
        inter_comm C S₀, show toPoincareH ⁻¹' C ∩ poincareInvH '' S₀ = poincareInvH '' (S₀ ∩ C) by
          ext p; exact ⟨fun ⟨hpC, w, hwS, hp⟩ ↦ ⟨w, ⟨hwS, by
              simpa [← hp, toPoincareH, poincareInvH, mem_ball_zero_iff.mp (hS₀_ball hwS)]
                using hpC⟩, hp⟩,
            fun ⟨w, ⟨hwS, hwC⟩, hp⟩ ↦ ⟨by
              simpa [← hp, toPoincareH, poincareInvH, mem_ball_zero_iff.mp (hS₀_ball hwS)]
                using hwC, w, hwS, hp⟩⟩]
      exact euclideanHausdorffMeasure_poincareInvH_image n (hS₀_cpt.inter_right hC)
        (inter_subset_left.trans hS₀_ball)
    exact Measure.ext_of_generateFrom_of_iUnion {s | IsClosed s} (fun _ ↦ univ)
      (by rw [BorelSpace.measurable_eq (α := EuclideanAmbient n), borel_eq_generateFrom_isClosed])
      isPiSystem_isClosed (iUnion_const univ) (fun _ ↦ isClosed_univ)
      (fun _ ↦ by rw [heq_closed univ isClosed_univ]; exact hμ₂_univ.ne) heq_closed
  have hψB_meas : MeasurableSet (ψ '' B) :=
    measurableSet_image_of_compact_injOn (isCompact_closedBall 0 r₂) hB_meas hB_sub
      (hψ_cd.continuousOn.mono (Metric.closedBall_subset_ball hr₂₁))
      (hψ_inj.mono (Metric.closedBall_subset_ball hr₂₁))
  have hf_poinc_meas : Measurable (fun w : EuclideanAmbient n ↦ f (poincareInvH w)) :=
    hf_meas.comp (measurable_of_isOpen fun U hU ↦ by
      rw [show poincareInvH ⁻¹' U = (Metric.ball 0 1 ∩ poincareInvH ⁻¹' U) ∪
          ((Metric.ball 0 1)ᶜ ∩ poincareInvH ⁻¹' U) by
        ext w; by_cases hw : w ∈ Metric.ball 0 1 <;> simp [hw]]
      refine ((continuousOn_poincareInvH Subset.rfl).isOpen_inter_preimage
        isOpen_ball hU).measurableSet.union ?_
      rw [show (Metric.ball (0 : EuclideanAmbient n) 1)ᶜ ∩ poincareInvH ⁻¹' U =
          if HyperbolicSpace.origin ∈ U then (Metric.ball 0 1)ᶜ else ∅ by
        ext w; split_ifs with h0 <;> simp only [mem_inter_iff, mem_compl_iff, mem_ball_zero_iff,
          mem_preimage, mem_empty_iff_false, iff_false, not_and, poincareInvH]
        · exact ⟨fun h ↦ h.1, fun hw ↦ ⟨hw, by rw [dite_eq_right hw]; exact h0⟩⟩
        · intro hw hU'; rw [dite_eq_right hw] at hU'; exact h0 hU']
      split_ifs; exacts [measurableSet_ball.compl, MeasurableSet.empty])
  have hstep1 : ∫⁻ p in φH '' B, f p ∂(μHE[n] : Measure (HypAmbient n)) =
      ∫⁻ w in ψ '' B, f (poincareInvH w) * wConf w ∂μHE[n] := by
    have hL : ∫⁻ p in φH '' B, f p ∂(μHE[n] : Measure (HypAmbient n)) =
        ∫⁻ w in ψ '' B, f (poincareInvH w) ∂μ₁ := by
      rw [← lintegral_indicator hψB_meas,
        lintegral_map (hf_poinc_meas.indicator hψB_meas) (continuous_toPoincareH n).measurable,
        show (fun a : HypAmbient n ↦ (ψ '' B).indicator (fun w ↦ f (poincareInvH w))
            (toPoincareH a)) = (toPoincareH ⁻¹' (ψ '' B)).indicator f by
          ext a; by_cases ha : toPoincareH a ∈ ψ '' B <;> simp [ha, poincareInvH_toPoincareH],
        setLIntegral_indicator (hψB_meas.preimage (continuous_toPoincareH n).measurable),
        show toPoincareH ⁻¹' (ψ '' B) ∩ poincareInvH '' S₀ = φH '' B by
          ext p; exact ⟨fun ⟨⟨y, hyB, hyEq⟩, _⟩ ↦ ⟨y, hyB, by
              rw [← poincareInvH_toPoincareH p, ← hyEq, hψ_eq y (hB_ball hyB),
                poincareInvH_toPoincareH]⟩,
            fun ⟨y, hyB, hp⟩ ↦ ⟨⟨y, hyB, by rw [← hp, hψ_eq y (hB_ball hyB)]⟩,
              ⟨ψ y, ⟨y, hB_sub hyB, rfl⟩, by
                rw [hψ_eq y (hB_ball hyB), poincareInvH_toPoincareH, hp]⟩⟩⟩]
    rw [hL, hμ₁_eq_μ₂, setLIntegral_withDensity_eq_setLIntegral_mul _ hwConf_meas hf_poinc_meas
      hψB_meas, Measure.restrict_restrict hψB_meas, inter_eq_left.mpr (image_mono hB_sub)]
    exact setLIntegral_congr_fun hψB_meas fun _ _ ↦ by simp [mul_comm]
  have harea := hψExt_lip.lintegral_image_eq_lintegral_normDet_fderiv_mul hB_meas
    (fun y₁ hy₁ y₂ hy₂ h ↦ hψ_inj (hB_ball hy₁) (hB_ball hy₂)
      (by rwa [← (hψExt_eq y₁ (hB_sub hy₁)).1, ← (hψExt_eq y₂ (hB_sub hy₂)).1]))
    (fun w ↦ f (poincareInvH w) * wConf w)
  rw [finrank_euclideanSpace_fin, show ψExt '' B = ψ '' B by
    ext w; exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, (hψExt_eq y (hB_sub hy)).1.symm.trans h⟩,
      fun ⟨y, hy, h⟩ ↦ ⟨y, hy, (hψExt_eq y (hB_sub hy)).1.trans h⟩⟩] at harea
  rw [hstep1, harea]; refine setLIntegral_congr_fun hB_meas fun y hyB ↦ ?_
  have hy1 := hB_ball hyB; have hEqy := hψExt_eq y (hB_sub hyB)
  rw [hEqy.1, hEqy.2, hψ_eq y hy1, poincareInvH_toPoincareH, mul_left_comm]
  congr 1; rw [← hψ_eq y hy1]
  have hx := TauCeti.mem_hyperboloid.mp (hφ_mem y hy1)
  have h1x : 0 < 1 + (φ y).1 := by linarith [hx.1]
  have hx_sq : (φ y).1 ^ 2 - ‖(φ y).2‖ ^ 2 = 1 := by
    have hm := hx.2; rw [TauCeti.minkowskiNormSq_def] at hm; exact hm
  have hconf_val : 2 / (1 - ‖ψ y‖ ^ 2) = 1 + (φ y).1 := by
    have hwn : ‖ψ y‖ ^ 2 = ‖(φ y).2‖ ^ 2 / (1 + (φ y).1) ^ 2 := by
      dsimp only [ψ]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1x.le), mul_pow, inv_pow, inv_mul_eq_div]
    rw [hwn, show 1 - ‖(φ y).2‖ ^ 2 / (1 + (φ y).1) ^ 2 = 2 / (1 + (φ y).1) by
      field_simp [h1x.ne']; linarith]; field_simp [h1x.ne']
  have hgram : ((1 + (φ y).1) ^ n * (fderiv ℝ ψ y).normDet) ^ 2 =
    lorentzGramDet (fderiv ℝ φ y) := by
    have h1 := LinearMap.normDet_sq_eq_det_gram
      (((1 + (φ y).1) • fderiv ℝ ψ y).toLinearMap) (EuclideanSpace.basisFun (Fin n) ℝ)
    rw [RCLike.ofReal_real_eq_id, id_eq] at h1
    have hsm : (((1 + (φ y).1) • fderiv ℝ ψ y).toLinearMap).normDet =
        (1 + (φ y).1) ^ n * (fderiv ℝ ψ y).normDet := by
      rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.normDet_smul, finrank_euclideanSpace_fin,
        Real.norm_of_nonneg h1x.le]
    rw [← hsm, h1, lorentzGramDet_def]; congr 1; ext i j
    simp only [Matrix.gram_apply, Matrix.of_apply, EuclideanSpace.basisFun_apply,
      ContinuousLinearMap.coe_coe]
    exact poincare_fderiv_inner_eq_lorentzForm hφd hφ_mem hy1 _ _
  dsimp only [wConf]
  rw [mul_comm, ← ENNReal.ofReal_mul (pow_nonneg (by rw [hconf_val]; exact h1x.le) n), hconf_val,
    ← hgram, Real.sqrt_sq (mul_nonneg (pow_nonneg h1x.le n) (fderiv ℝ ψ y).normDet_nonneg)]

/-- **Hausdorff area formula on hyperbolic charts (Bochner `setIntegral` form)**. -/
theorem setIntegral_image_hypChart {n : ℕ} {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hr₂₁ : r₂ < r₁)
    {φ : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    {φH : EuclideanSpace ℝ (Fin n) → HypAmbient n}
    (hφd : ContDiffOn ℝ ⊤ φ (Metric.ball 0 r₁)) (hφ_inj : InjOn φ (Metric.ball 0 r₁))
    (hφ_mem : ∀ y ∈ Metric.ball 0 r₁, φ y ∈ TauCeti.hyperboloid (EuclideanAmbient n))
    (hφH : ∀ y ∈ Metric.ball 0 r₁, (φH y).toHyperboloid.1 = φ y)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB_meas : MeasurableSet B)
    (hB_sub : B ⊆ Metric.closedBall 0 r₂) {g : HypAmbient n → ℝ} (hg_meas : Measurable g) :
    ∫ p in φH '' B, g p ∂(μHE[n] : Measure (HypAmbient n)) =
      ∫ y in B, g (φH y) * Real.sqrt (lorentzGramDet (fderiv ℝ φ y)) ∂volume := by
  have hB_ball : B ⊆ Metric.ball 0 r₁ := hB_sub.trans (Metric.closedBall_subset_ball hr₂₁)
  have hφH_cont : ContinuousOn φH B :=
    (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).isInducing.continuousOn_iff.mpr
      (((contDiff_snd.comp_contDiffOn hφd).continuousOn.mono hB_ball).congr fun y hy ↦ by
        simp only [Function.comp_apply, HyperbolicSpace.homeomorphEuclidean_apply,
          hφH y (hB_ball hy)])
  have hw_meas : Measurable (fun y ↦ Real.sqrt (lorentzGramDet (fderiv ℝ φ y))) := by
    have hfun : (fun y ↦ lorentzGramDet (fderiv ℝ φ y)) = fun y ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n,
          TauCeti.lorentzForm (fderiv ℝ φ y (EuclideanSpace.single (σ i) 1))
            (fderiv ℝ φ y (EuclideanSpace.single i 1)) := by
      ext y; rw [lorentzGramDet_def, Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
    have hfd := measurable_fderiv ℝ φ
    exact (hfun ▸ Finset.measurable_sum _ fun σ _ ↦ measurable_const.mul
      (Finset.measurable_prod _ fun i _ ↦ TauCeti.lorentzForm.continuous₂.measurable.comp
        (((ContinuousLinearMap.apply ℝ _ _).continuous.measurable.comp hfd).prodMk
          ((ContinuousLinearMap.apply ℝ _ _).continuous.measurable.comp hfd)))).sqrt
  exact setIntegral_eq_of_lintegral_eq hB_meas (hφH_cont.aemeasurable hB_meas)
    hw_meas.aemeasurable (fun _ _ ↦ Real.sqrt_nonneg _)
    (fun f hf ↦ lintegral_image_hypChart hr₂ hr₂₁ hφd hφ_inj hφ_mem hφH hB_meas hB_sub hf) hg_meas

/-- **Hausdorff area formula on unit-sphere target charts (`ENNReal` lintegral form)**. -/
theorem lintegral_image_sphereTarget {n : ℕ} {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hr₂₁ : r₂ < r₁)
    {θ : EuclideanSpace ℝ (Fin n) → EuclideanAmbient n}
    {θS : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanAmbient n) 1}
    (hθd : ContDiffOn ℝ ⊤ θ (Metric.ball 0 r₁)) (hθ_inj : InjOn θ (Metric.ball 0 r₁))
    (hθ_norm : ∀ y ∈ Metric.ball 0 r₁, ‖θ y‖ = 1)
    (hθS : ∀ y ∈ Metric.ball 0 r₁, (θS y : EuclideanAmbient n) = θ y)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB_meas : MeasurableSet B)
    (hB_sub : B ⊆ Metric.closedBall 0 r₂)
    {f : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ≥0∞} (_hf_meas : Measurable f) :
    ∫⁻ u in θS '' B, f u ∂(volume : Measure (EuclideanAmbient n)).toSphere =
      ∫⁻ y in B, f (θS y) * ENNReal.ofReal (fderiv ℝ θ y).normDet ∂volume := by
  classical
  have hB_ball : B ⊆ Metric.ball 0 r₁ := hB_sub.trans (Metric.closedBall_subset_ball hr₂₁)
  obtain ⟨θExt, Cθ, hθExt_lip, hθExt_eq⟩ := exists_lipschitz_ext_on_closedBall hr₂ hr₂₁ hθd
  let G : EuclideanAmbient n → ℝ≥0∞ := fun x ↦
    if hx : x ∈ Metric.sphere (0 : EuclideanAmbient n) 1 then f ⟨x, hx⟩ else 0
  have hθS_img : ((↑) : Metric.sphere (0 : EuclideanAmbient n) 1 → EuclideanAmbient n) ''
      (θS '' B) = θExt '' B := by
    ext x; constructor
    · rintro ⟨_, ⟨y, hyB, rfl⟩, rfl⟩
      exact ⟨y, hyB, (hθExt_eq y (hB_sub hyB)).1.trans (hθS y (hB_ball hyB)).symm⟩
    · rintro ⟨y, hyB, rfl⟩
      exact ⟨θS y, ⟨y, hyB, rfl⟩, (hθS y (hB_ball hyB)).trans (hθExt_eq y (hB_sub hyB)).1.symm⟩
  have hθS_meas : MeasurableSet (θS '' B) :=
    measurableSet_image_of_compact_injOn (isCompact_closedBall 0 r₂) hB_meas hB_sub
      (continuousOn_iff_continuous_domRestrict.mpr
        (((continuousOn_iff_continuous_domRestrict.mp
          (hθd.continuousOn.mono (Metric.closedBall_subset_ball hr₂₁))).congr fun y ↦
            (hθS y.1 (Metric.closedBall_subset_ball hr₂₁ y.2)).symm).subtype_mk _))
      (fun y₁ hy₁ y₂ hy₂ h ↦ hθ_inj (Metric.closedBall_subset_ball hr₂₁ hy₁)
        (Metric.closedBall_subset_ball hr₂₁ hy₂)
        (by rw [← hθS y₁ (Metric.closedBall_subset_ball hr₂₁ hy₁),
          ← hθS y₂ (Metric.closedBall_subset_ball hr₂₁ hy₂), h]))
  have hrest := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := EuclideanAmbient n)
  rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel] at hrest
  have hemb : MeasurableEmbedding ((↑) : Metric.sphere (0 : EuclideanAmbient n) 1 →
      EuclideanAmbient n) := MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  have hmap_eq : (μHE[n] : Measure (EuclideanAmbient n)).restrict (θExt '' B) =
      ((volume : Measure (EuclideanAmbient n)).toSphere.restrict (θS '' B)).map Subtype.val := by
    rw [← hθS_img, ← Measure.restrict_restrict_of_subset (by rintro _ ⟨u, _, rfl⟩; exact u.2),
      hrest]
    ext A hA
    rw [Measure.restrict_apply hA, Measure.map_apply hemb.measurable hA,
      Measure.map_apply hemb.measurable (hA.inter (hemb.measurableSet_image.mpr hθS_meas)),
      Measure.restrict_apply (hA.preimage hemb.measurable)]; congr 1; ext u; simp
  have harea := hθExt_lip.lintegral_image_eq_lintegral_normDet_fderiv_mul hB_meas
    (fun y₁ hy₁ y₂ hy₂ h ↦ hθ_inj (hB_ball hy₁) (hB_ball hy₂)
      (by rwa [← (hθExt_eq y₁ (hB_sub hy₁)).1, ← (hθExt_eq y₂ (hB_sub hy₂)).1])) G
  rw [finrank_euclideanSpace_fin] at harea
  rw [show ∫⁻ u in θS '' B, f u ∂(volume : Measure (EuclideanAmbient n)).toSphere =
      ∫⁻ x in θExt '' B, G x ∂μHE[n] by
    rw [hmap_eq, hemb.lintegral_map]; exact setLIntegral_congr_fun hθS_meas fun u _ ↦ by simp [G],
    harea]
  refine setLIntegral_congr_fun hB_meas fun y hyB ↦ ?_
  have hEqy := hθExt_eq y (hB_sub hyB)
  have hmemS : θ y ∈ Metric.sphere (0 : EuclideanAmbient n) 1 :=
    mem_sphere_zero_iff_norm.mpr (hθ_norm y (hB_ball hyB))
  rw [hEqy.1, hEqy.2, mul_comm]; congr 1
  simp only [G, hmemS, ↓reduceDIte]; exact congrArg f (Subtype.ext (hθS y (hB_ball hyB)).symm)

/-- **Hausdorff area formula on unit-sphere target charts (Bochner `setIntegral` form)**. -/
theorem setIntegral_image_sphereTarget {n : ℕ} {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hr₂₁ : r₂ < r₁)
    {θ : EuclideanSpace ℝ (Fin n) → EuclideanAmbient n}
    {θS : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanAmbient n) 1}
    (hθd : ContDiffOn ℝ ⊤ θ (Metric.ball 0 r₁)) (hθ_inj : InjOn θ (Metric.ball 0 r₁))
    (hθ_norm : ∀ y ∈ Metric.ball 0 r₁, ‖θ y‖ = 1)
    (hθS : ∀ y ∈ Metric.ball 0 r₁, (θS y : EuclideanAmbient n) = θ y)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB_meas : MeasurableSet B)
    (hB_sub : B ⊆ Metric.closedBall 0 r₂)
    {g : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ} (hg_meas : Measurable g) :
    ∫ u in θS '' B, g u ∂(volume : Measure (EuclideanAmbient n)).toSphere =
      ∫ y in B, g (θS y) * (fderiv ℝ θ y).normDet ∂volume := by
  have hB_ball : B ⊆ Metric.ball 0 r₁ := hB_sub.trans (Metric.closedBall_subset_ball hr₂₁)
  have hθS_cont : ContinuousOn θS B :=
    continuousOn_iff_continuous_domRestrict.mpr
      (((continuousOn_iff_continuous_domRestrict.mp (hθd.continuousOn.mono hB_ball)).congr
        fun y ↦ (hθS y.1 (hB_ball y.2)).symm).subtype_mk _)
  exact setIntegral_eq_of_lintegral_eq hB_meas (hθS_cont.aemeasurable hB_meas)
    (ContinuousLinearMap.continuous_normDet.measurable.comp (measurable_fderiv ℝ θ)).aemeasurable
    (fun y _ ↦ (fderiv ℝ θ y).normDet_nonneg)
    (fun f hf ↦ lintegral_image_sphereTarget hr₂ hr₂₁ hθd hθ_inj hθ_norm hθS hB_meas hB_sub hf)
    hg_meas


end PaperLib.SpaceForm

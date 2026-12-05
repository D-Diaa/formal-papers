module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetRegularity
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import Mathlib.Algebra.Polynomial.Derivative

import PaperLib.Analysis.Approximation.LegendreProjection
import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Multivariate Polynomial Gradients and Degree-Explicit Hypercube $hp$-Inverse Estimates

Develops multivariate polynomial gradient calculus on `EuclideanSpace ℝ (Fin d)` for
`Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p`, proves degree-explicit univariate Legendre
endpoint trace and Schmidt--Markov $L^2$ derivative $hp$-inverse inequalities on `(a, b)`, and
lifts them via coordinate-slice Fubini integration and polyhedral facet Hausdorff parameterization
to $d$-dimensional hypercube cells `PaperLib.PolytopalGalerkin.cubeCell`.

## Main definitions

* `PaperLib.PolytopalGalerkin.polyGrad`: Euclidean gradient vector field on
  `EuclideanSpace ℝ (Fin d)`.
* `PaperLib.PolytopalGalerkin.cubeCell`: open axis-aligned $d$-dimensional hypercube cell.
* `PaperLib.PolytopalGalerkin.cubeInvConst`, `PaperLib.PolytopalGalerkin.cubeTraceConst`:
  explicit dimensional constants $3\sqrt{2}\,d$ and $8 d \sqrt{d}$.

## Main results

* `PaperLib.PolytopalGalerkin.contDiff_of_mem_polyFunSubmodule`,
  `PaperLib.PolytopalGalerkin.inner_polyGrad`,
  `PaperLib.PolytopalGalerkin.norm_polyGrad_sq`,
  `PaperLib.PolytopalGalerkin.fderiv_apply_mem_polyFunSubmodule`,
  `PaperLib.PolytopalGalerkin.eq_const_of_polyGrad_eq_zero_on_isOpen`,
  `PaperLib.PolytopalGalerkin.exists_univariate_slice_of_mem_polyFunSubmodule`.
* `PaperLib.PolytopalGalerkin.eval_endpoints_sq_le_setIntegral_Ioo`,
  `PaperLib.PolytopalGalerkin.setIntegral_Ioo_derivative_sq_le`.
* `PaperLib.PolytopalGalerkin.diam_cubeCell`,
  `PaperLib.PolytopalGalerkin.sqrt_setIntegral_cubeCell_norm_polyGrad_sq_le`,
  `PaperLib.PolytopalGalerkin.setIntegral_frontier_cubeCell_sq_le`,
  `PaperLib.PolytopalGalerkin.exists_cubeCell_hp_inverse_sharpness`.

## References

* J. C. Mason and D. C. Handscomb, *Chebyshev Polynomials*, Chapman & Hall/CRC, Boca Raton, FL,
  2002. DOI `10.1201/9781420036114`.
* Susanne C. Brenner and Ridgway Scott, *The Mathematical Theory of Finite Element Methods*,
  Springer, New York, 2007. DOI `10.1007/978-0-387-75934-0`.
* Andrea Cangiani, Emmanuil H. Georgoulis, and Paul Houston, *$hp$-Version discontinuous Galerkin
  methods on polygonal and polyhedral meshes*, Mathematical Models and Methods in Applied Sciences
  24 (2014), no. 10, 2009–2041. DOI `10.1142/s0218202514500146`.
-/

public section

namespace PaperLib.PolytopalGalerkin

open MeasureTheory Metric Set
open scoped ENNReal Polynomial RealInnerProductSpace

/-! ### 1. Multivariate Polynomial Gradient and Coordinate Slices -/

section PolyGradDefs
variable {d : ℕ}

/-- Euclidean gradient vector field assembled from coordinate directional Fréchet derivatives. -/
@[expose] noncomputable def polyGrad (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin d, fderiv ℝ f x (EuclideanSpace.single i 1) • EuclideanSpace.single i 1

/-- Explicit coordinate-sum definition of `PaperLib.PolytopalGalerkin.polyGrad`. -/
theorem polyGrad_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    polyGrad f x =
      ∑ i : Fin d, fderiv ℝ f x (EuclideanSpace.single i 1) • EuclideanSpace.single i 1 := rfl

@[simp, grind =] theorem polyGrad_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    polyGrad f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rw [polyGrad_def]
  change (∑ j : Fin d, fderiv ℝ f x (EuclideanSpace.single j 1) •
    EuclideanSpace.single j 1).ofLp i = _; simp [Pi.single_apply]

@[simp, grind =] theorem inner_polyGrad_single (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ⟪polyGrad f x, EuclideanSpace.single i 1⟫ = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rw [EuclideanSpace.inner_single_right]; simp

@[simp, grind =] theorem inner_single_polyGrad (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ⟪EuclideanSpace.single i 1, polyGrad f x⟫ = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rw [real_inner_comm, inner_polyGrad_single]

/-- At any differentiable point `x`, `polyGrad f x` represents `fderiv ℝ f x`. -/
@[simp, grind =] theorem inner_polyGrad_eq_fderiv {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (ω : EuclideanSpace ℝ (Fin d)) : ⟪polyGrad f x, ω⟫ = fderiv ℝ f x ω := by
  have hω : ω = ∑ i : Fin d, ω i • EuclideanSpace.single i 1 := by ext j; simp [Pi.single_apply]
  have hx0 : x + (0 : ℝ) • ω = x := by simp
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • ω) := hx0.symm ▸ hf.hasFDerivAt
  have hd1 := hf0.comp_hasDerivAt (0 : ℝ) (((hasDerivAt_id' (0 : ℝ)).smul_const ω).const_add x)
  have hg2 : HasDerivAt (fun t : ℝ ↦ x + t • ω)
      ((1 : ℝ) • ∑ i : Fin d, ω i • EuclideanSpace.single i 1) 0 := by
    rw [← hω]; exact ((hasDerivAt_id' (0 : ℝ)).smul_const ω).const_add x
  have hu := hd1.unique (hf0.comp_hasDerivAt (0 : ℝ) hg2)
  simp only [one_smul, map_sum, map_smul, smul_eq_mul] at hu; rw [hu, polyGrad_def, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [real_inner_smul_left, EuclideanSpace.inner_single_left]; simp [mul_comm]
end PolyGradDefs

section PolyGradSubmodule
variable {d p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Every `f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p` is smooth ($C^\infty$). -/
@[fun_prop] theorem contDiff_of_mem_polyFunSubmodule
    (hf : f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p) : ContDiff ℝ (⊤ : ℕ∞) f :=
  (FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule hf).contDiff

/-- Left Riesz representation of `fderiv ℝ f x` by `polyGrad f x` on `Module.polyFunSubmodule`. -/
theorem inner_polyGrad (hf : f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p)
    {x ω : EuclideanSpace ℝ (Fin d)} : ⟪polyGrad f x, ω⟫ = fderiv ℝ f x ω :=
  inner_polyGrad_eq_fderiv
    ((FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hf).1 x) ω

/-- Right Riesz representation of `fderiv ℝ f x` by `polyGrad f x` on `Module.polyFunSubmodule`. -/
theorem inner_polyGrad_right (hf : f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p)
    {x ω : EuclideanSpace ℝ (Fin d)} : ⟪ω, polyGrad f x⟫ = fderiv ℝ f x ω := by
  rw [real_inner_comm, inner_polyGrad hf]

/-- Coordinate sum formula for `‖polyGrad f x‖ ^ 2` on `Module.polyFunSubmodule`. -/
theorem norm_polyGrad_sq (hf : f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖polyGrad f x‖ ^ 2 = ∑ i : Fin d, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_polyGrad hf, polyGrad_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, sq]

private lemma pderiv_mem_restrictTotalDegree {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p) (j : Fin d) :
    MvPolynomial.pderiv j P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p := by
  rw [MvPolynomial.mem_restrictTotalDegree] at hP ⊢; rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs ↦ ?_
  have hne := MvPolynomial.coeff_pderiv P s ▸ MvPolynomial.mem_support_iff.mp hs
  have hsup := Finset.le_sup (f := fun m : Fin d →₀ ℕ ↦ m.sum fun _ e ↦ e)
    (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
  rw [show s.sum (fun _ e ↦ e) ≤ p ↔ _ from Iff.rfl]
  exact (by rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; exact Nat.le_add_right _ _
    : (s.sum fun _ e ↦ e) ≤ (s + Finsupp.single j 1).sum (fun _ e ↦ e)).trans (hsup.trans hP)

private lemma hasFDerivAt_eval_mvPolynomial (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp P)
      (∑ j : Fin d, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j P) •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.pderiv_C] using hasFDerivAt_const a x
  | add P Q hP hQ =>
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp (P + Q)) =
      (fun y ↦ MvPolynomial.eval y.ofLp P) + (fun y ↦ MvPolynomial.eval y.ofLp Q) by ext y; simp]
    refine (hP.add hQ).congr_fderiv ?_; ext v
    simp [add_apply, sum_apply, smul_apply, add_mul, Finset.sum_add_distrib]
  | mul_X P i hP =>
    have hmul := hP.mul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp (P * MvPolynomial.X i))
      = fun y ↦ MvPolynomial.eval y.ofLp P *
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) y by ext y; simp]
    refine hmul.congr_fderiv ?_; ext v
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul, MvPolynomial.eval_X]
    change MvPolynomial.eval x.ofLp P * v.ofLp i +
        x.ofLp i * ∑ j : Fin d, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j P) * v.ofLp j =
      ∑ j : Fin d, (MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j P) * x.ofLp i +
        MvPolynomial.eval x.ofLp P * MvPolynomial.eval x.ofLp (if i = j then 1 else 0)) * v.ofLp j
    have hsplit : ∑ j : Fin d, (MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j P) * x.ofLp i +
          MvPolynomial.eval x.ofLp P * MvPolynomial.eval x.ofLp (if i = j then 1 else 0)) * v.ofLp j
        = x.ofLp i * (∑ j : Fin d, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j P) * v.ofLp j) +
          ∑ j : Fin d, (if i = j then MvPolynomial.eval x.ofLp P * v.ofLp j else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp <;> ring
    rw [hsplit, Finset.sum_ite_eq Finset.univ i]; simp [add_comm]

/-- Directional Fréchet derivatives preserve `Module.polyFunSubmodule`. -/
theorem fderiv_apply_mem_polyFunSubmodule
    (hf : f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p)
    (ω : EuclideanSpace ℝ (Fin d)) :
    (fun x ↦ fderiv ℝ f x ω) ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p := by
  obtain ⟨P, hP, hfP⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hf
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨∑ j : Fin d, ω j • MvPolynomial.pderiv j P,
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (ω j) (pderiv_mem_restrictTotalDegree hP j),
    fun x ↦ ?_⟩
  rw [funext hfP, (hasFDerivAt_eval_mvPolynomial P x).fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul, map_sum, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.eval_C]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Each coordinate component of `polyGrad f` lies in `Module.polyFunSubmodule`. -/
theorem polyGrad_coord_mem_polyFunSubmodule
    (hf : f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p) (i : Fin d) :
    (fun x ↦ ⟪polyGrad f x, EuclideanSpace.single i 1⟫) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p := by
  rw [show (fun x ↦ ⟪polyGrad f x, EuclideanSpace.single i 1⟫) =
    fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) from funext fun x ↦
      inner_polyGrad_single f x i]
  exact fderiv_apply_mem_polyFunSubmodule hf (EuclideanSpace.single i 1)

/-- **Constant rigidity on nonempty open sets**: if `polyGrad f` vanishes on a nonempty open set,
then `f ∈ Module.polyFunSubmodule` is globally constant on `EuclideanSpace ℝ (Fin d)`. -/
theorem eq_const_of_polyGrad_eq_zero_on_isOpen
    (hf : f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_open : IsOpen K) (hK_ne : K.Nonempty)
    (hgrad : ∀ x ∈ K, polyGrad f x = 0) : ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), f x = c := by
  have hint : (interior K).Nonempty := hK_open.interior_eq.symm ▸ hK_ne
  have hcoord_zero : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      fderiv ℝ f x (EuclideanSpace.single i 1) = 0 := fun i x ↦ by
    have hgi : (fun y ↦ ⟪polyGrad f y, EuclideanSpace.single i 1⟫) = 0 :=
      FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hint
        (polyGrad_coord_mem_polyFunSubmodule hf i) fun y hy ↦ by simp [hgrad y hy]
    simpa using congrFun hgi x
  have hfderiv_zero : ∀ x : EuclideanSpace ℝ (Fin d), fderiv ℝ f x = 0 := fun x ↦ by
    ext ω; rw [← inner_polyGrad hf, polyGrad_def]; simp [hcoord_zero]
  exact ⟨f 0, fun x ↦ is_const_of_fderiv_eq_zero
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hf).1
    hfderiv_zero x 0⟩

private lemma eval_aeval_mvPolynomial (σ : Fin d → ℝ[X]) (P : MvPolynomial (Fin d) ℝ) (t : ℝ) :
    (MvPolynomial.aeval σ P).eval t = MvPolynomial.eval (fun j ↦ (σ j).eval t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j hP => simp [hP]

/-- **Univariate polynomial coordinate slice** along `t ↦ WithLp.toLp 2 (Function.update y i t)`. -/
theorem exists_univariate_slice_of_mem_polyFunSubmodule
    (hf : f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p) (y : Fin d → ℝ) (i : Fin d) :
    ∃ q : ℝ[X], q.natDegree ≤ p ∧
      (∀ t : ℝ, f (WithLp.toLp 2 (Function.update y i t)) = q.eval t) ∧
      (∀ t : ℝ, fderiv ℝ f (WithLp.toLp 2 (Function.update y i t))
        (EuclideanSpace.single i 1) = q.derivative.eval t) := by
  obtain ⟨P, hP, hfP⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hf
  let σ : Fin d → ℝ[X] := Function.update (fun j ↦ Polynomial.C (y j)) i Polynomial.X
  let q : ℝ[X] := MvPolynomial.aeval σ P
  have hσ_deg : ∀ j : Fin d, (σ j).natDegree ≤ 1 := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp [σ]
    · rw [show σ j = Polynomial.C (y j) from Function.update_of_ne hji _ _]; simp
  have hq_deg : q.natDegree ≤ p := by
    rw [MvPolynomial.mem_restrictTotalDegree] at hP; dsimp only [q]; rw [P.as_sum, map_sum]
    refine Finset.sum_induction _ (fun r : ℝ[X] ↦ r.natDegree ≤ p)
      (fun a b ha hb ↦ (Polynomial.natDegree_add_le a b).trans (max_le ha hb)) (by simp)
      fun s hs ↦ ?_
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_; rw [Finsupp.prod]
    refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun j _ ↦
      (Polynomial.natDegree_pow_le.trans
        (Nat.mul_le_mul_left (s j) (hσ_deg j))).trans_eq (Nat.mul_one _)).trans ?_)
    exact (Finset.le_sup (f := fun m : Fin d →₀ ℕ ↦ m.sum fun _ e ↦ e) hs).trans hP
  have hval : ∀ t : ℝ, f (WithLp.toLp 2 (Function.update y i t)) = q.eval t := fun t ↦ by
    rw [hfP, eval_aeval_mvPolynomial, show (WithLp.toLp 2 (Function.update y i t)).ofLp =
        fun j ↦ (σ j).eval t by
      ext j; change Function.update y i t j = (σ j).eval t
      by_cases hji : j = i
      · subst hji; simp [σ]
      · rw [Function.update_of_ne hji,
          show σ j = Polynomial.C (y j) from Function.update_of_ne hji _ _]; simp]
  refine ⟨q, hq_deg, hval, fun t ↦ ?_⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ WithLp.toLp 2 (Function.update y i s)
  have hγ_eq : ∀ s : ℝ, γ s = γ 0 + s • EuclideanSpace.single i 1 := fun s ↦ by
    ext j; change Function.update y i s j =
      Function.update y i 0 j + s * (EuclideanSpace.single i (1 : ℝ)).ofLp j
    by_cases hji : j = i
    · subst hji; simp
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]; simp [hji]
  have hγ_deriv : HasDerivAt γ (EuclideanSpace.single i 1) t := by
    rw [funext hγ_eq]
    simpa using ((hasDerivAt_id' t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add (γ 0)
  have hd1 := ((FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hf).1
    (γ t)).hasFDerivAt.comp_hasDerivAt t hγ_deriv
  rw [show f ∘ γ = fun s ↦ q.eval s from funext hval] at hd1; exact hd1.unique (q.hasDerivAt t)
end PolyGradSubmodule

/-! ### 2. Degree-Explicit Univariate Legendre $hp$-Inverse Estimates -/

section UnivariateInverse
private lemma sum_range_two_mul_add_one (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1) = (n : ℝ) ^ 2 := by
  induction n with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma intervalIntegral_eq_setIntegral_Ioo {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ t in a..b, g t = ∫ t in Set.Ioo a b, g t := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma degree_lt_succ_of_natDegree_le {p : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ p) :
    q.degree < ((p + 1 : ℕ) : WithBot ℕ) := by
  by_cases hq0 : q = 0 <;> [simp [hq0];
    (rw [Polynomial.degree_eq_natDegree hq0, Nat.cast_lt]; omega)]

private lemma natDegree_comp_linear_le {p : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ p) (α β : ℝ) :
    (q.comp (Polynomial.C α * Polynomial.X + Polynomial.C β)).natDegree ≤ p :=
  Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul hq
    ((Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
      ((Polynomial.natDegree_C β).trans_le zero_le_one)))).trans_eq (Nat.mul_one p))

private lemma intervalIntegral_sq_finset_sum_of_ortho {a b : ℝ} (φ : ℕ → ℝ → ℝ)
    (hcont : ∀ k, Continuous (φ k)) (horth : ∀ j k, j ≠ k → ∫ t in a..b, φ j t * φ k t = 0)
    (n : ℕ) (c : ℕ → ℝ) : ∫ t in a..b, (∑ k ∈ Finset.range n, c k * φ k t) ^ 2 =
      ∑ k ∈ Finset.range n, (c k) ^ 2 * ∫ t in a..b, (φ k t) ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    let u : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range m, c k * φ k t
    let w : ℝ → ℝ := fun t ↦ c m * φ m t
    have hu_cont : Continuous u := continuous_finsetSum _ fun k _ ↦ continuous_const.mul (hcont k)
    have hw_cont : Continuous w := continuous_const.mul (hcont m)
    have huw0 : ∫ t in a..b, u t * w t = 0 := by
      rw [show (fun t ↦ u t * w t) = fun t ↦ ∑ k ∈ Finset.range m, (c k * c m) * (φ k t * φ m t) by
        ext t; dsimp only [u, w]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        intervalIntegral.integral_finsetSum fun k _ ↦
          (by fun_prop : Continuous fun t ↦ (c k * c m) * (φ k t * φ m t)).intervalIntegrable a b]
      exact Finset.sum_eq_zero fun k hk ↦ by
        rw [intervalIntegral.integral_const_mul, horth k m (Finset.mem_range.mp hk).ne, mul_zero]
    have hu2 := (by fun_prop : Continuous fun t ↦ (u t) ^ 2).intervalIntegrable (μ := volume) a b
    have hw2 := (by fun_prop : Continuous fun t ↦ (w t) ^ 2).intervalIntegrable (μ := volume) a b
    have huw := (by fun_prop : Continuous fun t ↦ 2 * (u t * w t)).intervalIntegrable
      (μ := volume) a b
    rw [show (fun t ↦ (∑ k ∈ Finset.range (m + 1), c k * φ k t) ^ 2) =
        fun t ↦ ((u t) ^ 2 + (w t) ^ 2) + 2 * (u t * w t) by
      ext t; rw [Finset.sum_range_succ]; dsimp only [u, w]; ring,
      intervalIntegral.integral_add (hu2.add hw2) huw, intervalIntegral.integral_add hu2 hw2,
      intervalIntegral.integral_const_mul, huw0, mul_zero, add_zero, ih, Finset.sum_range_succ,
      show (fun t ↦ (w t) ^ 2) = fun t ↦ (c m) ^ 2 * (φ m t) ^ 2 by ext t; dsimp [w]; ring,
      intervalIntegral.integral_const_mul]

private lemma integral_sq_sum_shiftedLegendreOrthonormal (n : ℕ) (c : ℕ → ℝ) :
    ∫ s in (0 : ℝ)..1,
      (∑ k ∈ Finset.range n, c k * Polynomial.shiftedLegendreOrthonormal k s) ^ 2 =
        ∑ k ∈ Finset.range n, (c k) ^ 2 := by
  rw [intervalIntegral_sq_finset_sum_of_ortho Polynomial.shiftedLegendreOrthonormal
    Polynomial.continuous_shiftedLegendreOrthonormal
    (fun j k hjk ↦ by rw [Polynomial.integral_shiftedLegendreOrthonormal_mul]; simp [hjk])]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 := Polynomial.integral_shiftedLegendreOrthonormal_mul k k
  simp only [↓reduceIte, ← sq] at h1; rw [h1, mul_one]

/-- **Univariate Legendre endpoint trace $hp$-inverse inequality** on `(a, b)` (`a < b`, `1 ≤ p`).
-/
theorem eval_endpoints_sq_le_setIntegral_Ioo {p : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ p)
    {a b : ℝ} (hab : a < b) (hp : 1 ≤ p) : (q.eval a) ^ 2 + (q.eval b) ^ 2 ≤
      (8 * (p : ℝ) ^ 2 / (b - a)) * ∫ t in Set.Ioo a b, (q.eval t) ^ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let r : ℝ[X] := q.comp (Polynomial.C (b - a) * Polynomial.X + Polynomial.C a)
  obtain ⟨c, hrc⟩ := Polynomial.exists_eq_sum_shiftedLegendreOrthonormal
    (degree_lt_succ_of_natDegree_le (natDegree_comp_linear_le hq (b - a) a))
  have hr_eval : ∀ s : ℝ, r.eval s = q.eval ((b - a) * s + a) := fun s ↦ by simp [r]
  have hparseval : ∫ s in (0 : ℝ)..1, (r.eval s) ^ 2 = ∑ k ∈ Finset.range (p + 1), (c k) ^ 2 := by
    rw [show (fun s : ℝ ↦ (r.eval s) ^ 2) =
      fun s ↦ (∑ k ∈ Finset.range (p + 1), c k * Polynomial.shiftedLegendreOrthonormal k s) ^ 2 by
      ext s; rw [hrc]]; exact integral_sq_sum_shiftedLegendreOrthonormal (p + 1) c
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (r.eval s) ^ 2 ≤ ((p : ℝ) + 1) ^ 2 * ∑ k ∈ Finset.range (p + 1), (c k) ^ 2 := by
    intro s hs; rw [hrc s]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (p + 1)) c
      (fun k ↦ Polynomial.shiftedLegendreOrthonormal k s)
    have hphi : ∑ k ∈ Finset.range (p + 1), (Polynomial.shiftedLegendreOrthonormal k s) ^ 2 ≤
        ((p : ℝ) + 1) ^ 2 := by
      refine (Finset.sum_le_sum (g := fun k : ℕ ↦ 2 * (k : ℝ) + 1) fun k _ ↦ ?_).trans_eq
        (by simpa [Nat.cast_add, Nat.cast_one] using sum_range_two_mul_add_one (p + 1))
      have habs := Polynomial.abs_shiftedLegendreOrthonormal_le k hs
      have hsq := sq_le_sq.mpr (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)] :
        |Polynomial.shiftedLegendreOrthonormal k s| ≤ |Real.sqrt (2 * (k : ℝ) + 1)|)
      rwa [Real.sq_sqrt (by positivity)] at hsq
    exact (hcs.trans (mul_le_mul_of_nonneg_left hphi
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).trans_eq (mul_comm _ _)
  have h0 : (q.eval a) ^ 2 ≤ ((p : ℝ) + 1) ^ 2 * ∑ k ∈ Finset.range (p + 1), (c k) ^ 2 := by
    simpa [hr_eval] using hpt 0 ⟨le_rfl, zero_le_one⟩
  have h1 : (q.eval b) ^ 2 ≤ ((p : ℝ) + 1) ^ 2 * ∑ k ∈ Finset.range (p + 1), (c k) ^ 2 := by
    have h1' := hpt 1 ⟨zero_le_one, le_rfl⟩; rw [hr_eval] at h1'; ring_nf at h1' ⊢; exact h1'
  have hp_real : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
  have hp_bound : 2 * ((p : ℝ) + 1) ^ 2 ≤ 8 * (p : ℝ) ^ 2 := by nlinarith
  have hchange : (b - a) * ∫ s in (0 : ℝ)..1, (r.eval s) ^ 2 =
      ∫ t in Set.Ioo a b, (q.eval t) ^ 2 := by
    simp_rw [hr_eval]
    have hcomp := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (fun t ↦ (q.eval t) ^ 2) hba.ne' a
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hcomp
    rw [hcomp, mul_inv_cancel_left₀ hba.ne', intervalIntegral_eq_setIntegral_Ioo hab.le]
  calc (q.eval a) ^ 2 + (q.eval b) ^ 2
      ≤ 2 * ((p : ℝ) + 1) ^ 2 * ∑ k ∈ Finset.range (p + 1), (c k) ^ 2 := by linarith
    _ ≤ 8 * (p : ℝ) ^ 2 * ∑ k ∈ Finset.range (p + 1), (c k) ^ 2 :=
        mul_le_mul_of_nonneg_right hp_bound (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = (8 * (p : ℝ) ^ 2 / (b - a)) * ∫ t in Set.Ioo a b, (q.eval t) ^ 2 := by
        rw [← hchange, ← hparseval]; field_simp [hba.ne']

private lemma derivative_legendre_eq_sum (k : ℕ) : (Polynomial.legendre k).derivative =
    ∑ j ∈ Finset.range k,
      if (k - j) % 2 = 1 then Polynomial.C (2 * (j : ℝ) + 1) * Polynomial.legendre j else 0 := by
  induction k using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | n <;> [simp; simp; skip]
    rw [sub_eq_iff_eq_add'.mp (Polynomial.derivative_legendre_succ_two_sub n),
      ih n (by omega), Finset.sum_range_succ, Finset.sum_range_succ]
    have hmod_n : (n + 2 - n) % 2 = 0 := by omega
    have hmod_succ : (n + 2 - (n + 1)) % 2 = 1 := by omega
    simp only [hmod_n, zero_ne_one, ↓reduceIte, add_zero, hmod_succ, Nat.cast_add, Nat.cast_one]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn := Finset.mem_range.mp hj; rw [show (n + 2 - j) % 2 = (n - j) % 2 by omega]
    · congr 1; ring_nf

private lemma integral_sq_sum_legendre (n : ℕ) (c : ℕ → ℝ) :
    ∫ ξ in (-1 : ℝ)..1,
      (∑ k ∈ Finset.range n, Polynomial.C (c k) * Polynomial.legendre k).eval ξ ^ 2 =
        ∑ k ∈ Finset.range n, (c k) ^ 2 * (2 / (2 * (k : ℝ) + 1)) := by
  rw [show (fun ξ : ℝ ↦ (∑ k ∈ Finset.range n, Polynomial.C (c k) * Polynomial.legendre k).eval ξ
      ^ 2) = fun ξ ↦ (∑ k ∈ Finset.range n, c k * (Polynomial.legendre k).eval ξ) ^ 2 by
    ext ξ; congr 1
    simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] using
      map_sum (Polynomial.evalRingHom ξ)
        (fun k ↦ Polynomial.C (c k) * Polynomial.legendre k) (Finset.range n),
    intervalIntegral_sq_finset_sum_of_ortho (fun k ξ ↦ (Polynomial.legendre k).eval ξ)
      (fun k ↦ (Polynomial.legendre k).continuous)
      (fun j k hjk ↦ by rw [Polynomial.integral_legendre_mul_legendre]; simp [hjk])]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 := Polynomial.integral_legendre_mul_legendre k k
  simp only [↓reduceIte, ← sq] at h1; rw [h1]

private lemma integral_legendre_derivative_sq_le_ref {p : ℕ} {u : ℝ[X]} (hu : u.natDegree ≤ p)
    (hp : 1 ≤ p) : ∫ ξ in (-1 : ℝ)..1, (u.derivative.eval ξ) ^ 2 ≤
      (9 / 2 : ℝ) * (p : ℝ) ^ 4 * ∫ ξ in (-1 : ℝ)..1, (u.eval ξ) ^ 2 := by
  obtain ⟨c, huc⟩ := Polynomial.exists_eq_sum_legendre (degree_lt_succ_of_natDegree_le hu)
  let δ : ℕ → ℕ → ℝ := fun j k ↦ if j < k ∧ (k - j) % 2 = 1 then 1 else 0
  let d : ℕ → ℝ := fun j ↦ (2 * (j : ℝ) + 1) * ∑ k ∈ Finset.range (p + 1), δ j k * c k
  have hu_deriv : u.derivative =
      ∑ j ∈ Finset.range p, Polynomial.C (d j) * Polynomial.legendre j := by
    rw [huc, map_sum]
    have hterm : ∀ k ∈ Finset.range (p + 1), (Polynomial.C (c k) * Polynomial.legendre k).derivative
        = ∑ j ∈ Finset.range p, Polynomial.C ((2 * (j : ℝ) + 1) * (δ j k * c k)) *
            Polynomial.legendre j := fun k hk ↦ by
      have hkp : k < p + 1 := Finset.mem_range.mp hk
      rw [Polynomial.derivative_C_mul, derivative_legendre_eq_sum, Finset.mul_sum,
        show ∑ j ∈ Finset.range k, Polynomial.C (c k) *
            (if (k - j) % 2 = 1 then Polynomial.C (2 * (j : ℝ) + 1) * Polynomial.legendre j else 0)
          = ∑ j ∈ Finset.range k,
              Polynomial.C ((2 * (j : ℝ) + 1) * (δ j k * c k)) * Polynomial.legendre j from
          Finset.sum_congr rfl fun j hj ↦ by
            have hjk : j < k := Finset.mem_range.mp hj; dsimp only [δ]
            by_cases hmod : (k - j) % 2 = 1
            · simp only [hjk, hmod, and_self, ↓reduceIte, one_mul, ← mul_assoc, ← map_mul]
              congr 2; ring
            · simp [hjk, hmod]]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hjk ↦ ?_
      rw [show δ j k = 0 by simp [δ, show ¬ j < k from fun h ↦ hjk (Finset.mem_range.mpr h)]]; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [d]; rw [Finset.mul_sum, map_sum,
      Finset.sum_mul]
  set I : ℝ := ∑ k ∈ Finset.range (p + 1), (c k) ^ 2 * (2 / (2 * (k : ℝ) + 1))
  have hI_u : ∫ ξ in (-1 : ℝ)..1, (u.eval ξ) ^ 2 = I := by
    conv_lhs => rw [huc]
    exact integral_sq_sum_legendre (p + 1) c
  have hI_nn : 0 ≤ I := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (by positivity)
  have hj_bound : ∀ j ∈ Finset.range p, (d j) ^ 2 * (2 / (2 * (j : ℝ) + 1)) ≤
      (2 * (j : ℝ) + 1) * (((p : ℝ) + 1) ^ 2 * I) := fun j _ ↦ by
    have hj_pos : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
    have hrewrite : ∀ k : ℕ, δ j k * c k = (c k * Real.sqrt (2 / (2 * (k : ℝ) + 1))) *
        (δ j k * Real.sqrt ((2 * (k : ℝ) + 1) / 2)) := fun k ↦ by
      have hk_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
      have hw : Real.sqrt (2 / (2 * (k : ℝ) + 1)) * Real.sqrt ((2 * (k : ℝ) + 1) / 2) = 1 := by
        rw [← Real.sqrt_mul (by positivity),
          show 2 / (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) + 1) / 2) = 1 by field_simp [hk_pos.ne'],
          Real.sqrt_one]
      linear_combination -(δ j k * c k) * hw
    have hcs : (∑ k ∈ Finset.range (p + 1), δ j k * c k) ^ 2 ≤ I * (((p : ℝ) + 1) ^ 2 / 2) := by
      simp_rw [hrewrite]
      refine (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (p + 1))
        (fun k ↦ c k * Real.sqrt (2 / (2 * (k : ℝ) + 1)))
        (fun k ↦ δ j k * Real.sqrt ((2 * (k : ℝ) + 1) / 2))).trans ?_
      rw [show ∑ k ∈ Finset.range (p + 1), (c k * Real.sqrt (2 / (2 * (k : ℝ) + 1))) ^ 2 = I from
        Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (by positivity)]]
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (g := fun k : ℕ ↦ (2 * (k : ℝ) + 1) / 2)
        fun k _ ↦ ?_).trans_eq ?_) hI_nn
      · rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hδ_le : (δ j k) ^ 2 ≤ 1 := by dsimp only [δ]; split_ifs <;> norm_num
        exact (mul_le_mul_of_nonneg_right hδ_le (by positivity)).trans_eq (one_mul _)
      · rw [← Finset.sum_div]; congr 1
        simpa [Nat.cast_add, Nat.cast_one] using sum_range_two_mul_add_one (p + 1)
    rw [show (d j) ^ 2 * (2 / (2 * (j : ℝ) + 1)) =
      2 * (2 * (j : ℝ) + 1) * (∑ k ∈ Finset.range (p + 1), δ j k * c k) ^ 2 by
      dsimp only [d]; field_simp [hj_pos.ne']]
    linarith [mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 * (2 * (j : ℝ) + 1) by positivity)]
  rw [hu_deriv, integral_sq_sum_legendre p d, hI_u]
  have hp_real : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
  have hp_deg : (p : ℝ) ^ 2 * ((p : ℝ) + 1) ^ 2 ≤ (9 / 2 : ℝ) * (p : ℝ) ^ 4 :=
    (mul_le_mul_of_nonneg_left (show ((p : ℝ) + 1) ^ 2 ≤ (9 / 2 : ℝ) * (p : ℝ) ^ 2 by nlinarith)
      (sq_nonneg _)).trans_eq (by ring)
  calc ∑ j ∈ Finset.range p, (d j) ^ 2 * (2 / (2 * (j : ℝ) + 1))
      ≤ ∑ j ∈ Finset.range p, (2 * (j : ℝ) + 1) * (((p : ℝ) + 1) ^ 2 * I) :=
        Finset.sum_le_sum hj_bound
    _ = (p : ℝ) ^ 2 * ((p : ℝ) + 1) ^ 2 * I := by
        rw [← Finset.sum_mul, sum_range_two_mul_add_one]; ring
    _ ≤ (9 / 2 : ℝ) * (p : ℝ) ^ 4 * I := mul_le_mul_of_nonneg_right hp_deg hI_nn

/-- **Schmidt--Markov univariate $L^2$ derivative $hp$-inverse inequality** on `(a, b)`. -/
theorem setIntegral_Ioo_derivative_sq_le {p : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ p)
    {a b : ℝ} (hab : a < b) (hp : 1 ≤ p) : ∫ t in Set.Ioo a b, (q.derivative.eval t) ^ 2 ≤
      (18 * (p : ℝ) ^ 4 / (b - a) ^ 2) * ∫ t in Set.Ioo a b, (q.eval t) ^ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set α : ℝ := (b - a) / 2; set β : ℝ := (a + b) / 2
  have hα : 0 < α := by dsimp only [α]; positivity
  let u : ℝ[X] := q.comp (Polynomial.C α * Polynomial.X + Polynomial.C β)
  have hu_eval : ∀ ξ : ℝ, u.eval ξ = q.eval (α * ξ + β) := fun ξ ↦ by simp [u]
  have hu_deriv_eval : ∀ ξ : ℝ, u.derivative.eval ξ = α * q.derivative.eval (α * ξ + β) := by
    intro ξ; have hd1 : HasDerivAt ((fun x : ℝ ↦ q.eval x) ∘ (fun s : ℝ ↦ α * s + β))
      (u.derivative.eval ξ) ξ := (funext hu_eval : (fun s : ℝ ↦ u.eval s) =
        (fun x : ℝ ↦ q.eval x) ∘ (fun s : ℝ ↦ α * s + β)) ▸ u.hasDerivAt ξ
    linarith [hd1.unique ((q.hasDerivAt (α * ξ + β)).comp ξ
      (((hasDerivAt_id' ξ).const_mul α).add_const β))]
  have hlo : α * (-1 : ℝ) + β = a := by dsimp only [α, β]; ring
  have hhi : α * (1 : ℝ) + β = b := by dsimp only [α, β]; ring
  have hchg_val : ∫ t in Set.Ioo a b, (q.eval t) ^ 2 = α * ∫ ξ in (-1 : ℝ)..1, (u.eval ξ) ^ 2 := by
    rw [← intervalIntegral_eq_setIntegral_Ioo hab.le]
    have hcomp := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
      (fun t ↦ (q.eval t) ^ 2) hα.ne' β
    rw [hlo, hhi, smul_eq_mul] at hcomp; simp_rw [hu_eval]; rw [hcomp, mul_inv_cancel_left₀ hα.ne']
  have hchg_deriv : ∫ t in Set.Ioo a b, (q.derivative.eval t) ^ 2 =
      α⁻¹ * ∫ ξ in (-1 : ℝ)..1, (u.derivative.eval ξ) ^ 2 := by
    rw [← intervalIntegral_eq_setIntegral_Ioo hab.le]
    have hcomp := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
      (fun t ↦ (q.derivative.eval t) ^ 2) hα.ne' β
    rw [hlo, hhi, smul_eq_mul] at hcomp
    rw [show (fun ξ : ℝ ↦ (u.derivative.eval ξ) ^ 2) =
      fun ξ ↦ α ^ 2 * (q.derivative.eval (α * ξ + β)) ^ 2 by ext ξ; rw [hu_deriv_eval]; ring,
      intervalIntegral.integral_const_mul, hcomp]; field_simp [hα.ne']
  rw [hchg_deriv, hchg_val]
  refine (mul_le_mul_of_nonneg_left
    (integral_legendre_derivative_sq_le_ref (natDegree_comp_linear_le hq α β) hp)
    (inv_nonneg.mpr hα.le)).trans_eq ?_
  dsimp only [α]; field_simp [hba.ne']; ring
end UnivariateInverse

/-! ### 3. $d$-Dimensional Hypercube Cell $hp$-Inverse and Whole-Boundary Trace Estimates -/

section HypercubeInverse

/-- Open axis-aligned $d$-dimensional hypercube cell `∏_i (x₀ i, x₀ i + ℓ)` in `ℝ^d`. -/
@[expose] def cubeCell {d : ℕ} (x₀ : Fin d → ℝ) (ℓ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (TauCeti.polyhedronBox x₀ (fun i ↦ x₀ i + ℓ) : Set (EuclideanSpace ℝ (Fin d)))

/-- Explicit `TauCeti.polyhedronBox` definition of `PaperLib.PolytopalGalerkin.cubeCell`. -/
theorem cubeCell_def {d : ℕ} (x₀ : Fin d → ℝ) (ℓ : ℝ) : cubeCell x₀ ℓ =
    (TauCeti.polyhedronBox x₀ (fun i ↦ x₀ i + ℓ) : Set (EuclideanSpace ℝ (Fin d))) := rfl

/-- Coordinatewise membership characterization for `PaperLib.PolytopalGalerkin.cubeCell`. -/
@[grind =] theorem mem_cubeCell_iff {d : ℕ} {x₀ : Fin d → ℝ} {ℓ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ cubeCell x₀ ℓ ↔ ∀ i : Fin d, x₀ i < x i ∧ x i < x₀ i + ℓ := TauCeti.mem_polyhedronBox_iff

/-- Every hypercube cell `cubeCell x₀ ℓ` is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_cubeCell {d : ℕ} (x₀ : Fin d → ℝ) (ℓ : ℝ) : IsOpen (cubeCell x₀ ℓ) :=
  (TauCeti.polyhedronBox x₀ (fun i ↦ x₀ i + ℓ)).isOpen

/-- Every hypercube cell `cubeCell x₀ ℓ` is bounded in `EuclideanSpace ℝ (Fin d)`. -/
theorem isBounded_cubeCell {d : ℕ} (x₀ : Fin d → ℝ) (ℓ : ℝ) :
    Bornology.IsBounded (cubeCell x₀ ℓ) := TauCeti.isBounded_polyhedronBox x₀ (fun i ↦ x₀ i + ℓ)

/-- For `0 < ℓ`, `cubeCell x₀ ℓ` is nonempty. -/
theorem nonempty_cubeCell {d : ℕ} (x₀ : Fin d → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (cubeCell x₀ ℓ).Nonempty := TauCeti.nonempty_polyhedronBox fun i ↦ lt_add_of_pos_right (x₀ i) hℓ

/-- Exact Euclidean diameter `Metric.diam (cubeCell x₀ ℓ) = √d * ℓ` for `0 < d` and `0 < ℓ`. -/
theorem diam_cubeCell {d : ℕ} (hd : 0 < d) (x₀ : Fin d → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Metric.diam (cubeCell x₀ ℓ) = Real.sqrt (d : ℝ) * ℓ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    rw [mem_cubeCell_iff] at hx hy
    rw [dist_eq_norm, EuclideanSpace.norm_eq, ← Real.sqrt_sq hℓ.le, ← Real.sqrt_mul hd_pos.le]
    refine Real.sqrt_le_sqrt ((Finset.sum_le_sum (g := fun _ : Fin d ↦ ℓ ^ 2) fun i _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; have hxi := hx i; have hyi := hy i
    exact sq_le_sq.mpr (by rw [abs_of_pos hℓ]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
  · rw [← Metric.diam_closure]
    let ν := TauCeti.polyhedronBoxNormal (ι := Fin d)
    let c := TauCeti.polyhedronBoxThreshold x₀ (fun i ↦ x₀ i + ℓ)
    have hbox : cubeCell x₀ ℓ = TauCeti.openPolyhedron ν c := by
      rw [cubeCell_def, TauCeti.openPolyhedron_polyhedronBox]
    have hcl : closure (cubeCell x₀ ℓ) = TauCeti.closedPolyhedron ν c :=
      hbox ▸ TauCeti.closure_openPolyhedron_eq_closedPolyhedron (hbox ▸ nonempty_cubeCell x₀ hℓ)
    have hmem (δ : ℝ) (hδ : 0 ≤ δ ∧ δ ≤ ℓ) :
        WithLp.toLp 2 (fun i ↦ x₀ i + δ) ∈ closure (cubeCell x₀ ℓ) := by
      rw [hcl, TauCeti.mem_closedPolyhedron_iff]; rintro (i | i) <;>
        simp [ν, c, EuclideanSpace.inner_single_right, hδ.1, hδ.2]
    refine (Metric.dist_le_diam_of_mem (isBounded_cubeCell x₀ ℓ).closure
      (hmem ℓ ⟨hℓ.le, le_rfl⟩) (hmem 0 ⟨le_rfl, hℓ.le⟩)).trans_eq' ?_
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hcoord : ∀ i : Fin d,
        ‖(WithLp.toLp 2 (fun j ↦ x₀ j + ℓ) - WithLp.toLp 2 (fun j ↦ x₀ j + 0)) i‖ ^ 2 = ℓ ^ 2 :=
      fun i ↦ by change ‖(x₀ i + ℓ) - (x₀ i + 0)‖ ^ 2 = ℓ ^ 2; simp [Real.norm_eq_abs]
    simp_rw [hcoord]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.sqrt_mul hd_pos.le, Real.sqrt_sq hℓ.le]

/-- Explicit $d$-dimensional hypercube gradient inverse constant $3\sqrt{2}\,d$. -/
@[expose] noncomputable def cubeInvConst (d : ℕ) : ℝ := 3 * Real.sqrt 2 * (d : ℝ)

/-- Explicit definition of `PaperLib.PolytopalGalerkin.cubeInvConst`. -/
theorem cubeInvConst_def (d : ℕ) : cubeInvConst d = 3 * Real.sqrt 2 * (d : ℝ) := rfl

@[simp, grind =] theorem cubeInvConst_zero : cubeInvConst 0 = 0 := by simp [cubeInvConst_def]

/-- Positivity of `cubeInvConst d` for `0 < d`. -/
theorem cubeInvConst_pos {d : ℕ} (hd : 0 < d) : 0 < cubeInvConst d := by
  rw [cubeInvConst_def]; have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd; positivity

/-- Explicit $d$-dimensional hypercube boundary trace inverse constant $8 d \sqrt{d}$. -/
@[expose] noncomputable def cubeTraceConst (d : ℕ) : ℝ := 8 * (d : ℝ) * Real.sqrt (d : ℝ)

/-- Explicit definition of `PaperLib.PolytopalGalerkin.cubeTraceConst`. -/
theorem cubeTraceConst_def (d : ℕ) : cubeTraceConst d = 8 * (d : ℝ) * Real.sqrt (d : ℝ) := rfl

@[simp, grind =] theorem cubeTraceConst_zero : cubeTraceConst 0 = 0 := by simp [cubeTraceConst_def]

/-- Positivity of `cubeTraceConst d` for `0 < d`. -/
theorem cubeTraceConst_pos {d : ℕ} (hd : 0 < d) : 0 < cubeTraceConst d := by
  rw [cubeTraceConst_def]; have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd; positivity

private abbrev cubeSlice {n : ℕ} (i : Fin (n + 1)) (t : ℝ) (z : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (@Fin.insertNth n (fun _ ↦ ℝ) i t z)

private lemma cubeSlice_eq_update {n : ℕ} (i : Fin (n + 1)) (t : ℝ) (z : Fin n → ℝ) :
    cubeSlice i t z = WithLp.toLp 2 (Function.update (@Fin.insertNth n (fun _ ↦ ℝ) i 0 z) i t) := by
  ext m; refine @Fin.succAboveCases n (fun m ↦ @Fin.insertNth n (fun _ ↦ ℝ) i t z m =
    Function.update (@Fin.insertNth n (fun _ ↦ ℝ) i 0 z) i t m) i (by simp)
    (fun j ↦ by rw [Function.update_of_ne (i.succAbove_ne j)]; simp) m

private def cubeBaseSet {n : ℕ} (x₀ : Fin (n + 1) → ℝ) (ℓ : ℝ) (i : Fin (n + 1)) :
    Set (Fin n → ℝ) :=
  Set.univ.pi fun j : Fin n ↦ Set.Ioo (x₀ (i.succAbove j)) (x₀ (i.succAbove j) + ℓ)

private lemma measurableSet_cubeBaseSet {n : ℕ} (x₀ : Fin (n + 1) → ℝ) (ℓ : ℝ)
    (i : Fin (n + 1)) : MeasurableSet (cubeBaseSet x₀ ℓ i) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

private lemma volume_cubeBaseSet {n : ℕ} (x₀ : Fin (n + 1) → ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (i : Fin (n + 1)) : volume.real (cubeBaseSet x₀ ℓ i) = ℓ ^ n := by
  rw [Measure.real, cubeBaseSet, volume_pi_pi]; simp_rw [Real.volume_Ioo, add_sub_cancel_left]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hℓ,
    ENNReal.toReal_ofReal (pow_nonneg hℓ n)]

private lemma integrableOn_cubeBaseSet_of_continuous {n : ℕ} (x₀ : Fin (n + 1) → ℝ) (ℓ : ℝ)
    (i : Fin (n + 1)) {h : (Fin n → ℝ) → ℝ} (hh : Continuous h) :
    IntegrableOn h (cubeBaseSet x₀ ℓ i) volume :=
  (hh.continuousOn.integrableOn_compact (isCompact_univ_pi fun (j : Fin n) ↦
    isCompact_Icc (a := x₀ (i.succAbove j)) (b := x₀ (i.succAbove j) + ℓ))).mono_set
    (Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self)

private lemma continuous_cubeSlice {n : ℕ} {X : Type*} [TopologicalSpace X] (i : Fin (n + 1))
    {f : X → ℝ} {g : X → Fin n → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X ↦ cubeSlice i (f x) (g x)) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun m ↦
    @Fin.succAboveCases n
      (fun m ↦ Continuous fun x : X ↦ @Fin.insertNth n (fun _ ↦ ℝ) i (f x) (g x) m) i
      (by simp only [Fin.insertNth_apply_same]; exact hf)
      (fun j ↦ by simp only [Fin.insertNth_apply_succAbove]; exact (continuous_apply j).comp hg) m

private lemma setIntegral_cubeCell_eq_iterated {n : ℕ} (x₀ : Fin (n + 1) → ℝ) (ℓ : ℝ)
    (i : Fin (n + 1)) {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : Continuous g) :
    ∫ x in cubeCell x₀ ℓ, g x =
      ∫ z in cubeBaseSet x₀ ℓ i, ∫ t in Set.Ioo (x₀ i) (x₀ i + ℓ), g (cubeSlice i t z) := by
  let ψ : (Fin n → ℝ) × ℝ ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) := MeasurableEquiv.prodComm.trans
    (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm).trans
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)))
  have hψ_mp : MeasurePreserving ψ (volume.prod volume) volume :=
    Measure.measurePreserving_swap.trans
      (((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm).trans
        (PiLp.volume_preserving_toLp (Fin (n + 1))))
  have hψ_apply : ∀ p : (Fin n → ℝ) × ℝ, ψ p = cubeSlice i p.2 p.1 := by
    rintro ⟨z, t⟩; simp [ψ, MeasurableEquiv.piFinSuccAbove_symm_apply, MeasurableEquiv.prodComm]
  have hpre : ψ ⁻¹' cubeCell x₀ ℓ = cubeBaseSet x₀ ℓ i ×ˢ Set.Ioo (x₀ i) (x₀ i + ℓ) := by
    ext ⟨z, t⟩
    simp only [mem_preimage, hψ_apply, mem_cubeCell_iff, mem_prod, mem_Ioo, cubeBaseSet,
      mem_univ_pi]
    rw [i.forall_iff_succAbove, and_comm]; simp
  have hψ_cont : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ g (ψ p)) := by
    rw [funext hψ_apply]; exact hg.comp (continuous_cubeSlice i continuous_snd continuous_fst)
  have hint_prod : IntegrableOn (fun p : (Fin n → ℝ) × ℝ ↦ g (ψ p))
      (cubeBaseSet x₀ ℓ i ×ˢ Set.Ioo (x₀ i) (x₀ i + ℓ)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hψ_cont.continuousOn.integrableOn_compact ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_Icc (a := x₀ i) (b := x₀ i + ℓ)))).mono_set
      (Set.prod_mono (Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self) Set.Ioo_subset_Icc_self)
  rw [← hψ_mp.setIntegral_preimage_emb ψ.measurableEmbedding g (cubeCell x₀ ℓ), hpre,
    MeasureTheory.setIntegral_prod _ hint_prod]; simp_rw [hψ_apply]

private lemma continuous_setIntegral_Ioo {n : ℕ} (a b : ℝ)
    {F : (Fin n → ℝ) → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous (fun z : Fin n → ℝ ↦ ∫ t in Set.Ioo a b, F z t) := by
  by_cases hab : a ≤ b
  · simp_rw [← intervalIntegral_eq_setIntegral_Ioo hab]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF a b
  · rw [Set.Ioo_eq_empty (not_lt.mpr (le_of_not_ge hab))]; simp [continuous_const]

private lemma integrableOn_cubeBaseSet_fiber {n : ℕ} (x₀ : Fin (n + 1) → ℝ) (ℓ : ℝ)
    (i : Fin (n + 1)) {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : Continuous g) :
    IntegrableOn (fun z : Fin n → ℝ ↦ ∫ t in Set.Ioo (x₀ i) (x₀ i + ℓ), g (cubeSlice i t z))
      (cubeBaseSet x₀ ℓ i) volume :=
  integrableOn_cubeBaseSet_of_continuous x₀ ℓ i <|
    continuous_setIntegral_Ioo (x₀ i) (x₀ i + ℓ) (F := fun z t ↦ g (cubeSlice i t z))
      (hg.comp (continuous_cubeSlice (X := (Fin n → ℝ) × ℝ) i continuous_snd continuous_fst))

/-- **Polynomial gradient $hp$-inverse inequality on $d$-dimensional hypercube cells**. -/
theorem sqrt_setIntegral_cubeCell_norm_polyGrad_sq_le {d p : ℕ} (hd : 0 < d) (x₀ : Fin d → ℝ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hp : 1 ≤ p) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p) :
    Real.sqrt (∫ x in cubeCell x₀ ℓ, ‖polyGrad v x‖ ^ 2) ≤
      cubeInvConst d * (p : ℝ) ^ 2 * (Metric.diam (cubeCell x₀ ℓ))⁻¹ *
        Real.sqrt (∫ x in cubeCell x₀ ℓ, (v x) ^ 2) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.mpr hd; subst hn
  have hv_diff := FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hv
  have hv2_cont : Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ (v x) ^ 2) :=
    hv_diff.1.continuous.pow 2
  have hpart_cont : ∀ i : Fin (n + 1), Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      (fderiv ℝ v x (EuclideanSpace.single i 1)) ^ 2) := fun i ↦
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp hv_diff.2).pow 2
  have hcoord_le : ∀ i : Fin (n + 1),
      ∫ x in cubeCell x₀ ℓ, (fderiv ℝ v x (EuclideanSpace.single i 1)) ^ 2 ≤
        (18 * (p : ℝ) ^ 4 / ℓ ^ 2) * ∫ x in cubeCell x₀ ℓ, (v x) ^ 2 := fun i ↦ by
    rw [setIntegral_cubeCell_eq_iterated x₀ ℓ i (hpart_cont i),
      setIntegral_cubeCell_eq_iterated x₀ ℓ i hv2_cont, ← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_cubeBaseSet_fiber x₀ ℓ i (hpart_cont i))
      ((integrableOn_cubeBaseSet_fiber x₀ ℓ i hv2_cont).const_mul _)
      (measurableSet_cubeBaseSet x₀ ℓ i) fun z _ ↦ ?_
    obtain ⟨q, hq_deg, hq_val, hq_der⟩ := exists_univariate_slice_of_mem_polyFunSubmodule hv
      (@Fin.insertNth n (fun _ ↦ ℝ) i 0 z) i
    simp_rw [cubeSlice_eq_update i _ z, hq_val, hq_der]
    simpa [add_sub_cancel_left] using
      setIntegral_Ioo_derivative_sq_le hq_deg (lt_add_of_pos_right (x₀ i) hℓ) hp
  have hdiam := diam_cubeCell hd x₀ hℓ
  have hd_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hd
  have hdiam_pos : 0 < Metric.diam (cubeCell x₀ ℓ) := by
    rw [hdiam]; exact mul_pos (Real.sqrt_pos.mpr hd_pos) hℓ
  have hsq_bound : ∫ x in cubeCell x₀ ℓ, ‖polyGrad v x‖ ^ 2 ≤
      (cubeInvConst (n + 1) * (p : ℝ) ^ 2 * (Metric.diam (cubeCell x₀ ℓ))⁻¹) ^ 2 *
        ∫ x in cubeCell x₀ ℓ, (v x) ^ 2 := by
    simp_rw [norm_polyGrad_sq hv]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      ((hpart_cont i).continuousOn.integrableOn_compact
        (isBounded_cubeCell x₀ ℓ).isCompact_closure).mono_set subset_closure]
    refine (Finset.sum_le_sum (g := fun _ : Fin (n + 1) ↦
      (18 * (p : ℝ) ^ 4 / ℓ ^ 2) * ∫ x in cubeCell x₀ ℓ, (v x) ^ 2) fun i _ ↦ hcoord_le i).trans_eq
      ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    congr 1; rw [cubeInvConst_def, hdiam]
    field_simp [hℓ.ne', (Real.sqrt_pos.mpr hd_pos).ne']
    rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt hd_pos.le]; ring
  have hinv_pos := cubeInvConst_pos hd
  exact (Real.sqrt_le_sqrt hsq_bound).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])

private lemma setIntegral_frontier_openPolyhedron_eq_sum {n : ℕ} {ι : Type*} [Fintype ι]
    {ν : ι → EuclideanSpace ℝ (Fin (n + 1))} (hν : ∀ s, ‖ν s‖ = 1)
    (hdist : Pairwise fun s₁ s₂ ↦ ν s₁ ≠ ν s₂) (c : ι → ℝ)
    (hbdd : Bornology.IsBounded (TauCeti.openPolyhedron ν c))
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : Continuous g) :
    ∫ x in frontier (TauCeti.openPolyhedron ν c), g x ∂μHE[n] =
      ∑ s : ι, ∫ x in TauCeti.polyhedronFacet ν c s, g x ∂μHE[n] := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by
    rw [finrank_euclideanSpace_fin]; omega
  have hnull_r : μHE[n] (TauCeti.polyhedronRidgeLocus ν c) = 0 := by
    have h := TauCeti.euclideanHausdorffMeasure_polyhedronRidgeLocus_eq_zero hν hdist c
    rwa [hdim] at h
  have hmeas_open : ∀ s : ι, MeasurableSet (TauCeti.openPolyhedronFacet ν c s) := fun s ↦ by
    classical
    rw [show TauCeti.openPolyhedronFacet ν c s = TauCeti.polyhedronFacet ν c s ∩
        ⋂ j : {j : ι // j ≠ s}, {z : EuclideanSpace ℝ (Fin (n + 1)) | ⟪z, ν j.1⟫ < c j.1} by
      ext z; simp only [TauCeti.mem_openPolyhedronFacet_iff, mem_inter_iff,
        TauCeti.mem_polyhedronFacet_iff, mem_iInter, mem_ofPred_eq, Subtype.forall, and_assoc]]
    exact (TauCeti.measurableSet_polyhedronFacet ν c s).inter (MeasurableSet.iInter fun _ ↦
      (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet)
  have hsub_open : ∀ s : ι, TauCeti.openPolyhedronFacet ν c s ⊆ TauCeti.polyhedronFacet ν c s :=
    fun _ _ hx ↦ ⟨hx.1, hx.2.1⟩
  have hint_open : ∀ s : ι, IntegrableOn g (TauCeti.openPolyhedronFacet ν c s) μHE[n] := fun s ↦ by
    have hlt_s : μHE[n] (TauCeti.polyhedronFacet ν c s) < ∞ := by
      have h := TauCeti.euclideanHausdorffMeasure_polyhedronFacet_lt_top hν c hbdd s
      rwa [hdim] at h
    obtain ⟨C, hC⟩ := (hbdd.isCompact_closure.of_isClosed_subset
      (TauCeti.isClosed_polyhedronFacet ν c s) fun _ hx ↦
        frontier_subset_closure hx.1).exists_bound_of_continuousOn hg.continuousOn
    refine (Measure.integrableOn_of_bounded (M := C) hlt_s.ne hg.aestronglyMeasurable ?_).mono_set
      (hsub_open s)
    filter_upwards [ae_restrict_mem (TauCeti.measurableSet_polyhedronFacet ν c s)] with x hx
    exact hC x hx
  have hfr_split :=
    TauCeti.frontier_openPolyhedron_eq_iUnion_openPolyhedronFacet_union_ridgeLocus ν c
  have hfr_sdiff : μHE[n]
      (frontier (TauCeti.openPolyhedron ν c) \ ⋃ s : ι, TauCeti.openPolyhedronFacet ν c s) = 0 :=
    measure_mono_null (fun _ ⟨hx_fr, hx_not⟩ ↦ (hfr_split.subset hx_fr).resolve_left hx_not) hnull_r
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero isClosed_frontier.measurableSet.nullMeasurableSet
    (fun x hx ↦ hfr_split.symm.subset (Or.inl hx))
    ((measure_eq_zero_iff_ae_notMem.mp hfr_sdiff).mono fun _ hx hxs ↦ absurd hxs hx),
    integral_iUnion_fintype hmeas_open (TauCeti.pairwise_disjoint_openPolyhedronFacet ν c)
      hint_open]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hdiff_s : μHE[n]
      (TauCeti.polyhedronFacet ν c s \ TauCeti.openPolyhedronFacet ν c s) = 0 := by
    have h := TauCeti.euclideanHausdorffMeasure_polyhedronFacet_diff_open_eq_zero hν hdist c s
    rwa [hdim] at h
  exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (TauCeti.measurableSet_polyhedronFacet ν c s).nullMeasurableSet (hsub_open s)
    ((measure_eq_zero_iff_ae_notMem.mp hdiff_s).mono fun _ hx hxs ↦ absurd hxs hx)).symm

private lemma setIntegral_polyhedronFacet_cubeCell {n : ℕ} (x₀ : Fin (n + 1) → ℝ) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (s : Fin (n + 1) ⊕ Fin (n + 1)) (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    ∫ x in TauCeti.polyhedronFacet (TauCeti.polyhedronBoxNormal (ι := Fin (n + 1)))
        (TauCeti.polyhedronBoxThreshold x₀ (fun j ↦ x₀ j + ℓ)) s, g x ∂μHE[n] =
      ∫ z in cubeBaseSet x₀ ℓ (Sum.elim id id s),
        g (cubeSlice (Sum.elim id id s) (Sum.elim (fun j ↦ x₀ j + ℓ) x₀ s) z) := by
  let ν := TauCeti.polyhedronBoxNormal (ι := Fin (n + 1))
  let c := TauCeti.polyhedronBoxThreshold x₀ (fun j ↦ x₀ j + ℓ)
  set i : Fin (n + 1) := Sum.elim id id s; set val : ℝ := Sum.elim (fun j ↦ x₀ j + ℓ) x₀ s
  have hval_bounds : x₀ i ≤ val ∧ val ≤ x₀ i + ℓ := by
    cases s <;> dsimp only [i, val, Sum.elim_inl, Sum.elim_inr, id_eq] <;>
      exact ⟨by linarith, by linarith⟩
  have hne : (TauCeti.openPolyhedron ν c).Nonempty := by
    rw [TauCeti.openPolyhedron_polyhedronBox]; exact nonempty_cubeCell x₀ hℓ
  have hcl_eq : TauCeti.closedPolyhedron ν c =
      {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ m, x₀ m ≤ x m ∧ x m ≤ x₀ m + ℓ} := by
    ext x; simp only [TauCeti.mem_closedPolyhedron_iff, Sum.forall, ν, c,
      TauCeti.polyhedronBoxNormal_inl, TauCeti.polyhedronBoxNormal_inr,
      TauCeti.polyhedronBoxThreshold_inl, TauCeti.polyhedronBoxThreshold_inr,
      EuclideanSpace.inner_single_right, inner_neg_right, one_mul, neg_le_neg_iff, mem_ofPred_eq]
    exact ⟨fun ⟨hhi, hlo⟩ m ↦ ⟨hlo m, hhi m⟩, fun h ↦ ⟨fun m ↦ (h m).2, fun m ↦ (h m).1⟩⟩
  let emb : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y ↦ cubeSlice i val y.ofLp
  have hiso : Isometry emb := Isometry.of_dist_eq fun y₁ y₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ i]
    simp [emb, cubeSlice]
  let T_cl : Set (EuclideanSpace ℝ (Fin n)) :=
    {y | ∀ j : Fin n, x₀ (i.succAbove j) ≤ y j ∧ y j ≤ x₀ (i.succAbove j) + ℓ}
  have hfacet_eq : TauCeti.polyhedronFacet ν c s = emb '' T_cl := by
    rw [TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne, hcl_eq]; ext x; constructor
    · rintro ⟨hxb, hxs⟩
      have hxi : x i = val := by
        cases s <;> simp only [TauCeti.mem_polyhedronHyperplane_iff, ν, c,
          TauCeti.polyhedronBoxNormal_inl, TauCeti.polyhedronBoxNormal_inr,
          TauCeti.polyhedronBoxThreshold_inl, TauCeti.polyhedronBoxThreshold_inr,
          inner_neg_right, EuclideanSpace.inner_single_right, neg_inj] at hxs <;>
          simpa [i, val] using hxs
      refine ⟨WithLp.toLp 2 (i.removeNth x.ofLp), fun j ↦ hxb (i.succAbove j), ?_⟩
      ext m; change (@Fin.insertNth n (fun _ ↦ ℝ) i val (i.removeNth x.ofLp)) m = x m
      simp only [Fin.insertNth_removeNth, Function.update_apply]
      split_ifs with hmi <;> [exact hmi ▸ hxi.symm; rfl]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun m ↦ @Fin.succAboveCases n (fun m ↦ x₀ m ≤ (emb y) m ∧ (emb y) m ≤ x₀ m + ℓ) i
        (by simpa [emb, cubeSlice] using hval_bounds)
        (fun j ↦ by simpa [emb, cubeSlice] using hy j) m, ?_⟩
      cases s <;> simp [TauCeti.mem_polyhedronHyperplane_iff, ν, c, emb, cubeSlice, i, val,
        EuclideanSpace.inner_single_right]
  have hmeas_restrict : μHE[n].restrict (TauCeti.polyhedronFacet ν c s) =
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict T_cl).map emb := by
    have hmap := hiso.map_euclideanHausdorffMeasure (d := n)
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hmap
    rw [hfacet_eq, ← Measure.restrict_restrict_of_subset (Set.image_subset_range emb T_cl),
      ← hmap, hiso.isClosedEmbedding.measurableEmbedding.restrict_map,
      hiso.injective.preimage_image T_cl]
  change ∫ x, g x ∂(μHE[n].restrict (TauCeti.polyhedronFacet ν c s)) = _
  rw [hmeas_restrict, hiso.isClosedEmbedding.measurableEmbedding.integral_map]
  let e_to : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hmp_to : MeasurePreserving e_to volume volume := PiLp.volume_preserving_toLp (Fin n)
  have hT_pre : e_to ⁻¹' T_cl =
      Set.univ.pi fun j : Fin n ↦ Set.Icc (x₀ (i.succAbove j)) (x₀ (i.succAbove j) + ℓ) := by
    ext z; rw [Set.mem_preimage]; simp only [T_cl, Set.mem_univ_pi, Set.mem_Icc, mem_ofPred_eq]; rfl
  rw [← hmp_to.setIntegral_preimage_emb e_to.measurableEmbedding (fun y ↦ g (emb y)) T_cl, hT_pre]
  exact setIntegral_congr_set
    (MeasureTheory.Measure.pi_Ioo_ae_eq_pi_Icc (μ := fun _ : Fin n ↦ (volume : Measure ℝ))
      (s := Set.univ) (f := fun j ↦ x₀ (i.succAbove j))
      (g := fun j ↦ x₀ (i.succAbove j) + ℓ)).symm

private lemma integrableOn_cubeBaseSet_slice {n : ℕ} (x₀ : Fin (n + 1) → ℝ) (ℓ : ℝ)
    (i : Fin (n + 1)) (t : ℝ) {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : Continuous g) :
    IntegrableOn (fun z : Fin n → ℝ ↦ g (cubeSlice i t z)) (cubeBaseSet x₀ ℓ i) volume :=
  integrableOn_cubeBaseSet_of_continuous x₀ ℓ i <|
    hg.comp (continuous_cubeSlice (f := fun _ ↦ t) (g := id) i continuous_const continuous_id)

private lemma setIntegral_frontier_cubeCell_eq_sum_pairs {n : ℕ} (x₀ : Fin (n + 1) → ℝ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : Continuous g) :
    ∫ x in frontier (cubeCell x₀ ℓ), g x ∂μHE[n] = ∑ i : Fin (n + 1), ∫ z in cubeBaseSet x₀ ℓ i,
      (g (cubeSlice i (x₀ i) z) + g (cubeSlice i (x₀ i + ℓ) z)) := by
  let ν := TauCeti.polyhedronBoxNormal (ι := Fin (n + 1))
  let c := TauCeti.polyhedronBoxThreshold x₀ (fun j ↦ x₀ j + ℓ)
  have hbox_eq : cubeCell x₀ ℓ = TauCeti.openPolyhedron ν c := by
    rw [cubeCell_def, TauCeti.openPolyhedron_polyhedronBox]
  rw [hbox_eq, setIntegral_frontier_openPolyhedron_eq_sum TauCeti.norm_polyhedronBoxNormal
    TauCeti.pairwise_ne_polyhedronBoxNormal c (hbox_eq ▸ isBounded_cubeCell x₀ ℓ) hg,
    Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_polyhedronFacet_cubeCell x₀ hℓ (Sum.inl i) g,
    setIntegral_polyhedronFacet_cubeCell x₀ hℓ (Sum.inr i) g]
  simp only [Sum.elim_inl, Sum.elim_inr, id_eq]
  rw [add_comm, ← integral_add (integrableOn_cubeBaseSet_slice x₀ ℓ i (x₀ i) hg)
    (integrableOn_cubeBaseSet_slice x₀ ℓ i (x₀ i + ℓ) hg)]

/-- **Whole-boundary Hausdorff trace $hp$-inverse inequality on $d$-dimensional hypercube cells**.
-/
theorem setIntegral_frontier_cubeCell_sq_le {d p : ℕ} (hd : 0 < d) (x₀ : Fin d → ℝ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hp : 1 ≤ p) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) p) :
    ∫ x in frontier (cubeCell x₀ ℓ), (v x) ^ 2 ∂μHE[d - 1] ≤
      cubeTraceConst d * (p : ℝ) ^ 2 * (Metric.diam (cubeCell x₀ ℓ))⁻¹ *
        ∫ x in cubeCell x₀ ℓ, (v x) ^ 2 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.mpr hd; subst hn; rw [Nat.add_sub_cancel n 1]
  have hv2_cont : Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ (v x) ^ 2) :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      hv).1.continuous.pow 2
  rw [setIntegral_frontier_cubeCell_eq_sum_pairs x₀ hℓ hv2_cont]
  have hpair_le : ∀ i : Fin (n + 1), ∫ z in cubeBaseSet x₀ ℓ i,
        ((v (cubeSlice i (x₀ i) z)) ^ 2 + (v (cubeSlice i (x₀ i + ℓ) z)) ^ 2) ≤
      (8 * (p : ℝ) ^ 2 / ℓ) * ∫ x in cubeCell x₀ ℓ, (v x) ^ 2 := fun i ↦ by
    rw [setIntegral_cubeCell_eq_iterated x₀ ℓ i hv2_cont, ← integral_const_mul]
    refine setIntegral_mono_on
      ((integrableOn_cubeBaseSet_slice x₀ ℓ i (x₀ i) hv2_cont).add
        (integrableOn_cubeBaseSet_slice x₀ ℓ i (x₀ i + ℓ) hv2_cont))
      ((integrableOn_cubeBaseSet_fiber x₀ ℓ i hv2_cont).const_mul _)
      (measurableSet_cubeBaseSet x₀ ℓ i) fun z _ ↦ ?_
    obtain ⟨q, hq_deg, hq_val, _⟩ := exists_univariate_slice_of_mem_polyFunSubmodule hv
      (@Fin.insertNth n (fun _ ↦ ℝ) i 0 z) i
    simp_rw [cubeSlice_eq_update i _ z, hq_val]
    simpa [add_sub_cancel_left] using
      eval_endpoints_sq_le_setIntegral_Ioo hq_deg (lt_add_of_pos_right (x₀ i) hℓ) hp
  have hdiam := diam_cubeCell hd x₀ hℓ
  have hd_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hd
  calc ∑ i : Fin (n + 1), ∫ z in cubeBaseSet x₀ ℓ i,
        ((v (cubeSlice i (x₀ i) z)) ^ 2 + (v (cubeSlice i (x₀ i + ℓ) z)) ^ 2)
      ≤ ∑ _i : Fin (n + 1), (8 * (p : ℝ) ^ 2 / ℓ) * ∫ x in cubeCell x₀ ℓ, (v x) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hpair_le i
    _ = ((n + 1 : ℕ) : ℝ) * (8 * (p : ℝ) ^ 2 / ℓ) * ∫ x in cubeCell x₀ ℓ, (v x) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    _ = cubeTraceConst (n + 1) * (p : ℝ) ^ 2 * (Metric.diam (cubeCell x₀ ℓ))⁻¹ *
          ∫ x in cubeCell x₀ ℓ, (v x) ^ 2 := by
        congr 1; rw [cubeTraceConst_def, hdiam]
        field_simp [hℓ.ne', (Real.sqrt_pos.mpr hd_pos).ne']

/-- **$h_K^{-1}$-scaling sharpness of the hypercube inverse and trace bounds at `p = 1`**. -/
theorem exists_cubeCell_hp_inverse_sharpness {d : ℕ} (hd : 0 < d)
    (x₀ : Fin d → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ v ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1,
      0 < ∫ x in cubeCell x₀ ℓ, (v x) ^ 2 ∧
      Real.sqrt (∫ x in cubeCell x₀ ℓ, ‖polyGrad v x‖ ^ 2) =
        2 * Real.sqrt (3 * (d : ℝ)) * (Metric.diam (cubeCell x₀ ℓ))⁻¹ *
          Real.sqrt (∫ x in cubeCell x₀ ℓ, (v x) ^ 2) ∧
      6 * Real.sqrt (d : ℝ) * (Metric.diam (cubeCell x₀ ℓ))⁻¹ *
          (∫ x in cubeCell x₀ ℓ, (v x) ^ 2) ≤
        ∫ x in frontier (cubeCell x₀ ℓ), (v x) ^ 2 ∂μHE[d - 1] := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.mpr hd; subst hn
  let i₀ : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  let v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ x i₀ - x₀ i₀ - ℓ / 2
  have hv_mem : v ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    refine Module.mem_polyFunSubmodule_euclidean_iff.mpr
      ⟨MvPolynomial.X i₀ + MvPolynomial.C (-(x₀ i₀ + ℓ / 2)), ?_, fun x ↦ by
        simp only [v, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C]; ring⟩
    rw [MvPolynomial.mem_restrictTotalDegree]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_X i₀).le
      ((MvPolynomial.totalDegree_C _).trans_le zero_le_one))
  have hv2_cont : Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ (v x) ^ 2) :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      hv_mem).1.continuous.pow 2
  have h1d_sq : ∫ t in Set.Ioo (x₀ i₀) (x₀ i₀ + ℓ), (t - x₀ i₀ - ℓ / 2) ^ 2 = ℓ ^ 3 / 12 := by
    rw [← intervalIntegral_eq_setIntegral_Ioo (lt_add_of_pos_right (x₀ i₀) hℓ).le]
    let F : ℝ → ℝ := fun t ↦ (t - x₀ i₀ - ℓ / 2) ^ 3 / 3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x₀ i₀) (b := x₀ i₀ + ℓ) (f := F)
      (f' := fun t ↦ (t - x₀ i₀ - ℓ / 2) ^ 2) (fun t _ ↦ by
        have hd_in : HasDerivAt (fun s : ℝ ↦ s - x₀ i₀ - ℓ / 2) 1 t := by
          simpa using ((hasDerivAt_id' t).sub_const (x₀ i₀)).sub_const (ℓ / 2)
        exact ((hd_in.pow 3).div_const 3).congr_deriv (by ring))
      ((by fun_prop : Continuous fun t : ℝ ↦ _).intervalIntegrable _ _)]; dsimp only [F]; ring
  have hint_v2 : ∫ x in cubeCell x₀ ℓ, (v x) ^ 2 = ℓ ^ (n + 3) / 12 := by
    rw [setIntegral_cubeCell_eq_iterated x₀ ℓ i₀ hv2_cont, show (fun z : Fin n → ℝ ↦
      ∫ t in Set.Ioo (x₀ i₀) (x₀ i₀ + ℓ), (v (cubeSlice i₀ t z)) ^ 2) = fun _ ↦ ℓ ^ 3 / 12 by
      ext z; simpa [v, cubeSlice] using h1d_sq,
      setIntegral_const, smul_eq_mul, volume_cubeBaseSet x₀ hℓ.le i₀]; ring
  have hv_fderiv : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      HasFDerivAt v (EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) x :=
    fun x ↦ by simpa [v, sub_sub] using ((EuclideanSpace.proj i₀ :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).hasFDerivAt (x := x)).sub_const (x₀ i₀ + ℓ / 2)
  have hgrad_norm : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), ‖polyGrad v x‖ ^ 2 = 1 := fun x ↦ by
    rw [norm_polyGrad_sq hv_mem, (hv_fderiv x).fderiv, Finset.sum_eq_single i₀]
    · change ((EuclideanSpace.single i₀ (1 : ℝ)).ofLp i₀) ^ 2 = 1; simp
    · intro j _ hji; change ((EuclideanSpace.single j (1 : ℝ)).ofLp i₀) ^ 2 = 0; simp [Ne.symm hji]
    · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
  have hint_grad : ∫ x in cubeCell x₀ ℓ, ‖polyGrad v x‖ ^ 2 = ℓ ^ (n + 1) := by
    simp_rw [hgrad_norm]; rw [setIntegral_cubeCell_eq_iterated x₀ ℓ i₀ continuous_const,
      show (fun _z : Fin n → ℝ ↦ ∫ _t in Set.Ioo (x₀ i₀) (x₀ i₀ + ℓ), (1 : ℝ)) = fun _ ↦ ℓ by
        ext; rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
          add_sub_cancel_left, ENNReal.toReal_ofReal hℓ.le],
      setIntegral_const, smul_eq_mul, volume_cubeBaseSet x₀ hℓ.le i₀, pow_succ]
  have hdiam := diam_cubeCell hd x₀ hℓ
  have hsqrt_d_ne : Real.sqrt ((n + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
  have hgrad_eq : Real.sqrt (∫ x in cubeCell x₀ ℓ, ‖polyGrad v x‖ ^ 2) =
      2 * Real.sqrt (3 * ((n + 1 : ℕ) : ℝ)) * (Metric.diam (cubeCell x₀ ℓ))⁻¹ *
        Real.sqrt (∫ x in cubeCell x₀ ℓ, (v x) ^ 2) := by
    rw [hint_grad, hint_v2, hdiam, show ℓ ^ (n + 3) / 12 = (ℓ / 2) ^ 2 * (ℓ ^ (n + 1) / 3) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
      Real.sqrt_div (pow_nonneg hℓ.le _), Real.sqrt_mul zero_le_three]
    field_simp [hℓ.ne', hsqrt_d_ne, (Real.sqrt_pos.mpr zero_lt_three).ne']
  have htrace_ge : 6 * Real.sqrt ((n + 1 : ℕ) : ℝ) * (Metric.diam (cubeCell x₀ ℓ))⁻¹ *
        (∫ x in cubeCell x₀ ℓ, (v x) ^ 2) ≤
      ∫ x in frontier (cubeCell x₀ ℓ), (v x) ^ 2 ∂μHE[n + 1 - 1] := by
    rw [Nat.add_sub_cancel n 1, setIntegral_frontier_cubeCell_eq_sum_pairs x₀ hℓ hv2_cont]
    have hi₀_val : ∫ z in cubeBaseSet x₀ ℓ i₀,
        ((v (cubeSlice i₀ (x₀ i₀) z)) ^ 2 + (v (cubeSlice i₀ (x₀ i₀ + ℓ) z)) ^ 2) =
        ℓ ^ (n + 2) / 2 := by
      rw [show (fun z : Fin n → ℝ ↦ (v (cubeSlice i₀ (x₀ i₀) z)) ^ 2 +
          (v (cubeSlice i₀ (x₀ i₀ + ℓ) z)) ^ 2) = fun _ ↦ ℓ ^ 2 / 2 by
        ext z; dsimp only [v, cubeSlice]
        change (@Fin.insertNth n (fun _ ↦ ℝ) i₀ (x₀ i₀) z i₀ - x₀ i₀ - ℓ / 2) ^ 2 +
          (@Fin.insertNth n (fun _ ↦ ℝ) i₀ (x₀ i₀ + ℓ) z i₀ - x₀ i₀ - ℓ / 2) ^ 2 = _
        rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]; ring,
        setIntegral_const, smul_eq_mul, volume_cubeBaseSet x₀ hℓ.le i₀]; ring
    rw [show 6 * Real.sqrt ((n + 1 : ℕ) : ℝ) * (Metric.diam (cubeCell x₀ ℓ))⁻¹ *
      (∫ x in cubeCell x₀ ℓ, (v x) ^ 2) = ℓ ^ (n + 2) / 2 by
      rw [hint_v2, hdiam]; field_simp [hℓ.ne', hsqrt_d_ne]; ring, ← hi₀_val]
    exact Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ ∫ z in cubeBaseSet x₀ ℓ i,
      ((v (cubeSlice i (x₀ i) z)) ^ 2 + (v (cubeSlice i (x₀ i + ℓ) z)) ^ 2))
      (fun _ _ ↦ integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
      (Finset.mem_univ i₀)
  exact ⟨v, hv_mem, by rw [hint_v2]; positivity, hgrad_eq, htrace_ge⟩
end HypercubeInverse

end PaperLib.PolytopalGalerkin

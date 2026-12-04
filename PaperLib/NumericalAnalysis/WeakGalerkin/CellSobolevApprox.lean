module

public import PaperLib.NumericalAnalysis.WeakGalerkin.LocalPoly
public import PaperLib.NumericalAnalysis.WeakGalerkin.Mesh
public import PaperLib.NumericalAnalysis.WeakGalerkin.TransportCalculus
public import PaperLib.NumericalAnalysis.WeakGalerkin.UpwindProj
public import PaperLib.NumericalAnalysis.WeakGalerkin.WkpCellTools
public import Mathlib.Basic.Real.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import PaperLib.NumericalAnalysis.WeakGalerkin.PartitionApprox
import PaperLib.NumericalAnalysis.WeakGalerkin.PartitionTrace
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Cellwise Sobolev Polynomial Approximation and Velocity Oscillation Bounds

Establishes higher-order cellwise Sobolev approximation theory on shape-regular $d$-dimensional
Weak Galerkin polytopal partitions (`WeakGalerkin.PolytopalPartition`), together with cellwise
$L^\infty$ constant velocity approximation and supporting-face geometry for polyhedral cells:

1. **Directional derivative seminorms and polynomial primitives**: contraction bounds for weak
   directional derivatives in $W^{m,2}(K)$ and multivariate polynomial coordinate primitives.
2. **Cellwise Bramble--Hilbert and $L^2$-projection approximation**: uniform polynomial
   approximation in all $W^{j,2}(K)$ seminorms (`exists_cell_poly_wkp_approx`) and $L^2$-orthogonal
   projection error bounds (`exists_projCell_sobolev_seminorm_approx`, `exists_projCell_l2_approx`,
   `exists_projCell_h1_approx`).
3. **Velocity approximation and supporting-face geometry**: cellwise $L^\infty$ constant
   approximation for $[W^{1,\infty}(\Omega)]^d$ vector fields (`exists_vec_const_linf_approx`) and
   supporting-face verification for convex polyhedra (`isInwardSupportingFace_of_openPolyhedron`).

## Main declarations

* `WeakGalerkin.exists_cell_poly_wkp_approx`,
  `WeakGalerkin.exists_projCell_sobolev_seminorm_approx`,
  `WeakGalerkin.exists_projCell_l2_approx`, `WeakGalerkin.exists_projCell_h1_approx`
* `WeakGalerkin.exists_vec_const_linf_approx`,
  `WeakGalerkin.isInwardSupportingFace_of_openPolyhedron`

## Formalization notes

None.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace WeakGalerkin

/-! ### 1. Directional Derivative Seminorm Bounds and Coordinate Polynomial Primitives -/

section LineDerivAndPrimitive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def contractLineL (v : E) :
    (j : ℕ) → IteratedGradient E (j + 1) →L[ℝ] IteratedGradient E j
  | 0 => LinearMap.toContinuousLinearMap
      { toFun := fun A : E →L[ℝ] E ↦ ContinuousLinearMap.adjoint A v
        map_add' := fun A B ↦ by simp
        map_smul' := fun c A ↦ by simp }
  | j + 1 => ContinuousLinearMap.compL ℝ E _ _ (contractLineL v j)

private lemma contractLineL_opNorm_le (v : E) : ∀ (j : ℕ), ‖contractLineL v j‖ ≤ ‖v‖
  | 0 => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun A ↦ by
      change ‖ContinuousLinearMap.adjoint A v‖ ≤ ‖v‖ * ‖A‖
      calc ‖ContinuousLinearMap.adjoint A v‖ ≤ ‖ContinuousLinearMap.adjoint A‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ v
        _ = ‖v‖ * ‖A‖ := by
            rw [LinearIsometryEquiv.norm_map (ContinuousLinearMap.adjoint (𝕜 := ℝ)) A, mul_comm]
  | j + 1 => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun A ↦ by
      change ‖(contractLineL v j).comp A‖ ≤ ‖v‖ * ‖A‖
      calc ‖(contractLineL v j).comp A‖ ≤ ‖contractLineL v j‖ * ‖A‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖v‖ * ‖A‖ := mul_le_mul_of_nonneg_right (contractLineL_opNorm_le v j) (norm_nonneg _)

private lemma iteratedGradient_lineDeriv_eq [MeasurableSpace E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} (v : E) :
    ∀ (k : ℕ) (u : Wkp mu Omega 2 (k + 2)) (d : Wkp mu Omega 2 (k + 1)),
      HasWeakLineDerivOn mu Omega (Wkp.value (k + 2) u) (Wkp.value (k + 1) d) v →
      Wkp.iteratedGradient k d = (contractLineL v k).compLp (Wkp.iteratedGradient (k + 1) u)
  | 0, u, d, hd => by
    obtain ⟨d', hd', hinner⟩ := Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq u v
    have hd_eq : d = d' := W1p.ext_value (Lp.ext
      ((EventuallyEq.of_eq (congrArg (⇑) (Wkp.value_one d))).symm.trans (hd.ae_eq hd')))
    subst hd_eq
    rw [Wkp.iteratedGradient_zero]
    let b := Module.finBasis ℝ E
    refine Lp.ext ?_
    filter_upwards [(contractLineL v 0).coeFn_compLp (Wkp.iteratedGradient 1 u),
      ae_all_iff.2 fun j ↦ hinner (b j)] with x hx1 hx2
    rw [hx1]
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [← b.sum_repr w, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, inner_smul_right]
    congr 1
    change ⟪W1p.gradient d x, b j⟫_ℝ =
      ⟪ContinuousLinearMap.adjoint (Wkp.iteratedGradient 1 u x) v, b j⟫_ℝ
    rw [hx2 j, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  | k + 1, u, d, hd => by
    have hd_lo : HasWeakLineDerivOn mu Omega
        (Wkp.value (k + 2) (Wkp.lowerOrder (k + 2) u))
        (Wkp.value (k + 1) (Wkp.lowerOrder (k + 1) d)) v := by
      simpa only [Wkp.value_succ] using hd
    have hih := iteratedGradient_lineDeriv_eq v k
      (Wkp.lowerOrder (k + 2) u) (Wkp.lowerOrder (k + 1) d) hd_lo
    have hae_eq : (Wkp.iteratedGradient k (Wkp.lowerOrder (k + 1) d) :
        E → IteratedGradient E k) =ᵐ[mu.restrict Omega]
        fun x ↦ (contractLineL v k)
          (Wkp.iteratedGradient (k + 1) (Wkp.lowerOrder (k + 2) u) x) := by
      rw [hih]; exact (contractLineL v k).coeFn_compLp _
    have hfd_lhs := Wkp.hasWeakFDerivOn_iteratedGradient k d
    have hfd_rhs := ((Wkp.hasWeakFDerivOn_iteratedGradient (k + 1) u).clm_comp
      (contractLineL v k)).congr_ae hae_eq.symm
    refine Lp.ext ?_
    filter_upwards [hfd_lhs.ae_eq hfd_rhs,
      (contractLineL v (k + 1)).coeFn_compLp (Wkp.iteratedGradient (k + 2) u)] with x hx hcomp
    rw [hcomp]
    ext h
    exact DFunLike.congr_fun hx h

private lemma wkpSeminorm_lineDeriv_le [MeasurableSpace E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {v : E} (hv : ‖v‖ = 1) (m : ℕ) (u : Wkp mu Omega 2 (m + 1)) (d : Wkp mu Omega 2 m)
    (hd : HasWeakLineDerivOn mu Omega (Wkp.value (m + 1) u) (Wkp.value m d) v) :
    wkpSeminorm m d ≤ wkpSeminorm (m + 1) u := by
  cases m with
  | zero =>
    have hline : HasWeakLineDerivOn mu Omega (Wkp.value 1 u)
        (fun x ↦ ⟪Wkp.iteratedGradient 0 u x, v⟫_ℝ) v := by
      refine ((Wkp.hasWeakFDerivOn_value u).hasWeakLineDerivOn v).congr_ae_deriv ?_
      exact Filter.Eventually.of_forall fun x ↦ by simp [real_inner_comm]
    rw [wkpSeminorm_zero, wkpSeminorm_succ]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hd.ae_eq hline] with x hx
    rw [hx, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hv, mul_one])
  | succ k =>
    rw [wkpSeminorm_succ, wkpSeminorm_succ, iteratedGradient_lineDeriv_eq v k u d hd]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [(contractLineL v k).coeFn_compLp (Wkp.iteratedGradient (k + 1) u)] with x hx
    rw [hx]
    exact ((contractLineL v k).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ((contractLineL_opNorm_le v k).trans_eq hv))

private def polyCoordPrimitive {d : ℕ} (i : Fin d) :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
  (MvPolynomial.basisMonomials (Fin d) ℝ).constr ℝ fun u ↦
    MvPolynomial.monomial (u + Finsupp.single i 1) (((u i : ℝ) + 1)⁻¹)

private lemma polyCoordPrimitive_monomial {d : ℕ} (i : Fin d) (u : Fin d →₀ ℕ) (a : ℝ) :
    polyCoordPrimitive i (MvPolynomial.monomial u a) =
      MvPolynomial.monomial (u + Finsupp.single i 1) (a / ((u i : ℝ) + 1)) := by
  have h1 : MvPolynomial.monomial u a = a • MvPolynomial.basisMonomials (Fin d) ℝ u := by
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul, polyCoordPrimitive, Module.Basis.constr_basis, MvPolynomial.smul_monomial,
    smul_eq_mul, div_eq_mul_inv]

private lemma pderiv_polyCoordPrimitive_self {d : ℕ} (i : Fin d) (P : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.pderiv i (polyCoordPrimitive i P) = P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q ihP ihQ => rw [map_add, map_add, ihP, ihQ]
  | monomial u a =>
    rw [polyCoordPrimitive_monomial, MvPolynomial.pderiv_monomial, add_tsub_cancel_right]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]
    have hne : (u i : ℝ) + 1 ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hne]

private lemma pderiv_polyCoordPrimitive_of_ne {d : ℕ} {i j : Fin d} (hij : j ≠ i)
    (P : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.pderiv j (polyCoordPrimitive i P) =
      polyCoordPrimitive i (MvPolynomial.pderiv j P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q ihP ihQ => simp only [map_add, ihP, ihQ]
  | monomial u a =>
    rw [polyCoordPrimitive_monomial, MvPolynomial.pderiv_monomial,
      MvPolynomial.pderiv_monomial, polyCoordPrimitive_monomial]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hij, add_zero]
    by_cases huj : u j = 0
    · simp [huj]
    · have hsub : u + Finsupp.single i 1 - Finsupp.single j 1 =
          (u - Finsupp.single j 1) + Finsupp.single i 1 := by
        ext k; simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
          Finsupp.single_apply]
        split_ifs with h1 h2 <;> subst_vars <;> simp_all
      have hui : ((u - Finsupp.single j 1) : Fin d →₀ ℕ) i = u i := by
        simp [Finsupp.single_eq_of_ne hij.symm]
      rw [hsub, hui, div_mul_eq_mul_div]

private lemma polyCoordPrimitive_mem_restrictTotalDegree {d k : ℕ} (i : Fin d)
    {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k) :
    polyCoordPrimitive i P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (k + 1) := by
  rw [MvPolynomial.restrictTotalDegree_eq_span] at hP
  induction hP using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, hu, rfl⟩ := h
    rw [polyCoordPrimitive_monomial]
    refine MvPolynomial.monomial_mem_restrictTotalDegree ?_ _
    have hu_deg : u.degree ≤ k := hu
    have hdeg : (u + Finsupp.single i 1).degree = u.degree + 1 := by
      rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
      simp [Finset.sum_add_distrib]
    omega
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
  | smul c _ _ ih1 => rw [map_smul]; exact Submodule.smul_mem _ c ih1

private lemma fderiv_eval_eq_eval_pderiv {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    let e := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (e z) P) x
      (EuclideanSpace.single i 1) = MvPolynomial.eval (e x) (MvPolynomial.pderiv i P) := by
  intro e
  have he_coord : ∀ (z : EuclideanSpace ℝ (Fin d)) (j : Fin d), e z j = z j := fun _ _ ↦ rfl
  have hdiff : ∀ Q : MvPolynomial (Fin d) ℝ,
      Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (e z) Q) := fun Q ↦
    ((contDiff_of_mem_polyFunSubmodule
      ((Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mpr
        ⟨Q, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le_rfl, fun _ ↦ rfl⟩)).of_le
      (WithTop.coe_le_coe.2 le_top)).differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0)
  induction P using MvPolynomial.induction_on' with
  | add P Q ihP ihQ =>
    have hsum : (fun z ↦ MvPolynomial.eval (e z) (P + Q)) =
        (fun z ↦ MvPolynomial.eval (e z) P) + (fun z ↦ MvPolynomial.eval (e z) Q) := by
      ext z; simp
    rw [hsum, fderiv_add (hdiff P x) (hdiff Q x), add_apply, ihP, ihQ, map_add, map_add]
  | monomial u a =>
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ a * ∏ j : Fin d, (z j) ^ (u j)
    have hfeq : (fun z ↦ MvPolynomial.eval (e z) (MvPolynomial.monomial u a)) = f :=
      funext fun z ↦ by simp [f, MvPolynomial.eval_monomial, Finsupp.prod_fintype, he_coord]
    have hprod_d : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, (z j) ^ (u j))
        (∑ j : Fin d, (∏ l ∈ Finset.univ.erase j, (x l) ^ (u l)) •
          (((u j : ℝ) * (x j) ^ (u j - 1)) • EuclideanSpace.proj (𝕜 := ℝ) j)) x :=
      HasFDerivAt.finsetProd fun j _ ↦ (hasDerivAt_pow (u j) (x j)).comp_hasFDerivAt x
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    rw [hfeq, (hprod_d.const_mul a).fderiv, smul_apply, sum_apply, smul_eq_mul,
      MvPolynomial.pderiv_monomial, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    simp only [smul_apply, PiLp.proj_apply, smul_eq_mul, he_coord]
    rw [Finset.sum_eq_single i]
    · by_cases hui : u i = 0
      · simp [hui]
      · rw [← Finset.mul_prod_erase Finset.univ
          (fun j : Fin d ↦ (x j) ^ ((u - Finsupp.single i 1 : Fin d →₀ ℕ) j)) (Finset.mem_univ i)]
        have her : ∏ j ∈ Finset.univ.erase i,
            (x j) ^ ((u - Finsupp.single i 1 : Fin d →₀ ℕ) j) =
            ∏ j ∈ Finset.univ.erase i, (x j) ^ (u j) :=
          Finset.prod_congr rfl fun j hj ↦ by
            rw [Finsupp.tsub_apply,
              Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), Nat.sub_zero]
        have hsingle : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) i = 1 := by
          simp
        rw [her]
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, hsingle]
        ring
    · intro j _ hji
      have h0 : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) j = 0 := by
        simp [hji]
      rw [h0]
      ring
    · intro hnot; exact absurd (Finset.mem_univ i) hnot

end LineDerivAndPrimitive

/-! ### 2. Cellwise Bramble--Hilbert and $L^2$-Projection Approximation -/

section BrambleHilbertAndProj

private lemma memLp_and_eLpNorm_sum_le {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ ∧
      eLpNorm (fun x ↦ ∑ i ∈ s, f i x) 2 μ ≤ ∑ i ∈ s, eLpNorm (f i) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hfs, hle⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact ⟨hfa.add hfs, (eLpNorm_add_le (by norm_num)).trans (add_le_add_right hle _)⟩

private lemma norm_iteratedGradient_le_sum_contractLineL {d : ℕ} :
    ∀ (r : ℕ) (A : IteratedGradient (EuclideanSpace ℝ (Fin d)) (r + 1)),
      ‖A‖ ≤ ∑ i : Fin d, ‖contractLineL (EuclideanSpace.single i (1 : ℝ)) r A‖
  | 0, A => ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun y ↦ by
    have hsq : ‖A y‖ ^ 2 ≤
        ‖A y‖ * ((∑ i : Fin d, ‖contractLineL (EuclideanSpace.single i (1 : ℝ)) 0 A‖) *
          ‖y‖) := by
      have hay : A y = ∑ i : Fin d, (A y i) • EuclideanSpace.single i (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      calc ‖A y‖ ^ 2 = ⟪A y, A y⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ∑ i : Fin d, (A y i) * ⟪A y, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
            conv_lhs => rhs; rw [hay]
            rw [inner_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [real_inner_smul_right]
        _ = ∑ i : Fin d, (A y i) *
              ⟪y, contractLineL (EuclideanSpace.single i (1 : ℝ)) 0 A⟫_ℝ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change (A y i) * ⟪A y, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
              (A y i) * ⟪y, ContinuousLinearMap.adjoint A (EuclideanSpace.single i (1 : ℝ))⟫_ℝ
            rw [← ContinuousLinearMap.adjoint_inner_right]
        _ ≤ ∑ i : Fin d, |A y i| *
              (‖y‖ * ‖contractLineL (EuclideanSpace.single i (1 : ℝ)) 0 A‖) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            calc (A y i) * ⟪y, contractLineL (EuclideanSpace.single i (1 : ℝ)) 0 A⟫_ℝ
                ≤ |A y i| * |⟪y, contractLineL (EuclideanSpace.single i (1 : ℝ)) 0 A⟫_ℝ| := by
                  rw [← abs_mul]; exact le_abs_self _
              _ ≤ |A y i| * (‖y‖ * ‖contractLineL (EuclideanSpace.single i (1 : ℝ)) 0 A‖) :=
                  mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
        _ ≤ ∑ i : Fin d, ‖A y‖ *
              (‖y‖ * ‖contractLineL (EuclideanSpace.single i (1 : ℝ)) 0 A‖) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
              (PiLp.norm_apply_le (A y) i) (by positivity)
        _ = ‖A y‖ * ((∑ i : Fin d, ‖contractLineL (EuclideanSpace.single i (1 : ℝ)) 0 A‖) *
              ‖y‖) := by
            simp_rw [← Finset.mul_sum]; ring
    rcases eq_or_lt_of_le (norm_nonneg (A y)) with h0 | hpos
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_left (by linarith [sq (‖A y‖)]) hpos
  | r + 1, A => ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun y ↦ by
    calc ‖A y‖ ≤ ∑ i : Fin d, ‖contractLineL (EuclideanSpace.single i (1 : ℝ)) r (A y)‖ :=
          norm_iteratedGradient_le_sum_contractLineL r (A y)
      _ = ∑ i : Fin d, ‖contractLineL (EuclideanSpace.single i (1 : ℝ)) (r + 1) A y‖ := rfl
      _ ≤ ∑ i : Fin d, ‖contractLineL (EuclideanSpace.single i (1 : ℝ)) (r + 1) A‖ * ‖y‖ :=
          Finset.sum_le_sum fun i _ ↦ ContinuousLinearMap.le_opNorm _ y
      _ = (∑ i : Fin d, ‖contractLineL (EuclideanSpace.single i (1 : ℝ)) (r + 1) A‖) * ‖y‖ :=
          (Finset.sum_mul _ _ _).symm

private def wkpCoordDerivFun {d : ℕ} (K_open : Opens (EuclideanSpace ℝ (Fin d)))
    (i : Fin d) {m : ℕ} (u : Wkp volume K_open 2 (m + 1)) : Wkp volume K_open 2 m :=
  (Wkp.exists_hasWeakLineDerivOn_value m u (EuclideanSpace.single i (1 : ℝ))).choose

private lemma hasWeakLineDerivOn_wkpCoordDerivFun {d : ℕ}
    (K_open : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin d) {m : ℕ}
    (u : Wkp volume K_open 2 (m + 1)) :
    HasWeakLineDerivOn volume K_open (Wkp.value (m + 1) u)
      (Wkp.value m (wkpCoordDerivFun K_open i u)) (EuclideanSpace.single i (1 : ℝ)) :=
  (Wkp.exists_hasWeakLineDerivOn_value m u (EuclideanSpace.single i (1 : ℝ))).choose_spec

private lemma eq_wkpCoordDerivFun {d : ℕ} {K_open : Opens (EuclideanSpace ℝ (Fin d))}
    {i : Fin d} {m : ℕ} {u : Wkp volume K_open 2 (m + 1)} {w : Wkp volume K_open 2 m}
    (hw : HasWeakLineDerivOn volume K_open (Wkp.value (m + 1) u) (Wkp.value m w)
      (EuclideanSpace.single i (1 : ℝ))) :
    w = wkpCoordDerivFun K_open i u :=
  Wkp.ext m (Lp.ext (hw.ae_eq (hasWeakLineDerivOn_wkpCoordDerivFun K_open i u)))

private lemma wkpCoordDerivFun_add {d : ℕ} (K_open : Opens (EuclideanSpace ℝ (Fin d)))
    (i : Fin d) {m : ℕ} (u v : Wkp volume K_open 2 (m + 1)) :
    wkpCoordDerivFun K_open i (u + v) =
      wkpCoordDerivFun K_open i u + wkpCoordDerivFun K_open i v := by
  symm; refine eq_wkpCoordDerivFun ?_
  have h1 := (hasWeakLineDerivOn_wkpCoordDerivFun K_open i u).add
    (hasWeakLineDerivOn_wkpCoordDerivFun K_open i v)
  refine (h1.congr_ae ?_).congr_ae_deriv ?_
  · rw [Wkp.value_add]
    exact (Lp.coeFn_add (Wkp.value (m + 1) u) (Wkp.value (m + 1) v)).symm
  · rw [Wkp.value_add]
    exact (Lp.coeFn_add (Wkp.value m (wkpCoordDerivFun K_open i u))
      (Wkp.value m (wkpCoordDerivFun K_open i v))).symm

private lemma wkpCoordDerivFun_smul {d : ℕ} (K_open : Opens (EuclideanSpace ℝ (Fin d)))
    (i : Fin d) {m : ℕ} (c : ℝ) (u : Wkp volume K_open 2 (m + 1)) :
    wkpCoordDerivFun K_open i (c • u) = c • wkpCoordDerivFun K_open i u := by
  symm; refine eq_wkpCoordDerivFun ?_
  have h1 := (hasWeakLineDerivOn_wkpCoordDerivFun K_open i u).const_smul c
  refine (h1.congr_ae ?_).congr_ae_deriv ?_
  · rw [Wkp.value_smul]; exact (Lp.coeFn_smul c (Wkp.value (m + 1) u)).symm
  · rw [Wkp.value_smul]
    exact (Lp.coeFn_smul c (Wkp.value m (wkpCoordDerivFun K_open i u))).symm

private lemma wkpCoordDerivFun_sub {d : ℕ} (K_open : Opens (EuclideanSpace ℝ (Fin d)))
    (i : Fin d) {m : ℕ} (u v : Wkp volume K_open 2 (m + 1)) :
    wkpCoordDerivFun K_open i (u - v) =
      wkpCoordDerivFun K_open i u - wkpCoordDerivFun K_open i v := by
  rw [sub_eq_add_neg, wkpCoordDerivFun_add, ← neg_one_smul ℝ v, wkpCoordDerivFun_smul,
    neg_one_smul, ← sub_eq_add_neg]

private lemma wkpCoordDerivFun_lowerOrder {d : ℕ} (K_open : Opens (EuclideanSpace ℝ (Fin d)))
    (i : Fin d) {m j : ℕ} (hjm : j ≤ m) (u : Wkp volume K_open 2 (m + 1)) :
    wkpLowerTo hjm (wkpCoordDerivFun K_open i u) =
      wkpCoordDerivFun K_open i (wkpLowerTo (Nat.succ_le_succ hjm) u) := by
  refine eq_wkpCoordDerivFun ?_
  simpa only [value_wkpLowerTo] using hasWeakLineDerivOn_wkpCoordDerivFun K_open i u

private lemma wkpCoordDerivFun_comm {d : ℕ} (K_open : Opens (EuclideanSpace ℝ (Fin d)))
    (i j : Fin d) {m : ℕ} (u : Wkp volume K_open 2 (m + 2)) :
    wkpCoordDerivFun K_open i (wkpCoordDerivFun K_open j u) =
      wkpCoordDerivFun K_open j (wkpCoordDerivFun K_open i u) := by
  let E := EuclideanSpace ℝ (Fin d)
  let u₂ : Wkp volume K_open 2 2 := wkpLowerTo (by omega : 2 ≤ m + 2) u
  have hval : ∀ a b : Fin d,
      (Wkp.value m (wkpCoordDerivFun K_open a (wkpCoordDerivFun K_open b u)) : E → ℝ)
        =ᵐ[volume.restrict (K_open : Set E)]
        fun x ↦ ⟪Wkp.iteratedGradient 1 u₂ x (EuclideanSpace.single a (1 : ℝ)),
          EuclideanSpace.single b (1 : ℝ)⟫_ℝ := fun a b ↦ by
    obtain ⟨db, hdb, hinner⟩ :=
      Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq u₂
        (EuclideanSpace.single b (1 : ℝ))
    have hdb_val : (Wkp.value (m + 1) (wkpCoordDerivFun K_open b u) : E → ℝ)
        =ᵐ[volume.restrict (K_open : Set E)] W1p.value db := by
      refine (hasWeakLineDerivOn_wkpCoordDerivFun K_open b u).ae_eq ?_
      simpa only [u₂, value_wkpLowerTo] using hdb
    have ha1 : HasWeakLineDerivOn volume K_open
        (Wkp.value (m + 1) (wkpCoordDerivFun K_open b u))
        (fun x ↦ ⟪W1p.gradient db x, EuclideanSpace.single a (1 : ℝ)⟫_ℝ)
        (EuclideanSpace.single a (1 : ℝ)) :=
      ((W1p.hasWeakFDerivOn db).hasWeakLineDerivOn
        (EuclideanSpace.single a (1 : ℝ))).congr_ae hdb_val.symm
    refine ((hasWeakLineDerivOn_wkpCoordDerivFun K_open a
      (wkpCoordDerivFun K_open b u)).ae_eq ha1).trans ?_
    filter_upwards [hinner (EuclideanSpace.single a (1 : ℝ))] with x hx
    rw [hx, real_inner_comm]
  refine Wkp.ext m (Lp.ext ?_)
  filter_upwards [hval i j, hval j i,
    Wkp.inner_iteratedGradient_one_apply_ae_eq u₂
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))]
    with x h1 h2 hsym
  exact h1.trans (hsym.trans h2.symm)

private lemma wkpSeminorm_wkpCoordDerivFun_le {d : ℕ}
    (K_open : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin d) {m : ℕ}
    (u : Wkp volume K_open 2 (m + 1)) :
    wkpSeminorm m (wkpCoordDerivFun K_open i u) ≤ wkpSeminorm (m + 1) u :=
  wkpSeminorm_lineDeriv_le (norm_single_one i) m u (wkpCoordDerivFun K_open i u)
    (hasWeakLineDerivOn_wkpCoordDerivFun K_open i u)

private lemma wkpSeminorm_succ_le_sum_wkpCoordDerivFun {d : ℕ}
    (K_open : Opens (EuclideanSpace ℝ (Fin d)))
    (hKbdd : Bornology.IsBounded (K_open : Set (EuclideanSpace ℝ (Fin d))))
    (j : ℕ) (v : Wkp volume K_open 2 (j + 1)) :
    wkpSeminorm (j + 1) v ≤ ∑ i : Fin d, wkpSeminorm j (wkpCoordDerivFun K_open i v) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μK := volume.restrict (K_open : Set E)
  have _ : IsFiniteMeasure μK := isFiniteMeasure_restrict.mpr hKbdd.measure_lt_top.ne
  cases j with
  | zero =>
    rw [wkpSeminorm_one]
    have hcomp : ∀ i : Fin d,
        (Wkp.value 0 (wkpCoordDerivFun K_open i v) : E → ℝ) =ᵐ[μK]
          fun x ↦ ⟪EuclideanSpace.single i (1 : ℝ), W1p.gradient v x⟫_ℝ := fun i ↦ by
      have h1 : HasWeakLineDerivOn volume K_open (Wkp.value 1 v)
          (fun x ↦ ⟪EuclideanSpace.single i (1 : ℝ), W1p.gradient v x⟫_ℝ)
          (EuclideanSpace.single i (1 : ℝ)) := by
        rw [Wkp.value_one v]
        refine ((W1p.hasWeakFDerivOn v).hasWeakLineDerivOn
          (EuclideanSpace.single i (1 : ℝ))).congr_ae_deriv ?_
        exact Filter.Eventually.of_forall fun x ↦ by simp [real_inner_comm]
      exact (hasWeakLineDerivOn_wkpCoordDerivFun K_open i v).ae_eq h1
    have hsum_mem := memLp_and_eLpNorm_sum_le Finset.univ
      (fun i x ↦ ‖Wkp.value 0 (wkpCoordDerivFun K_open i v) x‖)
      (fun i _ ↦ (Lp.memLp _).norm)
    have hpt : ∀ᵐ x ∂μK, ‖W1p.gradient v x‖ ≤
        ∑ i : Fin d, ‖Wkp.value 0 (wkpCoordDerivFun K_open i v) x‖ := by
      filter_upwards [ae_all_iff.2 hcomp] with x hx
      have hvec : W1p.gradient v x =
          ∑ i : Fin d, (W1p.gradient v x i) • EuclideanSpace.single i (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      calc ‖W1p.gradient v x‖
          = ‖∑ i : Fin d, (W1p.gradient v x i) • EuclideanSpace.single i (1 : ℝ)‖ := by
            conv_lhs => rw [hvec]
        _ ≤ ∑ i : Fin d, ‖(W1p.gradient v x i) • EuclideanSpace.single i (1 : ℝ)‖ :=
            norm_sum_le _ _
        _ = ∑ i : Fin d, |⟪EuclideanSpace.single i (1 : ℝ), W1p.gradient v x⟫_ℝ| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_smul, norm_single_one, mul_one, Real.norm_eq_abs,
              EuclideanSpace.inner_single_left, map_one, one_mul]
        _ = ∑ i : Fin d, ‖Wkp.value 0 (wkpCoordDerivFun K_open i v) x‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← hx i, Real.norm_eq_abs]
    rw [Lp.norm_def]
    have h1 : eLpNorm (W1p.gradient v) 2 μK ≤
        eLpNorm (fun x ↦ ∑ i : Fin d, ‖Wkp.value 0 (wkpCoordDerivFun K_open i v) x‖) 2 μK :=
      eLpNorm_mono_ae (Lp.aestronglyMeasurable _) (by
        filter_upwards [hpt] with x hx
        rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)])
    have h2 := (ENNReal.toReal_mono
      (ENNReal.sum_ne_top.2 fun i _ ↦ (Lp.memLp _).norm.eLpNorm_ne_top)
      (h1.trans hsum_mem.2))
    rw [ENNReal.toReal_sum fun i _ ↦ (Lp.memLp _).norm.eLpNorm_ne_top] at h2
    refine h2.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [wkpSeminorm_zero, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable _)]
  | succ r =>
    rw [wkpSeminorm_succ]
    have hcomp : ∀ i : Fin d,
        Wkp.iteratedGradient r (wkpCoordDerivFun K_open i v) =
          (contractLineL (EuclideanSpace.single i (1 : ℝ)) r).compLp
            (Wkp.iteratedGradient (r + 1) v) := fun i ↦
      iteratedGradient_lineDeriv_eq (EuclideanSpace.single i (1 : ℝ)) r v
        (wkpCoordDerivFun K_open i v) (hasWeakLineDerivOn_wkpCoordDerivFun K_open i v)
    have hsum_mem := memLp_and_eLpNorm_sum_le Finset.univ
      (fun i x ↦ ‖Wkp.iteratedGradient r (wkpCoordDerivFun K_open i v) x‖)
      (fun i _ ↦ (Lp.memLp _).norm)
    have hpt : ∀ᵐ x ∂μK, ‖Wkp.iteratedGradient (r + 1) v x‖ ≤
        ∑ i : Fin d, ‖Wkp.iteratedGradient r (wkpCoordDerivFun K_open i v) x‖ := by
      filter_upwards [ae_all_iff.2 fun i ↦
        (hcomp i ▸ (contractLineL (EuclideanSpace.single i (1 : ℝ)) r).coeFn_compLp
          (Wkp.iteratedGradient (r + 1) v))] with x hx
      refine (norm_iteratedGradient_le_sum_contractLineL r
        (Wkp.iteratedGradient (r + 1) v x)).trans_eq ?_
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hx i]
    rw [Lp.norm_def]
    have h1 : eLpNorm (Wkp.iteratedGradient (r + 1) v) 2 μK ≤
        eLpNorm (fun x ↦ ∑ i : Fin d,
          ‖Wkp.iteratedGradient r (wkpCoordDerivFun K_open i v) x‖) 2 μK :=
      eLpNorm_mono_ae (Lp.aestronglyMeasurable _) (by
        filter_upwards [hpt] with x hx
        rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)])
    have h2 := (ENNReal.toReal_mono
      (ENNReal.sum_ne_top.2 fun i _ ↦ (Lp.memLp _).norm.eLpNorm_ne_top)
      (h1.trans hsum_mem.2))
    rw [ENNReal.toReal_sum fun i _ ↦ (Lp.memLp _).norm.eLpNorm_ne_top] at h2
    refine h2.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [wkpSeminorm_succ, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable _)]

private lemma pderiv_mem_restrictTotalDegree {d k : ℕ} (i : Fin d)
    {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (k + 1)) :
    MvPolynomial.pderiv i P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k := by
  rw [MvPolynomial.restrictTotalDegree_eq_span] at hP
  induction hP using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, hu, rfl⟩ := h
    rw [MvPolynomial.pderiv_monomial]
    by_cases hui : u i = 0
    · simp [hui]
    · refine MvPolynomial.monomial_mem_restrictTotalDegree ?_ _
      have hu_deg : u.degree ≤ k + 1 := hu
      have hle : Finsupp.single i 1 ≤ u :=
        Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hui)
      have hdeg : (u - Finsupp.single i 1).degree + 1 = u.degree := by
        have h1 : (u - Finsupp.single i 1 + Finsupp.single i 1).degree = u.degree := by
          rw [tsub_add_cancel_of_le hle]
        rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum] at h1 ⊢
        simpa [Finset.sum_add_distrib] using h1
      omega
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
  | smul c _ _ ih1 => rw [Derivation.map_smul]; exact Submodule.smul_mem _ c ih1

private lemma exists_mvPolynomial_pderiv_eq {d k : ℕ}
    (P : Fin d → MvPolynomial (Fin d) ℝ)
    (hP : ∀ i, P i ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k)
    (hcomm : ∀ i j, MvPolynomial.pderiv i (P j) = MvPolynomial.pderiv j (P i)) :
    ∃ Q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (k + 1),
      ∀ i : Fin d, MvPolynomial.pderiv i Q = P i := by
  have hstep : ∀ n : ℕ, n ≤ d →
      ∃ Q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (k + 1),
        ∀ i : Fin d, i.1 < n → MvPolynomial.pderiv i Q = P i := by
    intro n; induction n with
    | zero => intro _; exact ⟨0, Submodule.zero_mem _, fun i hi ↦ by omega⟩
    | succ n ih =>
      intro hn
      obtain ⟨Q', hQ'_mem, hQ'⟩ := ih (Nat.le_of_succ_le hn)
      let i₀ : Fin d := ⟨n, hn⟩
      have hdiff_mem : P i₀ - MvPolynomial.pderiv i₀ Q' ∈
          MvPolynomial.restrictTotalDegree (Fin d) ℝ k :=
        Submodule.sub_mem _ (hP i₀) (pderiv_mem_restrictTotalDegree i₀ hQ'_mem)
      refine ⟨Q' + polyCoordPrimitive i₀ (P i₀ - MvPolynomial.pderiv i₀ Q'),
        Submodule.add_mem _ hQ'_mem (polyCoordPrimitive_mem_restrictTotalDegree i₀ hdiff_mem),
        fun i hi ↦ ?_⟩
      rcases eq_or_ne i i₀ with rfl | hii₀
      · rw [map_add, pderiv_polyCoordPrimitive_self, add_sub_cancel]
      · have hin : i.1 < n := by
          have : i.1 ≠ n := fun h ↦ hii₀ (Fin.ext h)
          omega
        rw [map_add, hQ' i hin, pderiv_polyCoordPrimitive_of_ne hii₀, map_sub,
          hcomm i i₀, MvPolynomial.pderiv_comm i i₀, hQ' i hin, sub_self, map_zero, add_zero]
  obtain ⟨Q, hQ_mem, hQ⟩ := hstep d le_rfl
  exact ⟨Q, hQ_mem, fun i ↦ hQ i i.isLt⟩

private def polyEvalSubmodule {d : ℕ} (k : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k) :
    Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k :=
  ⟨fun z ↦ MvPolynomial.eval (WithLp.linearEquiv 2 ℝ (Fin d → ℝ) z) P,
    (Module.mem_polyFunSubmodule_iff_of_linearEquiv
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ))).mpr ⟨P, hP, fun _ ↦ rfl⟩⟩

private lemma wkpCoordDerivFun_polyToCellWkp {d : ℕ}
    (K_open : Opens (EuclideanSpace ℝ (Fin d)))
    (hKbdd : Bornology.IsBounded (K_open : Set (EuclideanSpace ℝ (Fin d))))
    (i : Fin d) {k m : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (k + 1)) :
    wkpCoordDerivFun K_open i
        (polyToCellWkp K_open hKbdd (k + 1) (m + 1) (polyEvalSubmodule (k + 1) P hP)) =
      polyToCellWkp K_open hKbdd k m
        (polyEvalSubmodule k (MvPolynomial.pderiv i P)
          (pderiv_mem_restrictTotalDegree i hP)) := by
  symm; refine eq_wkpCoordDerivFun ?_
  let e := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ MvPolynomial.eval (e z) P
  let df : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ MvPolynomial.eval (e z) (MvPolynomial.pderiv i P)
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f :=
    contDiff_of_mem_polyFunSubmodule (polyEvalSubmodule (k + 1) P hP).2
  have hfd : HasWeakFDerivOn volume K_open f (fderiv ℝ f) :=
    hasWeakFDerivOn_of_differentiableOn
      ((hf_cd.continuous_fderiv
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)).continuousOn.locallyIntegrableOn
        K_open.isOpen.measurableSet)
      fun x _ ↦ (hf_cd.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)) x
  have hline : HasWeakLineDerivOn volume K_open f df (EuclideanSpace.single i (1 : ℝ)) := by
    refine (hfd.hasWeakLineDerivOn (EuclideanSpace.single i (1 : ℝ))).congr_ae_deriv ?_
    exact Filter.Eventually.of_forall fun x ↦ fderiv_eval_eq_eval_pderiv P x i
  exact (hline.congr_ae
    (value_polyToCellWkp_ae K_open hKbdd (k + 1) (m + 1)
      (polyEvalSubmodule (k + 1) P hP)).symm).congr_ae_deriv
    (value_polyToCellWkp_ae K_open hKbdd k m
      (polyEvalSubmodule k (MvPolynomial.pderiv i P)
        (pderiv_mem_restrictTotalDegree i hP))).symm

private lemma integrableOn_wkpValue {d : ℕ} (K_open : Opens (EuclideanSpace ℝ (Fin d)))
    (hKbdd : Bornology.IsBounded (K_open : Set (EuclideanSpace ℝ (Fin d))))
    (m : ℕ) (u : Wkp volume K_open 2 m) :
    IntegrableOn (Wkp.value m u) (K_open : Set (EuclideanSpace ℝ (Fin d))) volume := by
  have _ : IsFiniteMeasure (volume.restrict (K_open : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hKbdd.measure_lt_top.ne
  exact (Lp.memLp (Wkp.value m u)).integrable one_le_two

private lemma setAverage_wkpValue_sub {d : ℕ} (K_open : Opens (EuclideanSpace ℝ (Fin d)))
    (hKbdd : Bornology.IsBounded (K_open : Set (EuclideanSpace ℝ (Fin d))))
    (m : ℕ) (u v : Wkp volume K_open 2 m) :
    (⨍ x in (K_open : Set (EuclideanSpace ℝ (Fin d))), Wkp.value m (u - v) x) =
      (⨍ x in (K_open : Set (EuclideanSpace ℝ (Fin d))), Wkp.value m u x) -
        (⨍ x in (K_open : Set (EuclideanSpace ℝ (Fin d))), Wkp.value m v x) := by
  rw [setAverage_eq, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← mul_sub, ← integral_sub (integrableOn_wkpValue K_open hKbdd m u)
      (integrableOn_wkpValue K_open hKbdd m v)]
  congr 1
  refine integral_congr_ae ?_
  have hsub : Wkp.value m (u - v) = Wkp.value m u - Wkp.value m v := by
    simp only [← Wkp.valueL_apply, map_sub]
  filter_upwards [Lp.coeFn_sub (Wkp.value m u) (Wkp.value m v)] with x hx
  rw [hsub, hx, Pi.sub_apply]

private lemma setAverage_polyToCellWkp {d : ℕ} (K_open : Opens (EuclideanSpace ℝ (Fin d)))
    (hKbdd : Bornology.IsBounded (K_open : Set (EuclideanSpace ℝ (Fin d))))
    (k m : ℕ) (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    (⨍ x in (K_open : Set (EuclideanSpace ℝ (Fin d))),
        Wkp.value m (polyToCellWkp K_open hKbdd k m q) x) =
      ⨍ x in (K_open : Set (EuclideanSpace ℝ (Fin d))), q.1 x := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  congr 1
  exact integral_congr_ae (value_polyToCellWkp_ae K_open hKbdd k m q)

private def ZeroAllMoments {d : ℕ} (K_open : Opens (EuclideanSpace ℝ (Fin d))) :
    ∀ (m : ℕ), Wkp volume K_open 2 (m + 1) → Prop
  | 0, u => (⨍ x in (K_open : Set (EuclideanSpace ℝ (Fin d))), Wkp.value 1 u x) = 0
  | m + 1, u =>
      (⨍ x in (K_open : Set (EuclideanSpace ℝ (Fin d))), Wkp.value (m + 2) u x) = 0 ∧
        ∀ i : Fin d, ZeroAllMoments K_open m (wkpCoordDerivFun K_open i u)

private lemma zeroAllMoments_sub {d : ℕ} (K_open : Opens (EuclideanSpace ℝ (Fin d)))
    (hKbdd : Bornology.IsBounded (K_open : Set (EuclideanSpace ℝ (Fin d)))) :
    ∀ (m : ℕ) {u v : Wkp volume K_open 2 (m + 1)},
      ZeroAllMoments K_open m u → ZeroAllMoments K_open m v → ZeroAllMoments K_open m (u - v)
  | 0, u, v, hu, hv => by
    change (⨍ x in (K_open : Set _), Wkp.value 1 (u - v) x) = 0
    rw [setAverage_wkpValue_sub K_open hKbdd 1 u v, hu, hv, sub_zero]
  | m + 1, u, v, hu, hv => by
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [setAverage_wkpValue_sub K_open hKbdd (m + 2) u v, hu.1, hv.1, sub_zero]
    · rw [wkpCoordDerivFun_sub]
      exact zeroAllMoments_sub K_open hKbdd m (hu.2 i) (hv.2 i)

private lemma zeroAllMoments_poly_eq_zero {d : ℕ} (K_open : Opens (EuclideanSpace ℝ (Fin d)))
    (hKne : (K_open : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hKbdd : Bornology.IsBounded (K_open : Set (EuclideanSpace ℝ (Fin d)))) :
    ∀ (m : ℕ) (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m),
      ZeroAllMoments K_open m (polyToCellWkp K_open hKbdd m (m + 1) q) → q = 0
  | 0, q, hq => by
    obtain ⟨c, hc⟩ := mem_polyFunSubmodule_zero_iff.mp q.2
    have hK_ne0 : volume (K_open : Set (EuclideanSpace ℝ (Fin d))) ≠ 0 :=
      (Measure.measure_pos_of_nonempty_interior volume
        (by rw [K_open.isOpen.interior_eq]; exact hKne)).ne'
    have havg : (⨍ x in (K_open : Set _),
        Wkp.value 1 (polyToCellWkp K_open hKbdd 0 1 q) x) = c := by
      rw [setAverage_polyToCellWkp, hc]
      exact setAverage_const hK_ne0 hKbdd.measure_lt_top.ne c
    have hc0 : c = 0 := havg.symm.trans hq
    exact Subtype.ext (by rw [hc, hc0]; rfl)
  | m + 1, q, hq => by
    let e := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
    obtain ⟨P, hP_mem, hP_eq⟩ := (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mp q.2
    have hq_pe : q = polyEvalSubmodule (m + 1) P hP_mem :=
      Subtype.ext (funext fun x ↦ hP_eq x)
    have hpderiv0 : ∀ i : Fin d,
        polyEvalSubmodule m (MvPolynomial.pderiv i P)
          (pderiv_mem_restrictTotalDegree i hP_mem) = 0 := fun i ↦ by
      refine zeroAllMoments_poly_eq_zero K_open hKne hKbdd m _ ?_
      rw [← wkpCoordDerivFun_polyToCellWkp K_open hKbdd i P hP_mem, ← hq_pe]
      exact hq.2 i
    have hfderiv0 : ∀ x : EuclideanSpace ℝ (Fin d), fderiv ℝ q.1 x = 0 := fun x ↦ by
      ext v
      have hv : v = ∑ i : Fin d, (v i) • EuclideanSpace.single i (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, show q.1 = fun z ↦ MvPolynomial.eval (e z) P from funext hP_eq,
        fderiv_eval_eq_eval_pderiv P x i,
        show MvPolynomial.eval (e x) (MvPolynomial.pderiv i P) =
          (polyEvalSubmodule m (MvPolynomial.pderiv i P)
            (pderiv_mem_restrictTotalDegree i hP_mem)).1 x from rfl,
        hpderiv0 i, Submodule.coe_zero, Pi.zero_apply, mul_zero]
    have hconst : ∀ x : EuclideanSpace ℝ (Fin d), q.1 x = q.1 0 := fun x ↦
      is_const_of_fderiv_eq_zero
        ((contDiff_of_mem_polyFunSubmodule q.2).differentiable
          (by simp : (∞ : WithTop ℕ∞) ≠ 0))
        hfderiv0 x 0
    have hK_ne0 : volume (K_open : Set (EuclideanSpace ℝ (Fin d))) ≠ 0 :=
      (Measure.measure_pos_of_nonempty_interior volume
        (by rw [K_open.isOpen.interior_eq]; exact hKne)).ne'
    have havg : (⨍ x in (K_open : Set _),
        Wkp.value (m + 2) (polyToCellWkp K_open hKbdd (m + 1) (m + 2) q) x) = q.1 0 := by
      rw [setAverage_polyToCellWkp]
      have hfn : (⨍ x in (K_open : Set _), q.1 x) =
          ⨍ _ in (K_open : Set (EuclideanSpace ℝ (Fin d))), q.1 0 := by
        rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
        congr 1; exact setIntegral_congr_fun K_open.isOpen.measurableSet fun x _ ↦ hconst x
      rw [hfn]; exact setAverage_const hK_ne0 hKbdd.measure_lt_top.ne (q.1 0)
    have hq0 : q.1 0 = 0 := havg.symm.trans hq.1
    exact Subtype.ext (funext fun x ↦ (hconst x).trans hq0)

private lemma exists_poly_zeroAllMoments {d : ℕ} (K_open : Opens (EuclideanSpace ℝ (Fin d)))
    (hKne : (K_open : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hKbdd : Bornology.IsBounded (K_open : Set (EuclideanSpace ℝ (Fin d)))) :
    ∀ (m : ℕ) (u : Wkp volume K_open 2 (m + 1)),
      ∃ q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m,
        ZeroAllMoments K_open m (u - polyToCellWkp K_open hKbdd m (m + 1) q)
  | 0, u => by
    let c₀ : ℝ := ⨍ x in (K_open : Set (EuclideanSpace ℝ (Fin d))), Wkp.value 1 u x
    let q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 0 :=
      ⟨fun _ ↦ c₀, mem_polyFunSubmodule_zero_iff.2 ⟨c₀, rfl⟩⟩
    have hK_ne0 : volume (K_open : Set (EuclideanSpace ℝ (Fin d))) ≠ 0 :=
      (Measure.measure_pos_of_nonempty_interior volume
        (by rw [K_open.isOpen.interior_eq]; exact hKne)).ne'
    refine ⟨q, ?_⟩
    change (⨍ x in (K_open : Set _),
      Wkp.value 1 (u - polyToCellWkp K_open hKbdd 0 1 q) x) = 0
    rw [setAverage_wkpValue_sub K_open hKbdd 1, setAverage_polyToCellWkp]
    have hcq : (⨍ x in (K_open : Set _), q.1 x) = c₀ :=
      setAverage_const hK_ne0 hKbdd.measure_lt_top.ne c₀
    rw [hcq, sub_self]
  | m + 1, u => by
    let e := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
    have hih : ∀ i : Fin d, ∃ q_i : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m,
        ZeroAllMoments K_open m
          (wkpCoordDerivFun K_open i u - polyToCellWkp K_open hKbdd m (m + 1) q_i) :=
      fun i ↦ exists_poly_zeroAllMoments K_open hKne hKbdd m (wkpCoordDerivFun K_open i u)
    let q_fun : Fin d → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m :=
      fun i ↦ (hih i).choose
    have hq_spec : ∀ i : Fin d, ZeroAllMoments K_open m
        (wkpCoordDerivFun K_open i u - polyToCellWkp K_open hKbdd m (m + 1) (q_fun i)) :=
      fun i ↦ (hih i).choose_spec
    have hP_ex : ∀ i : Fin d, ∃ P_i ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ m,
        ∀ x, (q_fun i).1 x = MvPolynomial.eval (e x) P_i :=
      fun i ↦ (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mp (q_fun i).2
    let P : Fin d → MvPolynomial (Fin d) ℝ := fun i ↦ (hP_ex i).choose
    have hP_mem : ∀ i : Fin d, P i ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ m :=
      fun i ↦ (hP_ex i).choose_spec.1
    have hP_eq : ∀ i : Fin d, ∀ x, (q_fun i).1 x = MvPolynomial.eval (e x) (P i) :=
      fun i ↦ (hP_ex i).choose_spec.2
    have hq_pe : ∀ i : Fin d, q_fun i = polyEvalSubmodule m (P i) (hP_mem i) :=
      fun i ↦ Subtype.ext (funext fun x ↦ hP_eq i x)
    have hcomm : ∀ i j : Fin d, MvPolynomial.pderiv i (P j) = MvPolynomial.pderiv j (P i) := by
      intro i j
      cases m with
      | zero =>
        obtain ⟨cj, hcj⟩ := mem_polyFunSubmodule_zero_iff.mp (q_fun j).2
        obtain ⟨ci, hci⟩ := mem_polyFunSubmodule_zero_iff.mp (q_fun i).2
        apply MvPolynomial.funext; intro y
        let x : EuclideanSpace ℝ (Fin d) := e.symm y
        have hy : e x = y := e.apply_symm_apply y
        rw [← hy, ← fderiv_eval_eq_eval_pderiv (P j) x i,
          ← fderiv_eval_eq_eval_pderiv (P i) x j]
        have hf1 : (fun z ↦ MvPolynomial.eval (e z) (P j)) = fun _ ↦ cj :=
          funext fun z ↦ (hP_eq j z).symm.trans (congrFun hcj z)
        have hf2 : (fun z ↦ MvPolynomial.eval (e z) (P i)) = fun _ ↦ ci :=
          funext fun z ↦ (hP_eq i z).symm.trans (congrFun hci z)
        rw [hf1, hf2]; simp
      | succ m' =>
        have hdiff0 : polyEvalSubmodule m'
            (MvPolynomial.pderiv i (P j) - MvPolynomial.pderiv j (P i))
            (Submodule.sub_mem _ (pderiv_mem_restrictTotalDegree i (hP_mem j))
              (pderiv_mem_restrictTotalDegree j (hP_mem i))) = 0 := by
          refine zeroAllMoments_poly_eq_zero K_open hKne hKbdd m' _ ?_
          have hlin : polyToCellWkp K_open hKbdd m' (m' + 1) (polyEvalSubmodule m'
              (MvPolynomial.pderiv i (P j) - MvPolynomial.pderiv j (P i))
              (Submodule.sub_mem _ (pderiv_mem_restrictTotalDegree i (hP_mem j))
                (pderiv_mem_restrictTotalDegree j (hP_mem i)))) =
              polyToCellWkp K_open hKbdd m' (m' + 1) (polyEvalSubmodule m'
                (MvPolynomial.pderiv i (P j)) (pderiv_mem_restrictTotalDegree i (hP_mem j))) -
              polyToCellWkp K_open hKbdd m' (m' + 1) (polyEvalSubmodule m'
                (MvPolynomial.pderiv j (P i)) (pderiv_mem_restrictTotalDegree j (hP_mem i))) := by
            rw [← map_sub]; congr 1; ext x; simp [polyEvalSubmodule]
          rw [hlin, ← wkpCoordDerivFun_polyToCellWkp K_open hKbdd i (P j) (hP_mem j),
            ← wkpCoordDerivFun_polyToCellWkp K_open hKbdd j (P i) (hP_mem i),
            ← hq_pe j, ← hq_pe i]
          have hij := (hq_spec j).2 i
          have hji := (hq_spec i).2 j
          rw [wkpCoordDerivFun_sub] at hij hji
          have heq_sub :
              wkpCoordDerivFun K_open i (polyToCellWkp K_open hKbdd (m' + 1) (m' + 2) (q_fun j)) -
              wkpCoordDerivFun K_open j (polyToCellWkp K_open hKbdd (m' + 1) (m' + 2) (q_fun i)) =
              (wkpCoordDerivFun K_open j (wkpCoordDerivFun K_open i u) -
                wkpCoordDerivFun K_open j (polyToCellWkp K_open hKbdd (m' + 1) (m' +
                  2) (q_fun i))) -
              (wkpCoordDerivFun K_open i (wkpCoordDerivFun K_open j u) -
                wkpCoordDerivFun K_open i (polyToCellWkp K_open hKbdd (m' + 1) (m' +
                  2) (q_fun j))) := by
            rw [wkpCoordDerivFun_comm K_open j i u]; abel
          rw [heq_sub]
          exact zeroAllMoments_sub K_open hKbdd m' hji hij
        apply MvPolynomial.funext; intro y
        let x : EuclideanSpace ℝ (Fin d) := e.symm y
        have hy : e x = y := e.apply_symm_apply y
        have hsub_eval : MvPolynomial.eval y
            (MvPolynomial.pderiv i (P j) - MvPolynomial.pderiv j (P i)) = 0 := by
          rw [← hy]
          exact congrFun (congrArg Subtype.val hdiff0) x
        rw [map_sub, sub_eq_zero] at hsub_eval
        exact hsub_eval
    obtain ⟨Q₀, hQ₀_mem, hQ₀⟩ := exists_mvPolynomial_pderiv_eq P hP_mem hcomm
    let q₀ := polyEvalSubmodule (m + 1) Q₀ hQ₀_mem
    let c : ℝ := ⨍ x in (K_open : Set (EuclideanSpace ℝ (Fin d))),
      (Wkp.value (m + 2) u x - q₀.1 x)
    let qc : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) (m + 1) :=
      ⟨fun _ ↦ c, Module.polyFunSubmodule_mono (Nat.zero_le (m + 1))
        (mem_polyFunSubmodule_zero_iff.2 ⟨c, rfl⟩)⟩
    refine ⟨q₀ + qc, ⟨?_, fun i ↦ ?_⟩⟩
    · have hK_ne0 : volume (K_open : Set (EuclideanSpace ℝ (Fin d))) ≠ 0 :=
        (Measure.measure_pos_of_nonempty_interior volume
          (by rw [K_open.isOpen.interior_eq]; exact hKne)).ne'
      have _ : IsFiniteMeasure (volume.restrict (K_open : Set (EuclideanSpace ℝ (Fin d)))) :=
        isFiniteMeasure_restrict.mpr hKbdd.measure_lt_top.ne
      rw [setAverage_wkpValue_sub K_open hKbdd (m + 2), setAverage_polyToCellWkp]
      have hadd_avg : (⨍ x in (K_open : Set _), (q₀ + qc).1 x) =
          (⨍ x in (K_open : Set _), q₀.1 x) + c := by
        have hint1 : IntegrableOn q₀.1 (K_open : Set _) volume :=
          (memLp_of_mem_polyFunSubmodule K_open.isOpen.measurableSet hKbdd
            hKbdd.measure_lt_top.ne q₀.2).integrable one_le_two
        have hint2 : IntegrableOn qc.1 (K_open : Set _) volume :=
          integrableOn_const (C := c) (hs := hKbdd.measure_lt_top.ne)
        rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
          show (fun x ↦ (q₀ + qc).1 x) = fun x ↦ q₀.1 x + qc.1 x from rfl,
          integral_add hint1 hint2, mul_add]
        congr 1
        rw [← smul_eq_mul, ← setAverage_eq]
        exact setAverage_const hK_ne0 hKbdd.measure_lt_top.ne c
      have hc_eq : c = (⨍ x in (K_open : Set _), Wkp.value (m + 2) u x) -
          (⨍ x in (K_open : Set _), q₀.1 x) := by
        have hint_q0 : IntegrableOn q₀.1 (K_open : Set _) volume :=
          (memLp_of_mem_polyFunSubmodule K_open.isOpen.measurableSet hKbdd
            hKbdd.measure_lt_top.ne q₀.2).integrable one_le_two
        dsimp only [c]
        rw [setAverage_eq, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          ← mul_sub, ← integral_sub (integrableOn_wkpValue K_open hKbdd (m + 2) u) hint_q0]
      rw [hadd_avg, hc_eq]; ring
    · have hQ_eq : q₀ + qc = polyEvalSubmodule (m + 1) (Q₀ + MvPolynomial.C c)
          (Submodule.add_mem _ hQ₀_mem ((MvPolynomial.mem_restrictTotalDegree _ _ _).2
            (by simp))) := by
        ext x; simp [polyEvalSubmodule, q₀, qc]
      rw [hQ_eq, wkpCoordDerivFun_sub,
        wkpCoordDerivFun_polyToCellWkp K_open hKbdd i (Q₀ + MvPolynomial.C c)]
      have hp_eq : polyEvalSubmodule m (MvPolynomial.pderiv i (Q₀ + MvPolynomial.C c))
          (pderiv_mem_restrictTotalDegree i (Submodule.add_mem _ hQ₀_mem
            ((MvPolynomial.mem_restrictTotalDegree _ _ _).2 (by simp)))) = q_fun i := by
        rw [hq_pe i]; ext x
        simp [polyEvalSubmodule, map_add, hQ₀ i]
      rw [hp_eq]; exact hq_spec i

private lemma exists_zeroAllMoments_wkpSeminorm_le (d m N_sub : ℕ) (ρ₀ : ℝ) (hd : 0 < d)
    (hρ₀ : 0 < ρ₀) :
    ∃ C_m > 0, ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} (T : PolytopalPartition d Ω),
      T.IsShapeRegular N_sub ρ₀ → ∀ (K : T.Cell) (w : Wkp volume (T.cell K) 2 (m + 1)),
        ZeroAllMoments (T.cell K) m w →
        ∀ (j : ℕ) (hj : j ≤ m + 1),
          wkpSeminorm j (wkpLowerTo hj w) ≤
            C_m * (T.cellDiam K) ^ (m + 1 - j) * wkpSeminorm (m + 1) w := by
  obtain ⟨C_P, hCP_pos, hCP⟩ := exists_cell_poincare_wirtinger_const d N_sub ρ₀ hd hρ₀
  induction m with
  | zero =>
    refine ⟨max C_P 1, by positivity, fun {Ω} T hreg K w hw j hj ↦ ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · have hpw := hCP T hreg K (wkpLowerTo (by omega : 1 ≤ 1) w)
      have hval1 : W1p.value (wkpLowerTo (by omega : 1 ≤ 1) w) = Wkp.value 1 w := by
        rw [← Wkp.value_one, value_wkpLowerTo]
      have havg0 : (⟨fun _ ↦ ⨍ x in (T.cell K : Set (EuclideanSpace ℝ (Fin d))),
          W1p.value (wkpLowerTo (by omega : 1 ≤ 1) w) x,
          mem_polyFunSubmodule_zero_iff.2 ⟨_, rfl⟩⟩ :
          Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 0) = 0 := by
        ext x
        have h1 : (⨍ y in (T.cell K : Set (EuclideanSpace ℝ (Fin d))),
            W1p.value (wkpLowerTo (by omega : 1 ≤ 1) w) y) = 0 := by
          rw [hval1]
          exact hw
        simpa only [Submodule.coe_zero, Pi.zero_apply] using h1
      rw [havg0, map_zero, sub_zero, hval1, wkpLowerTo_self (by omega : 1 ≤ 1) w,
        ← wkpSeminorm_one] at hpw
      have hnorm_eq : wkpSeminorm 0 (wkpLowerTo (by omega : 0 ≤ 1) w) = ‖Wkp.value 1 w‖ := by
        rw [wkpSeminorm_zero, value_wkpLowerTo]
      rw [hnorm_eq, Nat.sub_zero, pow_one]
      exact hpw.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C_P 1) (T.cellDiam_pos K).le)
        (wkpSeminorm_nonneg 1 w))
    · rw [wkpLowerTo_self, Nat.sub_self, pow_zero, mul_one]
      exact le_mul_of_one_le_left (wkpSeminorm_nonneg 1 w) (le_max_right C_P 1)
  | succ m ih =>
    obtain ⟨C_m, hCm_pos, hCm⟩ := ih
    refine ⟨(C_P + 1) * (d : ℝ) * C_m + 1, by positivity,
      fun {Ω} T hreg K w hw j hj ↦ ?_⟩
    let K_open := T.cell K
    have hKbdd := T.cell_isBounded K
    have hhK := T.cellDiam_pos K
    have hderiv_le : ∀ (i : Fin d) (j' : ℕ) (hj' : j' ≤ m + 1),
        wkpSeminorm j' (wkpLowerTo hj' (wkpCoordDerivFun K_open i w)) ≤
          C_m * (T.cellDiam K) ^ (m + 1 - j') * wkpSeminorm (m + 2) w := fun i j' hj' ↦
      (hCm T hreg K (wkpCoordDerivFun K_open i w) (hw.2 i) j' hj').trans
        (mul_le_mul_of_nonneg_left (wkpSeminorm_wkpCoordDerivFun_le K_open i w) (by positivity))
    cases j with
    | zero =>
      let w₁ : W1p volume K_open 2 := wkpLowerTo (by omega : 1 ≤ m + 2) w
      have hpw := hCP T hreg K w₁
      have havg0 : (⟨fun _ ↦ ⨍ x in (K_open : Set (EuclideanSpace ℝ (Fin d))), W1p.value w₁ x,
          mem_polyFunSubmodule_zero_iff.2 ⟨_, rfl⟩⟩ :
          Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 0) = 0 := by
        ext x
        have h1 : (⨍ y in (K_open : Set (EuclideanSpace ℝ (Fin d))), W1p.value w₁ y) = 0 := by
          dsimp only [w₁]
          rw [← Wkp.value_one, value_wkpLowerTo]
          exact hw.1
        simpa only [Submodule.coe_zero, Pi.zero_apply] using h1
      rw [havg0, map_zero, sub_zero] at hpw
      have hnorm0 : wkpSeminorm 0 (wkpLowerTo (by omega : 0 ≤ m + 2) w) = ‖W1p.value w₁‖ := by
        rw [wkpSeminorm_zero, value_wkpLowerTo, ← Wkp.value_one w₁, value_wkpLowerTo]
      have hgrad_le : ‖W1p.gradient w₁‖ ≤
          (d : ℝ) * C_m * (T.cellDiam K) ^ (m + 1) * wkpSeminorm (m + 2) w := by
        rw [← wkpSeminorm_one]
        calc wkpSeminorm 1 w₁
            ≤ ∑ i : Fin d, wkpSeminorm 0 (wkpCoordDerivFun K_open i w₁) :=
              wkpSeminorm_succ_le_sum_wkpCoordDerivFun K_open hKbdd 0 w₁
          _ = ∑ i : Fin d,
                wkpSeminorm 0 (wkpLowerTo (by omega : 0 ≤ m + 1) (wkpCoordDerivFun K_open i w)) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [wkpCoordDerivFun_lowerOrder K_open i (by omega : 0 ≤ m + 1) w]
          _ ≤ ∑ _ : Fin d, C_m * (T.cellDiam K) ^ (m + 1 - 0) * wkpSeminorm (m + 2) w :=
              Finset.sum_le_sum fun i _ ↦ hderiv_le i 0 (by omega)
          _ = (d : ℝ) * C_m * (T.cellDiam K) ^ (m + 1) * wkpSeminorm (m + 2) w := by
              simp [mul_assoc]
      calc wkpSeminorm 0 (wkpLowerTo (by omega : 0 ≤ m + 2) w)
          = ‖W1p.value w₁‖ := hnorm0
        _ ≤ C_P * T.cellDiam K * ‖W1p.gradient w₁‖ := hpw
        _ ≤ C_P * T.cellDiam K *
              ((d : ℝ) * C_m * (T.cellDiam K) ^ (m + 1) * wkpSeminorm (m + 2) w) :=
            mul_le_mul_of_nonneg_left hgrad_le (by positivity)
        _ = (C_P * (d : ℝ) * C_m) * (T.cellDiam K) ^ (m + 2 - 0) * wkpSeminorm (m + 2) w := by
            rw [Nat.sub_zero, pow_succ']; ring
        _ ≤ ((C_P + 1) * (d : ℝ) * C_m + 1) * (T.cellDiam K) ^ (m + 2 - 0) *
              wkpSeminorm (m + 2) w := by
            have hnn : 0 ≤ (T.cellDiam K) ^ (m + 2 - 0) * wkpSeminorm (m + 2) w :=
              mul_nonneg (pow_nonneg hhK.le _) (wkpSeminorm_nonneg (m + 2) w)
            nlinarith [mul_nonneg (Nat.cast_nonneg d) hCm_pos.le]
    | succ j' =>
      have hj' : j' ≤ m + 1 := Nat.succ_le_succ_iff.mp hj
      let w_s := wkpLowerTo hj (w : Wkp volume K_open 2 (m + 2))
      calc wkpSeminorm (j' + 1) w_s
          ≤ ∑ i : Fin d, wkpSeminorm j' (wkpCoordDerivFun K_open i w_s) :=
            wkpSeminorm_succ_le_sum_wkpCoordDerivFun K_open hKbdd j' w_s
        _ = ∑ i : Fin d, wkpSeminorm j' (wkpLowerTo hj' (wkpCoordDerivFun K_open i w)) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [wkpCoordDerivFun_lowerOrder K_open i hj' w]
        _ ≤ ∑ _ : Fin d, C_m * (T.cellDiam K) ^ (m + 1 - j') * wkpSeminorm (m + 2) w :=
            Finset.sum_le_sum fun i _ ↦ hderiv_le i j' hj'
        _ = ((d : ℝ) * C_m) * (T.cellDiam K) ^ (m + 2 - (j' + 1)) * wkpSeminorm (m + 2) w := by
            rw [Nat.succ_sub_succ]; simp [mul_assoc]
        _ ≤ ((C_P + 1) * (d : ℝ) * C_m + 1) * (T.cellDiam K) ^ (m + 2 - (j' + 1)) *
              wkpSeminorm (m + 2) w := by
            have hd1 : (1 : ℝ) ≤ C_P + 1 := by linarith
            have hdm : (d : ℝ) * C_m ≤ (C_P + 1) * (d : ℝ) * C_m + 1 := by
              nlinarith [mul_nonneg (Nat.cast_nonneg d) hCm_pos.le]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hdm (pow_nonneg hhK.le _))
              (wkpSeminorm_nonneg (m + 2) w)

/-- **Cellwise Bramble--Hilbert polynomial approximation inequality**: for every spatial
dimension `d ≥ 1`, polynomial degree `k`, combinatorial bound `N_sub`, and shape-regularity
parameter `ρ₀ > 0`, there exists `C_BH > 0` depending only on `(d, k, N_sub, ρ₀)` such that
every `u ∈ W^{k+1,2}(Ω)` admits a local polynomial `q ∈ P_k(K)` on each cell `K` satisfying
`|u - q|_{W^{j,2}(K)} ≤ C_BH * h_K ^ (k + 1 - j) * |u|_{W^{k+1,2}(K)}` for all
`0 ≤ j ≤ k + 1`. -/
theorem exists_cell_poly_wkp_approx (d k N_sub : ℕ) (ρ₀ : ℝ) (hd : 0 < d) (hρ₀ : 0 < ρ₀) :
    ∃ C_BH > 0, ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} (T : PolytopalPartition d Ω),
      T.IsShapeRegular N_sub ρ₀ → ∀ (K : T.Cell) (u : Wkp volume Ω 2 (k + 1)),
        ∃ q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k,
          ∀ (j : ℕ) (hj : j ≤ k + 1),
            wkpSeminorm j (wkpLowerTo hj (Wkp.restrictL (T.cell_le K) (k + 1) u) -
              polyToCellWkp (T.cell K) (T.cell_isBounded K) k j q) ≤
              C_BH * (T.cellDiam K) ^ (k + 1 - j) *
                wkpSeminorm (k + 1) (Wkp.restrictL (T.cell_le K) (k + 1) u) := by
  obtain ⟨C_BH, hCBH_pos, hCBH⟩ := exists_zeroAllMoments_wkpSeminorm_le d k N_sub ρ₀ hd hρ₀
  refine ⟨C_BH, hCBH_pos, fun {Ω} T hreg K u ↦ ?_⟩
  let uK := Wkp.restrictL (T.cell_le K) (k + 1) u
  obtain ⟨q, hq⟩ :=
    exists_poly_zeroAllMoments (T.cell K) (T.cell_nonempty K) (T.cell_isBounded K) k uK
  refine ⟨q, fun j hj ↦ ?_⟩
  have hbound := hCBH T hreg K (uK - polyToCellWkp (T.cell K) (T.cell_isBounded K) k (k + 1) q)
    hq j hj
  have hsub_eq : wkpLowerTo hj (uK - polyToCellWkp (T.cell K) (T.cell_isBounded K) k (k + 1) q) =
      wkpLowerTo hj uK - polyToCellWkp (T.cell K) (T.cell_isBounded K) k j q := by
    rw [wkpLowerTo_sub, wkpLowerTo_polyToCellWkp]
  have htop_eq :
      wkpSeminorm (k + 1) (uK - polyToCellWkp (T.cell K) (T.cell_isBounded K) k (k + 1) q) ≤
        wkpSeminorm (k + 1) uK := by
    refine (wkpSeminorm_sub_le (k + 1) uK _).trans_eq ?_
    rw [wkpSeminorm_polyToCellWkp_eq_zero (T.cell K) (T.cell_isBounded K) (Nat.lt_succ_self k) q,
      add_zero]
  rw [hsub_eq] at hbound
  exact hbound.trans
    (mul_le_mul_of_nonneg_left htop_eq
      (mul_nonneg hCBH_pos.le (pow_nonneg (T.cellDiam_pos K).le _)))

/-- Uniform $W^{j,2}(K)$ seminorm error estimate (`0 ≤ j ≤ k + 1`) for the local $L^2$ orthogonal
projection `projCell` on shape-regular polytopal cells. -/
theorem exists_projCell_sobolev_seminorm_approx (d k N_sub : ℕ) (ρ₀ : ℝ) (hd : 0 < d)
    (hρ₀ : 0 < ρ₀) :
    ∃ C_proj > 0, ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} (T : PolytopalPartition d Ω),
      T.IsShapeRegular N_sub ρ₀ → ∀ (K : T.Cell) (u : Wkp volume Ω 2 (k + 1)),
        ∀ (j : ℕ) (hj : j ≤ k + 1),
          wkpSeminorm j (wkpLowerTo hj (Wkp.restrictL (T.cell_le K) (k + 1) u) -
            polyToCellWkp (T.cell K) (T.cell_isBounded K) k j
              ⟨cellPolyFun (T.cell K) (T.cell_isBounded K) k (T.cell_nonempty K)
                ⟨projCell (T.cell K) (T.cell_isBounded K) k
                  (Wkp.value (k + 1) (Wkp.restrictL (T.cell_le K) (k + 1) u)),
                 projCell_mem _ _ _ _⟩,
               cellPolyFun_mem _ _ _ _ _⟩) ≤
            C_proj * (T.cellDiam K) ^ (k + 1 - j) *
              wkpSeminorm (k + 1) (Wkp.restrictL (T.cell_le K) (k + 1) u) := by
  obtain ⟨C_BH, hCBH_pos, hCBH⟩ := exists_cell_poly_wkp_approx d k N_sub ρ₀ hd hρ₀
  let C_inv_of : ℕ → ℝ := fun s ↦
    (exists_poly_iterated_grad_l2_inverse_const d k s hd ρ₀ hρ₀).choose
  have hC_inv_pos : ∀ s, 0 < C_inv_of s := fun s ↦
    (exists_poly_iterated_grad_l2_inverse_const d k s hd ρ₀ hρ₀).choose_spec.1
  have hC_inv : ∀ s, ∀ (K : Opens (EuclideanSpace ℝ (Fin d)))
      (hKbdd : Bornology.IsBounded (K : Set (EuclideanSpace ℝ (Fin d))))
      (x₀ : EuclideanSpace ℝ (Fin d)) {h_K : ℝ}, 0 < h_K →
      Metric.ball x₀ (ρ₀ * h_K) ⊆ (K : Set (EuclideanSpace ℝ (Fin d))) →
      (K : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall x₀ h_K →
      ∀ q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k,
        wkpSeminorm s (polyToCellWkp K hKbdd k s q) ≤
          C_inv_of s * h_K⁻¹ ^ s * ‖polyToCellLp K hKbdd k q‖ := fun s ↦
    (exists_poly_iterated_grad_l2_inverse_const d k s hd ρ₀ hρ₀).choose_spec.2
  let C_inv_max : ℝ := (Finset.range (k + 2)).sup' Finset.nonempty_range_add_one C_inv_of
  have hC_inv_max_pos : 0 < C_inv_max :=
    (hC_inv_pos 0).trans_le (Finset.le_sup' C_inv_of (Finset.mem_range.2 (by omega)))
  refine ⟨C_BH + 2 * C_inv_max * C_BH, by positivity, fun {Ω} T hreg K u j hj ↦ ?_⟩
  let K_open := T.cell K
  have hKbdd := T.cell_isBounded K
  have hhK := T.cellDiam_pos K
  let uK := Wkp.restrictL (T.cell_le K) (k + 1) u
  let q_proj : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k :=
    ⟨cellPolyFun K_open hKbdd k (T.cell_nonempty K)
      ⟨projCell K_open hKbdd k (Wkp.value (k + 1) uK), projCell_mem _ _ _ _⟩,
     cellPolyFun_mem _ _ _ _ _⟩
  obtain ⟨q, hq⟩ := hCBH T hreg K u
  have hL2_q : ‖Wkp.value (k + 1) uK - polyToCellLp K_open hKbdd k q‖ ≤
      C_BH * (T.cellDiam K) ^ (k + 1) * wkpSeminorm (k + 1) uK := by
    have h0 := hq 0 (Nat.zero_le _)
    rw [wkpSeminorm_zero, ← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply,
      value_wkpLowerTo, value_polyToCellWkp_eq_polyToCellLp, Nat.sub_zero] at h0
    exact h0
  have hL2_proj : ‖Wkp.value (k + 1) uK - polyToCellLp K_open hKbdd k q_proj‖ ≤
      C_BH * (T.cellDiam K) ^ (k + 1) * wkpSeminorm (k + 1) uK := by
    have hproj_eq : polyToCellLp K_open hKbdd k q_proj =
        projCell K_open hKbdd k (Wkp.value (k + 1) uK) :=
      polyToCellLp_cellPolyFun K_open hKbdd k (T.cell_nonempty K) _
    rw [hproj_eq]
    exact (norm_sub_projCell_le_of_mem_polyFunSubmodule K_open hKbdd k
      (Wkp.value (k + 1) uK) q).trans hL2_q
  have hL2_diff : ‖polyToCellLp K_open hKbdd k (q_proj - q)‖ ≤
      2 * C_BH * (T.cellDiam K) ^ (k + 1) * wkpSeminorm (k + 1) uK := by
    rw [map_sub]
    calc ‖polyToCellLp K_open hKbdd k q_proj - polyToCellLp K_open hKbdd k q‖
        = ‖(Wkp.value (k + 1) uK - polyToCellLp K_open hKbdd k q) -
            (Wkp.value (k + 1) uK - polyToCellLp K_open hKbdd k q_proj)‖ := by
          congr 1; abel
      _ ≤ ‖Wkp.value (k + 1) uK - polyToCellLp K_open hKbdd k q‖ +
            ‖Wkp.value (k + 1) uK - polyToCellLp K_open hKbdd k q_proj‖ := norm_sub_le _ _
      _ ≤ C_BH * (T.cellDiam K) ^ (k + 1) * wkpSeminorm (k + 1) uK +
            C_BH * (T.cellDiam K) ^ (k + 1) * wkpSeminorm (k + 1) uK :=
          add_le_add hL2_q hL2_proj
      _ = 2 * C_BH * (T.cellDiam K) ^ (k + 1) * wkpSeminorm (k + 1) uK := by ring
  obtain ⟨j₀⟩ := T.subCellNonempty K
  obtain ⟨x₀, hball₀⟩ := hreg.2.2.2.2.2.1 K j₀
  have hballK : Metric.ball x₀ (ρ₀ * T.cellDiam K) ⊆ (K_open : Set _) :=
    hball₀.trans (T.subPoly_subset K j₀)
  have hx₀K : x₀ ∈ (K_open : Set _) := hballK (Metric.mem_ball_self (mul_pos hρ₀ hhK))
  have hsubK : (K_open : Set _) ⊆ Metric.closedBall x₀ (T.cellDiam K) := fun x hx ↦ by
    rw [Metric.mem_closedBall]; exact Metric.dist_le_diam_of_mem hKbdd hx hx₀K
  have hinv_diff : wkpSeminorm j (polyToCellWkp K_open hKbdd k j (q_proj - q)) ≤
      2 * C_inv_max * C_BH * (T.cellDiam K) ^ (k + 1 - j) * wkpSeminorm (k + 1) uK := by
    have hj_mem : j ∈ Finset.range (k + 2) := Finset.mem_range.2 (by omega)
    have hpow : (T.cellDiam K)⁻¹ ^ j * (T.cellDiam K) ^ (k + 1) =
        (T.cellDiam K) ^ (k + 1 - j) := by
      conv_lhs => rhs; rw [← Nat.sub_add_cancel hj, pow_add]
      rw [mul_left_comm, ← mul_pow, inv_mul_cancel₀ hhK.ne', one_pow, mul_one]
    calc wkpSeminorm j (polyToCellWkp K_open hKbdd k j (q_proj - q))
        ≤ C_inv_of j * (T.cellDiam K)⁻¹ ^ j * ‖polyToCellLp K_open hKbdd k (q_proj - q)‖ :=
          hC_inv j K_open hKbdd x₀ hhK hballK hsubK (q_proj - q)
      _ ≤ C_inv_max * (T.cellDiam K)⁻¹ ^ j *
            (2 * C_BH * (T.cellDiam K) ^ (k + 1) * wkpSeminorm (k + 1) uK) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (Finset.le_sup' C_inv_of hj_mem)
            (by positivity)) hL2_diff (norm_nonneg _) (by positivity)
      _ = 2 * C_inv_max * C_BH * ((T.cellDiam K)⁻¹ ^ j * (T.cellDiam K) ^ (k + 1)) *
            wkpSeminorm (k + 1) uK := by ring
      _ = 2 * C_inv_max * C_BH * (T.cellDiam K) ^ (k + 1 - j) * wkpSeminorm (k + 1) uK := by
          rw [hpow]
  have hsplit : wkpLowerTo hj uK - polyToCellWkp K_open hKbdd k j q_proj =
      (wkpLowerTo hj uK - polyToCellWkp K_open hKbdd k j q) -
        polyToCellWkp K_open hKbdd k j (q_proj - q) := by
    rw [map_sub]; abel
  calc wkpSeminorm j (wkpLowerTo hj uK - polyToCellWkp K_open hKbdd k j q_proj)
      = wkpSeminorm j ((wkpLowerTo hj uK - polyToCellWkp K_open hKbdd k j q) -
          polyToCellWkp K_open hKbdd k j (q_proj - q)) := by rw [hsplit]
    _ ≤ wkpSeminorm j (wkpLowerTo hj uK - polyToCellWkp K_open hKbdd k j q) +
          wkpSeminorm j (polyToCellWkp K_open hKbdd k j (q_proj - q)) :=
        wkpSeminorm_sub_le j _ _
    _ ≤ C_BH * (T.cellDiam K) ^ (k + 1 - j) * wkpSeminorm (k + 1) uK +
          2 * C_inv_max * C_BH * (T.cellDiam K) ^ (k + 1 - j) * wkpSeminorm (k + 1) uK :=
        add_le_add (hq j hj) hinv_diff
    _ = (C_BH + 2 * C_inv_max * C_BH) * (T.cellDiam K) ^ (k + 1 - j) *
          wkpSeminorm (k + 1) uK := by ring

/-- Uniform $L^2(K)$ error estimate for the local $L^2$ orthogonal projection `projCell` on
shape-regular polytopal cells. -/
theorem exists_projCell_l2_approx (d k N_sub : ℕ) (ρ₀ : ℝ) (hd : 0 < d) (hρ₀ : 0 < ρ₀) :
    ∃ C_proj > 0, ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} (T : PolytopalPartition d Ω),
      T.IsShapeRegular N_sub ρ₀ → ∀ (K : T.Cell) (u : Wkp volume Ω 2 (k + 1)),
        ‖W1p.value (wkpLowerTo (by omega : 1 ≤ k + 1) (Wkp.restrictL (T.cell_le K) (k + 1) u)) -
          projCell (T.cell K) (T.cell_isBounded K) k
            (W1p.value (wkpLowerTo (by omega : 1 ≤ k + 1)
              (Wkp.restrictL (T.cell_le K) (k + 1) u)))‖ ≤
          C_proj * (T.cellDiam K) ^ (k + 1) *
            wkpSeminorm (k + 1) (Wkp.restrictL (T.cell_le K) (k + 1) u) := by
  obtain ⟨C_BH, hCBH_pos, hCBH⟩ := exists_cell_poly_wkp_approx d k N_sub ρ₀ hd hρ₀
  refine ⟨C_BH, hCBH_pos, fun {Ω} T hreg K u ↦ ?_⟩
  let uK := Wkp.restrictL (T.cell_le K) (k + 1) u
  obtain ⟨q, hq⟩ := hCBH T hreg K u
  have h0 := hq 0 (Nat.zero_le _)
  rw [wkpSeminorm_zero, ← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply,
    value_wkpLowerTo, value_polyToCellWkp_eq_polyToCellLp, Nat.sub_zero] at h0
  have hval_eq : W1p.value (wkpLowerTo (by omega : 1 ≤ k + 1) uK) = Wkp.value (k + 1) uK := by
    rw [← Wkp.value_one, value_wkpLowerTo]
  rw [hval_eq]
  exact (norm_sub_projCell_le_of_mem_polyFunSubmodule (T.cell K) (T.cell_isBounded K) k
    (Wkp.value (k + 1) uK) q).trans h0

/-- Uniform $H^1(K)$ seminorm error estimate for the local $L^2$ orthogonal projection
`projCell` on shape-regular polytopal cells. -/
theorem exists_projCell_h1_approx (d k N_sub : ℕ) (ρ₀ : ℝ) (hd : 0 < d) (hρ₀ : 0 < ρ₀) :
    ∃ C_proj > 0, ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} (T : PolytopalPartition d Ω),
      T.IsShapeRegular N_sub ρ₀ → ∀ (K : T.Cell) (u : Wkp volume Ω 2 (k + 1)),
        ‖W1p.gradient (wkpLowerTo (by omega : 1 ≤ k + 1) (Wkp.restrictL (T.cell_le K) (k + 1) u) -
          polyToCellWkp (T.cell K) (T.cell_isBounded K) k 1
            ⟨cellPolyFun (T.cell K) (T.cell_isBounded K) k (T.cell_nonempty K)
              ⟨projCell (T.cell K) (T.cell_isBounded K) k
                (Wkp.value (k + 1) (Wkp.restrictL (T.cell_le K) (k + 1) u)),
               projCell_mem _ _ _ _⟩,
             cellPolyFun_mem _ _ _ _ _⟩)‖ ≤
          C_proj * (T.cellDiam K) ^ k *
            wkpSeminorm (k + 1) (Wkp.restrictL (T.cell_le K) (k + 1) u) := by
  obtain ⟨C_proj, hC_pos, hC⟩ := exists_projCell_sobolev_seminorm_approx d k N_sub ρ₀ hd hρ₀
  refine ⟨C_proj, hC_pos, fun {Ω} T hreg K u ↦ ?_⟩
  have h1 := hC T hreg K u 1 (by omega)
  rwa [wkpSeminorm_one, Nat.add_sub_cancel] at h1

end BrambleHilbertAndProj

/-! ### 3. Velocity $L^\infty$ Constant Approximation and Polyhedral Supporting Faces -/

section VelocityAndSupportingFace

private inductive SubCellPath {α : Type*} (R : α → α → Prop) : ℕ → α → α → Prop
  | refl (a : α) : SubCellPath R 0 a a
  | head {n : ℕ} {a b c : α} (hab : R a b) (hbc : SubCellPath R n b c) :
      SubCellPath R (n + 1) a c

private lemma SubCellPath.trans {α : Type*} {R : α → α → Prop} {m n : ℕ} {a b c : α}
    (h₁ : SubCellPath R m a b) (h₂ : SubCellPath R n b c) :
    SubCellPath R (m + n) a c := by
  induction h₁ with
  | refl => simpa using h₂
  | head hab _ ih => rw [Nat.succ_add]; exact .head hab (ih h₂)

private lemma SubCellPath.exists_verts {α : Type*} {R : α → α → Prop} {n : ℕ} {a b : α}
    (h : SubCellPath R n a b) : ∃ f : Fin (n + 1) → α, f 0 = a ∧ f (Fin.last n) = b ∧
      ∀ k : Fin (n + 1), SubCellPath R k.1 a (f k) ∧ SubCellPath R (n - k.1) (f k) b := by
  induction h with
  | refl a => exact ⟨fun _ ↦ a, rfl, rfl, fun ⟨v, _⟩ ↦ by
      cases v with | zero => exact ⟨.refl a, .refl a⟩ | succ _ => omega⟩
  | @head n a b c hab hbc ih =>
    obtain ⟨g, -, hglast, hg⟩ := ih
    refine ⟨Fin.cons a g, rfl, by simpa using hglast, Fin.cases ?_ fun i ↦ ?_⟩
    · simpa using ⟨SubCellPath.refl a, SubCellPath.head hab hbc⟩
    · obtain ⟨h1, h2⟩ := hg i; simpa using ⟨SubCellPath.head hab h1, h2⟩

private lemma exists_subCellPath_le_card {α : Type*} [Fintype α] {R : α → α → Prop}
    {a b : α} (h : Relation.ReflTransGen R a b) :
    ∃ k ≤ Fintype.card α, SubCellPath R k a b := by
  classical
  have hex : ∃ k : ℕ, SubCellPath R k a b := by
    induction h with
    | refl => exact ⟨0, SubCellPath.refl a⟩
    | tail _ hbc ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, hk.trans (.head hbc (.refl _))⟩
  let k₀ := Nat.find hex; have hk₀ : SubCellPath R k₀ a b := Nat.find_spec hex
  refine ⟨k₀, ?_, hk₀⟩; by_contra hgt; push Not at hgt
  obtain ⟨f, -, -, hf⟩ := hk₀.exists_verts
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simp only [Fintype.card_fin]; omega : Fintype.card α < Fintype.card (Fin (k₀ + 1)))
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact Nat.find_min hex (by omega) ((hf i).1.trans (hfeq ▸ (hf j).2))
  · exact Nat.find_min hex (by omega) ((hf j).1.trans (hfeq.symm ▸ (hf i).2))

private lemma subPoly_trace_diam_bound {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : PolytopalPartition d Ω) (K : T.Cell) (j : T.SubCell K)
    (hsub : T.subPoly K j ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (β : Fin d → W1p volume Ω ⊤) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (T.subPoly K j)) (hy : y ∈ closure (T.subPoly K j)) :
    ‖vecClosureTrace β (T.subPoly K j) (T.isOpen_subPoly K j) (T.convex_subPoly K j)
        hsub x -
      vecClosureTrace β (T.subPoly K j) (T.isOpen_subPoly K j) (T.convex_subPoly K j)
        hsub y‖ ≤
      vecW1InfSeminorm β * T.cellDiam K :=
  (norm_vecClosureTrace_sub_le β (T.isOpen_subPoly K j) (T.convex_subPoly K j)
    hsub hx hy).trans
    (mul_le_mul_of_nonneg_left (by
      rw [T.cellDiam_def, ← Metric.diam_closure]
      exact Metric.dist_le_diam_of_mem (T.cell_isBounded K).closure
        (closure_mono (T.subPoly_subset K j) hx) (closure_mono (T.subPoly_subset K j) hy))
      (vecW1InfSeminorm_nonneg β))

private lemma subPoly_trace_step_bound {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : PolytopalPartition d Ω) (K : T.Cell) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (β : Fin d → W1p volume Ω ⊤) {a b : T.SubCell K}
    (hsuba : T.subPoly K a ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsubb : T.subPoly K b ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {xₐ x_b : EuclideanSpace ℝ (Fin d)}
    (hxₐ : xₐ ∈ closure (T.subPoly K a)) (hx_b : x_b ∈ closure (T.subPoly K b))
    (hadj : ∃ q, ∃ hq : q ∈ T.internalSubFacets K, q.1 = a ∧ (T.internalPartner K q hq).1 = b ∧
      (ρ₀ * T.cellDiam K) ^ (d - 1) ≤ (μHE[d - 1]).real (T.subFacet K q.1 q.2)) :
    ‖vecClosureTrace β (T.subPoly K a) (T.isOpen_subPoly K a) (T.convex_subPoly K a)
        hsuba xₐ -
      vecClosureTrace β (T.subPoly K b) (T.isOpen_subPoly K b) (T.convex_subPoly K b)
        hsubb x_b‖ ≤
      2 * (vecW1InfSeminorm β * T.cellDiam K) := by
  obtain ⟨q, hq, rfl, hqb, harea⟩ := hadj
  have hreal_pos : 0 < (μHE[d - 1]).real (T.subFacet K q.1 q.2) :=
    (pow_pos (mul_pos hρ₀ (T.cellDiam_pos K)) _).trans_le harea
  rw [Measure.real_def] at hreal_pos
  have : NeZero (μHE[d - 1].restrict (T.subFacet K q.1 q.2)) :=
    ⟨Measure.measure_univ_ne_zero.1 (by
      rw [Measure.restrict_apply_univ]; exact (ENNReal.toReal_pos_iff.1 hreal_pos).1.ne')⟩
  have hae_in : ∀ᵐ z ∂(μHE[d - 1].restrict (T.subFacet K q.1 q.2)),
      z ∈ T.subFacet K q.1 q.2 ∧ z ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    filter_upwards [ae_restrict_mem (TauCeti.measurableSet_polyhedronFacet (T.subNormal K q.1)
      (T.subOffset K q.1) q.2), T.internalSubFacet_ae_ball K q hq] with z hzF ⟨r, hr, hball, _⟩
    exact ⟨hzF, T.cell_le K (hball (Metric.mem_ball_self hr))⟩
  obtain ⟨z, hzF, hzΩ⟩ := hae_in.exists; let q' := T.internalPartner K q hq
  have hz_cl_a : z ∈ closure (T.subPoly K q.1) := frontier_subset_closure hzF.1
  have hz_cl_b : z ∈ closure (T.subPoly K b) := by
    rw [← hqb]; have hzF' : z ∈ T.subFacet K q'.1 q'.2 := by
      simp only [T.subFacet_def]; rw [T.internalPartner_facet_eq K q hq]; exact hzF
    exact frontier_subset_closure hzF'.1
  let fa := vecClosureTrace β (T.subPoly K q.1) (T.isOpen_subPoly K q.1)
    (T.convex_subPoly K q.1) hsuba
  let fb := vecClosureTrace β (T.subPoly K b) (T.isOpen_subPoly K b)
    (T.convex_subPoly K b) hsubb
  have hbridge : fa z = fb z :=
    vecClosureTrace_eq_of_mem_inter_closure β _ _ _ _ _ _ hz_cl_a hz_cl_b hzΩ
  change dist (fa xₐ) (fb x_b) ≤ 2 * (vecW1InfSeminorm β * T.cellDiam K)
  calc dist (fa xₐ) (fb x_b)
      ≤ dist (fa xₐ) (fa z) + dist (fb z) (fb x_b) := by
        rw [hbridge]; exact dist_triangle _ _ _
    _ ≤ vecW1InfSeminorm β * T.cellDiam K + vecW1InfSeminorm β * T.cellDiam K := by
        rw [dist_eq_norm, dist_eq_norm]; exact add_le_add
          (subPoly_trace_diam_bound T K q.1 hsuba β hxₐ hz_cl_a)
          (subPoly_trace_diam_bound T K b hsubb β hz_cl_b hx_b)
    _ = 2 * (vecW1InfSeminorm β * T.cellDiam K) := by ring

/-- Uniform cellwise $L^\infty$ constant approximation for $[W^{1,\infty}(\Omega)]^d$ transport
velocity fields on shape-regular polytopal partitions. -/
theorem exists_vec_const_linf_approx (d N_sub : ℕ) (ρ₀ : ℝ) (hd : 0 < d) (hρ₀ : 0 < ρ₀) :
    ∃ C_β > 0, ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} (T : PolytopalPartition d Ω),
      T.IsShapeRegular N_sub ρ₀ → ∀ (K : T.Cell) (β : Fin d → W1p volume Ω ⊤),
        ∃ βc : EuclideanSpace ℝ (Fin d),
          ∀ᵐ x ∂(volume.restrict (T.cell K : Set (EuclideanSpace ℝ (Fin d)))),
            ‖WithLp.toLp 2 (fun i ↦ W1p.value (β i) x) - βc‖ ≤
              C_β * T.cellDiam K * vecW1InfSeminorm β := by
  refine ⟨2 * (N_sub : ℝ) + 1, by positivity, fun {Ω} T hreg K β ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  have _ : Nontrivial E := ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ by
    simpa using congrArg (fun v : E ↦ v ⟨0, hd⟩) h⟩⟩
  obtain ⟨-, -, hcard_sub, -, -, -, hconn⟩ := (T.isShapeRegular_iff).1 hreg
  have hdiam_pos : 0 < T.cellDiam K := T.cellDiam_pos K
  let hsub : ∀ j : T.SubCell K, T.subPoly K j ⊆ (Ω : Set E) := fun j ↦
    (T.subPoly_subset K j).trans (T.cell_le K)
  let vtrace : T.SubCell K → E → E := fun j ↦
    vecClosureTrace β (T.subPoly K j) (T.isOpen_subPoly K j) (T.convex_subPoly K j) (hsub j)
  let adj : T.SubCell K → T.SubCell K → Prop := fun a b ↦
    ∃ q, ∃ hq : q ∈ T.internalSubFacets K, q.1 = a ∧ (T.internalPartner K q hq).1 = b ∧
      (ρ₀ * T.cellDiam K) ^ (d - 1) ≤ (μHE[d - 1]).real (T.subFacet K q.1 q.2)
  have hchain : ∀ (k : ℕ) (a b : T.SubCell K) (xₐ x_b : E),
      xₐ ∈ closure (T.subPoly K a) → x_b ∈ closure (T.subPoly K b) → SubCellPath adj k a b →
        ‖vtrace a xₐ - vtrace b x_b‖ ≤
          (2 * (k : ℝ) + 1) * (vecW1InfSeminorm β * T.cellDiam K) := by
    intro k a b xₐ x_b hxₐ hx_b hrel
    induction hrel generalizing xₐ x_b with
    | refl a => simpa using subPoly_trace_diam_bound T K a (hsub a) β hxₐ hx_b
    | @head n a c b hac _ ih =>
      obtain ⟨xc, hxc⟩ := (T.subPoly_nonempty K c).closure; rw [← dist_eq_norm]
      calc dist (vtrace a xₐ) (vtrace b x_b)
          ≤ dist (vtrace a xₐ) (vtrace c xc) + dist (vtrace c xc) (vtrace b x_b) :=
            dist_triangle _ _ _
        _ ≤ 2 * (vecW1InfSeminorm β * T.cellDiam K) +
              (2 * (n : ℝ) + 1) * (vecW1InfSeminorm β * T.cellDiam K) := by
            rw [dist_eq_norm, dist_eq_norm]
            exact add_le_add
              (subPoly_trace_step_bound T K hρ₀ β (hsub a) (hsub c) hxₐ hxc hac)
              (ih xc x_b hxc hx_b)
        _ = (2 * ((n + 1 : ℕ) : ℝ) + 1) * (vecW1InfSeminorm β * T.cellDiam K) := by push_cast; ring
  obtain ⟨j₀⟩ := T.subCellNonempty K
  obtain ⟨x₀, hx₀⟩ := T.subPoly_nonempty K j₀
  refine ⟨vtrace j₀ x₀, ?_⟩
  have hcov : ∀ᵐ x ∂(volume.restrict (T.cell K : Set E)),
      ∃ j : T.SubCell K, x ∈ T.subPoly K j := by
    rw [ae_restrict_iff' (T.cell K).isOpen.measurableSet]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (T.volume_cell_sdiff_subPoly K)]
      with x hx hxK
    by_contra hnot
    refine hx ⟨hxK, fun hmem ↦ ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
    exact hnot ⟨j, hj⟩
  have hpr : ∀ᵐ x ∂(volume.restrict (T.cell K : Set E)), ∀ i : Fin d,
      W1p.value (β i) x = TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (β i)) x :=
    ae_all_iff.2 fun i ↦
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 (T.cell_le K))
        (W1p.ae_eq_preciseRepresentative (β i))
  filter_upwards [hcov, hpr] with x ⟨j, hxj⟩ hprx
  have hvec_eq : WithLp.toLp 2 (fun i ↦ W1p.value (β i) x) = vtrace j x := by
    ext i
    rw [vecClosureTrace_apply, w1pInfClosureTrace_eq_preciseRepresentative_of_mem (β i)
      (T.isOpen_subPoly K j) (T.convex_subPoly K j) (hsub j) hxj]
    exact hprx i
  obtain ⟨k, hk_le, hrel⟩ := exists_subCellPath_le_card (hconn K j j₀)
  have hk_real : (k : ℝ) ≤ (N_sub : ℝ) := by exact_mod_cast hk_le.trans (hcard_sub K)
  rw [hvec_eq]
  calc ‖vtrace j x - vtrace j₀ x₀‖
      ≤ (2 * (k : ℝ) + 1) * (vecW1InfSeminorm β * T.cellDiam K) :=
        hchain k j j₀ x x₀ (subset_closure hxj) (subset_closure hx₀) hrel
    _ ≤ (2 * (N_sub : ℝ) + 1) * (vecW1InfSeminorm β * T.cellDiam K) :=
        mul_le_mul_of_nonneg_right (by linarith)
          (mul_nonneg (vecW1InfSeminorm_nonneg β) hdiam_pos.le)
    _ = (2 * (N_sub : ℝ) + 1) * T.cellDiam K * vecW1InfSeminorm β := by ring

/-- Every facet of positive `(d - 1)`-dimensional Hausdorff measure of a bounded nonempty open
convex polyhedron is an inward-supporting face. -/
theorem isInwardSupportingFace_of_openPolyhedron {d : ℕ} {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ j, ‖ν j‖ = 1)
    {c : ι → ℝ}
    (hne : (TauCeti.openPolyhedron ν c).Nonempty)
    (hbdd : Bornology.IsBounded (TauCeti.openPolyhedron ν c)) (i : ι)
    (hpos : 0 < μHE[d - 1] (TauCeti.polyhedronFacet ν c i)) :
    IsInwardSupportingFace (TauCeti.openPolyhedron ν c) (TauCeti.polyhedronFacet ν c i)
      (ν i) (c i) := by
  have hconv_hyper : Convex ℝ (TauCeti.polyhedronHyperplane ν c i) := by
    intro x hx y hy a b _ _ hab
    rw [TauCeti.mem_polyhedronHyperplane_iff] at hx hy ⊢
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx, hy, ← add_mul, hab, one_mul]
  have hconv_facet : Convex ℝ (TauCeti.polyhedronFacet ν c i) := by
    rw [TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne i]
    exact (TauCeti.convex_closedPolyhedron ν c).inter hconv_hyper
  exact ⟨TauCeti.isOpen_openPolyhedron ν c, hne, hbdd, hν i, inter_subset_right,
    TauCeti.isClosed_polyhedronFacet ν c i,
    hbdd.closure.subset (inter_subset_left.trans frontier_subset_closure),
    hconv_facet, hpos, fun _ hx ↦ hx i⟩

end VelocityAndSupportingFace

end WeakGalerkin
end

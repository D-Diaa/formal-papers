module

public import PaperLib.NumericalAnalysis.Approximation.HybridLegendre.Basis

import PaperLib.Analysis.Approximation.LegendreProjection
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Variable and Two-Variable Hybrid Legendre $L^2$ Projections

Develops the finite-dimensional hybrid Legendre--block-pulse approximation subspaces and $L^2$
orthogonal projections on $[0, 1)$ and $[0, 1)^2$:

* **One-variable hybrid $L^2$ projection**: `PaperLib.HybridLegendre.hybridCoeff`,
  `PaperLib.HybridLegendre.hybridCoeffVec`, `PaperLib.HybridLegendre.hybridProj`,
  `PaperLib.HybridLegendre.hybridSpan`, `PaperLib.HybridLegendre.hybridProjLp`, identification
  with `Submodule.starProjection` (`PaperLib.HybridLegendre.hybridProjLp_eq_starProjection`),
  orthogonality, Pythagorean identity, best $L^2([0, 1))$ approximation, uniqueness of
  coefficients, exact reproduction of polynomials of degree $< r$
  (`PaperLib.HybridLegendre.hybridProj_eval_eq_of_degree_lt`), and $L^2$ convergence as `r → ∞`
  (`PaperLib.HybridLegendre.tendsto_integral_sub_hybridProj_sq`).
* **Two-variable hybrid $L^2$ projection**: `PaperLib.HybridLegendre.hybridGalerkinMatrix`,
  `PaperLib.HybridLegendre.hybridProjTwo`, `PaperLib.HybridLegendre.hybridSpanTwo`,
  `PaperLib.HybridLegendre.hybridHilbertBasisTwo`, `PaperLib.HybridLegendre.hybridProjTwoLp`,
  identification with `Submodule.starProjection`
  (`PaperLib.HybridLegendre.hybridProjTwoLp_eq_starProjection`), best $L^2([0, 1)^2)$
  approximation, exact reproduction of bivariate polynomials of separate degrees `< r`
  (`PaperLib.HybridLegendre.hybridProjTwo_eval_eq`), and $L^2([0, 1)^2)$ convergence as `r → ∞`
  (`PaperLib.HybridLegendre.tendsto_integral_sub_hybridProjTwo_sq`).

## Main definitions

* **One-variable projection**: `PaperLib.HybridLegendre.hybridCoeff`,
  `PaperLib.HybridLegendre.hybridCoeffVec`, `PaperLib.HybridLegendre.hybridProj`,
  `PaperLib.HybridLegendre.hybridSpan`, `PaperLib.HybridLegendre.hybridProjLp`.
* **Two-variable projection**: `PaperLib.HybridLegendre.hybridGalerkinMatrix`,
  `PaperLib.HybridLegendre.hybridProjTwo`, `PaperLib.HybridLegendre.hybridOrthonormalTwoLp`,
  `PaperLib.HybridLegendre.hybridHilbertBasisTwo`, `PaperLib.HybridLegendre.hybridSpanTwo`,
  `PaperLib.HybridLegendre.hybridProjTwoLp`.

## Main results

* **One-variable projection & approximation**:
  `PaperLib.HybridLegendre.hybridProjLp_eq_starProjection`,
  `PaperLib.HybridLegendre.integral_sub_hybridProj_mul_hybridFun`,
  `PaperLib.HybridLegendre.integral_sub_hybridProj_mul_dotProduct`,
  `PaperLib.HybridLegendre.integral_sub_hybridProj_sq_add_integral_hybridProj_sq_eq`,
  `PaperLib.HybridLegendre.integral_sub_hybridProj_sq_le`,
  `PaperLib.HybridLegendre.eq_hybridCoeffVec_of_eqOn`,
  `PaperLib.HybridLegendre.hybridProj_eval_eq_of_degree_lt`,
  `PaperLib.HybridLegendre.tendsto_integral_sub_hybridProj_sq`.
* **Two-variable projection & approximation**:
  `PaperLib.HybridLegendre.hybridProjTwoLp_eq_starProjection`,
  `PaperLib.HybridLegendre.integral_sub_hybridProjTwo_sq_le`,
  `PaperLib.HybridLegendre.hybridProjTwo_mul_sep`, `PaperLib.HybridLegendre.hybridProjTwo_eval_eq`,
  `PaperLib.HybridLegendre.tendsto_integral_sub_hybridProjTwo_sq`.

## References

* Gábor Szegő, *Orthogonal Polynomials*, American Mathematical Society, 1939
  (DOI: 10.1090/coll/023).
* Jie Shen, Tao Tang, and Li-Lian Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer, 2011 (DOI: 10.1007/978-3-540-71041-7).
* Khosrow Maleknejad, Behnam Basirat, and Elham Hashemizadeh, *Hybrid Legendre polynomials and
  Block-Pulse functions approach for nonlinear Volterra--Fredholm integro-differential equations*,
  Computers & Mathematics with Applications, 2011 (DOI: 10.1016/j.camwa.2011.03.055).
* Prakash Kumar Sahu and Santanu Saha Ray, *Hybrid Legendre Block-Pulse functions for the
  numerical solutions of system of nonlinear Fredholm--Hammerstein integral equations*, Applied
  Mathematics and Computation, 2015 (DOI: 10.1016/j.amc.2015.08.107).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Matrix Real ENNReal Polynomial

namespace PaperLib.HybridLegendre

-- ## Shared `L²` and `Finset` helpers

section Helpers

private lemma intervalIntegral_zero_one_eq_setIntegral_Ico (f : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t in Set.Ico (0 : ℝ) 1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo]

private lemma memLp_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact MemLp.zero (p := 2) (μ := μ)
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma coeFn_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    (⇑(∑ i ∈ s, f i) : α → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [hx, Pi.zero_apply]; rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hs
    rw [hadd, Pi.add_apply, hs, Finset.sum_insert ha]

private lemma integral_sq_Ico_eq_norm_toLp_sq {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    ∫ t in (0 : ℝ)..1, (f t) ^ 2 = ‖hf.toLp f‖ ^ 2 := by
  rw [intervalIntegral_zero_one_eq_setIntegral_Ico]
  simpa only [Real.norm_eq_abs, sq_abs] using hf.norm_toLp_sq.symm

private lemma toLp_sub_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hsub : MemLp (fun x ↦ f x - g x) 2 μ) :
    hf.toLp f - hg.toLp g = hsub.toLp (fun x ↦ f x - g x) := by
  rw [Lp.ext_iff]
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp,
    hsub.coeFn_toLp] with x h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, h4]

private lemma intervalIntegrable_of_integrableOn_Ico {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1)) : IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact hf.mono_set Set.Ioo_subset_Ico_self

private lemma intervalIntegrable_mul_bounded {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioo 0 1)))
    (hg_bd : ∀ t, ‖g t‖ ≤ 1) : IntervalIntegrable (fun t ↦ f t * g t) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hint : Integrable (fun t ↦ g t * f t) (volume.restrict (Set.Ioo 0 1)) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hf).bdd_mul hg_meas
      (Filter.Eventually.of_forall hg_bd)
  exact hint.congr (Filter.Eventually.of_forall fun t ↦ mul_comm _ _)

private lemma prod_restrict_Ico :
    (volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1)) =
      volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

private lemma orthonormal_hybridOrthonormalLp_fin (q r : ℕ) :
    Orthonormal ℝ (fun km : Fin q × Fin r ↦ hybridOrthonormalLp q (km.1, km.2)) :=
  (orthonormal_hybridOrthonormalLp q).comp (fun km : Fin q × Fin r ↦ (km.1, (km.2 : ℕ)))
    fun ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ h ↦ by simp only [Prod.mk.injEq, Fin.val_inj] at h; ext <;> simp [h]

private lemma tendsto_sum_finset_of_hasSum {ι : Type*} {f : ι → ℝ} {a : ℝ} (hf : HasSum f a)
    {sr : ℕ → Finset ι} (hsr : Tendsto sr atTop atTop) :
    Tendsto (fun n ↦ ∑ i ∈ sr n, f i) atTop (nhds a) :=
  hf.comp hsr

private lemma norm_sub_starProjection_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U : Submodule ℝ E} [U.HasOrthogonalProjection] (y x : E) (hx : x ∈ U) :
    ‖y - U.starProjection y‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
  have h0 : @inner ℝ _ _ (y - U.starProjection y) (U.starProjection y - x) = 0 :=
    U.starProjection_inner_eq_zero y _ (U.sub_mem (U.starProjection_apply_mem y) hx)
  have hdecomp : y - x = (y - U.starProjection y) + (U.starProjection y - x) := by abel
  have hpy : ‖y - x‖ ^ 2 = ‖y - U.starProjection y‖ ^ 2 + ‖U.starProjection y - x‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (y - U.starProjection y) (U.starProjection y - x) h0
    rw [← hdecomp] at h
    simpa only [sq] using h
  linarith [sq_nonneg ‖U.starProjection y - x‖]

private lemma intervalIntegrable_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume 0 1 := by
  have heq : (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, f i := by ext t; simp
  rw [heq]
  exact IntervalIntegrable.sum s hf

end Helpers

-- ## One-variable hybrid $L^2$ projection

section HybridProjection

/-- The `(k, m)`-th hybrid Fourier coefficient of `f` on `[0, 1)`:
`f_{km} = q (2m + 1) ∫ t in 0..1, f t * hybridFun q k m t`. -/
@[expose]
def hybridCoeff (q : ℕ) (f : ℝ → ℝ) (k m : ℕ) : ℝ :=
  (q : ℝ) * (2 * (m : ℝ) + 1) * ∫ t in (0 : ℝ)..1, f t * hybridFun q k m t

/-- Definitional unfolding of `PaperLib.HybridLegendre.hybridCoeff`. -/
lemma hybridCoeff_def (q : ℕ) (f : ℝ → ℝ) (k m : ℕ) :
    hybridCoeff q f k m =
      (q : ℝ) * (2 * (m : ℝ) + 1) * ∫ t in (0 : ℝ)..1, f t * hybridFun q k m t := rfl

/-- At `q = 0`, every hybrid Fourier coefficient vanishes. -/
theorem hybridCoeff_zero_left (f : ℝ → ℝ) (k m : ℕ) : hybridCoeff 0 f k m = 0 := by
  simp [hybridCoeff_def]

/-- Outside `k < q`, every hybrid Fourier coefficient vanishes. -/
@[simp]
theorem hybridCoeff_eq_zero_of_le {q : ℕ} (f : ℝ → ℝ) {k : ℕ} (hk : q ≤ k) (m : ℕ) :
    hybridCoeff q f k m = 0 := by
  simp [hybridCoeff_def, hk]

/-- Bridge between `hybridCoeff` and the orthonormal inner-product integral. -/
theorem hybridCoeff_mul_hybridFun (q : ℕ) (f : ℝ → ℝ) (k m : ℕ) (t : ℝ) :
    hybridCoeff q f k m * hybridFun q k m t =
      (∫ s in (0 : ℝ)..1, f s * hybridOrthonormal q k m s) * hybridOrthonormal q k m t := by
  have hmul : (fun s ↦ f s * hybridOrthonormal q k m s) =
      fun s ↦ Real.sqrt ((q : ℝ) * (2 * (m : ℝ) + 1)) * (f s * hybridFun q k m s) := by
    ext s; rw [hybridOrthonormal_apply]; ring
  rw [hmul, intervalIntegral.integral_const_mul, hybridOrthonormal_apply, hybridCoeff_def]
  have hsq : Real.sqrt ((q : ℝ) * (2 * (m : ℝ) + 1)) *
      Real.sqrt ((q : ℝ) * (2 * (m : ℝ) + 1)) = (q : ℝ) * (2 * (m : ℝ) + 1) :=
    Real.mul_self_sqrt (by positivity)
  calc
    (q : ℝ) * (2 * (m : ℝ) + 1) * (∫ s in (0 : ℝ)..1, f s * hybridFun q k m s) *
        hybridFun q k m t
      = (Real.sqrt ((q : ℝ) * (2 * (m : ℝ) + 1)) *
          Real.sqrt ((q : ℝ) * (2 * (m : ℝ) + 1))) *
          (∫ s in (0 : ℝ)..1, f s * hybridFun q k m s) * hybridFun q k m t := by rw [hsq]
    _ = Real.sqrt ((q : ℝ) * (2 * (m : ℝ) + 1)) * (∫ s in (0 : ℝ)..1, f s * hybridFun q k m s) *
          (Real.sqrt ((q : ℝ) * (2 * (m : ℝ) + 1)) * hybridFun q k m t) := by ring

/-- Hybrid Fourier coefficients of a basis function `hybridFun q l n`. -/
@[simp]
theorem hybridCoeff_hybridFun {q k l : ℕ} (hk : k < q) (hl : l < q) (m n : ℕ) :
    hybridCoeff q (hybridFun q l n) k m = if k = l ∧ m = n then 1 else 0 := by
  rw [hybridCoeff_def, show (fun t ↦ hybridFun q l n t * hybridFun q k m t) =
      fun t ↦ hybridFun q k m t * hybridFun q l n t by ext t; ring,
    integral_hybridFun_mul_hybridFun hk hl m n]
  split_ifs with h
  · have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
    exact mul_inv_cancel₀ (by positivity)
  · simp

/-- Almost-everywhere congruence on `[0, 1)` for `hybridCoeff`. -/
theorem hybridCoeff_congr_ae {q : ℕ} {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)] g) (k m : ℕ) :
    hybridCoeff q f k m = hybridCoeff q g k m := by
  rw [hybridCoeff_def, hybridCoeff_def, intervalIntegral_zero_one_eq_setIntegral_Ico,
    intervalIntegral_zero_one_eq_setIntegral_Ico]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [h] with t ht; rw [ht]

/-- The flattened hybrid Fourier coefficient vector `F : Fin (q * r) → ℝ` of `f`. -/
@[expose]
def hybridCoeffVec (q r : ℕ) (f : ℝ → ℝ) : Fin (q * r) → ℝ :=
  fun i ↦ let km := finProdFinEquiv.symm i; hybridCoeff q f km.1 km.2

/-- Definitional unfolding of `PaperLib.HybridLegendre.hybridCoeffVec`. -/
lemma hybridCoeffVec_def (q r : ℕ) (f : ℝ → ℝ) :
    hybridCoeffVec q r f =
      fun i ↦ let km := finProdFinEquiv.symm i; hybridCoeff q f km.1 km.2 := rfl

/-- Indexing `hybridCoeffVec` via `finProdFinEquiv (k, m)` recovers `hybridCoeff q f k m`. -/
@[simp, grind =]
theorem hybridCoeffVec_finProdFinEquiv (q r : ℕ) (f : ℝ → ℝ) (k : Fin q) (m : Fin r) :
    hybridCoeffVec q r f (finProdFinEquiv (k, m)) = hybridCoeff q f k m := by
  simp [hybridCoeffVec]

/-- The one-variable order-`(q, r)` hybrid $L^2$ projection `Π_{q, r} f` on `ℝ`:
`(Π_{q, r} f)(t) = F ⬝ᵥ B(t) = ∑ k < q, ∑ m < r, f_{km} b_{km}(t)`. -/
@[expose]
def hybridProj (q r : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  dotProduct (hybridCoeffVec q r f) (hybridVec q r t)

/-- Definitional unfolding of `PaperLib.HybridLegendre.hybridProj`. -/
lemma hybridProj_def (q r : ℕ) (f : ℝ → ℝ) :
    hybridProj q r f = fun t ↦ dotProduct (hybridCoeffVec q r f) (hybridVec q r t) := rfl

/-- Pointwise evaluation formula for `PaperLib.HybridLegendre.hybridProj`. -/
@[grind =]
lemma hybridProj_apply (q r : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    hybridProj q r f t = dotProduct (hybridCoeffVec q r f) (hybridVec q r t) := rfl

/-- Double-sum expansion of `hybridProj q r f t`. -/
theorem hybridProj_eq_sum (q r : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    hybridProj q r f t =
      ∑ k : Fin q, ∑ m : Fin r, hybridCoeff q f k m * hybridFun q k m t := by
  rw [hybridProj_apply, dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hybridCoeffVec_finProdFinEquiv, hybridVec_finProdFinEquiv]

/-- Orthonormal double-sum expansion of `hybridProj q r f t`. -/
theorem hybridProj_eq_sum_orthonormal (q r : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    hybridProj q r f t =
      ∑ k : Fin q, ∑ m : Fin r,
        (∫ s in (0 : ℝ)..1, f s * hybridOrthonormal q k m s) * hybridOrthonormal q k m t := by
  rw [hybridProj_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦
    hybridCoeff_mul_hybridFun q f k m t

/-- At `q = 0`, `hybridProj 0 r f` vanishes everywhere. -/
@[simp]
theorem hybridProj_zero_left (r : ℕ) (f : ℝ → ℝ) (t : ℝ) : hybridProj 0 r f t = 0 := by
  simp [hybridProj_eq_sum]

/-- At `r = 0`, `hybridProj q 0 f` vanishes everywhere. -/
@[simp]
theorem hybridProj_zero_right (q : ℕ) (f : ℝ → ℝ) (t : ℝ) : hybridProj q 0 f t = 0 := by
  simp [hybridProj_eq_sum]

/-- Outside `[0, 1)`, `hybridProj q r f t = 0`. -/
theorem hybridProj_eq_zero_of_notMem (q r : ℕ) (f : ℝ → ℝ) {t : ℝ}
    (ht : t ∉ Set.Ico (0 : ℝ) 1) : hybridProj q r f t = 0 := by
  rw [hybridProj_apply, hybridVec_eq_zero_of_notMem q r ht, dotProduct_zero]

/-- Measurability of `PaperLib.HybridLegendre.hybridProj q r f`. -/
@[fun_prop]
theorem measurable_hybridProj (q r : ℕ) (f : ℝ → ℝ) : Measurable (hybridProj q r f) := by
  simp_rw [hybridProj_def, dotProduct]
  exact Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_hybridVec_coord q r i)

/-- `hybridProj q r f` belongs to `L²([0, 1))`. -/
theorem memLp_hybridProj (q r : ℕ) (f : ℝ → ℝ) :
    MemLp (hybridProj q r f) 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hrew : hybridProj q r f =
      fun t ↦ ∑ i : Fin (q * r), hybridCoeffVec q r f i * hybridVec q r t i := by
    ext t; rfl
  rw [hrew]
  exact memLp_finset_sum' _ fun i _ ↦ (memLp_hybridVec_coord q r i).const_mul _

/-- The finite-dimensional hybrid approximation subspace
`V_{q, r} = span {b_{km} : k < q, m < r}` inside `L²([0, 1))`. -/
@[expose]
def hybridSpan (q r : ℕ) : Submodule ℝ (Lp ℝ 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :=
  Submodule.span ℝ (Set.range fun km : Fin q × Fin r ↦ hybridOrthonormalLp q (km.1, km.2))

/-- Finite dimensionality of `PaperLib.HybridLegendre.hybridSpan q r`. -/
instance finiteDimensional_hybridSpan (q r : ℕ) : FiniteDimensional ℝ (hybridSpan q r) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

private lemma memLp_dotProduct_hybridVec (q r : ℕ) (c : Fin (q * r) → ℝ) :
    MemLp (fun t ↦ dotProduct c (hybridVec q r t)) 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hrew : (fun t ↦ dotProduct c (hybridVec q r t)) =
      fun t ↦ ∑ i : Fin (q * r), c i * hybridVec q r t i := by
    ext t; rfl
  rw [hrew]
  exact memLp_finset_sum' _ fun i _ ↦ (memLp_hybridVec_coord q r i).const_mul _

/-- Membership characterization for `hybridSpan q r`: `v ∈ V_{q, r}` if and only if `v` agrees
almost everywhere on `[0, 1)` with a linear combination `t ↦ c ⬝ᵥ B(t)`. -/
theorem mem_hybridSpan_iff {q r : ℕ}
    (v : Lp ℝ 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    v ∈ hybridSpan q r ↔
      ∃ c : Fin (q * r) → ℝ,
        (v : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)]
          fun t ↦ dotProduct c (hybridVec q r t) := by
  constructor
  · intro hv
    rw [hybridSpan, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨d, rfl⟩ := hv
    refine ⟨fun i ↦ let km := finProdFinEquiv.symm i
        Real.sqrt ((q : ℝ) * (2 * (km.2 : ℝ) + 1)) * d km, ?_⟩
    have h1 : ∀ km : Fin q × Fin r,
        (⇑(d km • hybridOrthonormalLp q (km.1, km.2)) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ico 0 1)]
          fun t ↦ d km * hybridOrthonormal q km.1 km.2 t := fun km ↦ by
      filter_upwards [Lp.coeFn_smul (d km) (hybridOrthonormalLp q (km.1, km.2)),
        coeFn_hybridOrthonormalLp q (km.1, km.2)] with t hsmul hcoe
      simp [hsmul, hcoe, smul_eq_mul]
    have hcoe := coeFn_finset_sum' (Finset.univ : Finset (Fin q × Fin r))
      (fun km ↦ d km • hybridOrthonormalLp q (km.1, km.2))
    filter_upwards [hcoe, Filter.eventually_all.mpr h1] with t ht hall
    rw [ht, Finset.sum_congr rfl fun km _ ↦ hall km, dotProduct,
      ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Equiv.symm_apply_apply, hybridVec_finProdFinEquiv, hybridOrthonormal_apply]; ring
  · rintro ⟨c, hc⟩
    have hsum_mem : ∑ km : Fin q × Fin r,
        (c (finProdFinEquiv km) / Real.sqrt ((q : ℝ) * (2 * (km.2 : ℝ) + 1))) •
          hybridOrthonormalLp q (km.1, km.2) ∈ hybridSpan q r :=
      Submodule.sum_mem _ fun km _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨km, rfl⟩)
    convert hsum_mem using 1
    rw [Lp.ext_iff]
    have hcoe := coeFn_finset_sum' (Finset.univ : Finset (Fin q × Fin r))
      (fun km ↦ (c (finProdFinEquiv km) / Real.sqrt ((q : ℝ) * (2 * (km.2 : ℝ) + 1))) •
        hybridOrthonormalLp q (km.1, km.2))
    have h1 : ∀ km : Fin q × Fin r,
        (⇑((c (finProdFinEquiv km) / Real.sqrt ((q : ℝ) * (2 * (km.2 : ℝ) + 1))) •
          hybridOrthonormalLp q (km.1, km.2)) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)]
          fun t ↦ c (finProdFinEquiv km) * hybridFun q km.1 km.2 t := fun km ↦ by
      filter_upwards [Lp.coeFn_smul
          (c (finProdFinEquiv km) / Real.sqrt ((q : ℝ) * (2 * (km.2 : ℝ) + 1)))
          (hybridOrthonormalLp q (km.1, km.2)),
        coeFn_hybridOrthonormalLp q (km.1, km.2)] with t hsmul hcoe_km
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hcoe_km, hybridOrthonormal_apply]
      have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt km.1.isLt)
      have hpos : (0 : ℝ) < Real.sqrt ((q : ℝ) * (2 * (km.2 : ℝ) + 1)) :=
        Real.sqrt_pos.mpr (by positivity)
      field_simp [hpos.ne']
    filter_upwards [hc, hcoe, Filter.eventually_all.mpr h1] with t hvt ht hall
    rw [hvt, ht, Finset.sum_congr rfl fun km _ ↦ hall km,
      dotProduct, ← Equiv.sum_comp finProdFinEquiv]
    exact Finset.sum_congr rfl fun km _ ↦ by rw [hybridVec_finProdFinEquiv]

/-- The `L²([0, 1))` element represented by `hybridProj q r f`. -/
def hybridProjLp (q r : ℕ) (f : ℝ → ℝ) :
    Lp ℝ 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  (memLp_hybridProj q r f).toLp (hybridProj q r f)

/-- Almost-everywhere representative of `PaperLib.HybridLegendre.hybridProjLp`. -/
theorem coeFn_hybridProjLp (q r : ℕ) (f : ℝ → ℝ) :
    (hybridProjLp q r f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)] hybridProj q r f :=
  MemLp.coeFn_toLp _

/-- `hybridProjLp q r f` belongs to `hybridSpan q r`. -/
theorem hybridProjLp_mem_hybridSpan (q r : ℕ) (f : ℝ → ℝ) :
    hybridProjLp q r f ∈ hybridSpan q r :=
  (mem_hybridSpan_iff _).mpr ⟨hybridCoeffVec q r f, coeFn_hybridProjLp q r f⟩

/-- On `L²([0, 1))`, `(hybridSpan q r).starProjection` equals `hybridProjLp q r`. -/
theorem hybridProjLp_eq_starProjection (q r : ℕ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    (hybridSpan q r).starProjection (hf.toLp f) = hybridProjLp q r f := by
  rw [(orthonormal_hybridOrthonormalLp_fin q r).starProjection_apply_eq_sum
      (U := hybridSpan q r) rfl (hf.toLp f), Lp.ext_iff]
  have h1 : ∀ km : Fin q × Fin r,
      (⇑(@inner ℝ _ _ (hybridOrthonormalLp q (km.1, km.2)) (hf.toLp f) •
        hybridOrthonormalLp q (km.1, km.2)) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)]
        fun t ↦ (∫ s in (0 : ℝ)..1, f s * hybridOrthonormal q km.1 km.2 s) *
          hybridOrthonormal q km.1 km.2 t := fun km ↦ by
    have hip : @inner ℝ _ _ (hybridOrthonormalLp q (km.1, km.2)) (hf.toLp f) =
        ∫ s in (0 : ℝ)..1, f s * hybridOrthonormal q km.1 km.2 s := by
      rw [real_inner_comm, inner_hybridOrthonormalLp_eq,
        intervalIntegral_zero_one_eq_setIntegral_Ico,
        intervalIntegral_zero_one_eq_setIntegral_Ico]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with s hs; rw [hs]
    filter_upwards [Lp.coeFn_smul (@inner ℝ _ _ (hybridOrthonormalLp q (km.1, km.2)) (hf.toLp f))
        (hybridOrthonormalLp q (km.1, km.2)),
      coeFn_hybridOrthonormalLp q (km.1, km.2)] with t hsmul hcoe
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hip, hcoe]
  have hsum := coeFn_finset_sum' (Finset.univ : Finset (Fin q × Fin r))
    (fun km ↦ @inner ℝ _ _ (hybridOrthonormalLp q (km.1, km.2)) (hf.toLp f) •
      hybridOrthonormalLp q (km.1, km.2))
  filter_upwards [hsum, coeFn_hybridProjLp q r f, Filter.eventually_all.mpr h1] with t hs hp hall
  rw [hs, hp, Finset.sum_congr rfl fun km _ ↦ hall km, hybridProj_eq_sum_orthonormal,
    Fintype.sum_prod_type]

/-- Orthogonality of `f - hybridProj q r f` to each basis function `hybridFun q k m`
with `k < q` and `m < r`. -/
theorem integral_sub_hybridProj_mul_hybridFun {q r k m : ℕ} (hk : k < q) (hm : m < r)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    ∫ t in (0 : ℝ)..1, (f t - hybridProj q r f t) * hybridFun q k m t = 0 := by
  have hint1 : IntervalIntegrable (fun t ↦ f t * hybridFun q k m t) volume 0 1 :=
    intervalIntegrable_mul_bounded hf
      ((measurable_hybridFun q k m).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono Set.Ioo_subset_Ico_self le_rfl))
      fun t ↦ by simpa only [Real.norm_eq_abs] using abs_hybridFun_le_one q k m t
  have hproj_int : IntervalIntegrable (hybridProj q r f) volume 0 1 :=
    intervalIntegrable_of_integrableOn_Ico ((memLp_hybridProj q r f).integrable one_le_two)
  have hint2 : IntervalIntegrable (fun t ↦ hybridProj q r f t * hybridFun q k m t) volume 0 1 :=
    intervalIntegrable_mul_bounded hproj_int
      ((measurable_hybridFun q k m).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono Set.Ioo_subset_Ico_self le_rfl))
      fun t ↦ by simpa only [Real.norm_eq_abs] using abs_hybridFun_le_one q k m t
  have hrew : (fun t ↦ (f t - hybridProj q r f t) * hybridFun q k m t) =
      fun t ↦ f t * hybridFun q k m t - hybridProj q r f t * hybridFun q k m t := by ext t; ring
  rw [hrew, intervalIntegral.integral_sub hint1 hint2]
  have hsum_fn : (fun t ↦ hybridProj q r f t * hybridFun q k m t) =
      fun t ↦ ∑ l : Fin q, ∑ n : Fin r,
        hybridCoeff q f l n * (hybridFun q l n t * hybridFun q k m t) := by
    ext t; rw [hybridProj_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hint_term : ∀ l : Fin q, ∀ n : Fin r,
      IntervalIntegrable
        (fun t ↦ hybridCoeff q f l n * (hybridFun q l n t * hybridFun q k m t)) volume 0 1 :=
    fun l n ↦ intervalIntegrable_of_integrableOn_Ico
      (((memLp_hybridFun q l n).integrable_mul (memLp_hybridFun q k m)).const_mul _)
  have hsum_int : ∫ t in (0 : ℝ)..1,
      ∑ l : Fin q, (∑ n : Fin r,
        hybridCoeff q f l n * (hybridFun q l n t * hybridFun q k m t)) =
      ∑ l : Fin q, ∑ n : Fin r,
        hybridCoeff q f l n * ∫ t in (0 : ℝ)..1, hybridFun q l n t * hybridFun q k m t := by
    rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
      (f := fun (l : Fin q) (t : ℝ) ↦ ∑ n : Fin r,
        hybridCoeff q f l n * (hybridFun q l n t * hybridFun q k m t))
      fun l _ ↦ intervalIntegrable_finset_sum_fun Finset.univ fun n _ ↦ hint_term l n]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
      (f := fun (n : Fin r) (t : ℝ) ↦
        hybridCoeff q f l n * (hybridFun q l n t * hybridFun q k m t))
      fun n _ ↦ hint_term l n]
    exact Finset.sum_congr rfl fun n _ ↦ intervalIntegral.integral_const_mul _ _
  rw [hsum_fn, hsum_int]
  let kFin : Fin q := ⟨k, hk⟩
  let mFin : Fin r := ⟨m, hm⟩
  have hsum_eq : ∑ l : Fin q, ∑ n : Fin r,
      hybridCoeff q f l n * ∫ t in (0 : ℝ)..1, hybridFun q l n t * hybridFun q k m t =
      hybridCoeff q f kFin mFin * ((q : ℝ) * (2 * (m : ℝ) + 1))⁻¹ := by
    rw [Finset.sum_eq_single kFin]
    · rw [Finset.sum_eq_single mFin]
      · rw [integral_hybridFun_mul_hybridFun hk hk m m]; simp [kFin, mFin]
      · intro n _ hn
        rw [integral_hybridFun_mul_hybridFun hk hk (n : ℕ) m]
        have hnm : (n : ℕ) ≠ m := fun h ↦ hn (Fin.ext h)
        simp [hnm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro l _ hl
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [integral_hybridFun_mul_hybridFun l.isLt hk (n : ℕ) m]
      have hlk : (l : ℕ) ≠ k := fun h ↦ hl (Fin.ext h)
      simp [hlk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum_eq]
  change (∫ t in (0 : ℝ)..1, f t * hybridFun q k m t) -
      hybridCoeff q f k m * ((q : ℝ) * (2 * (m : ℝ) + 1))⁻¹ = 0
  rw [hybridCoeff_def]
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have hpos : (q : ℝ) * (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  rw [mul_assoc _ _ ((q : ℝ) * (2 * (m : ℝ) + 1))⁻¹,
    mul_comm (∫ t in (0 : ℝ)..1, f t * hybridFun q k m t),
    ← mul_assoc, mul_inv_cancel₀ hpos, one_mul, sub_self]

/-- Orthogonality of `f - hybridProj q r f` to every function `t ↦ c ⬝ᵥ hybridVec q r t`. -/
theorem integral_sub_hybridProj_mul_dotProduct (q r : ℕ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (c : Fin (q * r) → ℝ) :
    ∫ t in (0 : ℝ)..1, (f t - hybridProj q r f t) * dotProduct c (hybridVec q r t) = 0 := by
  have hproj_int : IntervalIntegrable (hybridProj q r f) volume 0 1 :=
    intervalIntegrable_of_integrableOn_Ico ((memLp_hybridProj q r f).integrable one_le_two)
  have hrew : (fun t ↦ (f t - hybridProj q r f t) * dotProduct c (hybridVec q r t)) =
      fun t ↦ ∑ i : Fin (q * r), c i * ((f t - hybridProj q r f t) * hybridVec q r t i) := by
    ext t; rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrew, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    have hfun : (fun x ↦ (f x - hybridProj q r f x) * hybridVec q r x i) =
        fun x ↦ (f x - hybridProj q r f x) *
          hybridFun q (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 x := by
      ext x; rw [hybridVec_apply]
    rw [hfun, integral_sub_hybridProj_mul_hybridFun (finProdFinEquiv.symm i).1.isLt
      (finProdFinEquiv.symm i).2.isLt hf, mul_zero]
  · intro i _
    have hbd : ∀ t, ‖hybridVec q r t i‖ ≤ 1 := fun t ↦ by
      rw [Real.norm_eq_abs, hybridVec_apply]; exact abs_hybridFun_le_one q _ _ t
    exact (intervalIntegrable_mul_bounded (hf.sub hproj_int)
      ((measurable_hybridVec_coord q r i).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono Set.Ioo_subset_Ico_self le_rfl))
      hbd).const_mul _

/-- **Pythagorean identity** for the one-variable hybrid projection on `[0, 1)`. -/
theorem integral_sub_hybridProj_sq_add_integral_hybridProj_sq_eq (q r : ℕ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    (∫ t in (0 : ℝ)..1, (f t - hybridProj q r f t) ^ 2) +
        (∫ t in (0 : ℝ)..1, (hybridProj q r f t) ^ 2) =
      ∫ t in (0 : ℝ)..1, (f t) ^ 2 := by
  have hsub_mem : MemLp (fun t ↦ f t - hybridProj q r f t) 2 (volume.restrict (Set.Ico 0 1)) :=
    hf.sub (memLp_hybridProj q r f)
  rw [integral_sq_Ico_eq_norm_toLp_sq hsub_mem,
    integral_sq_Ico_eq_norm_toLp_sq (memLp_hybridProj q r f),
    integral_sq_Ico_eq_norm_toLp_sq hf]
  have hpy := Submodule.norm_sq_eq_add_norm_sq_starProjection (hf.toLp f) (hybridSpan q r)
  rw [Submodule.starProjection_orthogonal_val, hybridProjLp_eq_starProjection q r hf] at hpy
  have hdiff : hf.toLp f - hybridProjLp q r f = hsub_mem.toLp (fun t ↦ f t - hybridProj q r f t) :=
    toLp_sub_eq hf (memLp_hybridProj q r f) hsub_mem
  rw [hdiff] at hpy
  change ‖hsub_mem.toLp (fun t ↦ f t - hybridProj q r f t)‖ ^ 2 + ‖hybridProjLp q r f‖ ^ 2 =
    ‖hf.toLp f‖ ^ 2
  linarith [hpy]

/-- **Best $L^2([0, 1))$ approximation**: `hybridProj q r f` minimizes the squared $L^2([0, 1))$
error among all elements `t ↦ c ⬝ᵥ B(t)` of `V_{q, r}`. -/
theorem integral_sub_hybridProj_sq_le (q r : ℕ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) (c : Fin (q * r) → ℝ) :
    ∫ t in (0 : ℝ)..1, (f t - hybridProj q r f t) ^ 2 ≤
      ∫ t in (0 : ℝ)..1, (f t - dotProduct c (hybridVec q r t)) ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ dotProduct c (hybridVec q r t)
  have hg_mem : MemLp g 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) := memLp_dotProduct_hybridVec q r c
  have hsub1 : MemLp (fun t ↦ f t - hybridProj q r f t) 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    hf.sub (memLp_hybridProj q r f)
  have hsub2 : MemLp (fun t ↦ f t - g t) 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) := hf.sub hg_mem
  rw [integral_sq_Ico_eq_norm_toLp_sq hsub1, integral_sq_Ico_eq_norm_toLp_sq hsub2]
  have hmin := norm_sub_starProjection_sq_le (U := hybridSpan q r) (hf.toLp f) (hg_mem.toLp g)
    ((mem_hybridSpan_iff _).mpr ⟨c, hg_mem.coeFn_toLp⟩)
  rw [hybridProjLp_eq_starProjection q r hf] at hmin
  have hd1 : hf.toLp f - hybridProjLp q r f = hsub1.toLp (fun t ↦ f t - hybridProj q r f t) :=
    toLp_sub_eq hf (memLp_hybridProj q r f) hsub1
  have hd2 : hf.toLp f - hg_mem.toLp g = hsub2.toLp (fun t ↦ f t - g t) :=
    toLp_sub_eq hf hg_mem hsub2
  rw [hd1, hd2] at hmin
  exact hmin

/-- Uniqueness of hybrid coefficients on `[0, 1)`: if `0 < q` and `f t = c ⬝ᵥ hybridVec q r t`
for all `t ∈ [0, 1)`, then `c = hybridCoeffVec q r f`. -/
theorem eq_hybridCoeffVec_of_eqOn {q r : ℕ} (hq : 0 < q) {f : ℝ → ℝ} {c : Fin (q * r) → ℝ}
    (hf : ∀ t ∈ Set.Ico (0 : ℝ) 1, f t = dotProduct c (hybridVec q r t)) :
    c = hybridCoeffVec q r f := by
  ext i
  obtain ⟨⟨k, m⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [hybridCoeffVec_finProdFinEquiv, hybridCoeff_def]
  have hcongr : ∫ t in (0 : ℝ)..1, f t * hybridFun q k m t =
      ∫ t in (0 : ℝ)..1, dotProduct c (hybridVec q r t) * hybridFun q k m t := by
    rw [intervalIntegral_zero_one_eq_setIntegral_Ico, intervalIntegral_zero_one_eq_setIntegral_Ico]
    exact setIntegral_congr_fun measurableSet_Ico fun t ht ↦ by rw [hf t ht]
  rw [hcongr]
  have hsum : (fun t ↦ dotProduct c (hybridVec q r t) * hybridFun q k m t) =
      fun t ↦ ∑ j : Fin (q * r), c j * (hybridVec q r t j * hybridFun q k m t) := by
    ext t; rw [dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_j : ∀ j : Fin (q * r),
      IntervalIntegrable (fun t ↦ c j * (hybridVec q r t j * hybridFun q k m t)) volume 0 1 :=
    fun j ↦ intervalIntegrable_of_integrableOn_Ico
      (((memLp_hybridVec_coord q r j).integrable_mul (memLp_hybridFun q k m)).const_mul _)
  rw [hsum, intervalIntegral.integral_finsetSum fun j _ ↦ hint_j j]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [Finset.sum_eq_single (finProdFinEquiv (k, m))]
  · have hrew0 : (fun x : ℝ ↦ hybridVec q r x (finProdFinEquiv (k, m)) * hybridFun q k m x) =
        fun x ↦ hybridFun q k m x * hybridFun q k m x := by
      ext x; rw [hybridVec_finProdFinEquiv]
    rw [hrew0, integral_hybridFun_mul_hybridFun k.isLt k.isLt m m]
    simp only [and_self, ↓reduceIte]
    have _hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hpos : (q : ℝ) * (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    rw [mul_comm (c _), ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
  · intro j _ hj
    have hrew : (fun x : ℝ ↦ hybridVec q r x j * hybridFun q k m x) =
        fun x ↦ hybridFun q (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 x *
          hybridFun q k m x := by ext x; rw [hybridVec_apply]
    rw [hrew, integral_hybridFun_mul_hybridFun (finProdFinEquiv.symm j).1.isLt k.isLt _ m]
    have hne : ¬((finProdFinEquiv.symm j).1 = k ∧ (finProdFinEquiv.symm j).2 = m) := by
      rintro ⟨h1, h2⟩
      apply hj
      have hpair : finProdFinEquiv.symm j = (k, m) := Prod.ext h1 h2
      exact finProdFinEquiv.symm_apply_eq.mp hpair
    have hne_val : ¬((finProdFinEquiv.symm j).1.val = k.val ∧
        (finProdFinEquiv.symm j).2.val = m.val) := fun ⟨h1, h2⟩ ↦
      hne ⟨Fin.ext h1, Fin.ext h2⟩
    rw [ite_eq_right hne_val, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Exact polynomial reproduction in 1D**: for `0 < q` and every polynomial `p : ℝ[X]` of
degree `< r`, `hybridProj q r (fun s ↦ p.eval s) t = p.eval t` for all `t ∈ [0, 1)`. -/
theorem hybridProj_eval_eq_of_degree_lt {q r : ℕ} (hq : 0 < q) (p : ℝ[X])
    (hp : p.degree < (r : WithBot ℕ)) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    hybridProj q r (fun s ↦ p.eval s) t = p.eval t := by
  have _hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h2q : (2 * (q : ℝ)) ≠ 0 := by positivity
  have hcoeff_k : ∀ k : Fin q, ∃ ck : ℕ → ℝ, ∀ s : ℝ,
      p.eval s = ∑ m ∈ Finset.range r,
        ck m * (Polynomial.legendre m).eval (2 * (q : ℝ) * s - 2 * (k : ℝ) - 1) := by
    intro k
    let lin : ℝ[X] :=
      Polynomial.C (2 * (q : ℝ))⁻¹ * (Polynomial.X + Polynomial.C (2 * (k : ℝ) + 1))
    have hlin_deg : lin.degree = (1 : WithBot ℕ) := by
      rw [show lin = Polynomial.C (2 * (q : ℝ))⁻¹ * Polynomial.X +
          Polynomial.C ((2 * (q : ℝ))⁻¹ * (2 * (k : ℝ) + 1)) by
          dsimp [lin]; rw [mul_add, Polynomial.C_mul],
        Polynomial.degree_add_C
          (by rw [Polynomial.degree_C_mul_X (inv_ne_zero h2q)]; exact zero_lt_one),
        Polynomial.degree_C_mul_X (inv_ne_zero h2q)]
    have hcomp_deg : (p.comp lin).degree < (r : WithBot ℕ) := by
      by_cases hp0 : p = 0
      · subst hp0; simp
      · rwa [Polynomial.degree_comp (by rw [hlin_deg]; exact WithBot.coe_pos.mpr Nat.one_pos),
          hlin_deg, mul_one]
    obtain ⟨ck, hck⟩ := Polynomial.exists_eq_sum_legendre hcomp_deg
    refine ⟨ck, fun s ↦ ?_⟩
    have harg : (p.comp lin).eval (2 * (q : ℝ) * s - 2 * (k : ℝ) - 1) = p.eval s := by
      simp only [lin, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_add, Polynomial.eval_X]
      congr 1; field_simp [h2q]; ring
    rw [← harg, hck]
    simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] using
      map_sum (Polynomial.evalRingHom (2 * (q : ℝ) * s - 2 * (k : ℝ) - 1))
        (fun m ↦ Polynomial.C (ck m) * Polynomial.legendre m) (Finset.range r)
  choose ck hck using hcoeff_k
  let c : Fin (q * r) → ℝ := fun i ↦ let km := finProdFinEquiv.symm i; ck km.1 km.2
  have hrep : ∀ s ∈ Set.Ico (0 : ℝ) 1, p.eval s = dotProduct c (hybridVec q r s) := by
    intro s hs
    rw [dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hsum_k : ∑ k : Fin q, ∑ m : Fin r, c (finProdFinEquiv (k, m)) *
          hybridVec q r s (finProdFinEquiv (k, m)) =
        ∑ k : Fin q, blockPulse q k s * p.eval s := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [c, Equiv.symm_apply_apply, hybridVec_finProdFinEquiv, hybridFun_apply]
      rw [hck k s, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsum_k, ← Finset.sum_mul, sum_blockPulse_eq_one hq hs, one_mul]
  have hc_eq : c = hybridCoeffVec q r (fun s ↦ p.eval s) := eq_hybridCoeffVec_of_eqOn hq hrep
  rw [hybridProj_apply, ← hc_eq]
  exact (hrep t ht).symm

/-- **$L^2([0, 1))$ convergence of `hybridProj q r f` as `r → ∞`**: for `0 < q` and every
`f ∈ L²([0, 1))`, `∫ t in 0..1, (f t - hybridProj q r f t) ^ 2 → 0` as `r → ∞`. -/
theorem tendsto_integral_sub_hybridProj_sq {q : ℕ} (hq : 0 < q) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    Tendsto (fun r ↦ ∫ t in (0 : ℝ)..1, (f t - hybridProj q r f t) ^ 2) atTop (nhds 0) := by
  have hpars := hasSum_sq_integral_hybridOrthonormal_mul q hq (hf.toLp f)
  rw [← integral_sq_Ico_eq_norm_toLp_sq hf] at hpars
  have hpars' : HasSum (fun km : Fin q × ℕ ↦
      (∫ t in (0 : ℝ)..1, f t * hybridOrthonormal q km.1 km.2 t) ^ 2)
      (∫ t in (0 : ℝ)..1, (f t) ^ 2) := by
    refine hpars.congr_fun fun km ↦ congrArg (· ^ 2) ?_
    rw [intervalIntegral_zero_one_eq_setIntegral_Ico, intervalIntegral_zero_one_eq_setIntegral_Ico]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with t ht; rw [ht]
  have hsets : Tendsto (fun r : ℕ ↦ (Finset.univ : Finset (Fin q)) ×ˢ Finset.range r)
      atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup (fun km : Fin q × ℕ ↦ km.2) + 1, fun r hr ⟨k, m⟩ hkm ↦ ?_⟩
    rw [Finset.mem_product]
    exact ⟨Finset.mem_univ k, Finset.mem_range.mpr
      (Nat.lt_of_le_of_lt (Finset.le_sup hkm) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr))⟩
  have htend_sum : Tendsto (fun r : ℕ ↦ ∑ k : Fin q, ∑ m : Fin r,
      (∫ t in (0 : ℝ)..1, f t * hybridOrthonormal q k m t) ^ 2)
      atTop (nhds (∫ t in (0 : ℝ)..1, (f t) ^ 2)) := by
    refine (tendsto_sum_finset_of_hasSum hpars' hsets).congr fun r ↦ ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (Fin.sum_univ_eq_sum_range (fun m : ℕ ↦
      (∫ t in (0 : ℝ)..1, f t * hybridOrthonormal q k m t) ^ 2) r).symm
  have hproj_norm : ∀ r : ℕ, ∫ t in (0 : ℝ)..1, (hybridProj q r f t) ^ 2 =
      ∑ k : Fin q, ∑ m : Fin r, (∫ t in (0 : ℝ)..1, f t * hybridOrthonormal q k m t) ^ 2 := by
    intro r
    rw [integral_sq_Ico_eq_norm_toLp_sq (memLp_hybridProj q r f)]
    change ‖hybridProjLp q r f‖ ^ 2 = _
    rw [← hybridProjLp_eq_starProjection q r hf,
      (orthonormal_hybridOrthonormalLp_fin q r).norm_starProjection_sq_eq_sum
        (U := hybridSpan q r) rfl (hf.toLp f),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [real_inner_comm, inner_hybridOrthonormalLp_eq, Real.norm_eq_abs, sq_abs,
      intervalIntegral_zero_one_eq_setIntegral_Ico, intervalIntegral_zero_one_eq_setIntegral_Ico]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with t ht; rw [ht]
  have hsub_eq : (fun r ↦ ∫ t in (0 : ℝ)..1, (f t - hybridProj q r f t) ^ 2) =
      fun r ↦ (∫ t in (0 : ℝ)..1, (f t) ^ 2) -
        ∑ k : Fin q, ∑ m : Fin r, (∫ t in (0 : ℝ)..1, f t * hybridOrthonormal q k m t) ^ 2 := by
    ext r
    linarith [integral_sub_hybridProj_sq_add_integral_hybridProj_sq_eq q r hf, hproj_norm r]
  rw [hsub_eq]
  have hlim := (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..1, (f t) ^ 2)).sub htend_sum
  rwa [sub_self] at hlim

end HybridProjection

-- ## Two-variable hybrid $L^2$ projection

section HybridProjectionTwo

/-- The hybrid Galerkin coefficient matrix `G ∈ ℝ^{(qr) × (qr)}` of a two-variable function `g`. -/
@[expose]
def hybridGalerkinMatrix (q r : ℕ) (g : ℝ → ℝ → ℝ) :
    Matrix (Fin (q * r)) (Fin (q * r)) ℝ :=
  Matrix.of fun i j ↦
    let km := finProdFinEquiv.symm i
    let ln := finProdFinEquiv.symm j
    ((q : ℝ) * (2 * (km.2 : ℝ) + 1)) * ((q : ℝ) * (2 * (ln.2 : ℝ) + 1)) *
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        g t s * hybridVec q r t i * hybridVec q r s j

/-- Definitional entry formula for `PaperLib.HybridLegendre.hybridGalerkinMatrix`. -/
@[grind =]
lemma hybridGalerkinMatrix_apply (q r : ℕ) (g : ℝ → ℝ → ℝ) (i j : Fin (q * r)) :
    hybridGalerkinMatrix q r g i j =
      ((q : ℝ) * (2 * ((finProdFinEquiv.symm i).2 : ℝ) + 1)) *
        ((q : ℝ) * (2 * ((finProdFinEquiv.symm j).2 : ℝ) + 1)) *
        ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
          g t s * hybridVec q r t i * hybridVec q r s j := rfl

/-- Block-indexed entry formula for `PaperLib.HybridLegendre.hybridGalerkinMatrix`. -/
@[simp]
theorem hybridGalerkinMatrix_finProdFinEquiv (q r : ℕ) (g : ℝ → ℝ → ℝ)
    (k l : Fin q) (m n : Fin r) :
    hybridGalerkinMatrix q r g (finProdFinEquiv (k, m)) (finProdFinEquiv (l, n)) =
      ((q : ℝ) * (2 * (m : ℝ) + 1)) * ((q : ℝ) * (2 * (n : ℝ) + 1)) *
        ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
          g t s * hybridFun q k m t * hybridFun q l n s := by
  simp [hybridGalerkinMatrix_apply]

/-- The two-variable order-`(q, r)` hybrid $L^2$ projection `Π_{q, r}^{(2)} g`:
`(Π_{q, r}^{(2)} g)(t, s) = B(t) ⬝ᵥ (G *ᵥ B(s))`. -/
@[expose]
def hybridProjTwo (q r : ℕ) (g : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  dotProduct (hybridVec q r t) (hybridGalerkinMatrix q r g *ᵥ hybridVec q r s)

/-- Definitional unfolding of `PaperLib.HybridLegendre.hybridProjTwo`. -/
lemma hybridProjTwo_def (q r : ℕ) (g : ℝ → ℝ → ℝ) :
    hybridProjTwo q r g =
      fun t s ↦ dotProduct (hybridVec q r t) (hybridGalerkinMatrix q r g *ᵥ hybridVec q r s) := rfl

/-- Pointwise evaluation formula for `PaperLib.HybridLegendre.hybridProjTwo`. -/
@[grind =]
lemma hybridProjTwo_apply (q r : ℕ) (g : ℝ → ℝ → ℝ) (t s : ℝ) :
    hybridProjTwo q r g t s =
      dotProduct (hybridVec q r t) (hybridGalerkinMatrix q r g *ᵥ hybridVec q r s) := rfl

/-- Double-sum expansion of `hybridProjTwo q r g t s`. -/
theorem hybridProjTwo_eq_sum (q r : ℕ) (g : ℝ → ℝ → ℝ) (t s : ℝ) :
    hybridProjTwo q r g t s =
      ∑ i : Fin (q * r), ∑ j : Fin (q * r),
        hybridGalerkinMatrix q r g i j * hybridVec q r t i * hybridVec q r s j := by
  rw [hybridProjTwo_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- At `q = 0`, `hybridProjTwo 0 r g` vanishes everywhere. -/
@[simp]
theorem hybridProjTwo_zero_left (r : ℕ) (g : ℝ → ℝ → ℝ) (t s : ℝ) :
    hybridProjTwo 0 r g t s = 0 := by
  simp [hybridProjTwo_eq_sum]

/-- At `r = 0`, `hybridProjTwo q 0 g` vanishes everywhere. -/
@[simp]
theorem hybridProjTwo_zero_right (q : ℕ) (g : ℝ → ℝ → ℝ) (t s : ℝ) :
    hybridProjTwo q 0 g t s = 0 := by
  simp [hybridProjTwo_eq_sum]

/-- Joint measurability of `Function.uncurry (hybridProjTwo q r g)`. -/
@[fun_prop]
theorem measurable_hybridProjTwo (q r : ℕ) (g : ℝ → ℝ → ℝ) :
    Measurable (Function.uncurry (hybridProjTwo q r g)) := by
  simp_rw [Function.uncurry_def, hybridProjTwo_eq_sum]
  exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    (measurable_const.mul ((measurable_hybridVec_coord q r i).comp measurable_fst)).mul
      ((measurable_hybridVec_coord q r j).comp measurable_snd)

/-- Product-space `L²([0, 1)²)` membership of `Function.uncurry (hybridProjTwo q r g)`. -/
theorem memLp_hybridProjTwo (q r : ℕ) (g : ℝ → ℝ → ℝ) :
    MemLp (Function.uncurry (hybridProjTwo q r g)) 2
      (volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)) := by
  have : Fact (volume (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) < ⊤) := by
    constructor; rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  let M : ℝ := ∑ i : Fin (q * r), ∑ j : Fin (q * r), |hybridGalerkinMatrix q r g i j|
  refine MemLp.of_bound (measurable_hybridProjTwo q r g).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, Function.uncurry_apply_pair, hybridProjTwo_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_mul]
  have hi : |hybridVec q r p.1 i| ≤ 1 := by
    rw [hybridVec_apply]; exact abs_hybridFun_le_one q _ _ p.1
  have hj : |hybridVec q r p.2 j| ≤ 1 := by
    rw [hybridVec_apply]; exact abs_hybridFun_le_one q _ _ p.2
  calc
    |hybridGalerkinMatrix q r g i j| * |hybridVec q r p.1 i| * |hybridVec q r p.2 j|
      ≤ |hybridGalerkinMatrix q r g i j| * 1 * 1 := by gcongr
    _ = |hybridGalerkinMatrix q r g i j| := by ring

/-- Product-space `L²([0, 1)²)` membership of tensor products of `hybridOrthonormal`. -/
theorem memLp_hybridOrthonormalTwo (q : ℕ) (ij : (Fin q × ℕ) × (Fin q × ℕ)) :
    MemLp (fun p : ℝ × ℝ ↦ hybridOrthonormal q ij.1.1 ij.1.2 p.1 *
        hybridOrthonormal q ij.2.1 ij.2.2 p.2) 2
      (volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)) := by
  rw [← prod_restrict_Ico]
  exact MemLp.mul_prod (memLp_hybridOrthonormal q ij.1.1 ij.1.2)
    (memLp_hybridOrthonormal q ij.2.1 ij.2.2)

/-- The `(km, ln)`-th product normalized hybrid basis vector in `L²([0, 1)²)`. -/
def hybridOrthonormalTwoLp (q : ℕ) (ij : (Fin q × ℕ) × (Fin q × ℕ)) :
    Lp ℝ 2 (volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)) :=
  (memLp_hybridOrthonormalTwo q ij).toLp _

/-- Almost-everywhere representative of `PaperLib.HybridLegendre.hybridOrthonormalTwoLp`. -/
theorem coeFn_hybridOrthonormalTwoLp (q : ℕ) (ij : (Fin q × ℕ) × (Fin q × ℕ)) :
    (hybridOrthonormalTwoLp q ij : ℝ × ℝ → ℝ) =ᵐ[volume.restrict (Set.Ico 0 1 ×ˢ Set.Ico 0 1)]
      fun p ↦ hybridOrthonormal q ij.1.1 ij.1.2 p.1 * hybridOrthonormal q ij.2.1 ij.2.2 p.2 :=
  MemLp.coeFn_toLp _

/-- Inner product with `hybridOrthonormalTwoLp q ij` in `L²([0, 1)²)`. -/
theorem inner_hybridOrthonormalTwoLp_eq (q : ℕ) {g : ℝ → ℝ → ℝ}
    (hg : MemLp (Function.uncurry g) 2 (volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)))
    (ij : (Fin q × ℕ) × (Fin q × ℕ)) :
    @inner ℝ _ _ (hg.toLp (Function.uncurry g)) (hybridOrthonormalTwoLp q ij) =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        g t s * hybridOrthonormal q ij.1.1 ij.1.2 t * hybridOrthonormal q ij.2.1 ij.2.2 s := by
  have hmem_prod : MemLp (fun p : ℝ × ℝ ↦
      hybridOrthonormal q ij.1.1 ij.1.2 p.1 * hybridOrthonormal q ij.2.1 ij.2.2 p.2) 2
      ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1))) :=
    MemLp.mul_prod (memLp_hybridOrthonormal q ij.1.1 ij.1.2)
      (memLp_hybridOrthonormal q ij.2.1 ij.2.2)
  have hint : Integrable (fun p : ℝ × ℝ ↦ g p.1 p.2 *
      (hybridOrthonormal q ij.1.1 ij.1.2 p.1 * hybridOrthonormal q ij.2.1 ij.2.2 p.2))
      ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1))) :=
    (hg.mono_measure (le_of_eq prod_restrict_Ico)).integrable_mul hmem_prod
  rw [L2.inner_def]
  have h1 : ∫ p : ℝ × ℝ,
        @inner ℝ _ _ ((hg.toLp (Function.uncurry g)) p) ((hybridOrthonormalTwoLp q ij) p)
          ∂volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) =
      ∫ p : ℝ × ℝ, g p.1 p.2 *
        (hybridOrthonormal q ij.1.1 ij.1.2 p.1 * hybridOrthonormal q ij.2.1 ij.2.2 p.2)
          ∂((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1))) := by
    rw [prod_restrict_Ico]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, coeFn_hybridOrthonormalTwoLp q ij] with p hp1 hp2
    rw [hp1, hp2, RCLike.inner_apply, conj_trivial, Function.uncurry_apply_pair, mul_comm]
  rw [h1, integral_prod _ hint, ← intervalIntegral_zero_one_eq_setIntegral_Ico]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← intervalIntegral_zero_one_eq_setIntegral_Ico]
  exact intervalIntegral.integral_congr fun s _ ↦ by ring

/-- Orthonormality of `hybridOrthonormalTwoLp q` in `L²([0, 1)²)`. -/
theorem orthonormal_hybridOrthonormalTwoLp (q : ℕ) :
    Orthonormal ℝ (hybridOrthonormalTwoLp q) := by
  rw [orthonormal_iff_ite]
  intro ij kl
  rw [L2.inner_def]
  have hcoe1 := coeFn_hybridOrthonormalTwoLp q ij
  have hcoe2 := coeFn_hybridOrthonormalTwoLp q kl
  have hint : ∫ p : ℝ × ℝ, @inner ℝ _ _ ((hybridOrthonormalTwoLp q ij) p)
        ((hybridOrthonormalTwoLp q kl) p)
        ∂(volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)) =
      ∫ p : ℝ × ℝ,
        (hybridOrthonormal q ij.1.1 ij.1.2 p.1 * hybridOrthonormal q kl.1.1 kl.1.2 p.1) *
        (hybridOrthonormal q ij.2.1 ij.2.2 p.2 * hybridOrthonormal q kl.2.1 kl.2.2 p.2)
        ∂((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1))) := by
    rw [prod_restrict_Ico]
    refine integral_congr_ae ?_
    filter_upwards [hcoe1, hcoe2] with p hp1 hp2
    rw [hp1, hp2, RCLike.inner_apply, conj_trivial]; ring
  rw [hint,
    integral_prod_mul (fun x ↦ hybridOrthonormal q ij.1.1 ij.1.2 x *
        hybridOrthonormal q kl.1.1 kl.1.2 x)
      (fun y ↦ hybridOrthonormal q ij.2.1 ij.2.2 y * hybridOrthonormal q kl.2.1 kl.2.2 y),
    ← intervalIntegral_zero_one_eq_setIntegral_Ico,
    ← intervalIntegral_zero_one_eq_setIntegral_Ico,
    integral_hybridOrthonormal_mul ij.1.1.isLt kl.1.1.isLt ij.1.2 kl.1.2,
    integral_hybridOrthonormal_mul ij.2.1.isLt kl.2.1.isLt ij.2.2 kl.2.2]
  by_cases h1 : ij.1 = kl.1 <;> by_cases h2 : ij.2 = kl.2
  · have hij : ij = kl := Prod.ext h1 h2
    rw [hij]
    simp
  · have hij : ij ≠ kl := fun h ↦ h2 (congrArg Prod.snd h)
    have hne : ¬((ij.2.1 : ℕ) = kl.2.1 ∧ ij.2.2 = kl.2.2) := fun ⟨ha, hb⟩ ↦
      h2 (Prod.ext (Fin.ext ha) hb)
    rw [ite_eq_right hij, ite_eq_right hne, mul_zero]
  · have hij : ij ≠ kl := fun h ↦ h1 (congrArg Prod.fst h)
    have hne : ¬((ij.1.1 : ℕ) = kl.1.1 ∧ ij.1.2 = kl.1.2) := fun ⟨ha, hb⟩ ↦
      h1 (Prod.ext (Fin.ext ha) hb)
    rw [ite_eq_right hij, ite_eq_right hne, zero_mul]
  · have hij : ij ≠ kl := fun h ↦ h1 (congrArg Prod.fst h)
    have hne : ¬((ij.1.1 : ℕ) = kl.1.1 ∧ ij.1.2 = kl.1.2) := fun ⟨ha, hb⟩ ↦
      h1 (Prod.ext (Fin.ext ha) hb)
    rw [ite_eq_right hij, ite_eq_right hne, zero_mul]

private lemma orthonormal_hybridOrthonormalTwoLp_fin (q r : ℕ) :
    Orthonormal ℝ (fun ij : (Fin q × Fin r) × (Fin q × Fin r) ↦
      hybridOrthonormalTwoLp q ((ij.1.1, ij.1.2), (ij.2.1, ij.2.2))) :=
  (orthonormal_hybridOrthonormalTwoLp q).comp
    (fun ij : (Fin q × Fin r) × (Fin q × Fin r) ↦ ((ij.1.1, (ij.1.2 : ℕ)), (ij.2.1, (ij.2.2 : ℕ))))
    fun ⟨⟨k₁, m₁⟩, ⟨l₁, n₁⟩⟩ ⟨⟨k₂, m₂⟩, ⟨l₂, n₂⟩⟩ h ↦ by
      simp only [Prod.mk.injEq, Fin.val_inj] at h; ext <;> simp [h]

private lemma orthogonal_eq_bot_of_measure_eq {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} (hμν : μ = ν) {ι : Type*} {b : ι → Lp ℝ 2 μ} {b' : ι → Lp ℝ 2 ν}
    (hb : (Submodule.span ℝ (Set.range b))ᗮ = ⊥)
    (hcoe : ∀ i, (b i : α → ℝ) =ᵐ[μ] (b' i : α → ℝ)) :
    (Submodule.span ℝ (Set.range b'))ᗮ = ⊥ := by
  subst hμν
  have heq : b = b' := funext fun i ↦ Lp.ext (hcoe i)
  rwa [← heq]

/-- Trivial orthogonal complement of `span (range (hybridOrthonormalTwoLp q))` for `0 < q`. -/
theorem orthogonal_span_range_hybridOrthonormalTwoLp_eq_bot (q : ℕ) (hq : 0 < q) :
    (Submodule.span ℝ (Set.range (hybridOrthonormalTwoLp q)))ᗮ = ⊥ := by
  let b1 := hybridHilbertBasis q hq
  have horth : (Submodule.span ℝ (Set.range fun ij : (Fin q × ℕ) × (Fin q × ℕ) ↦
      MeasureTheory.Lp.prodMul (b1 ij.1) (b1 ij.2)))ᗮ = ⊥ :=
    HilbertBasis.orthogonal_span_range_prodMul_eq_bot b1 b1
  refine orthogonal_eq_bot_of_measure_eq (μ := (volume.restrict (Set.Ico (0 : ℝ) 1)).prod
      (volume.restrict (Set.Ico (0 : ℝ) 1)))
    (ν := volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)) prod_restrict_Ico horth ?_
  intro ij
  have hprod := MeasureTheory.Lp.coeFn_prodMul (b1 ij.1) (b1 ij.2)
  have hf : (fun p : ℝ × ℝ ↦ (b1 ij.1 : ℝ → ℝ) p.1) =ᵐ[(volume.restrict (Set.Ico (0 : ℝ) 1)).prod
      (volume.restrict (Set.Ico (0 : ℝ) 1))]
      fun p : ℝ × ℝ ↦ hybridOrthonormal q ij.1.1 ij.1.2 p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.Ico (0 : ℝ) 1))
      (ν := volume.restrict (Set.Ico (0 : ℝ) 1))).ae (coeFn_hybridHilbertBasis q hq ij.1)
  have hs : (fun p : ℝ × ℝ ↦ (b1 ij.2 : ℝ → ℝ) p.2) =ᵐ[(volume.restrict (Set.Ico (0 : ℝ) 1)).prod
      (volume.restrict (Set.Ico (0 : ℝ) 1))]
      fun p : ℝ × ℝ ↦ hybridOrthonormal q ij.2.1 ij.2.2 p.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Set.Ico (0 : ℝ) 1))
      (ν := volume.restrict (Set.Ico (0 : ℝ) 1))).ae (coeFn_hybridHilbertBasis q hq ij.2)
  have htwo := coeFn_hybridOrthonormalTwoLp q ij
  have htwo' : (hybridOrthonormalTwoLp q ij : ℝ × ℝ → ℝ)
      =ᵐ[(volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1))]
      fun p ↦ hybridOrthonormal q ij.1.1 ij.1.2 p.1 * hybridOrthonormal q ij.2.1 ij.2.2 p.2 := by
    rwa [prod_restrict_Ico]
  filter_upwards [hprod, hf, hs, htwo'] with p hp1 hp2 hp3 hp4
  rw [hp1, hp2, hp3, hp4]

/-- Complete orthonormal Hilbert basis of `L²([0, 1)²)` formed by the tensor products of
`hybridOrthonormal`. -/
def hybridHilbertBasisTwo (q : ℕ) (hq : 0 < q) :
    HilbertBasis ((Fin q × ℕ) × (Fin q × ℕ)) ℝ
      (Lp ℝ 2 (volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_hybridOrthonormalTwoLp q)
    (orthogonal_span_range_hybridOrthonormalTwoLp_eq_bot q hq)

/-- The finite-dimensional two-variable hybrid approximation subspace `V_{q, r}^{(2)}`
inside `L²([0, 1)²)`. -/
@[expose]
def hybridSpanTwo (q r : ℕ) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1))) :=
  Submodule.span ℝ (Set.range fun ij : (Fin q × Fin r) × (Fin q × Fin r) ↦
    hybridOrthonormalTwoLp q ((ij.1.1, ij.1.2), (ij.2.1, ij.2.2)))

/-- Finite dimensionality of `PaperLib.HybridLegendre.hybridSpanTwo q r`. -/
instance finiteDimensional_hybridSpanTwo (q r : ℕ) : FiniteDimensional ℝ (hybridSpanTwo q r) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- The `L²([0, 1)²)` element represented by `Function.uncurry (hybridProjTwo q r g)`. -/
def hybridProjTwoLp (q r : ℕ) (g : ℝ → ℝ → ℝ) :
    Lp ℝ 2 (volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)) :=
  (memLp_hybridProjTwo q r g).toLp (Function.uncurry (hybridProjTwo q r g))

/-- Almost-everywhere representative of `PaperLib.HybridLegendre.hybridProjTwoLp`. -/
theorem coeFn_hybridProjTwoLp (q r : ℕ) (g : ℝ → ℝ → ℝ) :
    (hybridProjTwoLp q r g : ℝ × ℝ → ℝ) =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)]
      Function.uncurry (hybridProjTwo q r g) :=
  MemLp.coeFn_toLp _

/-- Orthonormal double-sum expansion of `hybridProjTwo q r g` when `g` is square-integrable on
`[0, 1)²`. -/
theorem hybridProjTwo_eq_sum_orthonormal (q r : ℕ) {g : ℝ → ℝ → ℝ}
    (hg : MemLp (Function.uncurry g) 2 (volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)))
    (t s : ℝ) :
    hybridProjTwo q r g t s =
      ∑ km : Fin q × Fin r, ∑ ln : Fin q × Fin r,
        @inner ℝ _ _ (hg.toLp (Function.uncurry g))
          (hybridOrthonormalTwoLp q ((km.1, km.2), (ln.1, ln.2))) *
        (hybridOrthonormal q km.1 km.2 t * hybridOrthonormal q ln.1 ln.2 s) := by
  rw [hybridProjTwo_eq_sum, ← Equiv.sum_comp finProdFinEquiv]
  refine Finset.sum_congr rfl fun km _ ↦ ?_
  rw [← Equiv.sum_comp finProdFinEquiv]
  refine Finset.sum_congr rfl fun ln _ ↦ ?_
  rw [hybridGalerkinMatrix_finProdFinEquiv, hybridVec_finProdFinEquiv, hybridVec_finProdFinEquiv,
    inner_hybridOrthonormalTwoLp_eq q hg]
  have h1 : (fun t' ↦ ∫ s' in (0 : ℝ)..1,
      g t' s' * hybridOrthonormal q km.1 km.2 t' * hybridOrthonormal q ln.1 ln.2 s') =
      fun t' ↦ Real.sqrt ((q : ℝ) * (2 * (km.2 : ℝ) + 1)) *
        Real.sqrt ((q : ℝ) * (2 * (ln.2 : ℝ) + 1)) *
        ∫ s' in (0 : ℝ)..1, g t' s' * hybridFun q km.1 km.2 t' * hybridFun q ln.1 ln.2 s' := by
    ext t'; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s' _ ↦ by simp only [hybridOrthonormal_apply]; ring
  rw [h1, intervalIntegral.integral_const_mul, hybridOrthonormal_apply, hybridOrthonormal_apply]
  have hsq1 : Real.sqrt ((q : ℝ) * (2 * (km.2 : ℝ) + 1)) *
      Real.sqrt ((q : ℝ) * (2 * (km.2 : ℝ) + 1)) = (q : ℝ) * (2 * (km.2 : ℝ) + 1) :=
    Real.mul_self_sqrt (by positivity)
  have hsq2 : Real.sqrt ((q : ℝ) * (2 * (ln.2 : ℝ) + 1)) *
      Real.sqrt ((q : ℝ) * (2 * (ln.2 : ℝ) + 1)) = (q : ℝ) * (2 * (ln.2 : ℝ) + 1) :=
    Real.mul_self_sqrt (by positivity)
  calc
    ((q : ℝ) * (2 * (km.2 : ℝ) + 1)) * ((q : ℝ) * (2 * (ln.2 : ℝ) + 1)) *
        (∫ t' in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1,
          g t' s' * hybridFun q km.1 km.2 t' * hybridFun q ln.1 ln.2 s') *
        hybridFun q km.1 km.2 t * hybridFun q ln.1 ln.2 s
      = (Real.sqrt ((q : ℝ) * (2 * (km.2 : ℝ) + 1)) *
            Real.sqrt ((q : ℝ) * (2 * (km.2 : ℝ) + 1))) *
          (Real.sqrt ((q : ℝ) * (2 * (ln.2 : ℝ) + 1)) *
            Real.sqrt ((q : ℝ) * (2 * (ln.2 : ℝ) + 1))) *
          (∫ t' in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1,
            g t' s' * hybridFun q km.1 km.2 t' * hybridFun q ln.1 ln.2 s') *
          hybridFun q km.1 km.2 t * hybridFun q ln.1 ln.2 s := by rw [hsq1, hsq2]
    _ = (Real.sqrt ((q : ℝ) * (2 * (km.2 : ℝ) + 1)) *
            Real.sqrt ((q : ℝ) * (2 * (ln.2 : ℝ) + 1)) *
          ∫ t' in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1,
            g t' s' * hybridFun q km.1 km.2 t' * hybridFun q ln.1 ln.2 s') *
          (Real.sqrt ((q : ℝ) * (2 * (km.2 : ℝ) + 1)) * hybridFun q km.1 km.2 t *
            (Real.sqrt ((q : ℝ) * (2 * (ln.2 : ℝ) + 1)) * hybridFun q ln.1 ln.2 s)) := by ring

/-- On `L²([0, 1)²)`, `(hybridSpanTwo q r).starProjection` equals `hybridProjTwoLp q r`. -/
theorem hybridProjTwoLp_eq_starProjection (q r : ℕ) {g : ℝ → ℝ → ℝ}
    (hg : MemLp (Function.uncurry g) 2 (volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1))) :
    (hybridSpanTwo q r).starProjection (hg.toLp (Function.uncurry g)) = hybridProjTwoLp q r g := by
  rw [(orthonormal_hybridOrthonormalTwoLp_fin q r).starProjection_apply_eq_sum
      (U := hybridSpanTwo q r) rfl (hg.toLp (Function.uncurry g)), Lp.ext_iff]
  have h1 : ∀ ij : (Fin q × Fin r) × (Fin q × Fin r),
      (⇑(@inner ℝ _ _ (hybridOrthonormalTwoLp q ((ij.1.1, ij.1.2), (ij.2.1, ij.2.2)))
          (hg.toLp (Function.uncurry g)) •
        hybridOrthonormalTwoLp q ((ij.1.1, ij.1.2), (ij.2.1, ij.2.2))) : ℝ × ℝ → ℝ)
        =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)]
        fun p ↦ @inner ℝ _ _ (hg.toLp (Function.uncurry g))
            (hybridOrthonormalTwoLp q ((ij.1.1, ij.1.2), (ij.2.1, ij.2.2))) *
          (hybridOrthonormal q ij.1.1 ij.1.2 p.1 * hybridOrthonormal q ij.2.1 ij.2.2 p.2) := by
    intro ij
    filter_upwards [Lp.coeFn_smul
        (@inner ℝ _ _ (hybridOrthonormalTwoLp q ((ij.1.1, ij.1.2), (ij.2.1, ij.2.2)))
          (hg.toLp (Function.uncurry g)))
        (hybridOrthonormalTwoLp q ((ij.1.1, ij.1.2), (ij.2.1, ij.2.2))),
      coeFn_hybridOrthonormalTwoLp q ((ij.1.1, ij.1.2), (ij.2.1, ij.2.2))] with p hsmul hcoe
    rw [hsmul, Pi.smul_apply, smul_eq_mul, real_inner_comm, hcoe]
  have hsum := coeFn_finset_sum' (Finset.univ : Finset ((Fin q × Fin r) × (Fin q × Fin r)))
    (fun ij ↦ @inner ℝ _ _ (hybridOrthonormalTwoLp q ((ij.1.1, ij.1.2), (ij.2.1, ij.2.2)))
        (hg.toLp (Function.uncurry g)) •
      hybridOrthonormalTwoLp q ((ij.1.1, ij.1.2), (ij.2.1, ij.2.2)))
  filter_upwards [hsum, coeFn_hybridProjTwoLp q r g, Filter.eventually_all.mpr h1] with p hs hp hall
  rw [hs, hp, Function.uncurry_apply_pair, Finset.sum_congr rfl fun ij _ ↦ hall ij,
    hybridProjTwo_eq_sum_orthonormal q r hg p.1 p.2, Fintype.sum_prod_type]

/-- **Best $L^2([0, 1)^2)$ approximation**: `hybridProjTwo q r g` minimizes the squared
$L^2([0, 1)^2)$ error among all elements `(t, s) ↦ B(t) ⬝ᵥ (M *ᵥ B(s))` of `V_{q, r}^{(2)}`. -/
theorem integral_sub_hybridProjTwo_sq_le (q r : ℕ) {g : ℝ → ℝ → ℝ}
    (hg : MemLp (Function.uncurry g) 2 (volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)))
    (M : Matrix (Fin (q * r)) (Fin (q * r)) ℝ) :
    ∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1,
        (g p.1 p.2 - hybridProjTwo q r g p.1 p.2) ^ 2 ≤
      ∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1,
        (g p.1 p.2 - dotProduct (hybridVec q r p.1) (M *ᵥ hybridVec q r p.2)) ^ 2 := by
  let w : ℝ × ℝ → ℝ := fun p ↦ dotProduct (hybridVec q r p.1) (M *ᵥ hybridVec q r p.2)
  have hw_eq : w = fun p ↦ ∑ i : Fin (q * r), ∑ j : Fin (q * r),
      M i j * (hybridVec q r p.1 i * hybridVec q r p.2 j) := by
    ext p; dsimp [w]; rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hw_mem : MemLp w 2 (volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)) := by
    rw [hw_eq]
    refine memLp_finset_sum' _ fun i _ ↦ memLp_finset_sum' _ fun j _ ↦ ?_
    refine MemLp.const_mul ?_ _
    rw [← prod_restrict_Ico]
    exact MemLp.mul_prod (memLp_hybridVec_coord q r i) (memLp_hybridVec_coord q r j)
  have hw_span : hw_mem.toLp w ∈ hybridSpanTwo q r := by
    have hsum_mem : ∑ ij : (Fin q × Fin r) × (Fin q × Fin r),
        (M (finProdFinEquiv ij.1) (finProdFinEquiv ij.2) /
          (Real.sqrt ((q : ℝ) * (2 * (ij.1.2 : ℝ) + 1)) *
            Real.sqrt ((q : ℝ) * (2 * (ij.2.2 : ℝ) + 1)))) •
          hybridOrthonormalTwoLp q ((ij.1.1, ij.1.2), (ij.2.1, ij.2.2)) ∈ hybridSpanTwo q r :=
      Submodule.sum_mem _ fun ij _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨ij, rfl⟩)
    convert hsum_mem using 1
    rw [Lp.ext_iff]
    let d := fun ij : (Fin q × Fin r) × (Fin q × Fin r) ↦
      M (finProdFinEquiv ij.1) (finProdFinEquiv ij.2) /
        (Real.sqrt ((q : ℝ) * (2 * (ij.1.2 : ℝ) + 1)) *
          Real.sqrt ((q : ℝ) * (2 * (ij.2.2 : ℝ) + 1)))
    have hsum := coeFn_finset_sum' (Finset.univ : Finset ((Fin q × Fin r) × (Fin q × Fin r)))
      (fun ij ↦ d ij • hybridOrthonormalTwoLp q ((ij.1.1, ij.1.2), (ij.2.1, ij.2.2)))
    have h1 : ∀ ij : (Fin q × Fin r) × (Fin q × Fin r),
        (⇑(d ij • hybridOrthonormalTwoLp q ((ij.1.1, ij.1.2), (ij.2.1, ij.2.2))) : ℝ × ℝ → ℝ)
          =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)]
          fun p ↦ M (finProdFinEquiv ij.1) (finProdFinEquiv ij.2) *
            (hybridFun q ij.1.1 ij.1.2 p.1 * hybridFun q ij.2.1 ij.2.2 p.2) := fun ij ↦ by
      filter_upwards [Lp.coeFn_smul (d ij)
          (hybridOrthonormalTwoLp q ((ij.1.1, ij.1.2), (ij.2.1, ij.2.2))),
        coeFn_hybridOrthonormalTwoLp q ((ij.1.1, ij.1.2), (ij.2.1, ij.2.2))] with p hsmul hcoe
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hcoe, hybridOrthonormal_apply, hybridOrthonormal_apply]
      have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt ij.1.1.isLt)
      have hpos1 : (0 : ℝ) < Real.sqrt ((q : ℝ) * (2 * (ij.1.2 : ℝ) + 1)) :=
        Real.sqrt_pos.mpr (by positivity)
      have hpos2 : (0 : ℝ) < Real.sqrt ((q : ℝ) * (2 * (ij.2.2 : ℝ) + 1)) :=
        Real.sqrt_pos.mpr (by positivity)
      dsimp [d]; field_simp [hpos1.ne', hpos2.ne']
    filter_upwards [hw_mem.coeFn_toLp, hsum, Filter.eventually_all.mpr h1] with p hp hs hall
    rw [hp, hs, Finset.sum_congr rfl fun ij _ ↦ hall ij, hw_eq]
    dsimp only
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp finProdFinEquiv]
    refine Finset.sum_congr rfl fun km _ ↦ ?_
    rw [← Equiv.sum_comp finProdFinEquiv]
    refine Finset.sum_congr rfl fun ln _ ↦ ?_
    rw [hybridVec_finProdFinEquiv, hybridVec_finProdFinEquiv]
  have hmin := norm_sub_starProjection_sq_le (U := hybridSpanTwo q r)
    (hg.toLp (Function.uncurry g)) (hw_mem.toLp w) hw_span
  rw [hybridProjTwoLp_eq_starProjection q r hg] at hmin
  have hsub1 : MemLp (fun p : ℝ × ℝ ↦ g p.1 p.2 - hybridProjTwo q r g p.1 p.2) 2
      (volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)) :=
    hg.sub (memLp_hybridProjTwo q r g)
  have hsub2 : MemLp (fun p : ℝ × ℝ ↦ g p.1 p.2 - w p) 2
      (volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)) := hg.sub hw_mem
  have hnorm_eq' : ∀ (u : ℝ × ℝ → ℝ)
      (hu : MemLp u 2 (volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1))),
      ∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1, (u p) ^ 2 = ‖hu.toLp u‖ ^ 2 :=
    fun u hu ↦ by simpa only [Real.norm_eq_abs, sq_abs] using hu.norm_toLp_sq.symm
  rw [hnorm_eq' _ hsub1, hnorm_eq' _ hsub2]
  have hd1 : hg.toLp (Function.uncurry g) - hybridProjTwoLp q r g =
      hsub1.toLp (fun p ↦ g p.1 p.2 - hybridProjTwo q r g p.1 p.2) :=
    toLp_sub_eq hg (memLp_hybridProjTwo q r g) hsub1
  have hd2 : hg.toLp (Function.uncurry g) - hw_mem.toLp w =
      hsub2.toLp (fun p ↦ g p.1 p.2 - w p) :=
    toLp_sub_eq hg hw_mem hsub2
  rw [hd1, hd2] at hmin
  exact hmin

/-- Separation-of-variables formula:
`hybridProjTwo q r (fun x y ↦ u x * v y) t s = hybridProj q r u t * hybridProj q r v s`. -/
theorem hybridProjTwo_mul_sep (q r : ℕ) (u v : ℝ → ℝ) (t s : ℝ) :
    hybridProjTwo q r (fun x y ↦ u x * v y) t s = hybridProj q r u t * hybridProj q r v s := by
  rw [hybridProjTwo_eq_sum, hybridProj_apply, hybridProj_apply, dotProduct, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hybridGalerkinMatrix_apply, hybridCoeffVec_def, hybridCoeffVec_def]
  have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, u x * v y * hybridVec q r x i * hybridVec q r y j) =
      (u x * hybridVec q r x i) * ∫ y in (0 : ℝ)..1, v y * hybridVec q r y j := fun x ↦ by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  simp_rw [hinner, intervalIntegral.integral_mul_const, hybridCoeff_def]
  simp_rw [hybridVec_apply]
  ring

/-- **Exact bivariate polynomial reproduction**: for `0 < q` and every bivariate polynomial
`g(t, s) = ∑ α < r, ∑ β < r, a α β * t ^ α * s ^ β` of separate degrees `< r`,
`hybridProjTwo q r g t s = g t s` for all `(t, s) ∈ [0, 1) × [0, 1)`. -/
theorem hybridProjTwo_eval_eq {q r : ℕ} (hq : 0 < q) (a : ℕ → ℕ → ℝ)
    {t s : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    hybridProjTwo q r
        (fun x y ↦ ∑ α ∈ Finset.range r, ∑ β ∈ Finset.range r, a α β * x ^ α * y ^ β) t s =
      ∑ α ∈ Finset.range r, ∑ β ∈ Finset.range r, a α β * t ^ α * s ^ β := by
  have hpow_int : ∀ (γ : ℕ) (j : Fin (q * r)),
      IntervalIntegrable (fun z ↦ z ^ γ * hybridVec q r z j) volume 0 1 := by
    intro γ j
    refine intervalIntegrable_of_integrableOn_Ico ?_
    have hmem_z : IntegrableOn (fun z : ℝ ↦ z ^ γ) (Set.Ico (0 : ℝ) 1) :=
      (by fun_prop : Continuous fun z : ℝ ↦ z ^ γ).continuousOn.integrableOn_compact isCompact_Icc
        |>.mono_set Set.Ico_subset_Icc_self
    have hbd : ∀ z, ‖hybridVec q r z j‖ ≤ 1 := fun z ↦ by
      rw [Real.norm_eq_abs, hybridVec_apply]; exact abs_hybridFun_le_one q _ _ z
    exact (hmem_z.bdd_mul (measurable_hybridVec_coord q r j).aestronglyMeasurable
      (Filter.Eventually.of_forall hbd)).congr
      (Filter.Eventually.of_forall fun z ↦ mul_comm _ _)
  have hmat : ∀ i j : Fin (q * r),
      hybridGalerkinMatrix q r
          (fun x y ↦ ∑ α ∈ Finset.range r, ∑ β ∈ Finset.range r, a α β * x ^ α * y ^ β) i j =
        ∑ α ∈ Finset.range r, ∑ β ∈ Finset.range r,
          a α β * hybridGalerkinMatrix q r (fun x y ↦ x ^ α * y ^ β) i j := by
    intro i j
    rw [hybridGalerkinMatrix_apply]
    have hsum_in : ∀ x : ℝ,
        (∫ y in (0 : ℝ)..1, (∑ α ∈ Finset.range r, ∑ β ∈ Finset.range r, a α β * x ^ α * y ^ β) *
            hybridVec q r x i * hybridVec q r y j) =
          ∑ α ∈ Finset.range r, ∑ β ∈ Finset.range r,
            (a α β * (x ^ α * hybridVec q r x i)) *
              ∫ y in (0 : ℝ)..1, y ^ β * hybridVec q r y j := by
      intro x
      have hrew : (fun y ↦ (∑ α ∈ Finset.range r, ∑ β ∈ Finset.range r, a α β * x ^ α * y ^ β) *
            hybridVec q r x i * hybridVec q r y j) =
          fun y ↦ ∑ α ∈ Finset.range r, ∑ β ∈ Finset.range r,
            (a α β * (x ^ α * hybridVec q r x i)) * (y ^ β * hybridVec q r y j) := by
        ext y; rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun β _ ↦ by ring
      have hint_term : ∀ α β : ℕ, IntervalIntegrable
          (fun y ↦ (a α β * (x ^ α * hybridVec q r x i)) * (y ^ β * hybridVec q r y j))
          volume 0 1 := fun α β ↦ (hpow_int β j).const_mul _
      rw [hrew, intervalIntegral.integral_finsetSum (s := Finset.range r)
        (f := fun α y ↦ ∑ β ∈ Finset.range r,
          a α β * (x ^ α * hybridVec q r x i) * (y ^ β * hybridVec q r y j))
        fun α _ ↦ intervalIntegrable_finset_sum_fun (Finset.range r) fun β _ ↦ hint_term α β]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum (s := Finset.range r)
        (f := fun β y ↦ a α β * (x ^ α * hybridVec q r x i) * (y ^ β * hybridVec q r y j))
        fun β _ ↦ hint_term α β]
      exact Finset.sum_congr rfl fun β _ ↦ intervalIntegral.integral_const_mul _ _
    have hint_out : ∀ α β : ℕ, IntervalIntegrable
        (fun x ↦ (a α β * (x ^ α * hybridVec q r x i)) *
          ∫ y in (0 : ℝ)..1, y ^ β * hybridVec q r y j) volume 0 1 := fun α β ↦
      ((hpow_int α i).const_mul _).mul_const _
    have hsum_out :
        ∫ x in (0 : ℝ)..1,
          ∑ α ∈ Finset.range r, (∑ β ∈ Finset.range r,
            (a α β * (x ^ α * hybridVec q r x i)) * ∫ y in (0 : ℝ)..1, y ^ β * hybridVec q r y j) =
          ∑ α ∈ Finset.range r, ∑ β ∈ Finset.range r,
            a α β * (∫ x in (0 : ℝ)..1, x ^ α * hybridVec q r x i) *
              ∫ y in (0 : ℝ)..1, y ^ β * hybridVec q r y j := by
      rw [intervalIntegral.integral_finsetSum (s := Finset.range r)
        (f := fun α x ↦ ∑ β ∈ Finset.range r,
          a α β * (x ^ α * hybridVec q r x i) * ∫ y in (0 : ℝ)..1, y ^ β * hybridVec q r y j)
        fun α _ ↦ intervalIntegrable_finset_sum_fun (Finset.range r) fun β _ ↦ hint_out α β]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum (s := Finset.range r)
        (f := fun β x ↦
          a α β * (x ^ α * hybridVec q r x i) * ∫ y in (0 : ℝ)..1, y ^ β * hybridVec q r y j)
        fun β _ ↦ hint_out α β]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, mul_assoc]
    simp_rw [hsum_in]
    rw [hsum_out, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hybridGalerkinMatrix_apply]
    have hsep_in : ∀ x : ℝ,
        (∫ y in (0 : ℝ)..1, x ^ α * y ^ β * hybridVec q r x i * hybridVec q r y j) =
        (x ^ α * hybridVec q r x i) * ∫ y in (0 : ℝ)..1, y ^ β * hybridVec q r y j := fun x ↦ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring
    simp_rw [hsep_in]
    rw [intervalIntegral.integral_mul_const]
    ring
  rw [hybridProjTwo_eq_sum]
  have h1 : ∀ i j : Fin (q * r),
      hybridGalerkinMatrix q r
          (fun x y ↦ ∑ α ∈ Finset.range r, ∑ β ∈ Finset.range r, a α β * x ^ α * y ^ β) i j *
        hybridVec q r t i * hybridVec q r s j =
      ∑ α ∈ Finset.range r, ∑ β ∈ Finset.range r,
        a α β * hybridGalerkinMatrix q r (fun x y ↦ x ^ α * y ^ β) i j *
          hybridVec q r t i * hybridVec q r s j := by
    intro i j
    rw [hmat i j, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  have hsum_rew :
      (∑ i : Fin (q * r), ∑ j : Fin (q * r),
        hybridGalerkinMatrix q r
            (fun x y ↦ ∑ α ∈ Finset.range r, ∑ β ∈ Finset.range r, a α β * x ^ α * y ^ β) i j *
          hybridVec q r t i * hybridVec q r s j) =
      ∑ i : Fin (q * r), ∑ j : Fin (q * r), ∑ α ∈ Finset.range r, ∑ β ∈ Finset.range r,
        a α β * hybridGalerkinMatrix q r (fun x y ↦ x ^ α * y ^ β) i j *
          hybridVec q r t i * hybridVec q r s j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h1 i j
  rw [hsum_rew, Finset.sum_comm]
  have hswap1 :
      (∑ j : Fin (q * r), ∑ i : Fin (q * r), ∑ α ∈ Finset.range r, ∑ β ∈ Finset.range r,
        a α β * hybridGalerkinMatrix q r (fun x y ↦ x ^ α * y ^ β) i j *
          hybridVec q r t i * hybridVec q r s j) =
      ∑ j : Fin (q * r), ∑ α ∈ Finset.range r, ∑ i : Fin (q * r), ∑ β ∈ Finset.range r,
        a α β * hybridGalerkinMatrix q r (fun x y ↦ x ^ α * y ^ β) i j *
          hybridVec q r t i * hybridVec q r s j :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  rw [hswap1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hswap2 :
      (∑ j : Fin (q * r), ∑ i : Fin (q * r), ∑ β ∈ Finset.range r,
        a α β * hybridGalerkinMatrix q r (fun x y ↦ x ^ α * y ^ β) i j *
          hybridVec q r t i * hybridVec q r s j) =
      ∑ β ∈ Finset.range r, ∑ i : Fin (q * r), ∑ j : Fin (q * r),
        a α β * hybridGalerkinMatrix q r (fun x y ↦ x ^ α * y ^ β) i j *
          hybridVec q r t i * hybridVec q r s j := by
    have hs1 : ∀ j : Fin (q * r),
        (∑ i : Fin (q * r), ∑ β ∈ Finset.range r,
          a α β * hybridGalerkinMatrix q r (fun x y ↦ x ^ α * y ^ β) i j *
            hybridVec q r t i * hybridVec q r s j) =
        ∑ β ∈ Finset.range r, ∑ i : Fin (q * r),
          a α β * hybridGalerkinMatrix q r (fun x y ↦ x ^ α * y ^ β) i j *
            hybridVec q r t i * hybridVec q r s j := fun j ↦ Finset.sum_comm
    have hs2 :
        (∑ j : Fin (q * r), ∑ i : Fin (q * r), ∑ β ∈ Finset.range r,
          a α β * hybridGalerkinMatrix q r (fun x y ↦ x ^ α * y ^ β) i j *
            hybridVec q r t i * hybridVec q r s j) =
        ∑ β ∈ Finset.range r, ∑ j : Fin (q * r), ∑ i : Fin (q * r),
          a α β * hybridGalerkinMatrix q r (fun x y ↦ x ^ α * y ^ β) i j *
            hybridVec q r t i * hybridVec q r s j := by
      rw [Finset.sum_congr rfl fun j _ ↦ hs1 j]
      exact Finset.sum_comm
    rw [hs2]
    exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_comm
  rw [hswap2]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hterm : (∑ i : Fin (q * r), ∑ j : Fin (q * r),
      a α β * hybridGalerkinMatrix q r (fun x y ↦ x ^ α * y ^ β) i j *
        hybridVec q r t i * hybridVec q r s j) =
      a α β * hybridProjTwo q r (fun x y ↦ x ^ α * y ^ β) t s := by
    rw [hybridProjTwo_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hterm, hybridProjTwo_mul_sep]
  have hα_deg : (Polynomial.X ^ α : ℝ[X]).degree < (r : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow]; exact_mod_cast Finset.mem_range.mp hα
  have hβ_deg : (Polynomial.X ^ β : ℝ[X]).degree < (r : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow]; exact_mod_cast Finset.mem_range.mp hβ
  have ht_eq := hybridProj_eval_eq_of_degree_lt hq (Polynomial.X ^ α) hα_deg ht
  have hs_eq := hybridProj_eval_eq_of_degree_lt hq (Polynomial.X ^ β) hβ_deg hs
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at ht_eq hs_eq
  rw [ht_eq, hs_eq]; ring

/-- **$L^2([0, 1)^2)$ convergence of `hybridProjTwo q r g` as `r → ∞`**: for `0 < q` and every
`g` with `Function.uncurry g ∈ L²([0, 1)²)`,
`∫ p in Set.Ico 0 1 ×ˢ Set.Ico 0 1, (g p.1 p.2 - hybridProjTwo q r g p.1 p.2) ^ 2 → 0`
as `r → ∞`. -/
theorem tendsto_integral_sub_hybridProjTwo_sq {q : ℕ} (hq : 0 < q) {g : ℝ → ℝ → ℝ}
    (hg : MemLp (Function.uncurry g) 2
      (volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1))) :
    Tendsto (fun r ↦ ∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1,
        (g p.1 p.2 - hybridProjTwo q r g p.1 p.2) ^ 2)
      atTop (nhds 0) := by
  let b2 := hybridHilbertBasisTwo q hq
  have hb2_coe : ∀ ij, b2 ij = hybridOrthonormalTwoLp q ij := fun ij ↦ by
    dsimp [b2, hybridHilbertBasisTwo]; rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  have hpars := b2.hasSum_norm_sq_inner (hg.toLp (Function.uncurry g))
  have hnorm_g : ‖hg.toLp (Function.uncurry g)‖ ^ 2 =
      ∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1, (g p.1 p.2) ^ 2 := by
    have h := hg.norm_toLp_sq
    simp only [Real.norm_eq_abs, sq_abs] at h
    exact h.trans (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ rfl))
  rw [hnorm_g] at hpars
  let sr : ℕ → Finset ((Fin q × ℕ) × (Fin q × ℕ)) := fun r ↦
    ((Finset.univ : Finset (Fin q)) ×ˢ Finset.range r) ×ˢ
      ((Finset.univ : Finset (Fin q)) ×ˢ Finset.range r)
  have hsets : Tendsto sr atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup (fun ij : (Fin q × ℕ) × (Fin q × ℕ) ↦ max ij.1.2 ij.2.2) + 1,
      fun r hr ij hij ↦ ?_⟩
    have hle : max ij.1.2 ij.2.2 < r :=
      Nat.lt_of_le_of_lt (Finset.le_sup (f := fun ij : (Fin q × ℕ) × (Fin q × ℕ) ↦
        max ij.1.2 ij.2.2) hij) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr)
    simp only [sr, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
    exact ⟨(max_lt_iff.mp hle).1, (max_lt_iff.mp hle).2⟩
  have htend_sum : Tendsto (fun r ↦ ∑ ij ∈ sr r,
      ‖@inner ℝ _ _ (b2 ij) (hg.toLp (Function.uncurry g))‖ ^ 2)
      atTop (nhds (∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1, (g p.1 p.2) ^ 2)) :=
    tendsto_sum_finset_of_hasSum hpars hsets
  have hsub_eq : ∀ r : ℕ,
      ∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1,
          (g p.1 p.2 - hybridProjTwo q r g p.1 p.2) ^ 2 =
        (∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1, (g p.1 p.2) ^ 2) -
          ∑ ij ∈ sr r, ‖@inner ℝ _ _ (b2 ij) (hg.toLp (Function.uncurry g))‖ ^ 2 := by
    intro r
    have hpy := Submodule.norm_sq_eq_add_norm_sq_starProjection
      (hg.toLp (Function.uncurry g)) (hybridSpanTwo q r)
    rw [Submodule.starProjection_orthogonal_val, hybridProjTwoLp_eq_starProjection q r hg] at hpy
    have hsub_mem : MemLp (fun p : ℝ × ℝ ↦ g p.1 p.2 - hybridProjTwo q r g p.1 p.2) 2
        (volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)) :=
      hg.sub (memLp_hybridProjTwo q r g)
    have hd : hg.toLp (Function.uncurry g) - hybridProjTwoLp q r g =
        hsub_mem.toLp (fun p ↦ g p.1 p.2 - hybridProjTwo q r g p.1 p.2) :=
      toLp_sub_eq hg (memLp_hybridProjTwo q r g) hsub_mem
    have hnorm_sub : ‖hg.toLp (Function.uncurry g) - hybridProjTwoLp q r g‖ ^ 2 =
        ∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1,
          (g p.1 p.2 - hybridProjTwo q r g p.1 p.2) ^ 2 := by
      rw [hd]
      have h := hsub_mem.norm_toLp_sq
      simpa only [Real.norm_eq_abs, sq_abs] using h
    have hnorm_proj : ‖hybridProjTwoLp q r g‖ ^ 2 =
        ∑ ij ∈ sr r, ‖@inner ℝ _ _ (b2 ij) (hg.toLp (Function.uncurry g))‖ ^ 2 := by
      rw [← hybridProjTwoLp_eq_starProjection q r hg,
        (orthonormal_hybridOrthonormalTwoLp_fin q r).norm_starProjection_sq_eq_sum
          (U := hybridSpanTwo q r) rfl (hg.toLp (Function.uncurry g)),
        Fintype.sum_prod_type]
      simp_rw [sr, Finset.sum_product, hb2_coe]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Fin.sum_univ_eq_sum_range (fun m : ℕ ↦
        ∑ l : Fin q, ∑ n ∈ Finset.range r,
          ‖@inner ℝ _ _ (hybridOrthonormalTwoLp q ((k, m), (l, n)))
            (hg.toLp (Function.uncurry g))‖ ^ 2) r]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact Fin.sum_univ_eq_sum_range (fun n : ℕ ↦
        ‖@inner ℝ _ _ (hybridOrthonormalTwoLp q ((k, (m : ℕ)), (l, n)))
          (hg.toLp (Function.uncurry g))‖ ^ 2) r
    linarith [hpy, hnorm_g, hnorm_sub, hnorm_proj]
  simp_rw [hsub_eq]
  have hlim := (tendsto_const_nhds
    (x := ∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1, (g p.1 p.2) ^ 2)).sub htend_sum
  rwa [sub_self] at hlim

end HybridProjectionTwo

-- ## Non-vacuity and sharpness witnesses

section Witnesses

-- Concrete non-vacuity witness: at `q = 2, r = 3`, `hybridProj 2 3` reproduces `t ↦ t ^ 2`
-- exactly at `t = 1 / 4`.
example : hybridProj 2 3 (fun s : ℝ ↦ s ^ 2) (1 / 4) = (1 / 4 : ℝ) ^ 2 := by
  have h := hybridProj_eval_eq_of_degree_lt (q := 2) (r := 3) (by norm_num)
    (Polynomial.X ^ 2) (by rw [Polynomial.degree_X_pow]; exact_mod_cast (by norm_num : 2 < 3))
    (by norm_num : (1 / 4 : ℝ) ∈ Set.Ico (0 : ℝ) 1)
  simpa only [Polynomial.eval_pow, Polynomial.eval_X] using h

-- Sharpness witness for `p.degree < r` in `hybridProj_eval_eq_of_degree_lt`: at `q = 1, r = 1`,
-- `p = X` has degree `1 = r`, and `hybridProj 1 1 (fun s ↦ s) (1 / 4) = 1 / 2 ≠ 1 / 4`.
example : hybridProj 1 1 (fun s : ℝ ↦ s) (1 / 4) ≠ (1 / 4 : ℝ) := by
  have hmem : (1 / 4 : ℝ) ∈ subinterval 1 0 := by rw [mem_subinterval_iff]; norm_num
  have hbp : blockPulse 1 0 (1 / 4) = 1 := blockPulse_of_mem zero_lt_one hmem
  have hhf : ∀ t : ℝ, hybridFun 1 0 0 t = blockPulse 1 0 t := fun t ↦ by simp [hybridFun_apply]
  have hc : hybridCoeff 1 (fun s : ℝ ↦ s) 0 0 = 1 / 2 := by
    rw [hybridCoeff_def]
    simp_rw [hhf, blockPulse_eq_indicator zero_lt_one, subinterval_def, Nat.cast_zero, zero_div,
      zero_add, Nat.cast_one, div_one]
    have heq : ∫ t in (0 : ℝ)..1,
        t * (Set.Ico (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t =
        ∫ t in (0 : ℝ)..1, t := by
      rw [intervalIntegral_zero_one_eq_setIntegral_Ico,
        intervalIntegral_zero_one_eq_setIntegral_Ico]
      exact setIntegral_congr_fun measurableSet_Ico fun t ht ↦ by
        rw [Set.indicator_of_mem ht, mul_one]
    have hid : ∫ t in (0 : ℝ)..1, t = (1 : ℝ) / 2 := by
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ (t * t) / 2) x x :=
        fun x _ ↦ by
          simpa [two_mul] using ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (continuous_id.intervalIntegrable 0 1)]
      norm_num
    rw [heq, hid]; norm_num
  have hp : hybridProj 1 1 (fun s : ℝ ↦ s) (1 / 4) = 1 / 2 := by
    rw [hybridProj_eq_sum]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, hhf, hbp, mul_one, hc]
  rw [hp]; norm_num

end Witnesses

end PaperLib.HybridLegendre

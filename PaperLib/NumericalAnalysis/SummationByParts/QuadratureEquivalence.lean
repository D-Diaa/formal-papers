module

public import PaperLib.NumericalAnalysis.Quadrature.Chebyshev.Defs
public import PaperLib.NumericalAnalysis.SummationByParts.GeneralizedSBP
public import PaperLib.NumericalAnalysis.SummationByParts.Operator

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quadrature Equivalence and Skew-Symmetric Construction of FSBP Operators

Product-derivative spaces $(\mathcal{F}\mathcal{F})'$, exact boundary projections
$R_{\mathrm{proj}}$ and boundary-projection bridges for generalized diagonal-norm function-space
summation-by-parts (FSBP) operators, a constructive algebraic skew-symmetric matrix solver, and
the Glaubitz–Nordström–Öffner quadrature equivalence characterizing generalized and closed
diagonal-norm FSBP operators.

## Main declarations

* `NumericalAnalysis.SummationByParts.prodDerivSubspace`: product-derivative subspace
  $(\mathcal{F}\mathcal{F})'$, interval FTC quadrature equivalence
  `isWeightedExactOn_prodDerivSubspace_iff`, and basis-pair reductions.
* `NumericalAnalysis.SummationByParts.IsExactBoundaryProj`,
  `NumericalAnalysis.SummationByParts.IsGenFSBPOperator.isExactBoundaryProj`,
  `NumericalAnalysis.SummationByParts.isGenFSBPOperator_iff_isExactBoundaryProj`,
  `NumericalAnalysis.SummationByParts.isGenFSBPOperator_boundaryRestriction_iff`: boundary
  projection exactness and bridges between `IsGenFSBPOperator` and closed-grid `IsFSBPOperator`.
* `NumericalAnalysis.SummationByParts.skewSymmOfLeftInv`,
  `NumericalAnalysis.SummationByParts.skewSymmMatrix`: constructive skew-symmetric matrix solver
  satisfying $S^T = -S$ and $S F = R$ whenever $F$ has full column rank and
  $F^T R + R^T F = 0$.
* `NumericalAnalysis.SummationByParts.nodalEvalLinearMap`,
  `NumericalAnalysis.SummationByParts.exists_isExactBoundaryProj_of_injective`,
  `NumericalAnalysis.SummationByParts.constructedGenFSBPDiff`,
  `NumericalAnalysis.SummationByParts.exists_genFSBP_iff_isWeightedExactOn_of_proj`,
  `NumericalAnalysis.SummationByParts.exists_genFSBP_iff_isWeightedExactOn`,
  `NumericalAnalysis.SummationByParts.constructedFSBPDiff`,
  `NumericalAnalysis.SummationByParts.exists_closedFSBP_iff_isWeightedExactOn`:
  Glaubitz–Nordström–Öffner characterizations of generalized and closed diagonal-norm FSBP
  operators.
* `NumericalAnalysis.SummationByParts.closedFSBP_affine_unit`,
  `NumericalAnalysis.SummationByParts.openGenFSBP_const_unit`,
  `NumericalAnalysis.SummationByParts.not_injective_nodalEvalLinearMap_affine_midpoint`: concrete
  closed/open FSBP witnesses and sharpness counterexample on `[0, 1]`.
-/

@[expose] public section

namespace NumericalAnalysis.SummationByParts

open Filter MeasureTheory Quadrature Set
open scoped Matrix Topology

/-! ### 1. Product-Derivative Subspace $(\mathcal{F}\mathcal{F})'$ -/

section ProdDerivSubspace

/-- Product-derivative subspace $(\mathcal{F}\mathcal{F})' =
\mathrm{span}\{(fg)' : f, g \in \mathcal{F}\}$. -/
noncomputable def prodDerivSubspace (F : Submodule ℝ (ℝ → ℝ)) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {h : ℝ → ℝ | ∃ f ∈ F, ∃ g ∈ F, h = deriv (fun t ↦ f t * g t)}

/-- Definitional equality unfolding `prodDerivSubspace`. -/
theorem prodDerivSubspace_def (F : Submodule ℝ (ℝ → ℝ)) :
    prodDerivSubspace F =
      Submodule.span ℝ {h : ℝ → ℝ | ∃ f ∈ F, ∃ g ∈ F, h = deriv (fun t ↦ f t * g t)} := rfl

/-- Any product derivative `(fg)'` for `f, g ∈ F` lies in `prodDerivSubspace F`. -/
theorem deriv_mul_mem_prodDerivSubspace {F : Submodule ℝ (ℝ → ℝ)} {f g : ℝ → ℝ}
    (hf : f ∈ F) (hg : g ∈ F) : deriv (fun t ↦ f t * g t) ∈ prodDerivSubspace F :=
  Submodule.subset_span ⟨f, hf, g, hg, rfl⟩

/-- Monotonicity of `prodDerivSubspace` with respect to subspace inclusion. -/
theorem prodDerivSubspace_mono {F₁ F₂ : Submodule ℝ (ℝ → ℝ)} (hF : F₁ ≤ F₂) :
    prodDerivSubspace F₁ ≤ prodDerivSubspace F₂ := by
  refine Submodule.span_mono ?_
  rintro h ⟨f, hf, g, hg, rfl⟩
  exact ⟨f, hF hf, g, hF hg, rfl⟩

private lemma prodDeriv_hasDerivAt_and_eq {f g : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    HasDerivAt (fun s ↦ f s * g s) (deriv f t * g t + f t * deriv g t) t ∧
      deriv (fun s ↦ f s * g s) t = deriv f t * g t + f t * deriv g t := by
  have hd := hf.hasDerivAt.fun_mul hg.hasDerivAt
  exact ⟨hd, hd.deriv⟩

private lemma continuousOn_deriv_mul_of_c1 {a b : ℝ} {f g : ℝ → ℝ}
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hg_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ g t)
    (hf_cont : ContinuousOn (deriv f) (Set.Icc a b))
    (hg_cont : ContinuousOn (deriv g) (Set.Icc a b)) :
    ContinuousOn (deriv (fun t ↦ f t * g t)) (Set.Icc a b) := by
  have hf_c : ContinuousOn f (Set.Icc a b) :=
    fun t ht ↦ (hf_diff t ht).continuousAt.continuousWithinAt
  have hg_c : ContinuousOn g (Set.Icc a b) :=
    fun t ht ↦ (hg_diff t ht).continuousAt.continuousWithinAt
  exact ((hf_cont.mul hg_c).add (hf_c.mul hg_cont)).congr fun t ht ↦
    (prodDeriv_hasDerivAt_and_eq (hf_diff t ht) (hg_diff t ht)).2

private lemma integral_deriv_mul_eq {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hg_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ g t)
    (hf_cont : ContinuousOn (deriv f) (Set.Icc a b))
    (hg_cont : ContinuousOn (deriv g) (Set.Icc a b)) :
    ∫ t in a..b, deriv (fun s ↦ f s * g s) t = f b * g b - f a * g a := by
  have hc : ContinuousOn (deriv (fun s ↦ f s * g s)) (Set.Icc a b) :=
    continuousOn_deriv_mul_of_c1 hf_diff hg_diff hf_cont hg_cont
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s ↦ f s * g s) (deriv (fun s ↦ f s * g s) t) t :=
    fun t ht ↦ by
      rw [Set.uIcc_of_le hab] at ht
      have h := prodDeriv_hasDerivAt_and_eq (hf_diff t ht) (hg_diff t ht)
      rw [h.2]; exact h.1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hab)

/-- Under global differentiability of spanning generators `b`, `prodDerivSubspace (span (range b))`
is generated by pairwise product derivatives `(b i * b j)'`. -/
theorem prodDerivSubspace_span_eq {K : ℕ} {b : Fin K → ℝ → ℝ}
    (hb : ∀ i : Fin K, Differentiable ℝ (b i)) :
    prodDerivSubspace (Submodule.span ℝ (Set.range b)) =
      Submodule.span ℝ {h : ℝ → ℝ | ∃ i j : Fin K, h = deriv (fun t ↦ b i t * b j t)} := by
  refine le_antisymm ?_ (Submodule.span_mono ?_)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, hf, g, hg, rfl⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hg
    have hdiff_c : ∀ t, DifferentiableAt ℝ (∑ i : Fin K, c i • b i) t := fun t ↦
      DifferentiableAt.sum fun i _ ↦ (hb i t).const_smul (c i)
    have hdiff_d : ∀ t, DifferentiableAt ℝ (∑ j : Fin K, d j • b j) t := fun t ↦
      DifferentiableAt.sum fun j _ ↦ (hb j t).const_smul (d j)
    have heq : deriv (fun t ↦ (∑ i : Fin K, c i • b i) t * (∑ j : Fin K, d j • b j) t) =
        ∑ i : Fin K, ∑ j : Fin K, (c i * d j) • deriv (fun t ↦ b i t * b j t) := by
      ext t
      rw [(prodDeriv_hasDerivAt_and_eq (hdiff_c t) (hdiff_d t)).2]
      have hd_c : deriv (∑ i : Fin K, c i • b i) t = ∑ i : Fin K, c i * deriv (b i) t := by
        rw [deriv_sum fun i _ ↦ (hb i t).const_smul (c i)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change deriv (fun s ↦ c i * b i s) t = c i * deriv (b i) t
        exact deriv_const_mul (c i) (hb i t)
      have hd_d : deriv (∑ j : Fin K, d j • b j) t = ∑ j : Fin K, d j * deriv (b j) t := by
        rw [deriv_sum fun j _ ↦ (hb j t).const_smul (d j)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change deriv (fun s ↦ d j * b j s) t = d j * deriv (b j) t
        exact deriv_const_mul (d j) (hb j t)
      have hmul12 : (∑ i : Fin K, c i * deriv (b i) t) * (∑ j : Fin K, d j * b j t) +
          (∑ i : Fin K, c i * b i t) * (∑ j : Fin K, d j * deriv (b j) t) =
          ∑ i : Fin K, ∑ j : Fin K, (c i * d j) *
            (deriv (b i) t * b j t + b i t * deriv (b j) t) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun j i ↦ c i * deriv (b i) t * (d j * b j t)),
          Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun j i ↦ c i * b i t * (d j * deriv (b j) t)), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hd_c, hd_d]
      rw [hmul12]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(prodDeriv_hasDerivAt_and_eq (hb i t) (hb j t)).2]
    rw [heq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, j, rfl⟩)
  · rintro _ ⟨i, j, rfl⟩
    exact ⟨b i, Submodule.subset_span (Set.mem_range_self i),
      b j, Submodule.subset_span (Set.mem_range_self j), rfl⟩

/-- Interval-quadrature characterization of `IsWeightedExactOn a b 1 (prodDerivSubspace F) x w`
for $C^1([a, b])$ spaces `F`. -/
theorem isWeightedExactOn_prodDerivSubspace_iff {a b : ℝ} (hab : a ≤ b)
    {F : Submodule ℝ (ℝ → ℝ)}
    (hdiff : ∀ u ∈ F, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ u t)
    (hcont : ∀ u ∈ F, ContinuousOn (deriv u) (Set.Icc a b))
    {N : ℕ} {x w : Fin N → ℝ} (hx : ∀ k, x k ∈ Set.Icc a b) :
    IsWeightedExactOn a b (fun _ ↦ 1) (prodDerivSubspace F) x w ↔
      ∀ f ∈ F, ∀ g ∈ F,
        ∑ k : Fin N, w k * (deriv f (x k) * g (x k) + f (x k) * deriv g (x k)) =
          f b * g b - f a * g a := by
  have hint : ∀ h ∈ {h : ℝ → ℝ | ∃ f ∈ F, ∃ g ∈ F, h = deriv (fun t ↦ f t * g t)},
      IntervalIntegrable (fun t ↦ h t * (1 : ℝ)) volume a b := by
    rintro _ ⟨f, hf, g, hg, rfl⟩
    simp_rw [mul_one]
    exact (continuousOn_deriv_mul_of_c1 (hdiff f hf) (hdiff g hg) (hcont f hf)
      (hcont g hg)).intervalIntegrable_of_Icc hab
  rw [prodDerivSubspace_def, isWeightedExactOn_span_iff hint]
  constructor
  · intro H f hf g hg
    have hfg := H _ ⟨f, hf, g, hg, rfl⟩
    simp_rw [mul_one] at hfg
    rw [integral_deriv_mul_eq hab (hdiff f hf) (hdiff g hg) (hcont f hf) (hcont g hg)] at hfg
    rw [← hfg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(prodDeriv_hasDerivAt_and_eq (hdiff f hf (x k) (hx k)) (hdiff g hg (x k) (hx k))).2]
  · rintro H _ ⟨f, hf, g, hg, rfl⟩
    simp_rw [mul_one]
    rw [integral_deriv_mul_eq hab (hdiff f hf) (hdiff g hg) (hcont f hf) (hcont g hg),
      ← H f hf g hg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(prodDeriv_hasDerivAt_and_eq (hdiff f hf (x k) (hx k)) (hdiff g hg (x k) (hx k))).2]

/-- Generator reduction of the product-derivative quadrature identity for
`F = span (range basis)`. -/
theorem prodDeriv_quadrature_span_iff {a b : ℝ} {K N : ℕ} {basis : Fin K → ℝ → ℝ}
    (hdiff : ∀ j : Fin K, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (basis j) t)
    {x w : Fin N → ℝ} (hx : ∀ k, x k ∈ Set.Icc a b) :
    (∀ f ∈ Submodule.span ℝ (Set.range basis), ∀ g ∈ Submodule.span ℝ (Set.range basis),
      ∑ k : Fin N, w k * (deriv f (x k) * g (x k) + f (x k) * deriv g (x k)) =
        f b * g b - f a * g a) ↔
    (∀ i j : Fin K,
      ∑ k : Fin N, w k * (deriv (basis i) (x k) * basis j (x k) +
          basis i (x k) * deriv (basis j) (x k)) =
        basis i b * basis j b - basis i a * basis j a) := by
  refine ⟨fun H i j ↦ H _ (Submodule.subset_span (Set.mem_range_self i))
    _ (Submodule.subset_span (Set.mem_range_self j)), fun H f hf g hg ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hg
  have hd_c : ∀ t ∈ Set.Icc a b,
      deriv (∑ i : Fin K, c i • basis i) t = ∑ i : Fin K, c i * deriv (basis i) t := fun t ht ↦ by
    rw [deriv_sum fun i _ ↦ (hdiff i t ht).const_smul (c i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change deriv (fun s ↦ c i * basis i s) t = c i * deriv (basis i) t
    exact deriv_const_mul (c i) (hdiff i t ht)
  have hd_d : ∀ t ∈ Set.Icc a b,
      deriv (∑ j : Fin K, d j • basis j) t = ∑ j : Fin K, d j * deriv (basis j) t := fun t ht ↦ by
    rw [deriv_sum fun j _ ↦ (hdiff j t ht).const_smul (d j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change deriv (fun s ↦ d j * basis j s) t = d j * deriv (basis j) t
    exact deriv_const_mul (d j) (hdiff j t ht)
  have hsum :
      ∑ k : Fin N, w k *
          (deriv (∑ i, c i • basis i) (x k) * (∑ j, d j • basis j) (x k) +
            (∑ i, c i • basis i) (x k) * deriv (∑ j, d j • basis j) (x k)) =
        ∑ i : Fin K, ∑ j : Fin K, (c i * d j) *
          ∑ k : Fin N, w k * (deriv (basis i) (x k) * basis j (x k) +
            basis i (x k) * deriv (basis j) (x k)) := by
    have h1 : ∀ k : Fin N, w k *
        (deriv (∑ i, c i • basis i) (x k) * (∑ j, d j • basis j) (x k) +
          (∑ i, c i • basis i) (x k) * deriv (∑ j, d j • basis j) (x k)) =
        ∑ i : Fin K, ∑ j : Fin K, (c i * d j) * (w k *
          (deriv (basis i) (x k) * basis j (x k) +
            basis i (x k) * deriv (basis j) (x k))) := fun k ↦ by
      rw [hd_c _ (hx k), hd_d _ (hx k)]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun j i ↦ w k * (c i * deriv (basis i) (x k) * (d j * basis j (x k)))),
        Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun j i ↦ w k * (c i * basis i (x k) * (d j * deriv (basis j) (x k)))),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsum]
  simp_rw [H]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i ↦ c i * basis i b * (d j * basis j b)),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i ↦ c i * basis i a * (d j * basis j a)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end ProdDerivSubspace

/-! ### 2. Generalized Boundary Projections and Diagonal-Norm FSBP Operators -/

section GeneralizedFSBP

/-- Exactness of boundary projection `R_proj : Matrix (Fin 2) (Fin N) ℝ` on `(F, x)` over
`[a, b]`: `(R_proj *ᵥ nodalEval x f) 0 = f a` and `(R_proj *ᵥ nodalEval x f) 1 = f b` for all
`f ∈ F`. -/
def IsExactBoundaryProj (a b : ℝ) (F : Submodule ℝ (ℝ → ℝ)) {N : ℕ} (x : Fin N → ℝ)
    (R_proj : Matrix (Fin 2) (Fin N) ℝ) : Prop :=
  ∀ f ∈ F, (R_proj *ᵥ nodalEval x f) 0 = f a ∧ (R_proj *ᵥ nodalEval x f) 1 = f b

theorem isExactBoundaryProj_def (a b : ℝ) (F : Submodule ℝ (ℝ → ℝ)) {N : ℕ} (x : Fin N → ℝ)
    (R_proj : Matrix (Fin 2) (Fin N) ℝ) :
    IsExactBoundaryProj a b F x R_proj =
      (∀ f ∈ F, (R_proj *ᵥ nodalEval x f) 0 = f a ∧ (R_proj *ᵥ nodalEval x f) 1 = f b) := rfl

@[simp, grind =]
theorem isExactBoundaryProj_iff {a b : ℝ} {F : Submodule ℝ (ℝ → ℝ)} {N : ℕ} {x : Fin N → ℝ}
    {R_proj : Matrix (Fin 2) (Fin N) ℝ} :
    IsExactBoundaryProj a b F x R_proj ↔
      ∀ f ∈ F, (R_proj *ᵥ nodalEval x f) 0 = f a ∧ (R_proj *ᵥ nodalEval x f) 1 = f b := Iff.rfl

/-- Bridge equating `IsClosedNodes a b x` and `IsClosedGrid a b x`. -/
theorem isClosedNodes_iff_isClosedGrid {a b : ℝ} {N : ℕ} {x : Fin N → ℝ} :
    IsClosedNodes a b x ↔ IsClosedGrid a b x := by
  rw [isClosedNodes_iff, isClosedGrid_iff]

/-- On any closed grid `IsClosedGrid a b x`, the canonical `boundaryRestriction N` is an exact
boundary projection for every subspace `F`. -/
theorem isExactBoundaryProj_boundaryRestriction {a b : ℝ} {N : ℕ} {x : Fin N → ℝ}
    (hx : IsClosedGrid a b x) (F : Submodule ℝ (ℝ → ℝ)) :
    IsExactBoundaryProj a b F x (boundaryRestriction N) := fun f _ ↦ by
  rw [boundaryRestriction_mulVec_zero hx.pos, boundaryRestriction_mulVec_one hx.pos]
  simp [nodalEval_apply, hx.left_eq, hx.right_eq]

/-- Every generalized FSBP operator `IsGenFSBPOperator F x a b p D R_proj` provides an exact
boundary projection `IsExactBoundaryProj a b F x R_proj`. -/
theorem IsGenFSBPOperator.isExactBoundaryProj {a b : ℝ} {F : Submodule ℝ (ℝ → ℝ)} {N : ℕ}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ} {R_proj : Matrix (Fin 2) (Fin N) ℝ}
    (h : IsGenFSBPOperator F x a b p D R_proj) :
    IsExactBoundaryProj a b F x R_proj := fun _ hu ↦ h.boundary_eval hu

/-- Characterization of `IsGenFSBPOperator` in terms of `IsExactBoundaryProj` and the lifted
generalized boundary matrix `genBoundaryOp R_proj`. -/
theorem isGenFSBPOperator_iff_isExactBoundaryProj {a b : ℝ} {F : Submodule ℝ (ℝ → ℝ)} {N : ℕ}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ} {R_proj : Matrix (Fin 2) (Fin N) ℝ} :
    IsGenFSBPOperator F x a b p D R_proj ↔
      (∀ u ∈ F, D *ᵥ nodalEval x u = nodalDeriv x u) ∧
        IsExactBoundaryProj a b F x R_proj ∧
        (∀ i, 0 < p i) ∧
        stiffnessMatrix p D + (stiffnessMatrix p D)ᵀ = genBoundaryOp R_proj :=
  Iff.rfl

/-- Exact equivalence between `IsGenFSBPOperator` with `boundaryRestriction N` on a closed grid
`IsClosedGrid a b x` and closed `IsFSBPOperator`. -/
theorem isGenFSBPOperator_boundaryRestriction_iff {a b : ℝ} {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ} (hx : IsClosedGrid a b x) :
    IsGenFSBPOperator F x a b p D (boundaryRestriction N) ↔ IsFSBPOperator F x p D := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.toIsGenFSBPOperator hx⟩
  rw [isFSBPOperator_iff, ← genBoundaryOp_boundaryRestriction]
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

end GeneralizedFSBP

/-! ### 3. Constructive Skew-Symmetric Matrix Solver -/

section SkewSymmSolver

/-- Explicit skew-symmetric solution formula `S = R L - Lᵀ Rᵀ + Lᵀ Rᵀ F L` constructed from a
left inverse `L_mat` of `F_mat`. -/
def skewSymmOfLeftInv {N K : ℕ} (F_mat R_mat : Matrix (Fin N) (Fin K) ℝ)
    (L_mat : Matrix (Fin K) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  R_mat * L_mat - L_matᵀ * R_matᵀ + L_matᵀ * R_matᵀ * F_mat * L_mat

theorem skewSymmOfLeftInv_def {N K : ℕ} (F_mat R_mat : Matrix (Fin N) (Fin K) ℝ)
    (L_mat : Matrix (Fin K) (Fin N) ℝ) :
    skewSymmOfLeftInv F_mat R_mat L_mat =
      R_mat * L_mat - L_matᵀ * R_matᵀ + L_matᵀ * R_matᵀ * F_mat * L_mat := rfl

/-- Skew-symmetry of `skewSymmOfLeftInv`: `S + Sᵀ = 0` whenever
`F_matᵀ * R_mat + R_matᵀ * F_mat = 0`. -/
theorem skewSymmOfLeftInv_add_transpose {N K : ℕ} (F_mat R_mat : Matrix (Fin N) (Fin K) ℝ)
    (L_mat : Matrix (Fin K) (Fin N) ℝ)
    (hskew : F_matᵀ * R_mat + R_matᵀ * F_mat = 0) :
    skewSymmOfLeftInv F_mat R_mat L_mat + (skewSymmOfLeftInv F_mat R_mat L_mat)ᵀ = 0 := by
  have hsym : (L_matᵀ * R_matᵀ * F_mat * L_mat)ᵀ = L_matᵀ * F_matᵀ * R_mat * L_mat := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have h1 : (R_mat * L_mat)ᵀ = L_matᵀ * R_matᵀ := Matrix.transpose_mul R_mat L_mat
  have h2 : (L_matᵀ * R_matᵀ)ᵀ = R_mat * L_mat := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  rw [skewSymmOfLeftInv_def, Matrix.transpose_add, Matrix.transpose_sub, h1, h2, hsym]
  have hmid : L_matᵀ * R_matᵀ * F_mat * L_mat + L_matᵀ * F_matᵀ * R_mat * L_mat =
      L_matᵀ * (F_matᵀ * R_mat + R_matᵀ * F_mat) * L_mat := by
    rw [Matrix.mul_add, Matrix.add_mul, add_comm]
    simp only [Matrix.mul_assoc]
  have hsum :
      (R_mat * L_mat - L_matᵀ * R_matᵀ + L_matᵀ * R_matᵀ * F_mat * L_mat) +
        (L_matᵀ * R_matᵀ - R_mat * L_mat + L_matᵀ * F_matᵀ * R_mat * L_mat) =
      L_matᵀ * R_matᵀ * F_mat * L_mat + L_matᵀ * F_matᵀ * R_mat * L_mat := by
    abel
  rw [hsum, hmid, hskew, Matrix.mul_zero, Matrix.zero_mul]

/-- Consistency identity `skewSymmOfLeftInv F_mat R_mat L_mat * F_mat = R_mat` whenever
`L_mat * F_mat = 1`. -/
theorem skewSymmOfLeftInv_mul {N K : ℕ} (F_mat R_mat : Matrix (Fin N) (Fin K) ℝ)
    (L_mat : Matrix (Fin K) (Fin N) ℝ) (hleft : L_mat * F_mat = 1) :
    skewSymmOfLeftInv F_mat R_mat L_mat * F_mat = R_mat := by
  rw [skewSymmOfLeftInv_def, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc R_mat L_mat F_mat,
    hleft, Matrix.mul_one, Matrix.mul_assoc (L_matᵀ * R_matᵀ * F_mat) L_mat F_mat, hleft,
    Matrix.mul_one, Matrix.mul_assoc L_matᵀ R_matᵀ F_mat]
  abel

/-- Existence of a left-inverse matrix `L_mat * F_mat = 1` whenever `F_mat.mulVec` is injective. -/
theorem exists_leftInv_matrix {N K : ℕ} {F_mat : Matrix (Fin N) (Fin K) ℝ}
    (hinj : Function.Injective F_mat.mulVec) :
    ∃ L_mat : Matrix (Fin K) (Fin N) ℝ, L_mat * F_mat = 1 := by
  have hker : LinearMap.ker F_mat.mulVecLin = ⊥ :=
    Matrix.ker_mulVecLin_eq_bot_iff.mpr fun v hv ↦ hinj (by simpa using hv)
  obtain ⟨g, hg⟩ := F_mat.mulVecLin.exists_leftInverse_of_injective hker
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply LinearMap.toMatrix'.symm.injective
  change (LinearMap.toMatrix' g * F_mat).mulVecLin = (1 : Matrix (Fin K) (Fin K) ℝ).mulVecLin
  rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one]
  have hg_eq : (LinearMap.toMatrix' g).mulVecLin = g :=
    LinearMap.toMatrix'.symm_apply_apply g
  rwa [hg_eq]

/-- Constructive skew-symmetric matrix solution `S : Matrix (Fin N) (Fin N) ℝ` satisfying
`Sᵀ = -S`, `S * F_mat = R_mat`, and `F_matᵀ * S = -R_matᵀ` whenever `F_mat.mulVec` is injective
and `F_matᵀ * R_mat + R_matᵀ * F_mat = 0`. -/
noncomputable def skewSymmMatrix {N K : ℕ} (F_mat R_mat : Matrix (Fin N) (Fin K) ℝ)
    (hinj : Function.Injective F_mat.mulVec) : Matrix (Fin N) (Fin N) ℝ :=
  skewSymmOfLeftInv F_mat R_mat (Classical.choose (exists_leftInv_matrix hinj))

theorem skewSymmMatrix_def {N K : ℕ} (F_mat R_mat : Matrix (Fin N) (Fin K) ℝ)
    (hinj : Function.Injective F_mat.mulVec) :
    skewSymmMatrix F_mat R_mat hinj =
      skewSymmOfLeftInv F_mat R_mat (Classical.choose (exists_leftInv_matrix hinj)) := rfl

theorem skewSymmMatrix_spec {N K : ℕ} {F_mat R_mat : Matrix (Fin N) (Fin K) ℝ}
    (hinj : Function.Injective F_mat.mulVec) (hskew : F_matᵀ * R_mat + R_matᵀ * F_mat = 0) :
    (skewSymmMatrix F_mat R_mat hinj)ᵀ = -skewSymmMatrix F_mat R_mat hinj ∧
      skewSymmMatrix F_mat R_mat hinj * F_mat = R_mat ∧
      F_matᵀ * skewSymmMatrix F_mat R_mat hinj = -R_matᵀ := by
  let L_mat := Classical.choose (exists_leftInv_matrix hinj)
  have hL : L_mat * F_mat = 1 := Classical.choose_spec (exists_leftInv_matrix hinj)
  have hskewS :
      (skewSymmMatrix F_mat R_mat hinj)ᵀ = -skewSymmMatrix F_mat R_mat hinj := by
    rw [skewSymmMatrix_def]
    exact eq_neg_of_add_eq_zero_right (skewSymmOfLeftInv_add_transpose F_mat R_mat L_mat hskew)
  have hmul : skewSymmMatrix F_mat R_mat hinj * F_mat = R_mat := by
    rw [skewSymmMatrix_def]
    exact skewSymmOfLeftInv_mul F_mat R_mat L_mat hL
  refine ⟨hskewS, hmul, ?_⟩
  have hT := congrArg Matrix.transpose hmul
  rw [Matrix.transpose_mul, hskewS, Matrix.mul_neg] at hT
  exact neg_eq_iff_eq_neg.mp hT

end SkewSymmSolver

/-! ### 4. Glaubitz–Nordström–Öffner FSBP Existence Characterization -/

section GlaubitzIFF

/-- Linear map restricting `F : Submodule ℝ (ℝ → ℝ)` to nodal evaluation on `x : Fin N → ℝ`. -/
def nodalEvalLinearMap (F : Submodule ℝ (ℝ → ℝ)) {N : ℕ} (x : Fin N → ℝ) :
    F →ₗ[ℝ] (Fin N → ℝ) where
  toFun u := nodalEval x u.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem nodalEvalLinearMap_def (F : Submodule ℝ (ℝ → ℝ)) {N : ℕ} (x : Fin N → ℝ) :
    nodalEvalLinearMap F x =
      { toFun := fun u ↦ nodalEval x u.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := rfl

@[simp, grind =]
theorem nodalEvalLinearMap_apply (F : Submodule ℝ (ℝ → ℝ)) {N : ℕ} (x : Fin N → ℝ)
    (u : F) (i : Fin N) : nodalEvalLinearMap F x u i = u.1 (x i) := rfl

/-- Injectivity of `nodalEvalLinearMap F x` is equivalent to linear independence of the nodal
vectors `{nodalEval x (b j)}` for any basis `b` of `F`. -/
theorem injective_nodalEvalLinearMap_iff_linearIndependent {ι : Type*}
    {F : Submodule ℝ (ℝ → ℝ)} (b : Module.Basis ι ℝ F) {N : ℕ} (x : Fin N → ℝ) :
    Function.Injective (nodalEvalLinearMap F x) ↔
      LinearIndependent ℝ (fun j : ι ↦ nodalEval x (b j).1) := by
  have heq : (fun j : ι ↦ nodalEval x (b j).1) = (nodalEvalLinearMap F x ∘ b) := rfl
  rw [heq]
  constructor
  · intro hinj
    exact b.linearIndependent.map' (nodalEvalLinearMap F x) (LinearMap.ker_eq_bot.mpr hinj)
  · intro hli
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have hcomb := hli.finsuppLinearCombination_injective
    have hu_eq : b.repr u = 0 := hcomb <| by
      rw [Finsupp.linearCombination_linear_comp, map_zero, LinearMap.comp_apply,
        b.linearCombination_repr, hu]
    exact b.repr.injective (hu_eq.trans (map_zero b.repr).symm)

/-- Injectivity of `nodalEvalLinearMap F x` implies injectivity of `mulVec` for the collocation
matrix `(b j (x i))_{i,j}`. -/
theorem basis_collocation_mulVec_injective {K N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    (b : Module.Basis (Fin K) ℝ F) {x : Fin N → ℝ}
    (hinj : Function.Injective (nodalEvalLinearMap F x)) :
    Function.Injective (Matrix.of fun i : Fin N ↦ fun j : Fin K ↦ (b j).1 (x i)).mulVec := by
  have hli := (injective_nodalEvalLinearMap_iff_linearIndependent b x).mp hinj
  intro c₁ c₂ hmul
  rw [Fintype.linearIndependent_iff] at hli
  have hdiff : ∑ j : Fin K, (c₁ j - c₂ j) • nodalEval x (b j).1 = 0 := by
    ext i
    have hrow := congrFun hmul i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hrow
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, nodalEval_apply,
      sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    simpa only [mul_comm] using hrow
  ext j
  exact sub_eq_zero.mp (hli (fun j ↦ c₁ j - c₂ j) hdiff j)

/-- Whenever `nodalEvalLinearMap F x` is injective, `F` admits an exact boundary projection matrix
`R_proj : Matrix (Fin 2) (Fin N) ℝ` reconstructing endpoint evaluations `(f a, f b)`. -/
theorem exists_isExactBoundaryProj_of_injective (a b : ℝ) {F : Submodule ℝ (ℝ → ℝ)}
    {N : ℕ} {x : Fin N → ℝ} (hinj : Function.Injective (nodalEvalLinearMap F x)) :
    ∃ R_proj : Matrix (Fin 2) (Fin N) ℝ, IsExactBoundaryProj a b F x R_proj := by
  have : FiniteDimensional ℝ F := FiniteDimensional.of_injective (nodalEvalLinearMap F x) hinj
  obtain ⟨linv, hlinv⟩ :=
    (nodalEvalLinearMap F x).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let evalAB : F →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun u ↦ ![u.1 a, u.1 b]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }
  let L : (Fin N → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := evalAB.comp linv
  refine ⟨LinearMap.toMatrix' L, fun f hf ↦ ?_⟩
  have hlinv_f : linv (nodalEval x f) = ⟨f, hf⟩ :=
    LinearMap.congr_fun hlinv ⟨f, hf⟩
  have hLf : L (nodalEval x f) = ![f a, f b] := by
    change evalAB (linv (nodalEval x f)) = ![f a, f b]
    rw [hlinv_f]; rfl
  have hmul : LinearMap.toMatrix' L *ᵥ nodalEval x f = L (nodalEval x f) := by simp
  rw [hmul, hLf]
  exact ⟨rfl, rfl⟩

private lemma genFSBP_skew_condition {a b : ℝ} {K N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    (bas : Module.Basis (Fin K) ℝ F)
    {x p : Fin N → ℝ} {R_proj : Matrix (Fin 2) (Fin N) ℝ}
    (hR : IsExactBoundaryProj a b F x R_proj)
    (hex : ∀ f ∈ F, ∀ g ∈ F,
      ∑ k : Fin N, p k * (deriv f (x k) * g (x k) + f (x k) * deriv g (x k)) =
        f b * g b - f a * g a) :
    let F_mat : Matrix (Fin N) (Fin K) ℝ := Matrix.of fun k j ↦ (bas j).1 (x k)
    let Fx_mat : Matrix (Fin N) (Fin K) ℝ := Matrix.of fun k j ↦ deriv (bas j).1 (x k)
    let R_mat : Matrix (Fin N) (Fin K) ℝ :=
      Matrix.diagonal p * Fx_mat - (2⁻¹ : ℝ) • (genBoundaryOp R_proj * F_mat)
    F_matᵀ * R_mat + R_matᵀ * F_mat = 0 := by
  intro F_mat Fx_mat R_mat
  have hG_symm : (genBoundaryOp R_proj)ᵀ = genBoundaryOp R_proj :=
    genBoundaryOp_transpose R_proj
  ext i j
  simp only [Matrix.add_apply, Matrix.zero_apply, R_mat]
  have hmul1 : (F_matᵀ * (Matrix.diagonal p * Fx_mat)) i j =
      ∑ k : Fin N, p k * ((bas i).1 (x k) * deriv (bas j).1 (x k)) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [F_mat, Fx_mat, Matrix.diagonal_mul]; ring
  have hmul2 : ((Matrix.diagonal p * Fx_mat)ᵀ * F_mat) i j =
      ∑ k : Fin N, p k * (deriv (bas i).1 (x k) * (bas j).1 (x k)) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [F_mat, Fx_mat, Matrix.diagonal_mul]; ring
  have hmul3 : (F_matᵀ * (genBoundaryOp R_proj * F_mat)) i j =
      (bas i).1 b * (bas j).1 b - (bas i).1 a * (bas j).1 a := by
    have hdot : (F_matᵀ * (genBoundaryOp R_proj * F_mat)) i j =
        nodalEval x (bas i).1 ⬝ᵥ (genBoundaryOp R_proj *ᵥ nodalEval x (bas j).1) := by
      rw [Matrix.mul_apply, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.transpose_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rfl
    rw [hdot, genBoundaryOp_dotProduct_mulVec]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, boundaryMatrix_zero_zero,
      boundaryMatrix_zero_one, boundaryMatrix_one_zero, boundaryMatrix_one_one, Fin.isValue]
    change (R_proj *ᵥ nodalEval x (bas i).1) 0 * (-1 * (R_proj *ᵥ nodalEval x (bas j).1) 0 +
        0 * (R_proj *ᵥ nodalEval x (bas j).1) 1) +
      (R_proj *ᵥ nodalEval x (bas i).1) 1 * (0 * (R_proj *ᵥ nodalEval x (bas j).1) 0 +
        1 * (R_proj *ᵥ nodalEval x (bas j).1) 1) = _
    rw [(hR _ (bas i).2).1, (hR _ (bas i).2).2, (hR _ (bas j).2).1, (hR _ (bas j).2).2]
    ring
  have hmul4 : ((genBoundaryOp R_proj * F_mat)ᵀ * F_mat) i j =
      (bas i).1 b * (bas j).1 b - (bas i).1 a * (bas j).1 a := by
    rw [Matrix.transpose_mul, hG_symm, Matrix.mul_assoc, hmul3]
  have hsplit1 : (F_matᵀ * (Matrix.diagonal p * Fx_mat -
      (2⁻¹ : ℝ) • (genBoundaryOp R_proj * F_mat))) i j =
      (F_matᵀ * (Matrix.diagonal p * Fx_mat)) i j -
        2⁻¹ * (F_matᵀ * (genBoundaryOp R_proj * F_mat)) i j := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hsplit2 : ((Matrix.diagonal p * Fx_mat -
      (2⁻¹ : ℝ) • (genBoundaryOp R_proj * F_mat))ᵀ * F_mat) i j =
      ((Matrix.diagonal p * Fx_mat)ᵀ * F_mat) i j -
        2⁻¹ * ((genBoundaryOp R_proj * F_mat)ᵀ * F_mat) i j := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hsplit1, hsplit2, hmul1, hmul2, hmul3, hmul4]
  have hex_ij := hex (bas i).1 (bas i).2 (bas j).1 (bas j).2
  have hcomb :
      ∑ k : Fin N, p k * ((bas i).1 (x k) * deriv (bas j).1 (x k)) +
          ∑ k : Fin N, p k * (deriv (bas i).1 (x k) * (bas j).1 (x k)) =
        ∑ k : Fin N, p k * (deriv (bas i).1 (x k) * (bas j).1 (x k) +
          (bas i).1 (x k) * deriv (bas j).1 (x k)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith [hcomb]

/-- Explicit constructed generalized FSBP differentiation matrix `D = P⁻¹ ((1/2) G + S)` for a
finite-dimensional $C^1([a, b])$ subspace `F` with injective nodal evaluation
`nodalEvalLinearMap F x`. -/
noncomputable def constructedGenFSBPDiff (F : Submodule ℝ (ℝ → ℝ)) [FiniteDimensional ℝ F]
    {N : ℕ} (x p : Fin N → ℝ) (R_proj : Matrix (Fin 2) (Fin N) ℝ)
    (hinj : Function.Injective (nodalEvalLinearMap F x)) : Matrix (Fin N) (Fin N) ℝ :=
  let K := Module.finrank ℝ F
  let bas := Module.finBasis ℝ F
  let F_mat : Matrix (Fin N) (Fin K) ℝ := Matrix.of fun k j ↦ (bas j).1 (x k)
  let Fx_mat : Matrix (Fin N) (Fin K) ℝ := Matrix.of fun k j ↦ deriv (bas j).1 (x k)
  let R_mat : Matrix (Fin N) (Fin K) ℝ :=
    Matrix.diagonal p * Fx_mat - (2⁻¹ : ℝ) • (genBoundaryOp R_proj * F_mat)
  let S := skewSymmMatrix F_mat R_mat (basis_collocation_mulVec_injective bas hinj)
  Matrix.diagonal (fun i ↦ (p i)⁻¹) * ((2⁻¹ : ℝ) • genBoundaryOp R_proj + S)

theorem constructedGenFSBPDiff_spec {a b : ℝ} (hab : a ≤ b)
    {F : Submodule ℝ (ℝ → ℝ)} [FiniteDimensional ℝ F]
    (hdiff : ∀ u ∈ F, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ u t)
    (hcont : ∀ u ∈ F, ContinuousOn (deriv u) (Set.Icc a b))
    {N : ℕ} {x p : Fin N → ℝ} (hx : ∀ i, x i ∈ Set.Icc a b) (hp : ∀ i, 0 < p i)
    {R_proj : Matrix (Fin 2) (Fin N) ℝ} (hR : IsExactBoundaryProj a b F x R_proj)
    (hinj : Function.Injective (nodalEvalLinearMap F x))
    (hexact : IsWeightedExactOn a b (fun _ ↦ 1) (prodDerivSubspace F) x p) :
    IsGenFSBPOperator F x a b p (constructedGenFSBPDiff F x p R_proj hinj) R_proj := by
  have hex_quad := (isWeightedExactOn_prodDerivSubspace_iff hab hdiff hcont hx).mp hexact
  let K := Module.finrank ℝ F
  let bas := Module.finBasis ℝ F
  let F_mat : Matrix (Fin N) (Fin K) ℝ := Matrix.of fun k j ↦ (bas j).1 (x k)
  let Fx_mat : Matrix (Fin N) (Fin K) ℝ := Matrix.of fun k j ↦ deriv (bas j).1 (x k)
  let R_mat : Matrix (Fin N) (Fin K) ℝ :=
    Matrix.diagonal p * Fx_mat - (2⁻¹ : ℝ) • (genBoundaryOp R_proj * F_mat)
  have hskew_cond := genFSBP_skew_condition bas hR hex_quad
  obtain ⟨hS_skew, hSF, _⟩ :=
    skewSymmMatrix_spec (basis_collocation_mulVec_injective bas hinj) hskew_cond
  let S := skewSymmMatrix F_mat R_mat (basis_collocation_mulVec_injective bas hinj)
  let Q := (2⁻¹ : ℝ) • genBoundaryOp R_proj + S
  have hQ_eq : stiffnessMatrix p (constructedGenFSBPDiff F x p R_proj hinj) = Q := by
    rw [stiffnessMatrix_def, constructedGenFSBPDiff, ← Matrix.mul_assoc]
    have hdiag : Matrix.diagonal p * Matrix.diagonal (fun i ↦ (p i)⁻¹) = 1 := by
      ext i j; rw [Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hp i).ne']
      · simp [hij]
    change Matrix.diagonal p * Matrix.diagonal (fun i ↦ (p i)⁻¹) * Q = Q
    rw [hdiag, Matrix.one_mul]
  refine ⟨fun u hu ↦ ?_, hR, hp, ?_⟩
  · have hu_rep : u = ∑ j : Fin K, bas.repr ⟨u, hu⟩ j • (bas j).1 := by
      have hr := congrArg (Submodule.subtype F) (bas.sum_repr ⟨u, hu⟩).symm
      simpa only [Submodule.coe_subtype, map_sum, map_smul] using hr
    have hD_bas : ∀ j : Fin K,
        constructedGenFSBPDiff F x p R_proj hinj *ᵥ nodalEval x (bas j).1 =
          nodalDeriv x (bas j).1 := fun j ↦ by
      have hQF : Q * F_mat = Matrix.diagonal p * Fx_mat := by
        calc
          Q * F_mat = (2⁻¹ : ℝ) • (genBoundaryOp R_proj * F_mat) + S * F_mat := by
              rw [Matrix.add_mul, Matrix.smul_mul]
          _ = (2⁻¹ : ℝ) • (genBoundaryOp R_proj * F_mat) + R_mat := by rw [hSF]
          _ = Matrix.diagonal p * Fx_mat := by dsimp [R_mat]; abel
      have hcol : ∀ i : Fin N,
          (Q *ᵥ nodalEval x (bas j).1) i = p i * deriv (bas j).1 (x i) := fun i ↦ by
        have hij := congrFun (congrFun hQF i) j
        rw [Matrix.diagonal_mul, Matrix.mul_apply] at hij
        simpa [Matrix.mulVec, dotProduct, F_mat, Fx_mat] using hij
      ext i
      rw [constructedGenFSBPDiff, ← Matrix.mulVec_mulVec]
      change ((Matrix.diagonal fun i ↦ (p i)⁻¹) *ᵥ (Q *ᵥ nodalEval x (bas j).1)) i =
        deriv (bas j).1 (x i)
      rw [Matrix.mulVec_diagonal, hcol i, inv_mul_cancel_left₀ (hp i).ne']
    rw [hu_rep]
    have heval : nodalEval x (∑ j : Fin K, bas.repr ⟨u, hu⟩ j • (bas j).1) =
        ∑ j : Fin K, bas.repr ⟨u, hu⟩ j • nodalEval x (bas j).1 := by
      ext i; simp [nodalEval_apply, Finset.sum_apply]
    have hderiv : nodalDeriv x (∑ j : Fin K, bas.repr ⟨u, hu⟩ j • (bas j).1) =
        ∑ j : Fin K, bas.repr ⟨u, hu⟩ j • nodalDeriv x (bas j).1 := by
      ext i; simp only [nodalDeriv_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [deriv_sum fun j _ ↦ (hdiff _ (bas j).2 (x i) (hx i)).const_smul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change deriv (fun s ↦ bas.repr ⟨u, hu⟩ j * (bas j).1 s) (x i) = _
      exact deriv_const_mul (bas.repr ⟨u, hu⟩ j) (hdiff _ (bas j).2 (x i) (hx i))
    rw [heval, hderiv, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_smul, hD_bas j]
  · rw [hQ_eq]
    dsimp [Q]
    rw [Matrix.transpose_add, Matrix.transpose_smul, genBoundaryOp_transpose, hS_skew]
    have htwo : ((2⁻¹ : ℝ) • genBoundaryOp R_proj) + (2⁻¹ : ℝ) • genBoundaryOp R_proj =
        genBoundaryOp R_proj := by
      rw [← add_smul]; norm_num
    calc
      ((2⁻¹ : ℝ) • genBoundaryOp R_proj + S) +
          ((2⁻¹ : ℝ) • genBoundaryOp R_proj + -S)
        = ((2⁻¹ : ℝ) • genBoundaryOp R_proj + (2⁻¹ : ℝ) • genBoundaryOp R_proj) +
            (S + -S) := by abel
      _ = genBoundaryOp R_proj := by rw [htwo, add_neg_cancel, add_zero]

/-- **Glaubitz–Nordström–Öffner generalized FSBP characterization (fixed `R_proj`)**. -/
theorem exists_genFSBP_iff_isWeightedExactOn_of_proj {a b : ℝ} (hab : a ≤ b)
    {F : Submodule ℝ (ℝ → ℝ)} [FiniteDimensional ℝ F]
    (hdiff : ∀ u ∈ F, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ u t)
    (hcont : ∀ u ∈ F, ContinuousOn (deriv u) (Set.Icc a b))
    {N : ℕ} {x p : Fin N → ℝ} (hx : ∀ i, x i ∈ Set.Icc a b)
    {R_proj : Matrix (Fin 2) (Fin N) ℝ} (hR : IsExactBoundaryProj a b F x R_proj)
    (hinj : Function.Injective (nodalEvalLinearMap F x)) :
    (∃ D : Matrix (Fin N) (Fin N) ℝ, IsGenFSBPOperator F x a b p D R_proj) ↔
      (∀ i, 0 < p i) ∧ IsWeightedExactOn a b (fun _ ↦ 1) (prodDerivSubspace F) x p := by
  refine ⟨fun ⟨D, hD⟩ ↦ ⟨hD.weight_pos, ?_⟩,
    fun ⟨hp, hex⟩ ↦ ⟨_, constructedGenFSBPDiff_spec hab hdiff hcont hx hp hR hinj hex⟩⟩
  rw [isWeightedExactOn_prodDerivSubspace_iff hab hdiff hcont hx]
  exact fun f hf g hg ↦ by simpa [add_comm] using hD.quadrature_exact_deriv_mul hf hg

/-- **Glaubitz–Nordström–Öffner generalized FSBP characterization (varying `R_proj, D`)**. -/
theorem exists_genFSBP_iff_isWeightedExactOn {a b : ℝ} (hab : a ≤ b)
    {F : Submodule ℝ (ℝ → ℝ)} [FiniteDimensional ℝ F]
    (hdiff : ∀ u ∈ F, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ u t)
    (hcont : ∀ u ∈ F, ContinuousOn (deriv u) (Set.Icc a b))
    {N : ℕ} {x p : Fin N → ℝ} (hx : ∀ i, x i ∈ Set.Icc a b)
    (hinj : Function.Injective (nodalEvalLinearMap F x)) :
    (∃ R_proj D, IsGenFSBPOperator F x a b p D R_proj) ↔
      (∀ i, 0 < p i) ∧ IsWeightedExactOn a b (fun _ ↦ 1) (prodDerivSubspace F) x p := by
  refine ⟨fun ⟨R_proj, D, hD⟩ ↦
    (exists_genFSBP_iff_isWeightedExactOn_of_proj hab hdiff hcont hx hD.isExactBoundaryProj hinj).mp
      ⟨D, hD⟩,
    fun ⟨hp, hex⟩ ↦ ?_⟩
  obtain ⟨R_proj, hR⟩ := exists_isExactBoundaryProj_of_injective a b hinj
  exact ⟨R_proj, constructedGenFSBPDiff F x p R_proj hinj,
    constructedGenFSBPDiff_spec hab hdiff hcont hx hp hR hinj hex⟩

/-- Explicit closed diagonal-norm FSBP differentiation matrix constructed via
`constructedGenFSBPDiff` with `boundaryRestriction N`. -/
noncomputable def constructedFSBPDiff (F : Submodule ℝ (ℝ → ℝ)) [FiniteDimensional ℝ F]
    {N : ℕ} (x p : Fin N → ℝ) (hinj : Function.Injective (nodalEvalLinearMap F x)) :
    Matrix (Fin N) (Fin N) ℝ :=
  constructedGenFSBPDiff F x p (boundaryRestriction N) hinj

theorem constructedFSBPDiff_spec {a b : ℝ} {F : Submodule ℝ (ℝ → ℝ)} [FiniteDimensional ℝ F]
    (hdiff : ∀ u ∈ F, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ u t)
    (hcont : ∀ u ∈ F, ContinuousOn (deriv u) (Set.Icc a b))
    {N : ℕ} {x p : Fin N → ℝ} (hx : IsClosedGrid a b x) (hp : ∀ i, 0 < p i)
    (hinj : Function.Injective (nodalEvalLinearMap F x))
    (hexact : IsWeightedExactOn a b (fun _ ↦ 1) (prodDerivSubspace F) x p) :
    IsFSBPOperator F x p (constructedFSBPDiff F x p hinj) :=
  (isGenFSBPOperator_boundaryRestriction_iff hx).mp
    (constructedGenFSBPDiff_spec hx.lt_endpoints.le hdiff hcont hx.mem_Icc hp
      (isExactBoundaryProj_boundaryRestriction hx F) hinj hexact)

/-- **Glaubitz–Nordström–Öffner closed FSBP characterization** (Glaubitz et al. 2023,
Corollary 4.6). -/
theorem exists_closedFSBP_iff_isWeightedExactOn {a b : ℝ}
    {F : Submodule ℝ (ℝ → ℝ)} [FiniteDimensional ℝ F]
    (hdiff : ∀ u ∈ F, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ u t)
    (hcont : ∀ u ∈ F, ContinuousOn (deriv u) (Set.Icc a b))
    {N : ℕ} {x p : Fin N → ℝ} (hx : IsClosedGrid a b x)
    (hinj : Function.Injective (nodalEvalLinearMap F x)) :
    (∃ D : Matrix (Fin N) (Fin N) ℝ, IsFSBPOperator F x p D) ↔
      (∀ i, 0 < p i) ∧ IsWeightedExactOn a b (fun _ ↦ 1) (prodDerivSubspace F) x p := by
  simp_rw [← isGenFSBPOperator_boundaryRestriction_iff hx]
  exact exists_genFSBP_iff_isWeightedExactOn_of_proj hx.lt_endpoints.le hdiff hcont hx.mem_Icc
    (isExactBoundaryProj_boundaryRestriction hx F) hinj

end GlaubitzIFF

/-! ### 5. Concrete Positive and Sharpness Witnesses -/

section Witnesses

private def affineBasis : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, id]

private def affineF : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (Set.range affineBasis)

private lemma affineF_c1 :
    (∀ u ∈ affineF, ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ u t) ∧
      (∀ u ∈ affineF, ContinuousOn (deriv u) (Set.Icc (0 : ℝ) 1)) := by
  have hboth : ∀ u ∈ affineF,
      (∀ t : ℝ, DifferentiableAt ℝ u t) ∧ Continuous (deriv u) := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨j, rfl⟩
      fin_cases j
      · refine ⟨fun _ ↦ differentiableAt_const 1, ?_⟩
        dsimp [affineBasis]
        rw [show deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 from funext fun t ↦ deriv_const t 1]
        exact continuous_const
      · refine ⟨fun _ ↦ differentiableAt_id, ?_⟩
        dsimp
        rw [show deriv (affineBasis 1) = fun _ ↦ 1 from by ext t; simp [affineBasis]]
        exact continuous_const
    · refine ⟨fun _ ↦ differentiableAt_const 0, ?_⟩
      rw [show deriv (0 : ℝ → ℝ) = fun _ ↦ 0 from funext fun t ↦ deriv_const t 0]
      exact continuous_const
    · intro u v _ _ ⟨hu_d, hu_c⟩ ⟨hv_d, hv_c⟩
      refine ⟨fun t ↦ (hu_d t).add (hv_d t), ?_⟩
      have heq : deriv (u + v) = deriv u + deriv v := funext fun t ↦ deriv_add (hu_d t) (hv_d t)
      rw [heq]; exact hu_c.add hv_c
    · intro c u _ ⟨hu_d, hu_c⟩
      refine ⟨fun t ↦ (hu_d t).const_smul c, ?_⟩
      have heq : deriv (c • u) = fun t ↦ c * deriv u t := funext fun t ↦ by
        change deriv (fun s ↦ c * u s) t = _; exact deriv_const_mul c (hu_d t)
      rw [heq]; exact continuous_const.mul hu_c
  exact ⟨fun u hu t _ ↦ (hboth u hu).1 t, fun u hu ↦ (hboth u hu).2.continuousOn⟩

private lemma prodDerivSubspace_affineF_eq :
    prodDerivSubspace affineF = affineF := by
  have hdiff : ∀ i : Fin 2, Differentiable ℝ (affineBasis i) := fun i ↦ by
    fin_cases i
    · exact differentiable_const 1
    · exact differentiable_id
  rw [affineF, prodDerivSubspace_span_eq hdiff]
  have hsq : ∀ t : ℝ, deriv (fun s : ℝ ↦ s * s) t = 2 * t := fun t ↦ by
    have hd := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).deriv
    change deriv (fun s ↦ s * s) t = 1 * t + t * 1 at hd; linarith
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, j, rfl⟩
    fin_cases i <;> fin_cases j
    · change (deriv fun t : ℝ ↦ (1 : ℝ) * 1) ∈ affineF
      rw [show (deriv fun t : ℝ ↦ (1 : ℝ) * 1) = 0 from funext fun t ↦ deriv_const t _]
      exact Submodule.zero_mem _
    · change (deriv fun t : ℝ ↦ (1 : ℝ) * id t) ∈ affineF
      rw [show (deriv fun t : ℝ ↦ (1 : ℝ) * id t) = affineBasis 0 from by ext t; simp [affineBasis]]
      exact Submodule.subset_span (Set.mem_range_self 0)
    · change (deriv fun t : ℝ ↦ id t * (1 : ℝ)) ∈ affineF
      rw [show (deriv fun t : ℝ ↦ id t * (1 : ℝ)) = affineBasis 0 from by ext t; simp [affineBasis]]
      exact Submodule.subset_span (Set.mem_range_self 0)
    · change (deriv fun t : ℝ ↦ id t * id t) ∈ affineF
      rw [show (deriv fun t : ℝ ↦ id t * id t) = (2 : ℝ) • affineBasis 1 from by
        ext t; simpa [affineBasis] using hsq t]
      exact Submodule.smul_mem _ 2 (Submodule.subset_span (Set.mem_range_self 1))
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change affineBasis 0 ∈ _
      rw [show affineBasis 0 = deriv fun t ↦ affineBasis 0 t * affineBasis 1 t from by
        ext t; simp [affineBasis]]
      exact Submodule.subset_span ⟨0, 1, rfl⟩
    · change affineBasis 1 ∈ _
      rw [show affineBasis 1 = (2⁻¹ : ℝ) • deriv fun t ↦ affineBasis 1 t * affineBasis 1 t from by
        ext t; dsimp [affineBasis]; rw [hsq t]; ring]
      exact Submodule.smul_mem _ (2⁻¹ : ℝ) (Submodule.subset_span ⟨1, 1, rfl⟩)

/-- Positive closed witness: `exists_closedFSBP_iff_isWeightedExactOn` produces a closed 2-node
diagonal-norm FSBP operator for `span {1, id}` on `[0, 1]` on the trapezoidal rule `(![0, 1],
![1/2, 1/2])`. -/
theorem closedFSBP_affine_unit :
    ∃ D : Matrix (Fin 2) (Fin 2) ℝ,
      IsClosedGrid 0 1 ![0, 1] ∧
      IsFSBPOperator (Submodule.span ℝ (Set.range (![fun _ ↦ 1, id] : Fin 2 → ℝ → ℝ)))
        ![0, 1] ![1 / 2, 1 / 2] D := by
  have hx : IsClosedGrid 0 1 (![0, 1] : Fin 2 → ℝ) := by
    refine (isClosedGrid_iff 0 1 _).mpr ⟨le_rfl, fun i j hij ↦ ?_, rfl, rfl⟩
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hinj : Function.Injective (nodalEvalLinearMap affineF ![0, 1]) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨u, hu⟩ hker
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
    have hc0 : c 0 = 0 := by
      simpa [affineBasis, Fin.sum_univ_two, LinearMap.mem_ker] using congrFun hker 0
    have hc1 : c 0 + c 1 = 0 := by
      simpa [affineBasis, Fin.sum_univ_two, LinearMap.mem_ker] using congrFun hker 1
    have hc1' : c 1 = 0 := by linarith
    ext t; simp [affineBasis, Fin.sum_univ_two, hc0, hc1']
  have : FiniteDimensional ℝ affineF :=
    FiniteDimensional.of_injective (nodalEvalLinearMap affineF ![0, 1]) hinj
  have hp : ∀ i : Fin 2, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hex : IsWeightedExactOn 0 1 (fun _ ↦ 1) (prodDerivSubspace affineF) ![0, 1]
      ![1 / 2, 1 / 2] := by
    rw [isWeightedExactOn_prodDerivSubspace_iff zero_le_one affineF_c1.1 affineF_c1.2 hx.mem_Icc]
    refine (prodDeriv_quadrature_span_iff (fun j t _ ↦ ?_) hx.mem_Icc).mpr fun i j ↦ ?_
    · fin_cases j
      · exact differentiableAt_const 1
      · exact differentiableAt_id
    · fin_cases i <;> fin_cases j <;>
        · rw [Fin.sum_univ_two]; dsimp [affineBasis]; norm_num
  obtain ⟨D, hD⟩ := (exists_closedFSBP_iff_isWeightedExactOn affineF_c1.1 affineF_c1.2 hx hinj).mpr
    ⟨hp, hex⟩
  exact ⟨D, hx, hD⟩

/-- Positive open witness: on `[0, 1]` with `F = span {1}`, midpoint evaluation `![1/2]` and unit
weight `![1]` yield an open 1-point generalized FSBP operator via
`exists_genFSBP_iff_isWeightedExactOn_of_proj`. -/
theorem openGenFSBP_const_unit :
    ∃ D : Matrix (Fin 1) (Fin 1) ℝ,
      IsGenFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ)})
        ![1 / 2] 0 1 ![1] D (Matrix.of fun _ _ ↦ (1 : ℝ)) := by
  let F0 : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ)}
  have hF0_eq : ∀ u ∈ F0, ∃ c : ℝ, u = fun _ ↦ c := fun u hu ↦ by
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    exact ⟨c, funext fun _ ↦ by simp⟩
  have hdiff0 : ∀ u ∈ F0, ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ u t := fun u hu t _ ↦ by
    obtain ⟨c, rfl⟩ := hF0_eq u hu; exact differentiableAt_const c
  have hcont0 : ∀ u ∈ F0, ContinuousOn (deriv u) (Set.Icc (0 : ℝ) 1) := fun u hu ↦ by
    obtain ⟨c, rfl⟩ := hF0_eq u hu
    rw [show deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 from funext fun t ↦ deriv_const t c]
    exact continuousOn_const
  have hinj0 : Function.Injective (nodalEvalLinearMap F0 ![1 / 2]) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨u, hu⟩ hker
    obtain ⟨c, rfl⟩ := hF0_eq u hu
    have hc : c = 0 := by simpa [LinearMap.mem_ker] using congrFun hker 0
    subst hc; exact Subtype.ext rfl
  have : FiniteDimensional ℝ F0 :=
    FiniteDimensional.of_injective (nodalEvalLinearMap F0 ![1 / 2]) hinj0
  let R_proj : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hR0 : IsExactBoundaryProj 0 1 F0 ![1 / 2] R_proj := fun f hf ↦ by
    obtain ⟨c, rfl⟩ := hF0_eq f hf
    simp [R_proj, Matrix.mulVec, dotProduct]
  have hx0 : ∀ i : Fin 1, (![1 / 2] : Fin 1 → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    fin_cases i; norm_num
  have hp0 : ∀ i : Fin 1, 0 < (![1] : Fin 1 → ℝ) i := fun i ↦ by fin_cases i; norm_num
  have hex0 : IsWeightedExactOn 0 1 (fun _ ↦ 1) (prodDerivSubspace F0) ![1 / 2] ![1] := by
    rw [isWeightedExactOn_prodDerivSubspace_iff zero_le_one hdiff0 hcont0 hx0]
    intro f hf g hg
    obtain ⟨cf, rfl⟩ := hF0_eq f hf
    obtain ⟨cg, rfl⟩ := hF0_eq g hg
    simp
  exact (exists_genFSBP_iff_isWeightedExactOn_of_proj zero_le_one hdiff0 hcont0 hx0 hR0 hinj0).mpr
    ⟨hp0, hex0⟩

/-- Sharpness witness: for `F = span {1, id}` (`dim F = 2`), single-point midpoint evaluation
`![1/2]` is not injective, so no 1-node generalized FSBP operator can differentiate `F`. -/
theorem not_injective_nodalEvalLinearMap_affine_midpoint :
    ¬ Function.Injective (nodalEvalLinearMap
      (Submodule.span ℝ (Set.range (![fun _ ↦ 1, id] : Fin 2 → ℝ → ℝ))) ![1 / 2]) := by
  intro hinj
  let F1 := Submodule.span ℝ (Set.range (![fun _ ↦ 1, id] : Fin 2 → ℝ → ℝ))
  let u : ℝ → ℝ := fun t ↦ t - 1 / 2
  have hu : u ∈ F1 := by
    have heq : u = (1 : ℝ) • (![fun _ ↦ 1, id] : Fin 2 → ℝ → ℝ) 1 +
        (-(1 / 2 : ℝ)) • (![fun _ ↦ 1, id] : Fin 2 → ℝ → ℝ) 0 := by
      ext t; simp [u]; ring
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 1)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0)))
  have hev : nodalEvalLinearMap F1 ![1 / 2] ⟨u, hu⟩ = nodalEvalLinearMap F1 ![1 / 2] 0 := by
    ext i; fin_cases i; simp [u]
  have hu0 := congrArg Subtype.val (hinj hev)
  have h0 := congrFun hu0 0
  norm_num [u] at h0

end Witnesses

end NumericalAnalysis.SummationByParts

module

public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder
public import Mathlib.Analysis.Convex.Segment

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Hull

/-!
# Zemouche–Boutayeb Componentwise Differential Mean Value Theorem

Componentwise Differential Mean Value Theorem (DMV) for multivariate real-valued vector maps
$F : (\iota \to \mathbb{R}) \to (\kappa \to \mathbb{R})$ on line segments and convex hulls,
expressing finite differences $F(y_1) - F(y_2)$ in exact linear-parameter-varying (LPV) Jacobian
form `dmvJacobian F s *ᵥ (y₁ - y₂)` evaluated at row-wise intermediate points
$s_i \in \mathrm{conv}\{y_1, y_2\}$.

## Main definitions

- `PaperLib.AdjointSensitivity.dmvJacobian`: row-wise Jacobian matrix whose `(i, j)` entry
  evaluates the `j`-th partial derivative of `F · i` at `s i`.

## Main results

- `PaperLib.AdjointSensitivity.dmvJacobian_eq_sum`: double-sum expansion
  $\sum_{i \in \kappa} \sum_{j \in \iota} e_{\kappa}(i) e_{\iota}(j)^T \partial_{x_j} F_i(s_i)$.
- `PaperLib.AdjointSensitivity.exists_dmvJacobian_mulVec_of_differentiableOn`:
  Zemouche–Boutayeb DMV theorem for maps continuous on `convexHull ℝ {y₁, y₂}` and differentiable
  on `openSegment ℝ y₁ y₂`, yielding `s : κ → ι → ℝ` in `convexHull ℝ {y₁, y₂}` and in
  `openSegment ℝ y₁ y₂` (hence `s i ≠ y₁` and `s i ≠ y₂` whenever `y₁ ≠ y₂`) with
  `F y₁ - F y₂ = dmvJacobian F s *ᵥ (y₁ - y₂)`.
- `PaperLib.AdjointSensitivity.exists_dmvJacobian_mulVec`: global `Differentiable ℝ F`
  specialization.

## References

- S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*, SIAM, 1994, doi:10.1137/1.9781611970777.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006,
  doi:10.1007/978-0-387-40065-5.
- A. Zemouche and M. Boutayeb, *On LMI conditions to design observers for Lipschitz nonlinear
  systems*, Automatica 49(2), 585–591, 2013, doi:10.1016/j.automatica.2012.11.029.
- L. Lessard, B. Recht, and A. Packard, *Analysis and design of optimization algorithms via
  integral quadratic constraints*, SIAM J. Optim. 26(1), 57–95, 2016, doi:10.1137/15M1009597.
- M. Fazlyab, A. Ribeiro, M. Morari, and V. M. Preciado, *Analysis of optimization algorithms via
  integral quadratic constraints: nonstrongly convex problems*, SIAM J. Optim. 28(3), 2654–2689,
  2018, doi:10.1137/17M1136845.
-/

public section

namespace PaperLib.AdjointSensitivity

open Matrix Set _root_.AdjointSensitivity

section DMV

variable {ι κ : Type*}

/-- Row-wise Differential Mean Value Jacobian of `F : (ι → ℝ) → (κ → ℝ)` evaluated at a
row-indexed family of intermediate points `s : κ → ι → ℝ`. -/
noncomputable def dmvJacobian [DecidableEq ι] (F : (ι → ℝ) → (κ → ℝ)) (s : κ → ι → ℝ) :
    Matrix κ ι ℝ :=
  Matrix.of fun i j ↦ coordGrad (fun x ↦ F x i) (s i) j

theorem dmvJacobian_def [DecidableEq ι] (F : (ι → ℝ) → (κ → ℝ)) (s : κ → ι → ℝ) :
    dmvJacobian F s = Matrix.of fun i j ↦ coordGrad (fun x ↦ F x i) (s i) j := by
  rfl

@[simp, grind =]
theorem dmvJacobian_apply [DecidableEq ι] (F : (ι → ℝ) → (κ → ℝ)) (s : κ → ι → ℝ)
    (i : κ) (j : ι) :
    dmvJacobian F s i j = coordGrad (fun x ↦ F x i) (s i) j := by
  rfl

/-- Outer-product double-sum representation of `dmvJacobian`:
`dmvJacobian F s = ∑ i, ∑ j, Matrix.single i j (∂(F · i)/∂x_j (s i))`. -/
theorem dmvJacobian_eq_sum [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (F : (ι → ℝ) → (κ → ℝ)) (s : κ → ι → ℝ) :
    dmvJacobian F s =
      ∑ i : κ, ∑ j : ι,
        Matrix.single i j (coordGrad (fun x ↦ F x i) (s i) j) := by
  ext a b
  rw [dmvJacobian_apply, Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro c _ hc; simp [hc]
  · simp

private def convexComb {E : Type*} [AddCommGroup E] [Module ℝ E] (y₁ y₂ : E) (t : ℝ) : E :=
  t • y₁ + (1 - t) • y₂

private lemma convexComb_mem_openSegment {E : Type*} [AddCommGroup E] [Module ℝ E]
    (y₁ y₂ : E) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    convexComb y₁ y₂ t ∈ openSegment ℝ y₁ y₂ :=
  ⟨t, 1 - t, ht0, sub_pos.mpr ht1, add_sub_cancel t 1, rfl⟩

private lemma convexComb_mem_convexHull_pair {E : Type*} [AddCommGroup E] [Module ℝ E]
    (y₁ y₂ : E) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    convexComb y₁ y₂ t ∈ convexHull ℝ {y₁, y₂} := by
  have hy₁ : y₁ ∈ convexHull ℝ ({y₁, y₂} : Set E) :=
    subset_convexHull ℝ _ (Set.mem_insert y₁ _)
  have hy₂ : y₂ ∈ convexHull ℝ ({y₁, y₂} : Set E) :=
    subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton y₂))
  exact convex_convexHull ℝ ({y₁, y₂} : Set E) hy₁ hy₂ ht0 (sub_nonneg.mpr ht1)
    (add_sub_cancel t 1)

private lemma convexComb_ne_endpoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Module.IsTorsionFree ℝ E] {y₁ y₂ : E} (hne : y₁ ≠ y₂) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    convexComb y₁ y₂ t ≠ y₁ ∧ convexComb y₁ y₂ t ≠ y₂ := by
  refine ⟨fun h ↦ hne ?_, fun h ↦ hne ?_⟩
  · have hsm : (1 - t) • (y₁ - y₂) = 0 := by
      calc (1 - t) • (y₁ - y₂) = y₁ - convexComb y₁ y₂ t := by simp [convexComb]; module
        _ = y₁ - y₁ := by rw [h]
        _ = 0 := sub_self y₁
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsm).resolve_left (sub_ne_zero.mpr ht1.ne'))
  · have hsm : t • (y₁ - y₂) = 0 := by
      calc t • (y₁ - y₂) = convexComb y₁ y₂ t - y₂ := by simp [convexComb]; module
        _ = y₂ - y₂ := by rw [h]
        _ = 0 := sub_self y₂
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsm).resolve_left ht0.ne')

private lemma hasDerivAt_comp_convexComb {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℝ) → ℝ} {y₁ y₂ : ι → ℝ} {t : ℝ}
    (hg : DifferentiableAt ℝ g (convexComb y₁ y₂ t)) :
    HasDerivAt (fun τ : ℝ ↦ g (convexComb y₁ y₂ τ))
      (coordGrad g (convexComb y₁ y₂ t) ⬝ᵥ (y₁ - y₂)) t := by
  have hline : HasDerivAt (fun τ : ℝ ↦ convexComb y₁ y₂ τ) (y₁ - y₂) t := by
    have hfun : (fun τ : ℝ ↦ convexComb y₁ y₂ τ) = fun τ : ℝ ↦ τ • (y₁ - y₂) + y₂ := by
      ext τ i
      simp [convexComb]
      ring
    rw [hfun]
    simpa using ((hasDerivAt_id t).smul_const (y₁ - y₂)).add_const y₂
  have hcomp := HasFDerivAt.comp_hasDerivAt t hg.hasFDerivAt hline
  rwa [← fderiv_eq_dotProduct_coordGrad]

/-- **Zemouche–Boutayeb Componentwise Differential Mean Value Theorem**: for a map
`F : (ι → ℝ) → (κ → ℝ)` continuous on `convexHull ℝ {y₁, y₂}` and differentiable on
`openSegment ℝ y₁ y₂`, there exists a family of intermediate points `s : κ → ι → ℝ` in
`convexHull ℝ {y₁, y₂}` and in `openSegment ℝ y₁ y₂` (hence satisfying `s i ≠ y₁` and
`s i ≠ y₂` whenever `y₁ ≠ y₂`) such that `F y₁ - F y₂ = dmvJacobian F s *ᵥ (y₁ - y₂)`. -/
theorem exists_dmvJacobian_mulVec_of_differentiableOn [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → (κ → ℝ)} {y₁ y₂ : ι → ℝ}
    (hcont : ContinuousOn F (convexHull ℝ {y₁, y₂}))
    (hdiff : ∀ x ∈ openSegment ℝ y₁ y₂, DifferentiableAt ℝ F x) :
    ∃ s : κ → ι → ℝ,
      (∀ i : κ, s i ∈ convexHull ℝ {y₁, y₂}) ∧
      (∀ i : κ, s i ∈ openSegment ℝ y₁ y₂) ∧
      F y₁ - F y₂ = dmvJacobian F s *ᵥ (y₁ - y₂) := by
  have hcont_line : Continuous (fun τ : ℝ ↦ convexComb y₁ y₂ τ) := by
    have hfun : (fun τ : ℝ ↦ convexComb y₁ y₂ τ) = fun τ : ℝ ↦ τ • (y₁ - y₂) + y₂ := by
      ext τ i
      simp [convexComb]
      ring
    rw [hfun]
    exact (continuous_id.smul continuous_const).add continuous_const
  have hex : ∀ i : κ, ∃ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧
      coordGrad (fun x ↦ F x i) (convexComb y₁ y₂ t) ⬝ᵥ (y₁ - y₂) =
        F y₁ i - F y₂ i := by
    intro i
    let φ : ℝ → ℝ := fun τ ↦ F (convexComb y₁ y₂ τ) i
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
      (continuous_apply i).comp_continuousOn <|
        hcont.comp hcont_line.continuousOn fun τ hτ ↦ convexComb_mem_convexHull_pair y₁ y₂ hτ.1 hτ.2
    have hφ_deriv : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ
        (coordGrad (fun x ↦ F x i) (convexComb y₁ y₂ τ) ⬝ᵥ (y₁ - y₂)) τ := by
      intro τ hτ
      exact hasDerivAt_comp_convexComb
        ((differentiableAt_pi.mp (hdiff _ (convexComb_mem_openSegment y₁ y₂ hτ.1 hτ.2))) i)
    obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope φ
      (fun τ ↦ coordGrad (fun x ↦ F x i) (convexComb y₁ y₂ τ) ⬝ᵥ (y₁ - y₂))
      zero_lt_one hφ_cont hφ_deriv
    refine ⟨t, ht, ?_⟩
    simp only [φ, convexComb, one_smul, sub_self, zero_smul, add_zero, zero_add, sub_zero, div_one]
      at hslope
    exact hslope
  choose t ht ht_eq using hex
  refine ⟨fun i ↦ convexComb y₁ y₂ (t i),
    fun i ↦ convexComb_mem_convexHull_pair y₁ y₂ (le_of_lt (ht i).1) (le_of_lt (ht i).2),
    fun i ↦ convexComb_mem_openSegment y₁ y₂ (ht i).1 (ht i).2, ?_⟩
  ext i
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, dmvJacobian_apply]
  exact (ht_eq i).symm

private lemma openSegment_ne_endpoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Module.IsTorsionFree ℝ E] {y₁ y₂ z : E} (hne : y₁ ≠ y₂) (hz : z ∈ openSegment ℝ y₁ y₂) :
    z ≠ y₁ ∧ z ≠ y₂ := by
  rcases hz with ⟨u, v, hu, hv, huv, rfl⟩
  have hv1 : v = 1 - u := by linarith
  have hlin : u • y₁ + v • y₂ = convexComb y₁ y₂ u := by rw [convexComb, hv1]
  rw [hlin]
  exact convexComb_ne_endpoints hne hu (by linarith)

/-- Global `Differentiable ℝ F` specialization of the Zemouche–Boutayeb Differential Mean Value
Theorem, also explicitly recording `s i ≠ y₁` and `s i ≠ y₂` whenever `y₁ ≠ y₂`. -/
theorem exists_dmvJacobian_mulVec [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → (κ → ℝ)} (hF : Differentiable ℝ F) (y₁ y₂ : ι → ℝ) :
    ∃ s : κ → ι → ℝ,
      (∀ i : κ, s i ∈ convexHull ℝ {y₁, y₂}) ∧
      (y₁ ≠ y₂ → ∀ i : κ, s i ≠ y₁ ∧ s i ≠ y₂) ∧
      F y₁ - F y₂ = dmvJacobian F s *ᵥ (y₁ - y₂) := by
  obtain ⟨s, hconv, hopen, heq⟩ :=
    exists_dmvJacobian_mulVec_of_differentiableOn hF.continuous.continuousOn fun x _ ↦ hF x
  exact ⟨s, hconv, fun hne i ↦ openSegment_ne_endpoints hne (hopen i), heq⟩

end DMV

end PaperLib.AdjointSensitivity

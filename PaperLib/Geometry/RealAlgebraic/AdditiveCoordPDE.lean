module

public import PaperLib.Geometry.RealAlgebraic.ElekesSzaboBase
public import PaperLib.Geometry.RealAlgebraic.CellDecomposition
public import Mathlib.Algebra.MvPolynomial.PDeriv

import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.Analysis.MvPolynomial.Jacobian
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Additive Coordinate Partial Differential Equation and Nash Hypersurface Polynomial Extraction

This module develops the fourth-order/second-order ratio partial differential operator
`PaperLib.RealAlgebraic.additiveRatioPDE` characterizing local real-analytic additive coordinate
representations $\sum_{i=1}^s \pi_i(x_i) = 0$ on hypersurfaces $F(x) = 0$ in $\mathbb{R}^s$
($s \ge 4$), together with its equivariance under variable renamings and specializations,
divisibility invariance, concrete bilinear sharpness witnesses, and irreducible minimal-degree
polynomial extraction on codimension-one Nash cells with finite-to-one coordinate projections.

All theorems use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.RealAlgebraic.additiveRatioPDE`, `PaperLib.RealAlgebraic.additiveRatioPDE_def`:
  the four-index coordinate ratio PDE differential polynomial operator.

## Main results

- `PaperLib.RealAlgebraic.rename_additiveRatioPDE`,
  `PaperLib.RealAlgebraic.aeval_sumElim_additiveRatioPDE`,
  `PaperLib.RealAlgebraic.dvd_additiveRatioPDE_of_dvd`: equivariance under variable permutations
  and slice specializations, and divisibility persistence under polynomial multiples.
- `PaperLib.RealAlgebraic.additiveRatioPDE_sum_X`,
  `PaperLib.RealAlgebraic.additiveRatioPDE_bilinear_0123`,
  `PaperLib.RealAlgebraic.additiveRatioPDE_bilinear_0213`,
  `PaperLib.RealAlgebraic.not_dvd_additiveRatioPDE_bilinear_0213`: base cases and bilinear
  sharpness witnesses showing that $F = X_0 X_1 + X_2 X_3 - 1$ does not divide
  `additiveRatioPDE 0 2 1 3 F`.
- `PaperLib.RealAlgebraic.eval_eq_zero_of_isOpen`: identity principle for real multivariate
  polynomials vanishing on a nonempty open subset of $\mathbb{R}^n$.
- `PaperLib.RealAlgebraic.exists_irreducible_vanishing_of_isNashSubmanifold`: irreducible
  minimal-degree polynomial extraction and non-degenerate gradient box for codimension-one Nash
  cells with finite-to-one $(s - 1)$-coordinate projections.

## References

* O. E. Raz, M. Sharir, and F. de Zeeuw, *The Elekes–Szabó Theorem in Four Dimensions*,
  Israel Journal of Mathematics **227**(2) (2018), 663–690.
* J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3), Vol. 36, Springer, 1998, ISBN 978-3-540-64663-1.
-/

public section

open Filter Function MvPolynomial Set Topology
open TauCeti (IsSemialgebraic)
open RealAlgebraic (IsNashDiffeomorphismOn IsNashSubmanifold isOpen_openCube openCube openCube_def
  openCube_nonempty)
open PaperLib.Geometry.RealAlgebraic

namespace PaperLib.RealAlgebraic

/-- The additive coordinate ratio PDE operator for four coordinate indices
$i_0, i_1, i_2, i_3 \in \mathrm{Fin}\,s$ applied to $F \in \mathbb{R}[X_0, \dots, X_{s-1}]$:
$$\partial_{i_3} F \cdot \big(\partial_{i_1} F \cdot \partial_{i_2}\partial_{i_0} F -
  \partial_{i_0} F \cdot \partial_{i_2}\partial_{i_1} F\big) -
  \partial_{i_2} F \cdot \big(\partial_{i_1} F \cdot \partial_{i_3}\partial_{i_0} F -
  \partial_{i_0} F \cdot \partial_{i_3}\partial_{i_1} F\big).$$
On $\{F = 0\}$ where $\partial_{i_r} F \ne 0$, its vanishing expresses
$\partial_{i_2}(\partial_{i_0} g / \partial_{i_1} g) = 0$ for the implicit function
$x_{i_3} = g(\hat{x}_{i_3})$. -/
@[expose]
noncomputable def additiveRatioPDE {s : ℕ} (i₀ i₁ i₂ i₃ : Fin s)
    (F : MvPolynomial (Fin s) ℝ) : MvPolynomial (Fin s) ℝ :=
  let F₀ := MvPolynomial.pderiv i₀ F
  let F₁ := MvPolynomial.pderiv i₁ F
  let F₂ := MvPolynomial.pderiv i₂ F
  let F₃ := MvPolynomial.pderiv i₃ F
  F₃ * (F₁ * MvPolynomial.pderiv i₂ F₀ - F₀ * MvPolynomial.pderiv i₂ F₁) -
    F₂ * (F₁ * MvPolynomial.pderiv i₃ F₀ - F₀ * MvPolynomial.pderiv i₃ F₁)

/-- Definitional equality for `PaperLib.RealAlgebraic.additiveRatioPDE`. -/
theorem additiveRatioPDE_def {s : ℕ} (i₀ i₁ i₂ i₃ : Fin s)
    (F : MvPolynomial (Fin s) ℝ) :
    additiveRatioPDE i₀ i₁ i₂ i₃ F =
      let F₀ := MvPolynomial.pderiv i₀ F
      let F₁ := MvPolynomial.pderiv i₁ F
      let F₂ := MvPolynomial.pderiv i₂ F
      let F₃ := MvPolynomial.pderiv i₃ F
      F₃ * (F₁ * MvPolynomial.pderiv i₂ F₀ - F₀ * MvPolynomial.pderiv i₂ F₁) -
        F₂ * (F₁ * MvPolynomial.pderiv i₃ F₀ - F₀ * MvPolynomial.pderiv i₃ F₁) :=
  rfl

section AdditiveRatioPDEAlgebra

/-- Equivariance of `PaperLib.RealAlgebraic.additiveRatioPDE` under coordinate permutations. -/
theorem rename_additiveRatioPDE {s t : ℕ} (e : Fin s ≃ Fin t)
    (i₀ i₁ i₂ i₃ : Fin s) (F : MvPolynomial (Fin s) ℝ) :
    MvPolynomial.rename e (additiveRatioPDE i₀ i₁ i₂ i₃ F) =
      additiveRatioPDE (e i₀) (e i₁) (e i₂) (e i₃) (MvPolynomial.rename e F) := by
  simp only [additiveRatioPDE, map_sub, map_mul, ← MvPolynomial.pderiv_rename e.injective]

/-- Commutation of `PaperLib.RealAlgebraic.additiveRatioPDE` with specializing the slice
variables `Fin m` to constants `a : Fin m → ℝ`. -/
theorem aeval_sumElim_additiveRatioPDE {m : ℕ}
    (i₀ i₁ i₂ i₃ : Fin 4) (a : Fin m → ℝ) (F : MvPolynomial (Fin 4 ⊕ Fin m) ℝ) :
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a))
        (let F₀ := MvPolynomial.pderiv (Sum.inl i₀) F
         let F₁ := MvPolynomial.pderiv (Sum.inl i₁) F
         let F₂ := MvPolynomial.pderiv (Sum.inl i₂) F
         let F₃ := MvPolynomial.pderiv (Sum.inl i₃) F
         F₃ * (F₁ * MvPolynomial.pderiv (Sum.inl i₂) F₀ -
           F₀ * MvPolynomial.pderiv (Sum.inl i₂) F₁) -
           F₂ * (F₁ * MvPolynomial.pderiv (Sum.inl i₃) F₀ -
             F₀ * MvPolynomial.pderiv (Sum.inl i₃) F₁)) =
      additiveRatioPDE i₀ i₁ i₂ i₃
        (MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ a)) F) := by
  simp only [additiveRatioPDE, map_sub, map_mul, MvPolynomial.aeval_sumElim_pderiv_inl]

/-- Divisibility persistence: if $g \mid \mathrm{additiveRatioPDE}(i_0, i_1, i_2, i_3, g)$ and
$g \mid F$, then $g \mid \mathrm{additiveRatioPDE}(i_0, i_1, i_2, i_3, F)$. -/
theorem dvd_additiveRatioPDE_of_dvd {s : ℕ} {i₀ i₁ i₂ i₃ : Fin s}
    {g F : MvPolynomial (Fin s) ℝ}
    (hg : g ∣ additiveRatioPDE i₀ i₁ i₂ i₃ g) (hdvd : g ∣ F) :
    g ∣ additiveRatioPDE i₀ i₁ i₂ i₃ F := by
  rcases hdvd with ⟨H, rfl⟩
  let I : Ideal (MvPolynomial (Fin s) ℝ) := Ideal.span {g}
  let π := Ideal.Quotient.mk I
  have hπg : π g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hp1 (r : Fin s) : π (pderiv r (g * H)) = π (pderiv r g) * π H := by
    simp only [pderiv_mul, map_add, map_mul, hπg, zero_mul, add_zero]
  have hp2 (r t : Fin s) :
      π (pderiv t (pderiv r (g * H))) =
        π (pderiv t (pderiv r g)) * π H +
          π (pderiv r g) * π (pderiv t H) +
          π (pderiv t g) * π (pderiv r H) := by
    simp only [pderiv_mul, map_add, map_mul, hπg, zero_mul, add_zero]
  have hdiff : π (additiveRatioPDE i₀ i₁ i₂ i₃ (g * H) -
      H ^ 3 * additiveRatioPDE i₀ i₁ i₂ i₃ g) = 0 := by
    simp only [additiveRatioPDE, map_sub, map_mul, map_pow, hp1, hp2]
    ring
  have hmem : additiveRatioPDE i₀ i₁ i₂ i₃ (g * H) -
      H ^ 3 * additiveRatioPDE i₀ i₁ i₂ i₃ g ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem.mp hdiff
  obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton.mp hmem
  have heq : additiveRatioPDE i₀ i₁ i₂ i₃ (g * H) =
      H ^ 3 * additiveRatioPDE i₀ i₁ i₂ i₃ g + g * Q := by
    linear_combination hQ
  rw [heq]
  exact dvd_add (dvd_mul_of_dvd_right hg _) ⟨Q, rfl⟩

/-- `additiveRatioPDE` annihilates the linear sum-zero form $\sum_{r} X_r$. -/
theorem additiveRatioPDE_sum_X {s : ℕ} (i₀ i₁ i₂ i₃ : Fin s) :
    additiveRatioPDE i₀ i₁ i₂ i₃ (∑ r : Fin s, (X r : MvPolynomial (Fin s) ℝ)) = 0 := by
  have h1 (i : Fin s) :
      pderiv i (∑ r : Fin s, (X r : MvPolynomial (Fin s) ℝ)) = 1 := by
    rw [map_sum, Finset.sum_eq_single i]
    · exact pderiv_X_self i
    · intro j _ hji
      exact pderiv_X_of_ne hji
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp [additiveRatioPDE, h1]

/-- On $F = X_0 X_1 + X_2 X_3 - 1$, `additiveRatioPDE 0 1 2 3 F = 0` identically. -/
theorem additiveRatioPDE_bilinear_0123 :
    additiveRatioPDE (0 : Fin 4) 1 2 3
      ((X 0 * X 1 + X 2 * X 3 - 1 : MvPolynomial (Fin 4) ℝ)) = 0 := by
  classical
  simp only [additiveRatioPDE, map_sub, map_add, pderiv_mul, pderiv_one, sub_zero, pderiv_X]
  simp

/-- On $F = X_0 X_1 + X_2 X_3 - 1$, `additiveRatioPDE 0 2 1 3 F = X_0 X_1 + X_2 X_3`. -/
theorem additiveRatioPDE_bilinear_0213 :
    additiveRatioPDE (0 : Fin 4) 2 1 3
      ((X 0 * X 1 + X 2 * X 3 - 1 : MvPolynomial (Fin 4) ℝ)) = X 0 * X 1 + X 2 * X 3 := by
  classical
  simp only [additiveRatioPDE, map_sub, map_add, pderiv_mul, pderiv_one, sub_zero, pderiv_X]
  simp
  ring

/-- Sharpness witness: $F = X_0 X_1 + X_2 X_3 - 1$ does not divide
`additiveRatioPDE 0 2 1 3 F`. -/
theorem not_dvd_additiveRatioPDE_bilinear_0213 :
    ¬ ((X 0 * X 1 + X 2 * X 3 - 1 : MvPolynomial (Fin 4) ℝ) ∣
      additiveRatioPDE (0 : Fin 4) 2 1 3 (X 0 * X 1 + X 2 * X 3 - 1)) := by
  rw [additiveRatioPDE_bilinear_0213]
  rintro ⟨q, hq⟩
  let x : Fin 4 → ℝ := ![1, 1, 0, 0]
  have hev := congrArg (MvPolynomial.eval x) hq
  simp [x] at hev

end AdditiveRatioPDEAlgebra

section IrreducibleExtraction

private lemma isConnected_openCube (d : ℕ) : IsConnected (openCube d) := by
  refine ⟨openCube_nonempty d, Convex.isPreconnected ?_⟩
  rw [openCube_def]
  exact convex_pi fun _ _ ↦ convex_Ioo _ _

/-- A multivariate real polynomial vanishing on a nonempty open subset of $\mathbb{R}^n$ is
identically zero. -/
theorem eval_eq_zero_of_isOpen {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) {P : MvPolynomial (Fin n) ℝ}
    (hP : ∀ y ∈ Ω, eval y P = 0) : P = 0 := by
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ y₀ hy₀
  refine MvPolynomial.funext_set (fun i ↦ Ioo (y₀ i - r) (y₀ i + r))
    (fun i ↦ Set.Ioo_infinite (by linarith)) fun y hy ↦ ?_
  apply hP y (hball ?_)
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  intro i
  have hi := hy i (Set.mem_univ i)
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith [hi.2], by linarith [hi.1]⟩

private lemma eval_comp_eq_zero_on_openCube_of_nonempty_open {s : ℕ}
    {M : Set (Fin s → ℝ)} {φ : (Fin (s - 1) → ℝ) → Fin s → ℝ}
    (hφ : IsNashDiffeomorphismOn (s - 1) (s - 1) φ (openCube (s - 1)) M)
    {U₀ : Set (Fin (s - 1) → ℝ)} (hU₀_open : IsOpen U₀) (hU₀_sub : U₀ ⊆ openCube (s - 1))
    (hU₀_ne : U₀.Nonempty) {P : MvPolynomial (Fin s) ℝ}
    (hP : ∀ u ∈ U₀, eval (φ u) P = 0) :
    ∀ u ∈ openCube (s - 1), eval (φ u) P = 0 := by
  obtain ⟨u₀, hu₀⟩ := hU₀_ne
  have han : AnalyticOnNhd ℝ (fun u ↦ eval (φ u) P) (openCube (s - 1)) :=
    (AnalyticOnNhd.eval_mvPolynomial P).comp
      (hφ.analyticOnNhd_of_isOpen (isOpen_openCube (s - 1))) (mapsTo_univ _ _)
  have hev : (fun u ↦ eval (φ u) P) =ᶠ[𝓝 u₀] 0 := by
    filter_upwards [hU₀_open.mem_nhds hu₀] with u hu
    exact hP u hu
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isConnected_openCube (s - 1)).isPreconnected (hU₀_sub hu₀) hev

private lemma exists_nonzero_vanishing_of_semialgebraicDim_lt {s : ℕ}
    {M : Set (Fin s → ℝ)} (hM_semi : IsSemialgebraic M) (hM_ne : M.Nonempty)
    (hdim : TauCeti.semialgebraicDim M < (s : WithBot ℕ∞)) :
    ∃ P : MvPolynomial (Fin s) ℝ, P ≠ 0 ∧ ∀ x ∈ M, eval x P = 0 := by
  classical
  have hint : interior M = ∅ := by
    by_contra hne
    have hne' : (interior M).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    have hs : TauCeti.semialgebraicDim (interior M) = s :=
      isOpen_interior.semialgebraicDim_eq hne'
    have hle : TauCeti.semialgebraicDim (interior M) ≤ TauCeti.semialgebraicDim M :=
      TauCeti.semialgebraicDim_mono interior_subset
    rw [hs] at hle
    exact not_lt_of_ge hle hdim
  obtain ⟨m, p, Φ, rfl⟩ := hM_semi.exists_eq_setOf_sign_eval
  let nz : Finset (Fin m) := Finset.univ.filter fun i ↦ p i ≠ 0
  refine ⟨∏ i ∈ nz, p i, Finset.prod_ne_zero_iff.mpr fun i hi ↦ (Finset.mem_filter.mp hi).2, ?_⟩
  intro x hx
  by_contra hPx
  rw [map_prod] at hPx
  have hxi : ∀ i ∈ nz, eval x (p i) ≠ 0 := by
    intro i hi hzero
    exact hPx (Finset.prod_eq_zero hi hzero)
  have hsign : ∀ i : Fin m, ∀ᶠ y in 𝓝 x,
      SignType.sign (eval y (p i)) = SignType.sign (eval x (p i)) := by
    intro i
    by_cases hp0 : p i = 0
    · filter_upwards with y
      simp [hp0]
    · have hne : eval x (p i) ≠ 0 := hxi i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp0⟩)
      have hcont : ContinuousAt (fun y ↦ eval y (p i)) x :=
        ((AnalyticOnNhd.eval_mvPolynomial (p i)) x (Set.mem_univ x)).continuousAt
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with y hy
        simp [sign_eq_neg_one_iff.mpr hlt, sign_eq_neg_one_iff.mpr hy]
      · filter_upwards [hcont.eventually (lt_mem_nhds hgt)] with y hy
        simp [sign_eq_one_iff.mpr hgt, sign_eq_one_iff.mpr hy]
  have hnhds : ∀ᶠ y in 𝓝 x, y ∈ {z | Φ fun i ↦ SignType.sign (eval z (p i))} := by
    filter_upwards [Filter.eventually_all.mpr hsign] with y hy
    change Φ fun i ↦ SignType.sign (eval y (p i))
    have hfun : (fun i ↦ SignType.sign (eval y (p i))) =
        fun i ↦ SignType.sign (eval x (p i)) := funext hy
    rw [hfun]
    exact hx
  have hxint : x ∈ interior {z | Φ fun i ↦ SignType.sign (eval z (p i))} :=
    mem_interior_iff_mem_nhds.mpr hnhds
  rw [hint] at hxint
  exact hxint

private lemma eval_update_eq_of_pderiv_eq_zero {s : ℕ} {r : Fin s}
    {F : MvPolynomial (Fin s) ℝ} (hF : pderiv r F = 0) (x : Fin s → ℝ) (t : ℝ) :
    eval (Function.update x r t) F = eval x F := by
  have hsupp : ∀ n ∈ F.support, n r = 0 := by
    intro n hn
    by_contra hr
    let m : Fin s →₀ ℕ := n - Finsupp.single r 1
    have hm : m + Finsupp.single r 1 = n := by
      ext j
      by_cases hj : j = r
      · subst hj
        simp only [m, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]
        omega
      · simp [m, Finsupp.single_eq_of_ne hj]
    have hcoeff : (pderiv r F).coeff m = F.coeff n * ((m r : ℝ) + 1) := by
      rw [MvPolynomial.coeff_pderiv, hm]
    rw [hF, AddMonoidAlgebra.coeff_zero] at hcoeff
    have hnz : ((m r : ℝ) + 1) ≠ 0 := by positivity
    have h0 : F.coeff n = 0 := mul_eq_zero.mp hcoeff.symm |>.resolve_right hnz
    exact (MvPolynomial.mem_support_iff.mp hn) h0
  refine MvPolynomial.eval₂_congr (RingHom.id _) _ _ fun {j c} hjc hcoeff ↦ ?_
  have hjne : j ≠ r := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp hjc)
      (hsupp c (MvPolynomial.mem_support_iff.mpr hcoeff))
  exact Function.update_of_ne hjne t x

private noncomputable def splitCLE {m : ℕ} (k : Fin (m + 1)) :
    ((Fin m → ℝ) × ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
  let toLin : ((Fin m → ℝ) × ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun wz ↦ k.insertNth wz.2 wz.1
      map_add' := fun a b ↦ by
        ext j
        refine k.succAboveCases (by simp) (fun i ↦ by simp) j
      map_smul' := fun c a ↦ by
        ext j
        refine k.succAboveCases (by simp) (fun i ↦ by simp) j }
  let invLin : (Fin (m + 1) → ℝ) →ₗ[ℝ] ((Fin m → ℝ) × ℝ) :=
    { toFun := fun x ↦ (k.removeNth x, x k)
      map_add' := fun a b ↦ by
        ext <;> simp [Fin.removeNth]
      map_smul' := fun c a ↦ by
        ext <;> simp [Fin.removeNth] }
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := toLin
      invFun := invLin
      left_inv := fun ⟨w, z⟩ ↦ by
        ext
        · simp [toLin, invLin, Fin.removeNth_insertNth]
        · simp [toLin, invLin]
      right_inv := fun x ↦ by
        ext j
        refine k.succAboveCases (by simp [toLin, invLin])
          (fun i ↦ by simp [toLin, invLin, Fin.removeNth_apply]) j }

private lemma splitCLE_apply_eq_update {m : ℕ} (k : Fin (m + 1))
    (x : Fin (m + 1) → ℝ) (z : ℝ) :
    splitCLE k (k.removeNth x, z) = Function.update x k z := by
  ext j
  refine k.succAboveCases (by simp [splitCLE]) (fun i ↦ ?_) j
  have hne : k.succAbove i ≠ k := Fin.succAbove_ne k i
  simp [splitCLE, Fin.removeNth_apply, hne]

private lemma local_eq_zeroLocus_of_eval_pderiv_ne_zero {s : ℕ} (hs : 1 ≤ s)
    {M M' : Set (Fin s → ℝ)} {φ : (Fin (s - 1) → ℝ) → Fin s → ℝ}
    (hφ : IsNashDiffeomorphismOn (s - 1) (s - 1) φ (openCube (s - 1)) M)
    (hM'sub : M' ⊆ M) (hM'open : ∃ U : Set (Fin s → ℝ), IsOpen U ∧ M' = M ∩ U)
    {F : MvPolynomial (Fin s) ℝ} (hFM : ∀ x ∈ M, eval x F = 0)
    {p : Fin s → ℝ} (hpM' : p ∈ M') {r₀ : Fin s}
    (hp_grad : eval p (pderiv r₀ F) ≠ 0) :
    ∃ B : Set (Fin s → ℝ), IsOpen B ∧ p ∈ B ∧
      B ∩ M' = B ∩ {x : Fin s → ℝ | eval x F = 0} := by
  classical
  obtain ⟨U, hU_open, hM'eq⟩ := hM'open
  let m : ℕ := s - 1
  have hm : m + 1 = s := by omega
  let es : Fin (m + 1) ≃ Fin s := finCongr hm
  let k : Fin (m + 1) := es.symm r₀
  let ePerm : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin s → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ es.symm).toContinuousLinearEquiv
  let Lsplit : ((Fin m → ℝ) × ℝ) ≃L[ℝ] (Fin s → ℝ) := (splitCLE k).trans ePerm
  have hLsplit_apply (wz : (Fin m → ℝ) × ℝ) (j : Fin s) :
      Lsplit wz j = splitCLE k wz (es.symm j) := rfl
  have hLsplit_symm_eq (z : ℝ) :
      Lsplit ((Lsplit.symm p).1, z) = Function.update p r₀ z := by
    ext j
    have h1 : (Lsplit.symm p).1 = k.removeNth (ePerm.symm p) := rfl
    rw [h1, hLsplit_apply, splitCLE_apply_eq_update]
    by_cases hj : j = r₀
    · subst hj
      simp [k]
    · have hne : es.symm j ≠ k := fun h ↦ hj (es.symm.injective h)
      simp [ePerm, Function.update_of_ne hj, Function.update_of_ne hne]
  let u₀_pair := hφ.bijOn.surjOn (hM'sub hpM')
  obtain ⟨u₀, hu₀, hφu₀⟩ := u₀_pair
  let w₀ := (Lsplit.symm p).1
  let z₀ := (Lsplit.symm p).2
  have hwz₀ : (w₀, z₀) = Lsplit.symm p := rfl
  let f : (Fin m → ℝ) × ℝ → ℝ := fun wz ↦ eval (Lsplit wz) F
  have hfan : AnalyticAt ℝ f (w₀, z₀) :=
    (AnalyticOnNhd.eval_mvPolynomial F (Lsplit (w₀, z₀)) (Set.mem_univ _)).comp
      (Lsplit.toContinuousLinearMap.analyticAt (w₀, z₀))
  have hf0 : f (w₀, z₀) = 0 := by
    simp only [f, hwz₀, ContinuousLinearEquiv.apply_symm_apply]
    exact hFM p (hM'sub hpM')
  have hz₀ : z₀ = p r₀ := by
    have h1 : Lsplit ((Lsplit.symm p).1, z₀) = p := Lsplit.apply_symm_apply p
    have h2 := congrFun (hLsplit_symm_eq z₀) r₀
    rw [h1, Function.update_self] at h2
    exact h2.symm
  have hderiv_z : HasDerivAt (fun z ↦ f (w₀, z)) (eval p (pderiv r₀ F)) z₀ := by
    have hline : (fun z ↦ Lsplit (w₀, z)) = fun z ↦ p + (z - z₀) • Pi.single r₀ 1 := by
      funext z
      rw [hLsplit_symm_eq]
      ext j
      by_cases hj : j = r₀
      · rw [hj, Function.update_self, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
          smul_eq_mul, mul_one, hz₀, add_sub_cancel]
      · simp [hj]
    let L_F : (Fin s → ℝ) →L[ℝ] ℝ :=
      ∑ j : Fin s, eval p (pderiv j F) • ContinuousLinearMap.proj (R := ℝ) j
    have hfl : HasFDerivAt (fun x ↦ eval x F) L_F p :=
      MvPolynomial.hasFDerivAt_eval F p
    have harg : HasDerivAt (fun z ↦ p + (z - z₀) • Pi.single r₀ 1) (Pi.single r₀ 1) z₀ := by
      have h1 : HasDerivAt (fun z : ℝ ↦ z - z₀) 1 z₀ := (hasDerivAt_id z₀).sub_const z₀
      simpa using (h1.smul_const (Pi.single r₀ (1 : ℝ))).const_add p
    have hfl' : HasFDerivAt (fun x ↦ eval x F) L_F (p + (z₀ - z₀) • Pi.single r₀ 1) := by
      simpa using hfl
    have hcomp := hfl'.comp_hasDerivAt z₀ harg
    have hval : L_F (Pi.single r₀ 1) = eval p (pderiv r₀ F) := by
      simp [L_F, Pi.single_apply]
    rw [hval] at hcomp
    convert hcomp using 1
    funext z
    simp [f, congrFun hline z]
  have hderiv_ne : deriv (fun z ↦ f (w₀, z)) z₀ ≠ 0 := by
    rw [hderiv_z.deriv]
    exact hp_grad
  obtain ⟨ψ, -, -, -, hψ_iff⟩ := hfan.exists_analyticAt_eventually_eq_zero_iff hf0 hderiv_ne
  let h : (Fin m → ℝ) → Fin m → ℝ := fun u ↦ (Lsplit.symm (φ u)).1
  have hφan : AnalyticOnNhd ℝ φ (openCube m) :=
    hφ.analyticOnNhd_of_isOpen (isOpen_openCube m)
  have hhan : AnalyticAt ℝ h u₀ :=
    (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ).analyticAt _ |>.comp
      ((Lsplit.symm.toContinuousLinearMap.analyticAt _).comp (hφan u₀ hu₀))
  have hinj_h : Function.Injective (fderiv ℝ h u₀) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hL_hfd : HasFDerivAt (fun u ↦ Lsplit.symm (φ u))
        (Lsplit.symm.toContinuousLinearMap.comp (fderiv ℝ φ u₀)) u₀ :=
      Lsplit.symm.toContinuousLinearMap.hasFDerivAt.comp u₀
        (hφan u₀ hu₀).differentiableAt.hasFDerivAt
    have hL_eq : fderiv ℝ (fun u ↦ Lsplit.symm (φ u)) u₀ =
        Lsplit.symm.toContinuousLinearMap.comp (fderiv ℝ φ u₀) :=
      hL_hfd.fderiv
    have hfst_hfd : HasFDerivAt h
        ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ).comp
          (fderiv ℝ (fun u ↦ Lsplit.symm (φ u)) u₀)) u₀ := by
      rw [hL_eq]
      exact (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ).hasFDerivAt.comp u₀ hL_hfd
    have hfst : fderiv ℝ h u₀ =
        (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ).comp
          (fderiv ℝ (fun u ↦ Lsplit.symm (φ u)) u₀) :=
      hfst_hfd.fderiv
    have hv1 : (fderiv ℝ (fun u ↦ Lsplit.symm (φ u)) u₀ v).1 = 0 := by
      have := congrArg (fun L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) ↦ L v) hfst
      simpa [hv] using this.symm
    have hzero : ∀ᶠ u in 𝓝 u₀, f (Lsplit.symm (φ u)) = 0 := by
      filter_upwards [(isOpen_openCube m).mem_nhds hu₀] with u hu
      change eval (Lsplit (Lsplit.symm (φ u))) F = 0
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact hFM (φ u) (hφ.bijOn.mapsTo hu)
    have hzero_fd : HasFDerivAt (fun u ↦ f (Lsplit.symm (φ u))) 0 u₀ :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u₀).congr_of_eventuallyEq hzero
    have hcomp_fd : HasFDerivAt (fun u ↦ f (Lsplit.symm (φ u)))
        ((fderiv ℝ f (w₀, z₀)).comp (fderiv ℝ (fun u ↦ Lsplit.symm (φ u)) u₀)) u₀ := by
      have hfd_f : HasFDerivAt f (fderiv ℝ f (w₀, z₀)) (Lsplit.symm (φ u₀)) := by
        rw [hφu₀, ← hwz₀]
        exact hfan.differentiableAt.hasFDerivAt
      exact hfd_f.comp u₀ hL_hfd.differentiableAt.hasFDerivAt
    have happly0 : (fderiv ℝ f (w₀, z₀)) (fderiv ℝ (fun u ↦ Lsplit.symm (φ u)) u₀ v) = 0 := by
      have heq := hcomp_fd.unique hzero_fd
      simpa using congrArg (fun L : (Fin m → ℝ) →L[ℝ] ℝ ↦ L v) heq
    have hv_prod : fderiv ℝ (fun u ↦ Lsplit.symm (φ u)) u₀ v =
        ((0 : Fin m → ℝ), (fderiv ℝ (fun u ↦ Lsplit.symm (φ u)) u₀ v).2) :=
      Prod.ext hv1 rfl
    have happly : fderiv ℝ f (w₀, z₀)
        ((0 : Fin m → ℝ), (fderiv ℝ (fun u ↦ Lsplit.symm (φ u)) u₀ v).2) = 0 := by
      rwa [← hv_prod]
    have hsnd_zero : (fderiv ℝ (fun u ↦ Lsplit.symm (φ u)) u₀ v).2 = 0 := by
      have hdz : HasFDerivAt (fun z ↦ f (w₀, z))
          ((fderiv ℝ f (w₀, z₀)).comp (ContinuousLinearMap.inr ℝ (Fin m → ℝ) ℝ)) z₀ :=
        hfan.differentiableAt.hasFDerivAt.comp z₀ (hasFDerivAt_prodMk_right w₀ z₀)
      have heq_dz := hdz.hasDerivAt.unique hderiv_z
      have h1 : fderiv ℝ f (w₀, z₀) ((0 : Fin m → ℝ), (1 : ℝ)) = eval p (pderiv r₀ F) := by
        simpa using heq_dz
      have hsmul : ((0 : Fin m → ℝ), (fderiv ℝ (fun u ↦ Lsplit.symm (φ u)) u₀ v).2) =
          (fderiv ℝ (fun u ↦ Lsplit.symm (φ u)) u₀ v).2 • ((0 : Fin m → ℝ), (1 : ℝ)) := by
        ext <;> simp
      have hmul : (fderiv ℝ (fun u ↦ Lsplit.symm (φ u)) u₀ v).2 *
          eval p (pderiv r₀ F) = 0 := by
        rw [← h1, ← smul_eq_mul, ← map_smul, ← hsmul]
        exact happly
      exact (mul_eq_zero.mp hmul).resolve_right hp_grad
    have hv_all : fderiv ℝ (fun u ↦ Lsplit.symm (φ u)) u₀ v = 0 := by
      rw [hv_prod, hsnd_zero]; rfl
    rw [hL_eq, ContinuousLinearMap.comp_apply] at hv_all
    have hφv : fderiv ℝ φ u₀ v = 0 := Lsplit.symm.injective (by simpa using hv_all)
    exact hφ.injective_fderiv_of_isOpen (isOpen_openCube m) hu₀ (by rw [hφv, map_zero])
  have hbij_h : Function.Bijective (fderiv ℝ h u₀) :=
    ⟨hinj_h, LinearMap.injective_iff_surjective.mp hinj_h⟩
  let L_h : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ h u₀)
      (LinearMap.ker_eq_bot.mpr hbij_h.1) (LinearMap.range_eq_top.mpr hbij_h.2)
  have hL_h : fderiv ℝ h u₀ = L_h := rfl
  have hpreU : openCube m ∩ φ ⁻¹' U ∈ 𝓝 u₀ := by
    refine Filter.inter_mem ((isOpen_openCube m).mem_nhds hu₀) ?_
    exact ((hφan u₀ hu₀).continuousAt.preimage_mem_nhds
      (hU_open.mem_nhds (by rw [hφu₀]; exact (hM'eq ▸ hpM').2)))
  obtain ⟨Θ, hΘ_coe, hu₀Θ, hΘ_sub, -, -⟩ := hhan.exists_openPartialHomeomorph hL_h hpreU
  obtain ⟨N_wz, hN_sub, hN_open, hN_mem⟩ := eventually_nhds_iff.mp hψ_iff
  have hw₀Θ : w₀ ∈ Θ.target := by
    have : Θ u₀ = w₀ := by rw [hΘ_coe]; simp [h, hφu₀, w₀]
    rw [← this]
    exact Θ.map_source hu₀Θ
  let k_map : (Fin m → ℝ) → (Fin m → ℝ) × ℝ := fun w ↦ Lsplit.symm (φ (Θ.symm w))
  have hk_cont : ContinuousAt k_map w₀ := by
    have hΘsymm_cont : ContinuousAt Θ.symm w₀ :=
      (Θ.continuousOn_symm w₀ hw₀Θ).continuousAt (Θ.open_target.mem_nhds hw₀Θ)
    have hφ_cont : ContinuousAt φ (Θ.symm w₀) := by
      have hsrc : Θ.symm w₀ ∈ openCube m := (hΘ_sub (Θ.map_target hw₀Θ)).1
      exact (hφan _ hsrc).continuousAt
    exact Lsplit.symm.continuous.continuousAt.comp (hφ_cont.comp hΘsymm_cont)
  have hk_mem : k_map w₀ ∈ N_wz := by
    have hΘu₀ : Θ.symm w₀ = u₀ := by
      have : Θ u₀ = w₀ := by rw [hΘ_coe]; simp [h, hφu₀, w₀]
      rw [← this]
      exact Θ.left_inv hu₀Θ
    simpa [k_map, hΘu₀, hφu₀, hwz₀] using hN_mem
  have hW_nhds : Θ.target ∩ k_map ⁻¹' N_wz ∈ 𝓝 w₀ :=
    Filter.inter_mem (Θ.open_target.mem_nhds hw₀Θ)
      (hk_cont.preimage_mem_nhds (hN_open.mem_nhds hk_mem))
  obtain ⟨W₀, hW₀_sub, hW₀_open, hw₀W₀⟩ := mem_nhds_iff.mp hW_nhds
  let B : Set (Fin s → ℝ) := Lsplit.symm ⁻¹' (N_wz ∩ Prod.fst ⁻¹' W₀)
  have hB_open : IsOpen B :=
    (hN_open.inter (hW₀_open.preimage continuous_fst)).preimage Lsplit.symm.continuous
  have hpB : p ∈ B := by
    change Lsplit.symm p ∈ N_wz ∧ (Lsplit.symm p).1 ∈ W₀
    exact ⟨hN_mem, hw₀W₀⟩
  refine ⟨B, hB_open, hpB, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hxB, hxM'⟩ ↦ ⟨hxB, hFM x (hM'sub hxM')⟩, fun ⟨hxB, hxF⟩ ↦ ⟨hxB, ?_⟩⟩
  obtain ⟨hxN, hxw⟩ := hxB
  have hfx : f (Lsplit.symm x) = 0 := by
    simpa [f] using hxF
  have hψx : ψ (Lsplit.symm x).1 = (Lsplit.symm x).2 := (hN_sub _ hxN).mp hfx
  let u := Θ.symm (Lsplit.symm x).1
  have hu_src : u ∈ Θ.source := Θ.map_target (hW₀_sub hxw).1
  have hu_cube : u ∈ openCube m := (hΘ_sub hu_src).1
  have hu_U : φ u ∈ U := (hΘ_sub hu_src).2
  have hφu_M' : φ u ∈ M' := by
    rw [hM'eq]
    exact ⟨hφ.bijOn.mapsTo hu_cube, hu_U⟩
  have hk_N : k_map (Lsplit.symm x).1 ∈ N_wz := (hW₀_sub hxw).2
  have hk_f0 : f (k_map (Lsplit.symm x).1) = 0 := by
    change eval (Lsplit (Lsplit.symm (φ u))) F = 0
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hFM (φ u) (hφ.bijOn.mapsTo hu_cube)
  have hk_ψ : ψ (k_map (Lsplit.symm x).1).1 = (k_map (Lsplit.symm x).1).2 :=
    (hN_sub _ hk_N).mp hk_f0
  have hk_fst : (k_map (Lsplit.symm x).1).1 = (Lsplit.symm x).1 := by
    change h (Θ.symm (Lsplit.symm x).1) = (Lsplit.symm x).1
    rw [← hΘ_coe]
    exact Θ.right_inv (hW₀_sub hxw).1
  have hk_eq : k_map (Lsplit.symm x).1 = Lsplit.symm x :=
    Prod.ext hk_fst (by rw [← hk_ψ, hk_fst, hψx])
  have hx_eq : φ u = x := Lsplit.symm.injective hk_eq
  rwa [← hx_eq]

/-- **Irreducible minimal polynomial extraction on a codimension-one Nash cell.**
Given a Nash submanifold $M \subseteq \mathbb{R}^s$ ($s \ge 1$) Nash-diffeomorphic to
$(-1, 1)^{s-1}$ via $\varphi$, and a nonempty relatively open subset $M' \subseteq M$ with
finite-to-one $(s - 1)$-coordinate projections, there exists an irreducible polynomial
$F \in \mathbb{R}[X_0, \dots, X_{s-1}]$ vanishing identically on $M$ with every partial derivative
$\partial_r F \ne 0$, together with a point $p \in M'$ and an open product neighborhood
$\prod_r W_r$ of $p$ on which $\partial_r F(p) \ne 0$ for all $r$ and $M'$ coincides with
$\{F = 0\}$. -/
theorem exists_irreducible_vanishing_of_isNashSubmanifold {s : ℕ} (hs : 1 ≤ s)
    {M M' : Set (Fin s → ℝ)} {φ : (Fin (s - 1) → ℝ) → Fin s → ℝ}
    (hM : IsNashSubmanifold (s - 1) M)
    (hφ : IsNashDiffeomorphismOn (s - 1) (s - 1) φ (openCube (s - 1)) M)
    (hM'sub : M' ⊆ M) (hM'open : ∃ U : Set (Fin s → ℝ), IsOpen U ∧ M' = M ∩ U)
    (hM'ne : M'.Nonempty) (hproj : HasFiniteToOneCoordProj s M') :
    ∃ F : MvPolynomial (Fin s) ℝ, Irreducible F ∧
      (∀ x ∈ M, MvPolynomial.eval x F = 0) ∧
      (∀ r : Fin s, MvPolynomial.pderiv r F ≠ 0) ∧
      ∃ p ∈ M', (∀ r : Fin s, MvPolynomial.eval p (MvPolynomial.pderiv r F) ≠ 0) ∧
      ∃ W : Fin s → Set ℝ, (∀ r : Fin s, IsOpen (W r) ∧ p r ∈ W r) ∧
        Set.pi Set.univ W ∩ M' = Set.pi Set.univ W ∩ {x | MvPolynomial.eval x F = 0} := by
  classical
  have hdim : TauCeti.semialgebraicDim M < (s : WithBot ℕ∞) := by
    rw [hM.semialgebraicDim_eq]
    have hlt : s - 1 < s := by omega
    exact_mod_cast hlt
  let S : Set (MvPolynomial (Fin s) ℝ) := {P | P ≠ 0 ∧ ∀ x ∈ M, eval x P = 0}
  have hS_ne : S.Nonempty :=
    exists_nonzero_vanishing_of_semialgebraicDim_lt hM.isSemialgebraic hM.nonempty hdim
  let D : Set ℕ := {d | ∃ P ∈ S, P.totalDegree = d}
  have hD_ne : D.Nonempty := let ⟨P, hP⟩ := hS_ne; ⟨P.totalDegree, P, hP, rfl⟩
  obtain ⟨F, ⟨hF_nz, hFM⟩, hF_deg⟩ := Nat.find_spec hD_ne
  have hF_min : ∀ P ∈ S, F.totalDegree ≤ P.totalDegree := fun P hP ↦ by
    rw [hF_deg]
    exact Nat.find_min' hD_ne ⟨P, hP, rfl⟩
  have hF_deg_pos : 0 < F.totalDegree := by
    by_contra h0
    have hdeg0 : F.totalDegree = 0 := Nat.eq_zero_of_not_pos h0
    have hcF : F = C (F.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    obtain ⟨x, hx⟩ := hM.nonempty
    have hc : F.coeff 0 = 0 := by
      have hxF := hFM x hx
      rw [hcF, MvPolynomial.eval_C] at hxF
      exact hxF
    exact hF_nz (by rw [hcF, hc, map_zero])
  have hF_irr : Irreducible F := by
    refine ⟨?_, fun A B hAB ↦ ?_⟩
    · rw [MvPolynomial.isUnit_iff_totalDegree_eq_zero hF_nz]
      omega
    · have hAnz : A ≠ 0 := fun h ↦ hF_nz (by simp [hAB, h])
      have hBnz : B ≠ 0 := fun h ↦ hF_nz (by simp [hAB, h])
      have hdeg_sum : F.totalDegree = A.totalDegree + B.totalDegree := by
        rw [hAB, MvPolynomial.totalDegree_mul_of_isDomain hAnz hBnz]
      by_cases hAM : ∀ x ∈ M, eval x A = 0
      · right
        have hBle := hF_min A ⟨hAnz, hAM⟩
        rw [MvPolynomial.isUnit_iff_totalDegree_eq_zero hBnz]
        omega
      · push Not at hAM
        obtain ⟨x₀, hx₀M, hx₀A⟩ := hAM
        obtain ⟨u₀, hu₀, rfl⟩ := hφ.bijOn.surjOn hx₀M
        have hAcont : ContinuousAt (fun u ↦ eval (φ u) A) u₀ :=
          ((AnalyticOnNhd.eval_mvPolynomial A (φ u₀) (Set.mem_univ _)).comp
            (hφ.analyticOnNhd_of_isOpen (isOpen_openCube (s - 1)) u₀ hu₀)).continuousAt
        have hAne_ev : ∀ᶠ u in 𝓝 u₀, eval (φ u) A ≠ 0 :=
          hAcont.eventually_ne hx₀A
        have hB_ev : openCube (s - 1) ∩ {u | eval (φ u) A ≠ 0} ∈ 𝓝 u₀ :=
          Filter.inter_mem ((isOpen_openCube (s - 1)).mem_nhds hu₀) hAne_ev
        obtain ⟨U₀, hU₀_sub, hU₀_open, hu₀U₀⟩ := mem_nhds_iff.mp hB_ev
        have hBU₀ : ∀ u ∈ U₀, eval (φ u) B = 0 := by
          intro u hu
          have hFu : eval (φ u) F = 0 := hFM (φ u) (hφ.bijOn.mapsTo (hU₀_sub hu).1)
          have hABu : eval (φ u) A * eval (φ u) B = 0 := by
            simpa [hAB, map_mul] using hFu
          exact (mul_eq_zero.mp hABu).resolve_left (hU₀_sub hu).2
        have hB_cube : ∀ u ∈ openCube (s - 1), eval (φ u) B = 0 :=
          eval_comp_eq_zero_on_openCube_of_nonempty_open hφ hU₀_open
            (hU₀_sub.trans Set.inter_subset_left) ⟨u₀, hu₀U₀⟩ hBU₀
        have hBM : ∀ x ∈ M, eval x B = 0 := by
          intro x hxM
          obtain ⟨u, hu, rfl⟩ := hφ.bijOn.surjOn hxM
          exact hB_cube u hu
        left
        have hAle := hF_min B ⟨hBnz, hBM⟩
        rw [MvPolynomial.isUnit_iff_totalDegree_eq_zero hAnz]
        omega
  have hpderiv_lt : ∀ r : Fin s, pderiv r F ≠ 0 → (pderiv r F).totalDegree < F.totalDegree := by
    intro r _
    have hle := MvPolynomial.totalDegree_pderiv_le r F
    omega
  have hpderiv_not_all_zero_open :
      ∀ {O : Set (Fin (s - 1) → ℝ)}, IsOpen O → O ⊆ openCube (s - 1) → O.Nonempty →
        ∀ r : Fin s, pderiv r F ≠ 0 → ∃ u ∈ O, eval (φ u) (pderiv r F) ≠ 0 := by
    intro O hO_open hO_sub hO_ne r hr_nz
    by_contra hvan
    push Not at hvan
    have hcube := eval_comp_eq_zero_on_openCube_of_nonempty_open hφ hO_open hO_sub hO_ne hvan
    have hrM : ∀ x ∈ M, eval x (pderiv r F) = 0 := by
      intro x hxM
      obtain ⟨u, hu, rfl⟩ := hφ.bijOn.surjOn hxM
      exact hcube u hu
    have hle := hF_min (pderiv r F) ⟨hr_nz, hrM⟩
    exact not_lt_of_ge hle (hpderiv_lt r hr_nz)
  have hexists_pderiv_nz : ∃ r₀ : Fin s, pderiv r₀ F ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have htd0 : F.totalDegree = 0 := by
      rw [MvPolynomial.totalDegree_eq_zero_iff]
      intro m hm r
      by_contra hmr
      let m' : Fin s →₀ ℕ := m - Finsupp.single r 1
      have hm' : m' + Finsupp.single r 1 = m := by
        ext j
        by_cases hj : j = r
        · subst hj
          simp only [m', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_eq_same]
          omega
        · simp [m', Finsupp.single_eq_of_ne hj]
      have hcoeff : (pderiv r F).coeff m' = F.coeff m * ((m' r : ℝ) + 1) := by
        rw [MvPolynomial.coeff_pderiv, hm']
      rw [hnone r, AddMonoidAlgebra.coeff_zero] at hcoeff
      have hnz : ((m' r : ℝ) + 1) ≠ 0 := by positivity
      exact (MvPolynomial.mem_support_iff.mp hm)
        (mul_eq_zero.mp hcoeff.symm |>.resolve_right hnz)
    omega
  obtain ⟨U, hU_open, hM'eq⟩ := hM'open
  have hφan : AnalyticOnNhd ℝ φ (openCube (s - 1)) :=
    hφ.analyticOnNhd_of_isOpen (isOpen_openCube (s - 1))
  let O₀ : Set (Fin (s - 1) → ℝ) := openCube (s - 1) ∩ φ ⁻¹' U
  have hO₀_open : IsOpen O₀ := by
    rw [isOpen_iff_forall_mem_open]
    intro u hu
    have hnhds : openCube (s - 1) ∩ φ ⁻¹' U ∈ 𝓝 u :=
      Filter.inter_mem ((isOpen_openCube (s - 1)).mem_nhds hu.1)
        ((hφan u hu.1).continuousAt.preimage_mem_nhds (hU_open.mem_nhds hu.2))
    exact mem_nhds_iff.mp hnhds
  have hO₀_ne : O₀.Nonempty := by
    obtain ⟨x, hxM'⟩ := hM'ne
    obtain ⟨u, hu_cube, hφu⟩ := hφ.bijOn.surjOn (hM'sub hxM')
    refine ⟨u, hu_cube, ?_⟩
    change φ u ∈ U
    rw [hφu]
    exact (hM'eq ▸ hxM').2
  obtain ⟨r₀, hr₀_nz⟩ := hexists_pderiv_nz
  obtain ⟨u₀, hu₀_O₀, hu₀_grad⟩ :=
    hpderiv_not_all_zero_open hO₀_open Set.inter_subset_left hO₀_ne r₀ hr₀_nz
  let p₀ := φ u₀
  have hp₀M' : p₀ ∈ M' := by
    rw [hM'eq]
    exact ⟨hφ.bijOn.mapsTo hu₀_O₀.1, hu₀_O₀.2⟩
  obtain ⟨B₀, hB₀_open, hp₀B₀, hB₀_eq⟩ :=
    local_eq_zeroLocus_of_eval_pderiv_ne_zero hs hφ hM'sub ⟨U, hU_open, hM'eq⟩ hFM hp₀M' hu₀_grad
  have hF_pderiv : ∀ r : Fin s, pderiv r F ≠ 0 := by
    intro r hzero
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hB₀_open p₀ hp₀B₀
    let I_r : Set ℝ := Ioo (p₀ r - ε) (p₀ r + ε)
    have hI_inf : I_r.Infinite := Set.Ioo_infinite (by linarith)
    have hsub_fib : Function.update p₀ r '' I_r ⊆ {x ∈ M' | ∀ i : Fin s, i ≠ r → x i = p₀ i} := by
      rintro x ⟨t, ht, rfl⟩
      have hball_mem : Function.update p₀ r t ∈ B₀ := by
        apply hball
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro j
        by_cases hj : j = r
        · subst hj
          rw [Function.update_self, Real.dist_eq, abs_sub_lt_iff]
          exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
        · simpa [Function.update_of_ne hj] using hε
      have heval0 : eval (Function.update p₀ r t) F = 0 := by
        rw [eval_update_eq_of_pderiv_eq_zero hzero]
        exact hFM p₀ (hM'sub hp₀M')
      have hxM' : Function.update p₀ r t ∈ M' := by
        have hmem : Function.update p₀ r t ∈ B₀ ∩ {x : Fin s → ℝ | eval x F = 0} :=
          ⟨hball_mem, heval0⟩
        rw [← hB₀_eq] at hmem
        exact hmem.2
      exact ⟨hxM', fun i hi ↦ Function.update_of_ne hi t p₀⟩
    have hinj : Function.Injective (Function.update p₀ r) := by
      intro t₁ t₂ ht
      simpa using congrFun ht r
    have himg_inf : (Function.update p₀ r '' I_r).Infinite := hI_inf.image hinj.injOn
    exact himg_inf ((hproj r p₀).subset hsub_fib)
  have hsimult : ∀ T : Finset (Fin s),
      ∃ O : Set (Fin (s - 1) → ℝ), IsOpen O ∧ O ⊆ O₀ ∧ O.Nonempty ∧
        ∀ u ∈ O, ∀ r ∈ T, eval (φ u) (pderiv r F) ≠ 0 := by
    intro T
    induction T using Finset.induction with
    | empty =>
      exact ⟨O₀, hO₀_open, Set.Subset.rfl, hO₀_ne, fun _ _ _ hr ↦ by simp at hr⟩
    | @insert r T _ ih =>
      obtain ⟨O, hO_open, hO_sub, hO_ne, hO_all⟩ := ih
      obtain ⟨u₁, hu₁O, hu₁_nz⟩ :=
        hpderiv_not_all_zero_open hO_open (hO_sub.trans Set.inter_subset_left) hO_ne r
          (hF_pderiv r)
      have hcont : ContinuousAt (fun u ↦ eval (φ u) (pderiv r F)) u₁ :=
        ((AnalyticOnNhd.eval_mvPolynomial (pderiv r F) (φ u₁) (Set.mem_univ _)).comp
          (hφan u₁ (hO_sub hu₁O).1)).continuousAt
      have hnhds : O ∩ {u | eval (φ u) (pderiv r F) ≠ 0} ∈ 𝓝 u₁ :=
        Filter.inter_mem (hO_open.mem_nhds hu₁O) (hcont.eventually_ne hu₁_nz)
      obtain ⟨O', hO'_sub, hO'_open, hu₁O'⟩ := mem_nhds_iff.mp hnhds
      refine ⟨O', hO'_open, hO'_sub.trans (Set.inter_subset_left.trans hO_sub), ⟨u₁, hu₁O'⟩, ?_⟩
      intro u huO' k hk
      rcases Finset.mem_insert.mp hk with rfl | hkT
      · exact (hO'_sub huO').2
      · exact hO_all u (hO'_sub huO').1 k hkT
  obtain ⟨O_fin, -, hO_fin_sub, hO_fin_ne, hO_fin_all⟩ := hsimult Finset.univ
  obtain ⟨u_fin, hu_fin⟩ := hO_fin_ne
  let p := φ u_fin
  have hpM' : p ∈ M' := by
    rw [hM'eq]
    exact ⟨hφ.bijOn.mapsTo (hO_fin_sub hu_fin).1, (hO_fin_sub hu_fin).2⟩
  have hp_grad : ∀ r : Fin s, eval p (pderiv r F) ≠ 0 :=
    fun r ↦ hO_fin_all u_fin hu_fin r (Finset.mem_univ r)
  obtain ⟨B, hB_open, hpB, hB_eq⟩ :=
    local_eq_zeroLocus_of_eval_pderiv_ne_zero hs hφ hM'sub ⟨U, hU_open, hM'eq⟩ hFM hpM'
      (hp_grad ⟨0, hs⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hB_open p hpB
  let W : Fin s → Set ℝ := fun r ↦ Ioo (p r - ε) (p r + ε)
  have hW_pi : Set.pi Set.univ W ⊆ B := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro r
    have hr := hx r (Set.mem_univ r)
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  refine ⟨F, hF_irr, hFM, hF_pderiv, p, hpM', hp_grad, W,
    fun r ↦ ⟨isOpen_Ioo, ⟨by linarith, by linarith⟩⟩, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hxW, hxM'⟩
    have hxB : x ∈ B ∩ M' := ⟨hW_pi hxW, hxM'⟩
    rw [hB_eq] at hxB
    exact ⟨hxW, hxB.2⟩
  · rintro ⟨hxW, hxF⟩
    have hxB : x ∈ B ∩ {x : Fin s → ℝ | eval x F = 0} := ⟨hW_pi hxW, hxF⟩
    rw [← hB_eq] at hxB
    exact ⟨hxW, hxB.2⟩

end IrreducibleExtraction

end PaperLib.RealAlgebraic


module

public import PaperLib.NumberTheory.ModularForms.QuasiModular

import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Iterated Serre Derivatives and Modular Differential Operators

This module develops iterated Ramanujan–Serre covariant derivatives $\partial_\kappa^n$ on the
Poincaré upper half-plane $\mathbb{H}$, their formal $q$-expansion counterparts
$\widehat{\partial}_\kappa^n$ on $\mathbb{C}\llbracket q \rrbracket$, and level-one modular
differential operators $L = \sum_{k=0}^{r+1} B_{m + 2k}\,\partial_{w - r}^{r + 1 - k}$ together
with the automorphic slash invariance of their holomorphic solution spaces and quasimodular image
bounds, proved completely under standard Lean axioms.

## Main definitions

- `PaperLib.Derivative.iteratedSerreDerivative`: $n$-th iterated Ramanujan–Serre derivative
  $\partial_\kappa^n$ on $\mathbb{H} \to \mathbb{C}$.
- `PaperLib.PowerSeries.qEulerDeriv`, `PaperLib.PowerSeries.qEulerDerivLinearMap`,
  `PaperLib.PowerSeries.qSerreDeriv`, `PaperLib.PowerSeries.qSerreDerivLinearMap`,
  `PaperLib.PowerSeries.iteratedQSerreDeriv`,
  `PaperLib.PowerSeries.iteratedQSerreDerivLinearMap`: formal $q$-coordinate Euler and Serre
  derivations on $\mathbb{C}\llbracket q \rrbracket$.
- `PaperLib.ModularForm.eisensteinLowWeight`: normalized Eisenstein forms $E_4, E_6, E_8, E_{10}$.
- `PaperLib.ModularForm.ModularDiffOperator`, `PaperLib.ModularForm.ModularDiffOperator.eval`,
  `PaperLib.ModularForm.ModularDiffOperator.formalLinearMap`,
  `PaperLib.ModularForm.ModularDiffOperator.IsNormalized`,
  `PaperLib.ModularForm.ModularDiffOperator.solSpace`,
  `PaperLib.ModularForm.ModularDiffOperator.mkNormalized`,
  `PaperLib.ModularForm.ModularDiffOperator.eisensteinNormalized`: modular differential operators,
  formal counterparts, normalized Eisenstein operators, and automorphic solution spaces.

## Main results

- `PaperLib.Derivative.iteratedSerreDerivative_add_left`,
  `PaperLib.Derivative.iteratedSerreDerivative_mdifferentiable`,
  `PaperLib.Derivative.periodic_iteratedSerreDerivative_comp_ofComplex`,
  `PaperLib.Derivative.isBoundedAtImInfty_iteratedSerreDerivative`,
  `PaperLib.Derivative.iteratedSerreDerivative_slash_equivariant`,
  `PaperLib.Derivative.iteratedSerreDerivative_mem_quasiModularSubmodule`: regularity, slash
  equivariance, and depth-preserving quasimodular closure for $\partial_\kappa^n$.
- `PaperLib.ModularForm.mdifferentiable_of_mem_quasiModularSubmodule_top`,
  `PaperLib.ModularForm.periodic_comp_ofComplex_of_mem_quasiModularSubmodule_top`,
  `PaperLib.ModularForm.isBoundedAtImInfty_of_mem_quasiModularSubmodule_top`,
  `PaperLib.ModularForm.analyticAt_cuspFunction_of_mem_quasiModularSubmodule_top`,
  `PaperLib.ModularForm.qExpansion_eq_zero_iff_of_mem_quasiModularSubmodule_top`: level-one
  quasimodular regularity, cusp analyticity, and $q$-expansion injectivity.
- `PaperLib.PowerSeries.qExpansion_serreDerivative`,
  `PaperLib.PowerSeries.qExpansion_iteratedSerreDerivative`,
  `PaperLib.ModularForm.ModularDiffOperator.qExpansion_apply`: compatibility of Serre derivatives
  and modular differential operators with width-$1$ $q$-expansions.
- `PaperLib.ModularForm.ModularDiffOperator.apply_slash`,
  `PaperLib.ModularForm.ModularDiffOperator.slash_mem_solSpace`,
  `PaperLib.ModularForm.ModularDiffOperator.apply_mem_quasiModularSubmodule`,
  `PaperLib.ModularForm.E₆_sub_E2_mul_E₄_mem_solSpace`: slash invariance of $\mathrm{Sol}(L)$,
  quasimodular image bounds, and the extremal weight-$6$ depth-$1$ solution $E_6 - E_2 E_4$.

## References

- M. Kaneko and D. Zagier, *A Generalized Jacobi Theta Function and Quasimodular Forms*,
  in *The Moduli Space of Curves*, Birkhäuser, 1995, DOI:10.1007/978-1-4612-4264-2_6.
- M. Kaneko and M. Koike, *On Modular Forms Arising from a Differential Equation of Hypergeometric
  Type*, Ramanujan J. 7 (2003), DOI:10.1023/a:1026291027692.
- J. H. Bruinier, G. van der Geer, G. Harder, and D. Zagier, *The 1-2-3 of Modular Forms*,
  Springer, 2008, DOI:10.1007/978-3-540-74119-0.
-/

public noncomputable section

open UpperHalfPlane hiding I
open Real Complex Matrix.SpecialLinearGroup ModularGroup EisensteinSeries
open scoped Manifold MatrixGroups ModularForm Topology

namespace PaperLib

/-! ### 1. Iterated Serre Derivatives on the Upper Half-Plane -/

namespace Derivative

open _root_.Derivative

/-- The $n$-th iterated Ramanujan–Serre covariant derivative $\partial_\kappa^n f$ on $\mathbb{H}$,
defined recursively by $\partial_\kappa^0 f = f$ and
$\partial_\kappa^{n+1} f = \partial_{\kappa + 2n}(\partial_\kappa^n f)$. -/
def iteratedSerreDerivative : ℕ → ℂ → (ℍ → ℂ) → (ℍ → ℂ)
  | 0, _, f => f
  | n + 1, κ, f => serreDerivative (κ + 2 * (n : ℂ)) (iteratedSerreDerivative n κ f)

/-- At order $0$, `PaperLib.Derivative.iteratedSerreDerivative` is the identity on
$\mathbb{H} \to \mathbb{C}$. -/
@[simp, grind =] theorem iteratedSerreDerivative_zero (κ : ℂ) (f : ℍ → ℂ) :
    iteratedSerreDerivative 0 κ f = f := (rfl)

/-- Step recurrence $\partial_\kappa^{n+1} f = \partial_{\kappa + 2n}(\partial_\kappa^n f)$. -/
@[simp, grind =] theorem iteratedSerreDerivative_succ (n : ℕ) (κ : ℂ) (f : ℍ → ℂ) :
    iteratedSerreDerivative (n + 1) κ f =
      serreDerivative (κ + 2 * (n : ℂ)) (iteratedSerreDerivative n κ f) := (rfl)

/-- At order $1$, `PaperLib.Derivative.iteratedSerreDerivative` coincides with
`Derivative.serreDerivative`. -/
theorem iteratedSerreDerivative_one (κ : ℂ) (f : ℍ → ℂ) :
    iteratedSerreDerivative 1 κ f = serreDerivative κ f := by simp

/-- Addition law $\partial_\kappa^{m + n} f = \partial_{\kappa + 2m}^n(\partial_\kappa^m f)$ for
iterated Serre derivatives. -/
theorem iteratedSerreDerivative_add_left (m n : ℕ) (κ : ℂ) (f : ℍ → ℂ) :
    iteratedSerreDerivative (m + n) κ f =
      iteratedSerreDerivative n (κ + 2 * (m : ℂ)) (iteratedSerreDerivative m κ f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, iteratedSerreDerivative_succ, ih, iteratedSerreDerivative_succ,
      show κ + 2 * ((m + n : ℕ) : ℂ) = κ + 2 * (m : ℂ) + 2 * (n : ℂ) by push_cast; ring]

/-- Iterated Serre differentiation preserves holomorphy (`MDiff`) on $\mathbb{H}$. -/
theorem iteratedSerreDerivative_mdifferentiable (n : ℕ) (κ : ℂ) {f : ℍ → ℂ} (hf : MDiff f) :
    MDiff (iteratedSerreDerivative n κ f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact serreDerivative_mdifferentiable _ ih

private lemma serreDerivative_zero_right (κ : ℂ) : serreDerivative κ 0 = 0 := by
  ext τ; have h0 : D (0 : ℍ → ℂ) = 0 := normalizedDerivOfComplex_const 0
  simp [serreDerivative_apply, h0]

/-- Every iterated Serre derivative maps the zero function to zero. -/
@[simp, grind =] theorem iteratedSerreDerivative_zero_right (n : ℕ) (κ : ℂ) :
    iteratedSerreDerivative n κ 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iteratedSerreDerivative_succ, ih, serreDerivative_zero_right]

/-- Additivity of `PaperLib.Derivative.iteratedSerreDerivative` on holomorphic functions. -/
theorem iteratedSerreDerivative_add (n : ℕ) (κ : ℂ) {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g) :
    iteratedSerreDerivative n κ (f + g) =
      iteratedSerreDerivative n κ f + iteratedSerreDerivative n κ g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedSerreDerivative_succ, ih, serreDerivative_add _
      (iteratedSerreDerivative_mdifferentiable n κ hf)
      (iteratedSerreDerivative_mdifferentiable n κ hg),
      iteratedSerreDerivative_succ, iteratedSerreDerivative_succ]

/-- Subtraction linearity of `PaperLib.Derivative.iteratedSerreDerivative` on holomorphic
functions. -/
theorem iteratedSerreDerivative_sub (n : ℕ) (κ : ℂ) {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g) :
    iteratedSerreDerivative n κ (f - g) =
      iteratedSerreDerivative n κ f - iteratedSerreDerivative n κ g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedSerreDerivative_succ, ih, serreDerivative_sub _
      (iteratedSerreDerivative_mdifferentiable n κ hf)
      (iteratedSerreDerivative_mdifferentiable n κ hg),
      iteratedSerreDerivative_succ, iteratedSerreDerivative_succ]

/-- Complex scalar linearity of `PaperLib.Derivative.iteratedSerreDerivative` on holomorphic
functions. -/
theorem iteratedSerreDerivative_smul (n : ℕ) (κ c : ℂ) {f : ℍ → ℂ} (hf : MDiff f) :
    iteratedSerreDerivative n κ (c • f) = c • iteratedSerreDerivative n κ f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedSerreDerivative_succ, ih,
      serreDerivative_smul _ c (iteratedSerreDerivative_mdifferentiable n κ hf),
      iteratedSerreDerivative_succ]

/-- Negation linearity of `PaperLib.Derivative.iteratedSerreDerivative` on holomorphic
functions. -/
theorem iteratedSerreDerivative_neg (n : ℕ) (κ : ℂ) {f : ℍ → ℂ} (hf : MDiff f) :
    iteratedSerreDerivative n κ (-f) = -iteratedSerreDerivative n κ f := by
  rw [show -f = (-1 : ℂ) • f by ext; simp, iteratedSerreDerivative_smul n κ (-1) hf]
  ext; simp

/-- Finite-sum linearity of `PaperLib.Derivative.iteratedSerreDerivative` on holomorphic
summands. -/
theorem iteratedSerreDerivative_finset_sum {ι : Type*} (n : ℕ) (κ : ℂ) (s : Finset ι)
    {f : ι → ℍ → ℂ} (hf : ∀ i ∈ s, MDiff (f i)) :
    iteratedSerreDerivative n κ (∑ i ∈ s, f i) = ∑ i ∈ s, iteratedSerreDerivative n κ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat iht =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat,
      iteratedSerreDerivative_add n κ (hf a (Finset.mem_insert_self a t))
        (MDifferentiable.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      iht (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma vadd_one_eq_of_periodic {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1) (τ : ℍ) :
    f ((1 : ℝ) +ᵥ τ) = f τ := by
  have h1 : f ((1 : ℝ) +ᵥ τ) = (f ∘ UpperHalfPlane.ofComplex) ((τ : ℂ) + 1) := by
    rw [Function.comp_apply, show (τ : ℂ) + 1 = (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) by
      rw [UpperHalfPlane.coe_vadd, Complex.ofReal_one, add_comm], UpperHalfPlane.ofComplex_apply]
  rw [h1, hfper (τ : ℂ), Function.comp_apply, UpperHalfPlane.ofComplex_apply]

private lemma periodic_serreDerivative_comp_ofComplex (κ : ℂ) {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1) (hf : MDiff f) :
    Function.Periodic (serreDerivative κ f ∘ UpperHalfPlane.ofComplex) 1 := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  have hfT : f ∣[(0 : ℤ)] ModularGroup.T = f := by
    ext z; rw [_root_.ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_smul]
    simpa [ModularGroup.denom_apply] using vadd_one_eq_of_periodic hfper z
  have hDT := congrFun (normalizedDerivOfComplex_SL_slash (k := 0) hf (γ := ModularGroup.T)) τ
  rw [hfT] at hDT
  have hD_vadd : D f ((1 : ℝ) +ᵥ τ) = D f τ := by
    have hDT' := hDT.symm
    rw [Pi.sub_apply, _root_.ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_smul] at hDT'
    simpa [ModularGroup.denom_apply] using hDT'
  have hE2_vadd : EisensteinSeries.E2 ((1 : ℝ) +ᵥ τ) = EisensteinSeries.E2 τ := by
    rw [← UpperHalfPlane.modular_T_smul, EisensteinSeries.E2_T_smul]
  simp only [serreDerivative_apply, hD_vadd, hE2_vadd, vadd_one_eq_of_periodic hfper τ]

/-- Iterated Serre differentiation preserves $1$-periodicity on holomorphic functions on
$\mathbb{H}$. -/
theorem periodic_iteratedSerreDerivative_comp_ofComplex (n : ℕ) (κ : ℂ) {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1) (hf : MDiff f) :
    Function.Periodic (iteratedSerreDerivative n κ f ∘ UpperHalfPlane.ofComplex) 1 := by
  induction n with
  | zero => exact hfper
  | succ n ih =>
    exact periodic_serreDerivative_comp_ofComplex _ ih
      (iteratedSerreDerivative_mdifferentiable n κ hf)

/-- Iterated Serre differentiation preserves boundedness as $\mathrm{Im}(\tau) \to \infty$ for
holomorphic functions on $\mathbb{H}$. -/
theorem isBoundedAtImInfty_iteratedSerreDerivative (n : ℕ) (κ : ℂ) {f : ℍ → ℂ}
    (hf : MDiff f) (hb : UpperHalfPlane.IsBoundedAtImInfty f) :
    UpperHalfPlane.IsBoundedAtImInfty (iteratedSerreDerivative n κ f) := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    exact isBoundedAtImInfty_serreDerivative _
      (iteratedSerreDerivative_mdifferentiable n κ hf) ih

/-- Exact $\mathrm{SL}_2(\mathbb{Z})$ slash equivariance
$\partial_k^n(f \mid_k \gamma) = (\partial_k^n f) \mid_{k + 2n} \gamma$ for holomorphic
$f : \mathbb{H} \to \mathbb{C}$. -/
theorem iteratedSerreDerivative_slash_equivariant {k : ℤ} {f : ℍ → ℂ} (hf : MDiff f)
    (n : ℕ) (γ : SL(2, ℤ)) :
    iteratedSerreDerivative n k (f ∣[k] γ) =
      (iteratedSerreDerivative n k f) ∣[k + 2 * (n : ℤ)] γ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedSerreDerivative_succ, ih,
      show (k : ℂ) + 2 * (n : ℂ) = ((k + 2 * (n : ℤ) : ℤ) : ℂ) by push_cast; ring,
      ← serreDerivative_slash_equivariant (k := k + 2 * (n : ℤ))
        (iteratedSerreDerivative_mdifferentiable n k hf) (γ := γ),
      iteratedSerreDerivative_succ,
      show (k + 2 * (n : ℤ)) + 2 = k + 2 * ((n + 1 : ℕ) : ℤ) by omega]
    congr 2; push_cast; ring

/-- Depth-preserving quasimodular closure: $\partial_{w - p}^n$ maps
$\widetilde{M}_w^{\le p}(\Gamma)$ into $\widetilde{M}_{w + 2n}^{\le p}(\Gamma)$. -/
theorem iteratedSerreDerivative_mem_quasiModularSubmodule {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {p : ℕ}
    {f : ℍ → ℂ} (hf : f ∈ _root_.ModularForm.quasiModularSubmodule Γ w p) (n : ℕ) :
    iteratedSerreDerivative n (w - (p : ℤ)) f ∈
      _root_.ModularForm.quasiModularSubmodule Γ (w + 2 * (n : ℤ)) p := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [iteratedSerreDerivative_succ,
      show (w : ℂ) - (p : ℤ) + 2 * (n : ℂ) = ((w + 2 * (n : ℤ) : ℤ) : ℂ) - (p : ℤ) by
        push_cast; ring,
      show w + 2 * ((n + 1 : ℕ) : ℤ) = (w + 2 * (n : ℤ)) + 2 by omega]
    exact _root_.ModularForm.serreDerivative_mem_quasiModularSubmodule ih

end Derivative

/-! ### 2. Level-One Quasimodular Regularity and $q$-Expansions -/

namespace ModularForm

open _root_.ModularForm

/-- Every level-one quasimodular form $f \in \widetilde{M}_w^{\le p}(\mathrm{SL}_2(\mathbb{Z}))$
is holomorphic on $\mathbb{H}$. -/
theorem mdifferentiable_of_mem_quasiModularSubmodule_top {w : ℤ} {p : ℕ} {f : ℍ → ℂ}
    (hf : f ∈ quasiModularSubmodule ⊤ w p) : MDiff f := by
  obtain ⟨F, hF⟩ := mem_quasiModularSubmodule_iff.mp hf
  have h0 := (isQuasiModularWitness_iff.mp hF).1 0
  rwa [hF.apply_zero] at h0

private lemma slAutomorphicDefect_T : slAutomorphicDefect ModularGroup.T = 0 := by
  rw [slAutomorphicDefect_eq_smul_D2, EisensteinSeries.D2_T, smul_zero]

/-- Every level-one quasimodular form $f \in \widetilde{M}_w^{\le p}(\mathrm{SL}_2(\mathbb{Z}))$
is $1$-periodic when pulled back to $\mathbb{C}$ via `UpperHalfPlane.ofComplex`. -/
theorem periodic_comp_ofComplex_of_mem_quasiModularSubmodule_top {w : ℤ} {p : ℕ} {f : ℍ → ℂ}
    (hf : f ∈ quasiModularSubmodule ⊤ w p) :
    Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1 := by
  obtain ⟨F, hF⟩ := mem_quasiModularSubmodule_iff.mp hf
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  have hT := (isQuasiModularWitness_iff.mp hF).2.2 ModularGroup.T (Subgroup.mem_top _) τ
  rw [Fin.sum_univ_succ, hF.apply_zero] at hT
  have htail : ∑ i : Fin p,
      F i.succ τ * slAutomorphicDefect ModularGroup.T τ ^ (i.succ : ℕ) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [slAutomorphicDefect_T]; simp
  rw [htail, add_zero, Fin.val_zero, pow_zero, mul_one, SL_slash_apply,
    UpperHalfPlane.modular_T_smul] at hT
  simpa [ModularGroup.denom_apply] using hT

/-- Every level-one quasimodular form $f \in \widetilde{M}_w^{\le p}(\mathrm{SL}_2(\mathbb{Z}))$
is bounded as $\mathrm{Im}(\tau) \to \infty$. -/
theorem isBoundedAtImInfty_of_mem_quasiModularSubmodule_top {w : ℤ} {p : ℕ} {f : ℍ → ℂ}
    (hf : f ∈ quasiModularSubmodule ⊤ w p) : UpperHalfPlane.IsBoundedAtImInfty f := by
  obtain ⟨F, hF⟩ := mem_quasiModularSubmodule_iff.mp hf
  have hcusp : IsCusp OnePoint.infty ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) := by
    rw [← MonoidHom.range_eq_map (mapGL ℝ)]
    exact Subgroup.isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_SL
  have hb := (isQuasiModularWitness_iff.mp hF).2.1 0 hcusp
  rw [hF.apply_zero] at hb
  exact OnePoint.isBoundedAt_infty_iff.mp hb

/-- The width-$1$ cusp function of any level-one quasimodular form
$f \in \widetilde{M}_w^{\le p}(\mathrm{SL}_2(\mathbb{Z}))$ is analytic at $q = 0$. -/
theorem analyticAt_cuspFunction_of_mem_quasiModularSubmodule_top {w : ℤ} {p : ℕ} {f : ℍ → ℂ}
    (hf : f ∈ quasiModularSubmodule ⊤ w p) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 f) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
    (periodic_comp_ofComplex_of_mem_quasiModularSubmodule_top hf)
    (mdifferentiable_of_mem_quasiModularSubmodule_top hf)
    (isBoundedAtImInfty_of_mem_quasiModularSubmodule_top hf)

/-- A level-one quasimodular form $f \in \widetilde{M}_w^{\le p}(\mathrm{SL}_2(\mathbb{Z}))$ has
zero $q$-expansion if and only if $f = 0$. -/
theorem qExpansion_eq_zero_iff_of_mem_quasiModularSubmodule_top {w : ℤ} {p : ℕ} {f : ℍ → ℂ}
    (hf : f ∈ quasiModularSubmodule ⊤ w p) :
    UpperHalfPlane.qExpansion 1 f = 0 ↔ f = 0 :=
  UpperHalfPlane.qExpansion_eq_zero_iff one_pos
    (periodic_comp_ofComplex_of_mem_quasiModularSubmodule_top hf)
    (mdifferentiable_of_mem_quasiModularSubmodule_top hf)
    (isBoundedAtImInfty_of_mem_quasiModularSubmodule_top hf)

end ModularForm

/-! ### 3. Formal $q$-Coordinate Euler and Serre Derivatives -/

namespace PowerSeries

open _root_.PowerSeries

/-- The formal $q$-Euler derivation $q \frac{d}{dq} P = X \cdot P'$ on
$\mathbb{C}\llbracket q \rrbracket$. -/
def qEulerDeriv (P : _root_.PowerSeries ℂ) : _root_.PowerSeries ℂ :=
  _root_.PowerSeries.X * _root_.PowerSeries.derivative P

/-- The $m$-th coefficient of $q \frac{d}{dq} P$ equals $m \cdot c_m$. -/
@[simp, grind =] theorem coeff_qEulerDeriv (P : _root_.PowerSeries ℂ) (m : ℕ) :
    (qEulerDeriv P).coeff m = (m : ℂ) * P.coeff m := by
  rcases m with _ | k
  · simp [qEulerDeriv]
  · simp only [qEulerDeriv, _root_.PowerSeries.coeff_succ_X_mul,
      _root_.PowerSeries.coeff_derivative]
    push_cast; ring

/-- `PaperLib.PowerSeries.qEulerDeriv` bundled as a $\mathbb{C}$-linear endomorphism of
$\mathbb{C}\llbracket q \rrbracket$. -/
def qEulerDerivLinearMap : _root_.PowerSeries ℂ →ₗ[ℂ] _root_.PowerSeries ℂ where
  toFun := qEulerDeriv
  map_add' P Q := by ext m; simp [mul_add]
  map_smul' c P := by ext m; simp [mul_left_comm]

/-- Evaluation of `PaperLib.PowerSeries.qEulerDerivLinearMap` coincides with
`PaperLib.PowerSeries.qEulerDeriv`. -/
@[simp, grind =] theorem qEulerDerivLinearMap_apply (P : _root_.PowerSeries ℂ) :
    qEulerDerivLinearMap P = qEulerDeriv P := (rfl)

@[simp, grind =] theorem qEulerDeriv_zero : qEulerDeriv 0 = 0 := qEulerDerivLinearMap.map_zero

@[simp, grind =] theorem qEulerDeriv_add (P Q : _root_.PowerSeries ℂ) :
    qEulerDeriv (P + Q) = qEulerDeriv P + qEulerDeriv Q := qEulerDerivLinearMap.map_add P Q

@[simp, grind =] theorem qEulerDeriv_sub (P Q : _root_.PowerSeries ℂ) :
    qEulerDeriv (P - Q) = qEulerDeriv P - qEulerDeriv Q := qEulerDerivLinearMap.map_sub P Q

@[simp, grind =] theorem qEulerDeriv_smul (c : ℂ) (P : _root_.PowerSeries ℂ) :
    qEulerDeriv (c • P) = c • qEulerDeriv P := qEulerDerivLinearMap.map_smul c P

/-- The formal Serre differential
$\widehat{\partial}_\kappa P = q \frac{d}{dq} P - \frac{\kappa}{12} E_2(q) P$ on
$\mathbb{C}\llbracket q \rrbracket$. -/
def qSerreDeriv (κ : ℂ) (P : _root_.PowerSeries ℂ) : _root_.PowerSeries ℂ :=
  qEulerDeriv P - (κ * 12⁻¹) • (UpperHalfPlane.qExpansion 1 EisensteinSeries.E2 * P)

/-- At weight $0$, `PaperLib.PowerSeries.qSerreDeriv 0` coincides with
`PaperLib.PowerSeries.qEulerDeriv`. -/
@[simp, grind =] theorem qSerreDeriv_zero_left (P : _root_.PowerSeries ℂ) :
    qSerreDeriv 0 P = qEulerDeriv P := by
  simp [qSerreDeriv]

/-- `PaperLib.PowerSeries.qSerreDeriv κ` bundled as a $\mathbb{C}$-linear endomorphism of
$\mathbb{C}\llbracket q \rrbracket$. -/
def qSerreDerivLinearMap (κ : ℂ) : _root_.PowerSeries ℂ →ₗ[ℂ] _root_.PowerSeries ℂ where
  toFun := qSerreDeriv κ
  map_add' P Q := by simp only [qSerreDeriv, qEulerDeriv_add, mul_add, smul_add]; abel
  map_smul' c P := by
    simp only [qSerreDeriv, qEulerDeriv_smul, mul_smul_comm, RingHom.id_apply, smul_sub]
    rw [smul_comm]

/-- Evaluation of `PaperLib.PowerSeries.qSerreDerivLinearMap` coincides with
`PaperLib.PowerSeries.qSerreDeriv`. -/
@[simp, grind =] theorem qSerreDerivLinearMap_apply (κ : ℂ) (P : _root_.PowerSeries ℂ) :
    qSerreDerivLinearMap κ P = qSerreDeriv κ P := (rfl)

@[simp, grind =] theorem qSerreDeriv_zero (κ : ℂ) : qSerreDeriv κ 0 = 0 :=
  (qSerreDerivLinearMap κ).map_zero

@[simp, grind =] theorem qSerreDeriv_add (κ : ℂ) (P Q : _root_.PowerSeries ℂ) :
    qSerreDeriv κ (P + Q) = qSerreDeriv κ P + qSerreDeriv κ Q :=
  (qSerreDerivLinearMap κ).map_add P Q

@[simp, grind =] theorem qSerreDeriv_sub (κ : ℂ) (P Q : _root_.PowerSeries ℂ) :
    qSerreDeriv κ (P - Q) = qSerreDeriv κ P - qSerreDeriv κ Q :=
  (qSerreDerivLinearMap κ).map_sub P Q

@[simp, grind =] theorem qSerreDeriv_smul (κ c : ℂ) (P : _root_.PowerSeries ℂ) :
    qSerreDeriv κ (c • P) = c • qSerreDeriv κ P := (qSerreDerivLinearMap κ).map_smul c P

/-- The $n$-th iterated formal Serre differential $\widehat{\partial}_\kappa^n P$ on
$\mathbb{C}\llbracket q \rrbracket$, defined recursively by $\widehat{\partial}_\kappa^0 P = P$
and $\widehat{\partial}_\kappa^{n+1} P =
\widehat{\partial}_{\kappa + 2n}(\widehat{\partial}_\kappa^n P)$. -/
def iteratedQSerreDeriv : ℕ → ℂ → _root_.PowerSeries ℂ → _root_.PowerSeries ℂ
  | 0, _, P => P
  | n + 1, κ, P => qSerreDeriv (κ + 2 * (n : ℂ)) (iteratedQSerreDeriv n κ P)

@[simp, grind =] theorem iteratedQSerreDeriv_zero (κ : ℂ) (P : _root_.PowerSeries ℂ) :
    iteratedQSerreDeriv 0 κ P = P := (rfl)

@[simp, grind =] theorem iteratedQSerreDeriv_succ (n : ℕ) (κ : ℂ) (P : _root_.PowerSeries ℂ) :
    iteratedQSerreDeriv (n + 1) κ P =
      qSerreDeriv (κ + 2 * (n : ℂ)) (iteratedQSerreDeriv n κ P) := (rfl)

/-- At order $1$, `PaperLib.PowerSeries.iteratedQSerreDeriv` coincides with
`PaperLib.PowerSeries.qSerreDeriv`. -/
theorem iteratedQSerreDeriv_one (κ : ℂ) (P : _root_.PowerSeries ℂ) :
    iteratedQSerreDeriv 1 κ P = qSerreDeriv κ P := by simp

/-- Addition law $\widehat{\partial}_\kappa^{m + n} P =
\widehat{\partial}_{\kappa + 2m}^n(\widehat{\partial}_\kappa^m P)$ on formal power series. -/
theorem iteratedQSerreDeriv_add_left (m n : ℕ) (κ : ℂ) (P : _root_.PowerSeries ℂ) :
    iteratedQSerreDeriv (m + n) κ P =
      iteratedQSerreDeriv n (κ + 2 * (m : ℂ)) (iteratedQSerreDeriv m κ P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, iteratedQSerreDeriv_succ, ih, iteratedQSerreDeriv_succ,
      show κ + 2 * ((m + n : ℕ) : ℂ) = κ + 2 * (m : ℂ) + 2 * (n : ℂ) by push_cast; ring]

/-- `PaperLib.PowerSeries.iteratedQSerreDeriv n κ` bundled as a $\mathbb{C}$-linear endomorphism
of $\mathbb{C}\llbracket q \rrbracket$. -/
def iteratedQSerreDerivLinearMap (n : ℕ) (κ : ℂ) :
    _root_.PowerSeries ℂ →ₗ[ℂ] _root_.PowerSeries ℂ where
  toFun := iteratedQSerreDeriv n κ
  map_add' P Q := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [iteratedQSerreDeriv_succ, ih, qSerreDeriv_add]
  map_smul' c P := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [iteratedQSerreDeriv_succ, ih, RingHom.id_apply, qSerreDeriv_smul]

/-- Evaluation of `PaperLib.PowerSeries.iteratedQSerreDerivLinearMap` coincides with
`PaperLib.PowerSeries.iteratedQSerreDeriv`. -/
@[simp, grind =] theorem iteratedQSerreDerivLinearMap_apply (n : ℕ) (κ : ℂ)
    (P : _root_.PowerSeries ℂ) :
    iteratedQSerreDerivLinearMap n κ P = iteratedQSerreDeriv n κ P := (rfl)

@[simp, grind =] theorem iteratedQSerreDeriv_zero_right (n : ℕ) (κ : ℂ) :
    iteratedQSerreDeriv n κ 0 = 0 := (iteratedQSerreDerivLinearMap n κ).map_zero

@[simp, grind =] theorem iteratedQSerreDeriv_add (n : ℕ) (κ : ℂ) (P Q : _root_.PowerSeries ℂ) :
    iteratedQSerreDeriv n κ (P + Q) = iteratedQSerreDeriv n κ P + iteratedQSerreDeriv n κ Q :=
  (iteratedQSerreDerivLinearMap n κ).map_add P Q

@[simp, grind =] theorem iteratedQSerreDeriv_sub (n : ℕ) (κ : ℂ) (P Q : _root_.PowerSeries ℂ) :
    iteratedQSerreDeriv n κ (P - Q) = iteratedQSerreDeriv n κ P - iteratedQSerreDeriv n κ Q :=
  (iteratedQSerreDerivLinearMap n κ).map_sub P Q

@[simp, grind =] theorem iteratedQSerreDeriv_smul (n : ℕ) (κ c : ℂ) (P : _root_.PowerSeries ℂ) :
    iteratedQSerreDeriv n κ (c • P) = c • iteratedQSerreDeriv n κ P :=
  (iteratedQSerreDerivLinearMap n κ).map_smul c P

private lemma qExpansion_normalizedDerivOfComplex_aux {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : UpperHalfPlane.IsBoundedAtImInfty f) :
    UpperHalfPlane.qExpansion 1 (_root_.Derivative.normalizedDerivOfComplex f) =
      qEulerDeriv (UpperHalfPlane.qExpansion 1 f) := by
  have hanF := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hfper hfhol hfbdd
  have hdiff := UpperHalfPlane.differentiableOn_cuspFunction_ball one_pos hfper hfhol hfbdd
  have hcusp : UpperHalfPlane.cuspFunction 1
      (_root_.Derivative.normalizedDerivOfComplex f) =ᶠ[𝓝[≠] 0]
      fun q ↦ q * deriv (UpperHalfPlane.cuspFunction 1 f) q := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq hqb
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hq
    have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (mem_ball_zero_iff.mp hqb) hq
    set τ : ℍ := ⟨Function.Periodic.invQParam 1 q, him⟩
    have hqτ : Function.Periodic.qParam 1 (τ : ℂ) = q :=
      Function.Periodic.qParam_right_inv one_ne_zero hq
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq,
      UpperHalfPlane.ofComplex_apply_of_im_pos him]
    have hev : f ∘ UpperHalfPlane.ofComplex =ᶠ[𝓝 (τ : ℂ)]
        (UpperHalfPlane.cuspFunction 1 f) ∘ (Function.Periodic.qParam 1) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
      rw [Function.comp_apply, Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
        ← UpperHalfPlane.eq_cuspFunction ⟨w, hw⟩ one_ne_zero hfper]
    have hd1 : DifferentiableAt ℂ (UpperHalfPlane.cuspFunction 1 f)
        (Function.Periodic.qParam 1 (τ : ℂ)) :=
      hqτ ▸ hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hqb)
    have hd2 : HasDerivAt (Function.Periodic.qParam 1)
        (2 * Real.pi * Complex.I * Function.Periodic.qParam 1 (τ : ℂ)) (τ : ℂ) := by
      simpa [mul_comm, Complex.ofReal_one, div_one] using
        TauCeti.Periodic.hasDerivAt_qParam 1 (τ : ℂ)
    rw [_root_.Derivative.normalizedDerivOfComplex, hev.deriv_eq,
      (hd1.hasDerivAt.comp (τ : ℂ) hd2).deriv, hqτ]
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcusp0 := TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt hcusp
    (continuousAt_id.mul hanF.deriv.continuousAt)
  ext m
  rcases m with _ | m
  · simp [UpperHalfPlane.qExpansion_coeff, hcusp0.eq_of_nhds]
  · rw [coeff_qEulerDeriv, UpperHalfPlane.qExpansion_coeff, UpperHalfPlane.qExpansion_coeff,
      hcusp0.iteratedDeriv_eq,
      iteratedDeriv_fun_mul (f := fun q ↦ q) contDiffAt_id hanF.deriv.contDiffAt,
      Finset.sum_eq_single 1]
    · simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, iteratedDeriv_fun_id_zero,
        ite_true, mul_one, Nat.add_sub_cancel, ← iteratedDeriv_succ', Nat.factorial_succ,
        Nat.cast_mul]
      have hfac : ((m.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      field_simp [hfac]
    · intro i _ hi; rw [iteratedDeriv_fun_id_zero, ite_eq_right hi, mul_zero, zero_mul]
    · exact absurd (Finset.mem_range.mpr (by omega))

/-- Compatibility of single-step Serre differentiation with width-$1$ $q$-expansions on
$1$-periodic cusp-bounded holomorphic functions on $\mathbb{H}$. -/
theorem qExpansion_serreDerivative (κ : ℂ) {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : UpperHalfPlane.IsBoundedAtImInfty f) :
    UpperHalfPlane.qExpansion 1 (_root_.Derivative.serreDerivative κ f) =
      qSerreDeriv κ (UpperHalfPlane.qExpansion 1 f) := by
  have hanF := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hfper hfhol hfbdd
  have hDper : Function.Periodic
      (_root_.Derivative.normalizedDerivOfComplex f ∘ UpperHalfPlane.ofComplex) 1 := by
    have h0 := Derivative.periodic_iteratedSerreDerivative_comp_ofComplex 1 0 hfper hfhol
    simpa [Derivative.iteratedSerreDerivative_one, _root_.Derivative.serreDerivative_eq] using h0
  have hanDF := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hDper
    (_root_.Derivative.normalizedDerivOfComplex_mdifferentiable hfhol)
    (_root_.Derivative.isBoundedAtImInfty_normalizedDerivOfComplex hfhol hfbdd)
  have hanE2 := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos EisensteinSeries.E2_periodic
    E2_mdifferentiable EisensteinSeries.isBoundedAtImInfty_E2
  have hanE2F : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (EisensteinSeries.E2 * f)) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul hanE2.continuousAt hanF.continuousAt]
    exact hanE2.mul hanF
  have hanSmul :
      AnalyticAt ℂ
        (UpperHalfPlane.cuspFunction 1 ((κ * 12⁻¹) • (EisensteinSeries.E2 * f))) 0 := by
    rw [UpperHalfPlane.cuspFunction_smul hanE2F.continuousAt]; exact hanE2F.const_smul
  have hserre : _root_.Derivative.serreDerivative κ f =
      _root_.Derivative.normalizedDerivOfComplex f - (κ * 12⁻¹) • (EisensteinSeries.E2 * f) := by
    ext τ; simp [_root_.Derivative.serreDerivative_apply, mul_assoc]
  rw [hserre, UpperHalfPlane.qExpansion_sub hanDF hanSmul,
    UpperHalfPlane.qExpansion_smul hanE2F, UpperHalfPlane.qExpansion_mul hanE2 hanF,
    qExpansion_normalizedDerivOfComplex_aux hfper hfhol hfbdd]
  rfl

/-- Compatibility of iterated Serre differentiation with width-$1$ $q$-expansions:
$(\partial_\kappa^n f)(q) = \widehat{\partial}_\kappa^n(f(q))$ for $1$-periodic cusp-bounded
holomorphic $f : \mathbb{H} \to \mathbb{C}$. -/
theorem qExpansion_iteratedSerreDerivative (n : ℕ) (κ : ℂ) {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : UpperHalfPlane.IsBoundedAtImInfty f) :
    UpperHalfPlane.qExpansion 1 (Derivative.iteratedSerreDerivative n κ f) =
      iteratedQSerreDeriv n κ (UpperHalfPlane.qExpansion 1 f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Derivative.iteratedSerreDerivative_succ, iteratedQSerreDeriv_succ, ← ih]
    exact qExpansion_serreDerivative _
      (Derivative.periodic_iteratedSerreDerivative_comp_ofComplex n κ hfper hfhol)
      (Derivative.iteratedSerreDerivative_mdifferentiable n κ hfhol)
      (Derivative.isBoundedAtImInfty_iteratedSerreDerivative n κ hfhol hfbdd)

end PowerSeries

/-! ### 4. Modular Differential Operators and Automorphic Solution Spaces -/

namespace ModularForm

open _root_.ModularForm

/-- A level-one *modular differential operator* of order $r + 1$, quasimodular weight parameter
$w \in \mathbb{Z}$, and leading coefficient weight $m \in \mathbb{Z}$ on
$\mathrm{SL}_2(\mathbb{Z})$, representing
$L f = \sum_{k=0}^{r+1} B_{m + 2k}\,\partial_{w - r}^{r + 1 - k} f$ with
$B_{m + 2k} \in M_{m + 2k}(\mathrm{SL}_2(\mathbb{Z}))$ and $B_m(i\infty) = 1$. -/
@[ext]
structure ModularDiffOperator (m w : ℤ) (r : ℕ) where
  /-- The modular form coefficients $B_{m + 2k} \in M_{m + 2k}(\mathrm{SL}_2(\mathbb{Z}))$ for
  $0 \le k \le r + 1$. -/
  coeff : ∀ k : Fin (r + 2), _root_.ModularForm 𝒮ℒ (m + 2 * (k : ℤ))
  /-- Normalization $B_m(i\infty) = 1$ of the leading coefficient at the cusp $i\infty$. -/
  coeff_zero_atInfty : (UpperHalfPlane.qExpansion 1 (coeff 0)).coeff 0 = 1

/-- Normalized level-one Eisenstein series $E_4, E_6, E_8 = E_4^2, E_{10} = E_4 E_6$ in weights
$4, 6, 8, 10$, indexed by $k \in \{0, 1, 2, 3\}$ of weight $2(k + 2)$. -/
def eisensteinLowWeight : ∀ k : Fin 4, _root_.ModularForm 𝒮ℒ (2 * ((k : ℤ) + 2))
  | ⟨0, _⟩ => _root_.ModularForm.mcast (by norm_num) E₄
  | ⟨1, _⟩ => _root_.ModularForm.mcast (by norm_num) E₆
  | ⟨2, _⟩ => _root_.ModularForm.mcast (by norm_num) (E₄.pow 2)
  | ⟨3, _⟩ => _root_.ModularForm.mcast (by norm_num) (E₄.mul E₆)

/-- At index `0`, `PaperLib.ModularForm.eisensteinLowWeight 0` is $E_4$. -/
theorem eisensteinLowWeight_zero :
    eisensteinLowWeight 0 = _root_.ModularForm.mcast (by norm_num) E₄ := (rfl)

/-- At index `1`, `PaperLib.ModularForm.eisensteinLowWeight 1` is $E_6$. -/
theorem eisensteinLowWeight_one :
    eisensteinLowWeight 1 = _root_.ModularForm.mcast (by norm_num) E₆ := (rfl)

/-- At index `2`, `PaperLib.ModularForm.eisensteinLowWeight 2` is $E_4^2$. -/
theorem eisensteinLowWeight_two :
    eisensteinLowWeight 2 = _root_.ModularForm.mcast (by norm_num) (E₄.pow 2) := (rfl)

/-- At index `3`, `PaperLib.ModularForm.eisensteinLowWeight 3` is $E_4 E_6$. -/
theorem eisensteinLowWeight_three :
    eisensteinLowWeight 3 = _root_.ModularForm.mcast (by norm_num) (E₄.mul E₆) := (rfl)

@[grind =] theorem coe_eisensteinLowWeight_zero :
    (eisensteinLowWeight 0 : ℍ → ℂ) = ⇑E₄ := (rfl)

@[grind =] theorem coe_eisensteinLowWeight_one :
    (eisensteinLowWeight 1 : ℍ → ℂ) = ⇑E₆ := (rfl)

@[grind =] theorem coe_eisensteinLowWeight_two :
    (eisensteinLowWeight 2 : ℍ → ℂ) = ⇑E₄ ^ 2 := by
  change ⇑(E₄.pow 2) = ⇑E₄ ^ 2; exact coe_pow E₄ 2

@[grind =] theorem coe_eisensteinLowWeight_three :
    (eisensteinLowWeight 3 : ℍ → ℂ) = ⇑E₄ * ⇑E₆ := (rfl)

/-- Each low-weight Eisenstein form $E_4, E_6, E_8, E_{10}$ has constant $q$-expansion term $1$. -/
@[grind =]
theorem qExpansion_eisensteinLowWeight_coeff_zero (k : Fin 4) :
    (UpperHalfPlane.qExpansion 1 (eisensteinLowWeight k)).coeff 0 = 1 := by
  fin_cases k
  · simpa [eisensteinLowWeight] using E_qExpansion_coeff_zero (by decide) ⟨2, rfl⟩
  · simpa [eisensteinLowWeight] using E_qExpansion_coeff_zero (by decide) ⟨3, rfl⟩
  · simp only [eisensteinLowWeight, _root_.ModularForm.qExpansion_mcast,
      _root_.ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, sq,
      _root_.PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [E_qExpansion_coeff_zero (by decide) ⟨2, rfl⟩,
      -_root_.PowerSeries.coeff_zero_eq_constantCoeff]
  · simp only [eisensteinLowWeight, _root_.ModularForm.qExpansion_mcast,
      _root_.ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      _root_.PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [E_qExpansion_coeff_zero (by decide) ⟨2, rfl⟩,
      E_qExpansion_coeff_zero (by decide) ⟨3, rfl⟩, -_root_.PowerSeries.coeff_zero_eq_constantCoeff]

namespace ModularDiffOperator

section General

variable {m w : ℤ} {r : ℕ}

/-- Action of a modular differential operator $L$ on a function $f : \mathbb{H} \to \mathbb{C}$:
$(L f)(\tau) = \sum_{k=0}^{r+1} B_{m + 2k}(\tau)\,(\partial_{w - r}^{r + 1 - k} f)(\tau)$. -/
@[coe]
def eval (L : ModularDiffOperator m w r) (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ k : Fin (r + 2),
    (L.coeff k : ℍ → ℂ) * Derivative.iteratedSerreDerivative (r + 1 - (k : ℕ)) (w - (r : ℤ)) f

/-- Coercion of `PaperLib.ModularForm.ModularDiffOperator` to functions
$(\mathbb{H} \to \mathbb{C}) \to (\mathbb{H} \to \mathbb{C})$. -/
instance instCoeFun : CoeFun (ModularDiffOperator m w r) (fun _ ↦ (ℍ → ℂ) → (ℍ → ℂ)) where
  coe := eval

theorem coe_eval (L : ModularDiffOperator m w r) : CoeFun.coe L = L.eval := (rfl)

/-- Explicit summation formula for applying `L : ModularDiffOperator m w r` to `f : ℍ → ℂ`. -/
theorem apply_eq_sum (L : ModularDiffOperator m w r) (f : ℍ → ℂ) :
    L f = ∑ k : Fin (r + 2),
      (L.coeff k : ℍ → ℂ) *
        Derivative.iteratedSerreDerivative (r + 1 - (k : ℕ)) (w - (r : ℤ)) f := (rfl)

@[simp, grind =] theorem map_zero (L : ModularDiffOperator m w r) : L 0 = 0 := by
  simp [apply_eq_sum]

/-- Additivity of a modular differential operator on holomorphic functions. -/
theorem map_add_of_mdiff (L : ModularDiffOperator m w r) {f g : ℍ → ℂ}
    (hf : MDiff f) (hg : MDiff g) : L (f + g) = L f + L g := by
  simp only [apply_eq_sum, Derivative.iteratedSerreDerivative_add _ _ hf hg, mul_add,
    Finset.sum_add_distrib]

/-- Scalar linearity of a modular differential operator on holomorphic functions. -/
theorem map_smul_of_mdiff (L : ModularDiffOperator m w r) (c : ℂ) {f : ℍ → ℂ} (hf : MDiff f) :
    L (c • f) = c • L f := by
  rw [apply_eq_sum, apply_eq_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Derivative.iteratedSerreDerivative_smul _ _ c hf, mul_smul_comm]

/-- Formal $q$-series counterpart
$\widehat{L} = \sum_{k=0}^{r+1} B_{m + 2k}(q)\,\widehat{\partial}_{w - r}^{r + 1 - k}$ of a modular
differential operator $L$, bundled as a $\mathbb{C}$-linear map on $\mathbb{C}\llbracket q
\rrbracket$. -/
def formalLinearMap (L : ModularDiffOperator m w r) :
    _root_.PowerSeries ℂ →ₗ[ℂ] _root_.PowerSeries ℂ where
  toFun P := ∑ k : Fin (r + 2),
    UpperHalfPlane.qExpansion 1 (L.coeff k) *
      PowerSeries.iteratedQSerreDeriv (r + 1 - (k : ℕ)) (w - (r : ℤ)) P
  map_add' P Q := by
    simp only [PowerSeries.iteratedQSerreDeriv_add, mul_add, Finset.sum_add_distrib]
  map_smul' c P := by
    simp only [PowerSeries.iteratedQSerreDeriv_smul, mul_smul_comm, RingHom.id_apply,
      Finset.smul_sum]

@[grind =] theorem formalLinearMap_apply (L : ModularDiffOperator m w r)
    (P : _root_.PowerSeries ℂ) :
    L.formalLinearMap P = ∑ k : Fin (r + 2),
      UpperHalfPlane.qExpansion 1 (L.coeff k) *
        PowerSeries.iteratedQSerreDeriv (r + 1 - (k : ℕ)) (w - (r : ℤ)) P := (rfl)

private lemma analyticAt_and_qExpansion_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℍ → ℂ)
    (hg : ∀ i ∈ s, AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (g i)) 0) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (∑ i ∈ s, g i)) 0 ∧
      UpperHalfPlane.qExpansion 1 (∑ i ∈ s, g i) =
        ∑ i ∈ s, UpperHalfPlane.qExpansion 1 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, by simp [UpperHalfPlane.qExpansion_zero]⟩
    rw [Finset.sum_empty, show (0 : ℍ → ℂ) = fun _ ↦ 0 from rfl,
      TauCeti.UpperHalfPlane.cuspFunction_const]
    exact analyticAt_const
  | insert a t hat iht =>
    have ha := hg a (Finset.mem_insert_self a t)
    obtain ⟨ht_an, ht_q⟩ := iht fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    refine ⟨?_, by rw [UpperHalfPlane.qExpansion_add ha ht_an, ht_q]⟩
    rw [UpperHalfPlane.cuspFunction_add ha.continuousAt ht_an.continuousAt]
    exact ha.add ht_an

/-- Compatibility of a modular differential operator $L$ with width-$1$ $q$-expansions:
$(L f)(q) = \widehat{L}(f(q))$ for $1$-periodic cusp-bounded holomorphic $f : \mathbb{H} \to
\mathbb{C}$. -/
theorem qExpansion_apply (L : ModularDiffOperator m w r) {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : UpperHalfPlane.IsBoundedAtImInfty f) :
    UpperHalfPlane.qExpansion 1 (L f) = L.formalLinearMap (UpperHalfPlane.qExpansion 1 f) := by
  rw [apply_eq_sum, formalLinearMap_apply]
  have hanD : ∀ k : Fin (r + 2), AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1
      (Derivative.iteratedSerreDerivative (r + 1 - (k : ℕ)) (w - (r : ℤ)) f)) 0 := fun k ↦
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
      (Derivative.periodic_iteratedSerreDerivative_comp_ofComplex (r + 1 - (k : ℕ)) (w - (r : ℤ))
        hfper hfhol)
      (Derivative.iteratedSerreDerivative_mdifferentiable (r + 1 - (k : ℕ)) (w - (r : ℤ)) hfhol)
      (Derivative.isBoundedAtImInfty_iteratedSerreDerivative (r + 1 - (k : ℕ)) (w - (r : ℤ)) hfhol
        hfbdd)
  have hanTerm : ∀ k : Fin (r + 2), AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1
      ((L.coeff k : ℍ → ℂ) *
        Derivative.iteratedSerreDerivative (r + 1 - (k : ℕ)) (w - (r : ℤ)) f)) 0 := fun k ↦ by
    have hanB := ModularFormClass.analyticAt_cuspFunction_zero (L.coeff k) one_pos
      one_mem_strictPeriods_SL
    rw [UpperHalfPlane.cuspFunction_mul hanB.continuousAt (hanD k).continuousAt]
    exact hanB.mul (hanD k)
  rw [(analyticAt_and_qExpansion_finset_sum Finset.univ _ fun k _ ↦ hanTerm k).2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hanB := ModularFormClass.analyticAt_cuspFunction_zero (L.coeff k) one_pos
    one_mem_strictPeriods_SL
  rw [UpperHalfPlane.qExpansion_mul hanB (hanD k),
    PowerSeries.qExpansion_iteratedSerreDerivative _ _ hfper hfhol hfbdd]

/-- A modular differential operator $L$ is *normalized* if its leading weight is $m = 0$ and its
leading modular coefficient $B_0$ is identically $1$ on $\mathbb{H}$. -/
def IsNormalized (L : ModularDiffOperator m w r) : Prop := m = 0 ∧ ∀ τ : ℍ, L.coeff 0 τ = 1

/-- Characterization of `PaperLib.ModularForm.ModularDiffOperator.IsNormalized`. -/
@[grind =] theorem isNormalized_iff {L : ModularDiffOperator m w r} :
    L.IsNormalized ↔ m = 0 ∧ ∀ τ : ℍ, L.coeff 0 τ = 1 := Iff.rfl

/-- A normalized modular differential operator has leading weight $m = 0$. -/
theorem IsNormalized.weight_eq_zero {L : ModularDiffOperator m w r} (hL : L.IsNormalized) :
    m = 0 := hL.1

/-- A normalized modular differential operator has leading coefficient $B_0(\tau) = 1$ for every
$\tau \in \mathbb{H}$. -/
theorem IsNormalized.coeff_zero_apply {L : ModularDiffOperator m w r} (hL : L.IsNormalized)
    (τ : ℍ) : L.coeff 0 τ = 1 := hL.2 τ

/-- The holomorphic solution space
$\mathrm{Sol}(L) = \{f : \mathbb{H} \to \mathbb{C} \mid \text{MDiff } f \text{ and } L f = 0\}$,
bundled as a $\mathbb{C}$-linear subspace of $\mathbb{H} \to \mathbb{C}$. -/
def solSpace (L : ModularDiffOperator m w r) : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | MDiff f ∧ L f = 0}
  zero_mem' := ⟨fun _ ↦ mdifferentiableAt_const, L.map_zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, by rw [L.map_add_of_mdiff hf.1 hg.1, hf.2, hg.2, add_zero]⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, by rw [L.map_smul_of_mdiff c hf.1, hf.2, smul_zero]⟩

@[grind =] theorem mem_solSpace_iff {L : ModularDiffOperator m w r} {f : ℍ → ℂ} :
    f ∈ L.solSpace ↔ MDiff f ∧ L f = 0 := Iff.rfl

/-- Slash-intertwining identity
$L(f \mid_{w - r} \gamma) = (L f) \mid_{m + w + r + 2} \gamma$ for holomorphic
$f : \mathbb{H} \to \mathbb{C}$ and $\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
theorem apply_slash (L : ModularDiffOperator m w r) {f : ℍ → ℂ} (hf : MDiff f) (γ : SL(2, ℤ)) :
    L (f ∣[w - (r : ℤ)] γ) = (L f) ∣[m + w + (r : ℤ) + 2] γ := by
  rw [apply_eq_sum, apply_eq_sum, SlashAction.sum_slash]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_le : (k : ℕ) ≤ r + 1 := Nat.lt_succ_iff.mp k.isLt
  have hserre :
      Derivative.iteratedSerreDerivative (r + 1 - (k : ℕ)) (w - (r : ℤ)) (f ∣[w - (r : ℤ)] γ) =
        (Derivative.iteratedSerreDerivative (r + 1 - (k : ℕ)) (w - (r : ℤ)) f)
          ∣[(w - (r : ℤ)) + 2 * ((r + 1 - (k : ℕ) : ℕ) : ℤ)] γ := by
    rw [show (w : ℂ) - (r : ℤ) = ((w - (r : ℤ) : ℤ) : ℂ) by push_cast; rfl]
    exact Derivative.iteratedSerreDerivative_slash_equivariant hf (r + 1 - (k : ℕ)) γ
  have hB : (L.coeff k : ℍ → ℂ) ∣[m + 2 * (k : ℤ)] γ = L.coeff k :=
    (L.coeff k).slash_action_eq' _ ⟨γ, rfl⟩
  rw [hserre, ← hB, ← mul_slash_SL2,
    show (m + 2 * (k : ℤ)) + ((w - (r : ℤ)) + 2 * ((r + 1 - (k : ℕ) : ℕ) : ℤ)) =
      m + w + (r : ℤ) + 2 by omega, hB]

/-- Stability of the holomorphic solution space $\mathrm{Sol}(L)$ under the weight-$(w - r)$ slash
action of $\mathrm{SL}_2(\mathbb{Z})$. -/
theorem slash_mem_solSpace (L : ModularDiffOperator m w r) {f : ℍ → ℂ}
    (hf : f ∈ L.solSpace) (γ : SL(2, ℤ)) :
    (f ∣[w - (r : ℤ)] γ) ∈ L.solSpace := by
  obtain ⟨hf_holo, hf_zero⟩ := mem_solSpace_iff.mp hf
  exact mem_solSpace_iff.mpr ⟨hf_holo.slash (w - (r : ℤ)) γ, by
    rw [L.apply_slash hf_holo γ, hf_zero, SlashAction.zero_slash]⟩

/-- Quasimodular target bound: a modular differential operator $L$ maps
$\widetilde{M}_w^{\le r}(\mathrm{SL}_2(\mathbb{Z}))$ into
$\widetilde{M}_{m + w + 2r + 2}^{\le r}(\mathrm{SL}_2(\mathbb{Z}))$. -/
theorem apply_mem_quasiModularSubmodule (L : ModularDiffOperator m w r) {f : ℍ → ℂ}
    (hf : f ∈ quasiModularSubmodule ⊤ w r) :
    L f ∈ quasiModularSubmodule ⊤ (m + w + 2 * (r : ℤ) + 2) r := by
  rw [apply_eq_sum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  have hk_le : (k : ℕ) ≤ r + 1 := Nat.lt_succ_iff.mp k.isLt
  have hB : (L.coeff k : ℍ → ℂ) ∈ quasiModularSubmodule ⊤ (m + 2 * (k : ℤ)) 0 :=
    mem_quasiModularSubmodule_zero_iff.mpr
      ⟨(L.coeff k).mcast rfl (MonoidHom.range_eq_map (mapGL ℝ)).symm, rfl⟩
  have hD : Derivative.iteratedSerreDerivative (r + 1 - (k : ℕ)) (w - (r : ℤ)) f ∈
      quasiModularSubmodule ⊤ (w + 2 * ((r + 1 - (k : ℕ) : ℕ) : ℤ)) r :=
    Derivative.iteratedSerreDerivative_mem_quasiModularSubmodule hf (r + 1 - (k : ℕ))
  simpa [show (m + 2 * (k : ℤ)) + (w + 2 * ((r + 1 - (k : ℕ) : ℕ) : ℤ)) =
      m + w + 2 * (r : ℤ) + 2 by omega] using mul_mem_quasiModularSubmodule hB hD

end General

section Normalized

/-- Constructor for a normalized modular differential operator ($m = 0$, $B_0 = 1$) of order
$r + 1$ and parameter $w$ from its tail modular coefficients
$B_{2(j + 1)} \in M_{2(j + 1)}(\mathrm{SL}_2(\mathbb{Z}))$ ($0 \le j \le r$). -/
def mkNormalized (w : ℤ) (r : ℕ)
    (tail : ∀ k : Fin (r + 1), _root_.ModularForm 𝒮ℒ (2 * ((k : ℤ) + 1))) :
    ModularDiffOperator 0 w r where
  coeff := Fin.cases (_root_.ModularForm.mcast (by simp) (1 : _root_.ModularForm 𝒮ℒ 0))
    (fun k ↦ _root_.ModularForm.mcast (by simp [Fin.val_succ]) (tail k))
  coeff_zero_atInfty := by
    rw [Fin.cases_zero, _root_.ModularForm.qExpansion_mcast, _root_.ModularForm.qExpansion_one]
    simp

@[grind =] theorem coe_mkNormalized_coeff_zero (w : ℤ) (r : ℕ)
    (tail : ∀ k : Fin (r + 1), _root_.ModularForm 𝒮ℒ (2 * ((k : ℤ) + 1))) :
    ((mkNormalized w r tail).coeff 0 : ℍ → ℂ) = 1 := one_coe_eq_one

@[grind =] theorem coe_mkNormalized_coeff_succ (w : ℤ) (r : ℕ)
    (tail : ∀ k : Fin (r + 1), _root_.ModularForm 𝒮ℒ (2 * ((k : ℤ) + 1))) (k : Fin (r + 1)) :
    ((mkNormalized w r tail).coeff k.succ : ℍ → ℂ) = ⇑(tail k) := (rfl)

/-- Every operator built by `PaperLib.ModularForm.ModularDiffOperator.mkNormalized` satisfies
`IsNormalized`. -/
theorem isNormalized_mkNormalized (w : ℤ) (r : ℕ)
    (tail : ∀ k : Fin (r + 1), _root_.ModularForm 𝒮ℒ (2 * ((k : ℤ) + 1))) :
    (mkNormalized w r tail).IsNormalized :=
  ⟨rfl, fun τ ↦ congrFun (coe_mkNormalized_coeff_zero w r tail) τ⟩

/-- Summation formula for applying `PaperLib.ModularForm.ModularDiffOperator.mkNormalized` to
$f : \mathbb{H} \to \mathbb{C}$. -/
theorem mkNormalized_apply (w : ℤ) (r : ℕ)
    (tail : ∀ k : Fin (r + 1), _root_.ModularForm 𝒮ℒ (2 * ((k : ℤ) + 1))) (f : ℍ → ℂ) :
    mkNormalized w r tail f =
      Derivative.iteratedSerreDerivative (r + 1) (w - (r : ℤ)) f +
        ∑ k : Fin (r + 1),
          (tail k : ℍ → ℂ) *
            Derivative.iteratedSerreDerivative (r - (k : ℕ)) (w - (r : ℤ)) f := by
  rw [apply_eq_sum, Fin.sum_univ_succ, coe_mkNormalized_coeff_zero]
  simp only [Fin.val_zero, Nat.sub_zero, one_mul, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [coe_mkNormalized_coeff_succ]

/-- Canonical normalized Eisenstein modular differential operator of order $r + 1$ ($r \le 4$) and
weight parameter $w$, representing
$\partial_{w - r}^{r + 1} + \sum_{j=0}^{r-1} a_j E_{2j + 4}\,\partial_{w - r}^{r - 1 - j}$. -/
def eisensteinNormalized (w : ℤ) {r : ℕ} (hr : r ≤ 4) (a : Fin r → ℂ) :
    ModularDiffOperator 0 w r :=
  mkNormalized w r <| Fin.cases 0 fun j ↦
    a j • _root_.ModularForm.mcast (by simp [Fin.val_succ]; ring)
      (eisensteinLowWeight ⟨j, lt_of_lt_of_le j.isLt hr⟩)

/-- Every `PaperLib.ModularForm.ModularDiffOperator.eisensteinNormalized` operator is
normalized. -/
theorem isNormalized_eisensteinNormalized (w : ℤ) {r : ℕ} (hr : r ≤ 4) (a : Fin r → ℂ) :
    (eisensteinNormalized w hr a).IsNormalized := isNormalized_mkNormalized _ _ _

@[simp, grind =] theorem eisensteinNormalized_coeff_one (w : ℤ) {r : ℕ} (hr : r ≤ 4)
    (a : Fin r → ℂ) : (eisensteinNormalized w hr a).coeff 1 = 0 := by
  ext τ; have h1 : (1 : Fin (r + 2)) = Fin.succ 0 := rfl
  rw [eisensteinNormalized, h1]; exact congrFun (coe_mkNormalized_coeff_succ w r _ 0) τ

@[grind =] theorem coe_eisensteinNormalized_coeff_succ_succ (w : ℤ) {r : ℕ} (hr : r ≤ 4)
    (a : Fin r → ℂ) (j : Fin r) :
    ((eisensteinNormalized w hr a).coeff j.succ.succ : ℍ → ℂ) =
      a j • (eisensteinLowWeight ⟨j, lt_of_lt_of_le j.isLt hr⟩ : ℍ → ℂ) := (rfl)

/-- Explicit action formula for `PaperLib.ModularForm.ModularDiffOperator.eisensteinNormalized`:
$L f = \partial_{w - r}^{r + 1} f +
\sum_{j=0}^{r-1} a_j E_{2j + 4}\,\partial_{w - r}^{r - 1 - j} f$. -/
theorem eisensteinNormalized_apply (w : ℤ) {r : ℕ} (hr : r ≤ 4) (a : Fin r → ℂ) (f : ℍ → ℂ) :
    eisensteinNormalized w hr a f =
      Derivative.iteratedSerreDerivative (r + 1) (w - (r : ℤ)) f +
        ∑ j : Fin r,
          a j • ((eisensteinLowWeight ⟨j, lt_of_lt_of_le j.isLt hr⟩ : ℍ → ℂ) *
            Derivative.iteratedSerreDerivative (r - 1 - (j : ℕ)) (w - (r : ℤ)) f) := by
  rw [eisensteinNormalized, mkNormalized_apply, Fin.sum_univ_succ]
  have h0 : ((0 : _root_.ModularForm 𝒮ℒ (2 * (((0 : Fin (r + 1)) : ℤ) + 1))) : ℍ → ℂ) = 0 := rfl
  simp only [Fin.cases_zero, h0, zero_mul, zero_add, Fin.cases_succ, FunLike.coe_smul, coe_mcast,
    Fin.val_succ, smul_mul_assoc]
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [show r - ((j : ℕ) + 1) = r - 1 - (j : ℕ) by omega]

end Normalized

end ModularDiffOperator

/-! ### 5. Extremal Weight-$6$, Depth-$1$ Solution Benchmark -/

section Benchmark

/-- The extremal weight-$6$, depth-$1$ quasimodular form $E_6 - E_2 E_4$ is non-zero on
$\mathbb{H}$. -/
theorem E₆_sub_E2_mul_E₄_ne_zero : (⇑E₆ - EisensteinSeries.E2 * ⇑E₄ : ℍ → ℂ) ≠ 0 := by
  intro h
  have himg : evalE₂E₄E₆ (.X 2 - .X 0 * .X 1) = 0 := by simpa [map_sub, map_mul] using h
  have hpoly := evalE₂E₄E₆_injective (himg.trans (map_zero evalE₂E₄E₆).symm)
  have hev := congrArg (MvPolynomial.aeval (![0, 0, 1] : Fin 3 → ℂ)) hpoly
  simp at hev

/-- **Extremal weight-$6$, depth-$1$ MDE benchmark**: the quasimodular form $E_6 - E_2 E_4$ lies
in the holomorphic solution space of the normalized Eisenstein modular differential operator
$\partial_5^2 - \frac{35}{144} E_4$. -/
theorem E₆_sub_E2_mul_E₄_mem_solSpace :
    (⇑E₆ - EisensteinSeries.E2 * ⇑E₄ : ℍ → ℂ) ∈
      (ModularDiffOperator.eisensteinNormalized 6 (r := 1) (by omega) ![-35 / 144]).solSpace := by
  have hE4 : MDiff (⇑E₄) := ModularFormClass.holo E₄
  have hE6 : MDiff (⇑E₆) := ModularFormClass.holo E₆
  set f : ℍ → ℂ := ⇑E₆ - EisensteinSeries.E2 * ⇑E₄
  have hf_holo : MDiff f := hE6.sub (E2_mdifferentiable.mul hE4)
  refine ModularDiffOperator.mem_solSpace_iff.mpr ⟨hf_holo, ?_⟩
  have hDf : _root_.Derivative.normalizedDerivOfComplex f =
      _root_.Derivative.normalizedDerivOfComplex ⇑E₆ -
        (_root_.Derivative.normalizedDerivOfComplex EisensteinSeries.E2 * ⇑E₄ +
          EisensteinSeries.E2 * _root_.Derivative.normalizedDerivOfComplex ⇑E₄) := by
    dsimp only [f]
    rw [_root_.Derivative.normalizedDerivOfComplex_sub _ _ hE6 (E2_mdifferentiable.mul hE4),
      _root_.Derivative.normalizedDerivOfComplex_mul _ _ E2_mdifferentiable hE4]
  have hserre1 : _root_.Derivative.serreDerivative 5 f =
      (5 / 12 : ℂ) • (EisensteinSeries.E2 * ⇑E₆ - ⇑E₄ ^ 2) := by
    ext τ
    simp only [_root_.Derivative.serreDerivative_apply, hDf,
      _root_.Derivative.normalizedDerivOfComplex_E₂,
      _root_.Derivative.normalizedDerivOfComplex_E₄,
      _root_.Derivative.normalizedDerivOfComplex_E₆, f,
      Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
    ring
  set g : ℍ → ℂ := EisensteinSeries.E2 * ⇑E₆ - ⇑E₄ ^ 2
  have hDg : _root_.Derivative.normalizedDerivOfComplex g =
      (_root_.Derivative.normalizedDerivOfComplex EisensteinSeries.E2 * ⇑E₆ +
        EisensteinSeries.E2 * _root_.Derivative.normalizedDerivOfComplex ⇑E₆) -
        2 * ⇑E₄ * _root_.Derivative.normalizedDerivOfComplex ⇑E₄ := by
    dsimp only [g]
    rw [_root_.Derivative.normalizedDerivOfComplex_sub _ _ (E2_mdifferentiable.mul hE6)
        (hE4.pow 2),
      _root_.Derivative.normalizedDerivOfComplex_mul _ _ E2_mdifferentiable hE6,
      _root_.Derivative.normalizedDerivOfComplex_pow _ 2 hE4]
    simp [pow_one]
  have hserre2 : _root_.Derivative.serreDerivative 7 g = (7 / 12 : ℂ) • (⇑E₄ * f) := by
    ext τ
    simp only [_root_.Derivative.serreDerivative_apply, hDg,
      _root_.Derivative.normalizedDerivOfComplex_E₂,
      _root_.Derivative.normalizedDerivOfComplex_E₄,
      _root_.Derivative.normalizedDerivOfComplex_E₆, f, g,
      Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.pow_apply, Pi.ofNat_apply,
      smul_eq_mul]
    ring
  have hg_holo : MDiff g := (E2_mdifferentiable.mul hE6).sub (hE4.pow 2)
  rw [ModularDiffOperator.eisensteinNormalized_apply, Fin.sum_univ_one]
  simp only [Derivative.iteratedSerreDerivative_succ, Derivative.iteratedSerreDerivative_zero,
    Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one, Matrix.cons_val_zero, Fin.val_zero,
    Nat.sub_self]
  have heis0 :
      (eisensteinLowWeight ⟨0, lt_of_lt_of_le (Fin.isLt (0 : Fin 1)) (by omega)⟩ : ℍ → ℂ) =
        ⇑E₄ := rfl
  rw [heis0]
  norm_num only [Int.cast_ofNat, Int.cast_one]
  rw [hserre1, _root_.Derivative.serreDerivative_smul 7 (5 / 12 : ℂ) hg_holo, hserre2, smul_smul]
  ext τ
  simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.zero_apply, smul_eq_mul]
  ring

end Benchmark

end ModularForm

end PaperLib

end

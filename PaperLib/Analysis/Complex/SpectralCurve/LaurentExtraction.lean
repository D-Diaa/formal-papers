module

public import PaperLib.Analysis.Complex.SpectralCurve.IteratedResidue
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables
import TauCeti.Analysis.Contour.Residue.LogDeriv

/-!
# Multivariable Laurent-Basis Residue Extraction on Spectral Curves

This module develops the general complex-analytic machinery for expanding meromorphic
$n$-differentials in the product Laurent basis $\prod_{i=1}^n x(z_i)^{-\mu_i - 1} \, dx(z_i)$ near
simple poles of a coordinate map $x : \mathbb{C} \to \mathbb{C}$ and extracting exact coefficients
via signed iterated residues.

## Main definitions

- `PaperLib.Complex.SpectralCurve.laurentBasis`,
  `PaperLib.Complex.SpectralCurve.iteratedResidueCoeffAt`,
  `PaperLib.Complex.SpectralCurve.iteratedResidueCoeff`: product Laurent basis
  $\prod_i x(z_i)^{-\mu_i - 1} x'(z_i)$ and signed iterated-residue extraction operators
  $(-1)^n \mathrm{Res}^{(n)}_p \bigl(\prod_i x(z_i)^{\mu_i} \cdot \omega(z)\bigr)$.

## Main results

- `PaperLib.Complex.SpectralCurve.iteratedResidue_comp_mul_deriv`,
  `PaperLib.Complex.SpectralCurve.exists_inv_analyticAt_of_meromorphicOrderAt_neg_one`:
  unconditional multivariable change of variables for `iteratedResidue` along local
  biholomorphisms, and analytic local coordinate inversion $w = x(z)^{-1}$ at a simple pole.
- `PaperLib.Complex.SpectralCurve.residue_poly_eval_mul_deriv_eq_zero`,
  `PaperLib.Complex.SpectralCurve.residue_pow_mul_laurentBasis_one`,
  `PaperLib.Complex.SpectralCurve.iteratedResidueCoeffAt_laurentBasis`,
  `PaperLib.Complex.SpectralCurve.iteratedResidueCoeff_laurentBasis`,
  `PaperLib.Complex.SpectralCurve.iteratedResidueCoeffAt_laurentSum`,
  `PaperLib.Complex.SpectralCurve.iteratedResidueCoeff_laurentSum`: 1-variable and $n$-variable
  Laurent-basis orthogonality and finite-sum coefficient extraction.
- `PaperLib.Complex.SpectralCurve.residue_div_pow_tsum`,
  `PaperLib.Complex.SpectralCurve.neg_residue_pow_mul_analytic_inv`,
  `PaperLib.Complex.SpectralCurve.neg_residue_pow_mul_tsum_one`,
  `PaperLib.Complex.SpectralCurve.iteratedResidue_div_pow_tsum`,
  `PaperLib.Complex.SpectralCurve.isIteratedMeromorphicAt_div_pow_tsum`,
  `PaperLib.Complex.SpectralCurve.iteratedResidueCoeffAt_tsum`,
  `PaperLib.Complex.SpectralCurve.iteratedResidueCoeff_tsum`,
  `PaperLib.Complex.SpectralCurve.iteratedResidueCoeff_hasSum`: infinite-series and analytic
  generating function Laurent coefficient extraction in 1 and $n$ variables.
- `PaperLib.Complex.SpectralCurve.meromorphicOrderAt_inv_zero`: simple-pole order identity for
  $x(z) = 1/z$ at $z = 0$.

## References

- Rick Miranda, *Algebraic Curves and Riemann Surfaces*, American Mathematical Society, 1995,
  DOI `10.1090/gsm/005`.
- Otto Forster, *Lectures on Riemann Surfaces*, Springer, 1981,
  DOI `10.1007/978-1-4612-5961-9`.
- Bertrand Eynard and Nicolas Orantin, "Invariants of algebraic curves and topological expansion",
  *Communications in Number Theory and Physics*, 2007, DOI `10.4310/cntp.2007.v1.n2.a4`.
- Vincent Bouchard and Bertrand Eynard, "Reconstructing WKB from topological recursion",
  *Journal de l'École polytechnique — Mathématiques*, 2017, DOI `10.5802/jep.58`.
-/

public noncomputable section

open Filter Topology Metric Set

namespace PaperLib.Complex.SpectralCurve

/-! ### 1. Product Laurent Basis and Signed Iterated-Residue Extraction -/

section Definitions

/-- **Product Laurent differential basis**: for a coordinate map `x : ℂ → ℂ` and multi-index
`μ : Fin n → ℕ`, the $dz$-coefficient of $\prod_{i=1}^n x(z_i)^{-\mu_i - 1}\,dx(z_i)$. -/
@[expose]
def laurentBasis (x : ℂ → ℂ) {n : ℕ} (μ : Fin n → ℕ) (zs : Fin n → ℂ) : ℂ :=
  ∏ i : Fin n, x (zs i) ^ (-(μ i : ℤ) - 1) * deriv x (zs i)

@[grind =]
theorem laurentBasis_def (x : ℂ → ℂ) {n : ℕ} (μ : Fin n → ℕ) (zs : Fin n → ℂ) :
    laurentBasis x μ zs = ∏ i : Fin n, x (zs i) ^ (-(μ i : ℤ) - 1) * deriv x (zs i) :=
  rfl

/-- Equivalent division form `∏ i, deriv x (zs i) / x (zs i) ^ (μ i + 1)` of `laurentBasis`,
holding identically without non-vanishing hypotheses. -/
theorem laurentBasis_eq_prod_div (x : ℂ → ℂ) {n : ℕ} (μ : Fin n → ℕ) (zs : Fin n → ℂ) :
    laurentBasis x μ zs = ∏ i : Fin n, deriv x (zs i) / x (zs i) ^ (μ i + 1) := by
  rw [laurentBasis_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [show (-(μ i : ℤ) - 1 : ℤ) = -((μ i + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, inv_mul_eq_div]

@[simp, grind =]
theorem laurentBasis_zero (x : ℂ → ℂ) (μ : Fin 0 → ℕ) (zs : Fin 0 → ℂ) :
    laurentBasis x μ zs = 1 := by
  simp [laurentBasis_def]

theorem laurentBasis_one (x : ℂ → ℂ) (μ : Fin 1 → ℕ) (zs : Fin 1 → ℂ) :
    laurentBasis x μ zs = x (zs 0) ^ (-(μ 0 : ℤ) - 1) * deriv x (zs 0) := by
  simp [laurentBasis_def]

@[simp]
theorem laurentBasis_const (c : ℂ) {n : ℕ} (μ : Fin (n + 1) → ℕ) (zs : Fin (n + 1) → ℂ) :
    laurentBasis (fun _ ↦ c) μ zs = 0 := by
  rw [laurentBasis_def]
  exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 1))) (by simp)

/-- **Signed iterated-residue Laurent coefficient at a general pole tuple `p`**:
$(-1)^n \, \mathrm{Res}^{(n)}_p \bigl(\prod_{i=1}^n x(z_i)^{\mu_i} \cdot \omega(z)\bigr)$. -/
@[expose]
def iteratedResidueCoeffAt (x : ℂ → ℂ) {n : ℕ} (p : Fin n → ℂ) (μ : Fin n → ℕ)
    (ω : (Fin n → ℂ) → ℂ) : ℂ :=
  (-1 : ℂ) ^ n * iteratedResidue n (fun zs ↦ (∏ i : Fin n, x (zs i) ^ μ i) * ω zs) p

@[grind =]
theorem iteratedResidueCoeffAt_def (x : ℂ → ℂ) {n : ℕ} (p : Fin n → ℂ) (μ : Fin n → ℕ)
    (ω : (Fin n → ℂ) → ℂ) :
    iteratedResidueCoeffAt x p μ ω =
      (-1 : ℂ) ^ n * iteratedResidue n (fun zs ↦ (∏ i : Fin n, x (zs i) ^ μ i) * ω zs) p :=
  rfl

/-- **Signed iterated-residue Laurent coefficient at $z = 0$**:
$(-1)^n \, \mathrm{Res}^{(n)}_0 \bigl(\prod_{i=1}^n x(z_i)^{\mu_i} \cdot \omega(z)\bigr)$. -/
@[expose]
def iteratedResidueCoeff (x : ℂ → ℂ) {n : ℕ} (μ : Fin n → ℕ) (ω : (Fin n → ℂ) → ℂ) : ℂ :=
  (-1 : ℂ) ^ n * iteratedResidue n (fun zs ↦ (∏ i : Fin n, x (zs i) ^ μ i) * ω zs) 0

@[grind =]
theorem iteratedResidueCoeff_def (x : ℂ → ℂ) {n : ℕ} (μ : Fin n → ℕ) (ω : (Fin n → ℂ) → ℂ) :
    iteratedResidueCoeff x μ ω =
      (-1 : ℂ) ^ n * iteratedResidue n (fun zs ↦ (∏ i : Fin n, x (zs i) ^ μ i) * ω zs) 0 :=
  rfl

@[simp, grind =]
theorem iteratedResidueCoeff_eq_at_zero (x : ℂ → ℂ) {n : ℕ} (μ : Fin n → ℕ)
    (ω : (Fin n → ℂ) → ℂ) :
    iteratedResidueCoeff x μ ω = iteratedResidueCoeffAt x 0 μ ω :=
  rfl

@[simp]
theorem iteratedResidueCoeffAt_zero_fn (x : ℂ → ℂ) {n : ℕ} (p : Fin n → ℂ) (μ : Fin n → ℕ) :
    iteratedResidueCoeffAt x p μ (fun _ ↦ 0) = 0 := by
  simp [iteratedResidueCoeffAt_def]

theorem iteratedResidueCoeff_zero_fn (x : ℂ → ℂ) {n : ℕ} (μ : Fin n → ℕ) :
    iteratedResidueCoeff x μ (fun _ ↦ 0) = 0 :=
  iteratedResidueCoeffAt_zero_fn x 0 μ

@[simp]
theorem iteratedResidueCoeffAt_const_mul (x : ℂ → ℂ) {n : ℕ} (p : Fin n → ℂ) (μ : Fin n → ℕ)
    (c : ℂ) (ω : (Fin n → ℂ) → ℂ) :
    iteratedResidueCoeffAt x p μ (fun zs ↦ c * ω zs) = c * iteratedResidueCoeffAt x p μ ω := by
  rw [iteratedResidueCoeffAt_def, iteratedResidueCoeffAt_def,
    show (fun zs : Fin n → ℂ ↦ (∏ i : Fin n, x (zs i) ^ μ i) * (c * ω zs)) =
      fun zs ↦ c * ((∏ i : Fin n, x (zs i) ^ μ i) * ω zs) by ext zs; ring,
    iteratedResidue_const_mul]
  ring

theorem iteratedResidueCoeff_const_mul (x : ℂ → ℂ) {n : ℕ} (μ : Fin n → ℕ) (c : ℂ)
    (ω : (Fin n → ℂ) → ℂ) :
    iteratedResidueCoeff x μ (fun zs ↦ c * ω zs) = c * iteratedResidueCoeff x μ ω :=
  iteratedResidueCoeffAt_const_mul x 0 μ c ω

/-- Punctured-polydisk congruence for `iteratedResidueCoeffAt`. -/
theorem iteratedResidueCoeffAt_congr_nhdsNE {x : ℂ → ℂ} {n : ℕ} {p : Fin n → ℂ} {μ : Fin n → ℕ}
    {ω₁ ω₂ : (Fin n → ℂ) → ℂ}
    (h : ∃ U : Fin n → Set ℂ, (∀ i, U i ∈ 𝓝[≠] (p i)) ∧
      ∀ zs : Fin n → ℂ, (∀ i, zs i ∈ U i) → ω₁ zs = ω₂ zs) :
    iteratedResidueCoeffAt x p μ ω₁ = iteratedResidueCoeffAt x p μ ω₂ := by
  obtain ⟨U, hU, hω⟩ := h
  rw [iteratedResidueCoeffAt_def, iteratedResidueCoeffAt_def]
  congr 1
  exact iteratedResidue_congr_nhdsNE ⟨U, hU, fun zs hzs ↦ by rw [hω zs hzs]⟩

/-- Punctured-polydisk congruence for `iteratedResidueCoeff`. -/
theorem iteratedResidueCoeff_congr_nhdsNE {x : ℂ → ℂ} {n : ℕ} {μ : Fin n → ℕ}
    {ω₁ ω₂ : (Fin n → ℂ) → ℂ}
    (h : ∃ U : Fin n → Set ℂ, (∀ i, U i ∈ 𝓝[≠] (0 : ℂ)) ∧
      ∀ zs : Fin n → ℂ, (∀ i, zs i ∈ U i) → ω₁ zs = ω₂ zs) :
    iteratedResidueCoeff x μ ω₁ = iteratedResidueCoeff x μ ω₂ :=
  iteratedResidueCoeffAt_congr_nhdsNE h

end Definitions

/-! ### 2. Change of Variables and Simple-Pole Coordinate Inversion -/

section ChangeOfVariables

/-- **Multivariable change of variables for `iteratedResidue`**: if each `φ i` is analytic at `p i`
with nonzero derivative `deriv (φ i) (p i) ≠ 0`, then pulling back any function
`G : (Fin n → ℂ) → ℂ` along `φ` multiplied by the Jacobian `∏ i, deriv (φ i) (zs i)` preserves
`iteratedResidue` unconditionally. -/
theorem iteratedResidue_comp_mul_deriv :
    ∀ {n : ℕ} (G : (Fin n → ℂ) → ℂ) (φ : Fin n → ℂ → ℂ) (p : Fin n → ℂ),
      (∀ i, AnalyticAt ℂ (φ i) (p i)) →
      (∀ i, deriv (φ i) (p i) ≠ 0) →
      iteratedResidue n (fun zs ↦ G (fun i ↦ φ i (zs i)) * ∏ i, deriv (φ i) (zs i)) p =
        iteratedResidue n G (fun i ↦ φ i (p i))
  | 0, G, φ, p, _, _ => by
      simp only [iteratedResidue_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  | n + 1, G, φ, p, hφ, hφ' => by
      rw [iteratedResidue_succ, iteratedResidue_succ]
      have hinner :
          (fun z₀ ↦ iteratedResidue n
            (fun z' ↦ G (fun i ↦ φ i ((Fin.cons z₀ z' : Fin (n + 1) → ℂ) i)) *
              ∏ i : Fin (n + 1), deriv (φ i) ((Fin.cons z₀ z' : Fin (n + 1) → ℂ) i))
            (Fin.tail p)) =
          fun z₀ ↦ iteratedResidue n (fun w' ↦ G (Fin.cons (φ 0 z₀) w'))
              (Fin.tail (fun i ↦ φ i (p i))) * deriv (φ 0) z₀ := by
        ext z₀
        have hrw : (fun z' : Fin n → ℂ ↦
              G (fun i ↦ φ i ((Fin.cons z₀ z' : Fin (n + 1) → ℂ) i)) *
                ∏ i : Fin (n + 1), deriv (φ i) ((Fin.cons z₀ z' : Fin (n + 1) → ℂ) i)) =
            fun z' ↦ deriv (φ 0) z₀ *
              (G (Fin.cons (φ 0 z₀) (fun j ↦ φ j.succ (z' j))) *
                ∏ j : Fin n, deriv (φ j.succ) (z' j)) := by
          ext z'
          rw [Fin.prod_univ_succ, Fin.cons_zero]
          have harg : (fun i : Fin (n + 1) ↦ φ i ((Fin.cons z₀ z' : Fin (n + 1) → ℂ) i)) =
              Fin.cons (φ 0 z₀) (fun j ↦ φ j.succ (z' j)) := by
            ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
          rw [harg]
          simp only [Fin.cons_succ]
          ring
        rw [hrw, iteratedResidue_const_mul,
          iteratedResidue_comp_mul_deriv (fun w' ↦ G (Fin.cons (φ 0 z₀) w'))
            (fun j ↦ φ j.succ) (Fin.tail p) (fun j ↦ hφ j.succ) (fun j ↦ hφ' j.succ),
          mul_comm]
        rfl
      rw [hinner]
      convert TauCeti.Contour.residue_comp_mul_deriv
        (f := fun z₀ ↦ iteratedResidue n (fun z' ↦ G (Fin.cons z₀ z'))
          (Fin.tail (fun i ↦ φ i (p i)))) (hφ 0) (hφ' 0)

/-- **Local biholomorphic inversion at a simple pole**: if `meromorphicOrderAt x z₀ = -1`, then
there exists `φ : ℂ → ℂ` analytic at `z₀` with `φ z₀ = 0`, `deriv φ z₀ ≠ 0`, `φ =ᶠ[𝓝[≠] z₀] x⁻¹`,
and `deriv x =ᶠ[𝓝[≠] z₀] fun z ↦ -deriv φ z / φ z ^ 2`. -/
theorem exists_inv_analyticAt_of_meromorphicOrderAt_neg_one {x : ℂ → ℂ} {z₀ : ℂ}
    (hx_ord : meromorphicOrderAt x z₀ = -1) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ z₀ ∧ φ z₀ = 0 ∧ deriv φ z₀ ≠ 0 ∧
      (∀ᶠ z in 𝓝[≠] z₀, φ z ≠ 0 ∧ x z ≠ 0 ∧ φ z = (x z)⁻¹ ∧
        x z = (φ z)⁻¹ ∧ deriv x z = -deriv φ z / φ z ^ 2 ∧
        deriv x z / x z = -deriv φ z / φ z) := by
  have hx_mero : MeromorphicAt x z₀ :=
    meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [hx_ord]; decide)
  obtain ⟨g, hg_an, hg_ne, hgx⟩ := (meromorphicOrderAt_eq_int_iff hx_mero).mp hx_ord
  refine ⟨fun z ↦ (z - z₀) / g z, (analyticAt_id.sub analyticAt_const).div hg_an hg_ne,
    by simp, ?_, ?_⟩
  · have hhd : HasDerivAt (fun z ↦ (z - z₀) / g z)
        ((1 * g z₀ - (z₀ - z₀) * deriv g z₀) / g z₀ ^ 2) z₀ :=
      ((hasDerivAt_id' z₀).sub_const z₀).div hg_an.differentiableAt.hasDerivAt hg_ne
    rw [hhd.deriv]
    simp only [sub_self, zero_mul, sub_zero, one_mul]
    exact div_ne_zero hg_ne (pow_ne_zero 2 hg_ne)
  · have hg_ev_ne : ∀ᶠ z in 𝓝 z₀, g z ≠ 0 := hg_an.continuousAt.eventually_ne hg_ne
    have hφ_an : AnalyticAt ℂ (fun z ↦ (z - z₀) / g z) z₀ :=
      (analyticAt_id.sub analyticAt_const).div hg_an hg_ne
    have hinv_ev : x =ᶠ[𝓝[≠] z₀] fun z ↦ ((z - z₀) / g z)⁻¹ := by
      filter_upwards [hgx] with z hz
      rw [hz, zpow_neg_one, smul_eq_mul, inv_div, div_eq_inv_mul]
    filter_upwards [hinv_ev, hinv_ev.nhdsNE_deriv, self_mem_nhdsWithin,
      nhdsWithin_le_nhds hg_ev_ne, nhdsWithin_le_nhds hφ_an.eventually_analyticAt] with
        z hxz hdxz hzne hgz hφz
    have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hzne
    have hφne : (z - z₀) / g z ≠ 0 := div_ne_zero hsub hgz
    have hxne : x z ≠ 0 := by rw [hxz]; exact inv_ne_zero hφne
    have hdx_eq : deriv x z = -deriv (fun w ↦ (w - z₀) / g w) z / ((z - z₀) / g z) ^ 2 := by
      rw [hdxz, (hφz.differentiableAt.hasDerivAt.fun_inv hφne).deriv]
    refine ⟨hφne, hxne, by rw [hxz, inv_inv], hxz, hdx_eq, ?_⟩
    rw [hdx_eq, hxz]
    field_simp [hφne]

end ChangeOfVariables

/-! ### 3. Laurent-Basis Orthogonality and Finite-Sum Extraction -/

section Orthogonality

private lemma meromorphicAt_poly_eval {x : ℂ → ℂ} {z₀ : ℂ} (hx : MeromorphicAt x z₀)
    (P : Polynomial ℂ) : MeromorphicAt (fun z ↦ P.eval (x z)) z₀ :=
  Polynomial.induction_on' P
    (fun p q hp hq ↦ by
      rw [show (fun z ↦ (p + q).eval (x z)) = (fun z ↦ p.eval (x z)) + fun z ↦ q.eval (x z) by
        ext z; exact Polynomial.eval_add]
      exact hp.add hq)
    (fun m c ↦ by
      rw [show (fun z ↦ (Polynomial.monomial m c).eval (x z)) = (fun _ ↦ c) * (x ^ m) by
        ext z; exact Polynomial.eval_monomial]
      exact analyticAt_const.meromorphicAt.mul (hx.pow m))

/-- Exact polynomial differential $P(x(z)) \, x'(z)$ has zero residue at $z_0$ for any meromorphic
coordinate map $x$. -/
theorem residue_poly_eval_mul_deriv_eq_zero {x : ℂ → ℂ} {z₀ : ℂ} (hx : MeromorphicAt x z₀)
    (P : Polynomial ℂ) : TauCeti.Contour.residue (fun z ↦ P.eval (x z) * deriv x z) z₀ = 0 := by
  have hmono : ∀ m : ℕ, TauCeti.Contour.residue (fun z ↦ x z ^ m * deriv x z) z₀ = 0 := fun m ↦ by
    set G : ℂ → ℂ := fun w ↦ ((m : ℂ) + 1)⁻¹ * x w ^ (m + 1)
    have hG_mero : MeromorphicAt G z₀ := analyticAt_const.meromorphicAt.mul (hx.pow (m + 1))
    have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hev : (fun z ↦ x z ^ m * deriv x z) =ᶠ[𝓝[≠] z₀] deriv G := by
      filter_upwards [hx.eventually_analyticAt] with z hz
      have hd : HasDerivAt G (((m : ℂ) + 1)⁻¹ * (((m + 1 : ℕ) : ℂ) * x z ^ m * deriv x z)) z :=
        (hz.differentiableAt.hasDerivAt.pow (m + 1)).const_mul ((m : ℂ) + 1)⁻¹
      rw [hd.deriv]; push_cast; field_simp
    rw [TauCeti.Contour.residue_congr_nhdsNE hev, TauCeti.Contour.residue_deriv_eq_zero hG_mero]
  refine Polynomial.induction_on' P (fun p q hp hq ↦ ?_) (fun m c ↦ ?_)
  · rw [show (fun z ↦ (p + q).eval (x z) * deriv x z) =
        ((fun z ↦ p.eval (x z)) * deriv x) + ((fun z ↦ q.eval (x z)) * deriv x) by
        ext z; simp [Polynomial.eval_add, add_mul],
      TauCeti.Contour.residue_add ((meromorphicAt_poly_eval hx p).mul hx.deriv)
        ((meromorphicAt_poly_eval hx q).mul hx.deriv)]
    change TauCeti.Contour.residue (fun z ↦ p.eval (x z) * deriv x z) z₀ +
      TauCeti.Contour.residue (fun z ↦ q.eval (x z) * deriv x z) z₀ = 0
    rw [hp, hq, add_zero]
  · rw [show (fun z ↦ (Polynomial.monomial m c).eval (x z) * deriv x z) =
        fun z ↦ c * (x z ^ m * deriv x z) by ext z; simp [Polynomial.eval_monomial, mul_assoc],
      TauCeti.Contour.residue_const_mul, hmono m, mul_zero]

/-- **One-variable Laurent-basis orthogonality**: if `x` has a simple pole at `z₀`
(`meromorphicOrderAt x z₀ = -1`), then for all `k j : ℕ`,
$-\mathrm{Res}_{z = z_0}\bigl(x(z)^k \cdot x(z)^{-j-1} x'(z)\bigr) = \delta_{k, j}$. -/
theorem residue_pow_mul_laurentBasis_one {x : ℂ → ℂ} {z₀ : ℂ}
    (hx_ord : meromorphicOrderAt x z₀ = -1) (k j : ℕ) :
    -TauCeti.Contour.residue (fun z ↦ x z ^ k * (x z ^ (-(j : ℤ) - 1) * deriv x z)) z₀ =
      if k = j then 1 else 0 := by
  have hx_mero : MeromorphicAt x z₀ :=
    meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [hx_ord]; decide)
  have hx_ne : ∀ᶠ z in 𝓝[≠] z₀, x z ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hx_mero).mp (by rw [hx_ord]; decide)
  have hdiv : (fun z ↦ x z ^ k * (x z ^ (-(j : ℤ) - 1) * deriv x z)) =
      fun z ↦ x z ^ k * (deriv x z / x z ^ (j + 1)) := by
    ext z
    rw [show (-(j : ℤ) - 1 : ℤ) = -((j + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, inv_mul_eq_div]
  rw [hdiv]
  by_cases hkj : k = j
  · subst hkj
    have hev : (fun z ↦ x z ^ k * (deriv x z / x z ^ (k + 1))) =ᶠ[𝓝[≠] z₀] logDeriv x := by
      filter_upwards [hx_ne] with z hz; simp only [logDeriv_apply]; field_simp; ring
    simp only [↓reduceIte, TauCeti.Contour.residue_congr_nhdsNE hev,
      TauCeti.Contour.residue_logDeriv_eq_meromorphicOrderAt hx_mero hx_ord]
    norm_num
  · simp only [hkj, ↓reduceIte]
    set m : ℤ := (k : ℤ) - (j : ℤ)
    have hmC_ne : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Int.ofNat_inj.not.mpr hkj))
    set G : ℂ → ℂ := fun w ↦ (m : ℂ)⁻¹ * x w ^ m
    have hG_mero : MeromorphicAt G z₀ := analyticAt_const.meromorphicAt.mul (hx_mero.zpow m)
    have hev : (fun z ↦ x z ^ k * (deriv x z / x z ^ (j + 1))) =ᶠ[𝓝[≠] z₀] deriv G := by
      filter_upwards [hx_mero.eventually_analyticAt, hx_ne] with z hz hzne
      have hd : HasDerivAt G ((m : ℂ)⁻¹ * ((m * x z ^ (m - 1)) * deriv x z)) z :=
        ((hasDerivAt_zpow m (x z) (Or.inl hzne)).comp z
          hz.differentiableAt.hasDerivAt).const_mul (m : ℂ)⁻¹
      rw [hd.deriv]
      have hzp : x z ^ (m - 1) = x z ^ k / x z ^ (j + 1) := by
        rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hzne]
        congr 1; simp [m]; ring
      rw [hzp]; field_simp
    rw [TauCeti.Contour.residue_congr_nhdsNE hev, TauCeti.Contour.residue_deriv_eq_zero hG_mero,
      neg_zero]

/-- Equivalent division-form statement of `residue_pow_mul_laurentBasis_one`. -/
theorem residue_pow_mul_deriv_div_pow_one {x : ℂ → ℂ} {z₀ : ℂ}
    (hx_ord : meromorphicOrderAt x z₀ = -1) (k j : ℕ) :
    -TauCeti.Contour.residue (fun z ↦ x z ^ k * (deriv x z / x z ^ (j + 1))) z₀ =
      if k = j then 1 else 0 := by
  simpa only [show ∀ z : ℂ, x z ^ (-(j : ℤ) - 1) * deriv x z = deriv x z / x z ^ (j + 1) from
    fun z ↦ by rw [show (-(j : ℤ) - 1 : ℤ) = -((j + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, inv_mul_eq_div]] using residue_pow_mul_laurentBasis_one hx_ord k j

/-- **Multivariable Laurent-basis orthogonality at general simple poles**: if `x` has a simple
pole at each `p i`, then
`iteratedResidueCoeffAt x p k (laurentBasis x j) = if k = j then 1 else 0`. -/
theorem iteratedResidueCoeffAt_laurentBasis {x : ℂ → ℂ} {n : ℕ} {p : Fin n → ℂ}
    (hx_ord : ∀ i, meromorphicOrderAt x (p i) = -1) (k j : Fin n → ℕ) :
    iteratedResidueCoeffAt x p k (laurentBasis x j) = if k = j then 1 else 0 := by
  let g : Fin n → ℂ → ℂ := fun i z ↦ x z ^ k i * (x z ^ (-(j i : ℤ) - 1) * deriv x z)
  rw [iteratedResidueCoeffAt_def,
    show (fun zs : Fin n → ℂ ↦ (∏ i, x (zs i) ^ k i) * laurentBasis x j zs) =
      fun zs ↦ ∏ i, g i (zs i) by ext zs; rw [laurentBasis_def, ← Finset.prod_mul_distrib],
    iteratedResidue_prod g p, show (-1 : ℂ) ^ n = ∏ _i : Fin n, (-1 : ℂ) by simp,
    ← Finset.prod_mul_distrib]
  simp only [g, show ∀ i : Fin n,
      (-1 : ℂ) * TauCeti.Contour.residue (fun z ↦ x z ^ k i * (x z ^ (-(j i : ℤ) - 1) * deriv x z))
        (p i) = if k i = j i then 1 else 0 from
    fun i ↦ by simpa using residue_pow_mul_laurentBasis_one (hx_ord i) (k i) (j i)]
  by_cases h : k = j
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- **Multivariable Laurent-basis orthogonality at $z = 0$**: if `meromorphicOrderAt x 0 = -1`,
then `iteratedResidueCoeff x k (laurentBasis x j) = if k = j then 1 else 0`. -/
theorem iteratedResidueCoeff_laurentBasis {x : ℂ → ℂ} (hx_ord : meromorphicOrderAt x 0 = -1)
    {n : ℕ} (k j : Fin n → ℕ) :
    iteratedResidueCoeff x k (laurentBasis x j) = if k = j then 1 else 0 :=
  iteratedResidueCoeffAt_laurentBasis (fun _ ↦ hx_ord) k j

/-- **Finite Laurent-sum coefficient extraction at general simple poles**. -/
theorem iteratedResidueCoeffAt_laurentSum {x : ℂ → ℂ} {n : ℕ} {p : Fin n → ℂ}
    (hx_ord : ∀ i, meromorphicOrderAt x (p i) = -1) (S : Finset (Fin n → ℕ))
    (F : (Fin n → ℕ) → ℂ) (k : Fin n → ℕ) :
    iteratedResidueCoeffAt x p k (fun zs ↦ ∑ μ ∈ S, F μ * laurentBasis x μ zs) =
      if k ∈ S then F k else 0 := by
  have hx_mero : ∀ i, MeromorphicAt x (p i) := fun i ↦
    meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [hx_ord i]; decide)
  let g : (Fin n → ℕ) → Fin n → ℂ → ℂ :=
    fun μ i z ↦ x z ^ k i * (x z ^ (-(μ i : ℤ) - 1) * deriv x z)
  have hrw : (fun zs : Fin n → ℂ ↦ (∏ i, x (zs i) ^ k i) *
        ∑ μ ∈ S, F μ * laurentBasis x μ zs) =
      fun zs ↦ ∑ μ ∈ S, F μ * ∏ i, g μ i (zs i) := by
    ext zs; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [laurentBasis_def, ← mul_assoc, mul_comm (∏ i, x (zs i) ^ k i), mul_assoc,
      ← Finset.prod_mul_distrib]
  rw [iteratedResidueCoeffAt_def, hrw,
    (isIteratedMeromorphicAt_sum S fun μ _ ↦
      isIteratedMeromorphicAt_prod (F μ) (g μ) p fun i ↦
        ((hx_mero i).pow _).mul (((hx_mero i).zpow _).mul (hx_mero i).deriv)).2,
    Finset.mul_sum]
  have hterm : ∀ μ ∈ S, (-1 : ℂ) ^ n * iteratedResidue n
        (fun zs ↦ F μ * ∏ i, g μ i (zs i)) p = if k = μ then F μ else 0 := fun μ _ ↦ by
    rw [iteratedResidue_const_mul, mul_left_comm]
    have hprod : (fun zs : Fin n → ℂ ↦ ∏ i, g μ i (zs i)) =
        fun zs ↦ (∏ i, x (zs i) ^ k i) * laurentBasis x μ zs := by
      ext zs; rw [laurentBasis_def, Finset.prod_mul_distrib]
    rw [hprod, ← iteratedResidueCoeffAt_def, iteratedResidueCoeffAt_laurentBasis hx_ord k μ]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hkS : k ∈ S
  · simp only [hkS, ↓reduceIte]
    rw [Finset.sum_eq_single k (fun μ _ hμ ↦ by simp [Ne.symm hμ]) (fun hc ↦ absurd hkS hc)]
    simp
  · simp only [hkS, ↓reduceIte]
    exact Finset.sum_eq_zero fun μ hμ ↦ by have hne : k ≠ μ := fun h ↦ hkS (h ▸ hμ); simp [hne]

/-- **Finite Laurent-sum coefficient extraction at $z = 0$**. -/
theorem iteratedResidueCoeff_laurentSum {x : ℂ → ℂ} (hx_ord : meromorphicOrderAt x 0 = -1)
    {n : ℕ} (S : Finset (Fin n → ℕ)) (F : (Fin n → ℕ) → ℂ) (k : Fin n → ℕ) :
    iteratedResidueCoeff x k (fun zs ↦ ∑ μ ∈ S, F μ * laurentBasis x μ zs) =
      if k ∈ S then F k else 0 :=
  iteratedResidueCoeffAt_laurentSum (fun _ ↦ hx_ord) S F k

end Orthogonality

/-! ### 4. Infinite-Series and Analytic-Generating-Function Laurent Extraction -/

section InfiniteSeries

/-- A one-variable power series `∑' m, c m * w ^ m` whose weighted norms `‖c m‖ * r ^ m` are
summable for some `r > 0` is analytic at `0`. -/
theorem analyticAt_tsum_pow_of_summable {c : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hsum : Summable (fun m : ℕ ↦ ‖c m‖ * r ^ m)) :
    AnalyticAt ℂ (fun w : ℂ ↦ ∑' m : ℕ, c m * w ^ m) 0 := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hp_norm : ∀ m : ℕ, ‖p m‖ ≤ ‖c m‖ := fun m ↦ by
    dsimp only [p, FormalMultilinearSeries.ofScalars]; rw [norm_smul]
    refine mul_le_of_le_one_right (norm_nonneg _)
      ((ContinuousMultilinearMap.mkPiAlgebraFin ℂ m ℂ).opNorm_le_bound zero_le_one fun v ↦ ?_)
    simp only [ContinuousMultilinearMap.mkPiAlgebraFin_apply, one_mul, List.prod_ofFn]
    rw [norm_prod]
  let r₀ : NNReal := ⟨r, hr.le⟩
  have hp_sum : Summable (fun m : ℕ ↦ ‖p m‖ * (r₀ : ℝ) ^ m) :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr.le m))
      (fun m ↦ mul_le_mul_of_nonneg_right (hp_norm m) (pow_nonneg hr.le m)) hsum
  have hfp := p.hasFPowerSeriesOnBall
    (lt_of_lt_of_le (ENNReal.coe_pos.mpr hr) (p.le_radius_of_summable hp_sum))
  have hpsum : p.sum = fun w : ℂ ↦ ∑' m : ℕ, c m * w ^ m := by
    ext w
    simp [FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  rw [hpsum] at hfp; exact hfp.analyticAt

/-- **One-variable power-series residue extraction**: if `∑' m, ‖c m‖ * r ^ m` converges for some
`r > 0`, then `TauCeti.Contour.residue (fun w ↦ (∑' m, c m * w ^ m) / w ^ (k + 1)) 0 = c k`. -/
theorem residue_div_pow_tsum {c : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hsum : Summable (fun m : ℕ ↦ ‖c m‖ * r ^ m)) (k : ℕ) :
    TauCeti.Contour.residue (fun w ↦ (∑' m : ℕ, c m * w ^ m) / w ^ (k + 1)) 0 = c k := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hp_norm : ∀ m : ℕ, ‖p m‖ ≤ ‖c m‖ := fun m ↦ by
    dsimp only [p, FormalMultilinearSeries.ofScalars]
    rw [norm_smul]
    refine mul_le_of_le_one_right (norm_nonneg _)
      ((ContinuousMultilinearMap.mkPiAlgebraFin ℂ m ℂ).opNorm_le_bound zero_le_one fun v ↦ ?_)
    simp only [ContinuousMultilinearMap.mkPiAlgebraFin_apply, one_mul, List.prod_ofFn]
    rw [norm_prod]
  let r₀ : NNReal := ⟨r, hr.le⟩
  have hp_sum : Summable (fun m : ℕ ↦ ‖p m‖ * (r₀ : ℝ) ^ m) :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr.le m))
      (fun m ↦ mul_le_mul_of_nonneg_right (hp_norm m) (pow_nonneg hr.le m)) hsum
  have hrad_le : (r₀ : ENNReal) ≤ p.radius := p.le_radius_of_summable hp_sum
  have hrad_pos : 0 < p.radius := lt_of_lt_of_le (ENNReal.coe_pos.mpr hr) hrad_le
  have hfp := p.hasFPowerSeriesOnBall hrad_pos
  have hpsum : p.sum = fun w : ℂ ↦ ∑' m : ℕ, c m * w ^ m := by
    ext w
    simp [FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  rw [hpsum] at hfp
  have han : AnalyticAt ℂ (fun w : ℂ ↦ ∑' m : ℕ, c m * w ^ m) 0 := hfp.analyticAt
  have hres := TauCeti.Contour.residue_div_sub_pow_of_analyticAt han k
  simp only [sub_zero] at hres
  rw [hres]
  have hp_eq : p = FormalMultilinearSeries.ofScalars ℂ
      (fun m ↦ iteratedDeriv m (fun w : ℂ ↦ ∑' j : ℕ, c j * w ^ j) 0 / (m.factorial : ℂ)) :=
    hfp.hasFPowerSeriesAt.eq_formalMultilinearSeries han.hasFPowerSeriesAt
  exact (congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ hp_eq) k).symm

/-- **One-variable analytic generating-function extraction in `w = 1 / x(z)`**: if
`meromorphicOrderAt x z₀ = -1`, `h` is analytic at `0`, and
`ω(z) = h(x(z)⁻¹) * (x'(z) / x(z))` on a punctured neighborhood of `z₀`, then
$-\mathrm{Res}_{z = z_0}\bigl(x(z)^k \, \omega(z)\bigr) = h^{(k)}(0) / k!$ for every
$k \in \mathbb{N}$. -/
theorem neg_residue_pow_mul_analytic_inv {x h ω : ℂ → ℂ} {z₀ : ℂ}
    (hx_ord : meromorphicOrderAt x z₀ = -1) (hh : AnalyticAt ℂ h 0)
    (hω : ω =ᶠ[𝓝[≠] z₀] fun z ↦ h (x z)⁻¹ * (deriv x z / x z)) (k : ℕ) :
    -TauCeti.Contour.residue (fun z ↦ x z ^ k * ω z) z₀ =
      iteratedDeriv k h 0 / (k.factorial : ℂ) := by
  obtain ⟨φ, hφ_an, hφ0, hφ'_ne, hφ_ev⟩ :=
    exists_inv_analyticAt_of_meromorphicOrderAt_neg_one hx_ord
  have hev : (fun z ↦ x z ^ k * ω z) =ᶠ[𝓝[≠] z₀]
      fun z ↦ -(h (φ z) / φ z ^ (k + 1) * deriv φ z) := by
    filter_upwards [hω, hφ_ev] with z hωz ⟨hφne, _, hφinv, hxinv, _, hlog⟩
    rw [hωz, ← hφinv, hlog, hxinv, inv_pow]
    field_simp [hφne]
    ring
  rw [TauCeti.Contour.residue_congr_nhdsNE hev,
    show (fun z ↦ -(h (φ z) / φ z ^ (k + 1) * deriv φ z)) =
      fun z ↦ (-1 : ℂ) * (h (φ z) / φ z ^ (k + 1) * deriv φ z) by ext z; ring,
    TauCeti.Contour.residue_const_mul, neg_one_mul, neg_neg,
    TauCeti.Contour.residue_comp_mul_deriv (f := fun w ↦ h w / w ^ (k + 1)) hφ_an hφ'_ne, hφ0]
  simpa only [sub_zero] using TauCeti.Contour.residue_div_sub_pow_of_analyticAt hh k

/-- **One-variable infinite Laurent-series extraction**: if `meromorphicOrderAt x z₀ = -1`,
`∑' μ, ‖F μ‖ * r ^ μ` converges for some `r > 0`, and `ω` agrees on `𝓝[≠] z₀` with
`∑' μ, F μ * (x z ^ (-(μ : ℤ) - 1) * deriv x z)`, then
$-\mathrm{Res}_{z = z_0}\bigl(x(z)^k \, \omega(z)\bigr) = F(k)$ for every $k \in \mathbb{N}$. -/
theorem neg_residue_pow_mul_tsum_one {x ω : ℂ → ℂ} {z₀ : ℂ}
    (hx_ord : meromorphicOrderAt x z₀ = -1) {F : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hsum : Summable (fun μ : ℕ ↦ ‖F μ‖ * r ^ μ))
    (hω : ω =ᶠ[𝓝[≠] z₀] fun z ↦ ∑' μ : ℕ, F μ * (x z ^ (-(μ : ℤ) - 1) * deriv x z)) (k : ℕ) :
    -TauCeti.Contour.residue (fun z ↦ x z ^ k * ω z) z₀ = F k := by
  obtain ⟨φ, hφ_an, hφ0, hφ'_ne, hφ_ev⟩ :=
    exists_inv_analyticAt_of_meromorphicOrderAt_neg_one hx_ord
  have hev : (fun z ↦ x z ^ k * ω z) =ᶠ[𝓝[≠] z₀]
      fun z ↦ -(((∑' μ : ℕ, F μ * φ z ^ μ) / φ z ^ (k + 1)) * deriv φ z) := by
    filter_upwards [hω, hφ_ev] with z hωz ⟨hφne, _, hφinv, hxinv, _, hlog⟩
    rw [hωz]
    have hterm : (fun μ : ℕ ↦ F μ * (x z ^ (-(μ : ℤ) - 1) * deriv x z)) =
        fun μ : ℕ ↦ (F μ * φ z ^ μ) * (deriv x z / x z) := by
      ext μ
      rw [show (-(μ : ℤ) - 1 : ℤ) = -((μ + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, pow_succ, mul_inv, hφinv, inv_pow]
      ring
    rw [hterm, tsum_mul_right, hlog, hxinv, inv_pow]
    field_simp [hφne]
    ring
  rw [TauCeti.Contour.residue_congr_nhdsNE hev,
    show (fun z ↦ -(((∑' μ : ℕ, F μ * φ z ^ μ) / φ z ^ (k + 1)) * deriv φ z)) =
      fun z ↦ (-1 : ℂ) * (((∑' μ : ℕ, F μ * φ z ^ μ) / φ z ^ (k + 1)) * deriv φ z) by
      ext z; ring,
    TauCeti.Contour.residue_const_mul, neg_one_mul, neg_neg,
    TauCeti.Contour.residue_comp_mul_deriv
      (f := fun w ↦ (∑' μ : ℕ, F μ * w ^ μ) / w ^ (k + 1)) hφ_an hφ'_ne,
    hφ0, residue_div_pow_tsum hr hsum k]

/-- **Multivariable power-series iterated residue extraction at `0`**: if
`∑' μ, ‖F μ‖ * ∏ i, r i ^ μ i` converges with `∀ i, 0 < r i`, then the iterated residue at
`0` of `(∑' μ, F μ * ∏ i, ws i ^ μ i) / ∏ i, ws i ^ (k i + 1)` equals `F k`. -/
theorem iteratedResidue_div_pow_tsum :
    ∀ {n : ℕ} (F : (Fin n → ℕ) → ℂ) (r : Fin n → ℝ), (∀ i, 0 < r i) →
      Summable (fun μ : Fin n → ℕ ↦ ‖F μ‖ * ∏ i, r i ^ μ i) →
      ∀ k : Fin n → ℕ,
        iteratedResidue n
          (fun ws ↦ (∑' μ : Fin n → ℕ, F μ * ∏ i, ws i ^ μ i) / ∏ i, ws i ^ (k i + 1)) 0 = F k
  | 0, F, _, _, _, k => by
      simp only [iteratedResidue_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one, div_one]
      rw [tsum_fintype]
      simp only [Finset.univ_unique, Finset.sum_singleton]
      congr 1; exact Subsingleton.elim _ _
  | n + 1, F, r, hr, hsum, k => by
      let e : ((Fin n → ℕ) × ℕ) ≃ (Fin (n + 1) → ℕ) :=
        (Equiv.prodComm (Fin n → ℕ) ℕ).trans (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ))
      have he_apply : ∀ (μ' : Fin n → ℕ) (m : ℕ), e (μ', m) = Fin.cons m μ' := fun _ _ ↦ rfl
      have hsum_prod : Summable (fun q : (Fin n → ℕ) × ℕ ↦
          ‖F (Fin.cons q.2 q.1)‖ * (r 0 ^ q.2 * ∏ j : Fin n, r j.succ ^ q.1 j)) := by
        have h1 := (e.summable_iff).mpr hsum
        refine h1.congr fun q ↦ ?_
        simp only [Function.comp_apply, he_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hprod_nonneg : ∀ q : (Fin n → ℕ) × ℕ,
          0 ≤ ‖F (Fin.cons q.2 q.1)‖ * (r 0 ^ q.2 * ∏ j : Fin n, r j.succ ^ q.1 j) := fun q ↦
        mul_nonneg (norm_nonneg _)
          (mul_nonneg (pow_nonneg (hr 0).le _)
            (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hr j.succ).le _))
      obtain ⟨hsum_inner, hsum_outer⟩ := (summable_prod_of_nonneg hprod_nonneg).mp hsum_prod
      have hsum_slice : ∀ μ' : Fin n → ℕ,
          Summable (fun m : ℕ ↦ ‖F (Fin.cons m μ')‖ * r 0 ^ m) := fun μ' ↦ by
        have hpos : 0 < ∏ j : Fin n, r j.succ ^ μ' j :=
          Finset.prod_pos fun j _ ↦ pow_pos (hr j.succ) _
        have hcomp : Summable (fun m : ℕ ↦
            (‖F (Fin.cons m μ')‖ * r 0 ^ m) * ∏ j : Fin n, r j.succ ^ μ' j) :=
          (hsum_inner μ').congr fun m ↦ by ring
        simpa only [mul_inv_cancel_right₀ hpos.ne'] using
          hcomp.mul_right (∏ j : Fin n, r j.succ ^ μ' j)⁻¹
      rw [iteratedResidue_succ]
      have hcongr :
          (fun w₀ ↦ iteratedResidue n
            (fun w' ↦ (∑' μ : Fin (n + 1) → ℕ,
                F μ * ∏ i, (Fin.cons w₀ w' : Fin (n + 1) → ℂ) i ^ μ i) /
              ∏ i, (Fin.cons w₀ w' : Fin (n + 1) → ℂ) i ^ (k i + 1))
            (Fin.tail (0 : Fin (n + 1) → ℂ))) =ᶠ[𝓝[≠] (0 : ℂ)]
          fun w₀ ↦ (∑' m : ℕ, F (Fin.cons m (Fin.tail k)) * w₀ ^ m) / w₀ ^ (k 0 + 1) := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (hr 0)),
          self_mem_nhdsWithin] with w₀ hw₀ _
        have hw₀_le : ‖w₀‖ ≤ r 0 := (mem_ball_zero_iff.mp hw₀).le
        let G : (Fin n → ℕ) → ℂ := fun μ' ↦ ∑' m : ℕ, F (Fin.cons m μ') * w₀ ^ m
        have hG_sum : Summable (fun μ' : Fin n → ℕ ↦ ‖G μ'‖ * ∏ j : Fin n, r j.succ ^ μ' j) := by
          refine Summable.of_nonneg_of_le
            (fun μ' ↦ mul_nonneg (norm_nonneg _)
              (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hr j.succ).le _))
            (fun μ' ↦ ?_) hsum_outer
          have hm_norm : Summable (fun m : ℕ ↦ ‖F (Fin.cons m μ') * w₀ ^ m‖) :=
            Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
              rw [norm_mul, norm_pow]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw₀_le m)
                (norm_nonneg _)) (hsum_slice μ')
          have hG_le : ‖G μ'‖ ≤ ∑' m : ℕ, ‖F (Fin.cons m μ')‖ * r 0 ^ m := by
            calc ‖G μ'‖ ≤ ∑' m : ℕ, ‖F (Fin.cons m μ') * w₀ ^ m‖ := norm_tsum_le_tsum_norm hm_norm
              _ ≤ ∑' m : ℕ, ‖F (Fin.cons m μ')‖ * r 0 ^ m :=
                hm_norm.tsum_le_tsum (fun m ↦ by
                  rw [norm_mul, norm_pow]
                  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw₀_le m)
                    (norm_nonneg _)) (hsum_slice μ')
          calc ‖G μ'‖ * ∏ j : Fin n, r j.succ ^ μ' j
              ≤ (∑' m : ℕ, ‖F (Fin.cons m μ')‖ * r 0 ^ m) * ∏ j : Fin n, r j.succ ^ μ' j :=
                mul_le_mul_of_nonneg_right hG_le
                  (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hr j.succ).le _)
            _ = ∑' m : ℕ, ‖F (Fin.cons m μ')‖ * (r 0 ^ m * ∏ j : Fin n, r j.succ ^ μ' j) := by
                rw [← tsum_mul_right]; congr 1; ext m; ring
        have hpolydisk : ∃ U : Fin n → Set ℂ,
            (∀ j, U j ∈ 𝓝[≠] ((Fin.tail (0 : Fin (n + 1) → ℂ)) j)) ∧
            ∀ w' : Fin n → ℂ, (∀ j, w' j ∈ U j) →
              (∑' μ : Fin (n + 1) → ℕ, F μ * ∏ i, (Fin.cons w₀ w' : Fin (n + 1) → ℂ) i ^ μ i) /
                ∏ i, (Fin.cons w₀ w' : Fin (n + 1) → ℂ) i ^ (k i + 1) =
              (w₀ ^ (k 0 + 1))⁻¹ *
                ((∑' μ' : Fin n → ℕ, G μ' * ∏ j : Fin n, w' j ^ μ' j) /
                  ∏ j : Fin n, w' j ^ (Fin.tail k j + 1)) := by
          refine ⟨fun j ↦ Metric.ball 0 (r j.succ), fun j ↦
            nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (hr j.succ)), fun w' hw' ↦ ?_⟩
          have hdouble : Summable (fun q : (Fin n → ℕ) × ℕ ↦
              F (Fin.cons q.2 q.1) * (w₀ ^ q.2 * ∏ j : Fin n, w' j ^ q.1 j)) := by
            refine Summable.of_norm ?_
            refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hsum_prod
            rw [norm_mul, norm_mul, norm_pow, norm_prod]
            have hprod_le : (∏ j : Fin n, ‖w' j ^ q.1 j‖) ≤ ∏ j : Fin n, r j.succ ^ q.1 j := by
              gcongr with j _
              rw [norm_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp (hw' j)).le _
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw₀_le _) hprod_le
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (pow_nonneg (hr 0).le _))
              (norm_nonneg _)
          have htsum_eq :
              (∑' μ : Fin (n + 1) → ℕ, F μ * ∏ i, (Fin.cons w₀ w' : Fin (n + 1) → ℂ) i ^ μ i) =
              ∑' μ' : Fin n → ℕ, G μ' * ∏ j : Fin n, w' j ^ μ' j := by
            rw [← e.tsum_eq (fun μ ↦ F μ * ∏ i, (Fin.cons w₀ w' : Fin (n + 1) → ℂ) i ^ μ i)]
            have hsimp : (fun q : (Fin n → ℕ) × ℕ ↦
                  F (e q) * ∏ i, (Fin.cons w₀ w' : Fin (n + 1) → ℂ) i ^ (e q) i) =
                fun q ↦ F (Fin.cons q.2 q.1) * (w₀ ^ q.2 * ∏ j : Fin n, w' j ^ q.1 j) := by
              ext q; simp [he_apply, Fin.prod_univ_succ]
            rw [hsimp, hdouble.tsum_prod' hdouble.prod_factor]
            refine tsum_congr fun μ' ↦ ?_
            simp only [G, ← tsum_mul_right]
            exact tsum_congr fun m ↦ by ring
          rw [htsum_eq, Fin.prod_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ, Fin.tail]
          rw [div_mul_eq_div_div, div_eq_inv_mul]
          ring
        rw [iteratedResidue_congr_nhdsNE hpolydisk, iteratedResidue_const_mul,
          show (Fin.tail (0 : Fin (n + 1) → ℂ)) = (0 : Fin n → ℂ) by ext j; rfl,
          iteratedResidue_div_pow_tsum G (fun j ↦ r j.succ) (fun j ↦ hr j.succ) hG_sum
            (Fin.tail k),
          inv_mul_eq_div]
      rw [show (0 : Fin (n + 1) → ℂ) 0 = 0 from rfl,
        TauCeti.Contour.residue_congr_nhdsNE hcongr,
        residue_div_pow_tsum (hr 0) (hsum_slice (Fin.tail k)) (k 0)]
      congr 1
      exact Fin.cons_self_tail k

/-- **Iterated meromorphicity of multivariable Laurent power series**: if
`∑' μ, ‖F μ‖ * ∏ i, r i ^ μ i` converges with `∀ i, 0 < r i`, then
`(∑' μ, F μ * ∏ i, w_i^(μ_i)) / ∏ i, w_i^(k_i + 1)` satisfies `IsIteratedMeromorphicAt n _ 0`. -/
theorem isIteratedMeromorphicAt_div_pow_tsum :
    ∀ {n : ℕ} (F : (Fin n → ℕ) → ℂ) (r : Fin n → ℝ), (∀ i, 0 < r i) →
      Summable (fun μ : Fin n → ℕ ↦ ‖F μ‖ * ∏ i, r i ^ μ i) →
      ∀ k : Fin n → ℕ, IsIteratedMeromorphicAt n
        (fun ws ↦ (∑' μ : Fin n → ℕ, F μ * ∏ i, ws i ^ μ i) / ∏ i, ws i ^ (k i + 1)) 0
  | 0, _, _, _, _, _ => trivial
  | n + 1, F, r, hr, hsum, k => by
      let e : ((Fin n → ℕ) × ℕ) ≃ (Fin (n + 1) → ℕ) :=
        (Equiv.prodComm (Fin n → ℕ) ℕ).trans (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ))
      have hsum_prod : Summable (fun q : (Fin n → ℕ) × ℕ ↦
          ‖F (Fin.cons q.2 q.1)‖ * (r 0 ^ q.2 * ∏ j : Fin n, r j.succ ^ q.1 j)) :=
        ((e.summable_iff).mpr hsum).congr fun q ↦ by simp [e, Fin.prod_univ_succ]
      have hprod_nonneg : ∀ q : (Fin n → ℕ) × ℕ,
          0 ≤ ‖F (Fin.cons q.2 q.1)‖ * (r 0 ^ q.2 * ∏ j : Fin n, r j.succ ^ q.1 j) := fun q ↦
        mul_nonneg (norm_nonneg _) (mul_nonneg (pow_nonneg (hr 0).le _)
          (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hr j.succ).le _))
      obtain ⟨hsum_inner, hsum_outer⟩ := (summable_prod_of_nonneg hprod_nonneg).mp hsum_prod
      have hsum_slice : ∀ μ' : Fin n → ℕ,
          Summable (fun m : ℕ ↦ ‖F (Fin.cons m μ')‖ * r 0 ^ m) := fun μ' ↦ by
        have hpos : 0 < ∏ j : Fin n, r j.succ ^ μ' j :=
          Finset.prod_pos fun j _ ↦ pow_pos (hr j.succ) _
        have hcomp : Summable (fun m : ℕ ↦
            (‖F (Fin.cons m μ')‖ * r 0 ^ m) * ∏ j : Fin n, r j.succ ^ μ' j) :=
          (hsum_inner μ').congr fun m ↦ by ring
        simpa only [mul_inv_cancel_right₀ hpos.ne'] using
          hcomp.mul_right (∏ j : Fin n, r j.succ ^ μ' j)⁻¹
      let G : ℂ → (Fin n → ℕ) → ℂ := fun w₀ μ' ↦ ∑' m : ℕ, F (Fin.cons m μ') * w₀ ^ m
      have hball_prop : ∀ w₀ ∈ Metric.ball (0 : ℂ) (r 0),
          Summable (fun μ' : Fin n → ℕ ↦ ‖G w₀ μ'‖ * ∏ j : Fin n, r j.succ ^ μ' j) ∧
          (∃ U : Fin n → Set ℂ, (∀ j, U j ∈ 𝓝[≠] ((0 : Fin n → ℂ) j)) ∧
            ∀ w' : Fin n → ℂ, (∀ j, w' j ∈ U j) →
              (∑' μ : Fin (n + 1) → ℕ, F μ * ∏ i, (Fin.cons w₀ w' : Fin (n + 1) → ℂ) i ^ μ i) /
                ∏ i, (Fin.cons w₀ w' : Fin (n + 1) → ℂ) i ^ (k i + 1) =
              (w₀ ^ (k 0 + 1))⁻¹ * ((∑' μ' : Fin n → ℕ, G w₀ μ' * ∏ j : Fin n, w' j ^ μ' j) /
                ∏ j : Fin n, w' j ^ (Fin.tail k j + 1))) := fun w₀ hw₀ ↦ by
        have hw₀_le : ‖w₀‖ ≤ r 0 := (mem_ball_zero_iff.mp hw₀).le
        have hm_norm : ∀ μ' : Fin n → ℕ, Summable (fun m : ℕ ↦ ‖F (Fin.cons m μ') * w₀ ^ m‖) :=
          fun μ' ↦ Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (fun m ↦ by rw [norm_mul, norm_pow]; gcongr) (hsum_slice μ')
        have hG_sum : Summable (fun μ' : Fin n → ℕ ↦ ‖G w₀ μ'‖ * ∏ j : Fin n, r j.succ ^ μ' j) := by
          refine Summable.of_nonneg_of_le (fun μ' ↦ mul_nonneg (norm_nonneg _)
            (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hr j.succ).le _)) (fun μ' ↦ ?_) hsum_outer
          have hle : ‖G w₀ μ'‖ ≤ ∑' m : ℕ, ‖F (Fin.cons m μ')‖ * r 0 ^ m :=
            (norm_tsum_le_tsum_norm (hm_norm μ')).trans
              (Summable.tsum_le_tsum (fun m ↦ by rw [norm_mul, norm_pow]; gcongr)
                (hm_norm μ') (hsum_slice μ'))
          calc ‖G w₀ μ'‖ * ∏ j : Fin n, r j.succ ^ μ' j
              ≤ (∑' m : ℕ, ‖F (Fin.cons m μ')‖ * r 0 ^ m) * ∏ j : Fin n, r j.succ ^ μ' j :=
                mul_le_mul_of_nonneg_right hle
                  (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hr j.succ).le _)
            _ = ∑' m : ℕ, ‖F (Fin.cons m μ')‖ * (r 0 ^ m * ∏ j : Fin n, r j.succ ^ μ' j) := by
                rw [← tsum_mul_right]; exact tsum_congr fun m ↦ by ring
        refine ⟨hG_sum, fun j ↦ Metric.ball (0 : ℂ) (r j.succ),
          fun j ↦ nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (hr j.succ)), fun w' hw' ↦ ?_⟩
        have hdouble : Summable (fun q : (Fin n → ℕ) × ℕ ↦
            F (Fin.cons q.2 q.1) * (w₀ ^ q.2 * ∏ j : Fin n, w' j ^ q.1 j)) := by
          refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (fun q ↦ ?_) hsum_prod)
          rw [norm_mul, norm_mul, norm_pow, norm_prod]
          have hprod_le : (∏ j : Fin n, ‖w' j ^ q.1 j‖) ≤ ∏ j : Fin n, r j.succ ^ q.1 j := by
            gcongr with j _
            rw [norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp (hw' j)).le _
          exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw₀_le _)
            hprod_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (pow_nonneg (hr 0).le _))
            (norm_nonneg _)
        have htsum : (∑' μ : Fin (n + 1) → ℕ,
              F μ * ∏ i, (Fin.cons w₀ w' : Fin (n + 1) → ℂ) i ^ μ i) =
            ∑' μ' : Fin n → ℕ, G w₀ μ' * ∏ j : Fin n, w' j ^ μ' j := by
          rw [← e.tsum_eq (fun μ ↦ F μ * ∏ i, (Fin.cons w₀ w' : Fin (n + 1) → ℂ) i ^ μ i)]
          have hsimp : (fun q : (Fin n → ℕ) × ℕ ↦
                F (e q) * ∏ i, (Fin.cons w₀ w' : Fin (n + 1) → ℂ) i ^ (e q) i) =
              fun q ↦ F (Fin.cons q.2 q.1) * (w₀ ^ q.2 * ∏ j : Fin n, w' j ^ q.1 j) := by
            ext q; simp [e, Fin.prod_univ_succ]
          rw [hsimp, hdouble.tsum_prod' hdouble.prod_factor]
          refine tsum_congr fun μ' ↦ ?_
          simp only [G, ← tsum_mul_right]; exact tsum_congr fun m ↦ by ring
        rw [htsum, Fin.prod_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, Fin.tail]; rw [div_mul_eq_div_div, div_eq_inv_mul]; ring
      rw [isIteratedMeromorphicAt_succ]
      refine ⟨?_, ?_⟩
      · have hm : MeromorphicAt (fun w₀ ↦ (∑' m : ℕ, F (Fin.cons m (Fin.tail k)) * w₀ ^ m) /
            w₀ ^ (k 0 + 1)) 0 :=
          (analyticAt_tsum_pow_of_summable (hr 0) (hsum_slice (Fin.tail k))).meromorphicAt.div
            (analyticAt_id.pow (k 0 + 1)).meromorphicAt
        refine hm.congr ?_
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (hr 0)),
          self_mem_nhdsWithin] with w₀ hw₀ _
        obtain ⟨hG_sum, U, hU, hpolydisk⟩ := hball_prop w₀ hw₀
        rw [show (Fin.tail (0 : Fin (n + 1) → ℂ)) = 0 by ext j; rfl]; symm
        rw [iteratedResidue_congr_nhdsNE ⟨U, hU, hpolydisk⟩, iteratedResidue_const_mul,
          iteratedResidue_div_pow_tsum (G w₀) (fun j ↦ r j.succ) (fun j ↦ hr j.succ) hG_sum
            (Fin.tail k), inv_mul_eq_div]
      · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (hr 0)),
          self_mem_nhdsWithin] with w₀ hw₀ _
        obtain ⟨hG_sum, U, hU, hpolydisk⟩ := hball_prop w₀ hw₀
        rw [show (Fin.tail (0 : Fin (n + 1) → ℂ)) = 0 by ext j; rfl]
        exact isIteratedMeromorphicAt_congr_nhdsNE ⟨U, hU, fun w' hw' ↦ (hpolydisk w' hw').symm⟩
          (isIteratedMeromorphicAt_const_mul (w₀ ^ (k 0 + 1))⁻¹
            (isIteratedMeromorphicAt_div_pow_tsum (G w₀) (fun j ↦ r j.succ)
              (fun j ↦ hr j.succ) hG_sum (Fin.tail k)))

/-- **Multivariable infinite Laurent-series extraction at general simple poles**: if `x` has a
simple pole at each `p i`, `∑' μ, ‖F μ‖ * ∏ i, r i ^ μ i` converges with `∀ i, 0 < r i`, and `ω`
agrees on a punctured polydisk around `p` with the infinite Laurent series
`∑' μ, F μ * laurentBasis x μ zs`, then `iteratedResidueCoeffAt x p k ω = F k` for every
`k : Fin n → ℕ`. -/
theorem iteratedResidueCoeffAt_tsum {x : ℂ → ℂ} {n : ℕ} {p : Fin n → ℂ}
    (hx_ord : ∀ i, meromorphicOrderAt x (p i) = -1)
    {F : (Fin n → ℕ) → ℂ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hsum : Summable (fun μ : Fin n → ℕ ↦ ‖F μ‖ * ∏ i, r i ^ μ i))
    {ω : (Fin n → ℂ) → ℂ}
    (hω : ∃ U : Fin n → Set ℂ, (∀ i, U i ∈ 𝓝[≠] (p i)) ∧
      ∀ zs : Fin n → ℂ, (∀ i, zs i ∈ U i) → ω zs = ∑' μ : Fin n → ℕ, F μ * laurentBasis x μ zs)
    (k : Fin n → ℕ) :
    iteratedResidueCoeffAt x p k ω = F k := by
  have hinv : ∀ i : Fin n, ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ (p i) ∧ φ (p i) = 0 ∧ deriv φ (p i) ≠ 0 ∧
      (∀ᶠ z in 𝓝[≠] (p i), φ z ≠ 0 ∧ x z ≠ 0 ∧ φ z = (x z)⁻¹ ∧
        x z = (φ z)⁻¹ ∧ deriv x z = -deriv φ z / φ z ^ 2 ∧
        deriv x z / x z = -deriv φ z / φ z) :=
    fun i ↦ exists_inv_analyticAt_of_meromorphicOrderAt_neg_one (hx_ord i)
  choose φ hφ_an hφ0 hφ'_ne hφ_ev using hinv
  obtain ⟨U, hU, hω_eq⟩ := hω
  let V : Fin n → Set ℂ := fun i ↦
    U i ∩ {z | φ i z ≠ 0 ∧ x z ≠ 0 ∧ φ i z = (x z)⁻¹ ∧ x z = (φ i z)⁻¹ ∧
      deriv x z = -deriv (φ i) z / φ i z ^ 2 ∧ deriv x z / x z = -deriv (φ i) z / φ i z}
  have hV : ∀ i, V i ∈ 𝓝[≠] (p i) := fun i ↦ Filter.inter_mem (hU i) (hφ_ev i)
  let G : (Fin n → ℂ) → ℂ :=
    fun ws ↦ (∑' μ : Fin n → ℕ, F μ * ∏ i, ws i ^ μ i) / ∏ i, ws i ^ (k i + 1)
  have hcongr : ∃ W : Fin n → Set ℂ, (∀ i, W i ∈ 𝓝[≠] (p i)) ∧
      ∀ zs : Fin n → ℂ, (∀ i, zs i ∈ W i) →
        (∏ i : Fin n, x (zs i) ^ k i) * ω zs =
          (-1 : ℂ) ^ n * (G (fun i ↦ φ i (zs i)) * ∏ i : Fin n, deriv (φ i) (zs i)) := by
    refine ⟨V, hV, fun zs hzs ↦ ?_⟩
    rw [hω_eq zs fun i ↦ (hzs i).1]
    have hbasis : ∀ μ : Fin n → ℕ,
        laurentBasis x μ zs =
          (∏ i : Fin n, φ i (zs i) ^ μ i) * ∏ i : Fin n, deriv x (zs i) / x (zs i) := fun μ ↦ by
      rw [laurentBasis_eq_prod_div, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hφinv := (hzs i).2.2.2.1
      rw [pow_succ, hφinv, inv_pow]
      ring
    have htsum : (∑' μ : Fin n → ℕ, F μ * laurentBasis x μ zs) =
        (∑' μ : Fin n → ℕ, F μ * ∏ i : Fin n, φ i (zs i) ^ μ i) *
          ∏ i : Fin n, deriv x (zs i) / x (zs i) := by
      rw [← tsum_mul_right]
      exact tsum_congr fun μ ↦ by rw [hbasis μ, mul_assoc]
    rw [htsum]
    have hfactor : (∏ i : Fin n, x (zs i) ^ k i) * (∏ i : Fin n, deriv x (zs i) / x (zs i)) =
        (-1 : ℂ) ^ n * ((∏ i : Fin n, deriv (φ i) (zs i)) /
          ∏ i : Fin n, φ i (zs i) ^ (k i + 1)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib,
        show (-1 : ℂ) ^ n = ∏ _i : Fin n, (-1 : ℂ) by simp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hφne := (hzs i).2.1
      have hxinv := (hzs i).2.2.2.2.1
      have hlog := (hzs i).2.2.2.2.2.2
      rw [hlog, hxinv, inv_pow]
      field_simp [hφne]
      ring
    simp only [G]
    calc (∏ i : Fin n, x (zs i) ^ k i) *
          ((∑' μ : Fin n → ℕ, F μ * ∏ i : Fin n, φ i (zs i) ^ μ i) *
            ∏ i : Fin n, deriv x (zs i) / x (zs i))
        = (∑' μ : Fin n → ℕ, F μ * ∏ i : Fin n, φ i (zs i) ^ μ i) *
            ((∏ i : Fin n, x (zs i) ^ k i) * ∏ i : Fin n, deriv x (zs i) / x (zs i)) := by ring
      _ = (∑' μ : Fin n → ℕ, F μ * ∏ i : Fin n, φ i (zs i) ^ μ i) *
            ((-1 : ℂ) ^ n * ((∏ i : Fin n, deriv (φ i) (zs i)) /
              ∏ i : Fin n, φ i (zs i) ^ (k i + 1))) := by rw [hfactor]
      _ = (-1 : ℂ) ^ n *
            (((∑' μ : Fin n → ℕ, F μ * ∏ i : Fin n, φ i (zs i) ^ μ i) /
              ∏ i : Fin n, φ i (zs i) ^ (k i + 1)) *
            ∏ i : Fin n, deriv (φ i) (zs i)) := by ring
  rw [iteratedResidueCoeffAt_def, iteratedResidue_congr_nhdsNE hcongr, iteratedResidue_const_mul,
    ← mul_assoc, ← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, one_mul,
    iteratedResidue_comp_mul_deriv G φ p hφ_an hφ'_ne,
    show (fun i : Fin n ↦ φ i (p i)) = (0 : Fin n → ℂ) by ext i; exact hφ0 i]
  exact iteratedResidue_div_pow_tsum F r hr hsum k

/-- **Multivariable infinite Laurent-series extraction at $z = 0$**. -/
theorem iteratedResidueCoeff_tsum {x : ℂ → ℂ} (hx_ord : meromorphicOrderAt x 0 = -1)
    {n : ℕ} {F : (Fin n → ℕ) → ℂ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hsum : Summable (fun μ : Fin n → ℕ ↦ ‖F μ‖ * ∏ i, r i ^ μ i))
    {ω : (Fin n → ℂ) → ℂ}
    (hω : ∃ U : Fin n → Set ℂ, (∀ i, U i ∈ 𝓝[≠] (0 : ℂ)) ∧
      ∀ zs : Fin n → ℂ, (∀ i, zs i ∈ U i) → ω zs = ∑' μ : Fin n → ℕ, F μ * laurentBasis x μ zs)
    (k : Fin n → ℕ) :
    iteratedResidueCoeff x k ω = F k :=
  iteratedResidueCoeffAt_tsum (fun _ ↦ hx_ord) hr hsum hω k

/-- **`HasSum` form of multivariable infinite Laurent-series extraction at $z = 0$**. -/
theorem iteratedResidueCoeff_hasSum {x : ℂ → ℂ} (hx_ord : meromorphicOrderAt x 0 = -1)
    {n : ℕ} {F : (Fin n → ℕ) → ℂ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hsum : Summable (fun μ : Fin n → ℕ ↦ ‖F μ‖ * ∏ i, r i ^ μ i))
    {ω : (Fin n → ℂ) → ℂ}
    (hω : ∃ U : Fin n → Set ℂ, (∀ i, U i ∈ 𝓝[≠] (0 : ℂ)) ∧
      ∀ zs : Fin n → ℂ, (∀ i, zs i ∈ U i) →
        HasSum (fun μ : Fin n → ℕ ↦ F μ * laurentBasis x μ zs) (ω zs))
    (k : Fin n → ℕ) :
    iteratedResidueCoeff x k ω = F k := by
  obtain ⟨U, hU, hhas⟩ := hω
  exact iteratedResidueCoeff_tsum hx_ord hr hsum
    ⟨U, hU, fun zs hzs ↦ (hhas zs hzs).tsum_eq.symm⟩ k

end InfiniteSeries

/-! ### 5. Concrete Non-Vacuity Witnesses (`x(z) = 1 / z`) -/

section Witnesses

/-- Standard simple-pole witness: `z ↦ z⁻¹` has `meromorphicOrderAt` equal to `-1` at `0`. -/
theorem meromorphicOrderAt_inv_zero : meromorphicOrderAt (fun z : ℂ ↦ z⁻¹) 0 = -1 := by
  have hev : (fun z : ℂ ↦ z⁻¹) =ᶠ[𝓝[≠] (0 : ℂ)] fun z ↦ (z - 0) ^ (-1 : ℤ) • (1 : ℂ) :=
    Eventually.of_forall fun z ↦ by simp
  have hm : MeromorphicAt (fun z : ℂ ↦ z⁻¹) 0 :=
    MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr ⟨-1, fun _ ↦ 1, analyticAt_const, hev⟩
  exact (meromorphicOrderAt_eq_int_iff hm).mpr ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, hev⟩

/-- Concrete 1-variable infinite-series witness for `iteratedResidueCoeff_tsum` (`x(z) = 1 / z`):
extracting the `k = 2` coefficient of the geometric Laurent series
`∑' μ, (1 / 2) ^ μ * laurentBasis (·⁻¹) μ zs` gives `1 / 4 ≠ 0`. -/
private theorem laurentExtraction_witness_one :
    iteratedResidueCoeff (fun z : ℂ ↦ z⁻¹) (fun _ : Fin 1 ↦ 2)
      (fun zs ↦ ∑' μ : Fin 1 → ℕ, (1 / 2 : ℂ) ^ (μ 0) * laurentBasis (fun z : ℂ ↦ z⁻¹) μ zs) =
      1 / 4 := by
  have hgeom : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : Summable (fun μ : Fin 1 → ℕ ↦
      ‖(1 / 2 : ℂ) ^ (μ 0)‖ * ∏ i : Fin 1, (1 : ℝ) ^ μ i) := by
    let e : ℕ ≃ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm
    refine (e.summable_iff (f := fun μ : Fin 1 → ℕ ↦
      ‖(1 / 2 : ℂ) ^ (μ 0)‖ * ∏ i : Fin 1, (1 : ℝ) ^ μ i)).mp ?_
    refine hgeom.congr fun m ↦ ?_
    simp [e, norm_pow]
  have h := iteratedResidueCoeff_tsum meromorphicOrderAt_inv_zero (n := 1)
    (F := fun μ ↦ (1 / 2 : ℂ) ^ (μ 0)) (r := fun _ ↦ 1) (fun _ ↦ one_pos) hsum
    ⟨fun _ ↦ Set.univ, fun _ ↦ Filter.univ_mem, fun _ _ ↦ rfl⟩ (fun _ ↦ 2)
  rw [h]; norm_num

/-- Concrete 2-variable infinite-series witness for `iteratedResidueCoeff_tsum` (`x(z) = 1 / z`):
extracting the `(1, 2)` coefficient of the bivariate geometric Laurent series
`∑' μ, (1 / 2) ^ (μ 0 + μ 1) * laurentBasis (·⁻¹) μ zs` gives `1 / 8 ≠ 0`. -/
private theorem laurentExtraction_witness_two :
    iteratedResidueCoeff (fun z : ℂ ↦ z⁻¹) ![1, 2]
      (fun zs ↦ ∑' μ : Fin 2 → ℕ,
        (1 / 2 : ℂ) ^ (μ 0 + μ 1) * laurentBasis (fun z : ℂ ↦ z⁻¹) μ zs) =
      1 / 8 := by
  have hgeom : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hprod : Summable (fun q : ℕ × ℕ ↦ (1 / 2 : ℝ) ^ q.1 * (1 / 2 : ℝ) ^ q.2) :=
    hgeom.mul_of_nonneg hgeom (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hsum : Summable (fun μ : Fin 2 → ℕ ↦
      ‖(1 / 2 : ℂ) ^ (μ 0 + μ 1)‖ * ∏ i : Fin 2, (1 : ℝ) ^ μ i) := by
    let e : (ℕ × ℕ) ≃ (Fin 2 → ℕ) :=
      { toFun := fun q ↦ ![q.1, q.2]
        invFun := fun μ ↦ (μ 0, μ 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun μ ↦ by ext i; fin_cases i <;> rfl }
    refine (e.summable_iff (f := fun μ : Fin 2 → ℕ ↦
      ‖(1 / 2 : ℂ) ^ (μ 0 + μ 1)‖ * ∏ i : Fin 2, (1 : ℝ) ^ μ i)).mp ?_
    refine hprod.congr fun q ↦ ?_
    simp [e, pow_add, norm_pow]
  have h := iteratedResidueCoeff_tsum meromorphicOrderAt_inv_zero (n := 2)
    (F := fun μ ↦ (1 / 2 : ℂ) ^ (μ 0 + μ 1)) (r := fun _ ↦ 1) (fun _ ↦ one_pos) hsum
    ⟨fun _ ↦ Set.univ, fun _ ↦ Filter.univ_mem, fun _ _ ↦ rfl⟩ ![1, 2]
  rw [h]; norm_num

end Witnesses

end PaperLib.Complex.SpectralCurve

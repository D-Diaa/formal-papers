/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ShimuraVariety.StabilizedShimuraTraceVirtual.IsotypicVirtualRep
public import PaperLib.AlgebraicGeometry.ShimuraVariety.StabilizedShimuraTraceVirtual.KottwitzBaseChange
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring

/-!
# Algebraic Spectral-Matching Criterion and Isotypic Frobenius Recovery

This module formulates an abstract algebraic spectral-matching criterion combining the split-prime
spherical Hecke base-change evaluation of `KottwitzBaseChange` with the Vandermonde–Prony and
isotypic spectral recovery results of `IsotypicVirtualRep`. Taking the asymptotic large-`r` trace
identity—equating the alternating graded cohomology Frobenius–Hecke trace to the discrete
automorphic trace at the Kottwitz base-change test function for all `r ≥ r₀(f^p)`—as an explicit
input hypothesis rather than proving the geometric Kottwitz point-counting formula or the
Arthur–Selberg trace formula, the module isolates each `π_f`-isotypic graded component and recovers
its virtual eigenvalue spectrum, middle-degree dimension, all-exponent trace identities,
Eichler–Shimura characteristic polynomial, and shifted local $L$-factor. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `eulerPoincareTrace`, `automorphicMultiplicity`, `discreteAutomorphicTrace`: signed archimedean
  Euler–Poincaré trace $(-1)^{n-1}\chi_{\mathrm{EP}}(\pi_\infty \otimes \xi)$, total archimedean
  multiplicity $m(\pi_f, \xi) = \sum_{\pi_\infty} m_{\mathrm{disc}}(\pi_f \otimes \pi_\infty)
  (-1)^{n-1} \chi_{\mathrm{EP}}(\pi_\infty \otimes \xi)$, and discrete automorphic spectral trace
  against spherical and away-from-$p$ Hecke test functions.
* `gradedVirtualHeckeTrace`: alternating graded cohomology trace
  $\sum_i (-1)^{\mathrm{signShift} + i} \mathrm{Tr}((\Phi_i)^r \circ \rho_{H,i}(f^p))$.
* `shiftedSatakeParam`: shifted Satake parameter tuple $j \mapsto q_{\mathrm{half}}^{n-1} \alpha_j$.

## Main results

* `automorphicMultiplicity_nonneg`, `automorphicMultiplicity_pos`,
  `discreteAutomorphicTrace_eq_sum_automorphicMultiplicity`,
  `discreteAutomorphicTrace_kottwitzTransfer`, `discreteAutomorphicTrace_baseChange_kottwitzPhi`,
  `discreteAutomorphicTrace_kottwitzTransfer_complex`, `discreteAutomorphicTrace_of_separating`:
  archimedean multiplicity factoring, evaluation at the Kottwitz base-change test function
  $f_w^{(r)} = b_r(\phi_r)$, and isolation of a single finite component via a separating Hecke
  element.
* `gradedVirtualHeckeTrace_one`, `gradedVirtualHeckeTrace_eq_isotypic`,
  `gradedVirtualTrace_of_concentrated`, `gradedVirtualTrace_of_middle_degree`:
  isotypic isolation of the graded Frobenius–Hecke trace and collapse under degree concentration.
* `sum_shiftedSatakeParam_pow`, `kht_graded_isotypic_matching_of_trace_ge`,
  `kht_middle_degree_isotypic_matching`, `complex_shifted_euler_factor_arg`,
  `kht_middle_degree_complex_local_L_factor`: algebraic recovery from an asymptotic large-`r` trace
  identity of the virtual and middle-degree Frobenius eigenvalue multisets, exact dimension
  $\dim R_\xi(\pi_f) = n \cdot a(\pi_f)$, all-exponent trace identities (extending from
  $r \ge r_0(f^p)$ to all $r \ge 0$, in particular $r = 1$), Eichler–Shimura characteristic
  polynomial factorization, and local $L$-factor matching
  $\det(1 - T \mathrm{Frob}_w \mid R_\xi(\pi_f)) =
  \prod_{j=1}^n (1 - q_w^{(n-1)/2} \alpha_{w,j} T)^{a(\pi_f)} =
  L_w(s - (n-1)/2, \pi_w)^{-a(\pi_f)}$.

## References

* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
  (1992), 373–444, `doi:10.1090/s0894-0347-1992-1124982-1`.
* L. Clozel, *The fundamental lemma for stable base change*, Duke Math. J. 61 (1990), 255–302,
  `doi:10.1215/s0012-7094-90-06112-5`.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Annals
  of Mathematics Studies 151, Princeton University Press (2002),
  `doi:10.1515/9781400837205`.
-/

public section

namespace PaperLib.AlgebraicGeometry.ShimuraVariety.StabilizedShimuraTraceVirtual

open HeckeAlgebra HeckeAlgebra.AffineGL HeckeAlgebra.FiniteGL
open Polynomial

/-! ### Section 1: Archimedean Euler–Poincaré Multiplicity and Discrete Automorphic Trace -/

section DiscreteAutomorphicTrace

/-- Signed archimedean Euler–Poincaré trace $\mathrm{Tr}\pi_\infty(f_{\infty,\xi})
= (-1)^{n-1} \chi_{\mathrm{EP}}(\pi_\infty \otimes \xi)$ cast into a commutative ring `K`. -/
@[expose] def eulerPoincareTrace {K : Type*} [CommRing K] (n : ℕ) (ep : ℤ) : K :=
  (((-1 : ℤ) ^ (n - 1) * ep : ℤ) : K)

/-- Total archimedean Euler–Poincaré multiplicity
$m(\pi_f, \xi) = \sum_{\pi_\infty} m_{\mathrm{disc}}(\pi_f \otimes \pi_\infty)\,
(-1)^{n-1} \chi_{\mathrm{EP}}(\pi_\infty \otimes \xi) \in \mathbb{Z}$. -/
@[expose] def automorphicMultiplicity {ιf ιinf : Type*} [Fintype ιinf]
    (m_disc : ιf → ιinf → ℕ) (ep : ιinf → ℤ) (n : ℕ) (π_f : ιf) : ℤ :=
  ∑ π_inf : ιinf, (m_disc π_f π_inf : ℤ) * ((-1 : ℤ) ^ (n - 1) * ep π_inf)

/-- If every archimedean component occurring with positive discrete multiplicity satisfies
$(-1)^{n-1}\chi_{\mathrm{EP}}(\pi_\infty \otimes \xi) \ge 0$, then
$m(\pi_f, \xi) \ge 0$. -/
theorem automorphicMultiplicity_nonneg {ιf ιinf : Type*} [Fintype ιinf]
    (m_disc : ιf → ιinf → ℕ) (ep : ιinf → ℤ) (n : ℕ) (π_f : ιf)
    (hnonneg : ∀ π_inf : ιinf, 0 < m_disc π_f π_inf → 0 ≤ (-1 : ℤ) ^ (n - 1) * ep π_inf) :
    0 ≤ automorphicMultiplicity m_disc ep n π_f := by
  unfold automorphicMultiplicity
  refine Finset.sum_nonneg fun π_inf _ ↦ ?_
  by_cases hm : m_disc π_f π_inf = 0
  · simp [hm]
  · exact mul_nonneg (Int.natCast_nonneg _) (hnonneg π_inf (Nat.pos_of_ne_zero hm))

/-- **Tempered / discrete-series positivity of $m(\pi_f, \xi)$**: if all contributing archimedean
components have nonnegative signed Euler–Poincaré characteristic and at least one component has
strictly positive discrete multiplicity and strictly positive signed Euler–Poincaré characteristic,
then $m(\pi_f, \xi) > 0$. -/
theorem automorphicMultiplicity_pos {ιf ιinf : Type*} [Fintype ιinf]
    (m_disc : ιf → ιinf → ℕ) (ep : ιinf → ℤ) (n : ℕ) (π_f : ιf)
    (hnonneg : ∀ π_inf : ιinf, 0 < m_disc π_f π_inf → 0 ≤ (-1 : ℤ) ^ (n - 1) * ep π_inf)
    (hpos : ∃ π_inf : ιinf, 0 < m_disc π_f π_inf ∧ 0 < (-1 : ℤ) ^ (n - 1) * ep π_inf) :
    0 < automorphicMultiplicity m_disc ep n π_f := by
  rcases hpos with ⟨π₀, hm₀, hep₀⟩
  unfold automorphicMultiplicity
  refine Finset.sum_pos' (fun π_inf _ ↦ ?_) ⟨π₀, Finset.mem_univ π₀, ?_⟩
  · by_cases hm : m_disc π_f π_inf = 0
    · simp [hm]
    · exact mul_nonneg (Int.natCast_nonneg _) (hnonneg π_inf (Nat.pos_of_ne_zero hm))
  · exact mul_pos (Int.natCast_pos.mpr hm₀) hep₀

/-- The discrete automorphic trace
$\mathrm{Tr}(f_{\infty,\xi} f_p f^p \mid L^2_{\mathrm{disc}}) =
\sum_{\pi_f, \pi_\infty} m_{\mathrm{disc}}(\pi_f \otimes \pi_\infty)
\mathrm{Tr}\pi_\infty(f_{\infty,\xi})\,\widehat{f_p}(\alpha_{\pi_f})\,\chi_{\pi_f}(f^p)$
against a spherical Hecke operator `f_p : SphericalHecke t n hu` and an away-from-`p` Hecke
element `fAway : HAlg`. -/
@[expose] noncomputable def discreteAutomorphicTrace {K HAlg ιf ιinf : Type*}
    [CommRing K] [CommRing HAlg] [Algebra K HAlg] [Fintype ιf] [Fintype ιinf]
    (t : Kˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n))
    (m_disc : ιf → ιinf → ℕ) (trInf : ιinf → K) (α : ιf → Fin n → Kˣ)
    (χ : ιf → (HAlg →ₐ[K] K))
    (f_p : SphericalHecke t n hu) (fAway : HAlg) : K :=
  ∑ π_f : ιf, ∑ π_inf : ιinf,
    (m_disc π_f π_inf : K) * trInf π_inf * satakeEval t n hu (α π_f) f_p * χ π_f fAway

/-- Factoring the archimedean sum in `discreteAutomorphicTrace` expresses it in terms of the
Euler–Poincaré multiplicity `automorphicMultiplicity m_disc ep n π_f`. -/
theorem discreteAutomorphicTrace_eq_sum_automorphicMultiplicity {K HAlg ιf ιinf : Type*}
    [CommRing K] [CommRing HAlg] [Algebra K HAlg] [Fintype ιf] [Fintype ιinf]
    (t : Kˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n))
    (m_disc : ιf → ιinf → ℕ) (ep : ιinf → ℤ) (α : ιf → Fin n → Kˣ)
    (χ : ιf → (HAlg →ₐ[K] K))
    (f_p : SphericalHecke t n hu) (fAway : HAlg) :
    discreteAutomorphicTrace t n hu m_disc (fun π_inf ↦ eulerPoincareTrace n (ep π_inf)) α χ f_p
        fAway =
      ∑ π_f : ιf, (automorphicMultiplicity m_disc ep n π_f : K) *
        satakeEval t n hu (α π_f) f_p * χ π_f fAway := by
  unfold discreteAutomorphicTrace
  refine Finset.sum_congr rfl fun π_f _ ↦ ?_
  rw [automorphicMultiplicity, Int.cast_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun π_inf _ ↦ ?_
  simp [eulerPoincareTrace]

/-- Evaluating `discreteAutomorphicTrace` at Kottwitz's split-prime base-change test function
$f_w^{(r)} = b_r(\phi_r)$ yields the explicit Satake power-sum expansion. -/
theorem discreteAutomorphicTrace_kottwitzTransfer {K HAlg ιf ιinf : Type*}
    [CommRing K] [CommRing HAlg] [Algebra K HAlg] [Fintype ιf] [Fintype ιinf]
    (t : Kˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n))
    (m_disc : ιf → ιinf → ℕ) (ep : ιinf → ℤ) (α : ιf → Fin n → Kˣ)
    (χ : ιf → (HAlg →ₐ[K] K))
    (qHalf : K) (r : ℕ) (fAway : HAlg) :
    discreteAutomorphicTrace t n hu m_disc (fun π_inf ↦ eulerPoincareTrace n (ep π_inf)) α χ
        (kottwitzTransferHecke t n hu qHalf r) fAway =
      ∑ π_f : ιf, (automorphicMultiplicity m_disc ep n π_f : K) *
        (qHalf ^ (r * (n - 1)) * ∑ j : Fin n, (α π_f j : K) ^ r) * χ π_f fAway := by
  rw [discreteAutomorphicTrace_eq_sum_automorphicMultiplicity]
  refine Finset.sum_congr rfl fun π_f _ ↦ ?_
  rw [satakeEval_kottwitzTransferHecke]

/-- Evaluating `discreteAutomorphicTrace` at the explicit base-change image
`baseChangeHeckeHom n hu₁ hu₂ r (kottwitzPhiHecke t₁ n hu₁ qHalf r)` agrees with the Kottwitz
transfer expansion. -/
theorem discreteAutomorphicTrace_baseChange_kottwitzPhi {K HAlg ιf ιinf : Type*}
    [CommRing K] [CommRing HAlg] [Algebra K HAlg] [Fintype ιf] [Fintype ιinf]
    {t₁ t₂ : Kˣ} (n : ℕ) (hu₁ : IsUnit (poincarePolyUniv t₁ n))
    (hu₂ : IsUnit (poincarePolyUniv t₂ n))
    (m_disc : ιf → ιinf → ℕ) (ep : ιinf → ℤ) (α : ιf → Fin n → Kˣ)
    (χ : ιf → (HAlg →ₐ[K] K))
    (qHalf : K) (r : ℕ) (fAway : HAlg) :
    discreteAutomorphicTrace t₂ n hu₂ m_disc (fun π_inf ↦ eulerPoincareTrace n (ep π_inf)) α χ
        (baseChangeHeckeHom (t₁ := t₁) (t₂ := t₂) n hu₁ hu₂ r
          (kottwitzPhiHecke t₁ n hu₁ qHalf r)) fAway =
      ∑ π_f : ιf, (automorphicMultiplicity m_disc ep n π_f : K) *
        (qHalf ^ (r * (n - 1)) * ∑ j : Fin n, (α π_f j : K) ^ r) * χ π_f fAway := by
  rw [baseChangeHeckeHom_kottwitzPhiHecke, discreteAutomorphicTrace_kottwitzTransfer]

/-- Complex specialization of `discreteAutomorphicTrace_kottwitzTransfer` for $q_w > 0$ with
$q_{\mathrm{half}} = \sqrt{q_w} \in \mathbb{C}$, displaying the factor $q_w^{r(n-1)/2}$. -/
theorem discreteAutomorphicTrace_kottwitzTransfer_complex {HAlg ιf ιinf : Type*}
    [CommRing HAlg] [Algebra ℂ HAlg] [Fintype ιf] [Fintype ιinf]
    {q_w : ℝ} (hq : 0 < q_w) (t : ℂˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n))
    (m_disc : ιf → ιinf → ℕ) (ep : ιinf → ℤ) (α : ιf → Fin n → ℂˣ)
    (χ : ιf → (HAlg →ₐ[ℂ] ℂ)) (r : ℕ) (fAway : HAlg) :
    discreteAutomorphicTrace t n hu m_disc (fun π_inf ↦ eulerPoincareTrace n (ep π_inf)) α χ
        (kottwitzTransferHecke t n hu (Real.sqrt q_w : ℂ) r) fAway =
      ∑ π_f : ιf, (automorphicMultiplicity m_disc ep n π_f : ℂ) *
        (((q_w ^ (((r * (n - 1) : ℕ) : ℝ) / 2) : ℝ) : ℂ) * ∑ j : Fin n, (α π_f j : ℂ) ^ r) *
        χ π_f fAway := by
  rw [discreteAutomorphicTrace_kottwitzTransfer]
  refine Finset.sum_congr rfl fun π_f _ ↦ ?_
  rw [complex_sqrt_pow_eq_rpow hq n r]

/-- **Spectral isolation at a separating Hecke element**: when `e : HAlg` satisfies `χ π₀ e = 1`
and `χ π e = 0` for `π ≠ π₀`, `discreteAutomorphicTrace` at `kottwitzTransferHecke` isolates the
single `π₀`-term. -/
theorem discreteAutomorphicTrace_of_separating {K HAlg ιf ιinf : Type*}
    [CommRing K] [CommRing HAlg] [Algebra K HAlg] [Fintype ιf] [Fintype ιinf]
    (t : Kˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n))
    (m_disc : ιf → ιinf → ℕ) (ep : ιinf → ℤ) (α : ιf → Fin n → Kˣ)
    (χ : ιf → (HAlg →ₐ[K] K)) (qHalf : K) (r : ℕ)
    (π₀ : ιf) (e : HAlg) (he1 : χ π₀ e = 1) (he0 : ∀ π : ιf, π ≠ π₀ → χ π e = 0) :
    discreteAutomorphicTrace t n hu m_disc (fun π_inf ↦ eulerPoincareTrace n (ep π_inf)) α χ
        (kottwitzTransferHecke t n hu qHalf r) e =
      (automorphicMultiplicity m_disc ep n π₀ : K) *
        (qHalf ^ (r * (n - 1)) * ∑ j : Fin n, (α π₀ j : K) ^ r) := by
  classical
  rw [discreteAutomorphicTrace_kottwitzTransfer, Finset.sum_eq_single π₀]
  · rw [he1, mul_one]
  · intro π _ hne
    rw [he0 π hne, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ π₀) hmem

end DiscreteAutomorphicTrace

/-! ### Section 2: Graded Cohomology Frobenius–Hecke Trace and Isotypic Isolation -/

section GradedHeckeTrace

/-- Alternating graded cohomology trace
$\mathrm{Tr}(\mathrm{Frob}_w^r \times f^p \mid (-1)^{\mathrm{signShift}} [H^*_\xi]) =
\sum_i (-1)^{\mathrm{signShift} + i} \mathrm{Tr}((\Phi_i)^r \circ \rho_{H,i}(f^p))$. -/
@[expose] noncomputable def gradedVirtualHeckeTrace {K HAlg : Type*} [Field K]
    [CommRing HAlg] [Algebra K HAlg] {d : ℕ}
    (H : Fin (d + 1) → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (ρH : ∀ i, HAlg →ₐ[K] Module.End K (H i)) (Φ : ∀ i, Module.End K (H i))
    (signShift : ℕ) (r : ℕ) (fAway : HAlg) : K :=
  ∑ i : Fin (d + 1), (-1 : K) ^ (signShift + i.1) *
    LinearMap.trace K (H i) (((Φ i) ^ r) ∘ₗ ρH i fAway)

/-- At the unit Hecke element `1 : HAlg`, `gradedVirtualHeckeTrace` reduces to
`gradedVirtualTrace`. -/
@[simp]
theorem gradedVirtualHeckeTrace_one {K HAlg : Type*} [Field K]
    [CommRing HAlg] [Algebra K HAlg] {d : ℕ}
    (H : Fin (d + 1) → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (ρH : ∀ i, HAlg →ₐ[K] Module.End K (H i)) (Φ : ∀ i, Module.End K (H i))
    (signShift : ℕ) (r : ℕ) :
    gradedVirtualHeckeTrace H ρH Φ signShift r (1 : HAlg) =
      gradedVirtualTrace H Φ signShift r := by
  rw [gradedVirtualHeckeTrace, gradedVirtualTrace_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_one]
  rfl

/-- **Graded isotypic trace isolation**: if each degree `H i` decomposes internally into isotypic
subspaces for `χ`, and `e : HAlg` separates `π₀`, then `gradedVirtualHeckeTrace` at `e` equals the
`gradedVirtualTrace` of `Φ` restricted to the `π₀`-isotypic cohomology `H i (π₀)`. -/
theorem gradedVirtualHeckeTrace_eq_isotypic {K HAlg ιf : Type*} [Field K]
    [CommRing HAlg] [Algebra K HAlg] [Finite ιf] [DecidableEq ιf] {d : ℕ}
    (H : Fin (d + 1) → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    [∀ i, FiniteDimensional K (H i)]
    (ρH : ∀ i, HAlg →ₐ[K] Module.End K (H i)) (χ : ιf → (HAlg →ₐ[K] K))
    (hdec : ∀ i, DirectSum.IsInternal fun π ↦ isotypicSubspace (ρH i) (χ π))
    (Φ : ∀ i, Module.End K (H i)) (hcomm : ∀ i (f : HAlg), Commute (Φ i) (ρH i f))
    (signShift : ℕ) (π₀ : ιf) (e : HAlg)
    (he1 : χ π₀ e = 1) (he0 : ∀ π : ιf, π ≠ π₀ → χ π e = 0) (r : ℕ) :
    gradedVirtualHeckeTrace H ρH Φ signShift r e =
      gradedVirtualTrace (fun i ↦ isotypicSubspace (ρH i) (χ π₀))
        (fun i ↦ (Φ i).restrict (mem_isotypicSubspace_of_commute (ρH i) (χ π₀) (hcomm i)))
        signShift r := by
  rw [gradedVirtualHeckeTrace, gradedVirtualTrace_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [trace_pow_comp_hecke_eq_isotypic (ρH i) χ (hdec i) (Φ i) (hcomm i) π₀ e he1 he0 r]

/-- When a graded family of vector spaces is concentrated in a single degree `i₀` (all other
degrees are `Subsingleton`), `gradedVirtualTrace` reduces to the signed trace in degree `i₀`. -/
theorem gradedVirtualTrace_of_concentrated {K : Type*} [Field K] {d : ℕ}
    (H : Fin (d + 1) → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (Φ : ∀ i, Module.End K (H i)) (signShift : ℕ) (i₀ : Fin (d + 1))
    (hconc : ∀ i : Fin (d + 1), i ≠ i₀ → Subsingleton (H i)) (r : ℕ) :
    gradedVirtualTrace H Φ signShift r =
      (-1 : K) ^ (signShift + i₀.1) * LinearMap.trace K (H i₀) ((Φ i₀) ^ r) := by
  rw [gradedVirtualTrace_def, Finset.sum_eq_single i₀]
  · intro i _ hne
    have _ : Subsingleton (H i) := hconc i hne
    have hzero : (Φ i) ^ r = 0 := Subsingleton.elim _ _
    rw [hzero, map_zero, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ i₀) hmem

/-- When a graded family of vector spaces is concentrated in degree `i₀` with `i₀.1 = signShift`,
the sign $(-1)^{\mathrm{signShift} + i_0} = +1$ disappears and `gradedVirtualTrace` equals
`LinearMap.trace K (H i₀) ((Φ i₀) ^ r)`. -/
theorem gradedVirtualTrace_of_middle_degree {K : Type*} [Field K] {d : ℕ}
    (H : Fin (d + 1) → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (Φ : ∀ i, Module.End K (H i)) (signShift : ℕ) (i₀ : Fin (d + 1))
    (hi₀ : i₀.1 = signShift)
    (hconc : ∀ i : Fin (d + 1), i ≠ i₀ → Subsingleton (H i)) (r : ℕ) :
    gradedVirtualTrace H Φ signShift r = LinearMap.trace K (H i₀) ((Φ i₀) ^ r) := by
  rw [gradedVirtualTrace_of_concentrated H Φ signShift i₀ hconc r, hi₀, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_mul]

end GradedHeckeTrace

/-! ### Section 3: Algebraic Spectral-Matching Criterion, Eichler–Shimura, and Local $L$-Factors -/

section MainTraceMatching

/-- The shifted Satake parameter tuple $j \mapsto q_{\mathrm{half}}^{n-1} \alpha_j \in K^\times$. -/
@[expose] def shiftedSatakeParam {K : Type*} [CommRing K] (qHalf : Kˣ) (n : ℕ)
    (α : Fin n → Kˣ) : Fin n → Kˣ :=
  fun j ↦ qHalf ^ (n - 1) * α j

/-- Componentwise evaluation of `shiftedSatakeParam`. -/
@[simp, grind =]
theorem shiftedSatakeParam_apply {K : Type*} [CommRing K] (qHalf : Kˣ) (n : ℕ) (α : Fin n → Kˣ)
    (j : Fin n) :
    shiftedSatakeParam qHalf n α j = qHalf ^ (n - 1) * α j := by
  rfl

/-- Power-sum factorization for `shiftedSatakeParam`:
$\sum_j (q_{\mathrm{half}}^{n-1} \alpha_j)^r = q_{\mathrm{half}}^{r(n-1)} \sum_j \alpha_j^r$. -/
theorem sum_shiftedSatakeParam_pow {K : Type*} [CommRing K] (qHalf : Kˣ) (n : ℕ)
    (α : Fin n → Kˣ) (r : ℕ) :
    ∑ j : Fin n, ((shiftedSatakeParam qHalf n α j : Kˣ) : K) ^ r =
      (qHalf : K) ^ (r * (n - 1)) * ∑ j : Fin n, (α j : K) ^ r := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [shiftedSatakeParam_apply, Units.val_mul, Units.val_pow_eq_pow_val, mul_pow, ← pow_mul,
    mul_comm (n - 1) r]

/-- **Graded Virtual Algebraic Spectral-Matching Theorem**:
Taking as input an asymptotic trace identity—that for every away-from-`p` Hecke operator
`fAway : HAlg`, there exists a threshold `r₀(fAway)` such that for all `r ≥ r₀(fAway)`, the
alternating graded cohomology trace
$\mathrm{Tr}(\mathrm{Frob}_w^r \times f^p \mid (-1)^{n-1}[H^*_\xi])$ agrees with the discrete
automorphic trace at Kottwitz's base-change test function $f_w^{(r)} = b_r(\phi_r)$—isolating
the `π₀`-isotypic graded component $R^*_\xi(\pi_0)$ and applying Vandermonde–Prony uniqueness
recovers:
1. Exact virtual eigenvalue spectrum in `Kˣ →₀ ℤ`;
2. Exact trace formula for **all** natural exponents `r : ℕ` (including `r = 0` and `r = 1`);
3. Exact virtual power-sum identity for **all** integer exponents `r : ℤ`;
4. Exact shifted Euler characteristic
   $\sum_i (-1)^{(n-1)+i} \dim R^i_\xi(\pi_0) = n \cdot m(\pi_0,\xi)$. -/
theorem kht_graded_isotypic_matching_of_trace_ge {K HAlg ιf ιinf : Type*}
    [Field K] [IsAlgClosed K] [CharZero K]
    [CommRing HAlg] [Algebra K HAlg] [Fintype ιf] [DecidableEq ιf] [Fintype ιinf]
    (t : Kˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n)) (qHalf : Kˣ)
    {d : ℕ} (H : Fin (d + 1) → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    [∀ i, FiniteDimensional K (H i)]
    (ρH : ∀ i, HAlg →ₐ[K] Module.End K (H i)) (Φ : ∀ i, Module.End K (H i))
    (hΦ : ∀ i, IsUnit (Φ i)) (hcomm : ∀ i (f : HAlg), Commute (Φ i) (ρH i f))
    (χ : ιf → (HAlg →ₐ[K] K)) (hχ : Function.Injective χ)
    (hdec : ∀ i, DirectSum.IsInternal fun π ↦ isotypicSubspace (ρH i) (χ π))
    (m_disc : ιf → ιinf → ℕ) (ep : ιinf → ℤ) (α : ιf → Fin n → Kˣ)
    (hmatch : ∀ fAway : HAlg, ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
      gradedVirtualHeckeTrace H ρH Φ (n - 1) r fAway =
        discreteAutomorphicTrace t n hu m_disc (fun π_inf ↦ eulerPoincareTrace n (ep π_inf)) α χ
          (kottwitzTransferHecke t n hu (qHalf : K) r) fAway)
    (π₀ : ιf) :
    let R : Fin (d + 1) → Type _ := fun i ↦ isotypicSubspace (ρH i) (χ π₀)
    let Φ_R : ∀ i, Module.End K (R i) :=
      fun i ↦ (Φ i).restrict (mem_isotypicSubspace_of_commute (ρH i) (χ π₀) (hcomm i))
    let hΦ_R : ∀ i, IsUnit (Φ_R i) :=
      fun i ↦ (LinearMap.isUnit_iff_ker_eq_bot (Φ_R i)).mpr <|
        ((LinearMap.ker_restrict _).trans
          (congrArg (Submodule.comap (isotypicSubspace (ρH i) (χ π₀)).subtype)
            ((LinearMap.isUnit_iff_ker_eq_bot (Φ i)).mp (hΦ i)))).trans
          ((Submodule.comap_bot _).trans (Submodule.ker_subtype _))
    let m : ℤ := automorphicMultiplicity m_disc ep n π₀
    let μ : Fin n → Kˣ := shiftedSatakeParam qHalf n (α π₀)
    gradedEigSpectrum R Φ_R hΦ_R (n - 1) = m • ∑ j : Fin n, Finsupp.single (μ j) (1 : ℤ) ∧
      (∀ r : ℕ, gradedVirtualTrace R Φ_R (n - 1) r =
        (m : K) * ((qHalf : K) ^ (r * (n - 1)) * ∑ j : Fin n, (α π₀ j : K) ^ r)) ∧
      (∀ r : ℤ, virtualPowerSum (gradedEigSpectrum R Φ_R hΦ_R (n - 1)) r =
        (m : K) * ∑ j : Fin n, ((μ j ^ r : Kˣ) : K)) ∧
      ∑ i : Fin (d + 1), (-1 : ℤ) ^ ((n - 1) + i.1) * (Module.finrank K (R i) : ℤ) =
        (n : ℤ) * m := by
  intro R Φ_R hΦ_R m μ
  obtain ⟨e, he1, he0⟩ := exists_separating_hecke_element χ hχ π₀
  obtain ⟨r₀, hr₀⟩ := hmatch e
  have htr : ∀ r : ℕ, r₀ ≤ r →
      gradedVirtualTrace R Φ_R (n - 1) r = (m : K) * ∑ j : Fin n, (μ j : K) ^ r := by
    intro r hr
    have h1 := hr₀ r hr
    rw [gradedVirtualHeckeTrace_eq_isotypic H ρH χ hdec Φ hcomm (n - 1) π₀ e he1 he0 r,
      discreteAutomorphicTrace_of_separating t n hu m_disc ep α χ (qHalf : K) r π₀ e he1 he0] at h1
    rw [h1, sum_shiftedSatakeParam_pow]
  obtain ⟨hspec, hall, heuler⟩ :=
    gradedEigSpectrum_eq_of_trace_eq_ge R Φ_R hΦ_R (n - 1) m μ htr
  refine ⟨hspec, fun r ↦ ?_, fun r ↦ ?_, heuler⟩
  · rw [hall r, sum_shiftedSatakeParam_pow]
  · rw [hspec, virtualPowerSum_zsmul, virtualPowerSum_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp

/-- **Middle-Degree Isotypic Recovery, Dimension, Eichler–Shimura, and Local $L$-Factor**:
Under the asymptotic trace-matching input of `kht_graded_isotypic_matching_of_trace_ge`, if `0 < n`
and the `π₀`-isotypic cohomology is concentrated in middle degree `i₀` (`i₀.1 = n - 1`), then the
Euler–Poincaré multiplicity $m(\pi_0, \xi)$ is automatically nonnegative, and setting
$a(\pi_0) = m(\pi_0, \xi) \in \mathbb{N}$ and $R_\xi(\pi_0) = H^{n-1}_\xi(\pi_0)$ yields:
1. `(a : ℤ) = automorphicMultiplicity m_disc ep n π₀`;
2. Exact Frobenius eigenvalue multiset:
   `Φ_R.charpoly.roots = a • (Finset.univ.val.map fun j ↦ (qHalf : K) ^ (n - 1) * (α π₀ j : K))`;
3. Exact dimension: `Module.finrank K R = n * a`;
4. Exact trace identity for **all** `r : ℕ` (including `r = 1`);
5. Exact local $L$-factor / Hecke polynomial matching:
   `LinearMap.projectiveCharpolyRev Φ_R = (heckeCharPoly t n hu (qHalf : K) (α π₀)) ^ a` and
   `LinearMap.projectiveCharpolyRev Φ_R = ∏ j, (1 - C (qHalf^(n-1) * α_j) * X) ^ a`;
6. Eichler–Shimura characteristic polynomial factorization and Cayley–Hamilton annihilation of
   `Φ_R`. -/
theorem kht_middle_degree_isotypic_matching {K HAlg ιf ιinf : Type*}
    [Field K] [IsAlgClosed K] [CharZero K]
    [CommRing HAlg] [Algebra K HAlg] [Fintype ιf] [DecidableEq ιf] [Fintype ιinf]
    (t : Kˣ) {n : ℕ} (hn : 0 < n) (hu : IsUnit (poincarePolyUniv t n)) (qHalf : Kˣ)
    {d : ℕ} (H : Fin (d + 1) → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    [∀ i, FiniteDimensional K (H i)]
    (ρH : ∀ i, HAlg →ₐ[K] Module.End K (H i)) (Φ : ∀ i, Module.End K (H i))
    (hΦ : ∀ i, IsUnit (Φ i)) (hcomm : ∀ i (f : HAlg), Commute (Φ i) (ρH i f))
    (χ : ιf → (HAlg →ₐ[K] K)) (hχ : Function.Injective χ)
    (hdec : ∀ i, DirectSum.IsInternal fun π ↦ isotypicSubspace (ρH i) (χ π))
    (m_disc : ιf → ιinf → ℕ) (ep : ιinf → ℤ) (α : ιf → Fin n → Kˣ)
    (hmatch : ∀ fAway : HAlg, ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
      gradedVirtualHeckeTrace H ρH Φ (n - 1) r fAway =
        discreteAutomorphicTrace t n hu m_disc (fun π_inf ↦ eulerPoincareTrace n (ep π_inf)) α χ
          (kottwitzTransferHecke t n hu (qHalf : K) r) fAway)
    (π₀ : ιf) (i₀ : Fin (d + 1)) (hi₀ : i₀.1 = n - 1)
    (hconc : ∀ i : Fin (d + 1), i ≠ i₀ → Subsingleton (isotypicSubspace (ρH i) (χ π₀))) :
    let R := isotypicSubspace (ρH i₀) (χ π₀)
    let Φ_R : Module.End K R :=
      (Φ i₀).restrict (mem_isotypicSubspace_of_commute (ρH i₀) (χ π₀) (hcomm i₀))
    let a : ℕ := (automorphicMultiplicity m_disc ep n π₀).toNat
    (a : ℤ) = automorphicMultiplicity m_disc ep n π₀ ∧
      Φ_R.charpoly.roots =
        a • (Finset.univ.val.map fun j ↦ (qHalf : K) ^ (n - 1) * (α π₀ j : K)) ∧
      Module.finrank K R = n * a ∧
      (∀ r : ℕ, LinearMap.trace K R (Φ_R ^ r) =
        (a : K) * ((qHalf : K) ^ (r * (n - 1)) * ∑ j : Fin n, (α π₀ j : K) ^ r)) ∧
      LinearMap.projectiveCharpolyRev Φ_R =
        (heckeCharPoly t n hu (qHalf : K) (α π₀)) ^ a ∧
      LinearMap.projectiveCharpolyRev Φ_R =
        ∏ j : Fin n, (1 - Polynomial.C ((qHalf : K) ^ (n - 1) * (α π₀ j : K)) * Polynomial.X) ^ a ∧
      Φ_R.charpoly =
        (∏ j : Fin n,
          (Polynomial.X - Polynomial.C ((qHalf : K) ^ (n - 1) * (α π₀ j : K)))) ^ a ∧
      Polynomial.aeval Φ_R
        ((∏ j : Fin n,
          (Polynomial.X - Polynomial.C ((qHalf : K) ^ (n - 1) * (α π₀ j : K)))) ^ a) = 0 := by
  intro R Φ_R a
  obtain ⟨_, hall_graded, _, heuler⟩ :=
    kht_graded_isotypic_matching_of_trace_ge t n hu qHalf H ρH Φ hΦ hcomm χ hχ hdec m_disc ep α
      hmatch π₀
  have heuler_mid :
      (Module.finrank K R : ℤ) = (n : ℤ) * automorphicMultiplicity m_disc ep n π₀ := by
    rw [← heuler, Finset.sum_eq_single i₀]
    · rw [hi₀, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · intro i _ hne
      have _ : Subsingleton (isotypicSubspace (ρH i) (χ π₀)) := hconc i hne
      simp [Module.finrank_zero_of_subsingleton]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  have hm_nonneg : 0 ≤ automorphicMultiplicity m_disc ep n π₀ := by
    have hprod : 0 ≤ (n : ℤ) * automorphicMultiplicity m_disc ep n π₀ := by
      rw [← heuler_mid]; exact Int.natCast_nonneg _
    exact nonneg_of_mul_nonneg_right hprod (Int.natCast_pos.mpr hn)
  have ha_eq : (a : ℤ) = automorphicMultiplicity m_disc ep n π₀ := Int.toNat_of_nonneg hm_nonneg
  have hΦ_R : IsUnit Φ_R := by
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_restrict,
      (LinearMap.isUnit_iff_ker_eq_bot (Φ i₀)).mp (hΦ i₀),
      Submodule.comap_bot, Submodule.ker_subtype]
  let μ : Fin n → Kˣ := shiftedSatakeParam qHalf n (α π₀)
  have htr_R : ∀ r : ℕ, 0 ≤ r →
      LinearMap.trace K R (Φ_R ^ r) = (a : K) * ∑ j : Fin n, (μ j : K) ^ r := by
    intro r _
    have hg := hall_graded r
    rw [gradedVirtualTrace_of_middle_degree (fun i ↦ isotypicSubspace (ρH i) (χ π₀))
      (fun i ↦ (Φ i).restrict (mem_isotypicSubspace_of_commute (ρH i) (χ π₀) (hcomm i)))
      (n - 1) i₀ hi₀ hconc r] at hg
    rw [hg, ← ha_eq, Int.cast_natCast, sum_shiftedSatakeParam_pow]
  obtain ⟨hroots, hdim, hall, hrev⟩ :=
    roots_charpoly_eq_of_trace_pow_eq_ge Φ_R hΦ_R a μ htr_R
  have hmu_val : ∀ j : Fin n, (μ j : K) = (qHalf : K) ^ (n - 1) * (α π₀ j : K) := fun j ↦ by
    simp [μ, shiftedSatakeParam_apply]
  have hroots' : Φ_R.charpoly.roots =
      a • (Finset.univ.val.map fun j ↦ (qHalf : K) ^ (n - 1) * (α π₀ j : K)) := by
    simpa [hmu_val] using hroots
  have hall' : ∀ r : ℕ, LinearMap.trace K R (Φ_R ^ r) =
      (a : K) * ((qHalf : K) ^ (r * (n - 1)) * ∑ j : Fin n, (α π₀ j : K) ^ r) := fun r ↦ by
    rw [hall r, sum_shiftedSatakeParam_pow]
  have hrev' : LinearMap.projectiveCharpolyRev Φ_R =
      ∏ j : Fin n,
        (1 - Polynomial.C ((qHalf : K) ^ (n - 1) * (α π₀ j : K)) * Polynomial.X) ^ a := by
    simpa [hmu_val] using hrev
  have hrev_hecke : LinearMap.projectiveCharpolyRev Φ_R =
      (heckeCharPoly t n hu (qHalf : K) (α π₀)) ^ a := by
    rw [hrev', heckeCharPoly_eq_prod, Finset.prod_pow]
  have hcharpoly : Φ_R.charpoly =
      (∏ j : Fin n,
        (Polynomial.X - Polynomial.C ((qHalf : K) ^ (n - 1) * (α π₀ j : K)))) ^ a := by
    have hcard : Φ_R.charpoly.roots.card = Φ_R.charpoly.natDegree := by
      rw [card_roots_charpoly, LinearMap.charpoly_natDegree]
    have hprod :=
      (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq Φ_R.charpoly_monic hcard).symm
    rw [hprod, hroots', Multiset.map_nsmul, Multiset.prod_nsmul, Multiset.map_map]
    rfl
  have haeval : Polynomial.aeval Φ_R
      ((∏ j : Fin n,
        (Polynomial.X - Polynomial.C ((qHalf : K) ^ (n - 1) * (α π₀ j : K)))) ^ a) = 0 := by
    rw [← hcharpoly]
    exact LinearMap.aeval_self_charpoly Φ_R
  exact ⟨ha_eq, hroots', hdim, hall', hrev_hecke, hrev', hcharpoly, haeval⟩

/-- Complex power identity matching the shifted local $L$-factor parameter:
for $q_w > 0$ and $s \in \mathbb{C}$,
$q_w^{(n-1)/2} \cdot q_w^{-s} = q_w^{-(s - (n-1)/2)}$. -/
theorem complex_shifted_euler_factor_arg {q_w : ℝ} (hq : 0 < q_w) (n : ℕ) (s : ℂ) :
    ((q_w ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * (q_w : ℂ) ^ (-s) =
      (q_w : ℂ) ^ (-(s - ((((n - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ))) := by
  have hq0 : (q_w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  rw [Complex.ofReal_cpow hq.le]
  rw [← Complex.cpow_add _ _ hq0]
  congr 1
  ring

/-- **Complex Middle-Degree Spectral Matching and Shifted Local $L$-Factor Theorem**:
Specializing `kht_middle_degree_isotypic_matching` to $K = \mathbb{C}$ with $q_w > 0$ and
$q_{\mathrm{half}} = \sqrt{q_w} \in \mathbb{C}^\times$ yields:
1. Exact dimension $\dim_{\mathbb{C}} R_\xi(\pi_0) = n \cdot a(\pi_0)$;
2. Exact trace formula $\mathrm{Tr}(\mathrm{Frob}_w^r \mid R_\xi(\pi_0)) =
   a(\pi_0)\, q_w^{r(n-1)/2} \sum_{j} \alpha_{w,j}^r$ for all $r \in \mathbb{N}$;
3. Reversed characteristic polynomial equals $(\mathrm{heckeCharPoly})^a$;
4. Evaluation at $T = q_w^{-s}$ equals the inverse shifted local $L$-factor
   $\prod_{j=1}^n (1 - \alpha_{w,j} q_w^{-(s - (n-1)/2)})^{a(\pi_0)} =
   L_w(s - (n-1)/2, \pi_w)^{-a(\pi_0)}$. -/
theorem kht_middle_degree_complex_local_L_factor {HAlg ιf ιinf : Type*}
    [CommRing HAlg] [Algebra ℂ HAlg] [Fintype ιf] [DecidableEq ιf] [Fintype ιinf]
    {q_w : ℝ} (hq : 0 < q_w) (t : ℂˣ) {n : ℕ} (hn : 0 < n) (hu : IsUnit (poincarePolyUniv t n))
    {d : ℕ} (H : Fin (d + 1) → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    [∀ i, FiniteDimensional ℂ (H i)]
    (ρH : ∀ i, HAlg →ₐ[ℂ] Module.End ℂ (H i)) (Φ : ∀ i, Module.End ℂ (H i))
    (hΦ : ∀ i, IsUnit (Φ i)) (hcomm : ∀ i (f : HAlg), Commute (Φ i) (ρH i f))
    (χ : ιf → (HAlg →ₐ[ℂ] ℂ)) (hχ : Function.Injective χ)
    (hdec : ∀ i, DirectSum.IsInternal fun π ↦ isotypicSubspace (ρH i) (χ π))
    (m_disc : ιf → ιinf → ℕ) (ep : ιinf → ℤ) (α : ιf → Fin n → ℂˣ)
    (hmatch : ∀ fAway : HAlg, ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
      gradedVirtualHeckeTrace H ρH Φ (n - 1) r fAway =
        discreteAutomorphicTrace t n hu m_disc (fun π_inf ↦ eulerPoincareTrace n (ep π_inf)) α χ
          (kottwitzTransferHecke t n hu (Real.sqrt q_w : ℂ) r) fAway)
    (π₀ : ιf) (i₀ : Fin (d + 1)) (hi₀ : i₀.1 = n - 1)
    (hconc : ∀ i : Fin (d + 1), i ≠ i₀ → Subsingleton (isotypicSubspace (ρH i) (χ π₀))) :
    let R := isotypicSubspace (ρH i₀) (χ π₀)
    let Φ_R : Module.End ℂ R :=
      (Φ i₀).restrict (mem_isotypicSubspace_of_commute (ρH i₀) (χ π₀) (hcomm i₀))
    let a : ℕ := (automorphicMultiplicity m_disc ep n π₀).toNat
    (a : ℤ) = automorphicMultiplicity m_disc ep n π₀ ∧
      Module.finrank ℂ R = n * a ∧
      (∀ r : ℕ, LinearMap.trace ℂ R (Φ_R ^ r) =
        (a : ℂ) * (((q_w ^ (((r * (n - 1) : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          ∑ j : Fin n, (α π₀ j : ℂ) ^ r)) ∧
      LinearMap.projectiveCharpolyRev Φ_R =
        (heckeCharPoly t n hu (Real.sqrt q_w : ℂ) (α π₀)) ^ a ∧
      (∀ s : ℂ, (LinearMap.projectiveCharpolyRev Φ_R).eval ((q_w : ℂ) ^ (-s)) =
        ∏ j : Fin n,
          (1 - (α π₀ j : ℂ) *
            (q_w : ℂ) ^ (-(s - ((((n - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ)))) ^ a) := by
  intro R Φ_R a
  have hsqrt_ne : (Real.sqrt q_w : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'
  let qHalf : ℂˣ := Units.mk0 (Real.sqrt q_w : ℂ) hsqrt_ne
  obtain ⟨ha_eq, _, hdim, hall, hrev_hecke, hrev_prod, _, _⟩ :=
    kht_middle_degree_isotypic_matching t hn hu qHalf H ρH Φ hΦ hcomm χ hχ hdec m_disc ep α
      hmatch π₀ i₀ hi₀ hconc
  refine ⟨ha_eq, hdim, fun r ↦ ?_, hrev_hecke, fun s ↦ ?_⟩
  · simpa [qHalf, complex_sqrt_pow_eq_rpow hq n r] using hall r
  · rw [hrev_prod, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    have hpow : (qHalf : ℂ) ^ (n - 1) = ((q_w ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
      simpa [qHalf] using complex_sqrt_pow_eq_rpow hq n 1
    rw [hpow]
    have hshift := complex_shifted_euler_factor_arg hq n s
    congr 2
    calc
      ((q_w ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * (α π₀ j : ℂ) * (q_w : ℂ) ^ (-s)
          = (α π₀ j : ℂ) * (((q_w ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * (q_w : ℂ) ^ (-s)) := by
            ring
      _ = (α π₀ j : ℂ) * (q_w : ℂ) ^ (-(s - ((((n - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ))) := by
            rw [hshift]

end MainTraceMatching

end PaperLib.AlgebraicGeometry.ShimuraVariety.StabilizedShimuraTraceVirtual

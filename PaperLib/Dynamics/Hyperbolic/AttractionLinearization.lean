/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Sign
public import PaperLib.Dynamics.Hyperbolic.FlowLinearization

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.LyapunovForm.Hyperbolic
import TauCeti.Analysis.InnerProductSpace.LyapunovForm.Inertia
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic

/-!
# Diophantine Spectra and Global Linearization of Attracting Flows

This module complements `PaperLib.Dynamics.Hyperbolic.FlowLinearization` with spectral
non-resonance conditions, global topological linearization for globally attracting Hurwitz flows,
coordinate-power conjugacies between planar linear sinks with distinct eigenvalues, and concrete
positive and negative realizations. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Dynamics.IsDiophantineSpectrum`: the `(C, ν)`-Diophantine non-resonance predicate on the
  complex characteristic roots of a continuous linear operator `A : E →L[ℝ] E`.
- `Dynamics.euclideanDiagCLM`: the diagonal continuous linear operator on
  `EuclideanSpace ℝ (Fin 2)` with prescribed diagonal entries.

## Main results

- `Dynamics.hyperbolic_of_isDiophantineSpectrum`: every operator with a `(C, ν)`-Diophantine
  spectrum is hyperbolic (no characteristic root lies on the imaginary axis).
- `Dynamics.exists_localFlow_hartmanGrobman_of_diophantine`,
  `Dynamics.exists_localFlow_hartmanGrobman_of_diophantine_of_isFlowOf`: local continuous-time
  Hartman–Grobman linearization for `C¹` vector fields with a Diophantine equilibrium spectrum.
- `Dynamics.exists_globalFlow_hartmanGrobman_of_hurwitz_tendsto_zero`: global continuous-time
  Hartman–Grobman linearization for globally attracting Hurwitz flows via a quadratic Lyapunov
  sublevel set and forward-time orbit transport.
- `Dynamics.euclideanDiagCLM_flow_apply`,
  `Dynamics.exists_homeomorph_conjugate_negDiag_of_hurwitz_distinct`: explicit coordinate-power
  topological conjugacy `x ↦ Real.sign x * |x| ^ (bᵢ / aᵢ)` between planar Hurwitz diagonal flows.
- `Dynamics.exists_diophantine_hurwitz_planar`,
  `Dynamics.exists_nontrivial_globalFlow_hartmanGrobman_hurwitz`,
  `Dynamics.not_exists_semiconj_multiEquilibrium_sin_flow`: concrete Diophantine/Hurwitz
  realizations and a multi-equilibrium damped-pendulum sharpness counterexample.

## References

- P. Hartman, *A Lemma in the Theory of Structural Stability of Differential Equations*,
  Proceedings of the American Mathematical Society 11 (1960), 610–620,
  `doi:10.1090/s0002-9939-1960-0121542-7`.
- S. Sternberg, *Local Contractions and a Theorem of Poincaré*, American Journal of Mathematics
  79 (1957), 809–824, `doi:10.2307/2372437`.
- K. J. Palmer, *A generalization of Hartman's linearization theorem*, Journal of Mathematical
  Analysis and Applications 41 (1973), 753–758, `doi:10.1016/0022-247x(73)90245-x`.
- L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Texts in Applied Mathematics
  7, Springer-Verlag, New York (2001), ISBN 978-0-387-95116-4,
  `doi:10.1007/978-1-4613-0003-8`.
- J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Applied Mathematical Sciences 42, Springer-Verlag, New York (1983),
  ISBN 0-387-90819-6, `doi:10.1007/978-1-4612-1140-2`.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and its Applications 54, Cambridge University Press, Cambridge (1995),
  ISBN 978-0-521-34187-5, `doi:10.1017/cbo9780511809187`.

## Tags

Hartman-Grobman, Diophantine spectrum, Hurwitz operator, global linearization, Lyapunov form,
hyperbolic flow
-/

public section

open Filter Function Metric NormedSpace Polynomial Set Topology
open scoped InnerProductSpace NNReal TensorProduct

namespace Dynamics

/-! ### Section 1: Diophantine spectra and hyperbolicity -/

section DiophantineSpectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- `(C, ν)`-Diophantine non-resonance condition on the complex characteristic spectrum of
`A : E →L[ℝ] E`: `0 < C`, `0 < ν`, and for every enumeration `lam` of the complex characteristic
roots, `C * (∑ r, m r) ^ (-ν) ≤ ‖lam k - ∑ r, m r * lam r‖` whenever `2 ≤ ∑ r, m r`. -/
@[expose]
def IsDiophantineSpectrum (A : E →L[ℝ] E) (C ν : ℝ) : Prop :=
  0 < C ∧ 0 < ν ∧
    ∀ (lam : Fin (Module.finrank ℝ E) → ℂ),
      (A : E →ₗ[ℝ] E).charpoly.map (algebraMap ℝ ℂ) =
        ∏ i, (Polynomial.X - Polynomial.C (lam i)) →
      ∀ (k : Fin (Module.finrank ℝ E)) (m : Fin (Module.finrank ℝ E) → ℕ),
        2 ≤ ∑ r, m r →
        C * ((∑ r, m r : ℕ) : ℝ) ^ (-ν) ≤ ‖lam k - ∑ r, (m r : ℂ) * lam r‖

/-- Definitional expansion of `Dynamics.IsDiophantineSpectrum`. -/
theorem isDiophantineSpectrum_def (A : E →L[ℝ] E) (C ν : ℝ) :
    IsDiophantineSpectrum A C ν =
      (0 < C ∧ 0 < ν ∧
        ∀ (lam : Fin (Module.finrank ℝ E) → ℂ),
          (A : E →ₗ[ℝ] E).charpoly.map (algebraMap ℝ ℂ) =
            ∏ i, (Polynomial.X - Polynomial.C (lam i)) →
          ∀ (k : Fin (Module.finrank ℝ E)) (m : Fin (Module.finrank ℝ E) → ℕ),
            2 ≤ ∑ r, m r →
            C * ((∑ r, m r : ℕ) : ℝ) ^ (-ν) ≤ ‖lam k - ∑ r, (m r : ℂ) * lam r‖) :=
  rfl

/-- Characterization of `Dynamics.IsDiophantineSpectrum`. -/
@[grind =]
theorem isDiophantineSpectrum_iff {A : E →L[ℝ] E} {C ν : ℝ} :
    IsDiophantineSpectrum A C ν ↔
      0 < C ∧ 0 < ν ∧
        ∀ (lam : Fin (Module.finrank ℝ E) → ℂ),
          (A : E →ₗ[ℝ] E).charpoly.map (algebraMap ℝ ℂ) =
            ∏ i, (Polynomial.X - Polynomial.C (lam i)) →
          ∀ (k : Fin (Module.finrank ℝ E)) (m : Fin (Module.finrank ℝ E) → ℕ),
            2 ≤ ∑ r, m r →
            C * ((∑ r, m r : ℕ) : ℝ) ^ (-ν) ≤ ‖lam k - ∑ r, (m r : ℂ) * lam r‖ :=
  Iff.rfl

private lemma charpoly_map_complex_eq_prod (A : E →L[ℝ] E) :
    ∃ lam : Fin (Module.finrank ℝ E) → ℂ,
      (A : E →ₗ[ℝ] E).charpoly.map (algebraMap ℝ ℂ) =
        ∏ i, (Polynomial.X - Polynomial.C (lam i)) := by
  let q : ℂ[X] := (A : E →ₗ[ℝ] E).charpoly.map (algebraMap ℝ ℂ)
  have hq_monic : q.Monic := (LinearMap.charpoly_monic (A : E →ₗ[ℝ] E)).map _
  obtain ⟨m₀, hm₀⟩ := Polynomial.splits_iff_exists_multiset'.mp (IsAlgClosed.splits q)
  let m : Multiset ℂ := m₀.map (-·)
  have hq_eq : q = (m.map fun a : ℂ ↦ Polynomial.X - Polynomial.C a).prod := by
    rw [hm₀, hq_monic.leadingCoeff, map_one, one_mul, Multiset.map_map]
    congr 1
    ext a
    simp [sub_eq_add_neg]
  have hmon : ∀ f ∈ m.map (fun a : ℂ ↦ Polynomial.X - Polynomial.C a), f.Monic := by
    intro f hf
    rw [Multiset.mem_map] at hf
    obtain ⟨a, -, rfl⟩ := hf
    exact Polynomial.monic_X_sub_C a
  have hcard : m.card = Module.finrank ℝ E := by
    have hdeg := congrArg Polynomial.natDegree hq_eq
    rw [Polynomial.natDegree_multiset_prod_of_monic _ hmon, Multiset.map_map] at hdeg
    have hmap1 : Multiset.map (Polynomial.natDegree ∘ fun a : ℂ ↦ Polynomial.X - Polynomial.C a) m =
        m.map fun _ ↦ 1 := Multiset.map_congr rfl fun a _ ↦ Polynomial.natDegree_X_sub_C a
    rw [hmap1, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one] at hdeg
    rw [← hdeg, Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)),
      LinearMap.charpoly_natDegree]
  have hlen : m.toList.length = Module.finrank ℝ E := by
    rw [← hcard, Multiset.length_toList]
  let lam : Fin (Module.finrank ℝ E) → ℂ := fun i ↦ m.toList[i.cast hlen.symm]
  refine ⟨lam, ?_⟩
  change q = ∏ i, (Polynomial.X - Polynomial.C (lam i))
  have hprod : (m.map fun a : ℂ ↦ Polynomial.X - Polynomial.C a).prod =
      ∏ i, (Polynomial.X - Polynomial.C (lam i)) := by
    conv_lhs => rw [← Multiset.coe_toList m, ← @List.ofFn_getElem _ m.toList]
    rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    refine Finset.prod_equiv (finCongr hlen) (fun _ ↦ by simp) fun i _ ↦ ?_
    simp [lam]
  exact hq_eq.trans hprod

/-- Any operator `A : E →L[ℝ] E` with a `(C, ν)`-Diophantine spectrum is hyperbolic: no complex
root of its characteristic polynomial lies on the imaginary axis. -/
theorem hyperbolic_of_isDiophantineSpectrum {A : E →L[ℝ] E} {C ν : ℝ}
    (hA : IsDiophantineSpectrum A C ν) :
    ∀ z : ℂ, Polynomial.aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ 0 := by
  obtain ⟨hC, -, hbound⟩ := hA
  obtain ⟨lam, hlam⟩ := charpoly_map_complex_eq_prod A
  have hroot : ∀ w : ℂ, Polynomial.aeval w (A : E →ₗ[ℝ] E).charpoly = 0 →
      ∃ i : Fin (Module.finrank ℝ E), lam i = w := by
    intro w hw
    have heval : ((A : E →ₗ[ℝ] E).charpoly.map (algebraMap ℝ ℂ)).eval w = 0 := by
      rwa [Polynomial.eval_map_algebraMap]
    rw [hlam, Polynomial.eval_prod] at heval
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp heval
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
    exact ⟨i, hi.symm⟩
  intro z hz hre
  obtain ⟨k, hk⟩ := hroot z hz
  have hconj_root : Polynomial.aeval (star z) (A : E →ₗ[ℝ] E).charpoly = 0 := by
    change Polynomial.aeval ((starRingEnd ℂ) z) (A : E →ₗ[ℝ] E).charpoly = 0
    rw [Polynomial.aeval_conj, hz, map_zero]
  obtain ⟨j, hj⟩ := hroot (star z) hconj_root
  have hstar_neg : star z = -z := by
    apply Complex.ext
    · simp [hre]
    · simp
  let m : Fin (Module.finrank ℝ E) → ℕ :=
    fun r ↦ (if r = k then 2 else 0) + (if r = j then 1 else 0)
  have hm_sum : ∑ r, m r = 3 := by
    simp [m, Finset.sum_add_distrib]
  have hineq := hbound lam hlam k m (by omega)
  have hlin : ∑ r, (m r : ℂ) * lam r = z := by
    have hmul : ∀ r, (m r : ℂ) * lam r =
        (if r = k then (2 : ℂ) * lam r else 0) + (if r = j then lam r else 0) := fun r ↦ by
      by_cases hrk : r = k <;> by_cases hrj : r = j <;>
        simp [m, hrk, hrj] <;> split_ifs <;> ring
    simp_rw [hmul, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k (fun r ↦ 2 * lam r),
      Finset.sum_ite_eq' Finset.univ j lam, Finset.mem_univ, ite_true, hk, hj, hstar_neg]
    ring
  rw [hlin, hk, sub_self, norm_zero, hm_sum] at hineq
  have hpos : 0 < C * ((3 : ℕ) : ℝ) ^ (-ν) :=
    mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _)
  linarith

/-- Local continuous-time Hartman–Grobman linearization for `C¹` vector fields with a
Diophantine equilibrium spectrum: if `f x₀ = 0`, `ContDiffAt ℝ 1 f x₀`, and
`IsDiophantineSpectrum (fderiv ℝ f x₀) C ν`, then `f` is locally topologically conjugate near `x₀`
to `(fderiv ℝ f x₀).flow`. -/
theorem exists_localFlow_hartmanGrobman_of_diophantine {f : E → E} {x₀ : E} {C ν : ℝ}
    (hf0 : f x₀ = 0) (hf : ContDiffAt ℝ 1 f x₀)
    (hdioph : IsDiophantineSpectrum (fderiv ℝ f x₀) C ν) :
    ∃ (r : ℝ) (φ : _root_.Flow ℝ E) (H : E ≃ₜ E),
      0 < r ∧ H 0 = x₀ ∧
      _root_.Flow.IsSemiconjugacy H (fderiv ℝ f x₀).flow φ ∧
      (∀ (y : E) (t : ℝ), φ t y ∈ closedBall x₀ r → HasDerivAt (fun s ↦ φ s y) (f (φ t y)) t) ∧
      (∀ (γ : ℝ → E) (I : Set ℝ) (t : ℝ), uIcc (0 : ℝ) t ⊆ I →
        (∀ s ∈ uIcc (0 : ℝ) t, γ s ∈ closedBall x₀ r) →
        (∀ s ∈ I, HasDerivWithinAt γ (f (γ s)) I s) → γ t = φ t (γ 0)) :=
  exists_localFlow_hartmanGrobman_of_contDiffAt hf0 hf
    (hyperbolic_of_isDiophantineSpectrum hdioph)

/-- Ambient-flow specialization of `Dynamics.exists_localFlow_hartmanGrobman_of_diophantine` for
a `C¹` vector field generating a global flow `ψ : _root_.Flow ℝ E`. -/
theorem exists_localFlow_hartmanGrobman_of_diophantine_of_isFlowOf {f : E → E} {x₀ : E}
    {ψ : _root_.Flow ℝ E} {C ν : ℝ}
    (hψ : ∀ (y : E) (t : ℝ), HasDerivAt (fun s ↦ ψ s y) (f (ψ t y)) t)
    (hf0 : f x₀ = 0) (hf : ContDiffAt ℝ 1 f x₀)
    (hdioph : IsDiophantineSpectrum (fderiv ℝ f x₀) C ν) :
    ∃ (r : ℝ) (H : E ≃ₜ E),
      0 < r ∧ H 0 = x₀ ∧
      ∀ (y : E) (t : ℝ), (∀ s ∈ uIcc (0 : ℝ) t, ψ s y ∈ closedBall x₀ r) →
        H ((fderiv ℝ f x₀).flow t (H.symm y)) = ψ t y :=
  exists_localFlow_hartmanGrobman_of_isFlowOf hψ hf0 hf
    (hyperbolic_of_isDiophantineSpectrum hdioph)

end DiophantineSpectrum

/-! ### Section 2: Global linearization of globally attracting Hurwitz flows -/

section GlobalAttractingLinearization

private lemma real_hyperbolic_of_charpoly_re_ne_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E)
    (hhyp : ∀ z : ℂ, Polynomial.aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ 0)
    (freq : ℝ) (v w : E) (hv : A v = -freq • w) (hw : A w = freq • v) : v = 0 ∧ w = 0 := by
  let z : TauCeti.Complexification E := ⟨v, w⟩
  let u : ℂ ⊗[ℝ] E := (TauCeti.tensorEquivComplexification E).symm z
  have hz_eq : A.complexify z = (Complex.I * (freq : ℂ)) • z := by
    ext
    · simp [z, hv]
    · simp [z, hw]
  have hu_eq : ((A : E →ₗ[ℝ] E).baseChange ℂ) u = (Complex.I * (freq : ℂ)) • u := by
    apply (TauCeti.tensorEquivComplexification E).injective
    rw [TauCeti.tensorEquivComplexification_baseChange,
      LinearEquiv.apply_symm_apply, map_smul, LinearEquiv.apply_symm_apply, hz_eq]
  by_cases hu0 : u = 0
  · have hz0 : z = 0 :=
      (TauCeti.tensorEquivComplexification E).symm.injective (by simpa [u] using hu0)
    exact ⟨congrArg TauCeti.Complexification.re hz0, congrArg TauCeti.Complexification.im hz0⟩
  · exfalso
    have hch : Polynomial.aeval ((A : E →ₗ[ℝ] E).baseChange ℂ)
        ((A : E →ₗ[ℝ] E).charpoly.map (algebraMap ℝ ℂ)) = 0 := by
      rw [Polynomial.aeval_map_algebraMap]
      refine LinearMap.ext fun x ↦ ?_
      simp only [LinearMap.zero_apply]
      induction x using TensorProduct.inductionOn with
      | tmul c e =>
        have h1 : Polynomial.aeval (A : E →ₗ[ℝ] E) (A : E →ₗ[ℝ] E).charpoly e = 0 := by
          rw [LinearMap.aeval_self_charpoly]; rfl
        have h2 : ∀ p : ℝ[X],
            Polynomial.aeval ((A : E →ₗ[ℝ] E).baseChange ℂ) p (c ⊗ₜ[ℝ] e) =
              c ⊗ₜ[ℝ] (Polynomial.aeval (A : E →ₗ[ℝ] E) p e) := fun p ↦ by
          induction p using Polynomial.induction_on' with
          | add p q hp hq => simp [map_add, hp, hq, TensorProduct.tmul_add]
          | monomial n a =>
            have hpow : ∀ k : ℕ,
                (((A : E →ₗ[ℝ] E).baseChange ℂ) ^ k) (c ⊗ₜ[ℝ] e) =
                  c ⊗ₜ[ℝ] (((A : E →ₗ[ℝ] E) ^ k) e) := fun k ↦ by
              induction k with
              | zero => simp
              | succ k ih =>
                rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih,
                  LinearMap.baseChange_tmul]
            rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, mul_apply_eq_comp,
              mul_apply_eq_comp, hpow, Module.algebraMap_end_apply, Module.algebraMap_end_apply]
            rw [TensorProduct.smul_tmul' (R := ℝ) (R' := ℝ) a c (((A : E →ₗ[ℝ] E) ^ n) e),
              TensorProduct.smul_tmul a c (((A : E →ₗ[ℝ] E) ^ n) e)]
        rw [h2, h1, TensorProduct.tmul_zero]
      | add x y hx hy => simp [map_add, hx, hy]
    have hev : Module.End.HasEigenvector ((A : E →ₗ[ℝ] E).baseChange ℂ)
        (Complex.I * (freq : ℂ)) u :=
      ⟨Module.End.mem_eigenspace_iff.mpr hu_eq, hu0⟩
    have hroot : Polynomial.aeval (Complex.I * (freq : ℂ)) (A : E →ₗ[ℝ] E).charpoly = 0 := by
      rw [← Polynomial.eval_map_algebraMap]
      have h0 : (((A : E →ₗ[ℝ] E).charpoly.map (algebraMap ℝ ℂ)).eval
          (Complex.I * (freq : ℂ))) • u = 0 := by
        rw [← Module.End.aeval_apply_of_hasEigenvector hev, hch, LinearMap.zero_apply]
      exact (smul_eq_zero.mp h0).resolve_right hu0
    exact hhyp (Complex.I * (freq : ℂ)) hroot (by simp)

private lemma hurwitz_tendsto_exp_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E)
    (hhurwitz : ∀ z : ℂ, Polynomial.aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re < 0) (v : E) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • A) v) atTop (𝓝 0) := by
  have := FiniteDimensional.completeSpace ℝ E
  have hA_aeval : Polynomial.aeval A (A : E →ₗ[ℝ] E).charpoly = 0 := by
    refine ContinuousLinearMap.coe_injective ?_
    have hcoe : ∀ p : ℝ[X], ((Polynomial.aeval A p : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        Polynomial.aeval (A : E →ₗ[ℝ] E) p := fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial n a =>
        simp only [Polynomial.aeval_monomial, ContinuousLinearMap.toLinearMap_mul,
          ContinuousLinearMap.toLinearMap_pow]
        rfl
    rw [hcoe, LinearMap.aeval_self_charpoly, ContinuousLinearMap.toLinearMap_zero]
  obtain ⟨K₀, α₀, -, hα₀, hexp⟩ :=
    A.exists_norm_exp_smul_le_of_aeval_eq_zero hA_aeval hhurwitz
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ ↦ (K₀ * ‖v‖) * Real.exp (-α₀ * t)) atTop (𝓝 0) := by
    have hbot : Tendsto (fun t : ℝ ↦ -α₀ * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα₀)
    simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul (K₀ * ‖v‖)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  calc ‖NormedSpace.exp (t • A) v‖
      ≤ ‖NormedSpace.exp (t • A)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (K₀ * Real.exp (-α₀ * t)) * ‖v‖ := by gcongr; exact hexp t ht
    _ = (K₀ * ‖v‖) * Real.exp (-α₀ * t) := by ring

private lemma hurwitz_exists_quadratic_lyapunov {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E)
    (hhurwitz : ∀ z : ℂ, Polynomial.aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re < 0) :
    ∃ (Q : E →L[ℝ] E) (c₁ c : ℝ),
      (Q : E →ₗ[ℝ] E).IsSymmetric ∧ 0 < c₁ ∧ 0 < c ∧
      (∀ v : E, c₁ * ‖v‖ ^ 2 ≤ ⟪Q v, v⟫_ℝ) ∧
      (∀ v : E, ⟪Q (A v), v⟫_ℝ ≤ -(c * ‖v‖ ^ 2)) := by
  have := FiniteDimensional.completeSpace ℝ E
  have hhyp : ∀ z : ℂ, Polynomial.aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ 0 :=
    fun z hz ↦ (hhurwitz z hz).ne
  have hreal : ∀ (freq : ℝ) (v w : E), A v = -freq • w → A w = freq • v → v = 0 ∧ w = 0 :=
    real_hyperbolic_of_charpoly_re_ne_zero A hhyp
  have hlyap : A.HasLyapunovForm :=
    ContinuousLinearMap.hasLyapunovForm_iff_forall_eq_zero_of_apply_eq_neg_smul_of_apply_eq_smul.mpr
      hreal
  obtain ⟨S, hS, c, hc, hcS⟩ := ContinuousLinearMap.hasLyapunovForm_iff.mp hlyap
  have hstable : ∀ v : E, v ∈ A.stableSubspace := fun v ↦ by
    rw [ContinuousLinearMap.mem_stableSubspace]
    exact hurwitz_tendsto_exp_zero A hhurwitz v
  let Q : E →L[ℝ] E := -S
  have hQ_symm : (Q : E →ₗ[ℝ] E).IsSymmetric := by
    rw [ContinuousLinearMap.toLinearMap_neg]
    exact hS.neg
  have hQ_strict : ∀ v : E, v ≠ 0 → 0 < ⟪Q v, v⟫_ℝ := fun v hv0 ↦ by
    have hneg := ContinuousLinearMap.inner_apply_self_neg_of_mem_stableSubspace
      hS hc hcS (hstable v) hv0
    change 0 < ⟪-S v, v⟫_ℝ
    rw [inner_neg_left]
    linarith
  have hQ_pos : (Q : E →ₗ[ℝ] E).IsPositive := by
    refine ⟨hQ_symm, fun v ↦ ?_⟩
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · exact (hQ_strict v hv0).le
  have hQ_ker : LinearMap.ker (Q : E →ₗ[ℝ] E) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv ↦ ?_
    by_contra hv0
    have hpos := hQ_strict v hv0
    have hqv : Q v = 0 := hv
    rw [hqv, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨c₁, hc₁, hc₁Q⟩ := hQ_pos.exists_pos_mul_norm_sq_le_re_inner hQ_ker
  refine ⟨Q, c₁, c, hQ_symm, hc₁, hc, fun v ↦ by simpa using hc₁Q v, fun v ↦ ?_⟩
  change ⟪-S (A v), v⟫_ℝ ≤ -(c * ‖v‖ ^ 2)
  rw [inner_neg_left]
  linarith [hcS v]

private lemma quadratic_lyapunov_forward_invariant {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : E →L[ℝ] E} (hQ_symm : (Q : E →ₗ[ℝ] E).IsSymmetric)
    {c₁ c r : ℝ} (hc₁ : 0 < c₁) (hc : 0 < c) (hr : 0 < r)
    (hQ_lb : ∀ v : E, c₁ * ‖v‖ ^ 2 ≤ ⟪Q v, v⟫_ℝ)
    {f : E → E}
    (hf_bound : ∀ x ∈ closedBall (0 : E) r, ⟪Q (f x), x⟫_ℝ ≤ -(c * ‖x‖ ^ 2))
    {ψ : _root_.Flow ℝ E}
    (hψ : ∀ (y : E) (t : ℝ), HasDerivAt (fun s ↦ ψ s y) (f (ψ t y)) t) :
    let δ : ℝ := c₁ * r ^ 2 / 2
    0 < δ ∧
      ∀ (x : E), ⟪Q x, x⟫_ℝ < δ →
        (∀ t : ℝ, 0 ≤ t → ⟪Q (ψ t x), ψ t x⟫_ℝ ≤ ⟪Q x, x⟫_ℝ) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ s ∈ uIcc (0 : ℝ) t, ψ s x ∈ closedBall (0 : E) r) := by
  intro δ
  have hδ_pos : 0 < δ := by positivity
  have hball_of_le : ∀ w : E, ⟪Q w, w⟫_ℝ ≤ δ → w ∈ closedBall (0 : E) r := fun w hw ↦ by
    dsimp only [δ] at hw
    have hsq : ‖w‖ ^ 2 ≤ r ^ 2 := by nlinarith [hQ_lb w]
    have hnorm : ‖w‖ ≤ r := (sq_le_sq₀ (norm_nonneg w) hr.le).mp hsq
    simpa [mem_closedBall, dist_zero_right] using hnorm
  refine ⟨hδ_pos, fun x hx ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ ⟪Q (ψ s x), ψ s x⟫_ℝ
  have hg0 : g 0 = ⟪Q x, x⟫_ℝ := by simp [g]
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (2 * ⟪Q (f (ψ s x)), ψ s x⟫_ℝ) s := fun s ↦ by
    have h1 := HasDerivAt.inner ℝ ((hasDerivAt_const s Q).clm_apply (hψ x s)) (hψ x s)
    convert h1 using 1
    simp only [zero_apply, zero_add]
    rw [hQ_symm.apply_clm (ψ s x) (f (ψ s x)), real_inner_comm]
    ring
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun s ↦ (hg_deriv s).continuousAt
  have hmono : ∀ t : ℝ, 0 ≤ t → g t ≤ g 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact le_rfl
    by_contra! hgt
    let M : ℝ := min ((g 0 + g t) / 2) ((g 0 + δ) / 2)
    have hg0_lt_M : g 0 < M := lt_min (by linarith [hg0 ▸ hx]) (by linarith [hg0 ▸ hx])
    have hM_lt_gt : M < g t := (min_le_left _ _).trans_lt (by linarith)
    have hM_lt_δ : M < δ := (min_le_right _ _).trans_lt (by linarith)
    let S : Set ℝ := {s ∈ Icc (0 : ℝ) t | M ≤ g s}
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hg_cont)
    have hS_ne : S.Nonempty := ⟨t, ⟨ht_pos.le, le_rfl⟩, hM_lt_gt.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
    let s₀ : ℝ := sInf S
    have hs₀_mem : s₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hs₀_pos : 0 < s₀ := by
      rcases eq_or_lt_of_le hs₀_mem.1.1 with h0 | hpos
      · exfalso
        have hM0 : M ≤ g 0 := h0 ▸ hs₀_mem.2
        linarith
      · exact hpos
    have hg_lt_M : ∀ s ∈ Ioo (0 : ℝ) s₀, g s < M := fun s hs ↦ by
      have hs_not : s ∉ S := fun hsS ↦ absurd (csInf_le hS_bdd hsS) (not_le.mpr hs.2)
      have hs_Icc : s ∈ Icc (0 : ℝ) t := ⟨hs.1.le, hs.2.le.trans hs₀_mem.1.2⟩
      exact not_le.mp fun hle ↦ hs_not ⟨hs_Icc, hle⟩
    have hg_s₀_le : g s₀ ≤ M := by
      have hnhds : (𝓝[Ioo (0 : ℝ) s₀] s₀).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsLT hs₀_pos]
        exact nhdsLT_neBot s₀
      exact le_of_tendsto ((hg_deriv s₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun s hs ↦ (hg_lt_M s hs).le)
    have hstay : ∀ s ∈ Icc (0 : ℝ) s₀, ψ s x ∈ closedBall (0 : E) r := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · exact hball_of_le _ (hg_s₀_le.trans hM_lt_δ.le)
      · rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · exact hball_of_le _ (by simpa only [ψ.map_zero_apply] using hx.le)
        · exact hball_of_le _ ((hg_lt_M s ⟨hs_pos, hs_lt⟩).le.trans hM_lt_δ.le)
    have hant : AntitoneOn g (Icc (0 : ℝ) s₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) s₀) hg_cont.continuousOn
        (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      rw [interior_Icc] at hs
      rw [(hg_deriv s).deriv]
      have hfb := hf_bound (ψ s x) (hstay s (Ioo_subset_Icc_self hs))
      have hsq_nn : 0 ≤ c * ‖ψ s x‖ ^ 2 := by positivity
      linarith
    have hgs₀_le_g0 : g s₀ ≤ g 0 :=
      hant ⟨le_rfl, hs₀_pos.le⟩ ⟨hs₀_pos.le, le_rfl⟩ hs₀_pos.le
    linarith [hs₀_mem.2]
  refine ⟨fun t ht ↦ hg0 ▸ hmono t ht, fun t ht s hs ↦ ?_⟩
  rw [uIcc_of_le ht] at hs
  exact hball_of_le _ ((hmono s hs.1).trans (hg0 ▸ hx.le))

private lemma global_conjugacy_of_forward_invariant_local_conjugacy {E : Type*}
    [TopologicalSpace E] [Zero E]
    {φ ψ : _root_.Flow ℝ E} {U : Set E} (hU_open : IsOpen U) (hU_zero : (0 : E) ∈ U)
    {H_loc : E ≃ₜ E} (hH_loc0 : H_loc 0 = 0)
    (hψ0 : ∀ t : ℝ, ψ t 0 = 0)
    (hU_inv : ∀ x ∈ U, ∀ t : ℝ, 0 ≤ t → ψ t x ∈ U ∧ H_loc (φ t (H_loc.symm x)) = ψ t x)
    (hψ_attr : ∀ x : E, Tendsto (fun t ↦ ψ t x) atTop (𝓝 0))
    (hφ_attr : ∀ y : E, Tendsto (fun t ↦ φ t y) atTop (𝓝 0)) :
    ∃ H : E ≃ₜ E, H 0 = 0 ∧ _root_.Flow.IsSemiconjugacy H φ ψ := by
  classical
  -- Step 1: Every orbit of `ψ` and `H_loc ∘ φ` eventually enters the forward-invariant set `U`.
  have hexists_inv : ∀ x : E, ∃ T : ℝ, 0 ≤ T ∧ ψ T x ∈ U := fun x ↦ by
    have hev : ∀ᶠ t in atTop, ψ t x ∈ U := (hψ_attr x).eventually (hU_open.mem_nhds hU_zero)
    obtain ⟨T, hT⟩ := (hev.and (eventually_ge_atTop (0 : ℝ))).exists
    exact ⟨T, hT.2, hT.1⟩
  have hexists_fwd : ∀ y : E, ∃ T : ℝ, 0 ≤ T ∧ H_loc (φ T y) ∈ U := fun y ↦ by
    have hlim : Tendsto (fun t ↦ H_loc (φ t y)) atTop (𝓝 0) := by
      simpa [Function.comp_def, hH_loc0] using (H_loc.continuous.tendsto 0).comp (hφ_attr y)
    have hev : ∀ᶠ t in atTop, H_loc (φ t y) ∈ U := hlim.eventually (hU_open.mem_nhds hU_zero)
    obtain ⟨T, hT⟩ := (hev.and (eventually_ge_atTop (0 : ℝ))).exists
    exact ⟨T, hT.2, hT.1⟩
  -- Step 2: Construct `H_inv` by flowing forward into `U`, applying `H_loc.symm`, and flowing back.
  let τ_inv : E → ℝ := fun x ↦ Classical.choose (hexists_inv x)
  let H_inv : E → E := fun x ↦ φ (-(τ_inv x)) (H_loc.symm (ψ (τ_inv x) x))
  have hH_inv_indep : ∀ (x : E) (T₁ T₂ : ℝ),
      0 ≤ T₁ → ψ T₁ x ∈ U → 0 ≤ T₂ → ψ T₂ x ∈ U →
      φ (-T₁) (H_loc.symm (ψ T₁ x)) = φ (-T₂) (H_loc.symm (ψ T₂ x)) := by
    have hle : ∀ (x : E) (T₁ T₂ : ℝ),
        0 ≤ T₁ → ψ T₁ x ∈ U → T₁ ≤ T₂ →
        φ (-T₁) (H_loc.symm (ψ T₁ x)) = φ (-T₂) (H_loc.symm (ψ T₂ x)) := by
      intro x T₁ T₂ _ hU₁ h12
      have hτ : 0 ≤ T₂ - T₁ := sub_nonneg.mpr h12
      have hconj := (hU_inv (ψ T₁ x) hU₁ (T₂ - T₁) hτ).2
      rw [← ψ.map_add, sub_add_cancel] at hconj
      have hsymm : φ (T₂ - T₁) (H_loc.symm (ψ T₁ x)) = H_loc.symm (ψ T₂ x) := by
        rw [← hconj, H_loc.symm_apply_apply]
      rw [← hsymm, ← φ.map_add]
      congr 1
      ring
    intro x T₁ T₂ hT₁ hU₁ hT₂ hU₂
    rcases le_total T₁ T₂ with h12 | h21
    · exact hle x T₁ T₂ hT₁ hU₁ h12
    · exact (hle x T₂ T₁ hT₂ hU₂ h21).symm
  have hH_inv_eq : ∀ {x : E} {T : ℝ}, 0 ≤ T → ψ T x ∈ U →
      H_inv x = φ (-T) (H_loc.symm (ψ T x)) := fun {x T} hT hU ↦
    hH_inv_indep x (τ_inv x) T (Classical.choose_spec (hexists_inv x)).1
      (Classical.choose_spec (hexists_inv x)).2 hT hU
  have hH_inv_cont : Continuous H_inv := by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨T, hT, hU⟩ := hexists_inv x₀
    let g : E → E := fun x ↦ φ (-T) (H_loc.symm (ψ T x))
    have hg_cont : Continuous g :=
      (φ.continuous_toFun (-T)).comp (H_loc.symm.continuous.comp (ψ.continuous_toFun T))
    have hnhds : (ψ T) ⁻¹' U ∈ 𝓝 x₀ := (hU_open.preimage (ψ.continuous_toFun T)).mem_nhds hU
    have hev : H_inv =ᶠ[𝓝 x₀] g :=
      Filter.eventually_of_mem hnhds fun x hx ↦ hH_inv_eq hT hx
    exact hg_cont.continuousAt.congr hev.symm
  -- Step 3: Symmetrically construct the forward homeomorphism `H_fwd`.
  let τ_fwd : E → ℝ := fun y ↦ Classical.choose (hexists_fwd y)
  let H_fwd : E → E := fun y ↦ ψ (-(τ_fwd y)) (H_loc (φ (τ_fwd y) y))
  have hH_fwd_indep : ∀ (y : E) (T₁ T₂ : ℝ),
      0 ≤ T₁ → H_loc (φ T₁ y) ∈ U → 0 ≤ T₂ → H_loc (φ T₂ y) ∈ U →
      ψ (-T₁) (H_loc (φ T₁ y)) = ψ (-T₂) (H_loc (φ T₂ y)) := by
    have hle : ∀ (y : E) (T₁ T₂ : ℝ),
        0 ≤ T₁ → H_loc (φ T₁ y) ∈ U → T₁ ≤ T₂ →
        ψ (-T₁) (H_loc (φ T₁ y)) = ψ (-T₂) (H_loc (φ T₂ y)) := by
      intro y T₁ T₂ _ hU₁ h12
      have hτ : 0 ≤ T₂ - T₁ := sub_nonneg.mpr h12
      have hconj := (hU_inv (H_loc (φ T₁ y)) hU₁ (T₂ - T₁) hτ).2
      rw [H_loc.symm_apply_apply, ← φ.map_add, sub_add_cancel] at hconj
      rw [hconj, ← ψ.map_add]
      congr 1
      ring
    intro y T₁ T₂ hT₁ hU₁ hT₂ hU₂
    rcases le_total T₁ T₂ with h12 | h21
    · exact hle y T₁ T₂ hT₁ hU₁ h12
    · exact (hle y T₂ T₁ hT₂ hU₂ h21).symm
  have hH_fwd_eq : ∀ {y : E} {T : ℝ}, 0 ≤ T → H_loc (φ T y) ∈ U →
      H_fwd y = ψ (-T) (H_loc (φ T y)) := fun {y T} hT hU ↦
    hH_fwd_indep y (τ_fwd y) T (Classical.choose_spec (hexists_fwd y)).1
      (Classical.choose_spec (hexists_fwd y)).2 hT hU
  have hH_fwd_cont : Continuous H_fwd := by
    rw [continuous_iff_continuousAt]
    intro y₀
    obtain ⟨T, hT, hU⟩ := hexists_fwd y₀
    let g : E → E := fun y ↦ ψ (-T) (H_loc (φ T y))
    have hg_cont : Continuous g :=
      (ψ.continuous_toFun (-T)).comp (H_loc.continuous.comp (φ.continuous_toFun T))
    have hnhds : (fun y ↦ H_loc (φ T y)) ⁻¹' U ∈ 𝓝 y₀ :=
      (hU_open.preimage (H_loc.continuous.comp (φ.continuous_toFun T))).mem_nhds hU
    have hev : H_fwd =ᶠ[𝓝 y₀] g :=
      Filter.eventually_of_mem hnhds fun y hy ↦ hH_fwd_eq hT hy
    exact hg_cont.continuousAt.congr hev.symm
  -- Step 4: Verify that `H_fwd` and `H_inv` are mutual inverses, fix `0`, and semiconjugate.
  have hleft_inv : LeftInverse H_inv H_fwd := by
    intro y
    obtain ⟨T, hT, hU⟩ := hexists_fwd y
    have hHy : H_fwd y = ψ (-T) (H_loc (φ T y)) := hH_fwd_eq hT hU
    have hψT : ψ T (H_fwd y) = H_loc (φ T y) := by
      rw [hHy, ← ψ.map_add, add_neg_cancel, ψ.map_zero_apply]
    have hψU : ψ T (H_fwd y) ∈ U := hψT ▸ hU
    rw [hH_inv_eq hT hψU, hψT, H_loc.symm_apply_apply, ← φ.map_add, neg_add_cancel,
      φ.map_zero_apply]
  have hright_inv : RightInverse H_inv H_fwd := by
    intro x
    obtain ⟨T, hT, hU⟩ := hexists_inv x
    have hHx : H_inv x = φ (-T) (H_loc.symm (ψ T x)) := hH_inv_eq hT hU
    have hAT : H_loc (φ T (H_inv x)) = ψ T x := by
      rw [hHx, ← φ.map_add, add_neg_cancel, φ.map_zero_apply, H_loc.apply_symm_apply]
    have hAU : H_loc (φ T (H_inv x)) ∈ U := hAT ▸ hU
    rw [hH_fwd_eq hT hAU, hAT, ← ψ.map_add, neg_add_cancel, ψ.map_zero_apply]
  let H : E ≃ₜ E :=
    { toFun := H_fwd
      invFun := H_inv
      left_inv := hleft_inv
      right_inv := hright_inv
      continuous_toFun := hH_fwd_cont
      continuous_invFun := hH_inv_cont }
  refine ⟨H, ?_, ⟨H.continuous, H.surjective, fun t y ↦ ?_⟩⟩
  · change H_fwd 0 = 0
    have hU0 : H_loc (φ 0 0) ∈ U := by
      simpa [φ.map_zero_apply, hH_loc0] using hU_zero
    rw [hH_fwd_eq le_rfl hU0]
    simp [hH_loc0, hψ0]
  · change H_fwd (φ t y) = ψ t (H_fwd y)
    obtain ⟨T₁, hT₁, hU₁⟩ := hexists_fwd y
    let T : ℝ := max T₁ t
    have hT_nn : 0 ≤ T := le_trans hT₁ (le_max_left T₁ t)
    have hUT : H_loc (φ T y) ∈ U := by
      have hτ : 0 ≤ T - T₁ := sub_nonneg.mpr (le_max_left T₁ t)
      have hprop := hU_inv (H_loc (φ T₁ y)) hU₁ (T - T₁) hτ
      have heq : H_loc (φ T y) = ψ (T - T₁) (H_loc (φ T₁ y)) := by
        have hc := hprop.2
        rw [H_loc.symm_apply_apply, ← φ.map_add, sub_add_cancel] at hc
        exact hc
      rw [heq]
      exact hprop.1
    let S : ℝ := T - t
    have hS_nn : 0 ≤ S := sub_nonneg.mpr (le_max_right T₁ t)
    have hAS : φ S (φ t y) = φ T y := by
      rw [← φ.map_add]
      congr 1
      ring
    have hUS : H_loc (φ S (φ t y)) ∈ U := hAS ▸ hUT
    rw [hH_fwd_eq hS_nn hUS, hAS, hH_fwd_eq hT_nn hUT, ← ψ.map_add]
    congr 1
    ring

/-- **Global continuous-time Hartman–Grobman linearization for globally attracting Hurwitz flows**:
if `f : E → E` is `C¹` at the equilibrium `0` (`f 0 = 0`) on a finite-dimensional real inner
product space `E`, `A := fderiv ℝ f 0` is Hurwitz (`z.re < 0` for every complex characteristic
root `z`), and `ψ : _root_.Flow ℝ E` is a global flow solving `γ' = f(γ)` with `ψ t 0 = 0` and
`ψ t x → 0` as `t → ∞` for every `x : E`, then there exists a global homeomorphism `H : E ≃ₜ E`
with `H 0 = 0` semiconjugating `A.flow` to `ψ`. -/
theorem exists_globalFlow_hartmanGrobman_of_hurwitz_tendsto_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} (hf0 : f 0 = 0) (hf : ContDiffAt ℝ 1 f 0)
    (hhurwitz : ∀ z : ℂ,
      Polynomial.aeval z ((fderiv ℝ f 0 : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 → z.re < 0)
    {ψ : _root_.Flow ℝ E}
    (hψ : ∀ (y : E) (t : ℝ), HasDerivAt (fun s ↦ ψ s y) (f (ψ t y)) t)
    (hψ0 : ∀ t : ℝ, ψ t 0 = 0)
    (hattr : ∀ x : E, Filter.Tendsto (fun t ↦ ψ t x) Filter.atTop (𝓝 0)) :
    ∃ H : E ≃ₜ E, H 0 = 0 ∧ _root_.Flow.IsSemiconjugacy H (fderiv ℝ f 0).flow ψ := by
  have := FiniteDimensional.completeSpace ℝ E
  set A : E →L[ℝ] E := fderiv ℝ f 0
  -- Step 1: Build a strict quadratic Lyapunov form `Q` and a local Hartman–Grobman conjugacy.
  obtain ⟨Q, c₁, c, hQ_symm, hc₁, hc, hQ_lb, hQA⟩ :=
    hurwitz_exists_quadratic_lyapunov A hhurwitz
  have hhyp : ∀ z : ℂ, Polynomial.aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ 0 :=
    fun z hz ↦ (hhurwitz z hz).ne
  obtain ⟨r₀, H_loc, hr₀, hH_loc0, hconj_loc⟩ :=
    exists_localFlow_hartmanGrobman_of_isFlowOf hψ hf0 hf hhyp
  -- Step 2: Obtain a small ball on which `⟪Q (f x), x⟫_ℝ ≤ -(c / 2) * ‖x‖²`.
  have hfd : HasFDerivAt f A 0 := (hf.differentiableAt one_ne_zero).hasFDerivAt
  let ε : ℝ := c / (2 * (‖Q‖ + 1))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨r₁, hr₁, hr₁_bound⟩ := Metric.mem_nhds_iff.mp (hfd.isLittleO.bound hε_pos)
  let r : ℝ := min r₀ (r₁ / 2)
  have hr_pos : 0 < r := lt_min hr₀ (half_pos hr₁)
  have hf_bound : ∀ x ∈ closedBall (0 : E) r, ⟪Q (f x), x⟫_ℝ ≤ -((c / 2) * ‖x‖ ^ 2) := by
    intro x hx
    rw [mem_closedBall, dist_zero_right] at hx
    have hx_ball : x ∈ ball (0 : E) r₁ := by
      rw [mem_ball, dist_zero_right]
      linarith [min_le_right r₀ (r₁ / 2)]
    have hrem : ‖f x - A x‖ ≤ ε * ‖x‖ := by
      simpa [hf0] using hr₁_bound hx_ball
    have hinner_eq : ⟪Q (f x), x⟫_ℝ = ⟪Q (A x), x⟫_ℝ + ⟪Q (f x - A x), x⟫_ℝ := by
      rw [← inner_add_left, ← map_add, add_sub_cancel]
    have hcross : ⟪Q (f x - A x), x⟫_ℝ ≤ (c / 2) * ‖x‖ ^ 2 := by
      calc ⟪Q (f x - A x), x⟫_ℝ
          ≤ ‖Q (f x - A x)‖ * ‖x‖ := real_inner_le_norm _ _
        _ ≤ (‖Q‖ * ‖f x - A x‖) * ‖x‖ := by gcongr; exact Q.le_opNorm _
        _ ≤ (‖Q‖ * (ε * ‖x‖)) * ‖x‖ := by gcongr
        _ = (‖Q‖ * ε) * ‖x‖ ^ 2 := by ring
        _ ≤ (c / 2) * ‖x‖ ^ 2 := by
          gcongr
          dsimp only [ε]
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg Q]
    linarith [hQA x]
  -- Step 3: Form the forward-invariant Lyapunov sublevel set `U` and transport `H_loc` globally.
  have hδ_prop :=
    quadratic_lyapunov_forward_invariant hQ_symm hc₁ (half_pos hc) hr_pos hQ_lb hf_bound hψ
  let δ : ℝ := c₁ * r ^ 2 / 2
  have hδ_pos : 0 < δ := hδ_prop.1
  let U : Set E := {x : E | ⟪Q x, x⟫_ℝ < δ}
  have hU_open : IsOpen U := isOpen_lt (Q.continuous.inner continuous_id) continuous_const
  have hU_zero : (0 : E) ∈ U := by simpa [U] using hδ_pos
  have hU_inv : ∀ x ∈ U, ∀ t : ℝ, 0 ≤ t →
      ψ t x ∈ U ∧ H_loc (A.flow t (H_loc.symm x)) = ψ t x := by
    intro x hx t ht
    obtain ⟨h1, h2⟩ := hδ_prop.2 x hx
    refine ⟨lt_of_le_of_lt (h1 t ht) hx, hconj_loc x t fun s hs ↦ ?_⟩
    exact closedBall_subset_closedBall (min_le_left r₀ (r₁ / 2)) (h2 t ht s hs)
  have hA_tendsto : ∀ y : E, Tendsto (fun t ↦ A.flow t y) atTop (𝓝 0) := fun y ↦ by
    simpa [ContinuousLinearMap.flow_apply] using hurwitz_tendsto_exp_zero A hhurwitz y
  exact global_conjugacy_of_forward_invariant_local_conjugacy
    hU_open hU_zero hH_loc0 hψ0 hU_inv hattr hA_tendsto

end GlobalAttractingLinearization

/-! ### Section 3: Coordinate-power conjugacy for planar Hurwitz diagonal flows -/

section PlanarCoordinatePower

/-- Diagonal continuous linear operator on `EuclideanSpace ℝ (Fin 2)` with entries `d 0, d 1`. -/
@[expose]
noncomputable def euclideanDiagCLM (d : Fin 2 → ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ d i * x i)
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

/-- Coordinate evaluation of `Dynamics.euclideanDiagCLM`. -/
@[simp]
theorem euclideanDiagCLM_apply (d : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (euclideanDiagCLM d x) i = d i * x i :=
  rfl

/-- Coordinate formula for the linear flow of `Dynamics.euclideanDiagCLM d`:
`(euclideanDiagCLM d).flow t x i = Real.exp (t * d i) * x i`. -/
theorem euclideanDiagCLM_flow_apply (d : Fin 2 → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) :
    ((euclideanDiagCLM d).flow t x) i = Real.exp (t * d i) * x i := by
  rw [ContinuousLinearMap.flow_apply]
  let A := euclideanDiagCLM d
  have hpow : ∀ n : ℕ, ((t • A) ^ n) x i = (t * d i) ^ n * x i := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change ((t • A) (((t • A) ^ k) x)) i = (t * d i) ^ (k + 1) * x i
      rw [smul_apply, PiLp.smul_apply, smul_eq_mul, euclideanDiagCLM_apply, ih]
      ring
  have hsum1 : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * ((t • A) ^ n) x i)
      ((NormedSpace.exp (t • A) x) i) := by
    have hexp := (exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).mapL
      ((EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) x))
    refine HasSum.congr_fun hexp fun n ↦ ?_
    simp [smul_eq_mul]
  have hsum2 : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * ((t • A) ^ n) x i)
      (Real.exp (t * d i) * x i) := by
    have hexp := (exp_series_hasSum_exp' (𝕂 := ℝ) (t * d i)).mul_right (x i)
    rw [← Real.exp_eq_exp_ℝ] at hexp
    refine hexp.congr_fun fun n ↦ ?_
    rw [hpow n, smul_eq_mul]
    ring
  exact hsum1.unique hsum2

private noncomputable def signedRpow (p : ℝ) (u : ℝ) : ℝ :=
  Real.sign u * |u| ^ p

private lemma signedRpow_inv_cancel {p : ℝ} (hp : 0 < p) (u : ℝ) :
    signedRpow p⁻¹ (signedRpow p u) = u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hpos : 0 < (-u) ^ p := Real.rpow_pos_of_pos (neg_pos.mpr hu) p
    have hval : signedRpow p u = -((-u) ^ p) := by
      rw [signedRpow, Real.sign_of_neg hu, abs_of_neg hu, neg_one_mul]
    rw [hval, signedRpow, Real.sign_of_neg (neg_neg_of_pos hpos),
      abs_of_neg (neg_neg_of_pos hpos), neg_neg, ← Real.rpow_mul (neg_pos.mpr hu).le,
      mul_inv_cancel₀ hp.ne', Real.rpow_one]
    ring
  · simp [signedRpow]
  · have hpos : 0 < u ^ p := Real.rpow_pos_of_pos hu p
    have hval : signedRpow p u = u ^ p := by
      rw [signedRpow, Real.sign_of_pos hu, one_mul, abs_of_pos hu]
    rw [hval, signedRpow, Real.sign_of_pos hpos, one_mul, abs_of_pos hpos,
      ← Real.rpow_mul hu.le, mul_inv_cancel₀ hp.ne', Real.rpow_one]

private lemma continuous_signedRpow {p : ℝ} (hp : 0 < p) : Continuous (signedRpow p) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rcases lt_trichotomy u₀ 0 with hu₀ | rfl | hu₀
  · have hev : signedRpow p =ᶠ[𝓝 u₀] fun u ↦ -((-u) ^ p) :=
      Filter.eventually_of_mem (Iio_mem_nhds hu₀) fun u hu ↦ by
        rw [signedRpow, Real.sign_of_neg hu, abs_of_neg hu, neg_one_mul]
    have hc : ContinuousAt (fun u : ℝ ↦ -((-u) ^ p)) u₀ :=
      (continuousAt_id.neg.rpow_const (Or.inl (neg_pos.mpr hu₀).ne')).neg
    exact hc.congr hev.symm
  · rw [ContinuousAt, signedRpow, Real.sign_zero, zero_mul, tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ u : ℝ, ‖signedRpow p u‖ ≤ |u| ^ p := fun u ↦ by
      rw [signedRpow, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) p)]
      have hsign : |Real.sign u| ≤ 1 := by
        rcases lt_trichotomy u 0 with hu | rfl | hu
        · rw [Real.sign_of_neg hu, abs_neg, abs_one]
        · rw [Real.sign_zero, abs_zero]; exact zero_le_one
        · rw [Real.sign_of_pos hu, abs_one]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg u) p) hsign
    have hlim : Tendsto (fun u : ℝ ↦ |u| ^ p) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun u : ℝ ↦ |u| ^ p :=
        continuous_abs.rpow_const fun _ ↦ Or.inr hp.le
      simpa [Real.zero_rpow hp.ne'] using hc.tendsto 0
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim
  · have hev : signedRpow p =ᶠ[𝓝 u₀] fun u ↦ u ^ p :=
      Filter.eventually_of_mem (Ioi_mem_nhds hu₀) fun u hu ↦ by
        rw [signedRpow, Real.sign_of_pos hu, one_mul, abs_of_pos hu]
    have hc : ContinuousAt (fun u : ℝ ↦ u ^ p) u₀ :=
      continuousAt_id.rpow_const (Or.inl hu₀.ne')
    exact hc.congr hev.symm

private lemma signedRpow_exp_mul {a b : ℝ} (ha : a ≠ 0) (t u : ℝ) :
    signedRpow (b / a) (Real.exp (t * a) * u) = Real.exp (t * b) * signedRpow (b / a) u := by
  set e := Real.exp (t * a)
  have he : 0 < e := Real.exp_pos _
  have hexp : e ^ (b / a) = Real.exp (t * b) := by
    rw [← Real.exp_mul]
    congr 1
    field_simp
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have heu : e * u < 0 := mul_neg_of_pos_of_neg he hu
    rw [signedRpow, Real.sign_of_neg heu, abs_of_neg heu, neg_one_mul,
      show -(e * u) = e * (-u) by ring, Real.mul_rpow he.le (neg_pos.mpr hu).le, hexp,
      signedRpow, Real.sign_of_neg hu, abs_of_neg hu]
    ring
  · simp [signedRpow]
  · have heu : 0 < e * u := mul_pos he hu
    rw [signedRpow, Real.sign_of_pos heu, one_mul, abs_of_pos heu,
      Real.mul_rpow he.le hu.le, hexp, signedRpow, Real.sign_of_pos hu, one_mul, abs_of_pos hu]

/-- **Planar coordinate-power topological conjugacy**: for any `a₁, a₂, b₁, b₂ < 0`, the diagonal
Hurwitz linear flows on `EuclideanSpace ℝ (Fin 2)` with eigenvalues `(a₁, a₂)` and `(b₁, b₂)` are
globally topologically conjugate via the explicit coordinate-power homeomorphism
`x ↦ (Real.sign (x 0) * |x 0| ^ (b₁ / a₁), Real.sign (x 1) * |x 1| ^ (b₂ / a₂))`. -/
theorem exists_homeomorph_conjugate_negDiag_of_hurwitz_distinct
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : a₁ < 0) (ha₂ : a₂ < 0) (hb₁ : b₁ < 0) (hb₂ : b₂ < 0) :
    ∃ H : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      H 0 = 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        H x 0 = Real.sign (x 0) * |x 0| ^ (b₁ / a₁) ∧
        H x 1 = Real.sign (x 1) * |x 1| ^ (b₂ / a₂)) ∧
      _root_.Flow.IsSemiconjugacy H
        (euclideanDiagCLM ![a₁, a₂]).flow (euclideanDiagCLM ![b₁, b₂]).flow := by
  let a : Fin 2 → ℝ := ![a₁, a₂]
  let b : Fin 2 → ℝ := ![b₁, b₂]
  have hp_pos : ∀ i : Fin 2, 0 < b i / a i := fun i ↦ by
    fin_cases i
    · exact div_pos_of_neg_of_neg hb₁ ha₁
    · exact div_pos_of_neg_of_neg hb₂ ha₂
  have hinv_eq : ∀ i : Fin 2, (b i / a i)⁻¹ = a i / b i := fun i ↦ inv_div (b i) (a i)
  let e2 : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let toFun : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ e2.symm fun i ↦ signedRpow (b i / a i) (x i)
  let invFun : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ e2.symm fun i ↦ signedRpow (a i / b i) (y i)
  have hcont_to : Continuous toFun :=
    e2.symm.continuous.comp
      (continuous_pi fun i ↦ (continuous_signedRpow (hp_pos i)).comp
        ((continuous_apply i).comp e2.continuous))
  have hcont_inv : Continuous invFun :=
    e2.symm.continuous.comp
      (continuous_pi fun i ↦
        (continuous_signedRpow (hinv_eq i ▸ inv_pos.mpr (hp_pos i))).comp
          ((continuous_apply i).comp e2.continuous))
  let H : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ by
        ext i
        change signedRpow (a i / b i) (signedRpow (b i / a i) (x i)) = x i
        rw [← hinv_eq i, signedRpow_inv_cancel (hp_pos i)]
      right_inv := fun y ↦ by
        ext i
        change signedRpow (b i / a i) (signedRpow (a i / b i) (y i)) = y i
        have h1 := signedRpow_inv_cancel (inv_pos.mpr (hp_pos i)) (y i)
        rw [inv_inv, hinv_eq i] at h1
        exact h1
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv }
  refine ⟨H, ?_, fun x ↦ ⟨rfl, rfl⟩, ⟨H.continuous, H.surjective, fun t x ↦ ?_⟩⟩
  · ext i
    change signedRpow (b i / a i) ((0 : EuclideanSpace ℝ (Fin 2)) i) =
      (0 : EuclideanSpace ℝ (Fin 2)) i
    simp [signedRpow]
  · ext i
    change signedRpow (b i / a i) (((euclideanDiagCLM a).flow t x) i) =
      ((euclideanDiagCLM b).flow t (H x)) i
    rw [euclideanDiagCLM_flow_apply, euclideanDiagCLM_flow_apply]
    have hai : a i ≠ 0 := by
      fin_cases i
      · exact ha₁.ne
      · exact ha₂.ne
    exact signedRpow_exp_mul hai t (x i)

end PlanarCoordinatePower

/-! ### Section 4: Active and counterexample witnesses -/

section Witnesses

private lemma charpoly_real_smul_id (c : ℝ) :
    ((c • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).charpoly =
      Polynomial.X - Polynomial.C c := by
  let b : Module.Basis (Fin 1) ℝ ℝ :=
    Module.Basis.ofEquivFun (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  have hmat : LinearMap.toMatrix b b ((c • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) =
      Matrix.diagonal (fun _ : Fin 1 ↦ c) := by
    ext i j
    fin_cases i; fin_cases j
    simp [b, LinearMap.toMatrix_apply]
  rw [← LinearMap.charpoly_toMatrix _ b, hmat, Matrix.charpoly_diagonal, Fin.prod_univ_one]

private lemma hurwitz_of_eq_smul_id {L : ℝ →L[ℝ] ℝ} {c : ℝ} (hc : c < 0)
    (hL : L = c • ContinuousLinearMap.id ℝ ℝ) :
    ∀ z : ℂ, Polynomial.aeval z (L : ℝ →ₗ[ℝ] ℝ).charpoly = 0 → z.re < 0 := by
  intro z hz
  rw [hL, charpoly_real_smul_id c] at hz
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Complex.coe_algebraMap,
    sub_eq_zero] at hz
  rw [hz, Complex.ofReal_re]
  exact hc

/-- Positive `2 × 2` Diophantine Hurwitz witness: on `EuclideanSpace ℝ (Fin 2)`, the diagonal
operator with eigenvalues `-2, -3` satisfies `IsDiophantineSpectrum _ 1 1`, is hyperbolic by
`Dynamics.hyperbolic_of_isDiophantineSpectrum`, and has strictly negative real-part spectrum. -/
theorem exists_diophantine_hurwitz_planar :
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      euclideanDiagCLM ![-2, -3]
    IsDiophantineSpectrum A 1 1 ∧
      (∀ z : ℂ, Polynomial.aeval z
        (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).charpoly = 0 → z.re ≠ 0) ∧
      (∀ z : ℂ, Polynomial.aeval z
        (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).charpoly = 0 → z.re < 0) := by
  intro A
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b
      (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      Matrix.diagonal ![-2, -3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, b, LinearMap.toMatrix_apply, Matrix.diagonal]
  have hchar : (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).charpoly =
      (Polynomial.X - Polynomial.C (-2 : ℝ)) * (Polynomial.X - Polynomial.C (-3 : ℝ)) := by
    rw [← LinearMap.charpoly_toMatrix _ b, hmat, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp
  have hcharC : (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).charpoly.map
      (algebraMap ℝ ℂ) =
      (Polynomial.X - Polynomial.C (-2 : ℂ)) * (Polynomial.X - Polynomial.C (-3 : ℂ)) := by
    rw [hchar]
    simp
  have hdioph : IsDiophantineSpectrum A 1 1 := by
    refine ⟨one_pos, one_pos, fun lam hlam k m hm ↦ ?_⟩
    let edim : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) ≃ Fin 2 :=
      finCongr finrank_euclideanSpace_fin
    let lam' : Fin 2 → ℂ := lam ∘ edim.symm
    let m' : Fin 2 → ℕ := m ∘ edim.symm
    have hprod_eq : (∏ i, (Polynomial.X - Polynomial.C (lam i))) =
        (Polynomial.X - Polynomial.C (lam' 0)) * (Polynomial.X - Polynomial.C (lam' 1)) := by
      rw [← Fin.prod_univ_two (fun i : Fin 2 ↦ Polynomial.X - Polynomial.C (lam' i)),
        ← edim.prod_comp (fun i : Fin 2 ↦ Polynomial.X - Polynomial.C (lam' i))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [lam']
    rw [hcharC, hprod_eq] at hlam
    have hroot_iff : ∀ w : ℂ, (w - lam' 0) * (w - lam' 1) = (w - -2) * (w - -3) := fun w ↦ by
      have h := (congrArg (fun p : ℂ[X] ↦ p.eval w) hlam).symm
      simpa using h
    have h0 : lam' 0 = -2 ∨ lam' 0 = -3 := by
      have h := hroot_iff (lam' 0)
      rw [sub_self, zero_mul, eq_comm, mul_eq_zero, sub_eq_zero, sub_eq_zero] at h
      exact h
    have hprod : lam' 0 * lam' 1 = 6 := by
      have h := hroot_iff 0
      linear_combination h
    have hcases : (lam' 0 = -2 ∧ lam' 1 = -3) ∨ (lam' 0 = -3 ∧ lam' 1 = -2) := by
      rcases h0 with h0 | h0
      · refine Or.inl ⟨h0, mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0) ?_⟩
        linear_combination hprod + (-lam' 1) * h0
      · refine Or.inr ⟨h0, mul_left_cancel₀ (by norm_num : (-3 : ℂ) ≠ 0) ?_⟩
        linear_combination hprod + (-lam' 1) * h0
    have hm_sum : ∑ r, m r = m' 0 + m' 1 := by
      rw [← Fin.sum_univ_two m', ← edim.sum_comp m']
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [m']
    have hlin_eq : ∑ r, (m r : ℂ) * lam r = (m' 0 : ℂ) * lam' 0 + (m' 1 : ℂ) * lam' 1 := by
      rw [← Fin.sum_univ_two (fun r : Fin 2 ↦ (m' r : ℂ) * lam' r),
        ← edim.sum_comp (fun r : Fin 2 ↦ (m' r : ℂ) * lam' r)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [m', lam']
    have hk_eq : lam k = lam' (edim k) := by simp [lam']
    have hbound_int : ∀ (a b c : ℤ), 1 ≤ a * (m' 0 : ℤ) + b * (m' 1 : ℤ) - c →
        1 ≤ ‖(-(c : ℂ)) - ((m' 0 : ℂ) * (-(a : ℂ)) + (m' 1 : ℂ) * (-(b : ℂ)))‖ := by
      intro a b c hle
      let n : ℤ := a * (m' 0 : ℤ) + b * (m' 1 : ℤ) - c
      have heq : (-(c : ℂ)) - ((m' 0 : ℂ) * (-(a : ℂ)) + (m' 1 : ℂ) * (-(b : ℂ))) = (n : ℂ) := by
        push_cast [n]
        ring
      rw [heq, Complex.norm_intCast]
      exact_mod_cast hle.trans (le_abs_self n)
    have hge1 : 1 ≤ ‖lam k - ∑ r, (m r : ℂ) * lam r‖ := by
      rw [hk_eq, hlin_eq]
      obtain ⟨k', hk'⟩ : ∃ k' : Fin 2, edim k = k' := ⟨edim k, rfl⟩
      rw [hk']
      rcases hcases with ⟨hl0, hl1⟩ | ⟨hl0, hl1⟩ <;> fin_cases k'
      · simpa only [Fin.zero_eta, hl0, hl1, Int.cast_ofNat] using hbound_int 2 3 2 (by omega)
      · simpa only [Fin.mk_one, hl0, hl1, Int.cast_ofNat] using hbound_int 2 3 3 (by omega)
      · simpa only [Fin.zero_eta, hl0, hl1, Int.cast_ofNat] using hbound_int 3 2 3 (by omega)
      · simpa only [Fin.mk_one, hl0, hl1, Int.cast_ofNat] using hbound_int 3 2 2 (by omega)
    have hrpow : (1 : ℝ) * ((∑ r, m r : ℕ) : ℝ) ^ (-1 : ℝ) ≤ 1 := by
      rw [one_mul, Real.rpow_neg_one]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ ∑ r, m r))
    exact hrpow.trans hge1
  refine ⟨hdioph, hyperbolic_of_isDiophantineSpectrum hdioph, fun z hz ↦ ?_⟩
  rw [← Polynomial.eval_map_algebraMap, hcharC, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, mul_eq_zero,
    sub_eq_zero, sub_eq_zero] at hz
  rcases hz with rfl | rfl <;> norm_num

/-- Active witness for global Hurwitz linearization: on `ℝ`, the smooth globally Lipschitz
nonlinear vector field `f(x) = -x - x / (1 + x ^ 2)` has `f 0 = 0`, `fderiv ℝ f 0 = -2 • id`
(Hurwitz), and global attraction to `0`, so
`Dynamics.exists_globalFlow_hartmanGrobman_of_hurwitz_tendsto_zero` yields a global homeomorphism
`H : ℝ ≃ₜ ℝ` conjugating `(fderiv ℝ f 0).flow` to the nonlinear flow. -/
theorem exists_nontrivial_globalFlow_hartmanGrobman_hurwitz :
    let f : ℝ → ℝ := fun x ↦ -x - x / (1 + x ^ 2)
    ∃ (K : ℝ≥0) (hLip : LipschitzWith K f) (H : ℝ ≃ₜ ℝ),
      f 1 ≠ fderiv ℝ f 0 1 ∧
      H 0 = 0 ∧
      _root_.Flow.IsSemiconjugacy H (fderiv ℝ f 0).flow (TauCeti.flowOfLipschitz f hLip) := by
  intro f
  have hf_cd : ContDiff ℝ 1 f :=
    contDiff_id.neg.sub (contDiff_id.div (contDiff_const.add (contDiff_id.pow 2))
      fun x ↦ by positivity)
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (-1 - (1 - x ^ 2) / (1 + x ^ 2) ^ 2) x := fun x ↦ by
    have hpow2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x :=
      (hasDerivAt_pow 2 x).congr_deriv (by simp)
    have hden : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x :=
      ((hasDerivAt_const x (1 : ℝ)).add hpow2).congr_deriv (by simp)
    have hq : HasDerivAt (fun y : ℝ ↦ y / (1 + y ^ 2))
        ((1 * (1 + x ^ 2) - x * (2 * x)) / (1 + x ^ 2) ^ 2) x :=
      (hasDerivAt_id x).div hden (by positivity)
    exact ((hasDerivAt_id x).neg.sub hq).congr_deriv (by ring)
  have hf_bound : ∀ x : ℝ, ‖fderiv ℝ f x‖ ≤ 3 := fun x ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [(hf_deriv x).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg v)
    have h1 : 0 < (1 + x ^ 2) ^ 2 := by positivity
    have h2 : -(1 + x ^ 2) ^ 2 ≤ 1 - x ^ 2 := by nlinarith [sq_nonneg x]
    have h3 : 1 - x ^ 2 ≤ (1 + x ^ 2) ^ 2 := by nlinarith [sq_nonneg x]
    have hle1 : (1 - x ^ 2) / (1 + x ^ 2) ^ 2 ≤ 1 := (div_le_one h1).mpr h3
    have hge_neg1 : -1 ≤ (1 - x ^ 2) / (1 + x ^ 2) ^ 2 := (le_div_iff₀ h1).mpr (by linarith)
    rw [abs_le]
    constructor <;> linarith
  have hLip : LipschitzWith 3 f :=
    lipschitzWith_of_nnNorm_fderiv_le (hf_cd.differentiable one_ne_zero) fun x ↦ by
      simpa [← NNReal.coe_le_coe] using hf_bound x
  let ψ := TauCeti.flowOfLipschitz f hLip
  have hderiv0 : HasDerivAt f (-2) 0 := by
    convert hf_deriv 0 using 1
    norm_num
  have hfd0 : fderiv ℝ f 0 = (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    rw [hderiv0.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul, mul_comm]
  have hhurwitz : ∀ z : ℂ,
      Polynomial.aeval z ((fderiv ℝ f 0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).charpoly = 0 → z.re < 0 :=
    hurwitz_of_eq_smul_id (by norm_num) hfd0
  have hψ0 : ∀ t : ℝ, ψ t 0 = 0 :=
    (TauCeti.forall_flowOfLipschitz_eq_self_iff hLip 0).mpr (by simp [f])
  have hattr : ∀ x : ℝ, Tendsto (fun t ↦ ψ t x) atTop (𝓝 0) := by
    intro x
    let E_fun : ℝ → ℝ := fun t ↦ Real.exp (2 * t) * (ψ t x) ^ 2
    have hE_deriv : ∀ t : ℝ,
        HasDerivAt E_fun (-2 * Real.exp (2 * t) * (ψ t x) ^ 2 / (1 + (ψ t x) ^ 2)) t := by
      intro t
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul 2).exp
      have hψd : HasDerivAt (fun s : ℝ ↦ ψ s x) (f (ψ t x)) t :=
        TauCeti.hasDerivAt_flowOfLipschitz hLip x t
      have hsq : HasDerivAt (fun s : ℝ ↦ (ψ s x) ^ 2) (2 * ψ t x * f (ψ t x)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ ψ s x * ψ s x) (2 * ψ t x * f (ψ t x)) t :=
          (hψd.mul hψd).congr_deriv (by ring)
        convert h1 using 1
        ext s
        ring
      convert hexp.mul hsq using 1
      dsimp only [f]
      have hpos : 1 + (ψ t x) ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    have hE_ant : Antitone E_fun := by
      refine antitone_of_deriv_nonpos
        (fun t ↦ (hE_deriv t).differentiableAt) fun t ↦ ?_
      rw [(hE_deriv t).deriv]
      have h1 : 0 ≤ 2 * Real.exp (2 * t) * (ψ t x) ^ 2 := by positivity
      have h2 : 0 < 1 + (ψ t x) ^ 2 := by positivity
      have h3 : 0 ≤ 2 * Real.exp (2 * t) * (ψ t x) ^ 2 / (1 + (ψ t x) ^ 2) := div_nonneg h1 h2.le
      linarith [show -2 * Real.exp (2 * t) * (ψ t x) ^ 2 / (1 + (ψ t x) ^ 2) =
        -(2 * Real.exp (2 * t) * (ψ t x) ^ 2 / (1 + (ψ t x) ^ 2)) by ring]
    have hsq_le : ∀ t : ℝ, 0 ≤ t → (ψ t x) ^ 2 ≤ Real.exp (-2 * t) * x ^ 2 := fun t ht ↦ by
      have h1 : E_fun t ≤ E_fun 0 := hE_ant ht
      dsimp only [E_fun] at h1
      rw [ψ.map_zero_apply, mul_zero, Real.exp_zero, one_mul] at h1
      rw [show Real.exp (-2 * t) = (Real.exp (2 * t))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
      calc (ψ t x) ^ 2 = (Real.exp (2 * t))⁻¹ * (Real.exp (2 * t) * (ψ t x) ^ 2) := by field_simp
        _ ≤ (Real.exp (2 * t))⁻¹ * x ^ 2 := by gcongr
    have hnorm_le : ∀ᶠ t in atTop, ‖ψ t x‖ ≤ Real.exp (-t) * |x| := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hsq := hsq_le t ht
      have hrhs : Real.exp (-2 * t) * x ^ 2 = (Real.exp (-t) * |x|) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul, sq_abs]
        congr 2
        ring
      rw [hrhs] at hsq
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity), ← Real.norm_eq_abs] at hsqrt
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-t) * |x|) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const |x|
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_le hlim
  obtain ⟨H, hH0, hsem⟩ := exists_globalFlow_hartmanGrobman_of_hurwitz_tendsto_zero
    (by simp [f]) hf_cd.contDiffAt hhurwitz (TauCeti.hasDerivAt_flowOfLipschitz hLip) hψ0 hattr
  refine ⟨3, hLip, H, ?_, hH0, hsem⟩
  rw [hfd0]
  simp only [one_pow, one_div, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
    ne_eq, f]
  norm_num

/-- Sharpness counterexample for global attraction: for the pendulum damping `f(x) = -Real.sin x`
on `ℝ`, `f 0 = 0`, `fderiv ℝ f 0 = -id` is Hurwitz (`z.re = -1 < 0`), and `f` generates a smooth
global flow `ψ`, yet `Real.pi ≠ 0` is a second equilibrium (`ψ t Real.pi = Real.pi`), so global
attraction to `0` fails and no global homeomorphism `H : ℝ ≃ₜ ℝ` semiconjugates
`(fderiv ℝ f 0).flow` to `ψ`. -/
theorem not_exists_semiconj_multiEquilibrium_sin_flow :
    let f : ℝ → ℝ := fun x ↦ -Real.sin x
    let ψ : _root_.Flow ℝ ℝ := TauCeti.flowOfLipschitz f Real.lipschitzWith_sin.neg
    f 0 = 0 ∧
      ContDiffAt ℝ 1 f 0 ∧
      (∀ z : ℂ, Polynomial.aeval z ((fderiv ℝ f 0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).charpoly = 0 →
        z.re < 0) ∧
      (∀ (y t : ℝ), HasDerivAt (fun s ↦ ψ s y) (f (ψ t y)) t) ∧
      (∀ t : ℝ, ψ t 0 = 0) ∧
      (∀ t : ℝ, ψ t Real.pi = Real.pi) ∧
      ¬ Filter.Tendsto (fun t ↦ ψ t Real.pi) Filter.atTop (𝓝 0) ∧
      ¬ ∃ H : ℝ ≃ₜ ℝ, _root_.Flow.IsSemiconjugacy H (fderiv ℝ f 0).flow ψ := by
  intro f ψ
  have hfd0 : fderiv ℝ f 0 = (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    have h1 : HasDerivAt f (-1) 0 := by
      convert (Real.hasDerivAt_sin 0).neg using 1
      norm_num
    rw [h1.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul]
  have hhurwitz : ∀ z : ℂ,
      Polynomial.aeval z ((fderiv ℝ f 0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).charpoly = 0 → z.re < 0 :=
    hurwitz_of_eq_smul_id (by norm_num) hfd0
  have hψ0 : ∀ t : ℝ, ψ t 0 = 0 :=
    (TauCeti.forall_flowOfLipschitz_eq_self_iff Real.lipschitzWith_sin.neg 0).mpr
      (by simp)
  have hψpi : ∀ t : ℝ, ψ t Real.pi = Real.pi :=
    (TauCeti.forall_flowOfLipschitz_eq_self_iff Real.lipschitzWith_sin.neg Real.pi).mpr
      (by simp)
  have hnot_attr : ¬ Filter.Tendsto (fun t ↦ ψ t Real.pi) Filter.atTop (𝓝 0) := by
    simp only [hψpi, tendsto_const_nhds_iff]
    exact Real.pi_ne_zero
  refine ⟨by simp [f], Real.contDiff_sin.neg.contDiffAt, hhurwitz,
    TauCeti.hasDerivAt_flowOfLipschitz Real.lipschitzWith_sin.neg, hψ0, hψpi, hnot_attr, ?_⟩
  rintro ⟨H, hsem⟩
  have hfix : ∀ x : ℝ, ψ 1 x = x → H.symm x = 0 := by
    intro x hx
    have h1 : H ((fderiv ℝ f 0).flow 1 (H.symm x)) = ψ 1 (H (H.symm x)) :=
      hsem.semiconj 1 (H.symm x)
    rw [H.apply_symm_apply, hx] at h1
    have h2 : (fderiv ℝ f 0).flow 1 (H.symm x) = H.symm x :=
      H.injective (h1.trans (H.apply_symm_apply x).symm)
    have halg : ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) =
        algebraMap ℝ (ℝ →L[ℝ] ℝ) (-1) :=
      ContinuousLinearMap.ext fun _ ↦ by simp
    rw [ContinuousLinearMap.flow_apply, hfd0, one_smul, halg, ← algebraMap_exp_comm,
      ← Real.exp_eq_exp_ℝ] at h2
    have h2' : Real.exp (-1 : ℝ) * H.symm x = H.symm x := by
      simpa [Algebra.algebraMap_eq_smul_one, smul_eq_mul] using h2
    have hexp_ne : Real.exp (-1 : ℝ) - 1 ≠ 0 := by
      have : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    have hmul : (Real.exp (-1 : ℝ) - 1) * H.symm x = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hexp_ne
  have h0 : H.symm 0 = 0 := hfix 0 (hψ0 1)
  have hpi : H.symm Real.pi = 0 := hfix Real.pi (hψpi 1)
  exact Real.pi_ne_zero (H.symm.injective (hpi.trans h0.symm))

end Witnesses

end Dynamics

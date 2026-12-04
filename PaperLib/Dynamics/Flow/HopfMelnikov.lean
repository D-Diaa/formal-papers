/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.Floquet
public import PaperLib.Dynamics.CenterManifoldReduction.Homological
public import PaperLib.Dynamics.CenterManifoldReduction.SpectralSplitting
public import PaperLib.Dynamics.Flow.InvariantSubmanifold
public import PaperLib.Dynamics.Flow.PoincareSection
public import PaperLib.Dynamics.Hamiltonian.ResonantTorus
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Dynamics.Flow.ClosedOrbit

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Spectral Trichotomy, Poincaré–Dulac Normal Forms, and Hopf Bifurcation

Finite-dimensional center-manifold spectral trichotomy and graph-tangency invariance,
Poincaré–Dulac polynomial homological normal-form elimination, and Andronov–Hopf normal-form
nonresonance, periodic-orbit branching, radial orbital stability, and Floquet monodromy.

## Main definitions

- `PaperLib.Dynamics.IsNonresonantSpectrum`, `PaperLib.Dynamics.IsNonresonantDegree`:
  Poincaré–Dulac nonresonance conditions for diagonal spectra $\lambda \in R^d$.
- `PaperLib.Dynamics.homologicalAd`, `PaperLib.Dynamics.homologicalQuotient`:
  Poincaré–Dulac homological operator $\mathrm{ad}_\Lambda$ on polynomial vector fields and its
  monomial nonresonant inverse.
- `PaperLib.Dynamics.hopfSupercriticalRadius`: supercritical Hopf limit-cycle radius
  $\sqrt{\mu / a}$.
- `PaperLib.Dynamics.hopfNormalFormField`: cubic Andronov–Hopf normal-form planar vector field
  $V_{\mu, \omega_0, a}$.

## Main results

- `PaperLib.Dynamics.centerManifold_spectralTrichotomy`: center–stable–unstable spectral splitting
  $E = T_s \oplus T_u \oplus T_c$ from `Dynamics.HasExponentialTrichotomy` and hyperbolicity
  equivalence `T_c = ⊥`.
- `PaperLib.Dynamics.centerGraph_invarianceDefect_iff_slowManifold`,
  `PaperLib.Dynamics.solvesHomologicalEqAt_iff_evolutionary`: graph-tangency equivalence for
  invariant slow manifolds and evolutionary homological bridge.
- `PaperLib.Dynamics.coeff_homologicalAd`, `PaperLib.Dynamics.isHomogeneous_homologicalAd`,
  `PaperLib.Dynamics.coeff_homologicalQuotient`,
  `PaperLib.Dynamics.isHomogeneous_homologicalQuotient`,
  `PaperLib.Dynamics.homologicalAd_monomial`: algebraic and homogeneity API for `homologicalAd` and
  `homologicalQuotient`.
- `PaperLib.Dynamics.poincareDulac_resonant_decomposition`,
  `PaperLib.Dynamics.poincareDulac_normalForm`,
  `PaperLib.Dynamics.poincareDulac_normalForm_of_isNonresonantSpectrum`: Poincaré–Dulac resonant
  decomposition and degreewise normal-form elimination.
- `PaperLib.Dynamics.hopfNormalForm_nonresonance`,
  `PaperLib.Dynamics.hopfBifurcation_periodicOrbit`,
  `PaperLib.Dynamics.hopfCubic_orbitalStability_floquet`,
  `PaperLib.Dynamics.hopfNormalFormField_periodic_eq_zero_of_nonpos`,
  `PaperLib.Dynamics.hopfNormalFormField_periodic_eq_zero_of_linear`: Andronov–Hopf nonresonance,
  periodic-orbit branching, Bernoulli radial attraction, Floquet monodromy, and non-branching
  regimes.

## References

- J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Applied Mathematical Sciences **42**, Springer-Verlag, New York, 1983, Ch. 3
  (§§3.2–3.4), ISBN 0-387-90819-6, doi:10.1007/978-1-4612-1140-2.
- L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Texts in Applied Mathematics
  **7**, Springer-Verlag, New York, 2001, §§2.7, 4.4, ISBN 0-387-95116-4,
  doi:10.1007/978-1-4613-0003-8.
- E. A. Coddington and N. Levinson, *Theory of Ordinary Differential Equations*, McGraw–Hill,
  New York, 1955, Ch. 3, ISBN 0-07-011542-7.

## Tags

center manifold, spectral trichotomy, Poincare-Dulac normal form, Hopf bifurcation, Floquet
-/

public section

namespace PaperLib.Dynamics

open Filter Set Polynomial
open _root_.Dynamics
open scoped Matrix Matrix.Norms.Operator Topology

/-! ### 1. Spectral Trichotomy and Center Manifold Invariance -/

section SpectralTrichotomy

private lemma exp_real_orbit_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) {U : ℝ → E}
    (hU : ∀ t : ℝ, HasDerivAt U (A (U t)) t) (t : ℝ) :
    U t = NormedSpace.exp (t • A) (U 0) := by
  let V : ℝ → E := fun s ↦ NormedSpace.exp ((-s) • A) (U s)
  have hVd : ∀ s : ℝ, HasDerivAt V 0 s := fun s ↦ by
    have he : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • A))
        (-(NormedSpace.exp ((-s) • A) * A)) s := by
      simpa only [smul_neg, ← neg_smul, mul_neg] using
        hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) s
    refine (he.clm_apply (hU s)).congr_deriv ?_
    change (-(NormedSpace.exp ((-s) • A) * A)) (U s) + NormedSpace.exp ((-s) • A) (A (U s)) = 0
    rw [neg_apply]
    exact neg_add_cancel _
  have hVc := is_const_of_deriv_eq_zero (fun s ↦ (hVd s).differentiableAt)
    (fun s ↦ (hVd s).deriv) t 0
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  have hinv : NormedSpace.exp (t • A) (V t) = U t := by
    change (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) (U t) = U t
    rw [← NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left t).smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
  rw [← hinv, hVc]
  simp [V, NormedSpace.exp_zero]

private lemma exists_real_eig_pair_of_complexifiedSpectrum {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] (L : W →ₗ[ℝ] W) {z : ℂ}
    (hz : z ∈ complexifiedSpectrum L) :
    ∃ u w : W, (u ≠ 0 ∨ w ≠ 0) ∧
      L u = z.re • u - z.im • w ∧ L w = z.im • u + z.re • w := by
  classical
  let b := Module.Free.chooseBasis ℝ W
  let M : Matrix _ _ ℝ := LinearMap.toMatrix b b L
  have hdet : (Matrix.scalar _ z - M.map (algebraMap ℝ ℂ)).det = 0 := by
    rw [← Matrix.eval_charpoly, Matrix.charpoly_map, Polynomial.eval_map,
      ← Polynomial.aeval_def, LinearMap.charpoly_toMatrix]
    exact (mem_complexifiedSpectrum_iff_aeval_charpoly L z).mp hz
  obtain ⟨v, hv0, hvmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv_eq : (M.map (algebraMap ℝ ℂ)).mulVec v = z • v := by
    rw [Matrix.sub_mulVec] at hvmul
    rw [← sub_eq_zero.mp hvmul]
    ext i
    simp [Matrix.scalar_apply]
  let u : W := ∑ i, (v i).re • b i
  let w : W := ∑ i, (v i).im • b i
  have huw : u ≠ 0 ∨ w ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hv0
    ext i
    exact Complex.ext
      (by simpa [u, map_sum, map_smul, Finsupp.single_apply] using congrArg (b.repr · i) hc.1)
      (by simpa [w, map_sum, map_smul, Finsupp.single_apply] using congrArg (b.repr · i) hc.2)
  have hcoord : ∀ i, ∑ j, M i j * (v j).re = z.re * (v i).re - z.im * (v i).im ∧
      ∑ j, M i j * (v j).im = z.im * (v i).re + z.re * (v i).im := fun i ↦ by
    have hi := congrFun hv_eq i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hi
    exact ⟨by simpa [Complex.re_sum, Complex.mul_re] using congrArg Complex.re hi,
      by simpa [Complex.im_sum, Complex.mul_im, add_comm] using congrArg Complex.im hi⟩
  have hM : ∀ j i, b.repr (L (b j)) i = M i j := fun j i ↦ by simp [M, LinearMap.toMatrix_apply]
  refine ⟨u, w, huw, b.repr.injective ?_, b.repr.injective ?_⟩
  · ext i
    simp only [u, w, map_sum, map_smul, map_sub, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, hM, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.smul_single, mul_one, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← (hcoord i).1]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · ext i
    simp only [u, w, map_sum, map_smul, map_add, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, hM, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.smul_single, mul_one, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← (hcoord i).2]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma oscillatory_orbit_eq_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) {a b : E} {z : ℂ}
    (hAa : A a = z.re • a - z.im • b) (hAb : A b = z.im • a + z.re • b) (t : ℝ) :
    Real.exp (z.re * t) • (Real.cos (z.im * t) • a - Real.sin (z.im * t) • b) =
      NormedSpace.exp (t • A) a := by
  let U : ℝ → E := fun s ↦
    Real.exp (z.re * s) • (Real.cos (z.im * s) • a - Real.sin (z.im * s) • b)
  have hUd : ∀ s : ℝ, HasDerivAt U (A (U s)) s := fun s ↦ by
    have he := (Real.hasDerivAt_exp (z.re * s)).comp s
      (by simpa using (hasDerivAt_id s).const_mul z.re)
    have hc := (Real.hasDerivAt_cos (z.im * s)).comp s
      (by simpa using (hasDerivAt_id s).const_mul z.im)
    have hs := (Real.hasDerivAt_sin (z.im * s)).comp s
      (by simpa using (hasDerivAt_id s).const_mul z.im)
    have hvec : HasDerivAt (fun r ↦ Real.cos (z.im * r) • a - Real.sin (z.im * r) • b)
        ((-Real.sin (z.im * s) * z.im) • a - (Real.cos (z.im * s) * z.im) • b) s :=
      (hc.smul_const a).sub (hs.smul_const b)
    refine (he.smul hvec).congr_deriv ?_
    simp only [U, Function.comp_apply, map_smul, map_sub, hAa, hAb]
    module
  simpa [U] using exp_real_orbit_unique A hUd t

private lemma real_part_le_of_stroboscopic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] E} {W : Submodule ℝ E} {a : E} (haW : a ∈ W) (ha0 : a ≠ 0)
    {z : ℂ} {K r sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hbound : ∀ (t : ℝ), 0 ≤ sgn * t → ∀ x ∈ W,
      ‖NormedSpace.exp (t • A) x‖ ≤ K * Real.exp (r * t) * ‖x‖)
    (hexp : ∀ k : ℕ, ∃ t : ℝ, (k : ℝ) ≤ sgn * t ∧
      NormedSpace.exp (t • A) a = Real.exp (z.re * t) • a) :
    sgn * z.re ≤ sgn * r := by
  by_contra hgt
  push Not at hgt
  have hpos : 0 < sgn * z.re - sgn * r := sub_pos.mpr hgt
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log K / (sgn * z.re - sgn * r))
  obtain ⟨t, htN, hte⟩ := hexp N
  have hb := hbound t ((Nat.cast_nonneg N).trans htN) a haW
  rw [hte, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at hb
  have h1 : Real.exp ((z.re - r) * t) ≤ K := by
    rw [sub_mul, Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
    simpa [mul_comm K] using le_of_mul_le_mul_right hb (norm_pos_iff.mpr ha0)
  have h2 : (z.re - r) * t ≤ Real.log K := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hsq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hmeq : (sgn * z.re - sgn * r) * (sgn * t) = (z.re - r) * t := by
    calc (sgn * z.re - sgn * r) * (sgn * t) = (sgn * sgn) * ((z.re - r) * t) := by ring
      _ = (z.re - r) * t := by rw [hsq, one_mul]
  rw [← hmeq] at h2
  have h3 := (div_lt_iff₀ hpos).mp hN
  nlinarith

private lemma real_part_bound_of_exp_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →L[ℝ] E) {W : Submodule ℝ E} (hW : ∀ w ∈ W, A w ∈ W)
    {z : ℂ} (hz : z ∈ complexifiedSpectrum (A.toLinearMap.restrict hW))
    {K r : ℝ} (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (hbound : ∀ (t : ℝ), 0 ≤ sgn * t → ∀ x ∈ W,
      ‖NormedSpace.exp (t • A) x‖ ≤ K * Real.exp (r * t) * ‖x‖) :
    sgn * z.re ≤ sgn * r := by
  obtain ⟨u, w, huw, hLu, hLw⟩ :=
    exists_real_eig_pair_of_complexifiedSpectrum (A.toLinearMap.restrict hW) hz
  have hpair : ∀ a b : E, a ∈ W → a ≠ 0 → A a = z.re • a - z.im • b →
      A b = z.im • a + z.re • b → sgn * z.re ≤ sgn * r := fun a b haW ha0 hAa hAb ↦ by
    have hUe : ∀ t : ℝ,
        Real.exp (z.re * t) • (Real.cos (z.im * t) • a - Real.sin (z.im * t) • b) =
          NormedSpace.exp (t • A) a := oscillatory_orbit_eq_exp A hAa hAb
    by_cases him : z.im = 0
    · refine real_part_le_of_stroboscopic haW ha0 hsgn hbound fun k ↦
        ⟨sgn * k, by rcases hsgn with rfl | rfl <;> simp, by rw [← hUe]; simp [him]⟩
    · let Tper : ℝ := 2 * Real.pi / |z.im|
      have hTp : 0 < Tper := div_pos (by positivity) (abs_pos.mpr him)
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / Tper)
      let kint : ℕ → ℤ := fun k ↦ if sgn = 1 then ((k * m : ℕ) : ℤ) else -((k * m : ℕ) : ℤ)
      refine real_part_le_of_stroboscopic haW ha0 hsgn hbound fun k ↦
        ⟨(kint k : ℝ) * Tper, ?_, ?_⟩
      · have hki : sgn * ((kint k : ℝ) * Tper) = (k * m : ℕ) * Tper := by
          rcases hsgn with rfl | rfl <;> simp [kint]
          norm_num
        rw [hki]
        push_cast
        nlinarith [((div_lt_iff₀ hTp).mp hm).le, Nat.cast_nonneg (α := ℝ) k]
      · have harg : z.im * ((kint k : ℝ) * Tper) =
            if 0 ≤ z.im then (kint k : ℝ) * (2 * Real.pi)
            else -((kint k : ℝ) * (2 * Real.pi)) := by
          split_ifs with h
          · simp [Tper, abs_of_nonneg h]
            field_simp [him]
          · simp [Tper, abs_of_neg (not_le.mp h)]
            field_simp [him]
        rw [← hUe]
        split_ifs at harg <;> rw [harg]
        · simp [show Real.sin ((kint k : ℝ) * (2 * Real.pi)) = 0 by
            simpa using Real.sin_add_int_mul_two_pi 0 (kint k)]
        · simp [show Real.sin (-((kint k : ℝ) * (2 * Real.pi))) = 0 by
            rw [Real.sin_neg, neg_eq_zero]
            simpa using Real.sin_add_int_mul_two_pi 0 (kint k)]
  rcases huw with hu0 | hw0
  · exact hpair u w u.2 (Subtype.coe_ne_coe.mpr hu0) (congrArg Subtype.val hLu)
      (congrArg Subtype.val hLw)
  · exact hpair w (-u) w.2 (Subtype.coe_ne_coe.mpr hw0)
      (by rw [show A w.1 = z.im • u.1 + z.re • w.1 from congrArg Subtype.val hLw, smul_neg]
          module)
      (by rw [map_neg, show A u.1 = z.re • u.1 - z.im • w.1 from congrArg Subtype.val hLu]
          module)

/-- **Spectral Trichotomy and Center-Stable-Unstable Splitting.** Every continuous linear
operator `A` on a finite-dimensional real normed space `E` admits idempotent spectral projections
`Pc`, `Ps`, `Pu` satisfying `HasExponentialTrichotomy`, decomposing `E = Ts ⊔ Tu ⊔ Tc` into
invariant spectral subspaces with `Re < 0`, `Re > 0`, and `Re = 0`, and `A` is hyperbolic at `0`
iff `Tc = ⊥`. -/
theorem centerManifold_spectralTrichotomy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →L[ℝ] E) :
    ∃ (Pc Ps Pu : E →L[ℝ] E) (Kh α : ℝ), 0 < Kh ∧ 0 < α ∧
      (∀ γ : ℝ, 0 < γ → γ < α →
        ∃ Kc : ℝ, 0 < Kc ∧ HasExponentialTrichotomy A Pc Ps Pu Kc Kh γ α) ∧
      (let Tc := LinearMap.range Pc.toLinearMap
       let Ts := LinearMap.range Ps.toLinearMap
       let Tu := LinearMap.range Pu.toLinearMap
       Ts ⊔ Tu ⊔ Tc = ⊤ ∧ Disjoint Ts Tu ∧ Disjoint (Ts ⊔ Tu) Tc ∧
       IsInvariantSpectralSubspace A.toLinearMap Ts {z : ℂ | z.re < 0} ∧
       IsInvariantSpectralSubspace A.toLinearMap Tu {z : ℂ | 0 < z.re} ∧
       IsInvariantSpectralSubspace A.toLinearMap Tc {z : ℂ | z.re = 0} ∧
       (IsHyperbolicSingularity (fun x ↦ A x) 0 ↔ Tc = ⊥)) := by
  -- Step 1: Extract finite-dimensional exponential trichotomy and projection algebra.
  obtain ⟨Pc, Ps, Pu, Kh, α, hKh, hα, htrich⟩ := exists_hasExponentialTrichotomy A
  obtain ⟨_, _, h0⟩ := htrich (α / 2) (half_pos hα) (half_lt_self hα)
  have ⟨hPc, hPs, hPu, hcs, _, hcu, _, hsu, _, _, hcA, hsA, huA,
    _, _, _, _, _, hbs0, hbu0⟩ := h0
  let Tc := LinearMap.range Pc.toLinearMap
  let Ts := LinearMap.range Ps.toLinearMap
  let Tu := LinearMap.range Pu.toLinearMap
  have hidem : ∀ {P : E →L[ℝ] E}, IsIdempotentElem P → ∀ v : E, P (P v) = P v :=
    fun hP v ↦ congrArg (· v) hP.eq
  have hzero : ∀ {P Q : E →L[ℝ] E}, P * Q = 0 → ∀ v : E, P (Q v) = 0 :=
    fun hPQ v ↦ by simpa using congrArg (· v) hPQ
  have hinv : ∀ {P : E →L[ℝ] E}, Commute A P →
      ∀ w ∈ LinearMap.range P.toLinearMap, A w ∈ LinearMap.range P.toLinearMap := by
    rintro P hAP _ ⟨v, rfl⟩
    exact ⟨A v, congrArg (· v) hAP.eq.symm⟩
  -- Step 2: Prove direct-sum decomposition `Ts ⊔ Tu ⊔ Tc = ⊤` and pairwise disjointness.
  have hsum : Ts ⊔ Tu ⊔ Tc = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    have hv : Ps v + Pu v + Pc v = v := by
      have := h0.proj_add_apply v
      abel_nf at this ⊢
      exact this
    rw [← hv]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨v, rfl⟩))
      (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨v, rfl⟩)))
      (Submodule.mem_sup_right ⟨v, rfl⟩)
  have hdisj_su : Disjoint Ts Tu := Submodule.disjoint_def.mpr fun _ ⟨a, ha⟩ ⟨b, hab⟩ ↦ by
    have h1 := congrArg Ps (ha.trans hab.symm)
    change Ps (Ps a) = Ps (Pu b) at h1
    rw [hidem hPs, hzero hsu] at h1
    exact ha.symm.trans h1
  have hdisj_suc : Disjoint (Ts ⊔ Tu) Tc := Submodule.disjoint_def.mpr fun _ hsu' ⟨c, hc⟩ ↦ by
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hsu'
    have h1 := congrArg Pc hc.symm
    simp only [map_add, ContinuousLinearMap.coe_coe] at h1
    rw [hzero hcs, hzero hcu, add_zero, hidem hPc] at h1
    exact hc.symm.trans h1.symm
  -- Step 3: Characterize the complexified spectra on `Ts`, `Tu`, and `Tc`.
  have hTsI := hinv hsA
  have hTuI := hinv huA
  have hTcI := hinv hcA
  have hTsS : IsInvariantSpectralSubspace A.toLinearMap Ts {z : ℂ | z.re < 0} :=
    ⟨hTsI, fun z hz ↦ lt_of_le_of_lt (by
      simpa using real_part_bound_of_exp_bound A hTsI hz (r := -α) 1 (Or.inl rfl)
        fun t ht x hx ↦ by
          obtain ⟨v, rfl⟩ := hx
          simpa [hidem hPs, neg_mul] using hbs0 t (by simpa using ht) (Ps v))
      (neg_lt_zero.mpr hα)⟩
  have hTuS : IsInvariantSpectralSubspace A.toLinearMap Tu {z : ℂ | 0 < z.re} :=
    ⟨hTuI, fun z hz ↦ by
      have := real_part_bound_of_exp_bound A hTuI hz (r := α) (-1) (Or.inr rfl)
        fun t ht x hx ↦ by
          obtain ⟨v, rfl⟩ := hx
          simpa [hidem hPu] using hbu0 t (by linarith) (Pu v)
      change 0 < z.re
      linarith⟩
  have hTcS : IsInvariantSpectralSubspace A.toLinearMap Tc {z : ℂ | z.re = 0} := by
    refine ⟨hTcI, fun z hz ↦ by_contra fun hne ↦ ?_⟩
    have hle : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ∀ γ ∈ Ioo 0 α, sgn * z.re ≤ γ := by
      intro sgn hsgn γ hγ
      obtain ⟨_, _, hγt⟩ := htrich γ hγ.1 hγ.2
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbc, _, _⟩ := hγt
      have := real_part_bound_of_exp_bound A hTcI hz (r := sgn * γ) sgn hsgn
        fun t ht x hx ↦ by
          obtain ⟨v, rfl⟩ := hx
          have hb := hbc t (Pc v)
          rw [hidem hPc] at hb
          rcases hsgn with rfl | rfl
          · rw [abs_of_nonneg (by simpa using ht)] at hb
            simpa using hb
          · rw [abs_of_nonpos (by linarith)] at hb
            simpa [mul_neg, neg_mul] using hb
      rcases hsgn with rfl | rfl <;> linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hle (-1) (Or.inr rfl) (min (α / 2) ((-z.re) / 2))
        ⟨lt_min (half_pos hα) (half_pos (neg_pos.mpr hlt)),
          (min_le_left _ _).trans_lt (half_lt_self hα)⟩
      linarith [min_le_right (α / 2) ((-z.re) / 2)]
    · have := hle 1 (Or.inl rfl) (min (α / 2) (z.re / 2))
        ⟨lt_min (half_pos hα) (half_pos hgt), (min_le_left _ _).trans_lt (half_lt_self hα)⟩
      linarith [min_le_right (α / 2) (z.re / 2)]
  -- Step 4: Deduce hyperbolicity equivalence `IsHyperbolicSingularity ↔ Tc = ⊥`.
  have hhyp : IsHyperbolicSingularity (fun x ↦ A x) 0 ↔ Tc = ⊥ := by
    have hspec := complexifiedSpectrum_eq_union_three A.toLinearMap hsum hdisj_su hdisj_suc
      hTsI hTuI hTcI
    rw [isHyperbolicSingularity_iff, A.hasFDerivAt.fderiv, hspec]
    refine ⟨fun ⟨_, _, hne⟩ ↦ ?_, fun hbot ↦ ⟨A.differentiableAt, map_zero A, fun z hz ↦ ?_⟩⟩
    · have hsub := (complexifiedSpectrum_eq_empty_iff (A.toLinearMap.restrict hTcI)).mp
        (Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hne z (Or.inr hz) (hTcS.2 z hz))
      exact (Submodule.eq_bot_iff Tc).mpr fun x hx ↦
        congrArg Subtype.val (@Subsingleton.elim ↥Tc hsub ⟨x, hx⟩ 0)
    · have hempty := (complexifiedSpectrum_eq_empty_iff (A.toLinearMap.restrict hTcI)).mpr
        (Submodule.subsingleton_iff_eq_bot.mpr hbot)
      rw [hempty, Set.union_empty] at hz
      exact hz.elim (fun h ↦ (hTsS.2 z h).ne) (fun h ↦ (hTuS.2 z h).ne')
  exact ⟨Pc, Ps, Pu, Kh, α, hKh, hα, htrich, hsum, hdisj_su, hdisj_suc, hTsS, hTuS, hTcS, hhyp⟩

/-- **Center-Graph Invariance Equivalence.** On an open set `U` where `φ : Ec → Eh` is
differentiable, vanishing of the center-manifold `invarianceDefect` on `U` is equivalent to the
homotopy graph `Φ(u, p) = (u, p • φ u)` with reduced field
`g(u, p) = p • reducedVectorField Ac fc φ u` being an `IsInvariantSlowManifoldOn` for
`p • coupledVectorField Ac Ah fc fh` on `U ×ˢ {0, 1}`. -/
theorem centerGraph_invarianceDefect_iff_slowManifold {Ec Eh : Type*} [NormedAddCommGroup Ec]
    [NormedSpace ℝ Ec] [NormedAddCommGroup Eh] [NormedSpace ℝ Eh]
    (Ac : Ec →L[ℝ] Ec) (Ah : Eh →L[ℝ] Eh) (fc : Ec × Eh → Ec) (fh : Ec × Eh → Eh)
    {φ : Ec → Eh} {U : Set Ec} (hU : IsOpen U) (hφ : DifferentiableOn ℝ φ U) :
    IsAmplitudeSplitting (ContinuousLinearMap.fst ℝ Ec Eh) (ContinuousLinearMap.inl ℝ Ec Eh) ∧
      ((∀ x ∈ U, invarianceDefect Ac Ah fc fh φ (fderiv ℝ φ x) x = 0) ↔
        IsInvariantSlowManifoldOn (ContinuousLinearMap.fst ℝ Ec Eh)
          (ContinuousLinearMap.inl ℝ Ec Eh)
          (fun vp : (Ec × Eh) × ℝ ↦ vp.2 • coupledVectorField Ac Ah fc fh vp.1)
          (U ×ˢ ({0, 1} : Set ℝ))
          (fun xp ↦ (xp.1, xp.2 • φ xp.1))
          (fun xp ↦ xp.2 • reducedVectorField Ac fc φ xp.1)) := by
  refine ⟨fun _ ↦ rfl, ?_⟩
  rw [isInvariantSlowManifoldOn_iff]
  have hpair : ∀ u ∈ U, HasFDerivAt (fun u' ↦ (u', (1 : ℝ) • φ u'))
      ((ContinuousLinearMap.id ℝ Ec).prod (fderiv ℝ φ u)) u := fun u hu ↦ by
    simpa [one_smul] using (hasFDerivAt_id u).prodMk
      ((hφ u hu).differentiableAt (hU.mem_nhds hu)).hasFDerivAt
  refine ⟨fun hinv ↦ ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ ⟨by simp, by simp⟩, fun u p hup ↦ ?_⟩,
      fun ⟨_, _, htang⟩ x hx ↦ ?_⟩
  · rcases hup with ⟨hu, rfl | rfl⟩
    · exact ⟨(differentiableAt_id.prodMk (differentiableAt_const (0 : Eh))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp), by simp⟩
    · refine ⟨(hpair u hu).differentiableAt, ?_⟩
      rw [(hpair u hu).fderiv]
      have hid := hinv u hu
      rw [invarianceDefect_apply, sub_eq_zero] at hid
      ext
      · simp only [reducedVectorField_apply, smul_add, one_smul, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, coupledVectorField_apply]
      · simp only [reducedVectorField_apply, smul_add, one_smul, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, coupledVectorField_apply]
        exact sub_eq_iff_eq_add'.mp hid
  · have h1 := (htang x 1 ⟨hx, Or.inr rfl⟩).2
    rw [(hpair x hx).fderiv] at h1
    have hsnd := congrArg Prod.snd h1
    simp only [one_smul, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq,
      coupledVectorField_apply, reducedVectorField_apply] at hsnd
    rw [invarianceDefect_apply, hsnd]
    abel

/-- Bridge between slow-manifold `SolvesHomologicalEqAt` and `SolvesEvolutionaryHomologicalEq`
in the direct-embedding case `j = id`, `Bop = 0`. -/
theorem solvesHomologicalEqAt_iff_evolutionary {U P V : Type*} [Zero P]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (π : V →L[ℝ] U) (ι : U →L[ℝ] V) (F : V × P → V) (r : U × P → V)
    (Φ' : U × P → V) (g' : U × P → U) (u : U) (p : P) :
    SolvesHomologicalEqAt π ι F r Φ' g' u p ↔
      SolvesEvolutionaryHomologicalEq (ContinuousLinearMap.id ℝ V)
        (fun _ : V × P ↦ (0 : ℝ)) π ι (fun u' ↦ slowLinearization ι F u')
        Φ' g' r (fun _ ↦ (0 : ℝ)) (u, p) := by
  rw [solvesHomologicalEqAt_iff, solvesEvolutionaryHomologicalEq_iff]
  simp [homologicalOp_apply, evolutionaryHomologicalOp_apply]

end SpectralTrichotomy

/-! ### 2. Poincaré--Dulac Nonresonance and Polynomial Homological Normal Forms -/

section PoincareDulac

/-- **Nonresonant Spectrum (Poincaré--Dulac).** A spectrum `lam : Fin d → R` is nonresonant if
no monomial resonance $\sum_i m_i \lambda_i = \lambda_j$ occurs for $\sum_i m_i \ge 2$. -/
@[expose] def IsNonresonantSpectrum {d : ℕ} {R : Type*} [CommSemiring R] (lam : Fin d → R) :
    Prop :=
  ∀ (j : Fin d) (m : Fin d → ℕ), 2 ≤ ∑ i, m i → ∑ i, (m i : R) * lam i ≠ lam j

/-- Unfolded definition of `PaperLib.Dynamics.IsNonresonantSpectrum`. -/
theorem isNonresonantSpectrum_def {d : ℕ} {R : Type*} [CommSemiring R] (lam : Fin d → R) :
    IsNonresonantSpectrum lam =
      ∀ (j : Fin d) (m : Fin d → ℕ), 2 ≤ ∑ i, m i → ∑ i, (m i : R) * lam i ≠ lam j := rfl

/-- Characterization of `PaperLib.Dynamics.IsNonresonantSpectrum`. -/
theorem isNonresonantSpectrum_iff {d : ℕ} {R : Type*} [CommSemiring R] {lam : Fin d → R} :
    IsNonresonantSpectrum lam ↔
      ∀ (j : Fin d) (m : Fin d → ℕ), 2 ≤ ∑ i, m i → ∑ i, (m i : R) * lam i ≠ lam j :=
  Iff.rfl

/-- **Degree-`deg` Nonresonance Condition.** A spectrum `lam : Fin d → R` is nonresonant at
homogeneous degree `deg` if $\sum_i m_i \lambda_i \neq \lambda_j$ for all multi-indices `m` of
total degree `deg`. -/
@[expose] def IsNonresonantDegree {d : ℕ} {R : Type*} [CommSemiring R] (lam : Fin d → R)
    (deg : ℕ) : Prop :=
  ∀ (j : Fin d) (m : Fin d → ℕ), ∑ i, m i = deg → ∑ i, (m i : R) * lam i ≠ lam j

/-- Unfolded definition of `PaperLib.Dynamics.IsNonresonantDegree`. -/
theorem isNonresonantDegree_def {d : ℕ} {R : Type*} [CommSemiring R] (lam : Fin d → R)
    (deg : ℕ) :
    IsNonresonantDegree lam deg =
      ∀ (j : Fin d) (m : Fin d → ℕ), ∑ i, m i = deg → ∑ i, (m i : R) * lam i ≠ lam j := rfl

/-- Characterization of `PaperLib.Dynamics.IsNonresonantDegree`. -/
theorem isNonresonantDegree_iff {d : ℕ} {R : Type*} [CommSemiring R] {lam : Fin d → R}
    {deg : ℕ} :
    IsNonresonantDegree lam deg ↔
      ∀ (j : Fin d) (m : Fin d → ℕ), ∑ i, m i = deg → ∑ i, (m i : R) * lam i ≠ lam j :=
  Iff.rfl

/-- A full nonresonant spectrum is nonresonant at every degree `deg ≥ 2`. -/
theorem IsNonresonantSpectrum.isNonresonantDegree {d : ℕ} {R : Type*} [CommSemiring R]
    {lam : Fin d → R} (h : IsNonresonantSpectrum lam) {deg : ℕ} (hdeg : 2 ≤ deg) :
    IsNonresonantDegree lam deg := fun j m hm ↦
  h j m (hdeg.trans_eq hm.symm)

/-- Full nonresonance is equivalent to degreewise nonresonance at all nonlinear degrees
`deg ≥ 2`. -/
theorem isNonresonantSpectrum_iff_forall_degree {d : ℕ} {R : Type*} [CommSemiring R]
    {lam : Fin d → R} :
    IsNonresonantSpectrum lam ↔ ∀ deg : ℕ, 2 ≤ deg → IsNonresonantDegree lam deg :=
  ⟨fun h _ hdeg ↦ h.isNonresonantDegree hdeg, fun h j m hm ↦ h (∑ i, m i) hm j m rfl⟩

/-- Scaling a nonresonant spectrum over a domain by a nonzero scalar preserves nonresonance. -/
theorem IsNonresonantSpectrum.smul {d : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    {lam : Fin d → R} (h : IsNonresonantSpectrum lam) {c : R} (hc : c ≠ 0) :
    IsNonresonantSpectrum (c • lam) := fun j m hm eq ↦ by
  apply h j m hm
  apply mul_left_cancel₀ hc
  simpa [Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm] using eq

/-- **Poincaré--Dulac Homological Operator $\mathrm{ad}_\Lambda$.** For a diagonal linear vector
field $\Lambda(x)_i = \lambda_i x_i$ and a polynomial vector field $H$, returns
$(\mathrm{ad}_\Lambda H)_j = \sum_i \lambda_i x_i \partial_{x_i} H_j - \lambda_j H_j$. -/
@[expose] noncomputable def homologicalAd {d : ℕ} {R : Type*} [CommRing R] (lam : Fin d → R)
    (H : Fin d → MvPolynomial (Fin d) R) (j : Fin d) : MvPolynomial (Fin d) R :=
  (∑ i : Fin d, MvPolynomial.C (lam i) * MvPolynomial.X i * MvPolynomial.pderiv i (H j)) -
    MvPolynomial.C (lam j) * H j

/-- Unfolded definition of `PaperLib.Dynamics.homologicalAd`. -/
theorem homologicalAd_def {d : ℕ} {R : Type*} [CommRing R] (lam : Fin d → R)
    (H : Fin d → MvPolynomial (Fin d) R) :
    homologicalAd lam H = fun j ↦
      (∑ i : Fin d, MvPolynomial.C (lam i) * MvPolynomial.X i * MvPolynomial.pderiv i (H j)) -
        MvPolynomial.C (lam j) * H j := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.homologicalAd`. -/
@[grind =]
theorem homologicalAd_apply {d : ℕ} {R : Type*} [CommRing R] (lam : Fin d → R)
    (H : Fin d → MvPolynomial (Fin d) R) (j : Fin d) :
    homologicalAd lam H j =
      (∑ i : Fin d, MvPolynomial.C (lam i) * MvPolynomial.X i * MvPolynomial.pderiv i (H j)) -
        MvPolynomial.C (lam j) * H j := rfl

/-- Vanishing of `homologicalAd` on the zero polynomial vector field. -/
@[simp]
theorem homologicalAd_zero {d : ℕ} {R : Type*} [CommRing R] (lam : Fin d → R) :
    homologicalAd lam (0 : Fin d → MvPolynomial (Fin d) R) = 0 := by
  ext j
  simp [homologicalAd_apply]

/-- **Diagonal Monomial Eigenvalue Identity.** Each monomial $c x^m e_j$ is an eigenvector of
`homologicalAd lam` with eigenvalue $\sum_i m_i \lambda_i - \lambda_j$. -/
theorem homologicalAd_monomial {d : ℕ} {R : Type*} [CommRing R] (lam : Fin d → R)
    (H : Fin d → MvPolynomial (Fin d) R) (j : Fin d) (m : Fin d →₀ ℕ) (c : R)
    (hHj : H j = MvPolynomial.monomial m c) :
    homologicalAd lam H j =
      ((∑ i : Fin d, (m i : R) * lam i) - lam j) • MvPolynomial.monomial m c := by
  rw [homologicalAd_apply, hHj]
  have hterm : ∀ i : Fin d, MvPolynomial.C (lam i) * MvPolynomial.X i *
      MvPolynomial.pderiv i (MvPolynomial.monomial m c) =
      ((m i : R) * lam i) • MvPolynomial.monomial m c := fun i ↦ by
    rw [mul_assoc, MvPolynomial.X_mul_pderiv_monomial, ← MvPolynomial.smul_eq_C_mul,
      ← Nat.cast_smul_eq_nsmul R, smul_smul, mul_comm]
  simp_rw [hterm]
  rw [← Finset.sum_smul, ← MvPolynomial.smul_eq_C_mul, ← sub_smul]

/-- Monomial coefficient formula for `PaperLib.Dynamics.homologicalAd`. -/
theorem coeff_homologicalAd {d : ℕ} {R : Type*} [CommRing R] (lam : Fin d → R)
    (H : Fin d → MvPolynomial (Fin d) R) (j : Fin d) (m : Fin d →₀ ℕ) :
    (homologicalAd lam H j).coeff m =
      ((∑ i : Fin d, (m i : R) * lam i) - lam j) * (H j).coeff m := by
  let p := H j
  have had : homologicalAd lam H j = ∑ s ∈ p.support,
      ((∑ i : Fin d, (s i : R) * lam i) - lam j) • MvPolynomial.monomial s (p.coeff s) := by
    rw [homologicalAd_apply]
    change (∑ i : Fin d, MvPolynomial.C (lam i) * MvPolynomial.X i * MvPolynomial.pderiv i p) -
      MvPolynomial.C (lam j) * p = _
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff p]
    simp_rw [map_sum, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by
      simpa [homologicalAd_apply] using
        homologicalAd_monomial lam (fun _ ↦ MvPolynomial.monomial s (p.coeff s)) j s (p.coeff s) rfl
  rw [had, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]

/-- Additivity of `homologicalAd` in the polynomial vector field. -/
theorem homologicalAd_add {d : ℕ} {R : Type*} [CommRing R] (lam : Fin d → R)
    (H₁ H₂ : Fin d → MvPolynomial (Fin d) R) :
    homologicalAd lam (H₁ + H₂) = homologicalAd lam H₁ + homologicalAd lam H₂ := by
  ext j m
  simp only [coeff_homologicalAd, Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  ring

/-- Scalar linearity of `homologicalAd` in the polynomial vector field. -/
theorem homologicalAd_smul {d : ℕ} {R : Type*} [CommRing R] (lam : Fin d → R) (c : R)
    (H : Fin d → MvPolynomial (Fin d) R) :
    homologicalAd lam (c • H) = c • homologicalAd lam H := by
  ext j m
  simp only [coeff_homologicalAd, Pi.smul_apply, MvPolynomial.coeff_smul, smul_eq_mul]
  ring

/-- `homologicalAd` preserves homogeneity in every degree `deg`. -/
theorem isHomogeneous_homologicalAd {d : ℕ} {R : Type*} [CommRing R] (lam : Fin d → R)
    {H : Fin d → MvPolynomial (Fin d) R} {deg : ℕ} (j : Fin d)
    (hH : (H j).IsHomogeneous deg) :
    (homologicalAd lam H j).IsHomogeneous deg := fun m hm ↦ by
  rw [coeff_homologicalAd] at hm
  exact hH (right_ne_zero_of_mul hm)

/-- **Nonresonant Homological Inverse Operator.** Inverts `homologicalAd lam` on all nonresonant
monomials of `G` and drops resonant monomials (`0 / 0 = 0` in `K`). -/
@[expose] noncomputable def homologicalQuotient {d : ℕ} {K : Type*} [Field K] (lam : Fin d → K)
    (G : Fin d → MvPolynomial (Fin d) K) (j : Fin d) : MvPolynomial (Fin d) K :=
  ∑ m ∈ (G j).support,
    MvPolynomial.monomial m ((G j).coeff m / ((∑ i : Fin d, (m i : K) * lam i) - lam j))

/-- Unfolded definition of `PaperLib.Dynamics.homologicalQuotient`. -/
theorem homologicalQuotient_def {d : ℕ} {K : Type*} [Field K] (lam : Fin d → K)
    (G : Fin d → MvPolynomial (Fin d) K) :
    homologicalQuotient lam G = fun j ↦ ∑ m ∈ (G j).support,
      MvPolynomial.monomial m ((G j).coeff m / ((∑ i : Fin d, (m i : K) * lam i) - lam j)) :=
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.homologicalQuotient`. -/
@[grind =]
theorem homologicalQuotient_apply {d : ℕ} {K : Type*} [Field K] (lam : Fin d → K)
    (G : Fin d → MvPolynomial (Fin d) K) (j : Fin d) :
    homologicalQuotient lam G j = ∑ m ∈ (G j).support,
      MvPolynomial.monomial m ((G j).coeff m / ((∑ i : Fin d, (m i : K) * lam i) - lam j)) :=
  rfl

/-- Vanishing of `homologicalQuotient` on the zero polynomial vector field. -/
@[simp]
theorem homologicalQuotient_zero {d : ℕ} {K : Type*} [Field K] (lam : Fin d → K) :
    homologicalQuotient lam (0 : Fin d → MvPolynomial (Fin d) K) = 0 := by
  ext j
  simp [homologicalQuotient_apply]

/-- Monomial coefficient formula for `PaperLib.Dynamics.homologicalQuotient`. -/
theorem coeff_homologicalQuotient {d : ℕ} {K : Type*} [Field K] (lam : Fin d → K)
    (G : Fin d → MvPolynomial (Fin d) K) (j : Fin d) (m : Fin d →₀ ℕ) :
    (homologicalQuotient lam G j).coeff m =
      (G j).coeff m / ((∑ i : Fin d, (m i : K) * lam i) - lam j) := by
  rw [homologicalQuotient_apply, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm, zero_div]

/-- `homologicalQuotient` preserves homogeneity in every degree `deg`. -/
theorem isHomogeneous_homologicalQuotient {d : ℕ} {K : Type*} [Field K] (lam : Fin d → K)
    {G : Fin d → MvPolynomial (Fin d) K} {deg : ℕ} (j : Fin d) (hG : (G j).IsHomogeneous deg) :
    (homologicalQuotient lam G j).IsHomogeneous deg := by
  rw [homologicalQuotient_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ MvPolynomial.isHomogeneous_monomial _ ?_
  by_contra hne
  exact absurd (MvPolynomial.mem_support_iff.mp hm) (not_not.mpr (hG.coeff_eq_zero hne))

/-- **Poincaré--Dulac Resonant Decomposition.** Every polynomial vector field `G` splits as
$G = \mathrm{ad}_\Lambda H + R$ with $H = \mathrm{homologicalQuotient}\,\lambda\,G$ and
$\mathrm{ad}_\Lambda R = 0$, preserving homogeneity in every degree `deg`. -/
theorem poincareDulac_resonant_decomposition {d : ℕ} {K : Type*} [Field K] (lam : Fin d → K)
    (G : Fin d → MvPolynomial (Fin d) K) :
    ∃ R : Fin d → MvPolynomial (Fin d) K,
      G = homologicalAd lam (homologicalQuotient lam G) + R ∧
      homologicalAd lam R = 0 ∧
      (∀ j m, (R j).coeff m ≠ 0 → ∑ i : Fin d, (m i : K) * lam i = lam j) ∧
      (∀ j deg, (G j).IsHomogeneous deg →
        (homologicalQuotient lam G j).IsHomogeneous deg ∧ (R j).IsHomogeneous deg) := by
  classical
  let R : Fin d → MvPolynomial (Fin d) K := fun j ↦
    ∑ m ∈ (G j).support with ∑ i : Fin d, (m i : K) * lam i = lam j,
      MvPolynomial.monomial m ((G j).coeff m)
  have hRc : ∀ j m, (R j).coeff m =
      if ∑ i : Fin d, (m i : K) * lam i = lam j then (G j).coeff m else 0 := fun j m ↦ by
    dsimp [R]
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter]
    by_cases hres : ∑ i : Fin d, (m i : K) * lam i = lam j
    · by_cases hm : m ∈ (G j).support
      · simp [hres, hm]
      · simp [hres, hm, MvPolynomial.notMem_support_iff.mp hm]
    · simp [hres]
  refine ⟨R, ?_, ?_, fun j m hne ↦ by rw [hRc] at hne; by_contra hneq; simp [hneq] at hne,
      fun j deg hG ↦ ⟨isHomogeneous_homologicalQuotient lam j hG,
        MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ MvPolynomial.isHomogeneous_monomial _
          (by by_contra hne; exact absurd (MvPolynomial.mem_support_iff.mp
            (Finset.mem_filter.mp hm).1) (not_not.mpr (hG.coeff_eq_zero hne)))⟩⟩
  · ext j m
    rw [Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_homologicalAd, coeff_homologicalQuotient, hRc]
    by_cases hr : ∑ i : Fin d, (m i : K) * lam i = lam j
    · simp [hr]
    · simp [hr, mul_div_cancel₀ _ (sub_ne_zero.mpr hr)]
  · ext j m
    rw [Pi.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      coeff_homologicalAd, hRc]
    split_ifs with hr <;> simp [hr]

/-- **Poincaré--Dulac Homological Normal-Form Elimination.** If `lam : Fin d → K` satisfies
degree-`deg` nonresonance `IsNonresonantDegree lam deg`, then for every degree-`deg` homogeneous
polynomial vector field `G`, the homological equation $\mathrm{ad}_\Lambda H = G$ has the unique
degree-`deg` homogeneous solution `H = homologicalQuotient lam G`. -/
theorem poincareDulac_normalForm {d : ℕ} {K : Type*} [Field K] {lam : Fin d → K} {deg : ℕ}
    (hnonres : IsNonresonantDegree lam deg) {G : Fin d → MvPolynomial (Fin d) K}
    (hG : ∀ j, (G j).IsHomogeneous deg) :
    (∀ j, (homologicalQuotient lam G j).IsHomogeneous deg) ∧
      homologicalAd lam (homologicalQuotient lam G) = G ∧
      (∀ H' : Fin d → MvPolynomial (Fin d) K,
        (∀ j, (H' j).IsHomogeneous deg) → homologicalAd lam H' = G →
          H' = homologicalQuotient lam G) := by
  obtain ⟨R, hdec, _, hRr, hhom⟩ := poincareDulac_resonant_decomposition lam G
  have hdeq : ∀ m : Fin d →₀ ℕ, m.degree = deg → ∑ i : Fin d, m i = deg := fun m hm ↦
    (Finsupp.sum_fintype m (fun _ k ↦ k) (fun _ ↦ rfl)).symm.trans hm
  have hR0 : R = 0 := by
    ext j m
    rw [Pi.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_contra hne
    exact hnonres j m (hdeq m (by_contra fun hd ↦ hne ((hhom j deg (hG j)).2.coeff_eq_zero hd)))
      (hRr j m hne)
  refine ⟨fun j ↦ isHomogeneous_homologicalQuotient lam j (hG j),
    by have hs := hdec.symm; rwa [hR0, add_zero] at hs, fun H' hH' homH' ↦ ?_⟩
  ext j m
  by_cases hd : m.degree = deg
  · have hc := congrArg (fun F ↦ (F j).coeff m) homH'
    rw [coeff_homologicalAd] at hc
    rw [coeff_homologicalQuotient, ← hc, mul_comm,
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr (hnonres j m (hdeq m hd)))]
  · rw [(hH' j).coeff_eq_zero hd, (isHomogeneous_homologicalQuotient lam j (hG j)).coeff_eq_zero hd]

/-- **Poincaré--Dulac Elimination from Full Nonresonant Spectrum.** Specialization of
`poincareDulac_normalForm` to `lam : Fin d → ℂ` satisfying `IsNonresonantSpectrum lam` for any
nonlinear degree `deg ≥ 2`. -/
theorem poincareDulac_normalForm_of_isNonresonantSpectrum {d : ℕ} {lam : Fin d → ℂ}
    (hnonres : IsNonresonantSpectrum lam) {deg : ℕ} (hdeg : 2 ≤ deg)
    {G : Fin d → MvPolynomial (Fin d) ℂ} (hG : ∀ j, (G j).IsHomogeneous deg) :
    (∀ j, (homologicalQuotient lam G j).IsHomogeneous deg) ∧
      homologicalAd lam (homologicalQuotient lam G) = G ∧
      (∀ H' : Fin d → MvPolynomial (Fin d) ℂ,
        (∀ j, (H' j).IsHomogeneous deg) → homologicalAd lam H' = G →
          H' = homologicalQuotient lam G) :=
  poincareDulac_normalForm (hnonres.isNonresonantDegree hdeg) hG

-- Concrete nonresonant (`(-2, -3)`) versus resonant (`(-1, -2)`) planar spectrum examples.
example :
    IsNonresonantSpectrum (![(-2 : ℂ), -3]) ∧
      ¬ IsNonresonantSpectrum (![(-1 : ℂ), -2]) ∧
      (let lamRes : Fin 2 → ℂ := ![(-1 : ℂ), -2]
       let Gres : Fin 2 → MvPolynomial (Fin 2) ℂ := fun j ↦
         if j = 1 then MvPolynomial.X 0 ^ 2 else 0
       (∀ j, (Gres j).IsHomogeneous 2) ∧
         homologicalAd lamRes Gres = 0 ∧
         ∀ H : Fin 2 → MvPolynomial (Fin 2) ℂ, homologicalAd lamRes H ≠ Gres) := by
  refine ⟨fun j m hm eq ↦ ?_, fun h ↦ ?_, ?_⟩
  · have hre := congrArg Complex.re eq
    simp only [Fin.sum_univ_two, Complex.add_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.neg_re] at hre
    have : (2 : ℝ) ≤ (m 0 : ℝ) + (m 1 : ℝ) := by
      exact_mod_cast (show 2 ≤ m 0 + m 1 by simpa [Fin.sum_univ_two] using hm)
    fin_cases j <;> norm_num at hre <;>
      linarith [Nat.cast_nonneg (α := ℝ) (m 0), Nat.cast_nonneg (α := ℝ) (m 1)]
  · have hres := h 1 ![2, 0] (by simp [Fin.sum_univ_two])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hres
    exact hres (by norm_num)
  · dsimp only
    let lamRes : Fin 2 → ℂ := ![(-1 : ℂ), -2]
    let Gres : Fin 2 → MvPolynomial (Fin 2) ℂ := fun j ↦
      if j = 1 then MvPolynomial.X 0 ^ 2 else 0
    refine ⟨fun j ↦ by fin_cases j <;> [exact MvPolynomial.isHomogeneous_zero _ _ _;
        exact MvPolynomial.isHomogeneous_X_pow 0 2], ?_, fun H hH ↦ ?_⟩
    · ext j m
      rw [Pi.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        coeff_homologicalAd]
      fin_cases j
      · simp
      · change (∑ i : Fin 2, (m i : ℂ) * lamRes i - lamRes 1) * (Gres 1).coeff m = 0
        rw [show Gres 1 = MvPolynomial.X 0 ^ 2 from rfl, MvPolynomial.coeff_X_pow]
        split_ifs with hms
        · subst hms
          simp [lamRes, Fin.sum_univ_two]
        · simp
    · have hc := congrArg (fun F : Fin 2 → MvPolynomial (Fin 2) ℂ ↦
        (F 1).coeff (Finsupp.single 0 2)) hH
      rw [coeff_homologicalAd] at hc
      simp [Fin.sum_univ_two, MvPolynomial.coeff_X_pow] at hc

end PoincareDulac

/-! ### 3. Andronov--Hopf Normal Form, Periodic Orbit Branching, and Floquet Stability -/

section HopfBifurcation

/-- **Andronov--Hopf Nonresonance and Cubic Resonant Structure.** For any frequency `ω₀ ≠ 0`:
1. The linear Hopf center `(x, y) ↦ (-ω₀ y, ω₀ x)` has eigenvalues `±iω₀` on the imaginary axis
   and is therefore non-hyperbolic (`¬ IsHyperbolicSingularity`).
2. `ω₀` satisfies the second Melnikov difference nonresonance `IsSecondMelnikovDiffNonresonant`.
3. The Hopf spectrum `(iω₀, -iω₀)` is nonresonant at every even degree `2k` (killing all
   even-order terms via `poincareDulac_normalForm`), while failing full nonresonance at cubic
   order `3` where the resonant monomials `X₀² X₁ e₀` and `X₀ X₁² e₁` span the obstruction. -/
theorem hopfNormalForm_nonresonance {ω₀ : ℝ} (hω : ω₀ ≠ 0) :
    let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-ω₀, 0) +
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (0, ω₀)
    let lam : Fin 2 → ℂ := ![Complex.I * ω₀, -(Complex.I * ω₀)]
    (Complex.I * ω₀ ∈ complexifiedSpectrum A.toLinearMap ∧
      -(Complex.I * ω₀) ∈ complexifiedSpectrum A.toLinearMap) ∧
      ¬ IsHyperbolicSingularity (fun z ↦ A z) 0 ∧
      (∀ {m : ℕ}, 0 < m → ∀ Ω₀ : ℝ,
        IsSecondMelnikovDiffNonresonant (fun _ : Fin 1 ↦ ω₀) (fun _ : Fin m ↦ Ω₀)) ∧
      (∀ deg : ℕ, Even deg → IsNonresonantDegree lam deg) ∧
      ¬ IsNonresonantSpectrum lam ∧
      (let m₀ : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
       let m₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
       let G : Fin 2 → MvPolynomial (Fin 2) ℂ := fun j ↦
         if j = 0 then MvPolynomial.monomial m₀ 1 else MvPolynomial.monomial m₁ 1
       (∀ j, (G j).IsHomogeneous 3) ∧
         homologicalAd lam G = 0 ∧
         ∀ H : Fin 2 → MvPolynomial (Fin 2) ℂ, homologicalAd lam H ≠ G) := by
  dsimp only
  -- Step 1: Compute `charpoly` of the Hopf center and verify `±iω₀` eigenvalues.
  let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-ω₀, 0) +
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (0, ω₀)
  let lam : Fin 2 → ℂ := ![Complex.I * ω₀, -(Complex.I * ω₀)]
  let b := Module.Basis.finTwoProd ℝ
  have hM : LinearMap.toMatrix b b A.toLinearMap = !![0, -ω₀; ω₀, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [b, LinearMap.toMatrix_apply, A, Module.Basis.finTwoProd_zero,
        Module.Basis.finTwoProd_one]
  have hchar : A.toLinearMap.charpoly = Polynomial.X ^ 2 + Polynomial.C (ω₀ ^ 2) := by
    rw [← LinearMap.charpoly_toMatrix A.toLinearMap b, hM, Matrix.charpoly_fin_two]
    simp [Matrix.trace, Matrix.det_fin_two]
    ring
  have hspec : ∀ z : ℂ, z ^ 2 + (ω₀ : ℂ) ^ 2 = 0 → z ∈ complexifiedSpectrum A.toLinearMap :=
    fun z hz ↦ by
      rw [mem_complexifiedSpectrum_iff_aeval_charpoly, hchar]
      simpa [Polynomial.aeval_def, Complex.coe_algebraMap] using hz
  have hsp := hspec (Complex.I * ω₀) (by ring_nf; simp [Complex.I_sq])
  have hsn := hspec (-(Complex.I * ω₀)) (by ring_nf; simp [Complex.I_sq])
  refine ⟨⟨hsp, hsn⟩, fun ⟨_, _, hh⟩ ↦ by
      rw [A.hasFDerivAt.fderiv] at hh
      exact hh (Complex.I * ω₀) hsp (by simp),
    fun hm Ω₀ ↦ (isSecondMelnikovDiffNonresonant_finOne_const_iff hm ω₀ Ω₀).mpr hω,
    fun deg hdeg j m hm eq ↦ ?_, fun h ↦ ?_, ?_⟩
  -- Step 2: Even-degree nonresonance by parity of `m 0 - m 1`.
  · rcases hdeg with ⟨k, rfl⟩
    have hsum : m 0 + m 1 = k + k := by simpa [Fin.sum_univ_two] using hm
    have him := congrArg Complex.im eq
    fin_cases j <;> simp [Fin.sum_univ_two] at him
    · have h01 : (m 0 : ℝ) - m 1 = 1 := mul_right_cancel₀ hω (by linarith)
      have : (m 0 : ℤ) - (m 1 : ℤ) = 1 := by exact_mod_cast h01
      omega
    · have h01 : (m 0 : ℝ) - m 1 = -1 := mul_right_cancel₀ hω (by linarith)
      have : (m 0 : ℤ) - (m 1 : ℤ) = -1 := by exact_mod_cast h01
      omega
  -- Step 3: Cubic resonance obstruction `(X₀² X₁, X₀ X₁²)` in `ker(ad_Λ) \ im(ad_Λ)`.
  · have hres := h 0 ![2, 1] (by simp [Fin.sum_univ_two])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hres
    exact hres (by push_cast; ring)
  · let m₀ : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
    let m₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
    let G : Fin 2 → MvPolynomial (Fin 2) ℂ := fun j ↦
      if j = 0 then MvPolynomial.monomial m₀ 1 else MvPolynomial.monomial m₁ 1
    have hm₀ : m₀.degree = 3 := by rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
    have hm₁ : m₁.degree = 3 := by rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
    refine ⟨fun j ↦ ?_, ?_, fun H hH ↦ ?_⟩
    · fin_cases j
      · exact MvPolynomial.isHomogeneous_monomial _ hm₀
      · exact MvPolynomial.isHomogeneous_monomial _ hm₁
    · ext j m
      rw [Pi.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_homologicalAd]
      fin_cases j
      · change (∑ i : Fin 2, (m i : ℂ) * lam i - lam 0) * (G 0).coeff m = 0
        rw [show G 0 = MvPolynomial.monomial m₀ 1 from rfl, MvPolynomial.coeff_monomial]
        split_ifs with hms
        · subst hms
          simp [m₀, lam, Fin.sum_univ_two]
          ring
        · simp
      · change (∑ i : Fin 2, (m i : ℂ) * lam i - lam 1) * (G 1).coeff m = 0
        rw [show G 1 = MvPolynomial.monomial m₁ 1 from by simp [G], MvPolynomial.coeff_monomial]
        split_ifs with hms
        · subst hms
          simp [m₁, lam, Fin.sum_univ_two]
          ring
        · simp
    · have hc := congrArg (fun F : Fin 2 → MvPolynomial (Fin 2) ℂ ↦ (F 0).coeff m₀) hH
      rw [coeff_homologicalAd, show (G 0).coeff m₀ = 1 by simp [G],
        show ∑ i : Fin 2, (m₀ i : ℂ) * lam i - lam 0 = 0 by
          simp [m₀, lam, Fin.sum_univ_two]
          ring, zero_mul] at hc
      exact zero_ne_one hc

/-- **Supercritical Hopf Limit-Cycle Radius.** For `μ > 0` and `a > 0`, the equilibrium radius
of the cubic Hopf normal form is $\sqrt{\mu / a}$. -/
@[expose] noncomputable def hopfSupercriticalRadius (μ a : ℝ) : ℝ := Real.sqrt (μ / a)

/-- Unfolded definition of `PaperLib.Dynamics.hopfSupercriticalRadius`. -/
theorem hopfSupercriticalRadius_def (μ a : ℝ) :
    hopfSupercriticalRadius μ a = Real.sqrt (μ / a) := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.hopfSupercriticalRadius`. -/
@[grind =]
theorem hopfSupercriticalRadius_apply (μ a : ℝ) :
    hopfSupercriticalRadius μ a = Real.sqrt (μ / a) := rfl

/-- `hopfSupercriticalRadius` is always nonnegative. -/
theorem hopfSupercriticalRadius_nonneg (μ a : ℝ) : 0 ≤ hopfSupercriticalRadius μ a :=
  Real.sqrt_nonneg _

/-- Positivity of `hopfSupercriticalRadius μ a` for `μ > 0` and `a > 0`. -/
theorem hopfSupercriticalRadius_pos {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a) :
    0 < hopfSupercriticalRadius μ a :=
  Real.sqrt_pos.mpr (div_pos hμ ha)

/-- Squared supercritical Hopf radius identity `(hopfSupercriticalRadius μ a) ^ 2 = μ / a` for
`0 ≤ μ` and `0 ≤ a`. -/
theorem hopfSupercriticalRadius_sq {μ a : ℝ} (hμ : 0 ≤ μ) (ha : 0 ≤ a) :
    hopfSupercriticalRadius μ a ^ 2 = μ / a :=
  Real.sq_sqrt (div_nonneg hμ ha)

/-- At `μ = 0`, `hopfSupercriticalRadius 0 a = 0`. -/
@[simp]
theorem hopfSupercriticalRadius_zero_left (a : ℝ) : hopfSupercriticalRadius 0 a = 0 := by
  simp [hopfSupercriticalRadius_apply]

/-- At `a = 0`, `hopfSupercriticalRadius μ 0 = 0` by totalization. -/
@[simp]
theorem hopfSupercriticalRadius_zero_right (μ : ℝ) : hopfSupercriticalRadius μ 0 = 0 := by
  simp [hopfSupercriticalRadius_apply]

/-- **Cubic Andronov--Hopf Normal Form Vector Field.** Planar vector field
$x' = \mu x - \omega_0 y - a (x^2 + y^2) x$, $y' = \omega_0 x + \mu y - a (x^2 + y^2) y$. -/
@[expose] def hopfNormalFormField (μ ω₀ a : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (μ * z.1 - ω₀ * z.2 - a * (z.1 ^ 2 + z.2 ^ 2) * z.1,
   ω₀ * z.1 + μ * z.2 - a * (z.1 ^ 2 + z.2 ^ 2) * z.2)

/-- Unfolded definition of `PaperLib.Dynamics.hopfNormalFormField`. -/
theorem hopfNormalFormField_def (μ ω₀ a : ℝ) :
    hopfNormalFormField μ ω₀ a = fun z : ℝ × ℝ ↦
      (μ * z.1 - ω₀ * z.2 - a * (z.1 ^ 2 + z.2 ^ 2) * z.1,
       ω₀ * z.1 + μ * z.2 - a * (z.1 ^ 2 + z.2 ^ 2) * z.2) := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.hopfNormalFormField`. -/
@[grind =]
theorem hopfNormalFormField_apply (μ ω₀ a : ℝ) (z : ℝ × ℝ) :
    hopfNormalFormField μ ω₀ a z =
      (μ * z.1 - ω₀ * z.2 - a * (z.1 ^ 2 + z.2 ^ 2) * z.1,
       ω₀ * z.1 + μ * z.2 - a * (z.1 ^ 2 + z.2 ^ 2) * z.2) := rfl

/-- The origin is an equilibrium of `hopfNormalFormField μ ω₀ a`. -/
@[simp]
theorem hopfNormalFormField_zero (μ ω₀ a : ℝ) :
    hopfNormalFormField μ ω₀ a (0 : ℝ × ℝ) = (0 : ℝ × ℝ) := by
  simp [hopfNormalFormField_apply]

/-- Smoothness (`ContDiff ℝ n`) of the cubic Hopf normal-form vector field. -/
@[fun_prop]
theorem contDiff_hopfNormalFormField (μ ω₀ a : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (hopfNormalFormField μ ω₀ a) := by
  unfold hopfNormalFormField
  fun_prop

/-- Differentiability of the cubic Hopf normal-form vector field. -/
@[fun_prop]
theorem differentiable_hopfNormalFormField (μ ω₀ a : ℝ) :
    Differentiable ℝ (hopfNormalFormField μ ω₀ a) :=
  (contDiff_hopfNormalFormField μ ω₀ a 1).differentiable one_ne_zero

/-- Continuity of the cubic Hopf normal-form vector field. -/
@[fun_prop]
theorem continuous_hopfNormalFormField (μ ω₀ a : ℝ) :
    Continuous (hopfNormalFormField μ ω₀ a) :=
  (differentiable_hopfNormalFormField μ ω₀ a).continuous

private lemma hopf_circle_hasDerivAt (r ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (r * Real.cos (ω * s), r * Real.sin (ω * s)))
      (-(ω * r * Real.sin (ω * t)), ω * r * Real.cos (ω * t)) t := by
  have hc := ((Real.hasDerivAt_cos (ω * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul ω)).const_mul r
  have hs := ((Real.hasDerivAt_sin (ω * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul ω)).const_mul r
  exact (HasDerivAt.prodMk hc hs).congr_deriv (by ext <;> dsimp <;> ring)

private lemma hopf_circle_least_period {r ω T' : ℝ} (hr : 0 < r) (hω : ω ≠ 0) (hT' : 0 < T')
    (hper : (r * Real.cos (ω * T'), r * Real.sin (ω * T')) = (r, 0)) :
    2 * Real.pi / |ω| ≤ T' := by
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (ω * T')).mp
    (mul_left_cancel₀ hr.ne' (by simpa using congrArg Prod.fst hper))
  have hk0 : k ≠ 0 := fun h0 ↦ by
    subst h0
    simp only [Int.cast_zero, zero_mul] at hk
    exact (mul_ne_zero hω hT'.ne') hk.symm
  have hka : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hmul : 2 * Real.pi ≤ |ω| * T' := by
    calc 2 * Real.pi ≤ |(k : ℝ)| * (2 * Real.pi) := le_mul_of_one_le_left h2pi.le hka
      _ = |(k : ℝ) * (2 * Real.pi)| := by rw [abs_mul, abs_of_pos h2pi]
      _ = |ω| * T' := by rw [hk, abs_mul, abs_of_pos hT']
  exact (div_le_iff₀ (abs_pos.mpr hω)).mpr (by linarith)

/-- **General Radial-Angular Hopf Bifurcation Periodic Orbit.** Any planar system in
radial-angular normal form $x' = f(r^2)x - g(r^2)y$, $y' = g(r^2)x + f(r^2)y$ with a positive
root $f(r_*^2)=0$ and nonvanishing angular speed $\omega = g(r_*^2) \neq 0$ has an invariant
circle solution $\gamma(t) = (r_*\cos(\omega t), r_*\sin(\omega t))$ of minimal period
$2\pi/|\omega|$, transverse to $\{y = 0\}$ at $(r_*, 0)$, realizing a primitive
`Flow.ClosedOrbit` of the rotation flow. -/
theorem hopfBifurcation_periodicOrbit (f g : ℝ → ℝ) {rStar : ℝ} (hr : 0 < rStar)
    (hf : f (rStar ^ 2) = 0) (hω : g (rStar ^ 2) ≠ 0) :
    let V : ℝ × ℝ → ℝ × ℝ := fun z ↦
      (f (z.1 ^ 2 + z.2 ^ 2) * z.1 - g (z.1 ^ 2 + z.2 ^ 2) * z.2,
       g (z.1 ^ 2 + z.2 ^ 2) * z.1 + f (z.1 ^ 2 + z.2 ^ 2) * z.2)
    let ω := g (rStar ^ 2)
    let T := 2 * Real.pi / |ω|
    let γ : ℝ → ℝ × ℝ := fun t ↦ (rStar * Real.cos (ω * t), rStar * Real.sin (ω * t))
    0 < T ∧ (∀ t : ℝ, HasDerivAt γ (V (γ t)) t) ∧
      (∀ t : ℝ, (γ t).1 ^ 2 + (γ t).2 ^ 2 = rStar ^ 2) ∧
      Function.Periodic γ T ∧
      (∀ T' : ℝ, 0 < T' → Function.Periodic γ T' → T ≤ T') ∧
      (0 < ω → IsPosTransverseTo (LinearMap.snd ℝ ℝ ℝ) 0 V (rStar, 0)) ∧
      (ω < 0 → IsNegTransverseTo (LinearMap.snd ℝ ℝ ℝ) 0 V (rStar, 0)) ∧
      (∃ (ϕ : Flow ℝ (ℝ × ℝ)) (c : Flow.ClosedOrbit ϕ),
        (∀ t, ϕ t (rStar, 0) = γ t) ∧ c.IsPrimitive ∧ c.period = T ∧ c.minimalPeriod = T) := by
  dsimp only
  set ω := g (rStar ^ 2)
  set T := 2 * Real.pi / |ω|
  let γ : ℝ → ℝ × ℝ := fun t ↦ (rStar * Real.cos (ω * t), rStar * Real.sin (ω * t))
  have hTp : 0 < T := div_pos (by positivity) (abs_pos.mpr hω)
  have hnorm : ∀ t : ℝ, (γ t).1 ^ 2 + (γ t).2 ^ 2 = rStar ^ 2 := fun t ↦ by
    dsimp [γ]
    nlinarith [Real.cos_sq_add_sin_sq (ω * t)]
  have hderiv : ∀ t : ℝ, HasDerivAt γ
      (f ((γ t).1 ^ 2 + (γ t).2 ^ 2) * (γ t).1 - g ((γ t).1 ^ 2 + (γ t).2 ^ 2) * (γ t).2,
       g ((γ t).1 ^ 2 + (γ t).2 ^ 2) * (γ t).1 + f ((γ t).1 ^ 2 + (γ t).2 ^ 2) * (γ t).2) t :=
    fun t ↦ (hopf_circle_hasDerivAt rStar ω t).congr_deriv (by
      rw [hnorm t, hf]
      ext <;> dsimp [γ] <;> ring)
  have hωT : ω * T = if 0 ≤ ω then 2 * Real.pi else -(2 * Real.pi) := by
    dsimp [T]
    split_ifs with h
    · rw [abs_of_nonneg h]
      field_simp [hω]
    · rw [abs_of_neg (not_le.mp h)]
      field_simp [hω]
  have hper : Function.Periodic γ T := fun t ↦ by
    dsimp [γ]
    rw [show ω * (t + T) = ω * t + ω * T by ring, hωT]
    split_ifs
    · simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
    · rw [show ω * t + -(2 * Real.pi) = ω * t - 2 * Real.pi by ring,
        Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  let ϕ : Flow ℝ (ℝ × ℝ) :=
    { toFun := fun t z ↦
        (z.1 * Real.cos (ω * t) - z.2 * Real.sin (ω * t),
         z.1 * Real.sin (ω * t) + z.2 * Real.cos (ω * t))
      cont' := by
        have hc := Real.continuous_cos.comp
          ((continuous_const (y := ω)).mul (continuous_fst (X := ℝ) (Y := ℝ × ℝ)))
        have hs := Real.continuous_sin.comp
          ((continuous_const (y := ω)).mul (continuous_fst (X := ℝ) (Y := ℝ × ℝ)))
        exact ((continuous_snd.fst.mul hc).sub (continuous_snd.snd.mul hs)).prodMk
          ((continuous_snd.fst.mul hs).add (continuous_snd.snd.mul hc))
      map_add' := fun _ _ _ ↦ by ext <;> simp only [mul_add, Real.cos_add, Real.sin_add] <;> ring
      map_zero' := fun _ ↦ by ext <;> simp }
  have hϕγ : ∀ t, ϕ t (rStar, 0) = γ t := fun t ↦ by ext <;> simp [ϕ, γ]
  let traj : Flow.PeriodicTrajectory ϕ :=
    { point := (rStar, 0), period := T, period_pos := hTp,
      apply_period := by rw [hϕγ]; simpa [γ] using hper 0,
      exists_apply_ne := ⟨T / 2, fun h0 ↦ by
        rw [hϕγ] at h0
        linarith [hopf_circle_least_period hr hω (half_pos hTp) h0]⟩ }
  let orb : Flow.ClosedOrbit ϕ := Flow.ClosedOrbit.mk traj
  have hmin : orb.minimalPeriod = T := le_antisymm
    (orb.minimalPeriod_le_period.trans_eq (Flow.ClosedOrbit.period_mk traj))
    (by rw [Flow.ClosedOrbit.minimalPeriod_mk]
        have hp := ϕ.apply_minimalPeriod (rStar, 0)
        rw [hϕγ] at hp
        exact hopf_circle_least_period hr hω traj.minimalPeriod_pos hp)
  refine ⟨hTp, hderiv, hnorm, hper,
    fun T' hT' hp' ↦ hopf_circle_least_period hr hω hT' (by simpa [γ] using hp' 0),
    fun hpos ↦ isPosTransverseTo_iff.mpr
      ⟨rfl, by simpa [LinearMap.snd_apply] using mul_pos hpos hr⟩,
    fun hneg ↦ isNegTransverseTo_iff.mpr
      ⟨rfl, by simpa [LinearMap.snd_apply] using mul_neg_of_neg_of_pos hneg hr⟩,
    ⟨ϕ, orb, hϕγ,
      Flow.ClosedOrbit.isPrimitive_iff.mpr (by rw [Flow.ClosedOrbit.period_mk, hmin]),
      Flow.ClosedOrbit.period_mk traj, hmin⟩⟩

private lemma hopf_radiusSq_hasDerivAt {μ ω₀ a : ℝ} {z : ℝ → ℝ × ℝ}
    (hz : ∀ t : ℝ, HasDerivAt z (hopfNormalFormField μ ω₀ a (z t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ (z s).1 ^ 2 + (z s).2 ^ 2)
      (2 * ((z t).1 ^ 2 + (z t).2 ^ 2) * (μ - a * ((z t).1 ^ 2 + (z t).2 ^ 2))) t := by
  have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hz t)
  have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hz t)
  refine ((h1.pow 2).add (h2.pow 2)).congr_deriv ?_
  dsimp [hopfNormalFormField]
  ring

private lemma prod_eq_zero_of_sq_add_sq {z : ℝ × ℝ} (h : z.1 ^ 2 + z.2 ^ 2 = 0) : z = (0, 0) :=
  Prod.ext (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg z.2]) (sq_nonneg _)))
    (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg z.1]) (sq_nonneg _)))

private lemma hopf_bernoulli_radiusSq {μ ω₀ a : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (z : ℝ → ℝ × ℝ) (hz : ∀ t : ℝ, HasDerivAt z (hopfNormalFormField μ ω₀ a (z t)) t) :
    let R : ℝ → ℝ := fun t ↦ (z t).1 ^ 2 + (z t).2 ^ 2
    (∀ t ≥ 0, R t = μ * R 0 * Real.exp (2 * μ * t) /
      (μ + a * R 0 * (Real.exp (2 * μ * t) - 1))) ∧
    (z 0 ≠ 0 →
      (∀ t ≥ 0, |R t - μ / a| ≤
        (μ * |μ - a * R 0| / (a * min μ (a * R 0))) * Real.exp (-2 * μ * t)) ∧
      Tendsto R atTop (𝓝 (μ / a))) ∧
    (∀ P : ℝ, 0 < P → Function.Periodic z P → z 0 ≠ 0 → ∀ t : ℝ, R t = μ / a) := by
  let R : ℝ → ℝ := fun t ↦ (z t).1 ^ 2 + (z t).2 ^ 2
  let R0 := R 0
  have hR0n : 0 ≤ R0 := by dsimp [R0, R]; positivity
  let D : ℝ → ℝ := fun t ↦ μ + a * R0 * (Real.exp (2 * μ * t) - 1)
  let Rex : ℝ → ℝ := fun t ↦ μ * R0 * Real.exp (2 * μ * t) / D t
  have hDp : ∀ t ≥ 0, 0 < D t := fun t ht ↦ by
    have h1 : 1 ≤ Real.exp (2 * μ * t) := Real.one_le_exp (mul_nonneg (by linarith) ht)
    have h2 := mul_nonneg (mul_nonneg ha.le hR0n) (sub_nonneg.mpr h1)
    dsimp [D]
    linarith
  -- Step 1: Verify the explicit Bernoulli curve satisfies `R' = 2μR - 2aR²`.
  have hRd : ∀ t ≥ 0, HasDerivAt Rex (2 * μ * Rex t - 2 * a * Rex t ^ 2) t := fun t ht ↦ by
    have he := (Real.hasDerivAt_exp (2 * μ * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul (2 * μ))
    have hN : HasDerivAt (fun s ↦ μ * R0 * Real.exp (2 * μ * s))
        (2 * μ * (μ * R0 * Real.exp (2 * μ * t))) t :=
      (he.const_mul (μ * R0)).congr_deriv (by ring)
    have hD : HasDerivAt D (2 * a * (μ * R0 * Real.exp (2 * μ * t))) t :=
      (((he.sub_const 1).const_mul (a * R0)).const_add μ).congr_deriv (by ring)
    refine (hN.div hD (hDp t ht).ne').congr_deriv ?_
    have hDt := (hDp t ht).ne'
    dsimp [Rex]
    field_simp [hDt]
  -- Step 2: Conclude `R t = Rex t` for `t ≥ 0` by Grönwall uniqueness.
  have hReq : ∀ t ≥ 0, R t = Rex t := fun t ht ↦ by
    have hRz : ∀ s, HasDerivAt R (2 * μ * R s - 2 * a * R s ^ 2) s := fun s ↦
      (hopf_radiusSq_hasDerivAt hz s).congr_deriv (by dsimp [R]; ring)
    have hRc : Continuous R := continuous_iff_continuousAt.mpr fun s ↦ (hRz s).continuousAt
    have hDc : Continuous D := continuous_const.add (continuous_const.mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const))
    have hRxc : ContinuousOn Rex (Icc 0 t) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn.div hDc.continuousOn
        fun s hs ↦ (hDp s hs.1).ne'
    obtain ⟨M, _, hMm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr ht⟩
      ((continuousOn_const.sub (continuousOn_const.mul (hRc.continuousOn.add hRxc))).abs :
        ContinuousOn (fun s ↦ |2 * μ - 2 * a * (R s + Rex s)|) (Icc 0 t))
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (f' := fun s ↦ (2 * μ - 2 * a * (R s + Rex s)) * (R s - Rex s))
      (hRc.continuousOn.sub hRxc)
      (fun s hs ↦ ((hRz s).sub (hRd s hs.1)).hasDerivWithinAt.congr_deriv (by ring))
      (by simp [Rex, D, R0, hμ.ne'] : ‖R 0 - Rex 0‖ ≤ 0)
      (fun s hs ↦ by
        change |(2 * μ - 2 * a * (R s + Rex s)) * (R s - Rex s)| ≤
          max |2 * μ - 2 * a * (R M + Rex M)| 0 * |R s - Rex s| + 0
        rw [abs_mul, add_zero]
        exact mul_le_mul_of_nonneg_right
          ((hMm (Ico_subset_Icc_self hs)).trans (le_max_left _ 0)) (abs_nonneg _))
      t (right_mem_Icc.mpr ht)
    rw [gronwallBound_ε0_δ0, norm_le_zero_iff] at hgr
    exact sub_eq_zero.mp hgr
  -- Step 3: Deduce exponential convergence to `μ / a` and periodic radius rigidity.
  have hexp_bd : z 0 ≠ 0 → (∀ t ≥ 0, |R t - μ / a| ≤
        (μ * |μ - a * R0| / (a * min μ (a * R0))) * Real.exp (-2 * μ * t)) ∧
      Tendsto R atTop (𝓝 (μ / a)) := fun hz0 ↦ by
    have hR0p : 0 < R0 := lt_of_le_of_ne hR0n fun h0 ↦ hz0 (prod_eq_zero_of_sq_add_sq h0.symm)
    have hmp : 0 < min μ (a * R0) := lt_min hμ (mul_pos ha hR0p)
    have hDlb : ∀ t ≥ 0, min μ (a * R0) * Real.exp (2 * μ * t) ≤ D t := fun t ht ↦ by
      have h1 : 0 ≤ Real.exp (2 * μ * t) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (by linarith) ht))
      dsimp [D]
      nlinarith [min_le_left μ (a * R0), min_le_right μ (a * R0)]
    have hbd : ∀ t ≥ 0, |R t - μ / a| ≤
        (μ * |μ - a * R0| / (a * min μ (a * R0))) * Real.exp (-2 * μ * t) := fun t ht ↦ by
      rw [hReq t ht]
      have hDt := (hDp t ht).ne'
      have hdiff : Rex t - μ / a = -(μ * (μ - a * R0)) / (a * D t) := by
        dsimp [Rex]
        rw [div_sub_div _ _ hDt ha.ne',
          div_eq_div_iff (mul_ne_zero hDt ha.ne') (mul_ne_zero ha.ne' hDt)]
        dsimp [D]
        ring
      rw [hdiff, abs_div, abs_neg, abs_mul, abs_of_pos hμ, abs_mul, abs_of_pos ha,
        abs_of_pos (hDp t ht)]
      refine (div_le_div_of_nonneg_left (mul_nonneg hμ.le (abs_nonneg _))
        (mul_pos ha (mul_pos hmp (Real.exp_pos _)))
        (mul_le_mul_of_nonneg_left (hDlb t ht) ha.le)).trans_eq ?_
      rw [show -2 * μ * t = -(2 * μ * t) by ring, Real.exp_neg, ← div_eq_mul_inv, div_div]
      ring
    refine ⟨hbd, ?_⟩
    let C := μ * |μ - a * R0| / (a * min μ (a * R0))
    have ht0 : Tendsto (fun t ↦ C * Real.exp (-2 * μ * t)) atTop (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * μ < 0)))
    rw [mul_zero] at ht0
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨0, fun t ht ↦ by simpa [Real.norm_eq_abs] using hbd t ht⟩)
  refine ⟨hReq, hexp_bd, fun P hP hpZ hz0 t ↦ ?_⟩
  have hRp : Function.Periodic R P := fun s ↦ by dsimp [R]; rw [hpZ s]
  have hR0eq : R 0 = μ / a := tendsto_nhds_unique (show Tendsto (fun n : ℕ ↦ R ((n : ℝ) * P))
      atTop (𝓝 (R 0)) by
    rw [show (fun n : ℕ ↦ R ((n : ℝ) * P)) = fun _ ↦ R 0 from
      funext fun n ↦ by simpa using hRp.nat_mul n 0]
    exact tendsto_const_nhds)
    ((hexp_bd hz0).2.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hP))
  obtain ⟨n, hn⟩ := exists_nat_ge (-t / P)
  change R t = μ / a
  rw [show R t = R (t + (n : ℝ) * P) by simpa using (hRp.nat_mul n t).symm,
    hReq (t + (n : ℝ) * P) (by linarith [(div_le_iff₀ hP).mp hn])]
  have hR0' : R0 = μ / a := hR0eq
  dsimp [Rex, D]
  rw [hR0']
  have hDne : μ + a * (μ / a) * (Real.exp (2 * μ * (t + (n : ℝ) * P)) - 1) ≠ 0 := by
    rw [show μ + a * (μ / a) * (Real.exp (2 * μ * (t + (n : ℝ) * P)) - 1) =
      μ * Real.exp (2 * μ * (t + (n : ℝ) * P)) by field_simp [ha.ne']; ring]
    exact (mul_pos hμ (Real.exp_pos _)).ne'
  field_simp [ha.ne', hDne]
  ring

private lemma hopf_monodromyOp_eq (μ T : ℝ) :
    let Ahopf : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![-2 * μ, 0]
    TauCeti.monodromyOp Ahopf T 0 = Matrix.diagonal ![Real.exp (-2 * μ * T), 1] := by
  dsimp only
  let A0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-2 * μ, 0]
  let Ahopf : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ A0
  have he0 : ∀ t, HasDerivAt (fun s : ℝ ↦ ![Real.exp (-2 * μ * s), (0 : ℝ)])
      (Ahopf t *ᵥ ![Real.exp (-2 * μ * t), (0 : ℝ)]) t := fun t ↦ by
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * μ * s))
        (Real.exp (-2 * μ * t) * (-2 * μ)) t :=
      ((Real.hasDerivAt_exp (-2 * μ * t)).comp t
        ((hasDerivAt_id t).const_mul (-2 * μ))).congr_deriv (by ring)
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact he.congr_deriv (by simp [Ahopf, A0, Matrix.mulVec_diagonal]; ring)
    · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [Ahopf, A0, Matrix.mulVec_diagonal])
  have he1 : ∀ t, HasDerivAt (fun _ : ℝ ↦ ![(0 : ℝ), 1]) (Ahopf t *ᵥ ![(0 : ℝ), 1]) t :=
    fun t ↦ (hasDerivAt_const t ![(0 : ℝ), 1]).congr_deriv
      (by ext i; fin_cases i <;> simp [Ahopf, A0, Matrix.mulVec_diagonal])
  have hc0 := TauCeti.eq_dysonSeriesLeft_mulVec continuous_const he0 T
  have hc1 := TauCeti.eq_dysonSeriesLeft_mulVec continuous_const he1 T
  rw [TauCeti.monodromyOp_zero_right]
  have h00 := congrFun hc0 0
  have h01 := congrFun hc0 1
  have h10 := congrFun hc1 0
  have h11 := congrFun hc1 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, Real.exp_zero, mul_one,
    add_zero, zero_add] at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp only [Matrix.diagonal_apply]
  · split_ifs with h
    · exact h00.symm
    · exact absurd rfl h
  · split_ifs with h
    · exact absurd h (by decide)
    · exact h10.symm
  · split_ifs with h
    · exact absurd h (by decide)
    · exact h01.symm
  · split_ifs with h
    · exact h11.symm
    · exact absurd rfl h

/-- **Supercritical Hopf Orbital Stability, Bernoulli Radial Law, and Floquet Monodromy.**
For `μ > 0`, `a > 0`, `ω₀ ≠ 0`:
1. The circular orbit of radius $r_* = \sqrt{\mu/a}$ and minimal period $T = 2\pi/|\omega_0|$
   solves `hopfNormalFormField μ ω₀ a`.
2. Every global solution satisfies the exact Bernoulli law
   $R(t) = \frac{\mu R(0) e^{2\mu t}}{\mu + a R(0)(e^{2\mu t}-1)}$ for $t \ge 0$ via Gronwall
   uniqueness, giving $|R(t) - \mu/a| \le C e^{-2\mu t} \to 0$ for $z(0) \neq 0$ and radius
   uniqueness $R(t) = \mu/a$ for nontrivial periodic orbits.
3. The variational monodromy `TauCeti.monodromyOp` of $\mathrm{diag}(-2\mu, 0)$ over period $T$
   has radial Floquet multiplier $e^{-2\mu T} \in (0, 1)$ and trivial phase multiplier $1$. -/
theorem hopfCubic_orbitalStability_floquet {μ ω₀ a : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (hω : ω₀ ≠ 0) :
    let rStar := hopfSupercriticalRadius μ a
    let T := 2 * Real.pi / |ω₀|
    let γ : ℝ → ℝ × ℝ := fun t ↦ (rStar * Real.cos (ω₀ * t), rStar * Real.sin (ω₀ * t))
    0 < rStar ∧ rStar ^ 2 = μ / a ∧ 0 < T ∧
      (∀ t : ℝ, HasDerivAt γ (hopfNormalFormField μ ω₀ a (γ t)) t) ∧
      Function.Periodic γ T ∧
      (∀ T' : ℝ, 0 < T' → Function.Periodic γ T' → T ≤ T') ∧
      (∀ z : ℝ → ℝ × ℝ, (∀ t : ℝ, HasDerivAt z (hopfNormalFormField μ ω₀ a (z t)) t) →
        let R : ℝ → ℝ := fun t ↦ (z t).1 ^ 2 + (z t).2 ^ 2
        (∀ t ≥ 0, R t = μ * R 0 * Real.exp (2 * μ * t) /
          (μ + a * R 0 * (Real.exp (2 * μ * t) - 1))) ∧
        (z 0 ≠ 0 →
          (∀ t ≥ 0, |R t - μ / a| ≤
            (μ * |μ - a * R 0| / (a * min μ (a * R 0))) * Real.exp (-2 * μ * t)) ∧
          Tendsto R atTop (𝓝 (μ / a))) ∧
        (∀ P : ℝ, 0 < P → Function.Periodic z P → z 0 ≠ 0 → ∀ t : ℝ, R t = μ / a)) ∧
      (let Ahopf : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![-2 * μ, 0]
       TauCeti.monodromyOp Ahopf T 0 = Matrix.diagonal ![Real.exp (-2 * μ * T), 1] ∧
       0 < Real.exp (-2 * μ * T) ∧ Real.exp (-2 * μ * T) < 1 ∧
       ∀ v : ℝ → Fin 2 → ℝ, (∀ t : ℝ, HasDerivAt v (Ahopf t *ᵥ v t) t) →
         v T = TauCeti.monodromyOp Ahopf T 0 *ᵥ v 0 ∧
         v T 0 = Real.exp (-2 * μ * T) * v 0 0 ∧ v T 1 = v 0 1) := by
  dsimp only
  set rStar := hopfSupercriticalRadius μ a
  set T := 2 * Real.pi / |ω₀|
  have hrp : 0 < rStar := hopfSupercriticalRadius_pos hμ ha
  have hrsq : rStar ^ 2 = μ / a := hopfSupercriticalRadius_sq hμ.le ha.le
  have hf : μ - a * rStar ^ 2 = 0 := by rw [hrsq]; field_simp [ha.ne']; ring
  obtain ⟨hTp, hderiv, _, hper, hleast, _⟩ :=
    hopfBifurcation_periodicOrbit (fun r ↦ μ - a * r) (fun _ ↦ ω₀) hrp hf hω
  refine ⟨hrp, hrsq, hTp, fun t ↦ (hderiv t).congr_deriv (by
    dsimp [hopfNormalFormField]
    ext <;> dsimp <;> ring), hper, hleast,
    fun z hz ↦ hopf_bernoulli_radiusSq hμ ha z hz, ?_⟩
  let Ahopf : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![-2 * μ, 0]
  have hmon : TauCeti.monodromyOp Ahopf T 0 = Matrix.diagonal ![Real.exp (-2 * μ * T), 1] :=
    hopf_monodromyOp_eq μ T
  refine ⟨hmon, Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith), fun v hv ↦ ?_⟩
  have hsol : v T = TauCeti.monodromyOp Ahopf T 0 *ᵥ v 0 := by
    rw [TauCeti.monodromyOp_zero_right]
    exact TauCeti.eq_dysonSeriesLeft_mulVec continuous_const hv T
  have hsol' : v T = Matrix.diagonal ![Real.exp (-2 * μ * T), 1] *ᵥ v 0 := hmon ▸ hsol
  exact ⟨hsol, by simpa [Matrix.mulVec_diagonal, mul_assoc] using congrFun hsol' 0,
    by simpa [Matrix.mulVec_diagonal] using congrFun hsol' 1⟩

/-- **Non-Branching in Subcritical / Critical Hopf Regimes.** Whenever `μ ≤ 0` and `a > 0`, every
`P`-periodic solution (`P > 0`) of `hopfNormalFormField μ ω₀ a` starts at the origin `(0, 0)`. -/
theorem hopfNormalFormField_periodic_eq_zero_of_nonpos {μ ω₀ a P : ℝ}
    (hμ : μ ≤ 0) (ha : 0 < a) (hP : 0 < P) (z : ℝ → ℝ × ℝ)
    (hz : ∀ t, HasDerivAt z (hopfNormalFormField μ ω₀ a (z t)) t)
    (hp : Function.Periodic z P) : z 0 = (0, 0) := by
  let R : ℝ → ℝ := fun t ↦ (z t).1 ^ 2 + (z t).2 ^ 2
  have hRd : ∀ t, HasDerivAt R (2 * R t * (μ - a * R t)) t := hopf_radiusSq_hasDerivAt hz
  have hanti : Antitone R := antitone_of_deriv_nonpos (fun t ↦ (hRd t).differentiableAt)
    fun t ↦ by
      rw [(hRd t).deriv]
      have : 0 ≤ R t := by dsimp [R]; positivity
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith)
  have hReq : R P = R 0 := by dsimp [R]; rw [(by simpa using hp 0 : z P = z 0)]
  have hev : R =ᶠ[𝓝[≥] 0] fun _ ↦ R 0 := Filter.eventually_of_mem (Ico_mem_nhdsGE hP)
    fun t ht ↦ le_antisymm (hanti ht.1) (hReq ▸ hanti ht.2.le)
  have hd0 : 2 * R 0 * (μ - a * R 0) = 0 :=
    ((hRd 0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (((hasDerivWithinAt_const 0 (Ici 0) (R 0)).congr_of_eventuallyEq hev rfl).derivWithin
        (uniqueDiffWithinAt_Ici 0))
  have hR0n : 0 ≤ R 0 := by dsimp [R]; positivity
  exact prod_eq_zero_of_sq_add_sq <| (mul_eq_zero.mp hd0).elim (fun h ↦ by linarith)
    (fun h ↦ by nlinarith [sub_eq_zero.mp h, mul_nonneg ha.le hR0n])

/-- **Non-Branching in the Linear Hopf Regime.** Whenever `a = 0` and `μ ≠ 0`, every `P`-periodic
solution (`P > 0`) of `hopfNormalFormField μ ω₀ 0` starts at the origin `(0, 0)`. -/
theorem hopfNormalFormField_periodic_eq_zero_of_linear {ω₀ μ P : ℝ}
    (hμ : μ ≠ 0) (hP : 0 < P) (z : ℝ → ℝ × ℝ)
    (hz : ∀ t, HasDerivAt z (hopfNormalFormField μ ω₀ 0 (z t)) t)
    (hp : Function.Periodic z P) : z 0 = (0, 0) := by
  let R : ℝ → ℝ := fun t ↦ (z t).1 ^ 2 + (z t).2 ^ 2
  have hRd : ∀ t, HasDerivAt R (2 * μ * R t) t := fun t ↦
    (hopf_radiusSq_hasDerivAt hz t).congr_deriv (by ring)
  let Q : ℝ → ℝ := fun t ↦ R t * Real.exp ((-2 * μ) * t)
  have hQd : ∀ t, HasDerivAt Q 0 t := fun t ↦
    ((hRd t).mul ((Real.hasDerivAt_exp ((-2 * μ) * t)).comp t
      ((hasDerivAt_id t).const_mul (-2 * μ)))).congr_deriv
        (by dsimp only [Function.comp_apply]; ring)
  have hQP := is_const_of_deriv_eq_zero
    (fun t ↦ (hQd t).differentiableAt) (fun t ↦ (hQd t).deriv) P 0
  have hRP : R P = R 0 := by dsimp [R]; rw [(by simpa using hp 0 : z P = z 0)]
  simp only [Q, hRP, mul_zero, Real.exp_zero, mul_one] at hQP
  have hexp_ne : Real.exp ((-2 * μ) * P) ≠ 1 := fun h0 ↦ by
    rw [Real.exp_eq_one_iff] at h0
    exact (mul_eq_zero.mp h0).elim (fun h2 ↦ hμ (by linarith)) hP.ne'
  exact prod_eq_zero_of_sq_add_sq <| by_contra fun hne ↦
    hexp_ne (mul_left_cancel₀ hne (by simpa using hQP))

-- Concrete supercritical Hopf unit-circle limit cycle at `(μ, ω₀, a) = (1, 1, 1)`.
example :
    hopfSupercriticalRadius 1 1 = 1 ∧
      let γ : ℝ → ℝ × ℝ := fun t ↦ (Real.cos t, Real.sin t)
      (∀ t : ℝ, HasDerivAt γ (hopfNormalFormField 1 1 1 (γ t)) t) ∧
      Function.Periodic γ (2 * Real.pi) ∧ Real.exp (-4 * Real.pi) < 1 := by
  obtain ⟨_, _, _, hderiv, _, _, _, _, _, _, _⟩ :=
    hopfCubic_orbitalStability_floquet (μ := 1) (ω₀ := 1) (a := 1) one_pos one_pos one_ne_zero
  have hr1 : hopfSupercriticalRadius 1 1 = 1 := by simp [hopfSupercriticalRadius_apply]
  exact ⟨hr1, fun t ↦ by simpa [hr1] using hderiv t,
    fun t ↦ by simp, Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])⟩

end HopfBifurcation

end PaperLib.Dynamics

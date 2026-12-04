/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.DiscreteHardy.DiscreteCube
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Topology.Algebra.Polynomial

/-!
# Uniform Polynomial Moment Projections on Discrete Cubes

This module defines multivariate polynomial moment subspaces and the $\ell^2(Q)$-orthogonal
projection `discreteMomentProj`, together with its uniform-in-cube $\ell^\infty$ boundedness
via Gram--Schmidt orthonormal polynomials on $[0, 1]$ and Riemann-midpoint Gram matrix estimates,
proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.DiscreteHardy.discretePolyEval`, `PaperLib.DiscreteHardy.polyDegreeLE`: evaluation
  and degree-bounded multivariate polynomials on $\mathbb{Z}^N$.
* `PaperLib.DiscreteHardy.discreteMomentProj`: the $\ell^2(Q)$-orthogonal projection onto
  polynomials of total degree at most $s$ on a discrete cube $Q$.

## Main results

* `PaperLib.DiscreteHardy.discreteMomentProj_orthogonal`: orthogonality of
  `f - discreteMomentProj Q s f` to all polynomials of degree at most $s$ on $Q$.
* `PaperLib.DiscreteHardy.discreteMomentProj_translate`: translation equivariance of
  `discreteMomentProj`.
* `PaperLib.DiscreteHardy.exists_uniform_bound_discreteMomentProj`: uniform-in-cube $\ell^\infty$
  bound for `discreteMomentProj Q s f` in terms of the $\ell^1$-average of `f` on $Q$.

## References

* [S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31--50]
* [R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*,
  Bull. Amer. Math. Soc. **83** (1977), 569--645]
* [E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton Univ. Press, 1993, Chapter III]

## Tags

discrete Hardy space, discrete cube, polynomial projection, Gram-Schmidt, vanishing moments
-/

public section

open Filter MeasureTheory Finset

namespace PaperLib.DiscreteHardy

/-! ### Discrete polynomials and orthogonal moment projections -/

/-- Evaluation of a multivariate real polynomial on $\mathbb{Z}^N$. -/
@[expose]
noncomputable def discretePolyEval {N : ℕ} :
    MvPolynomial (Fin N) ℝ →ₗ[ℝ] ((Fin N → ℤ) → ℝ) where
  toFun P k := MvPolynomial.eval (fun i => (k i : ℝ)) P
  map_add' P Q := by ext k; simp
  map_smul' c P := by ext k; simp [MvPolynomial.smul_eval]

@[simp]
lemma discretePolyEval_apply {N : ℕ} (P : MvPolynomial (Fin N) ℝ) (k : Fin N → ℤ) :
    discretePolyEval P k = MvPolynomial.eval (fun i => (k i : ℝ)) P :=
  rfl

lemma discretePolyEval_one {N : ℕ} (k : Fin N → ℤ) :
    discretePolyEval (1 : MvPolynomial (Fin N) ℝ) k = 1 := by
  simp [discretePolyEval_apply]

/-- Submodule of multivariate polynomials of total degree at most `s`. -/
@[expose]
noncomputable def polyDegreeLE (N s : ℕ) : Submodule ℝ (MvPolynomial (Fin N) ℝ) where
  carrier := { P | P.totalDegree ≤ s }
  add_mem' hP hQ := le_trans (MvPolynomial.totalDegree_add _ _) (max_le hP hQ)
  zero_mem' := by simp
  smul_mem' c P hP := le_trans (MvPolynomial.totalDegree_smul_le c P) hP

@[simp]
lemma mem_polyDegreeLE_iff {N s : ℕ} {P : MvPolynomial (Fin N) ℝ} :
    P ∈ polyDegreeLE N s ↔ P.totalDegree ≤ s :=
  Iff.rfl

/-- Restriction of a lattice function to `EuclideanSpace ℝ (Q.toFinset)`. -/
@[expose]
noncomputable def cubeRestrict {N : ℕ} (Q : DiscreteCube N) :
    ((Fin N → ℤ) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Q.toFinset) where
  toFun f := (WithLp.equiv 2 (Q.toFinset → ℝ)).symm fun k => f k.1
  map_add' f g := by ext k; rfl
  map_smul' c f := by ext k; rfl

/-- Subspace of polynomials of total degree at most `s` restricted to `Q`. -/
noncomputable def cubePolySubspace {N : ℕ} (Q : DiscreteCube N) (s : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Q.toFinset)) :=
  Submodule.map ((cubeRestrict Q).comp discretePolyEval) (polyDegreeLE N s)

/-- The $\ell^2(Q)$-orthogonal projection of `f` onto polynomials of total degree at most `s`,
extended by `0` outside `Q`. -/
noncomputable def discreteMomentProj {N : ℕ} (Q : DiscreteCube N) (s : ℕ)
    (f : (Fin N → ℤ) → ℝ) (k : Fin N → ℤ) : ℝ :=
  if hk : k ∈ Q.toFinset then
    ((cubePolySubspace Q s).starProjection (cubeRestrict Q f) :
      EuclideanSpace ℝ (Q.toFinset)) ⟨k, hk⟩
  else 0

lemma discreteMomentProj_eq_zero_of_notMem {N : ℕ} {Q : DiscreteCube N} {s : ℕ}
    {f : (Fin N → ℤ) → ℝ} {k : Fin N → ℤ} (hk : k ∉ Q.toFinset) :
    discreteMomentProj Q s f k = 0 := by
  simp [discreteMomentProj, hk]

lemma discreteMomentProj_add {N : ℕ} (Q : DiscreteCube N) (s : ℕ)
    (f g : (Fin N → ℤ) → ℝ) (k : Fin N → ℤ) :
    discreteMomentProj Q s (f + g) k =
      discreteMomentProj Q s f k + discreteMomentProj Q s g k := by
  by_cases hk : k ∈ Q.toFinset
  · simp [discreteMomentProj, hk, map_add]
  · simp [discreteMomentProj, hk]

lemma discreteMomentProj_smul {N : ℕ} (Q : DiscreteCube N) (s : ℕ)
    (c : ℝ) (f : (Fin N → ℤ) → ℝ) (k : Fin N → ℤ) :
    discreteMomentProj Q s (c • f) k = c * discreteMomentProj Q s f k := by
  by_cases hk : k ∈ Q.toFinset
  · simp [discreteMomentProj, hk, map_smul]
  · simp [discreteMomentProj, hk]

lemma discreteMomentProj_mem_poly {N : ℕ} (Q : DiscreteCube N) (s : ℕ)
    (f : (Fin N → ℤ) → ℝ) :
    ∃ P ∈ polyDegreeLE N s, ∀ k ∈ Q.toFinset,
      discreteMomentProj Q s f k = discretePolyEval P k := by
  have hmem := ((cubePolySubspace Q s).orthogonalProjectionOnto (cubeRestrict Q f)).property
  rw [← Submodule.starProjection_apply] at hmem
  rcases Submodule.mem_map.mp hmem with ⟨P, hP, hPeq⟩
  refine ⟨P, hP, fun k hk => ?_⟩
  simp only [discreteMomentProj, hk, ↓reduceDIte]
  have := congrArg (fun v : EuclideanSpace ℝ (Q.toFinset) => v ⟨k, hk⟩) hPeq
  simpa [cubeRestrict] using this.symm

lemma discreteMomentProj_orthogonal {N : ℕ} (Q : DiscreteCube N) (s : ℕ)
    (f : (Fin N → ℤ) → ℝ) {P : MvPolynomial (Fin N) ℝ} (hP : P ∈ polyDegreeLE N s) :
    ∑ k ∈ Q.toFinset, (f k - discreteMomentProj Q s f k) * discretePolyEval P k = 0 := by
  have hmem : cubeRestrict Q (discretePolyEval P) ∈ cubePolySubspace Q s :=
    Submodule.mem_map.mpr ⟨P, hP, rfl⟩
  have horth :=
    Submodule.starProjection_inner_eq_zero (K := cubePolySubspace Q s)
      (cubeRestrict Q f) (cubeRestrict Q (discretePolyEval P)) hmem
  have hsum :
      inner ℝ (cubeRestrict Q f - (cubePolySubspace Q s).starProjection (cubeRestrict Q f))
        (cubeRestrict Q (discretePolyEval P)) =
      ∑ k ∈ Q.toFinset, (f k - discreteMomentProj Q s f k) * discretePolyEval P k := by
    rw [PiLp.inner_apply, ← Finset.sum_coe_sort Q.toFinset]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [discreteMomentProj, cubeRestrict, mul_comm, k.property]
  linarith

lemma discreteMomentProj_eq_self_of_poly {N : ℕ} (Q : DiscreteCube N) (s : ℕ)
    {P : MvPolynomial (Fin N) ℝ} (hP : P ∈ polyDegreeLE N s) {k : Fin N → ℤ}
    (hk : k ∈ Q.toFinset) :
    discreteMomentProj Q s (discretePolyEval P) k = discretePolyEval P k := by
  have hmem : cubeRestrict Q (discretePolyEval P) ∈ cubePolySubspace Q s :=
    Submodule.mem_map.mpr ⟨P, hP, rfl⟩
  have hself :
      (cubePolySubspace Q s).starProjection (cubeRestrict Q (discretePolyEval P)) =
        cubeRestrict Q (discretePolyEval P) :=
    Submodule.starProjection_eq_self_iff.mpr hmem
  simp only [discreteMomentProj, hk, ↓reduceDIte, hself]
  rfl

lemma discreteMomentProj_l2_le {N : ℕ} (Q : DiscreteCube N) (s : ℕ)
    (f : (Fin N → ℤ) → ℝ) :
    ∑ k ∈ Q.toFinset, (discreteMomentProj Q s f k) ^ 2 ≤
      ∑ k ∈ Q.toFinset, (f k) ^ 2 := by
  have hproj :
      ‖(cubePolySubspace Q s).starProjection (cubeRestrict Q f)‖ ^ 2 ≤
      ‖cubeRestrict Q f‖ ^ 2 := by
    have h1 := Submodule.norm_starProjection_apply_le (cubePolySubspace Q s) (cubeRestrict Q f)
    nlinarith [norm_nonneg (cubeRestrict Q f),
      norm_nonneg ((cubePolySubspace Q s).starProjection (cubeRestrict Q f))]
  have hl :
      ‖(cubePolySubspace Q s).starProjection (cubeRestrict Q f)‖ ^ 2 =
      ∑ k ∈ Q.toFinset, (discreteMomentProj Q s f k) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_coe_sort Q.toFinset]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [discreteMomentProj, k.property, Real.norm_eq_abs, sq_abs]
  have hr : ‖cubeRestrict Q f‖ ^ 2 = ∑ k ∈ Q.toFinset, (f k) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_coe_sort Q.toFinset]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [cubeRestrict, Real.norm_eq_abs, sq_abs]
  linarith

private lemma discreteMomentProj_eq_of_orthogonal {N : ℕ} (Q : DiscreteCube N) (s : ℕ)
    (f u : (Fin N → ℤ) → ℝ) (hu_supp : ∀ k, k ∉ Q.toFinset → u k = 0)
    (hu_poly : ∃ P ∈ polyDegreeLE N s, ∀ k ∈ Q.toFinset, u k = discretePolyEval P k)
    (hu_orth : ∀ P ∈ polyDegreeLE N s,
      ∑ k ∈ Q.toFinset, (f k - u k) * discretePolyEval P k = 0) :
    ∀ k, discreteMomentProj Q s f k = u k := by
  rcases hu_poly with ⟨Pu, hPu, hPu_eq⟩
  have hmem_u : cubeRestrict Q u ∈ cubePolySubspace Q s := by
    refine Submodule.mem_map.mpr ⟨Pu, hPu, ?_⟩
    ext k
    exact (hPu_eq k.1 k.2).symm
  have hmem_proj :=
    ((cubePolySubspace Q s).orthogonalProjectionOnto (cubeRestrict Q f)).property
  rw [← Submodule.starProjection_apply] at hmem_proj
  have hdiff_mem :
      (cubePolySubspace Q s).starProjection (cubeRestrict Q f) - cubeRestrict Q u ∈
        cubePolySubspace Q s :=
    Submodule.sub_mem _ hmem_proj hmem_u
  rcases Submodule.mem_map.mp hdiff_mem with ⟨Pd, hPd, hPd_eq⟩
  have hsum1 :
      ∑ k ∈ Q.toFinset,
        (discreteMomentProj Q s f k - u k) * discretePolyEval Pd k = 0 := by
    have h1 := discreteMomentProj_orthogonal Q s f hPd
    have h2 := hu_orth Pd hPd
    have hsub :
        ∑ k ∈ Q.toFinset, (discreteMomentProj Q s f k - u k) * discretePolyEval Pd k =
          ∑ k ∈ Q.toFinset, (f k - u k) * discretePolyEval Pd k -
            ∑ k ∈ Q.toFinset, (f k - discreteMomentProj Q s f k) * discretePolyEval Pd k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    linarith
  have hnorm_sq :
      ‖(cubePolySubspace Q s).starProjection (cubeRestrict Q f) - cubeRestrict Q u‖ ^ 2 = 0 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hmatch :
        ∑ k : Q.toFinset,
          ‖((cubePolySubspace Q s).starProjection (cubeRestrict Q f) - cubeRestrict Q u) k‖ ^ 2 =
        ∑ k : Q.toFinset, (discreteMomentProj Q s f k.1 - u k.1) * discretePolyEval Pd k.1 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk1 :
          ((cubePolySubspace Q s).starProjection (cubeRestrict Q f) - cubeRestrict Q u) k =
            discreteMomentProj Q s f k.1 - u k.1 := by
        simp [discreteMomentProj, cubeRestrict, k.property]
      have hk2 :
          discretePolyEval Pd k.1 =
            ((cubePolySubspace Q s).starProjection (cubeRestrict Q f) - cubeRestrict Q u) k := by
        have := congrArg (fun v : EuclideanSpace ℝ (Q.toFinset) => v k) hPd_eq
        simpa [cubeRestrict] using this
      rw [Real.norm_eq_abs, sq_abs, hk2, ← hk1, sq]
    rw [hmatch]
    change ∑ k : Q.toFinset, (discreteMomentProj Q s f k.1 - u k.1) * discretePolyEval Pd k.1 = 0
    rw [Finset.sum_coe_sort Q.toFinset
      (fun k => (discreteMomentProj Q s f k - u k) * discretePolyEval Pd k)]
    exact hsum1
  have hvec : (cubePolySubspace Q s).starProjection (cubeRestrict Q f) = cubeRestrict Q u := by
    have hn : ‖(cubePolySubspace Q s).starProjection (cubeRestrict Q f) - cubeRestrict Q u‖ = 0 :=
      sq_eq_zero_iff.mp hnorm_sq
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  intro k
  by_cases hk : k ∈ Q.toFinset
  · have := congrArg (fun v : EuclideanSpace ℝ (Q.toFinset) => v ⟨k, hk⟩) hvec
    simpa [discreteMomentProj, hk, cubeRestrict] using this
  · simp [discreteMomentProj, hk, hu_supp k hk]

private lemma mvTotalDegree_sum_le {N : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → MvPolynomial (Fin N) ℝ) (s : ℕ)
    (hf : ∀ i ∈ S, (f i).totalDegree ≤ s) :
    (∑ i ∈ S, f i).totalDegree ≤ s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S' ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (hf a (Finset.mem_insert_self a S'))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma mvTotalDegree_prod_le {N : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → MvPolynomial (Fin N) ℝ) :
    (∏ i ∈ S, f i).totalDegree ≤ ∑ i ∈ S, (f i).totalDegree := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S' ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (add_le_add le_rfl ih)

/-- Shift of a multivariate polynomial by `v : Fin N → ℝ`: `P(X + v)`. -/
private noncomputable def mvPolyShift {N : ℕ} (v : Fin N → ℝ)
    (P : MvPolynomial (Fin N) ℝ) : MvPolynomial (Fin N) ℝ :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (v i)) P

private lemma mvPolyShift_eval {N : ℕ} (v : Fin N → ℝ) (P : MvPolynomial (Fin N) ℝ)
    (x : Fin N → ℝ) :
    MvPolynomial.eval x (mvPolyShift v P) = MvPolynomial.eval (fun i => x i + v i) P := by
  unfold mvPolyShift
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

private lemma mvPolyShift_totalDegree_le {N : ℕ} (v : Fin N → ℝ)
    (P : MvPolynomial (Fin N) ℝ) :
    (mvPolyShift v P).totalDegree ≤ P.totalDegree := by
  rw [mvPolyShift]
  conv_lhs => rw [MvPolynomial.as_sum (p := P)]
  rw [map_sum]
  refine mvTotalDegree_sum_le P.support _ P.totalDegree fun d hd => ?_
  have hmon_eq :
      MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (v i))
          (MvPolynomial.monomial d (P.coeff d)) =
        MvPolynomial.C (P.coeff d) *
          ∏ i : Fin N, (MvPolynomial.X i + MvPolynomial.C (v i)) ^ d i := by
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]
    simp [map_prod, map_pow]
  rw [hmon_eq]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (mvTotalDegree_prod_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _) ?_
  have hdeg1 : ∀ i : Fin N,
      (MvPolynomial.X i + MvPolynomial.C (v i) : MvPolynomial (Fin N) ℝ).totalDegree ≤ 1 := by
    intro i
    refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
    simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
  calc
    ∑ i : Fin N, d i * (MvPolynomial.X i + MvPolynomial.C (v i)).totalDegree
      ≤ ∑ i : Fin N, d i * 1 := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hdeg1 i)
    _ = ∑ i : Fin N, d i := by simp
    _ = d.sum (fun _ e => e) := by rw [Finsupp.sum_fintype]; simp
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hd

lemma discreteMomentProj_translate {N : ℕ} (Q : DiscreteCube N) (s : ℕ)
    (v : Fin N → ℤ) (f : (Fin N → ℤ) → ℝ) (k : Fin N → ℤ) :
    discreteMomentProj (Q.translate v) s f k =
      discreteMomentProj Q s (fun m => f (m + v)) (k - v) := by
  let u : (Fin N → ℤ) → ℝ := fun m => discreteMomentProj Q s (fun n => f (n + v)) (m - v)
  refine discreteMomentProj_eq_of_orthogonal (Q.translate v) s f u ?_ ?_ ?_ k
  · intro m hm
    apply discreteMomentProj_eq_zero_of_notMem
    simpa [DiscreteCube.mem_translate_iff] using hm
  · rcases discreteMomentProj_mem_poly Q s (fun n => f (n + v)) with ⟨P, hP, hPeq⟩
    refine ⟨mvPolyShift (fun i => -(v i : ℝ)) P,
      le_trans (mvPolyShift_totalDegree_le _ P) hP, fun m hm => ?_⟩
    have hm' : m - v ∈ Q.toFinset := (DiscreteCube.mem_translate_iff).mp hm
    rw [show u m = discreteMomentProj Q s (fun n => f (n + v)) (m - v) from rfl, hPeq (m - v) hm']
    simp only [discretePolyEval_apply, mvPolyShift_eval]
    have hpt : (fun i : Fin N => ((m - v) i : ℝ)) = fun i => (m i : ℝ) + -(v i : ℝ) := by
      ext i; simp [sub_eq_add_neg]
    rw [hpt]
  · intro P hP
    have hP' : mvPolyShift (fun i => (v i : ℝ)) P ∈ polyDegreeLE N s :=
      le_trans (mvPolyShift_totalDegree_le _ P) hP
    have horth := discreteMomentProj_orthogonal Q s (fun n => f (n + v)) hP'
    have hsum_eq :
        ∑ m ∈ (Q.translate v).toFinset, (f m - u m) * discretePolyEval P m =
          ∑ n ∈ Q.toFinset,
            (f (n + v) - discreteMomentProj Q s (fun y => f (y + v)) n) *
              discretePolyEval (mvPolyShift (fun i => (v i : ℝ)) P) n := by
      refine Finset.sum_bij (fun m _ => m - v) ?_ ?_ ?_ ?_
      · intro m hm
        exact (DiscreteCube.mem_translate_iff).mp hm
      · intro m₁ _ m₂ _ h
        exact sub_left_inj.mp h
      · intro n hn
        refine ⟨n + v, (DiscreteCube.mem_translate_iff).mpr ?_, by simp⟩
        simpa using hn
      · intro m _
        simp only [u, discretePolyEval_apply, mvPolyShift_eval]
        have hm1 : m - v + v = m := sub_add_cancel m v
        have hpt : (fun i : Fin N => ((m - v) i : ℝ) + (v i : ℝ)) = fun i => (m i : ℝ) := by
          ext i; simp [sub_add_cancel]
        rw [hm1, hpt]
    rw [hsum_eq, horth]

/-! ### 1D Gram-Schmidt polynomials and uniform cube projection bound -/

private noncomputable def gsPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 =>
    let raw : Polynomial ℝ :=
      Polynomial.X ^ (n + 1) -
        ∑ j : Fin (n + 1),
          (∫ t in (0 : ℝ)..1, t ^ (n + 1) * (gsPoly j.1).eval t) • gsPoly j.1
    (Real.sqrt (∫ t in (0 : ℝ)..1, (raw.eval t) ^ 2))⁻¹ • raw

private lemma gsPoly_zero : gsPoly 0 = 1 := by simp [gsPoly]

private lemma gsPoly_natDegree_le_and_orthonormal :
    ∀ n : ℕ,
      (gsPoly n).natDegree = n ∧
      (∀ i ≤ n, ∀ j ≤ n,
        ∫ t in (0 : ℝ)..1, (gsPoly i).eval t * (gsPoly j).eval t = if i = j then 1 else 0) ∧
      ((Polynomial.X : Polynomial ℝ) ^ n ∈
        Submodule.span ℝ ((gsPoly '' {k | k ≤ n}))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨by simp [gsPoly_zero], ?_, ?_⟩
      · intro i hi j hj
        obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
        obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
        simp [gsPoly_zero]
      · refine Submodule.subset_span ⟨0, by simp, by simp [gsPoly_zero]⟩
    | succ m =>
      let raw : Polynomial ℝ :=
        Polynomial.X ^ (m + 1) -
          ∑ j : Fin (m + 1),
            (∫ t in (0 : ℝ)..1, t ^ (m + 1) * (gsPoly j.1).eval t) • gsPoly j.1
      have hsum_deg :
          (∑ j : Fin (m + 1),
            (∫ t in (0 : ℝ)..1, t ^ (m + 1) * (gsPoly j.1).eval t) • gsPoly j.1).natDegree <
            m + 1 := by
        by_cases h0 : (∑ j : Fin (m + 1),
            (∫ t in (0 : ℝ)..1, t ^ (m + 1) * (gsPoly j.1).eval t) • gsPoly j.1) = 0
        · simp [h0]
        · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
          rw [Finset.fold_max_lt]
          refine ⟨Nat.zero_lt_succ m, fun j _ => ?_⟩
          have hj := (ih j.1 (Nat.lt_succ_of_le (Nat.le_of_lt_succ j.2))).1
          refine lt_of_le_of_lt (Polynomial.natDegree_smul_le _ _) ?_
          rw [hj]
          exact j.2
      have hraw_deg : raw.natDegree = m + 1 := by
        dsimp [raw]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · simp
        · simpa using hsum_deg
      have hraw_ne : raw ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hraw_deg
        exact Nat.succ_ne_zero m hraw_deg.symm
      have hint_pos : 0 < ∫ t in (0 : ℝ)..1, (raw.eval t) ^ 2 := by
        have hcont : ContinuousOn (fun t : ℝ => (raw.eval t) ^ 2) (Set.Icc 0 1) :=
          ((Polynomial.continuous raw).pow 2).continuousOn
        have hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (raw.eval t) ^ 2 := fun t _ => sq_nonneg _
        have hnot_fin : ∃ t ∈ Set.Ioo (0 : ℝ) 1, (raw.eval t) ^ 2 ≠ 0 := by
          by_contra hall
          push Not at hall
          have hsub : Set.Ioo (0 : ℝ) 1 ⊆ (raw.roots.toFinset : Set ℝ) := by
            intro t ht
            have ht0 : raw.eval t = 0 := sq_eq_zero_iff.mp (hall t ht)
            simpa [Polynomial.mem_roots hraw_ne] using ht0
          exact absurd (Set.Finite.subset (Finset.finite_toSet _) hsub)
            (Set.Ioo_infinite (zero_lt_one' ℝ))
        rcases hnot_fin with ⟨t₀, ht₀, hne⟩
        have ht₀_pos : 0 < (raw.eval t₀) ^ 2 := lt_of_le_of_ne (sq_nonneg _) hne.symm
        exact intervalIntegral.integral_pos (zero_lt_one' ℝ) hcont
          (fun t ht => hnn t (Set.Ioc_subset_Icc_self ht))
          ⟨t₀, Set.Ioo_subset_Icc_self ht₀, ht₀_pos⟩
      have hgs_eq : gsPoly (m + 1) = (Real.sqrt (∫ t in (0 : ℝ)..1, (raw.eval t) ^ 2))⁻¹ • raw := by
        rw [gsPoly]
      have hscale_ne : (Real.sqrt (∫ t in (0 : ℝ)..1, (raw.eval t) ^ 2))⁻¹ ≠ 0 :=
        inv_ne_zero (Real.sqrt_ne_zero'.mpr hint_pos)
      have hgs_deg : (gsPoly (m + 1)).natDegree = m + 1 := by
        rw [hgs_eq, Polynomial.natDegree_smul raw hscale_ne]
        exact hraw_deg
      have horth_raw : ∀ i ≤ m, ∫ t in (0 : ℝ)..1, raw.eval t * (gsPoly i).eval t = 0 := by
        intro i hi
        have hcont_l :
            IntervalIntegrable (fun t : ℝ => t ^ (m + 1) * (gsPoly i).eval t) volume 0 1 :=
          ((continuous_pow (m + 1)).mul (Polynomial.continuous (gsPoly i))).intervalIntegrable 0 1
        have hcont_r :
            ∀ j : Fin (m + 1),
              IntervalIntegrable
                (fun t : ℝ =>
                  (∫ s in (0 : ℝ)..1, s ^ (m + 1) * (gsPoly j.1).eval s) *
                    ((gsPoly j.1).eval t * (gsPoly i).eval t))
                volume 0 1 := fun j =>
          (continuous_const.mul ((Polynomial.continuous (gsPoly j.1)).mul
            (Polynomial.continuous (gsPoly i)))).intervalIntegrable 0 1
        have hsum_ev :
            ∀ (S : Finset (Fin (m + 1))) (g : Fin (m + 1) → Polynomial ℝ) (t : ℝ),
              (∑ j ∈ S, g j).eval t = ∑ j ∈ S, (g j).eval t := fun S g t =>
          map_sum (Polynomial.evalRingHom t) g S
        have heval_raw :
            (fun t : ℝ => raw.eval t * (gsPoly i).eval t) =
              fun t : ℝ =>
                t ^ (m + 1) * (gsPoly i).eval t -
                  ∑ j : Fin (m + 1),
                    (∫ s in (0 : ℝ)..1, s ^ (m + 1) * (gsPoly j.1).eval s) *
                      ((gsPoly j.1).eval t * (gsPoly i).eval t) := by
          ext t
          dsimp [raw]
          rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hsum_ev]
          simp only [Polynomial.eval_smul, smul_eq_mul, sub_mul, Finset.sum_mul, mul_assoc]
        have hcont_sum :
            IntervalIntegrable
              (fun t : ℝ =>
                ∑ j : Fin (m + 1),
                  (∫ s in (0 : ℝ)..1, s ^ (m + 1) * (gsPoly j.1).eval s) *
                    ((gsPoly j.1).eval t * (gsPoly i).eval t))
              volume 0 1 := by
          have hsum := IntervalIntegrable.sum Finset.univ fun j (_ : j ∈ Finset.univ) => hcont_r j
          convert hsum using 1
          ext t
          simp [Finset.sum_apply]
        have hint_sum :
            ∀ (S : Finset (Fin (m + 1))) (g : Fin (m + 1) → ℝ → ℝ),
              (∀ j ∈ S, IntervalIntegrable (g j) volume 0 1) →
              (∫ t in (0 : ℝ)..1, ∑ j ∈ S, g j t) = ∑ j ∈ S, ∫ t in (0 : ℝ)..1, g j t := by
          intro S g hg
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ihS =>
            simp_rw [Finset.sum_insert ha]
            have ha_int := hg a (Finset.mem_insert_self a S)
            have hS_int : IntervalIntegrable (fun t => ∑ j ∈ S, g j t) volume 0 1 := by
              have hsum := IntervalIntegrable.sum S fun j hj => hg j (Finset.mem_insert_of_mem hj)
              convert hsum using 1
              ext t
              simp [Finset.sum_apply]
            rw [intervalIntegral.integral_add ha_int hS_int,
              ihS fun j hj => hg j (Finset.mem_insert_of_mem hj)]
        rw [heval_raw, intervalIntegral.integral_sub
          (f := fun t => t ^ (m + 1) * (gsPoly i).eval t)
          (g := fun t => ∑ j : Fin (m + 1),
            (∫ s in (0 : ℝ)..1, s ^ (m + 1) * (gsPoly j.1).eval s) *
              ((gsPoly j.1).eval t * (gsPoly i).eval t))
          hcont_l hcont_sum,
          hint_sum Finset.univ _ (fun j _ => hcont_r j)]
        have hsum_j :
            ∑ j : Fin (m + 1),
              ∫ t in (0 : ℝ)..1,
                (∫ s in (0 : ℝ)..1, s ^ (m + 1) * (gsPoly j.1).eval s) *
                  ((gsPoly j.1).eval t * (gsPoly i).eval t) =
            ∫ t in (0 : ℝ)..1, t ^ (m + 1) * (gsPoly i).eval t := by
          have hterm :
              ∀ j : Fin (m + 1),
                ∫ t in (0 : ℝ)..1,
                  (∫ s in (0 : ℝ)..1, s ^ (m + 1) * (gsPoly j.1).eval s) *
                    ((gsPoly j.1).eval t * (gsPoly i).eval t) =
                if j.1 = i then ∫ s in (0 : ℝ)..1, s ^ (m + 1) * (gsPoly i).eval s else 0 := by
            intro j
            rw [intervalIntegral.integral_const_mul]
            have hih := (ih m (Nat.lt_succ_self m)).2.1 j.1 (Nat.le_of_lt_succ j.2) i hi
            rw [hih]
            split_ifs with hji
            · subst hji; simp
            · simp
          simp_rw [hterm]
          rw [Finset.sum_eq_single ⟨i, Nat.lt_succ_of_le hi⟩]
          · simp
          · intro b _ hb
            have hne : b.1 ≠ i := fun h => hb (Fin.ext h)
            simp [hne]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        linarith
      refine ⟨hgs_deg, ?_, ?_⟩
      · intro i hi j hj
        rcases Nat.eq_or_lt_of_le hi with rfl | hi_lt <;>
          rcases Nat.eq_or_lt_of_le hj with rfl | hj_lt
        · rw [hgs_eq]
          simp only [↓reduceIte, Polynomial.eval_smul, smul_eq_mul]
          have heq :
              (fun t : ℝ =>
                ((Real.sqrt (∫ s in (0 : ℝ)..1, (raw.eval s) ^ 2))⁻¹ * raw.eval t) *
                  ((Real.sqrt (∫ s in (0 : ℝ)..1, (raw.eval s) ^ 2))⁻¹ * raw.eval t)) =
              fun t : ℝ =>
                ((Real.sqrt (∫ s in (0 : ℝ)..1, (raw.eval s) ^ 2))⁻¹) ^ 2 * (raw.eval t) ^ 2 := by
            ext t; ring
          rw [heq, intervalIntegral.integral_const_mul, inv_pow,
            Real.sq_sqrt (le_of_lt hint_pos), inv_mul_cancel₀ (ne_of_gt hint_pos)]
        · have hj' : j ≤ m := Nat.lt_succ_iff.mp hj_lt
          have hne : m + 1 ≠ j := Nat.ne_of_gt hj_lt
          rw [hgs_eq]
          simp only [hne, ↓reduceIte, Polynomial.eval_smul, smul_eq_mul, mul_assoc]
          rw [intervalIntegral.integral_const_mul, horth_raw j hj', mul_zero]
        · have hi' : i ≤ m := Nat.lt_succ_iff.mp hi_lt
          have hne : i ≠ m + 1 := Nat.ne_of_lt hi_lt
          rw [hgs_eq]
          simp only [hne, ↓reduceIte, Polynomial.eval_smul, smul_eq_mul]
          have heq :
              (fun t : ℝ =>
                (gsPoly i).eval t *
                  ((Real.sqrt (∫ s in (0 : ℝ)..1, (raw.eval s) ^ 2))⁻¹ * raw.eval t)) =
              fun t : ℝ =>
                (Real.sqrt (∫ s in (0 : ℝ)..1, (raw.eval s) ^ 2))⁻¹ *
                  (raw.eval t * (gsPoly i).eval t) := by
            ext t; ring
          rw [heq, intervalIntegral.integral_const_mul, horth_raw i hi', mul_zero]
        · exact (ih m (Nat.lt_succ_self m)).2.1 i (Nat.lt_succ_iff.mp hi_lt)
            j (Nat.lt_succ_iff.mp hj_lt)
      · have hraw_mem : raw ∈ Submodule.span ℝ (gsPoly '' {k | k ≤ m + 1}) := by
          have hinv : (Real.sqrt (∫ t in (0 : ℝ)..1, (raw.eval t) ^ 2))⁻¹⁻¹ •
              ((Real.sqrt (∫ t in (0 : ℝ)..1, (raw.eval t) ^ 2))⁻¹ • raw) = raw :=
            inv_smul_smul₀ hscale_ne raw
          rw [← hinv, ← hgs_eq]
          exact Submodule.smul_mem _ _
            (Submodule.subset_span ⟨m + 1, show m + 1 ≤ m + 1 from le_rfl, rfl⟩)
        have hsum_mem :
            (∑ j : Fin (m + 1),
              (∫ t in (0 : ℝ)..1, t ^ (m + 1) * (gsPoly j.1).eval t) • gsPoly j.1) ∈
              Submodule.span ℝ (gsPoly '' {k | k ≤ m + 1}) := by
          refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
          exact Submodule.subset_span ⟨j.1, Nat.le_of_lt j.2, rfl⟩
        have hadd := Submodule.add_mem _ hraw_mem hsum_mem
        simpa [raw] using hadd

private lemma gsPoly_natDegree (n : ℕ) : (gsPoly n).natDegree = n :=
  (gsPoly_natDegree_le_and_orthonormal n).1

private lemma gsPoly_orthonormal (i j : ℕ) :
    ∫ t in (0 : ℝ)..1, (gsPoly i).eval t * (gsPoly j).eval t = if i = j then 1 else 0 :=
  (gsPoly_natDegree_le_and_orthonormal (max i j)).2.1 i (le_max_left i j) j (le_max_right i j)

private lemma X_pow_mem_span_gsPoly (k : ℕ) :
    (Polynomial.X : Polynomial ℝ) ^ k ∈ Submodule.span ℝ (gsPoly '' {j | j ≤ k}) :=
  (gsPoly_natDegree_le_and_orthonormal k).2.2

/-- Gram--Schmidt orthonormal polynomials on `[0, 1]`. -/
noncomputable def unitIntervalOrthoPoly : ℕ → Polynomial ℝ := gsPoly

@[simp]
lemma unitIntervalOrthoPoly_zero : unitIntervalOrthoPoly 0 = 1 := gsPoly_zero

lemma unitIntervalOrthoPoly_natDegree (n : ℕ) : (unitIntervalOrthoPoly n).natDegree = n :=
  gsPoly_natDegree n

lemma unitIntervalOrthoPoly_orthonormal (i j : ℕ) :
    ∫ t in (0 : ℝ)..1, (unitIntervalOrthoPoly i).eval t * (unitIntervalOrthoPoly j).eval t =
      if i = j then 1 else 0 :=
  gsPoly_orthonormal i j

lemma X_pow_mem_span_unitIntervalOrthoPoly (k : ℕ) :
    (Polynomial.X : Polynomial ℝ) ^ k ∈
      Submodule.span ℝ (unitIntervalOrthoPoly '' {j | j ≤ k}) :=
  X_pow_mem_span_gsPoly k

private lemma poly_eval_lipschitz_Icc (p : Polynomial ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |p.eval x - p.eval y| ≤ M * |x - y| := by
  refine ⟨∑ d ∈ Finset.range (p.natDegree + 1), (d : ℝ) * |p.coeff d|,
    Finset.sum_nonneg fun d _ => by positivity, fun x hx y hy => ?_⟩
  have hpow_all : ∀ n : ℕ, |x ^ n - y ^ n| ≤ (n : ℝ) * |x - y| := by
    intro n
    induction n with
    | zero => simp
    | succ k ih_d =>
      have hid : x ^ (k + 1) - y ^ (k + 1) = (x ^ k - y ^ k) * x + y ^ k * (x - y) := by ring
      rw [hid]
      have hx1 : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      have hy1 : |y ^ k| ≤ 1 := by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)
      calc
        |(x ^ k - y ^ k) * x + y ^ k * (x - y)|
          ≤ |x ^ k - y ^ k| * |x| + |y ^ k| * |x - y| := by
            simpa [abs_mul] using abs_add_le ((x ^ k - y ^ k) * x) (y ^ k * (x - y))
        _ ≤ (k : ℝ) * |x - y| * 1 + 1 * |x - y| :=
            add_le_add (mul_le_mul ih_d hx1 (abs_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_right hy1 (abs_nonneg _))
        _ = ((k + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ => ?_
  calc
    |p.coeff d * x ^ d - p.coeff d * y ^ d|
      = |p.coeff d| * |x ^ d - y ^ d| := by rw [← mul_sub, abs_mul]
    _ ≤ |p.coeff d| * ((d : ℝ) * |x - y|) := mul_le_mul_of_nonneg_left (hpow_all d) (abs_nonneg _)
    _ = (d : ℝ) * |p.coeff d| * |x - y| := by ring

/-- Midpoint Riemann sum error bound for polynomials on `[0, 1]`. -/
lemma riemann_midpoint_error (p : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ), 0 < L →
      |(L : ℝ)⁻¹ * ∑ j ∈ Finset.range L, p.eval (((j : ℝ) + 2⁻¹) / L) -
        ∫ t in (0 : ℝ)..1, p.eval t| ≤ C / L := by
  rcases poly_eval_lipschitz_Icc p with ⟨M, hM, hLip⟩
  refine ⟨M, hM, fun L hL => ?_⟩
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hint_split :
      ∫ t in (0 : ℝ)..1, p.eval t =
        ∑ j ∈ Finset.range L, ∫ t in ((j : ℝ) / L)..(((j + 1 : ℕ) : ℝ) / L), p.eval t := by
    have hsum :=
      intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (a := fun j : ℕ => (j : ℝ) / L) (f := fun t => p.eval t)
        (fun j _ => (Polynomial.continuous p).intervalIntegrable _ _) (n := L)
    simpa [Nat.cast_zero, zero_div, div_self (ne_of_gt hL_pos)] using hsum.symm
  rw [hint_split, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hterm :
      ∀ j ∈ Finset.range L,
        |(L : ℝ)⁻¹ * p.eval (((j : ℝ) + 2⁻¹) / L) -
          ∫ t in ((j : ℝ) / L)..(((j + 1 : ℕ) : ℝ) / L), p.eval t| ≤
          M / (L : ℝ) ^ 2 := by
    intro j hj
    have hj_lt : j < L := Finset.mem_range.mp hj
    let a : ℝ := (j : ℝ) / L
    let b : ℝ := ((j + 1 : ℕ) : ℝ) / L
    let m : ℝ := ((j : ℝ) + 2⁻¹) / L
    have hba : b - a = (L : ℝ)⁻¹ := by
      dsimp [a, b]
      push_cast
      field_simp [ne_of_gt hL_pos]
      ring
    have hab : a ≤ b := by
      have : (0 : ℝ) ≤ (L : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt hL_pos)
      linarith
    have hm_mem : m ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one hL_pos]
        have : (j : ℝ) + 1 ≤ L := by exact_mod_cast hj_lt
        linarith
    have hconst :
        (L : ℝ)⁻¹ * p.eval m = ∫ _ in a..b, p.eval m := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hba]
    rw [show ((j : ℝ) + 2⁻¹) / L = m from rfl, hconst,
      ← intervalIntegral.integral_sub intervalIntegrable_const
        ((Polynomial.continuous p).intervalIntegrable a b)]
    have hle :
        |∫ t in a..b, (p.eval m - p.eval t)| ≤ ∫ t in a..b, M / L := by
      refine le_trans (intervalIntegral.abs_integral_le_integral_abs hab) ?_
      refine intervalIntegral.integral_mono_on hab
        ((continuous_const.sub (Polynomial.continuous p)).abs.intervalIntegrable a b)
        intervalIntegrable_const ?_
      intro t ht
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨le_trans (by positivity) ht.1, le_trans ht.2 ?_⟩
        dsimp [b]
        rw [div_le_one hL_pos]
        exact_mod_cast hj_lt
      have hdist : |m - t| ≤ (L : ℝ)⁻¹ := by
        rw [abs_le]
        have ha_m : a ≤ m := by dsimp [a, m]; gcongr; linarith
        have hm_b : m ≤ b := by dsimp [m, b]; push_cast; gcongr; linarith
        constructor <;> linarith [ht.1, ht.2, hba]
      calc
        |p.eval m - p.eval t| ≤ M * |m - t| := hLip m hm_mem t ht_mem
        _ ≤ M * (L : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hdist hM
        _ = M / L := div_eq_mul_inv M L |>.symm
    have hint_r : ∫ _ in a..b, M / L = M / (L : ℝ) ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hba]
      ring
    linarith
  calc
    ∑ j ∈ Finset.range L,
        |(L : ℝ)⁻¹ * p.eval (((j : ℝ) + 2⁻¹) / L) -
          ∫ t in ((j : ℝ) / L)..(((j + 1 : ℕ) : ℝ) / L), p.eval t|
      ≤ ∑ _j ∈ Finset.range L, M / (L : ℝ) ^ 2 := Finset.sum_le_sum hterm
    _ = (L : ℝ) * (M / (L : ℝ) ^ 2) := by simp
    _ = M / L := by field_simp [ne_of_gt hL_pos]

private lemma discreteMomentProj_std_bound (N s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (hL : 0 < L) (f : (Fin N → ℤ) → ℝ),
      ∀ k ∈ (DiscreteCube.std N L hL).toFinset,
        |discreteMomentProj (DiscreteCube.std N L hL) s f k| ≤
          C * ((DiscreteCube.std N L hL).card : ℝ)⁻¹ *
            ∑ m ∈ (DiscreteCube.std N L hL).toFinset, |f m| := by
  let idx : Finset (Fin N → Fin (s + 1)) :=
    Finset.univ.filter fun α => ∑ i : Fin N, (α i).1 ≤ s
  have hgs_bound : ∃ B : ℝ, 0 < B ∧ ∀ a : Fin (s + 1), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(gsPoly a.1).eval t| ≤ B := by
    let B₀ : ℝ := 1 + ∑ a : Fin (s + 1), ∑ d ∈ (gsPoly a.1).support, |(gsPoly a.1).coeff d|
    have hB₀_pos : 0 < B₀ :=
      add_pos_of_pos_of_nonneg zero_lt_one
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    refine ⟨B₀, hB₀_pos, fun a t ht => ?_⟩
    rw [Polynomial.eval_eq_sum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have ha_le :
        ∑ d ∈ (gsPoly a.1).support, |(gsPoly a.1).coeff d * t ^ d| ≤
          ∑ d ∈ (gsPoly a.1).support, |(gsPoly a.1).coeff d| := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [abs_mul, abs_pow]
      have ht1 : |t| ^ d ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
      exact mul_le_of_le_one_right (abs_nonneg _) ht1
    refine le_trans ha_le ?_
    have hsum_le :
        ∑ d ∈ (gsPoly a.1).support, |(gsPoly a.1).coeff d| ≤
          ∑ b : Fin (s + 1), ∑ d ∈ (gsPoly b.1).support, |(gsPoly b.1).coeff d| :=
      Finset.single_le_sum
        (f := fun b : Fin (s + 1) => ∑ d ∈ (gsPoly b.1).support, |(gsPoly b.1).coeff d|)
        (fun b _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    linarith [show (0 : ℝ) ≤ 1 from zero_le_one]
  rcases hgs_bound with ⟨B, hB, hB_bound⟩
  have h1d_err : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (a b : Fin (s + 1)) (L : ℕ), 0 < L →
      |(L : ℝ)⁻¹ * ∑ j ∈ Finset.range L,
          (gsPoly a.1).eval (((j : ℝ) + 2⁻¹) / L) *
            (gsPoly b.1).eval (((j : ℝ) + 2⁻¹) / L) -
        (if a = b then 1 else 0)| ≤ C₁ / L := by
    choose C_ab hC_ab_nn hC_ab using fun p : Fin (s + 1) × Fin (s + 1) =>
      riemann_midpoint_error (gsPoly p.1.1 * gsPoly p.2.1)
    refine ⟨∑ p : Fin (s + 1) × Fin (s + 1), C_ab p,
      Finset.sum_nonneg fun p _ => hC_ab_nn p, fun a b L hL => ?_⟩
    have h_or := gsPoly_orthonormal a.1 b.1
    have hif : (if a.1 = b.1 then (1 : ℝ) else 0) = if a = b then 1 else 0 := by
      simp [Fin.ext_iff]
    rw [hif] at h_or
    have hp := hC_ab (a, b) L hL
    simp only [Polynomial.eval_mul] at hp
    rw [h_or] at hp
    refine le_trans hp ?_
    gcongr
    exact Finset.single_le_sum (fun q _ => hC_ab_nn q) (Finset.mem_univ (a, b))
  rcases h1d_err with ⟨C₁, hC₁, h1d_bound⟩
  let d : ℕ := idx.card
  let M_prod : ℝ := (N : ℝ) * max 1 (B ^ 2 + C₁) ^ N * C₁
  let L₀ : ℕ := Nat.ceil (2 * (d : ℝ) * M_prod) + 1
  have hB1 : 1 ≤ B := by
    have h0 := hB_bound ⟨0, Nat.zero_lt_succ s⟩ 0 ⟨le_rfl, zero_le_one⟩
    simpa [gsPoly_zero] using h0
  let C_big : ℝ := max ((L₀ : ℝ) ^ N) (2 * (d : ℝ) * B ^ (2 * N))
  have hL₀_pos : 0 < (L₀ : ℝ) ^ N := by positivity
  refine ⟨C_big, lt_of_lt_of_le hL₀_pos (le_max_left _ _), fun L hL f k hk => ?_⟩
  by_cases hL_small : L < L₀
  · have hcs :
        |discreteMomentProj (DiscreteCube.std N L hL) s f k| ≤
          ∑ m ∈ (DiscreteCube.std N L hL).toFinset, |f m| := by
      have hsq :
          (discreteMomentProj (DiscreteCube.std N L hL) s f k) ^ 2 ≤
            ∑ m ∈ (DiscreteCube.std N L hL).toFinset, (f m) ^ 2 := by
        calc
          (discreteMomentProj (DiscreteCube.std N L hL) s f k) ^ 2
            ≤ ∑ m ∈ (DiscreteCube.std N L hL).toFinset,
                (discreteMomentProj (DiscreteCube.std N L hL) s f m) ^ 2 :=
              Finset.single_le_sum (fun _ _ => sq_nonneg _) hk
          _ ≤ ∑ m ∈ (DiscreteCube.std N L hL).toFinset, (f m) ^ 2 :=
              discreteMomentProj_l2_le (DiscreteCube.std N L hL) s f
      have hsum_abs :
          ∑ m ∈ (DiscreteCube.std N L hL).toFinset, (f m) ^ 2 =
            ∑ m ∈ (DiscreteCube.std N L hL).toFinset, |f m| ^ 2 :=
        Finset.sum_congr rfl fun m _ => (sq_abs (f m)).symm
      have hsum_sq :
          ∑ m ∈ (DiscreteCube.std N L hL).toFinset, (f m) ^ 2 ≤
            (∑ m ∈ (DiscreteCube.std N L hL).toFinset, |f m|) ^ 2 := by
        rw [hsum_abs]
        exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => abs_nonneg _)
      have hnn : 0 ≤ ∑ m ∈ (DiscreteCube.std N L hL).toFinset, |f m| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h2 := sq_le_sq.mp (le_trans hsq hsum_sq)
      rwa [abs_of_nonneg hnn] at h2
    have hcard_pos : (0 : ℝ) < ((DiscreteCube.std N L hL).card : ℝ) :=
      Nat.cast_pos.mpr (DiscreteCube.card_pos _)
    have hcard_le : ((DiscreteCube.std N L hL).card : ℝ) ≤ (L₀ : ℝ) ^ N := by
      rw [DiscreteCube.card_eq_side_pow, DiscreteCube.std_side]
      exact_mod_cast Nat.pow_le_pow_left (le_of_lt hL_small) N
    calc
      |discreteMomentProj (DiscreteCube.std N L hL) s f k|
        ≤ 1 * ∑ m ∈ (DiscreteCube.std N L hL).toFinset, |f m| := by simpa using hcs
      _ = ((DiscreteCube.std N L hL).card : ℝ) *
            (((DiscreteCube.std N L hL).card : ℝ)⁻¹ *
              ∑ m ∈ (DiscreteCube.std N L hL).toFinset, |f m|) := by
          field_simp [ne_of_gt hcard_pos]
      _ ≤ (L₀ : ℝ) ^ N *
            (((DiscreteCube.std N L hL).card : ℝ)⁻¹ *
              ∑ m ∈ (DiscreteCube.std N L hL).toFinset, |f m|) := by
          refine mul_le_mul_of_nonneg_right hcard_le ?_
          exact mul_nonneg (inv_nonneg.mpr (le_of_lt hcard_pos))
            (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ ≤ C_big * ((DiscreteCube.std N L hL).card : ℝ)⁻¹ *
            ∑ m ∈ (DiscreteCube.std N L hL).toFinset, |f m| := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_right (le_max_left _ _) ?_
          exact mul_nonneg (inv_nonneg.mpr (le_of_lt hcard_pos))
            (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · have hL_ge : L₀ ≤ L := Nat.le_of_not_lt hL_small
    let Q := DiscreteCube.std N L hL
    let coordVal : (Fin N → ℤ) → Fin N → ℝ := fun m i => ((m i : ℝ) + 2⁻¹) / L
    let E : (Fin N → Fin (s + 1)) → (Fin N → ℤ) → ℝ :=
      fun α m => ∏ i : Fin N, (gsPoly (α i).1).eval (coordVal m i)
    have hcoord_mem : ∀ m ∈ Q.toFinset, ∀ i : Fin N, coordVal m i ∈ Set.Icc (0 : ℝ) 1 := by
      intro m hm i
      have hi := (DiscreteCube.mem_std_iff.mp hm) i
      dsimp [coordVal]
      have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
      constructor
      · have : (0 : ℝ) ≤ m i := by exact_mod_cast hi.1
        positivity
      · rw [div_le_one hL_pos]
        have : (m i : ℝ) + 1 ≤ L := by exact_mod_cast hi.2
        linarith
    have hE_bound : ∀ α : Fin N → Fin (s + 1), ∀ m ∈ Q.toFinset, |E α m| ≤ B ^ N := by
      intro α m hm
      dsimp [E]
      rw [Finset.abs_prod]
      calc
        ∏ i : Fin N, |(gsPoly (α i).1).eval (coordVal m i)|
          ≤ ∏ _i : Fin N, B := by
            gcongr with i _
            exact hB_bound (α i) (coordVal m i) (hcoord_mem m hm i)
        _ = B ^ N := by simp
    have hE_poly : ∀ α ∈ idx, ∃ P ∈ polyDegreeLE N s, ∀ m : Fin N → ℤ,
        E α m = discretePolyEval P m := by
      intro α hα
      let P_i : Fin N → MvPolynomial (Fin N) ℝ := fun i =>
        (gsPoly (α i).1).eval₂ MvPolynomial.C
          (((L : ℝ)⁻¹ : ℝ) • (MvPolynomial.X i + MvPolynomial.C (2⁻¹ : ℝ)))
      refine ⟨∏ i : Fin N, P_i i, ?_, ?_⟩
      · have hdeg : ∀ i : Fin N, (P_i i).totalDegree ≤ (α i).1 := by
          intro i
          dsimp [P_i]
          rw [Polynomial.eval₂_eq_sum_range]
          refine mvTotalDegree_sum_le (Finset.range ((gsPoly (α i).1).natDegree + 1)) _ _
            fun j hj => ?_
          have hj_le : j ≤ (α i).1 :=
            le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (gsPoly_natDegree _).le
          refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
          have hdeg_lin :
              ((((L : ℝ)⁻¹ : ℝ) • (MvPolynomial.X i + MvPolynomial.C (2⁻¹ : ℝ))) :
                MvPolynomial (Fin N) ℝ).totalDegree ≤ 1 := by
            refine le_trans (MvPolynomial.totalDegree_smul_le _ _) ?_
            refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
            simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
          exact le_trans (Nat.mul_le_mul_left j hdeg_lin) (by simpa using hj_le)
        refine le_trans (mvTotalDegree_prod_le _ _) ?_
        refine le_trans (Finset.sum_le_sum fun i _ => hdeg i) ?_
        exact (Finset.mem_filter.mp hα).2
      · intro m
        simp only [discretePolyEval_apply, map_prod, E]
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp [P_i, coordVal]
        rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
        simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.smul_eval,
          MvPolynomial.eval_add, MvPolynomial.eval_X]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        ring_nf
    have hE_span :
        ∃ c : (Fin N → Fin (s + 1)) → ℝ,
          ∀ m ∈ Q.toFinset,
            discreteMomentProj Q s f m = ∑ α ∈ idx, c α * E α m := by
      rcases discreteMomentProj_mem_poly Q s f with ⟨P, hP, hPeq⟩
      let Q_poly : MvPolynomial (Fin N) ℝ :=
        MvPolynomial.aeval (fun i => (L : ℝ) • MvPolynomial.X i + MvPolynomial.C (-2⁻¹ : ℝ)) P
      have hQ_deg : Q_poly.totalDegree ≤ s := by
        dsimp [Q_poly]
        conv_lhs => rw [MvPolynomial.as_sum (p := P)]
        rw [map_sum]
        refine mvTotalDegree_sum_le P.support _ s fun e he => ?_
        have hmon_eq :
            MvPolynomial.aeval (fun i => (L : ℝ) • MvPolynomial.X i + MvPolynomial.C (-2⁻¹ : ℝ))
                (MvPolynomial.monomial e (P.coeff e)) =
              MvPolynomial.C (P.coeff e) *
                ∏ i : Fin N, ((L : ℝ) • MvPolynomial.X i + MvPolynomial.C (-2⁻¹ : ℝ)) ^ e i := by
          rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
          congr 1
          rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]
          simp [map_prod, map_pow]
        rw [hmon_eq]
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        refine le_trans (mvTotalDegree_prod_le _ _) ?_
        refine le_trans (Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _) ?_
        have h1 : ∀ i : Fin N,
            ((L : ℝ) • MvPolynomial.X i + MvPolynomial.C (-2⁻¹ : ℝ) :
              MvPolynomial (Fin N) ℝ).totalDegree ≤ 1 := by
          intro i
          refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
          exact max_le
            (le_trans (MvPolynomial.totalDegree_smul_le _ _) (by simp [MvPolynomial.totalDegree_X]))
            (le_trans (MvPolynomial.totalDegree_C (-2⁻¹ : ℝ)).le (Nat.zero_le 1))
        calc
          ∑ i : Fin N,
              e i * ((L : ℝ) • MvPolynomial.X i + MvPolynomial.C (-2⁻¹ : ℝ)).totalDegree
            ≤ ∑ i : Fin N, e i * 1 := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h1 i)
          _ = e.sum (fun _ v => v) := by rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; simp
          _ ≤ P.totalDegree := MvPolynomial.le_totalDegree he
          _ ≤ s := hP
      have hQ_eval : ∀ m : Fin N → ℤ,
          discretePolyEval P m = MvPolynomial.eval (coordVal m) Q_poly := by
        intro m
        dsimp [discretePolyEval, Q_poly]
        have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hL)
        have haeval : ∀ R : MvPolynomial (Fin N) ℝ,
            MvPolynomial.eval (coordVal m)
              (MvPolynomial.aeval
                (fun i => (L : ℝ) • MvPolynomial.X i + MvPolynomial.C (-2⁻¹ : ℝ)) R) =
            MvPolynomial.eval (fun i => (m i : ℝ)) R := by
          intro R
          induction R using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq =>
            rw [map_add, map_add, map_add, hp, hq]
          | mul_X p i hp =>
            rw [map_mul, map_mul, map_mul, hp,
              MvPolynomial.aeval_X, MvPolynomial.eval_add, MvPolynomial.smul_eval,
              MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_C]
            congr 1
            dsimp [coordVal]
            field_simp [hL_ne]
            ring
        exact (haeval P).symm
      have hmon_span :
          ∀ e : Fin N →₀ ℕ, e.sum (fun _ v => v) ≤ s →
            ∃ c_e : (Fin N → Fin (s + 1)) → ℝ,
              ∀ x : Fin N → ℝ,
                (∏ i : Fin N, x i ^ e i) =
                  ∑ α ∈ idx, c_e α * ∏ i : Fin N, (gsPoly (α i).1).eval (x i) := by
        intro e he
        have he_i : ∀ i : Fin N, e i ≤ s := fun i => by
          have : e i ≤ e.sum (fun _ v => v) := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          exact le_trans this he
        have h1d : ∀ i : Fin N, ∃ a_i : Fin (s + 1) → ℝ,
            (∀ j : Fin (s + 1), e i < j.1 → a_i j = 0) ∧
            (Polynomial.X : Polynomial ℝ) ^ e i = ∑ j : Fin (s + 1), a_i j • gsPoly j.1 := by
          intro i
          have hmem_sp := X_pow_mem_span_gsPoly (e i)
          rw [Submodule.mem_span_set] at hmem_sp
          rcases hmem_sp with ⟨μ, hμ_supp, hμ_sum⟩
          let a_i : Fin (s + 1) → ℝ := fun j => if j.1 ≤ e i then μ (gsPoly j.1) else 0
          refine ⟨a_i, fun j hj => by simp [a_i, Nat.not_le_of_gt hj], ?_⟩
          have hgs_inj : Set.InjOn gsPoly {j | j ≤ e i} := by
            intro j₁ _ j₂ _ hEq
            have := congrArg Polynomial.natDegree hEq
            simpa [gsPoly_natDegree] using this
          rw [← hμ_sum, Finsupp.sum]
          have hsub_supp : ↑μ.support ⊆ gsPoly '' {j | j ≤ e i} := hμ_supp
          symm
          calc
            ∑ j : Fin (s + 1), a_i j • gsPoly j.1
              = ∑ j ∈ Finset.univ.filter (fun j : Fin (s + 1) => j.1 ≤ e i),
                  μ (gsPoly j.1) • gsPoly j.1 := by
                  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                    (fun j : Fin (s + 1) => j.1 ≤ e i)]
                  have hzero :
                      ∑ j ∈ Finset.univ.filter (fun j : Fin (s + 1) => ¬ j.1 ≤ e i),
                        a_i j • gsPoly j.1 = 0 :=
                    Finset.sum_eq_zero fun j hj => by
                      have hnot := (Finset.mem_filter.mp hj).2
                      simp [a_i, hnot]
                  rw [hzero, add_zero]
                  refine Finset.sum_congr rfl fun j hj => ?_
                  simp [a_i, (Finset.mem_filter.mp hj).2]
            _ = ∑ r ∈ Finset.range (e i + 1), μ (gsPoly r) • gsPoly r := by
                  refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
                  · intro j hj
                    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
                  · intro j₁ _ j₂ _ h; exact Fin.ext h
                  · intro r hr
                    have hr' : r ≤ e i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
                    exact ⟨⟨r, Nat.lt_succ_of_le (le_trans hr' (he_i i))⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩, rfl⟩
                  · intro j _; rfl
            _ = ∑ p ∈ (Finset.range (e i + 1)).image gsPoly, μ p • p := by
                  rw [Finset.sum_image]
                  intro r₁ hr₁ r₂ hr₂ hEq
                  exact hgs_inj (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁))
                    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₂)) hEq
            _ = ∑ p ∈ μ.support, μ p • p := by
                  symm
                  refine Finset.sum_subset ?_ fun p _ hp_nmem => by
                    simp [Finsupp.notMem_support_iff.mp hp_nmem]
                  intro p hp
                  rcases hsub_supp (Finset.mem_coe.mpr hp) with ⟨r, hr, rfl⟩
                  exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hr), rfl⟩
        choose a ha_zero ha_eq using h1d
        refine ⟨fun α => ∏ i : Fin N, a i (α i), fun x => ?_⟩
        have hprod_eq :
            ∏ i : Fin N, x i ^ e i =
              ∏ i : Fin N, ∑ j : Fin (s + 1), a i j * (gsPoly j.1).eval (x i) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          have hsum_ev :
              (∑ j : Fin (s + 1), a i j • gsPoly j.1).eval (x i) =
                ∑ j : Fin (s + 1), a i j * (gsPoly j.1).eval (x i) := by
            change (Polynomial.evalRingHom (x i)) (∑ j : Fin (s + 1), a i j • gsPoly j.1) = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [Polynomial.eval_smul]
          have h1 := congrArg (Polynomial.eval (x i)) (ha_eq i)
          simpa [hsum_ev] using h1
        rw [hprod_eq, Fintype.prod_sum]
        symm
        change ∑ α ∈ idx, (∏ i : Fin N, a i (α i)) * ∏ i : Fin N, (gsPoly (α i).1).eval (x i) =
          ∑ α ∈ (Finset.univ : Finset (Fin N → Fin (s + 1))),
            ∏ i : Fin N, a i (α i) * (gsPoly (α i).1).eval (x i)
        simp_rw [← Finset.prod_mul_distrib]
        refine Finset.sum_subset (Finset.subset_univ idx) fun α _ hα_nmem => ?_
        have hnot : ¬ (∑ i : Fin N, (α i).1 ≤ s) := by
          intro hle
          exact hα_nmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        have hex : ∃ i : Fin N, e i < (α i).1 := by
          by_contra hall
          push Not at hall
          apply hnot
          refine le_trans (Finset.sum_le_sum fun i _ => hall i) ?_
          simpa [Finsupp.sum_fintype] using he
        rcases hex with ⟨i₀, hi₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [ha_zero i₀ (α i₀) hi₀])
      choose c_e hc_e using fun (e : {e : Fin N →₀ ℕ // e.sum (fun _ v => v) ≤ s}) =>
        hmon_span e.1 e.2
      let suppQ := Q_poly.support.attach
      refine ⟨fun α => ∑ e ∈ suppQ, Q_poly.coeff e.1 *
        c_e ⟨e.1, le_trans (MvPolynomial.le_totalDegree e.2) hQ_deg⟩ α, fun m hm => ?_⟩
      rw [hPeq m hm, hQ_eval m]
      conv_lhs => rw [MvPolynomial.as_sum (p := Q_poly)]
      simp only [MvPolynomial.eval_sum, MvPolynomial.eval_monomial]
      have hfp : ∀ e : Fin N →₀ ℕ,
          (e.prod fun n k => coordVal m n ^ k) = ∏ i : Fin N, coordVal m i ^ e i :=
        fun e => Finsupp.prod_fintype e _ (fun _ => by simp)
      simp_rw [hfp]
      have h_attach :
          ∑ e ∈ Q_poly.support, Q_poly.coeff e * ∏ i : Fin N, coordVal m i ^ e i =
            ∑ e ∈ suppQ, Q_poly.coeff e.1 *
              ∑ α ∈ idx,
                c_e ⟨e.1, le_trans (MvPolynomial.le_totalDegree e.2) hQ_deg⟩ α * E α m := by
        rw [← Finset.sum_attach Q_poly.support]
        refine Finset.sum_congr rfl fun e _ => ?_
        congr 1
        exact hc_e ⟨e.1, le_trans (MvPolynomial.le_totalDegree e.2) hQ_deg⟩ (coordVal m)
      rw [h_attach]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      ring
    rcases hE_span with ⟨c, hc_eq⟩
    have hGram_err :
        ∀ α β : Fin N → Fin (s + 1),
          |((Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, E α m * E β m) -
            (if α = β then 1 else 0)| ≤ M_prod / L := by
      intro α β
      have hfactor :
          (Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, E α m * E β m =
            ∏ i : Fin N, ((L : ℝ)⁻¹ * ∑ j ∈ Finset.range L,
              (gsPoly (α i).1).eval (((j : ℝ) + 2⁻¹) / L) *
                (gsPoly (β i).1).eval (((j : ℝ) + 2⁻¹) / L)) := by
        have hcard_eq : (Q.card : ℝ) = (L : ℝ) ^ N := by
          rw [DiscreteCube.card_eq_side_pow, DiscreteCube.std_side]
          push_cast; rfl
        rw [hcard_eq, ← inv_pow]
        have hsum_prod :
            ∑ m ∈ Q.toFinset, E α m * E β m =
              ∏ i : Fin N, ∑ j ∈ Finset.range L,
                (gsPoly (α i).1).eval (((j : ℝ) + 2⁻¹) / L) *
                  (gsPoly (β i).1).eval (((j : ℝ) + 2⁻¹) / L) := by
          have hbij :
              ∑ m ∈ Q.toFinset, E α m * E β m =
                ∑ g : Fin N → Fin L,
                  ∏ i : Fin N,
                    (gsPoly (α i).1).eval (((g i).1 + 2⁻¹ : ℝ) / L) *
                      (gsPoly (β i).1).eval (((g i).1 + 2⁻¹ : ℝ) / L) := by
            symm
            refine Finset.sum_bij (fun (g : Fin N → Fin L) _ i => ((g i).1 : ℤ)) ?_ ?_ ?_ ?_
            · intro g _
              dsimp [Q]
              rw [DiscreteCube.mem_toFinset, DiscreteCube.mem_std_iff]
              intro i
              exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (g i).2⟩
            · intro g₁ _ g₂ _ h
              ext i
              exact Int.ofNat.inj (congrFun h i)
            · intro m hm
              dsimp [Q] at hm
              rw [DiscreteCube.mem_toFinset, DiscreteCube.mem_std_iff] at hm
              refine ⟨fun i => ⟨(m i).toNat, (Int.toNat_lt (hm i).1).mpr (hm i).2⟩,
                Finset.mem_univ _, ?_⟩
              ext i
              exact Int.toNat_of_nonneg (hm i).1
            · intro g _
              dsimp [E, coordVal]
              simp only [Int.cast_natCast, Finset.prod_mul_distrib]
          rw [hbij]
          have hps := Fintype.prod_sum (fun (i : Fin N) (j : Fin L) =>
            (gsPoly (α i).1).eval (((j.1 : ℝ) + 2⁻¹) / L) *
              (gsPoly (β i).1).eval (((j.1 : ℝ) + 2⁻¹) / L))
          rw [← hps]
          refine Finset.prod_congr rfl fun i _ => ?_
          exact Fin.sum_univ_eq_sum_range
            (fun j : ℕ =>
              (gsPoly (α i).1).eval (((j : ℝ) + 2⁻¹) / L) *
                (gsPoly (β i).1).eval (((j : ℝ) + 2⁻¹) / L)) L
        rw [hsum_prod, show ((L : ℝ)⁻¹) ^ N = ∏ _i : Fin N, (L : ℝ)⁻¹ from by simp,
          ← Finset.prod_mul_distrib]
      have hif_prod :
          (if α = β then (1 : ℝ) else 0) =
            ∏ i : Fin N, (if α i = β i then (1 : ℝ) else 0) := by
        by_cases h : α = β
        · subst h; simp
        · have hex : ∃ i, α i ≠ β i := by
            by_contra hall
            push Not at hall
            exact h (funext hall)
          rcases hex with ⟨i₀, hi₀⟩
          rw [ite_eq_right_iff.mpr fun h' => absurd h' h]
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ i₀)
            (ite_eq_right_iff.mpr fun h' => absurd h' hi₀)
      rw [hfactor, hif_prod]
      let u : Fin N → ℝ := fun i => (L : ℝ)⁻¹ * ∑ j ∈ Finset.range L,
        (gsPoly (α i).1).eval (((j : ℝ) + 2⁻¹) / L) *
          (gsPoly (β i).1).eval (((j : ℝ) + 2⁻¹) / L)
      let v : Fin N → ℝ := fun i => if α i = β i then 1 else 0
      have huv_diff : ∀ i : Fin N, |u i - v i| ≤ C₁ / L := fun i => h1d_bound (α i) (β i) L hL
      have hu_bnd : ∀ i : Fin N, |u i| ≤ max 1 (B ^ 2 + C₁) := by
        intro i
        have hv1 : |v i| ≤ 1 := by dsimp [v]; split_ifs <;> norm_num
        have h1 : |u i| ≤ |u i - v i| + |v i| := by
          simpa [sub_add_cancel] using abs_add_le (u i - v i) (v i)
        have hL1 : C₁ / L ≤ C₁ := div_le_self hC₁ (by exact_mod_cast hL)
        have hB2 : (1 : ℝ) ≤ B ^ 2 + C₁ := by nlinarith
        exact le_trans h1 (le_trans (add_le_add (huv_diff i) hv1) (by
          have : C₁ / L + 1 ≤ B ^ 2 + C₁ := by nlinarith
          exact le_trans this (le_max_right _ _)))
      have hprod_diff :
          ∀ (S : Finset (Fin N)),
            |∏ i ∈ S, u i - ∏ i ∈ S, v i| ≤
              (S.card : ℝ) * max 1 (B ^ 2 + C₁) ^ N * (C₁ / L) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S' ha ihS =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          have hid : u a * ∏ i ∈ S', u i - v a * ∏ i ∈ S', v i =
              (u a - v a) * ∏ i ∈ S', u i + v a * (∏ i ∈ S', u i - ∏ i ∈ S', v i) := by ring
          rw [hid]
          have hM_ge1 : (1 : ℝ) ≤ max 1 (B ^ 2 + C₁) := le_max_left _ _
          have hS'_le : S'.card ≤ N := by
            simpa using Finset.card_le_univ S'
          have hpu : |∏ i ∈ S', u i| ≤ max 1 (B ^ 2 + C₁) ^ N := by
            rw [Finset.abs_prod]
            calc
              ∏ i ∈ S', |u i| ≤ ∏ _i ∈ S', max 1 (B ^ 2 + C₁) := by
                gcongr with i _
                exact hu_bnd i
              _ = max 1 (B ^ 2 + C₁) ^ S'.card := by simp
              _ ≤ max 1 (B ^ 2 + C₁) ^ N := pow_le_pow_right₀ hM_ge1 hS'_le
          have hS'1 : |∏ i ∈ S', u i - ∏ i ∈ S', v i| ≤
              (S'.card : ℝ) * max 1 (B ^ 2 + C₁) ^ N * (C₁ / L) := ihS
          have hva1 : |v a| ≤ 1 := by dsimp [v]; split_ifs <;> norm_num
          calc
            |(u a - v a) * ∏ i ∈ S', u i + v a * (∏ i ∈ S', u i - ∏ i ∈ S', v i)|
              ≤ |(u a - v a) * ∏ i ∈ S', u i| + |v a * (∏ i ∈ S', u i - ∏ i ∈ S', v i)| :=
                abs_add_le _ _
            _ = |u a - v a| * |∏ i ∈ S', u i| + |v a| * |∏ i ∈ S', u i - ∏ i ∈ S', v i| := by
                simp [abs_mul]
            _ ≤ (C₁ / L) * max 1 (B ^ 2 + C₁) ^ N +
                  1 * ((S'.card : ℝ) * max 1 (B ^ 2 + C₁) ^ N * (C₁ / L)) :=
                add_le_add
                  (mul_le_mul (huv_diff a) hpu (abs_nonneg _) (by positivity))
                  (mul_le_mul hva1 hS'1 (abs_nonneg _) zero_le_one)
            _ = ((S'.card + 1 : ℕ) : ℝ) * max 1 (B ^ 2 + C₁) ^ N * (C₁ / L) := by
                push_cast; ring
      have hfinal := hprod_diff Finset.univ
      rw [Finset.card_univ, Fintype.card_fin] at hfinal
      simpa [M_prod, mul_div_assoc'] using hfinal
    have hdd : ∀ α β : Fin N → Fin (s + 1),
        |((Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, E α m * E β m) -
          (if α = β then 1 else 0)| * (d : ℝ) ≤ 2⁻¹ := by
      intro α β
      have h1 := hGram_err α β
      have hL₀_ge : 2 * (d : ℝ) * M_prod ≤ L := by
        have hceil : 2 * (d : ℝ) * M_prod ≤ (Nat.ceil (2 * (d : ℝ) * M_prod) : ℝ) :=
          Nat.le_ceil _
        have : Nat.ceil (2 * (d : ℝ) * M_prod) ≤ L := le_trans (Nat.le_succ _) hL_ge
        exact le_trans hceil (by exact_mod_cast this)
      have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
      have hM_nn : 0 ≤ M_prod := by positivity
      calc
        |((Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, E α m * E β m) - (if α = β then 1 else 0)| * (d : ℝ)
          ≤ (M_prod / L) * (d : ℝ) := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg d)
        _ = (M_prod * (d : ℝ)) / L := div_mul_eq_mul_div _ _ _
        _ ≤ 2⁻¹ := by
          rw [div_le_iff₀ hL_pos]
          linarith
    have hc_max : ∃ α₀ ∈ idx, ∀ α ∈ idx, |c α| ≤ |c α₀| := by
      have hidx_ne : idx.Nonempty := by
        refine ⟨fun _ => ⟨0, Nat.zero_lt_succ s⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simp
      exact Finset.exists_max_image idx (fun α => |c α|) hidx_ne
    rcases hc_max with ⟨α₀, hα₀, hα₀_max⟩
    have horth_α₀ :
        (Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset,
            (∑ α ∈ idx, c α * E α m) * E α₀ m =
          (Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, f m * E α₀ m := by
      rcases hE_poly α₀ hα₀ with ⟨P₀, hP₀, hP₀_eq⟩
      have h0 := discreteMomentProj_orthogonal Q s f hP₀
      have hsub :
          ∑ m ∈ Q.toFinset, (f m - ∑ α ∈ idx, c α * E α m) * E α₀ m = 0 := by
        rw [← h0]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [hc_eq m hm, hP₀_eq m]
      have hsub2 :
          ∑ m ∈ Q.toFinset, (f m * E α₀ m - (∑ α ∈ idx, c α * E α m) * E α₀ m) = 0 := by
        simpa [sub_mul] using hsub
      rw [Finset.sum_sub_distrib] at hsub2
      have heq_sum :
          ∑ m ∈ Q.toFinset, (∑ α ∈ idx, c α * E α m) * E α₀ m =
            ∑ m ∈ Q.toFinset, f m * E α₀ m := by linarith
      rw [heq_sum]
    let G : (Fin N → Fin (s + 1)) → (Fin N → Fin (s + 1)) → ℝ :=
      fun α β => (Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, E α m * E β m
    have hdiag_dom : |c α₀| * 2⁻¹ ≤ |(Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, f m * E α₀ m| := by
      have hlin :
          (Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, (∑ α ∈ idx, c α * E α m) * E α₀ m =
            ∑ α ∈ idx, c α * G α α₀ := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        dsimp [G]
        rw [Finset.mul_sum, Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      have hsplit_c :
          c α₀ = ∑ α ∈ idx, c α * (if α = α₀ then 1 else 0) := by
        rw [Finset.sum_eq_single α₀]
        · simp
        · intro α _ hne; simp [hne]
        · intro h; exact absurd hα₀ h
      have hdiff_c :
          |c α₀| - |(Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, f m * E α₀ m| ≤
            |c α₀ - ∑ α ∈ idx, c α * G α α₀| := by
        rw [← horth_α₀, hlin]
        exact abs_sub_abs_le_abs_sub _ _
      have herr_sum :
          |c α₀ - ∑ α ∈ idx, c α * G α α₀| ≤ |c α₀| * 2⁻¹ := by
        nth_rw 1 [hsplit_c]
        rw [← Finset.sum_sub_distrib]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        calc
          ∑ α ∈ idx, |c α * (if α = α₀ then 1 else 0) - c α * G α α₀|
            = ∑ α ∈ idx, |c α| * |G α α₀ - (if α = α₀ then 1 else 0)| := by
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [← mul_sub, abs_mul, abs_sub_comm]
          _ ≤ ∑ α ∈ idx, |c α₀| * |G α α₀ - (if α = α₀ then 1 else 0)| := by
              refine Finset.sum_le_sum fun α hα =>
                mul_le_mul_of_nonneg_right (hα₀_max α hα) (abs_nonneg _)
          _ ≤ ∑ _α ∈ idx, |c α₀| * (2⁻¹ / (d : ℝ)) := by
              by_cases hd0 : d = 0
              · have : idx = ∅ := Finset.card_eq_zero.mp hd0
                simp [this]
              · refine Finset.sum_le_sum fun α _ =>
                  mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0))]
                exact hdd α α₀
          _ = |c α₀| * 2⁻¹ := by
              by_cases hd0 : d = 0
              · have : idx = ∅ := Finset.card_eq_zero.mp hd0
                exact absurd hα₀ (by simp [this])
              · rw [Finset.sum_const, nsmul_eq_mul]
                change (d : ℝ) * (|c α₀| * (2⁻¹ / (d : ℝ))) = |c α₀| * 2⁻¹
                have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
                field_simp [hd_ne]
      linarith
    have hrhs_bound :
        |(Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, f m * E α₀ m| ≤
          B ^ N * (Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, |f m| := by
      have hcard_nn : (0 : ℝ) ≤ (Q.card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      rw [abs_mul, abs_of_nonneg hcard_nn]
      calc
        (Q.card : ℝ)⁻¹ * |∑ m ∈ Q.toFinset, f m * E α₀ m|
          ≤ (Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, |f m * E α₀ m| := by
            gcongr
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ (Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, |f m| * B ^ N := by
            gcongr with m hm
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hE_bound α₀ m hm) (abs_nonneg _)
        _ = B ^ N * (Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, |f m| := by
            rw [← Finset.sum_mul]
            ring
    have hc_le : |c α₀| ≤ 2 * B ^ N * (Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, |f m| := by
      linarith
    rw [hc_eq k hk]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      ∑ α ∈ idx, |c α * E α k|
        = ∑ α ∈ idx, |c α| * |E α k| := by simp [abs_mul]
      _ ≤ ∑ _α ∈ idx, |c α₀| * B ^ N := by
          refine Finset.sum_le_sum fun α hα =>
            mul_le_mul (hα₀_max α hα) (hE_bound α k hk) (abs_nonneg _) (abs_nonneg _)
      _ = (d : ℝ) * (|c α₀| * B ^ N) := by simp [d]
      _ ≤ (d : ℝ) * ((2 * B ^ N * (Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, |f m|) * B ^ N) := by
          gcongr
      _ = (2 * (d : ℝ) * B ^ (2 * N)) * ((Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, |f m|) := by
          rw [show 2 * N = N + N by ring, pow_add]
          ring
      _ ≤ C_big * ((Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, |f m|) := by
          refine mul_le_mul_of_nonneg_right (le_max_right _ _) ?_
          exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ = C_big * (Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, |f m| := by ring

/-- **Uniform $\ell^\infty$ bound on discrete degree-$s$ polynomial projections.**
There exists a constant $C_{N,s} > 0$, independent of the discrete cube $Q \subset \mathbb{Z}^N$,
such that $\|P_Q^s f\|_{\ell^\infty(Q)} \le C_{N,s} |Q|^{-1} \sum_{m \in Q} |f(m)|$. -/
theorem exists_uniform_bound_discreteMomentProj (N s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : DiscreteCube N) (f : (Fin N → ℤ) → ℝ),
      ∀ k ∈ Q.toFinset,
        |discreteMomentProj Q s f k| ≤
          C * (Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, |f m| := by
  rcases discreteMomentProj_std_bound N s with ⟨C, hC, hstd⟩
  refine ⟨C, hC, fun Q f k hk => ?_⟩
  have hQ_eq : Q = (DiscreteCube.std N Q.side Q.side_pos).translate Q.corner := by
    ext i <;> simp
  have hcard : Q.card = (DiscreteCube.std N Q.side Q.side_pos).card := by
    simp [DiscreteCube.card_eq_side_pow]
  have hk' : k - Q.corner ∈ (DiscreteCube.std N Q.side Q.side_pos).toFinset := by
    rw [hQ_eq] at hk
    exact (DiscreteCube.mem_translate_iff).mp hk
  have hproj_tr :
      discreteMomentProj Q s f k =
        discreteMomentProj (DiscreteCube.std N Q.side Q.side_pos) s
          (fun m => f (m + Q.corner)) (k - Q.corner) := by
    conv_lhs => rw [hQ_eq]
    exact discreteMomentProj_translate _ s Q.corner f k
  have hsum_tr :
      ∑ m ∈ (DiscreteCube.std N Q.side Q.side_pos).toFinset, |f (m + Q.corner)| =
        ∑ m ∈ Q.toFinset, |f m| := by
    refine Finset.sum_bij (fun m _ => m + Q.corner) ?_ ?_ ?_ ?_
    · intro m hm
      rw [hQ_eq]
      exact (DiscreteCube.mem_translate_iff).mpr (by simpa using hm)
    · intro m₁ _ m₂ _ h; exact add_right_cancel h
    · intro m hm
      refine ⟨m - Q.corner, ?_, by simp⟩
      rw [hQ_eq] at hm
      exact (DiscreteCube.mem_translate_iff).mp hm
    · intro m _; rfl
  rw [hproj_tr, hcard, ← hsum_tr]
  exact hstd Q.side Q.side_pos (fun m => f (m + Q.corner)) (k - Q.corner) hk'

end PaperLib.DiscreteHardy

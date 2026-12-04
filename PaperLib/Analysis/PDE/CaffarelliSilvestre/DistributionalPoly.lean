module

public import PaperLib.Analysis.PDE.CaffarelliSilvestre.Growth
public import PaperLib.Analysis.PDE.CaffarelliSilvestre.Operator

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Distributional Polynomial Characterization on Euclidean Space

Proof under standard Lean axioms that a continuous function `f : ℝ^N → ℝ` whose distributional
partial derivatives of order `m + 1` all vanish is the evaluation of a multivariate polynomial
`q : MvPolynomial (Fin N) ℝ` of total degree at most `m`.

## Main definitions

- `PaperLib.Analysis.PDE.CaffarelliSilvestre.iteratedPartialDeriv`: iterated coordinate partial
  derivative along a list of coordinate indices `l : List (Fin N)`.

## Main results

- `PaperLib.Analysis.PDE.CaffarelliSilvestre.exists_poly_of_integral_iteratedPartialDeriv_eq_zero`:
  every continuous `f : ℝ^N → ℝ` satisfying `∫ f · D^l φ = 0` for all smooth compactly supported
  `φ` and all `l : List (Fin N)` of length `m + 1` equals `evalEuclidean q` for some polynomial
  `q` with `q.totalDegree ≤ m`.

## References

- L. Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and
  Fourier Analysis*, 2nd ed., Grundlehren der mathematischen Wissenschaften **256**, Springer,
  1990, Ch. 3 & Ch. 4, DOI: `10.1007/978-3-642-61497-2`.
- L. A. Caffarelli, S. Salsa, and L. Silvestre, *Regularity estimates for the solution and the
  free boundary of the obstacle problem for the fractional Laplacian*, Invent. Math. **171**
  (2008), no. 2, 425–461, Lemma 2.7, DOI: `10.1007/s00222-007-0086-6`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.CaffarelliSilvestre

open Filter MeasureTheory Metric Set TopologicalSpace
open PaperLib.Analysis.PDE (partialDeriv partialDeriv_apply partialDeriv_neg)
open scoped _root_.ContDiff Convolution Topology

section DistributionalPolynomial

variable {N : ℕ}

/-- Iterated coordinate partial derivative along a list of coordinate indices `l : List (Fin N)`. -/
@[expose] def iteratedPartialDeriv :
    List (Fin N) → (EuclideanSpace ℝ (Fin N) → ℝ) → (EuclideanSpace ℝ (Fin N) → ℝ)
  | [], h => h
  | i :: l, h => iteratedPartialDeriv l (partialDeriv i h)

private lemma hasCompactSupport_iteratedPartialDeriv {l : List (Fin N)}
    {h : EuclideanSpace ℝ (Fin N) → ℝ} (hh : HasCompactSupport h) :
    HasCompactSupport (iteratedPartialDeriv l h) := by
  induction l generalizing h with
  | nil => exact hh
  | cons i l ih =>
    refine ih ?_
    have hpd : partialDeriv i h =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) ∘ fderiv ℝ h := by
      ext x; exact partialDeriv_apply i h x
    rw [hpd]
    exact (hh.fderiv ℝ).comp_left (map_zero _)

private lemma intervalIntegral_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hadd := intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    have hsum : (fun t ↦ (∑ j ∈ s, f j) t) = fun t ↦ ∑ j ∈ s, f j t := by
      ext t; simp [Finset.sum_apply]
    simp only [hsum] at hadd
    rw [hadd, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private def radialAntiderivPoly (i : Fin N) (q : MvPolynomial (Fin N) ℝ) :
    MvPolynomial (Fin N) ℝ :=
  ∑ d ∈ q.support,
    MvPolynomial.monomial (d + Finsupp.single i 1)
      (q.coeff d / (((d.sum fun _ k ↦ k : ℕ) + 1 : ℕ) : ℝ))

private lemma totalDegree_radialAntiderivPoly_le (i : Fin N) (q : MvPolynomial (Fin N) ℝ) :
    (radialAntiderivPoly i q).totalDegree ≤ q.totalDegree + 1 := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro d hd
  refine (MvPolynomial.totalDegree_monomial_le (d + Finsupp.single i 1) _).trans ?_
  have hsum : (d + Finsupp.single i 1).sum (fun _ ↦ id) = (d.sum fun _ k ↦ k) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    rfl
  rw [hsum]
  exact Nat.add_le_add_right (MvPolynomial.le_totalDegree hd) 1

private lemma evalEuclidean_radialAntiderivPoly (i : Fin N) (q : MvPolynomial (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    evalEuclidean (radialAntiderivPoly i q) x =
      ∫ t in (0 : ℝ)..1, x i * evalEuclidean q (t • x) := by
  have hq_exp : ∀ y : EuclideanSpace ℝ (Fin N), evalEuclidean q y =
      ∑ d ∈ q.support, q.coeff d * ∏ j ∈ d.support, y j ^ d j := fun y ↦ by
    rw [evalEuclidean_def, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    congr 1
    exact (Finset.prod_subset (Finset.subset_univ d.support) fun j _ hj ↦ by
      simp [Finsupp.notMem_support_iff.mp hj]).symm
  have hrad_exp : evalEuclidean (radialAntiderivPoly i q) x =
      ∑ d ∈ q.support, (q.coeff d / (((d.sum fun _ k ↦ k : ℕ) + 1 : ℕ) : ℝ)) *
        (x i * ∏ j ∈ d.support, x j ^ d j) := by
    rw [radialAntiderivPoly, evalEuclidean_def, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [MvPolynomial.eval_monomial]
    have hprod : (d + Finsupp.single i 1).prod (fun j e ↦ x j ^ e) =
        (∏ j ∈ d.support, x j ^ d j) * x i := by
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      have hsingle : (Finsupp.single i 1).prod (fun j e ↦ x j ^ e) = x i := by
        simp [pow_one]
      rw [hsingle]
      rfl
    change (q.coeff d / (((d.sum fun _ k ↦ k : ℕ) + 1 : ℕ) : ℝ)) *
        (d + Finsupp.single i 1).prod (fun j e ↦ x j ^ e) = _
    rw [hprod]
    ring
  rw [hrad_exp]
  have hint_sum : (∫ t in (0 : ℝ)..1, x i * evalEuclidean q (t • x)) =
      ∑ d ∈ q.support, ∫ t in (0 : ℝ)..1,
        (q.coeff d * (x i * ∏ j ∈ d.support, x j ^ d j)) * t ^ (d.sum fun _ k ↦ k) := by
    have hfun : ∀ t : ℝ, x i * evalEuclidean q (t • x) =
        ∑ d ∈ q.support,
          (q.coeff d * (x i * ∏ j ∈ d.support, x j ^ d j)) * t ^ (d.sum fun _ k ↦ k) := by
      intro t
      rw [hq_exp (t • x), Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hprod : ∏ j ∈ d.support, (t • x) j ^ d j =
          t ^ (d.sum fun _ k ↦ k) * ∏ j ∈ d.support, x j ^ d j := by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, Finsupp.sum]
      rw [hprod]; ring
    simp_rw [hfun]
    exact intervalIntegral_finset_sum fun d _ ↦
      ((continuous_const.mul (continuous_pow _)).intervalIntegrable 0 1)
  rw [hint_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _),
    sub_zero]
  push_cast
  ring

private lemma euclideanSpace_eq_sum_single (y : EuclideanSpace ℝ (Fin N)) :
    y = ∑ i : Fin N, y i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma exists_poly_of_contDiff_iteratedPartialDeriv_eq_zero :
    ∀ (m : ℕ) {h : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiff ℝ ∞ h →
      (∀ l : List (Fin N), l.length = m + 1 → iteratedPartialDeriv l h = 0) →
      ∃ q : MvPolynomial (Fin N) ℝ, q.totalDegree ≤ m ∧ ∀ x, h x = evalEuclidean q x
  | 0, h, hh, hvanish => by
    have hfderiv : ∀ x : EuclideanSpace ℝ (Fin N), fderiv ℝ h x = 0 := by
      intro x
      ext y
      conv_lhs => rw [euclideanSpace_eq_sum_single y]
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, ← partialDeriv_apply i h x]
      have h0 : iteratedPartialDeriv [i] h = 0 := hvanish [i] rfl
      have hpi : partialDeriv i h x = 0 := congrFun h0 x
      simp [hpi]
    refine ⟨MvPolynomial.C (h 0), by simp, fun x ↦ ?_⟩
    rw [evalEuclidean_C]
    exact is_const_of_fderiv_eq_zero (hh.differentiable (by simp)) hfderiv x 0
  | m + 1, h, hh, hvanish => by
    have hstep : ∀ i : Fin N, ∃ q : MvPolynomial (Fin N) ℝ,
        q.totalDegree ≤ m ∧ ∀ x, partialDeriv i h x = evalEuclidean q x := by
      intro i
      refine exists_poly_of_contDiff_iteratedPartialDeriv_eq_zero m
        (PaperLib.Analysis.PDE.ContDiff.partialDeriv hh (by simp) i) fun l hl ↦ ?_
      exact hvanish (i :: l) (by simp [hl])
    choose q hq_deg hq_eq using hstep
    let Q : MvPolynomial (Fin N) ℝ :=
      MvPolynomial.C (h 0) + ∑ i : Fin N, radialAntiderivPoly i (q i)
    have hQ_deg : Q.totalDegree ≤ m + 1 := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro i _
      exact (totalDegree_radialAntiderivPoly_le i (q i)).trans (Nat.add_le_add_right (hq_deg i) 1)
    refine ⟨Q, hQ_deg, fun x ↦ ?_⟩
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ h (s • x)) (∑ i : Fin N, x i * evalEuclidean (q i) (t • x)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
        simpa using (hasDerivAt_id t).smul_const x
      have h2 : HasFDerivAt h (fderiv ℝ h (t • x)) (t • x) :=
        (hh.differentiable (by simp) (t • x)).hasFDerivAt
      have hcomp := h2.comp_hasDerivAt t h1
      have hval : fderiv ℝ h (t • x) x = ∑ i : Fin N, x i * evalEuclidean (q i) (t • x) := by
        conv_lhs => arg 2; rw [euclideanSpace_eq_sum_single x]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, ← partialDeriv_apply i h (t • x), hq_eq i (t • x)]
      rwa [hval] at hcomp
    have hint : IntervalIntegrable (fun t : ℝ ↦ ∑ i : Fin N, x i * evalEuclidean (q i) (t • x))
        volume 0 1 := by
      have hcont : ∀ i : Fin N, Continuous (evalEuclidean (q i)) := fun i ↦
        continuous_evalEuclidean (q i)
      exact Continuous.intervalIntegrable (by fun_prop) 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [one_smul, zero_smul] at hftc
    have hsum_int : (∫ t in (0 : ℝ)..1, ∑ i : Fin N, x i * evalEuclidean (q i) (t • x)) =
        ∑ i : Fin N, evalEuclidean (radialAntiderivPoly i (q i)) x := by
      rw [intervalIntegral_finset_sum]
      · exact Finset.sum_congr rfl fun i _ ↦ (evalEuclidean_radialAntiderivPoly i (q i) x).symm
      · intro i _
        exact (continuous_const.mul ((continuous_evalEuclidean (q i)).comp
          (continuous_id.smul continuous_const))).intervalIntegrable 0 1
    have hQ_eval : evalEuclidean Q x =
        h 0 + ∑ i : Fin N, evalEuclidean (radialAntiderivPoly i (q i)) x := by
      simp [Q, evalEuclidean_def, map_add, map_sum]
    linarith

private lemma partialDeriv_convolution_left {ρ f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hρ_c : HasCompactSupport ρ) (hρ_cd : ContDiff ℝ ∞ ρ) (hf_cont : Continuous f)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin N)) :
    partialDeriv i (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x =
      (partialDeriv i ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x := by
  have hfd := hρ_c.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (hρ_cd.of_le (by simp)) (hf_cont.locallyIntegrable (μ := volume)) x
  rw [partialDeriv_apply, hfd.fderiv]
  change (∫ t, ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (EuclideanSpace ℝ (Fin N))
      (fderiv ℝ ρ t)) (f (x - t))) (EuclideanSpace.single i 1) =
    ∫ t, partialDeriv i ρ t * f (x - t)
  have hcs : HasCompactSupport (fun t ↦ ((ContinuousLinearMap.lsmul ℝ ℝ).precompL
      (EuclideanSpace ℝ (Fin N)) (fderiv ℝ ρ t)) (f (x - t))) := by
    refine HasCompactSupport.of_support_subset_isCompact (hρ_c.fderiv ℝ).isCompact fun t ht ↦ ?_
    refine subset_tsupport _ ?_
    intro h0
    apply ht
    simp [h0]
  have hcont : Continuous (fun t ↦ ((ContinuousLinearMap.lsmul ℝ ℝ).precompL
      (EuclideanSpace ℝ (Fin N)) (fderiv ℝ ρ t)) (f (x - t))) :=
    (((ContinuousLinearMap.lsmul ℝ ℝ).precompL (EuclideanSpace ℝ (Fin N))).continuous.comp
      (hρ_cd.continuous_fderiv (by simp))).clm_apply
      (hf_cont.comp (continuous_const.sub continuous_id))
  have hint : Integrable (fun t ↦ ((ContinuousLinearMap.lsmul ℝ ℝ).precompL
      (EuclideanSpace ℝ (Fin N)) (fderiv ℝ ρ t)) (f (x - t)))
      (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
    hcont.integrable_of_hasCompactSupport hcs
  have hcomm := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).integral_comp_comm hint
  change (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) (∫ t, _) = _
  rw [← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp [partialDeriv_apply]

private lemma iteratedPartialDeriv_convolution_left {l : List (Fin N)}
    {ρ f : EuclideanSpace ℝ (Fin N) → ℝ} (hρ_c : HasCompactSupport ρ) (hρ_cd : ContDiff ℝ ∞ ρ)
    (hf_cont : Continuous f) :
    iteratedPartialDeriv l (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) =
      iteratedPartialDeriv l ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
  induction l generalizing ρ with
  | nil => rfl
  | cons i l ih =>
    change iteratedPartialDeriv l
        (partialDeriv i (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)) =
      iteratedPartialDeriv l (partialDeriv i ρ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
    have hstep : partialDeriv i (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) =
        partialDeriv i ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f :=
      funext (partialDeriv_convolution_left hρ_c hρ_cd hf_cont i)
    rw [hstep]
    exact ih (hasCompactSupport_iteratedPartialDeriv (l := [i]) hρ_c)
      (PaperLib.Analysis.PDE.ContDiff.partialDeriv hρ_cd (by simp) i)

private lemma iteratedPartialDeriv_sub_left {l : List (Fin N)}
    {ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (x y : EuclideanSpace ℝ (Fin N)) :
    iteratedPartialDeriv l (fun z ↦ ρ (x - z)) y =
      (-1 : ℝ) ^ l.length * iteratedPartialDeriv l ρ (x - y) := by
  induction l generalizing ρ y with
  | nil => simp [iteratedPartialDeriv]
  | cons i l ih =>
    have hstep : partialDeriv i (fun z ↦ ρ (x - z)) = fun z ↦ -(partialDeriv i ρ (x - z)) := by
      ext z
      have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ x - z)
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) z := by
        simpa [zero_sub] using (hasFDerivAt_const x z).fun_sub (hasFDerivAt_id z)
      have hfd : HasFDerivAt (fun z ↦ ρ (x - z))
          ((fderiv ℝ ρ (x - z)).comp (-ContinuousLinearMap.id ℝ _)) z :=
        ((hρ_cd.differentiable (by simp) (x - z)).hasFDerivAt).comp z hsub
      rw [partialDeriv_apply, hfd.fderiv, ContinuousLinearMap.comp_apply,
        neg_apply, ContinuousLinearMap.id_apply, map_neg, partialDeriv_apply]
    have hlin : ∀ (k : List (Fin N)) (g : EuclideanSpace ℝ (Fin N) → ℝ),
        ContDiff ℝ ∞ g → iteratedPartialDeriv k (fun z ↦ -g z) =
          fun z ↦ -(iteratedPartialDeriv k g z) := by
      intro k
      induction k with
      | nil => intro g _; rfl
      | cons j k ihk =>
        intro g hg
        change iteratedPartialDeriv k (partialDeriv j (fun z ↦ -g z)) =
          fun z ↦ -iteratedPartialDeriv k (partialDeriv j g) z
        have hneg : partialDeriv j (fun z ↦ -g z) = fun z ↦ -(partialDeriv j g z) := by
          ext z; exact partialDeriv_neg j g z
        rw [hneg]
        exact ihk _ (PaperLib.Analysis.PDE.ContDiff.partialDeriv hg (by simp) j)
    change iteratedPartialDeriv l (partialDeriv i (fun z ↦ ρ (x - z))) y = _
    rw [hstep, hlin l (fun z ↦ partialDeriv i ρ (x - z))
      ((PaperLib.Analysis.PDE.ContDiff.partialDeriv hρ_cd (by simp) i).comp
        (contDiff_const.sub contDiff_id))]
    dsimp only
    rw [ih (PaperLib.Analysis.PDE.ContDiff.partialDeriv hρ_cd (by simp) i) y]
    simp only [iteratedPartialDeriv, List.length_cons, pow_succ]
    ring

/-- **Distributional polynomial characterization**: if a continuous function `f : ℝ^N → ℝ`
annihilates all `(m + 1)`-st partial derivatives of smooth compactly supported test functions,
then `f` is the evaluation of a multivariate polynomial of total degree at most `m`. -/
theorem exists_poly_of_integral_iteratedPartialDeriv_eq_zero {m : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_cont : Continuous f)
    (hvanish : ∀ (φ : EuclideanSpace ℝ (Fin N) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ l : List (Fin N), l.length = m + 1 →
        ∫ x', f x' * iteratedPartialDeriv l φ x' = 0) :
    ∃ q : MvPolynomial (Fin N) ℝ, q.totalDegree ≤ m ∧ ∀ x', f x' = evalEuclidean q x' := by
  let evalLM : MvPolynomial (Fin N) ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin N) → ℝ) :=
    { toFun := evalEuclidean
      map_add' := fun p q ↦ by ext x; simp [evalEuclidean_add]
      map_smul' := fun c p ↦ by ext x; simp [evalEuclidean_smul] }
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin N) → ℝ) :=
    (MvPolynomial.restrictTotalDegree (Fin N) ℝ m).map evalLM
  have hV_fin : Module.Finite ℝ V :=
    Module.Finite.map (MvPolynomial.restrictTotalDegree (Fin N) ℝ m) evalLM
  have hV_closed : IsClosed (V : Set (EuclideanSpace ℝ (Fin N) → ℝ)) :=
    V.isClosed_of_finiteDimensional
  let b : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := fun n ↦
    ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ (by positivity) hpos]; linarith⟩
  let fn : ℕ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun n ↦ (b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have hfn_mem : ∀ n : ℕ, fn n ∈ V := by
    intro n
    have hcd : ContDiff ℝ ∞ (fn n) :=
      (b n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (b n).contDiff_normed hf_cont.locallyIntegrable
    have hzero : ∀ l : List (Fin N), l.length = m + 1 → iteratedPartialDeriv l (fn n) = 0 := by
      intro l hl
      ext x
      rw [iteratedPartialDeriv_convolution_left (b n).hasCompactSupport_normed
        (b n).contDiff_normed hf_cont, Pi.zero_apply]
      rw [← MeasureTheory.convolution_flip]
      simp only [MeasureTheory.convolution, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      have hψ_cd : ContDiff ℝ ∞ (fun z ↦ (b n).normed volume (x - z)) :=
        (b n).contDiff_normed.comp (contDiff_const.sub contDiff_id)
      have hψ_c : HasCompactSupport (fun z ↦ (b n).normed volume (x - z)) := by
        exact (b n).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
      have h0 := hvanish _ hψ_cd hψ_c l hl
      have heq : ∀ y, iteratedPartialDeriv l ((b n).normed volume) (x - y) * f y =
          (-1 : ℝ) ^ l.length *
            (f y * iteratedPartialDeriv l (fun z ↦ (b n).normed volume (x - z)) y) := by
        intro y
        rw [iteratedPartialDeriv_sub_left (b n).contDiff_normed x y]
        have hsq : (-1 : ℝ) ^ l.length * (-1 : ℝ) ^ l.length = 1 := by
          rw [← mul_pow]; norm_num
        calc iteratedPartialDeriv l ((b n).normed volume) (x - y) * f y
            = ((-1 : ℝ) ^ l.length * (-1 : ℝ) ^ l.length) *
                (iteratedPartialDeriv l ((b n).normed volume) (x - y) * f y) := by
              rw [hsq, one_mul]
          _ = (-1 : ℝ) ^ l.length * (f y * ((-1 : ℝ) ^ l.length *
                iteratedPartialDeriv l ((b n).normed volume) (x - y))) := by ring
      simp_rw [heq]
      rw [integral_const_mul, h0, mul_zero]
    obtain ⟨q, hq_deg, hq_eq⟩ := exists_poly_of_contDiff_iteratedPartialDeriv_eq_zero m hcd hzero
    exact ⟨q, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hq_deg, (funext hq_eq).symm⟩
  have htend : Tendsto fn atTop (𝓝 f) := by
    rw [tendsto_pi_nhds]
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (ε / 2) (half_pos hε)
    have hrOut : Tendsto (fun n ↦ (b n).rOut) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hrOut) δ hδ
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hr_lt : (b n).rOut < δ := by
      have h := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (b n).rOut_pos] at h
      exact h
    have hdist := (b n).dist_normed_convolution_le (μ := volume)
      hf_cont.aestronglyMeasurable
      (x₀ := x) (ε := ε / 2) fun y hy ↦ (hcont (lt_trans (mem_ball.mp hy) hr_lt)).le
    linarith
  have hf_mem : f ∈ V := hV_closed.mem_of_tendsto htend (Eventually.of_forall hfn_mem)
  obtain ⟨q, hq_mem, hq_eq⟩ := hf_mem
  exact ⟨q, (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hq_mem,
    fun x' ↦ (congrFun hq_eq x').symm⟩

end DistributionalPolynomial

end PaperLib.Analysis.PDE.CaffarelliSilvestre

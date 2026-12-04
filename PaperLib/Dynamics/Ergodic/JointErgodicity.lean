/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.KroneckerSigmaAlgebra.Basic
public import PaperLib.Dynamics.Ergodic.SkewShiftMixing
public import PaperLib.Dynamics.LatticeDensity.FolnerDensity
public import PaperLib.Meta.Megatheorem
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import PaperLib.Dynamics.Ergodic.KroneckerSigmaAlgebra.ProductOrthogonality
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joint Ergodicity for Commuting Transformations Along Linearly Independent Polynomials

This module states the Frantzikinakis–Kuca Kronecker characteristic-factor theorem for joint
polynomial ergodic averages of commuting invertible probability measure-preserving
transformations along linearly independent multivariate integer polynomials as a canonical
`megatheorem`, proves its `L²` vanishing, `L¹` Følner correlation, real-observable, and
measurable-indicator `@[megatheorem_corollary]` consequences, and provides base-case witnesses
(`MeasurableEquiv.refl` and `ZMod 2` swap) as well as hypothesis-sharpness counterexamples (linear
dependence and non-Følner singleton averaging) proved under standard Lean axioms.

## Main declarations

* `PaperLib.MeasureTheory.frantzikinakisKuca_joint_ergodic_kronecker` (`megatheorem`).
* `PaperLib.MeasureTheory.frantzikinakisKuca_single_condExp_zero_tendsto`,
  `PaperLib.MeasureTheory.frantzikinakisKuca_cor_l1_avg`,
  `PaperLib.MeasureTheory.frantzikinakisKuca_cor_real_l1_avg`,
  `PaperLib.MeasureTheory.frantzikinakisKuca_cor_indicator_l1_avg` (`@[megatheorem_corollary]`).
* `PaperLib.MeasureTheory.frantzikinakisKuca_refl`,
  `PaperLib.MeasureTheory.frantzikinakisKuca_zmodTwo_swap`,
  `PaperLib.MeasureTheory.not_frantzikinakisKuca_of_not_linearIndependent`,
  `PaperLib.MeasureTheory.not_frantzikinakisKuca_of_not_isFolnerSeq`
  (proved under standard Lean axioms).
-/

public section

universe u

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal symmDiff Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Canonical Frantzikinakis–Kuca Joint Ergodicity `megatheorem` -/

section JointErgodicityMegatheorem

/-- **Frantzikinakis–Kuca joint ergodicity Kronecker characteristic-factor theorem**: for any
probability space `(X, μ)`, commuting invertible measure-preserving transformations
`T₀, ..., T_{ℓ-1} : X ≃ᵐ X`, linearly independent multivariate integer polynomials
`p₀, ..., p_{ℓ-1} ∈ ℤ[X₀, ..., X_{d-1}]` with zero constant term (`eval 0 (p j) = 0`), bounded
observables `f₀, ..., f_{ℓ-1} ∈ L^∞(μ)`, and any discrete Følner sequence `Φ` on `ℤ^d`, replacing
each `f j` by its conditional expectation onto `kroneckerSigmaAlgebra mX (T j) μ` changes the
multidimensional polynomial Følner ergodic average by `o_{L²(μ)}(1)` (Frantzikinakis and Kuca,
*Joint ergodicity for commuting transformations and applications to polynomial sequences*,
*Invent. Math.* **239** (2025), no. 2, 621–706, Theorem 2.10 and equation (8)). -/
megatheorem frantzikinakisKuca_joint_ergodic_kronecker {d l : ℕ}
    {X : Type u} [mX : MeasurableSpace X] {mu : Measure X} [IsProbabilityMeasure mu]
    (T : Fin l → X ≃ᵐ X) (hcomm : ∀ i j x, T i (T j x) = T j (T i x))
    (hT : ∀ i, MeasurePreserving (T i) mu mu)
    {p : Fin l → MvPolynomial (Fin d) ℤ}
    (hp0 : ∀ j, MvPolynomial.eval 0 (p j) = 0)
    (hp_ind : LinearIndependent ℚ fun j : Fin l ↦
      MvPolynomial.map (Int.castRingHom ℚ) (p j))
    (f : Fin l → X → ℂ) (hf : ∀ j, MemLp (f j) ⊤ mu)
    {Phi : ℕ → Finset (Fin d → ℤ)} (hPhi : Dynamics.IsFolnerSeq Phi) :
    Tendsto (fun N ↦ eLpNorm (fun x ↦ ((Phi N).card : ℂ)⁻¹ * ∑ n ∈ Phi N,
      ((∏ j : Fin l, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) -
        ∏ j : Fin l,
          mu[f j | kroneckerSigmaAlgebra mX (T j) mu]
            (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x))) 2 mu) atTop (𝓝 0)

end JointErgodicityMegatheorem

/-! ### 2. Proved `@[megatheorem_corollary]` Consequences -/

section JointErgodicityCorollaries

/-- **Single vanishing Kronecker conditional-expectation corollary**: if at least one observable
`f k` satisfies `μ[f k | kroneckerSigmaAlgebra mX (T k) μ] =ᵐ[μ] 0`, then the multidimensional
polynomial Følner average of `(f j)` converges to `0` in `L²(μ)`. -/
@[megatheorem_corollary]
theorem frantzikinakisKuca_single_condExp_zero_tendsto {d ℓ : ℕ}
    {X : Type u} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (T : Fin ℓ → X ≃ᵐ X) (hcomm : ∀ i j x, T i (T j x) = T j (T i x))
    (hT : ∀ i, MeasurePreserving (T i) μ μ)
    {p : Fin ℓ → MvPolynomial (Fin d) ℤ}
    (hp0 : ∀ j, MvPolynomial.eval 0 (p j) = 0)
    (hp_ind : LinearIndependent ℚ fun j : Fin ℓ ↦
      MvPolynomial.map (Int.castRingHom ℚ) (p j))
    (f : Fin ℓ → X → ℂ) (hf : ∀ j, MemLp (f j) ⊤ μ)
    {Φ : ℕ → Finset (Fin d → ℤ)} (hΦ : Dynamics.IsFolnerSeq Φ)
    {k : Fin ℓ} (hk : μ[f k | kroneckerSigmaAlgebra mX (T k) μ] =ᵐ[μ] 0) :
    Tendsto (fun N ↦ eLpNorm (fun x ↦ ((Φ N).card : ℂ)⁻¹ * ∑ n ∈ Φ N,
      ∏ j : Fin ℓ, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) 2 μ)
      atTop (𝓝 0) := by
  have hmain := frantzikinakisKuca_joint_ergodic_kronecker.{u} T hcomm hT hp0 hp_ind f hf hΦ
  refine hmain.congr fun N ↦ eLpNorm_congr_ae ?_
  have hkill : ∀ᵐ x ∂μ, ∀ n : Fin d → ℤ,
      μ[f k | kroneckerSigmaAlgebra mX (T k) μ]
        (((T k).toEquiv ^ MvPolynomial.eval n (p k)) x) = 0 :=
    ae_all_iff.mpr fun n ↦
      (measurePreserving_zpow_of_measurableEquiv (hT k)
        (MvPolynomial.eval n (p k))).quasiMeasurePreserving.ae_eq_comp hk
  filter_upwards [hkill] with x hx
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (∏ j : Fin ℓ, μ[f j | kroneckerSigmaAlgebra mX (T j) μ]
      (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) = 0 from
    Finset.prod_eq_zero (Finset.mem_univ k) (hx n), sub_zero]

private lemma ae_norm_le_toReal_eLpNorm_top {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f ⊤ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ⊤ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable, ← ofReal_norm] at hx
  simpa [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hx

private lemma memLp_top_condExp {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ mX) {f : X → ℂ}
    (hf : MemLp f ⊤ μ) : MemLp (μ[f | m]) ⊤ μ := by
  let C : ℝ := (eLpNorm f ⊤ μ).toReal
  have hC : ∀ᵐ x ∂μ, f x ∈ Metric.closedBall (0 : ℂ) C :=
    (@ae_norm_le_toReal_eLpNorm_top _ mX μ f hf).mono fun x hx ↦ by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hmem := Convex.condExp_mem hm (hf.integrable le_top) Metric.isClosed_closedBall
    (convex_closedBall (0 : ℂ) C) hC
  refine memLp_top_of_bound (integrable_condExp : Integrable (μ[f | m]) μ).aestronglyMeasurable
    C ?_
  filter_upwards [hmem] with x hx
  simpa only [Metric.mem_closedBall, dist_zero_right] using hx

private lemma condExp_sub_condExp_ae_eq_zero {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {m : MeasurableSpace X} (hm : m ≤ mX) {f : X → ℂ}
    (hf : MemLp f ⊤ μ) : μ[fun x ↦ f x - μ[f | m] x | m] =ᵐ[μ] 0 := by
  have : SigmaFinite (μ.trim hm) := (isFiniteMeasure_trim hm).toSigmaFinite
  have hsub := condExp_sub (hf.integrable le_top) (integrable_condExp : Integrable (μ[f | m]) μ) m
  have hcc : μ[μ[f | m] | m] =ᵐ[μ] μ[f | m] :=
    condExp_of_aestronglyMeasurable' hm stronglyMeasurable_condExp.aestronglyMeasurable
      integrable_condExp
  filter_upwards [hsub, hcc] with x hx1 hx2
  simp only [Pi.zero_apply]
  change μ[f - μ[f | m] | m] x = 0
  rw [hx1, Pi.sub_apply, hx2, sub_self]

private lemma memLp_top_finsetProd {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {ι : Type*} (s : Finset ι) {g : ι → X → ℂ}
    (hg : ∀ i ∈ s, MemLp (g i) ⊤ μ) : MemLp (fun x ↦ ∏ i ∈ s, g i x) ⊤ μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using memLp_const (1 : ℂ)
  | insert a s ha ih =>
    have ha_mem := hg a (Finset.mem_insert_self a s)
    have hs_mem := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hm : AEStronglyMeasurable (fun x ↦ ∏ i ∈ insert a s, g i x) μ := by
      simp_rw [Finset.prod_insert ha]
      exact ha_mem.aestronglyMeasurable.mul hs_mem.aestronglyMeasurable
    refine memLp_top_of_bound hm
      ((eLpNorm (g a) ⊤ μ).toReal * (eLpNorm (fun x ↦ ∏ i ∈ s, g i x) ⊤ μ).toReal) ?_
    filter_upwards [ae_norm_le_toReal_eLpNorm_top ha_mem,
      ae_norm_le_toReal_eLpNorm_top hs_mem] with x hx1 hx2
    rw [Finset.prod_insert ha, norm_mul]
    exact mul_le_mul hx1 hx2 (norm_nonneg _) ENNReal.toReal_nonneg

private lemma memLp_top_prod_conj {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℂ} (hg : MemLp g ⊤ μ) :
    MemLp (fun p : X × X ↦ g p.1 * conj (g p.2)) ⊤ (μ.prod μ) := by
  have hm : AEStronglyMeasurable (fun p : X × X ↦ g p.1 * conj (g p.2)) (μ.prod μ) :=
    hg.aestronglyMeasurable.comp_fst.mul
      (Complex.conjCLE.toContinuousLinearMap.comp_memLp' hg).aestronglyMeasurable.comp_snd
  refine memLp_top_of_bound hm ((eLpNorm g ⊤ μ).toReal * (eLpNorm g ⊤ μ).toReal) ?_
  have hb := ae_norm_le_toReal_eLpNorm_top hg
  filter_upwards [(Measure.quasiMeasurePreserving_fst (β := X) (ν := μ)).tendsto_ae.eventually hb,
    (Measure.quasiMeasurePreserving_snd (α := X) (μ := μ)).tendsto_ae.eventually hb]
    with p hp1 hp2
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul hp1 hp2 (norm_nonneg _) ENNReal.toReal_nonneg

private lemma prodCongr_pow_apply {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℕ)
    (p : X × X) :
    (((T.prodCongr T).toEquiv ^ n) p) = ((T.toEquiv ^ n) p.1, (T.toEquiv ^ n) p.2) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih p, pow_succ', Equiv.Perm.mul_apply]
    rfl

private lemma prodCongr_zpow_apply {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (m : ℤ)
    (p : X × X) :
    (((T.prodCongr T).toEquiv ^ m) p) = ((T.toEquiv ^ m) p.1, (T.toEquiv ^ m) p.2) := by
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact prodCongr_pow_apply T n p
  | negSucc n =>
    simp only [zpow_negSucc, ← inv_pow]
    have hinv : (T.prodCongr T).toEquiv⁻¹ = (T.symm.prodCongr T.symm).toEquiv := by
      ext ⟨x, y⟩ <;> rfl
    rw [hinv, show T.toEquiv⁻¹ = T.symm.toEquiv from rfl]
    exact prodCongr_pow_apply T.symm (n + 1) p

private lemma prod_sub_prod_fin {R : Type*} [CommRing R] :
    ∀ {ℓ : ℕ} (a b : Fin ℓ → R),
      (∏ j : Fin ℓ, a j) - ∏ j : Fin ℓ, b j =
        ∑ k : Fin ℓ, ∏ j : Fin ℓ, (if j < k then b j else if j = k then a k - b k else a j)
  | 0, a, b => by simp
  | ℓ + 1, a, b => by
    have ih := prod_sub_prod_fin (fun j : Fin ℓ ↦ a j.succ) (fun j : Fin ℓ ↦ b j.succ)
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hhead : ∏ j : Fin (ℓ + 1),
        (if j < 0 then b j else if j = 0 then a 0 - b 0 else a j) =
        (a 0 - b 0) * ∏ j : Fin ℓ, a j.succ := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.not_lt_zero, ↓reduceIte, Fin.succ_ne_zero]
    have htail : ∀ k : Fin ℓ,
        ∏ j : Fin (ℓ + 1), (if j < k.succ then b j else if j = k.succ then a k.succ - b k.succ
          else a j) =
        b 0 * ∏ j : Fin ℓ,
          (if j < k then b j.succ else if j = k then a k.succ - b k.succ else a j.succ) := by
      intro k
      rw [Fin.prod_univ_succ]
      simp only [Fin.succ_pos k, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [Fin.succ_lt_succ_iff, Fin.succ_inj]
    rw [hhead, Finset.sum_congr rfl fun k _ ↦ htail k, ← Finset.mul_sum, ← ih]
    ring

@[megatheorem_corollary]
private lemma frantzikinakisKuca_cor_l1_avg_single {d ℓ : ℕ}
    {X : Type u} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (T : Fin ℓ → X ≃ᵐ X) (hcomm : ∀ i j x, T i (T j x) = T j (T i x))
    (hT : ∀ i, MeasurePreserving (T i) μ μ)
    {p : Fin ℓ → MvPolynomial (Fin d) ℤ}
    (hp0 : ∀ j, MvPolynomial.eval 0 (p j) = 0)
    (hp_ind : LinearIndependent ℚ fun j : Fin ℓ ↦
      MvPolynomial.map (Int.castRingHom ℚ) (p j))
    (f₀ : X → ℂ) (hf₀ : MemLp f₀ ⊤ μ)
    (h : Fin ℓ → X → ℂ) (hh : ∀ j, MemLp (h j) ⊤ μ)
    {k : Fin ℓ} (hk : μ[h k | kroneckerSigmaAlgebra mX (T k) μ] =ᵐ[μ] 0)
    {Φ : ℕ → Finset (Fin d → ℤ)} (hΦ : Dynamics.IsFolnerSeq Φ) :
    Tendsto (fun N ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
      ‖∫ x, f₀ x * (∏ j : Fin ℓ, h j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ‖)
      atTop (𝓝 0) := by
  let S : Fin ℓ → (X × X) ≃ᵐ (X × X) := fun j ↦ (T j).prodCongr (T j)
  have hScomm : ∀ i j z, S i (S j z) = S j (S i z) := fun i j ⟨x, y⟩ ↦ by
    ext <;> exact hcomm i j _
  have hST : ∀ i, MeasurePreserving (S i) (μ.prod μ) (μ.prod μ) :=
    fun i ↦ (hT i).prod (hT i)
  let F₀ : X × X → ℂ := fun q ↦ f₀ q.1 * conj (f₀ q.2)
  let H : Fin ℓ → X × X → ℂ := fun j q ↦ h j q.1 * conj (h j q.2)
  have hF₀_mem : MemLp F₀ ⊤ (μ.prod μ) := memLp_top_prod_conj hf₀
  have hH_mem : ∀ j, MemLp (H j) ⊤ (μ.prod μ) := fun j ↦ memLp_top_prod_conj (hh j)
  have hHk_map : (μ.prod μ)[H k |
      kroneckerSigmaAlgebra inferInstance (Prod.map (T k) (T k)) (μ.prod μ)] =ᵐ[μ.prod μ] 0 :=
    condExp_kroneckerSigmaAlgebra_prod_mul_conj_ae_eq_zero (hT k) ((hh k).mono_exponent le_top) hk
  have hHk : (μ.prod μ)[H k | kroneckerSigmaAlgebra inferInstance (S k) (μ.prod μ)]
      =ᵐ[μ.prod μ] 0 := by
    rwa [show (⇑(S k)) = Prod.map (T k) (T k) from rfl]
  have hL2 := frantzikinakisKuca_single_condExp_zero_tendsto.{u}
    S hScomm hST hp0 hp_ind H hH_mem hΦ hHk
  let A (N : ℕ) (z : X × X) : ℂ := ((Φ N).card : ℂ)⁻¹ * ∑ n ∈ Φ N,
    ∏ j : Fin ℓ, H j (((S j).toEquiv ^ MvPolynomial.eval n (p j)) z)
  have hA_mem (N : ℕ) : MemLp (A N) ⊤ (μ.prod μ) := by
    have hsum : ∀ n ∈ Φ N, MemLp (fun z : X × X ↦
        ∏ j : Fin ℓ, H j (((S j).toEquiv ^ MvPolynomial.eval n (p j)) z)) ⊤ (μ.prod μ) :=
      fun n _ ↦ memLp_top_finsetProd Finset.univ fun j _ ↦
        (hH_mem j).comp_measurePreserving
          (measurePreserving_zpow_of_measurableEquiv (hST j) (MvPolynomial.eval n (p j)))
    simpa [A, Finset.sum_apply] using
      (memLp_finsetSum' (Φ N) hsum).const_mul (((Φ N).card : ℂ)⁻¹)
  have hF₀star2 : MemLp (starRingEnd ℂ ∘ F₀) 2 (μ.prod μ) :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hF₀_mem.mono_exponent le_top)
  have hint_eq (N : ℕ) :
      ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
        ‖∫ x, f₀ x * (∏ j : Fin ℓ, h j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ‖ ^ 2 =
        (∫ z, F₀ z * A N z ∂(μ.prod μ)).re := by
    have hterm (n : Fin d → ℤ) :
        ((‖∫ x, f₀ x * (∏ j : Fin ℓ, h j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ‖ ^ 2 :
            ℝ) : ℂ) =
          ∫ z, F₀ z * (∏ j : Fin ℓ, H j (((S j).toEquiv ^ MvPolynomial.eval n (p j)) z))
            ∂(μ.prod μ) := by
      let u : X → ℂ := fun x ↦
        f₀ x * ∏ j : Fin ℓ, h j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)
      have hu_prod : ∀ q : X × X,
          u q.1 * conj (u q.2) =
            F₀ q * ∏ j : Fin ℓ, H j (((S j).toEquiv ^ MvPolynomial.eval n (p j)) q) := by
        intro q
        simp only [u, F₀, H, S, prodCongr_zpow_apply, map_mul, map_prod]
        rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      calc ((‖∫ x, u x ∂μ‖ ^ 2 : ℝ) : ℂ)
          = ((‖∫ x, u x ∂μ‖ : ℂ) ^ 2) := by push_cast; rfl
        _ = (∫ x, u x ∂μ) * conj (∫ y, u y ∂μ) := (Complex.mul_conj' (∫ x, u x ∂μ)).symm
        _ = (∫ x, u x ∂μ) * (∫ y, conj (u y) ∂μ) := by rw [integral_conj]
        _ = ∫ q : X × X, u q.1 * conj (u q.2) ∂(μ.prod μ) :=
            (integral_prod_mul u (fun y ↦ conj (u y))).symm
        _ = ∫ q : X × X, F₀ q * ∏ j : Fin ℓ, H j (((S j).toEquiv ^ MvPolynomial.eval n (p j)) q)
            ∂(μ.prod μ) := integral_congr_ae (Eventually.of_forall hu_prod)
    have hsum_int :
        ((((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
          ‖∫ x, f₀ x * (∏ j : Fin ℓ, h j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x))
            ∂μ‖ ^ 2 : ℝ) : ℂ) =
          ∫ z, F₀ z * A N z ∂(μ.prod μ) := by
      have hterm_int : ∀ n ∈ Φ N, Integrable (fun z : X × X ↦
          F₀ z * ∏ j : Fin ℓ, H j (((S j).toEquiv ^ MvPolynomial.eval n (p j)) z)) (μ.prod μ) :=
        fun n _ ↦ ((hF₀_mem.mul (memLp_top_finsetProd Finset.univ fun j _ ↦
          (hH_mem j).comp_measurePreserving
            (measurePreserving_zpow_of_measurableEquiv (hST j)
              (MvPolynomial.eval n (p j))))).integrable le_top)
      rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
      simp_rw [hterm]
      rw [← integral_finsetSum _ hterm_int, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only [A]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    simpa only [Complex.ofReal_re] using congrArg Complex.re hsum_int
  have hsq_bound (N : ℕ) :
      ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
        ‖∫ x, f₀ x * (∏ j : Fin ℓ, h j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ‖ ^ 2 ≤
        ‖hF₀star2.toLp (starRingEnd ℂ ∘ F₀)‖ * (eLpNorm (A N) 2 (μ.prod μ)).toReal := by
    have hle_re : (∫ z, F₀ z * A N z ∂(μ.prod μ)).re ≤ ‖∫ z, F₀ z * A N z ∂(μ.prod μ)‖ :=
      (Complex.abs_re_le_norm _).trans' (le_abs_self _)
    have hA2 : MemLp (A N) 2 (μ.prod μ) := (hA_mem N).mono_exponent le_top
    have hinner : ⟪hF₀star2.toLp (starRingEnd ℂ ∘ F₀), hA2.toLp (A N)⟫_ℂ =
        ∫ z, F₀ z * A N z ∂(μ.prod μ) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hF₀star2.coeFn_toLp, hA2.coeFn_toLp] with z hz1 hz2
      rw [hz1, hz2, Function.comp_apply, RCLike.inner_apply, starRingEnd_self_apply, mul_comm]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (hF₀star2.toLp (starRingEnd ℂ ∘ F₀)) (hA2.toLp (A N))
    have hnormA : ‖hA2.toLp (A N)‖ = (eLpNorm (A N) 2 (μ.prod μ)).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae hA2.coeFn_toLp]
    rw [hint_eq N]
    exact hle_re.trans ((hinner ▸ hcs).trans_eq (by rw [hnormA]))
  have hrhs_tend : Tendsto
      (fun N ↦ ‖hF₀star2.toLp (starRingEnd ℂ ∘ F₀)‖ * (eLpNorm (A N) 2 (μ.prod μ)).toReal)
      atTop (𝓝 0) := by
    have htoReal : Tendsto (fun N ↦ (eLpNorm (A N) 2 (μ.prod μ)).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero, A] using
        ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hL2)
    simpa only [mul_zero] using htoReal.const_mul ‖hF₀star2.toLp (starRingEnd ℂ ∘ F₀)‖
  have hsq_tend : Tendsto (fun N ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
      ‖∫ x, f₀ x * (∏ j : Fin ℓ, h j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ‖ ^ 2)
      atTop (𝓝 0) :=
    squeeze_zero (fun N ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hsq_bound hrhs_tend
  have hsqrt_tend : Tendsto (fun N ↦ Real.sqrt (((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
      ‖∫ x, f₀ x * (∏ j : Fin ℓ, h j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ‖ ^ 2))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  refine squeeze_zero (fun N ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (fun N ↦ ?_) hsqrt_tend
  have hpos : (0 : ℝ) < ((Φ N).card : ℝ) := Nat.cast_pos.mpr (hΦ.card_pos N)
  have hnn : 0 ≤ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
      ‖∫ x, f₀ x * (∏ j : Fin ℓ, h j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ‖ :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Φ N)
    (fun n ↦ ‖∫ x, f₀ x * (∏ j : Fin ℓ, h j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ‖)
    (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
  have hsq : (((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
      ‖∫ x, f₀ x * (∏ j : Fin ℓ, h j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ‖) ^ 2 ≤
      ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
      ‖∫ x, f₀ x * (∏ j : Fin ℓ, h j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ‖ ^ 2 := by
    calc _ ≤ (((Φ N).card : ℝ)⁻¹ ^ 2) *
          ((∑ n ∈ Φ N, ‖∫ x, f₀ x *
            (∏ j : Fin ℓ, h j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ‖ ^ 2) *
            ((Φ N).card : ℝ)) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (((Φ N).card : ℝ)⁻¹ * ((Φ N).card : ℝ)) *
          (((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N, ‖∫ x, f₀ x *
            (∏ j : Fin ℓ, h j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ‖ ^ 2) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hpos.ne', one_mul]
  exact (Real.sqrt_sq hnn).symm.trans_le (Real.sqrt_le_sqrt hsq)

/-- **Følner-averaged $L^1$ joint correlation control by Kronecker factors**: for bounded
observables `f₀` and `f : Fin ℓ → X → ℂ`, replacing every `f j` by its conditional expectation onto
`kroneckerSigmaAlgebra mX (T j) μ` changes the joint correlation integral by `o(1)` in Cesàro
$L^1$ Følner average. -/
@[megatheorem_corollary]
theorem frantzikinakisKuca_cor_l1_avg {d ℓ : ℕ}
    {X : Type u} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (T : Fin ℓ → X ≃ᵐ X) (hcomm : ∀ i j x, T i (T j x) = T j (T i x))
    (hT : ∀ i, MeasurePreserving (T i) μ μ)
    {p : Fin ℓ → MvPolynomial (Fin d) ℤ}
    (hp0 : ∀ j, MvPolynomial.eval 0 (p j) = 0)
    (hp_ind : LinearIndependent ℚ fun j : Fin ℓ ↦
      MvPolynomial.map (Int.castRingHom ℚ) (p j))
    (f₀ : X → ℂ) (hf₀ : MemLp f₀ ⊤ μ)
    (f : Fin ℓ → X → ℂ) (hf : ∀ j, MemLp (f j) ⊤ μ)
    {Φ : ℕ → Finset (Fin d → ℤ)} (hΦ : Dynamics.IsFolnerSeq Φ) :
    Tendsto (fun N ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
      ‖∫ x, f₀ x * (∏ j : Fin ℓ, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ -
        ∫ x, f₀ x * (∏ j : Fin ℓ,
          μ[f j | kroneckerSigmaAlgebra mX (T j) μ]
            (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ‖)
      atTop (𝓝 0) := by
  let K : Fin ℓ → X → ℂ := fun j ↦ μ[f j | kroneckerSigmaAlgebra mX (T j) μ]
  have hK : ∀ j, MemLp (K j) ⊤ μ :=
    fun j ↦ memLp_top_condExp (kroneckerSigmaAlgebra_le mX (T j) μ) (hf j)
  let h : Fin ℓ → Fin ℓ → X → ℂ :=
    fun k j ↦ if j < k then K j else if j = k then (fun x ↦ f k x - K k x) else f j
  have hh_mem : ∀ k j, MemLp (h k j) ⊤ μ := fun k j ↦ by
    dsimp only [h]
    split_ifs
    · exact hK j
    · exact (hf k).sub (hK k)
    · exact hf j
  have hh_zero : ∀ k : Fin ℓ,
      μ[h k k | kroneckerSigmaAlgebra mX (T k) μ] =ᵐ[μ] 0 := fun k ↦ by
    have hk_eq : h k k = fun x ↦ f k x - K k x := by simp [h]
    rw [hk_eq]
    exact condExp_sub_condExp_ae_eq_zero (kroneckerSigmaAlgebra_le mX (T k) μ) (hf k)
  have hterm_le (n : Fin d → ℤ) :
      ‖∫ x, f₀ x * (∏ j : Fin ℓ, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ -
        ∫ x, f₀ x * (∏ j : Fin ℓ, K j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ‖ ≤
        ∑ k : Fin ℓ, ‖∫ x, f₀ x *
          (∏ j : Fin ℓ, h k j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ‖ := by
    have hf_int : Integrable (fun x ↦
        f₀ x * ∏ j : Fin ℓ, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) μ :=
      (hf₀.mul (memLp_top_finsetProd Finset.univ fun j _ ↦
        (hf j).comp_measurePreserving (measurePreserving_zpow_of_measurableEquiv (hT j)
          (MvPolynomial.eval n (p j))))).integrable le_top
    have hK_int : Integrable (fun x ↦
        f₀ x * ∏ j : Fin ℓ, K j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) μ :=
      (hf₀.mul (memLp_top_finsetProd Finset.univ fun j _ ↦
        (hK j).comp_measurePreserving (measurePreserving_zpow_of_measurableEquiv (hT j)
          (MvPolynomial.eval n (p j))))).integrable le_top
    have hh_int : ∀ k : Fin ℓ, Integrable (fun x ↦
        f₀ x * ∏ j : Fin ℓ, h k j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) μ :=
      fun k ↦ (hf₀.mul (memLp_top_finsetProd Finset.univ fun j _ ↦
        (hh_mem k j).comp_measurePreserving (measurePreserving_zpow_of_measurableEquiv (hT j)
          (MvPolynomial.eval n (p j))))).integrable le_top
    have htele_pt (x : X) :
        f₀ x * (∏ j : Fin ℓ, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) -
          f₀ x * (∏ j : Fin ℓ, K j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) =
          ∑ k : Fin ℓ,
            f₀ x * (∏ j : Fin ℓ, h k j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) := by
      rw [← mul_sub, prod_sub_prod_fin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [h]
      split_ifs with hjk hjeq <;> simp_all
    rw [← integral_sub hf_int hK_int, integral_congr_ae (Eventually.of_forall htele_pt),
      integral_finsetSum Finset.univ fun k _ ↦ hh_int k]
    exact norm_sum_le Finset.univ _
  have hsum_tend : Tendsto (fun N ↦ ∑ k : Fin ℓ, ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
      ‖∫ x, f₀ x * (∏ j : Fin ℓ, h k j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ‖)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun k _ ↦
      frantzikinakisKuca_cor_l1_avg_single.{u} T hcomm hT hp0 hp_ind f₀ hf₀ (h k)
        (hh_mem k) (hh_zero k) hΦ
  refine squeeze_zero (fun N ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (fun N ↦ ?_) hsum_tend
  calc ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
        ‖∫ x, f₀ x * (∏ j : Fin ℓ, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ -
          ∫ x, f₀ x * (∏ j : Fin ℓ, K j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ‖
      ≤ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N, ∑ k : Fin ℓ,
          ‖∫ x, f₀ x *
            (∏ j : Fin ℓ, h k j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hterm_le n)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ∑ k : Fin ℓ, ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
          ‖∫ x, f₀ x *
            (∏ j : Fin ℓ, h k j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ‖ := by
        rw [Finset.sum_comm, Finset.mul_sum]

/-- **Real-valued Følner-averaged $L^1$ joint correlation control by Kronecker factors**: for
bounded real observables `f₀` and `f : Fin ℓ → X → ℝ`, replacing every `f j` by its conditional
expectation onto `kroneckerSigmaAlgebra mX (T j) μ` changes the joint correlation integral by
`o(1)` in Cesàro $L^1$ Følner average. -/
@[megatheorem_corollary]
theorem frantzikinakisKuca_cor_real_l1_avg {d ℓ : ℕ}
    {X : Type u} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (T : Fin ℓ → X ≃ᵐ X) (hcomm : ∀ i j x, T i (T j x) = T j (T i x))
    (hT : ∀ i, MeasurePreserving (T i) μ μ)
    {p : Fin ℓ → MvPolynomial (Fin d) ℤ}
    (hp0 : ∀ j, MvPolynomial.eval 0 (p j) = 0)
    (hp_ind : LinearIndependent ℚ fun j : Fin ℓ ↦
      MvPolynomial.map (Int.castRingHom ℚ) (p j))
    (f₀ : X → ℝ) (hf₀ : MemLp f₀ ⊤ μ)
    (f : Fin ℓ → X → ℝ) (hf : ∀ j, MemLp (f j) ⊤ μ)
    {Φ : ℕ → Finset (Fin d → ℤ)} (hΦ : Dynamics.IsFolnerSeq Φ) :
    Tendsto (fun N ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
      |∫ x, f₀ x * (∏ j : Fin ℓ, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ -
        ∫ x, f₀ x * (∏ j : Fin ℓ,
          μ[f j | kroneckerSigmaAlgebra mX (T j) μ]
            (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ|)
      atTop (𝓝 0) := by
  let f₀c : X → ℂ := Complex.ofRealCLM ∘ f₀
  let fc : Fin ℓ → X → ℂ := fun j ↦ Complex.ofRealCLM ∘ f j
  have hf₀c : MemLp f₀c ⊤ μ := Complex.ofRealCLM.comp_memLp' hf₀
  have hfc : ∀ j, MemLp (fc j) ⊤ μ := fun j ↦ Complex.ofRealCLM.comp_memLp' (hf j)
  have hK : ∀ j, MemLp (μ[f j | kroneckerSigmaAlgebra mX (T j) μ]) ⊤ μ := fun j ↦
    (Complex.reCLM.comp_memLp' (memLp_top_condExp (kroneckerSigmaAlgebra_le mX (T j) μ)
      (hfc j))).ae_eq <| by
    filter_upwards [(Complex.ofRealCLM.comp_condExp_comm (m := kroneckerSigmaAlgebra mX (T j) μ)
      ((hf j).integrable le_top)).symm] with x hx
    change Complex.re (μ[fc j | kroneckerSigmaAlgebra mX (T j) μ] x) =
      μ[f j | kroneckerSigmaAlgebra mX (T j) μ] x
    rw [hx, Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_re]
  have hmain := frantzikinakisKuca_cor_l1_avg.{u} T hcomm hT hp0 hp_ind f₀c hf₀c fc hfc hΦ
  refine hmain.congr fun N ↦ congrArg _ <| Finset.sum_congr rfl fun n _ ↦ ?_
  have hre_f :
      ∫ x, f₀c x * ∏ j : Fin ℓ, fc j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x) ∂μ =
        ((∫ x, f₀ x * ∏ j : Fin ℓ, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x) ∂μ :
          ℝ) : ℂ) := by
    have hf_prod_mem : MemLp (fun x ↦
        f₀ x * ∏ j : Fin ℓ, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ⊤ μ := by
      have hprod : MemLp (fun x ↦ ∏ j : Fin ℓ,
          f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ⊤ μ := by
        have hcomp : MemLp (fun x ↦ ∏ j : Fin ℓ,
            fc j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ⊤ μ :=
          memLp_top_finsetProd Finset.univ fun j _ ↦
            (hfc j).comp_measurePreserving
              (measurePreserving_zpow_of_measurableEquiv (hT j) (MvPolynomial.eval n (p j)))
        exact (Complex.reCLM.comp_memLp' hcomp).ae_eq (Eventually.of_forall fun x ↦ by
          change Complex.re (∏ j : Fin ℓ,
            (f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x) : ℂ)) = _
          rw [← Complex.ofReal_prod, Complex.ofReal_re])
      exact hf₀.mul hprod
    rw [← Complex.ofRealCLM_apply,
      ← Complex.ofRealCLM.integral_comp_comm (hf_prod_mem.integrable le_top)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Function.comp_apply, Complex.ofRealCLM_apply, f₀c, fc]
    push_cast
    rfl
  have hre_K :
      ∫ x, f₀c x * ∏ j : Fin ℓ,
          μ[fc j | kroneckerSigmaAlgebra mX (T j) μ]
            (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x) ∂μ =
        ((∫ x, f₀ x * ∏ j : Fin ℓ,
          μ[f j | kroneckerSigmaAlgebra mX (T j) μ]
            (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x) ∂μ : ℝ) : ℂ) := by
    have hK_prod_mem : MemLp (fun x ↦ f₀ x * ∏ j : Fin ℓ,
        μ[f j | kroneckerSigmaAlgebra mX (T j) μ]
          (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ⊤ μ := by
      have hcomp : MemLp (fun x ↦ ∏ j : Fin ℓ,
          ((μ[f j | kroneckerSigmaAlgebra mX (T j) μ]
            (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x) : ℝ) : ℂ)) ⊤ μ :=
        memLp_top_finsetProd Finset.univ fun j _ ↦
          (Complex.ofRealCLM.comp_memLp' (hK j)).comp_measurePreserving
            (measurePreserving_zpow_of_measurableEquiv (hT j) (MvPolynomial.eval n (p j)))
      exact hf₀.mul ((Complex.reCLM.comp_memLp' hcomp).ae_eq (Eventually.of_forall fun x ↦ by
        change Complex.re (∏ j : Fin ℓ, _) = _
        rw [← Complex.ofReal_prod, Complex.ofReal_re]))
    have hae_comp : (fun x ↦ f₀c x * ∏ j : Fin ℓ,
        μ[fc j | kroneckerSigmaAlgebra mX (T j) μ]
          (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) =ᵐ[μ]
        fun x ↦ Complex.ofRealCLM (f₀ x * ∏ j : Fin ℓ,
          μ[f j | kroneckerSigmaAlgebra mX (T j) μ]
            (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) := by
      have hall : ∀ᵐ x ∂μ, ∀ j : Fin ℓ,
          μ[fc j | kroneckerSigmaAlgebra mX (T j) μ]
            (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x) =
            (μ[f j | kroneckerSigmaAlgebra mX (T j) μ]
              (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x) : ℂ) :=
        ae_all_iff.mpr fun j ↦
          (measurePreserving_zpow_of_measurableEquiv (hT j)
            (MvPolynomial.eval n (p j))).quasiMeasurePreserving.ae_eq_comp
              (Complex.ofRealCLM.comp_condExp_comm ((hf j).integrable le_top)).symm
      filter_upwards [hall] with x hx
      rw [Complex.ofRealCLM_apply]
      simp only [f₀c, Function.comp_apply, Complex.ofRealCLM_apply,
        Finset.prod_congr rfl fun j _ ↦ hx j]
      push_cast
      rfl
    rw [integral_congr_ae hae_comp,
      Complex.ofRealCLM.integral_comp_comm (hK_prod_mem.integrable le_top),
      Complex.ofRealCLM_apply]
  rw [hre_f, hre_K, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- **Indicator-set Følner-averaged $L^1$ joint recurrence control by Kronecker factors**: for
measurable sets `A : Fin (ℓ + 1) → Set X`, replacing each `1_{A (j.succ)}` by its conditional
expectation onto `kroneckerSigmaAlgebra mX (T j) μ` changes the joint intersection measure
`μ.real (A 0 ∩ ⋂ j, (T_j^{p_j(n)})⁻¹' A (j.succ))` by `o(1)` in Cesàro $L^1$ Følner average. -/
@[megatheorem_corollary]
theorem frantzikinakisKuca_cor_indicator_l1_avg {d ℓ : ℕ}
    {X : Type u} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (T : Fin ℓ → X ≃ᵐ X) (hcomm : ∀ i j x, T i (T j x) = T j (T i x))
    (hT : ∀ i, MeasurePreserving (T i) μ μ)
    {p : Fin ℓ → MvPolynomial (Fin d) ℤ}
    (hp0 : ∀ j, MvPolynomial.eval 0 (p j) = 0)
    (hp_ind : LinearIndependent ℚ fun j : Fin ℓ ↦
      MvPolynomial.map (Int.castRingHom ℚ) (p j))
    (A : Fin (ℓ + 1) → Set X) (hA : ∀ i, MeasurableSet (A i))
    {Φ : ℕ → Finset (Fin d → ℤ)} (hΦ : Dynamics.IsFolnerSeq Φ) :
    Tendsto (fun N ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
      |μ.real (A 0 ∩ ⋂ j : Fin ℓ,
          ((T j).toEquiv ^ MvPolynomial.eval n (p j)) ⁻¹' A j.succ) -
        ∫ x, (A 0).indicator (fun _ ↦ (1 : ℝ)) x * (∏ j : Fin ℓ,
          μ[(A j.succ).indicator (fun _ ↦ (1 : ℝ)) | kroneckerSigmaAlgebra mX (T j) μ]
            (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) ∂μ|)
      atTop (𝓝 0) := by
  let f₀ : X → ℝ := (A 0).indicator fun _ ↦ 1
  let f : Fin ℓ → X → ℝ := fun j ↦ (A j.succ).indicator fun _ ↦ 1
  have hf₀ : MemLp f₀ ⊤ μ := (memLp_const (1 : ℝ)).indicator (hA 0).nullMeasurableSet
  have hf : ∀ j, MemLp (f j) ⊤ μ :=
    fun j ↦ (memLp_const (1 : ℝ)).indicator (hA j.succ).nullMeasurableSet
  have hreal := frantzikinakisKuca_cor_real_l1_avg.{u} T hcomm hT hp0 hp_ind f₀ hf₀ f hf hΦ
  refine hreal.congr fun N ↦ congrArg _ <| Finset.sum_congr rfl fun n _ ↦ ?_
  have hS_meas : MeasurableSet
      (A 0 ∩ ⋂ j : Fin ℓ, ((T j).toEquiv ^ MvPolynomial.eval n (p j)) ⁻¹' A j.succ) :=
    (hA 0).inter <| MeasurableSet.iInter fun j ↦
      (measurable_zpow_measurableEquiv (T j) (MvPolynomial.eval n (p j))) (hA j.succ)
  have hind_eq : (fun x ↦ f₀ x * ∏ j : Fin ℓ,
      f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) =
      (A 0 ∩ ⋂ j : Fin ℓ, ((T j).toEquiv ^ MvPolynomial.eval n (p j)) ⁻¹' A j.succ).indicator
        fun _ ↦ (1 : ℝ) := by
    classical
    ext x
    by_cases hx0 : x ∈ A 0 <;>
      by_cases hxall : ∀ j : Fin ℓ, ((T j).toEquiv ^ MvPolynomial.eval n (p j)) x ∈ A j.succ
    · simp [f₀, f, hx0, hxall]
    · push Not at hxall
      obtain ⟨j₀, hj₀⟩ := hxall
      have hprod0 : ∏ j : Fin ℓ, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [f, hj₀])
      have hnotmem : x ∉ A 0 ∩ ⋂ j : Fin ℓ,
          ((T j).toEquiv ^ MvPolynomial.eval n (p j)) ⁻¹' A j.succ := by
        intro hmem
        exact hj₀ (Set.mem_iInter.mp hmem.2 j₀)
      simp [f₀, hprod0, hnotmem]
    · simp [f₀, hx0]
    · simp [f₀, hx0]
  rw [hind_eq, integral_indicator_const (1 : ℝ) hS_meas, smul_eq_mul, mul_one]

end JointErgodicityCorollaries

/-! ### 3. Unconditional Base Cases and Hypothesis-Sharpness Counterexamples -/

section BaseCasesAndSharpness

private lemma refl_zpow_apply {X : Type*} [MeasurableSpace X] (m : ℤ) (x : X) :
    ((MeasurableEquiv.refl X).toEquiv ^ m) x = x := by
  change ((1 : Equiv.Perm X) ^ m) x = x
  simp

/-- **Unconditional base case on `MeasurableEquiv.refl`**: on any probability space `(X, μ)`,
for the constant identity family `T := fun _ ↦ MeasurableEquiv.refl X`,
`kroneckerSigmaAlgebra mX id μ = mX`, so the `L²(μ)` norm of the Følner average difference
vanishes identically for all multivariate polynomials `p`, observables `f`, and `Φ`. -/
theorem frantzikinakisKuca_refl {d ℓ : ℕ}
    {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (p : Fin ℓ → MvPolynomial (Fin d) ℤ)
    (f : Fin ℓ → X → ℂ) (hf : ∀ j, MemLp (f j) ⊤ μ)
    (Φ : ℕ → Finset (Fin d → ℤ)) :
    let T : Fin ℓ → X ≃ᵐ X := fun _ ↦ MeasurableEquiv.refl X
    (∀ i j x, T i (T j x) = T j (T i x)) ∧
      (∀ i, MeasurePreserving (T i) μ μ) ∧
      (∀ N : ℕ, eLpNorm (fun x ↦ ((Φ N).card : ℂ)⁻¹ * ∑ n ∈ Φ N,
        ((∏ j : Fin ℓ, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) -
          ∏ j : Fin ℓ,
            μ[f j | kroneckerSigmaAlgebra mX (T j) μ]
              (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x))) 2 μ = 0) ∧
      Tendsto (fun N ↦ eLpNorm (fun x ↦ ((Φ N).card : ℂ)⁻¹ * ∑ n ∈ Φ N,
        ((∏ j : Fin ℓ, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) -
          ∏ j : Fin ℓ,
            μ[f j | kroneckerSigmaAlgebra mX (T j) μ]
              (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x))) 2 μ) atTop (𝓝 0) := by
  have hk_id : ∀ j : Fin ℓ,
      kroneckerSigmaAlgebra mX (MeasurableEquiv.refl X) μ = mX := fun _ ↦
    kroneckerSigmaAlgebra_id mX (IsProbabilityMeasure.ne_zero μ)
  have hcond : ∀ j : Fin ℓ,
      μ[f j | kroneckerSigmaAlgebra mX (MeasurableEquiv.refl X) μ] =ᵐ[μ] f j := fun j ↦ by
    rw [hk_id j]
    exact condExp_of_aestronglyMeasurable' le_rfl (hf j).aestronglyMeasurable
      ((hf j).integrable le_top)
  have hae : ∀ᵐ x ∂μ, ∀ j : Fin ℓ,
      μ[f j | kroneckerSigmaAlgebra mX (MeasurableEquiv.refl X) μ] x = f j x :=
    ae_all_iff.mpr hcond
  have hnorm0 : ∀ N : ℕ, eLpNorm (fun x ↦ ((Φ N).card : ℂ)⁻¹ * ∑ n ∈ Φ N,
      ((∏ j : Fin ℓ, f j (((MeasurableEquiv.refl X).toEquiv ^ MvPolynomial.eval n (p j)) x)) -
        ∏ j : Fin ℓ,
          μ[f j | kroneckerSigmaAlgebra mX (MeasurableEquiv.refl X) μ]
            (((MeasurableEquiv.refl X).toEquiv ^ MvPolynomial.eval n (p j)) x))) 2 μ = 0 :=
    fun N ↦ (eLpNorm_congr_ae <| by
      filter_upwards [hae] with x hx
      simp only [Pi.zero_apply]
      have hterm : ∀ n : Fin d → ℤ,
          (∏ j : Fin ℓ, f j (((MeasurableEquiv.refl X).toEquiv ^ MvPolynomial.eval n (p j)) x)) -
            ∏ j : Fin ℓ,
              μ[f j | kroneckerSigmaAlgebra mX (MeasurableEquiv.refl X) μ]
                (((MeasurableEquiv.refl X).toEquiv ^ MvPolynomial.eval n (p j)) x) = 0 :=
        fun n ↦ by
          simp only [refl_zpow_apply, Finset.prod_congr rfl fun j _ ↦ hx j, sub_self]
      rw [Finset.sum_congr rfl fun n _ ↦ hterm n, Finset.sum_const_zero, mul_zero]).trans
      eLpNorm_zero
  refine ⟨fun _ _ _ ↦ rfl, fun _ ↦ MeasurePreserving.id μ, hnorm0, ?_⟩
  simp_rw [hnorm0]
  exact tendsto_const_nhds

private lemma kroneckerSigmaAlgebra_zmodTwo_addRight :
    kroneckerSigmaAlgebra (inferInstance : MeasurableSpace (ZMod 2))
      (MeasurableEquiv.addRight (1 : ZMod 2)) (ZMod.uniformMeasure 2) =
      (inferInstance : MeasurableSpace (ZMod 2)) := by
  let S : ZMod 2 ≃ᵐ ZMod 2 := MeasurableEquiv.addRight (1 : ZMod 2)
  let φ : ZMod 2 → ℂ := fun x ↦ if x = 0 then 1 else -1
  have hφm : Measurable φ := measurable_of_countable _
  have hbdd : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C := ⟨1, fun x ↦ by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl <;> simp [φ]⟩
  have hφ_ne0 : ¬ (φ =ᵐ[ZMod.uniformMeasure 2] 0) := fun h0 ↦ by
    have hnull : (ZMod.uniformMeasure 2) {x | φ x ≠ 0} = 0 := ae_iff.mp h0
    have hmem : (0 : ZMod 2) ∈ {x | φ x ≠ 0} := by simp [φ]
    have hle := (ZMod.uniformMeasure_singleton 2 0).symm.le.trans
      (measure_mono (Set.singleton_subset_iff.mpr hmem))
    rw [hnull] at hle
    norm_num at hle
  have hφ_eig : IsKoopmanEigenfunction S (ZMod.uniformMeasure 2) (-1 : ℂ) φ :=
    isKoopmanEigenfunction_iff.mpr
      ⟨hφm.aestronglyMeasurable, hφ_ne0, Eventually.of_forall fun x ↦ by
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl <;>
          simp [φ, S, show (1 + 1 : ZMod 2) = 0 by decide]⟩
  have hmφ : @Measurable (ZMod 2) ℂ
      (kroneckerSigmaAlgebra inferInstance S (ZMod.uniformMeasure 2)) _ φ :=
    measurable_kroneckerSigmaAlgebra_of_isKoopmanEigenfunction hφm hbdd hφ_eig
  have h0m : MeasurableSet[kroneckerSigmaAlgebra inferInstance S (ZMod.uniformMeasure 2)]
      ({0} : Set (ZMod 2)) := by
    have heq : ({0} : Set (ZMod 2)) = φ ⁻¹' {1} := by
      ext x
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl <;> norm_num [φ]
    rw [heq]
    exact hmφ (measurableSet_singleton (1 : ℂ))
  have h1m : MeasurableSet[kroneckerSigmaAlgebra inferInstance S (ZMod.uniformMeasure 2)]
      ({1} : Set (ZMod 2)) := by
    have heq : ({1} : Set (ZMod 2)) = φ ⁻¹' {-1} := by
      ext x
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl <;> norm_num [φ]
    rw [heq]
    exact hmφ (measurableSet_singleton (-1 : ℂ))
  refine le_antisymm (kroneckerSigmaAlgebra_le _ _ _) fun s _ ↦ ?_
  by_cases h0 : (0 : ZMod 2) ∈ s <;> by_cases h1 : (1 : ZMod 2) ∈ s
  · have huniv : s = Set.univ := by
      ext x
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl <;> simp [h0, h1]
    rw [huniv]
    exact @MeasurableSet.univ _ (kroneckerSigmaAlgebra inferInstance S (ZMod.uniformMeasure 2))
  · have hsing : s = {0} := by
      ext x
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl <;> simp [h0, h1]
    rwa [hsing]
  · have hsing : s = {1} := by
      ext x
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl <;> simp [h0, h1]
    rwa [hsing]
  · have hemp : s = ∅ := by
      ext x
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl <;> simp [h0, h1]
    rw [hemp]
    exact @MeasurableSet.empty _ (kroneckerSigmaAlgebra inferInstance S (ZMod.uniformMeasure 2))

/-- **Unconditional non-identity base case on `ZMod 2`**: on `(ZMod 2, ZMod.uniformMeasure 2)`
with the non-identity swap `x ↦ x + 1`, the Kronecker sub-$\sigma$-algebra equals the full discrete
$\sigma$-algebra, so the `L²` norm of the Følner average difference vanishes identically for all
multivariate polynomials `p`, observables `f`, and `Φ`. -/
theorem frantzikinakisKuca_zmodTwo_swap {d ℓ : ℕ}
    (p : Fin ℓ → MvPolynomial (Fin d) ℤ)
    (f : Fin ℓ → ZMod 2 → ℂ)
    (Φ : ℕ → Finset (Fin d → ℤ)) :
    let T : Fin ℓ → ZMod 2 ≃ᵐ ZMod 2 := fun _ ↦ MeasurableEquiv.addRight (1 : ZMod 2)
    MeasurableEquiv.addRight (1 : ZMod 2) ≠ MeasurableEquiv.refl (ZMod 2) ∧
      (∀ i j x, T i (T j x) = T j (T i x)) ∧
      (∀ i, MeasurePreserving (T i) (ZMod.uniformMeasure 2) (ZMod.uniformMeasure 2)) ∧
      (∀ N : ℕ, eLpNorm (fun x ↦ ((Φ N).card : ℂ)⁻¹ * ∑ n ∈ Φ N,
        ((∏ j : Fin ℓ, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) -
          ∏ j : Fin ℓ,
            (ZMod.uniformMeasure 2)[f j |
                kroneckerSigmaAlgebra inferInstance (T j) (ZMod.uniformMeasure 2)]
              (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x))) 2 (ZMod.uniformMeasure 2) = 0) ∧
      Tendsto (fun N ↦ eLpNorm (fun x ↦ ((Φ N).card : ℂ)⁻¹ * ∑ n ∈ Φ N,
        ((∏ j : Fin ℓ, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) -
          ∏ j : Fin ℓ,
            (ZMod.uniformMeasure 2)[f j |
                kroneckerSigmaAlgebra inferInstance (T j) (ZMod.uniformMeasure 2)]
              (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x))) 2 (ZMod.uniformMeasure 2))
        atTop (𝓝 0) := by
  let S : ZMod 2 ≃ᵐ ZMod 2 := MeasurableEquiv.addRight (1 : ZMod 2)
  have hne : S ≠ MeasurableEquiv.refl (ZMod 2) := fun h ↦ by
    have h0 := DFunLike.congr_fun h 0
    dsimp [S] at h0
    revert h0
    decide
  have hcond : ∀ j : Fin ℓ,
      (ZMod.uniformMeasure 2)[f j |
        kroneckerSigmaAlgebra inferInstance S (ZMod.uniformMeasure 2)] =ᵐ[ZMod.uniformMeasure 2]
        f j := fun j ↦ by
    rw [kroneckerSigmaAlgebra_zmodTwo_addRight]
    have hm : MemLp (f j) ⊤ (ZMod.uniformMeasure 2) := MemLp.of_discrete
    exact condExp_of_aestronglyMeasurable' le_rfl hm.aestronglyMeasurable (hm.integrable le_top)
  have hnorm0 : ∀ N : ℕ, eLpNorm (fun x ↦ ((Φ N).card : ℂ)⁻¹ * ∑ n ∈ Φ N,
      ((∏ j : Fin ℓ, f j ((S.toEquiv ^ MvPolynomial.eval n (p j)) x)) -
        ∏ j : Fin ℓ,
          (ZMod.uniformMeasure 2)[f j |
              kroneckerSigmaAlgebra inferInstance S (ZMod.uniformMeasure 2)]
            ((S.toEquiv ^ MvPolynomial.eval n (p j)) x))) 2 (ZMod.uniformMeasure 2) = 0 :=
    fun N ↦ (eLpNorm_congr_ae <| by
      have hall : ∀ᵐ x ∂(ZMod.uniformMeasure 2), ∀ n ∈ Φ N, ∀ j : Fin ℓ,
          (ZMod.uniformMeasure 2)[f j |
            kroneckerSigmaAlgebra inferInstance S (ZMod.uniformMeasure 2)]
            ((S.toEquiv ^ MvPolynomial.eval n (p j)) x) =
            f j ((S.toEquiv ^ MvPolynomial.eval n (p j)) x) :=
        ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun _ ↦ ae_all_iff.mpr fun j ↦
          (measurePreserving_zpow_of_measurableEquiv (ZMod.measurePreserving_add_one 2)
            (MvPolynomial.eval n (p j))).quasiMeasurePreserving.ae_eq_comp (hcond j)
      filter_upwards [hall] with x hx
      simp only [Pi.zero_apply]
      have hsum0 : ∑ n ∈ Φ N,
          ((∏ j : Fin ℓ, f j ((S.toEquiv ^ MvPolynomial.eval n (p j)) x)) -
            ∏ j : Fin ℓ,
              (ZMod.uniformMeasure 2)[f j |
                  kroneckerSigmaAlgebra inferInstance S (ZMod.uniformMeasure 2)]
                ((S.toEquiv ^ MvPolynomial.eval n (p j)) x)) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          rw [Finset.prod_congr rfl fun j _ ↦ hx n hn j, sub_self]
      rw [hsum0, mul_zero]).trans eLpNorm_zero
  dsimp only
  dsimp only [S] at hnorm0
  refine ⟨hne, fun _ _ _ ↦ rfl, fun _ ↦ ZMod.measurePreserving_add_one 2, hnorm0, ?_⟩
  simp_rw [hnorm0]
  exact tendsto_const_nhds

/-- Bilateral unit-index coordinate shift `s ↦ fun i ↦ s (i + 1)` on `ℤ → Bool`, packaged as a
bimeasurable equivalence `(ℤ → Bool) ≃ᵐ (ℤ → Bool)`. -/
@[expose] def bernoulliIntShiftEquiv : (ℤ → Bool) ≃ᵐ (ℤ → Bool) where
  toFun := coordShift (· + (1 : ℤ))
  invFun := coordShift (· + (-1 : ℤ))
  left_inv := fun s ↦ by
    ext i
    simp [coordShift_apply, add_assoc]
  right_inv := fun s ↦ by
    ext i
    simp [coordShift_apply, add_assoc]
  measurable_toFun := by exact measurable_coordShift (· + (1 : ℤ))
  measurable_invFun := by exact measurable_coordShift (· + (-1 : ℤ))

/-- Definitional expansion of `bernoulliIntShiftEquiv`. -/
theorem bernoulliIntShiftEquiv_def :
    ⇑bernoulliIntShiftEquiv = coordShift (· + (1 : ℤ)) := rfl

/-- Pointwise evaluation of `bernoulliIntShiftEquiv`. -/
@[simp, grind =]
theorem bernoulliIntShiftEquiv_apply (s : ℤ → Bool) :
    bernoulliIntShiftEquiv s = coordShift (· + (1 : ℤ)) s := rfl

private lemma int_nsmul_one_ne_zero (n : ℕ) (hn : n ≠ 0) : n • (1 : ℤ) ≠ 0 := by
  simpa only [nsmul_eq_mul, mul_one] using Nat.cast_ne_zero.mpr hn

private lemma measurable_bernoulliSign :
    Measurable (fun s : ℤ → Bool ↦ if s 0 then (1 : ℂ) else -1) := by
  have hset : {s : ℤ → Bool | s 0 = true} = (fun s : ℤ → Bool ↦ s 0) ⁻¹' {true} := rfl
  refine Measurable.ite ?_ measurable_const measurable_const
  rw [hset]
  exact (measurable_pi_apply (X := fun _ : ℤ ↦ Bool) (0 : ℤ)) (measurableSet_singleton true)

private lemma memLp_top_bernoulliSign (μ : Measure (ℤ → Bool)) :
    MemLp (fun s : ℤ → Bool ↦ if s 0 then (1 : ℂ) else -1) ⊤ μ :=
  memLp_top_of_bound measurable_bernoulliSign.aestronglyMeasurable 1 <|
    Eventually.of_forall fun s ↦ by cases h : s 0 <;> simp

private lemma condExp_bernoulliSign_eq_zero :
    let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
    let f : (ℤ → Bool) → ℂ := fun s ↦ if s 0 then 1 else -1
    μ[f | kroneckerSigmaAlgebra inferInstance bernoulliIntShiftEquiv μ] =ᵐ[μ] 0 := by
  let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
  let f : (ℤ → Bool) → ℂ := fun s ↦ if s 0 then 1 else -1
  have hsm : IsStronglyMixing bernoulliIntShiftEquiv μ :=
    isStronglyMixing_coordShift_add_infinitePi uniformBoolMeasure int_nsmul_one_ne_zero
  have hwm : IsWeaklyMixing bernoulliIntShiftEquiv μ := hsm.isWeaklyMixing
  have hmp : MeasurePreserving bernoulliIntShiftEquiv μ μ := hsm.measurePreserving
  have hf2 : MemLp f 2 μ := (memLp_top_bernoulliSign μ).mono_exponent le_top
  have hint0 : ∫ s, f s ∂μ = 0 := by
    have hmap : Measure.map (fun s : ℤ → Bool ↦ s 0) μ = uniformBoolMeasure :=
      Measure.infinitePi_map_eval (μ := fun _ : ℤ ↦ uniformBoolMeasure) 0
    have hint_map : ∫ s, f s ∂μ = ∫ b : Bool, (if b then (1 : ℂ) else -1) ∂uniformBoolMeasure := by
      rw [← hmap, integral_map
        (measurable_pi_apply (X := fun _ : ℤ ↦ Bool) (0 : ℤ)).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
    rw [hint_map, integral_fintype Integrable.of_finite]
    simp [measureReal_uniformBoolMeasure_singleton]
  have horth : hf2.toLp f ∈ (kroneckerSubspace bernoulliIntShiftEquiv μ hmp)ᗮ := by
    rw [mem_kroneckerSubspace_orthogonal_iff_forall_inner_eq_zero]
    intro c φ hφ
    rcases eq_or_ne φ 0 with rfl | hφ0
    · exact inner_zero_left _
    have hφ_eig := hmp.isKoopmanEigenfunction_of_koopman_smul hφ0 hφ
    obtain ⟨_, a, _, ha_const⟩ := hwm.eq_one_and_ae_eq_const_of_isKoopmanEigenfunction hφ_eig
    rw [L2.inner_def]
    have hae : (fun s ↦ inner ℂ (φ s) (hf2.toLp f s)) =ᵐ[μ] fun s ↦ conj a * f s := by
      filter_upwards [ha_const, hf2.coeFn_toLp] with s hs1 hs2
      rw [hs1, hs2, Function.const_apply, RCLike.inner_apply, mul_comm]
    rw [integral_congr_ae hae, integral_const_mul, hint0, mul_zero]
  exact (mem_kroneckerSubspace_orthogonal_iff_condExp_ae_eq_zero hmp hf2).mp horth

private lemma isFolnerSeq_intIntervalFinOne :
    Dynamics.IsFolnerSeq
      (fun N : ℕ ↦ (Finset.Ico (0 : ℤ) (N + 1)).image (fun k (_ : Fin 1) ↦ k)) := by
  let Φ : ℕ → Finset (Fin 1 → ℤ) :=
    fun N ↦ (Finset.Ico (0 : ℤ) (N + 1)).image (fun k (_ : Fin 1) ↦ k)
  let emb : ℤ → Fin 1 → ℤ := fun k _ ↦ k
  have hemb_inj : Function.Injective emb := fun k₁ k₂ h ↦ congrFun h 0
  rw [Dynamics.isFolnerSeq_def]
  refine ⟨fun N ↦ ⟨emb 0, Finset.mem_image.mpr ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩⟩,
    fun g ↦ ?_⟩
  let q : ℤ := g 0
  have hg_eq : g = emb q := by
    ext i
    rw [Fin.eq_zero i]
  have himg_eq (N : ℕ) :
      (Φ N).image (· - g) = ((Finset.Ico (0 : ℤ) (N + 1)).image (· - q)).image emb := by
    ext v
    simp only [Φ, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k - q, ⟨k, hk, rfl⟩, by ext i; simp [emb, hg_eq]⟩
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨emb k, ⟨k, hk, rfl⟩, by ext i; simp [emb, hg_eq]⟩
  have hcard_le (N : ℕ) :
      (Φ N ∆ (Φ N).image (· - g)).card ≤ 2 * q.natAbs := by
    rw [himg_eq N, ← Finset.image_symmDiff _ _ hemb_inj, Finset.card_image_of_injective _ hemb_inj]
    have himg_ico : (Finset.Ico (0 : ℤ) (N + 1)).image (· - q) =
        Finset.Ico (-q) ((N + 1 : ℤ) - q) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_Ico]
      exact ⟨fun ⟨k, hk, hkz⟩ ↦ by omega, fun hz ↦ ⟨z + q, by omega, by omega⟩⟩
    rw [himg_ico, Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    have hsub1 : Finset.Ico (0 : ℤ) (N + 1) \ Finset.Ico (-q) ((N + 1 : ℤ) - q) ⊆
        Finset.Ico (max 0 ((N + 1 : ℤ) - q)) (N + 1) ∪ Finset.Ico (0 : ℤ) (-q) := by
      intro z hz
      simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_union] at hz ⊢
      omega
    have hsub2 : Finset.Ico (-q) ((N + 1 : ℤ) - q) \ Finset.Ico (0 : ℤ) (N + 1) ⊆
        Finset.Ico (-q) 0 ∪ Finset.Ico (max (-q) (N + 1 : ℤ)) ((N + 1 : ℤ) - q) := by
      intro z hz
      simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_union] at hz ⊢
      omega
    have hc1 : (Finset.Ico (0 : ℤ) (N + 1) \ Finset.Ico (-q) ((N + 1 : ℤ) - q)).card ≤
        q.natAbs := by
      have h1 := (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
      simp only [Int.card_Ico] at h1
      omega
    have hc2 : (Finset.Ico (-q) ((N + 1 : ℤ) - q) \ Finset.Ico (0 : ℤ) (N + 1)).card ≤
        q.natAbs := by
      have h2 := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
      simp only [Int.card_Ico] at h2
      omega
    omega
  have hcard_eq (N : ℕ) : (Φ N).card = N + 1 := by
    rw [Finset.card_image_of_injective _ hemb_inj, Int.card_Ico]
    omega
  refine squeeze_zero (fun N ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun N ↦ ?_) (by
      simpa using (tendsto_const_nhds (x := ((2 * q.natAbs : ℕ) : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  rw [hcard_eq N]
  have hle : ((Φ N ∆ (Φ N).image (· - g)).card : ℝ) ≤ 2 * |(q : ℝ)| := by
    calc ((Φ N ∆ (Φ N).image (· - g)).card : ℝ)
        ≤ ((2 * q.natAbs : ℕ) : ℝ) := Nat.cast_le.mpr (hcard_le N)
      _ = 2 * |(q : ℝ)| := by simp
  push_cast
  exact div_le_div_of_nonneg_right hle (by positivity)

/-- **Sharpness of `LinearIndependent ℚ` in `frantzikinakisKuca_joint_ergodic_kronecker`**:
with `d = 1`, `ℓ = 2`, `p₀ = p₁ = MvPolynomial.X 0`, bilateral fair Bernoulli shift
`bernoulliIntShiftEquiv` (`coordShift (· + (1 : ℤ))`), alternating coordinate sign observable
`f j s := if s 0 then 1 else -1`, and the discrete Følner sequence `Ico 0 (N + 1)` lifted to
`Fin 1 → ℤ`, every hypothesis except linear independence holds, yet the `L²` norm of the Følner
average difference equals `1` for every `N : ℕ`. -/
theorem not_frantzikinakisKuca_of_not_linearIndependent :
    let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
    let T : Fin 2 → (ℤ → Bool) ≃ᵐ (ℤ → Bool) := fun _ ↦ bernoulliIntShiftEquiv
    let p : Fin 2 → MvPolynomial (Fin 1) ℤ := fun _ ↦ MvPolynomial.X 0
    let f : Fin 2 → (ℤ → Bool) → ℂ := fun _ s ↦ if s 0 then 1 else -1
    let Φ : ℕ → Finset (Fin 1 → ℤ) :=
      fun N ↦ (Finset.Ico (0 : ℤ) (N + 1)).image (fun k (_ : Fin 1) ↦ k)
    (∀ i j x, T i (T j x) = T j (T i x)) ∧
      (∀ i, MeasurePreserving (T i) μ μ) ∧
      (∀ j, MvPolynomial.eval 0 (p j) = 0) ∧
      ¬ LinearIndependent ℚ (fun j : Fin 2 ↦ MvPolynomial.map (Int.castRingHom ℚ) (p j)) ∧
      (∀ j, MemLp (f j) ⊤ μ) ∧
      Dynamics.IsFolnerSeq Φ ∧
      (∀ N : ℕ, eLpNorm (fun x ↦ ((Φ N).card : ℂ)⁻¹ * ∑ n ∈ Φ N,
        ((∏ j : Fin 2, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) -
          ∏ j : Fin 2,
            μ[f j | kroneckerSigmaAlgebra inferInstance (T j) μ]
              (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x))) 2 μ = 1) ∧
      ¬ Tendsto (fun N ↦ eLpNorm (fun x ↦ ((Φ N).card : ℂ)⁻¹ * ∑ n ∈ Φ N,
        ((∏ j : Fin 2, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) -
          ∏ j : Fin 2,
            μ[f j | kroneckerSigmaAlgebra inferInstance (T j) μ]
              (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x))) 2 μ) atTop (𝓝 0) := by
  let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
  let T : Fin 2 → (ℤ → Bool) ≃ᵐ (ℤ → Bool) := fun _ ↦ bernoulliIntShiftEquiv
  let p : Fin 2 → MvPolynomial (Fin 1) ℤ := fun _ ↦ MvPolynomial.X 0
  let f : Fin 2 → (ℤ → Bool) → ℂ := fun _ s ↦ if s 0 then 1 else -1
  let Φ : ℕ → Finset (Fin 1 → ℤ) :=
    fun N ↦ (Finset.Ico (0 : ℤ) (N + 1)).image (fun k (_ : Fin 1) ↦ k)
  have hmp : MeasurePreserving bernoulliIntShiftEquiv μ μ :=
    measurePreserving_coordShift_infinitePi uniformBoolMeasure (add_left_injective (1 : ℤ))
  have hf_mem : MemLp (fun s : ℤ → Bool ↦ if s 0 then (1 : ℂ) else -1) ⊤ μ :=
    memLp_top_bernoulliSign μ
  have hnot_ind :
      ¬ LinearIndependent ℚ (fun j : Fin 2 ↦ MvPolynomial.map (Int.castRingHom ℚ) (p j)) := by
    intro hli
    have heq := @hli (Finsupp.single 0 (1 : ℚ)) (Finsupp.single 1 (1 : ℚ)) (by simp [p])
    have h0 : (Finsupp.single (0 : Fin 2) (1 : ℚ)) 0 = (Finsupp.single (1 : Fin 2) (1 : ℚ)) 0 :=
      congrFun (congrArg DFunLike.coe heq) 0
    norm_num at h0
  have hFol := isFolnerSeq_intIntervalFinOne
  have hcond : μ[fun s : ℤ → Bool ↦ if s 0 then (1 : ℂ) else -1 |
      kroneckerSigmaAlgebra inferInstance bernoulliIntShiftEquiv μ] =ᵐ[μ] 0 :=
    condExp_bernoulliSign_eq_zero
  have hnorm1 : ∀ N : ℕ, eLpNorm (fun x ↦ ((Φ N).card : ℂ)⁻¹ * ∑ n ∈ Φ N,
      ((∏ j : Fin 2, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) -
        ∏ j : Fin 2,
          μ[f j | kroneckerSigmaAlgebra inferInstance (T j) μ]
            (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x))) 2 μ = 1 := fun N ↦ by
    have hall : ∀ᵐ x ∂μ, ∀ n ∈ Φ N,
        μ[f 0 | kroneckerSigmaAlgebra inferInstance bernoulliIntShiftEquiv μ]
          ((bernoulliIntShiftEquiv.toEquiv ^ MvPolynomial.eval n (p 0)) x) = 0 :=
      ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun _ ↦
        (measurePreserving_zpow_of_measurableEquiv hmp
          (MvPolynomial.eval n (p 0))).quasiMeasurePreserving.ae_eq_comp hcond
    have hae_one : (fun x ↦ ((Φ N).card : ℂ)⁻¹ * ∑ n ∈ Φ N,
        ((∏ j : Fin 2, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) -
          ∏ j : Fin 2,
            μ[f j | kroneckerSigmaAlgebra inferInstance (T j) μ]
              (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x))) =ᵐ[μ]
        fun _ ↦ (1 : ℂ) := by
      filter_upwards [hall] with x hx
      have hterm : ∀ n ∈ Φ N,
          ((∏ j : Fin 2, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) -
            ∏ j : Fin 2,
              μ[f j | kroneckerSigmaAlgebra inferInstance (T j) μ]
                (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) = (1 : ℂ) := fun n hn ↦ by
        rw [Fin.prod_univ_two, Fin.prod_univ_two]
        have hsq : ∀ y : ℤ → Bool, f 0 y * f 1 y = 1 := fun y ↦ by
          cases h : y 0 <;> simp [f, h]
        have hx0 := hx n hn
        simp only [T, p, hsq, hx0, zero_mul, sub_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hFol.card_pos N).ne')]
    rw [eLpNorm_congr_ae hae_one, eLpNorm_const (1 : ℂ) two_ne_zero
      (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow, mul_one, eNorm_one]
  refine ⟨fun _ _ _ ↦ rfl, fun _ ↦ hmp, fun _ ↦ by simp, hnot_ind, fun _ ↦ hf_mem, hFol,
    hnorm1, fun ht ↦ ?_⟩
  have h10 : (1 : ℝ≥0∞) = 0 := tendsto_nhds_unique
    ((tendsto_const_nhds (x := (1 : ℝ≥0∞))).congr fun N ↦ (hnorm1 N).symm) ht
  norm_num at h10

/-- **Sharpness of `Dynamics.IsFolnerSeq Φ` in `frantzikinakisKuca_joint_ergodic_kronecker`**:
with `d = 1`, `ℓ = 2`, linearly independent polynomials `p₀ = X 0` and `p₁ = (X 0) ^ 2` with
`eval 0 (p j) = 0`, bilateral fair Bernoulli shift `bernoulliIntShiftEquiv`, and alternating sign
observable `f j s := if s 0 then 1 else -1`, choosing the non-Følner singleton sequence
`Φ N := {fun _ ↦ 1}` makes every hypothesis except `IsFolnerSeq Φ` hold, yet the `L²` norm of the
average difference equals `1` for every `N : ℕ`. -/
theorem not_frantzikinakisKuca_of_not_isFolnerSeq :
    let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
    let T : Fin 2 → (ℤ → Bool) ≃ᵐ (ℤ → Bool) := fun _ ↦ bernoulliIntShiftEquiv
    let p : Fin 2 → MvPolynomial (Fin 1) ℤ := ![MvPolynomial.X 0, (MvPolynomial.X 0) ^ 2]
    let f : Fin 2 → (ℤ → Bool) → ℂ := fun _ s ↦ if s 0 then 1 else -1
    let Φ : ℕ → Finset (Fin 1 → ℤ) := fun _ ↦ {fun _ ↦ (1 : ℤ)}
    (∀ i j x, T i (T j x) = T j (T i x)) ∧
      (∀ i, MeasurePreserving (T i) μ μ) ∧
      (∀ j, MvPolynomial.eval 0 (p j) = 0) ∧
      LinearIndependent ℚ (fun j : Fin 2 ↦ MvPolynomial.map (Int.castRingHom ℚ) (p j)) ∧
      (∀ j, MemLp (f j) ⊤ μ) ∧
      ¬ Dynamics.IsFolnerSeq Φ ∧
      (∀ N : ℕ, eLpNorm (fun x ↦ ((Φ N).card : ℂ)⁻¹ * ∑ n ∈ Φ N,
        ((∏ j : Fin 2, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) -
          ∏ j : Fin 2,
            μ[f j | kroneckerSigmaAlgebra inferInstance (T j) μ]
              (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x))) 2 μ = 1) ∧
      ¬ Tendsto (fun N ↦ eLpNorm (fun x ↦ ((Φ N).card : ℂ)⁻¹ * ∑ n ∈ Φ N,
        ((∏ j : Fin 2, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) -
          ∏ j : Fin 2,
            μ[f j | kroneckerSigmaAlgebra inferInstance (T j) μ]
              (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x))) 2 μ) atTop (𝓝 0) := by
  let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
  let T : Fin 2 → (ℤ → Bool) ≃ᵐ (ℤ → Bool) := fun _ ↦ bernoulliIntShiftEquiv
  let p : Fin 2 → MvPolynomial (Fin 1) ℤ := ![MvPolynomial.X 0, (MvPolynomial.X 0) ^ 2]
  let f : Fin 2 → (ℤ → Bool) → ℂ := fun _ s ↦ if s 0 then 1 else -1
  let Φ : ℕ → Finset (Fin 1 → ℤ) := fun _ ↦ {fun _ ↦ (1 : ℤ)}
  have hmp : MeasurePreserving bernoulliIntShiftEquiv μ μ :=
    measurePreserving_coordShift_infinitePi uniformBoolMeasure (add_left_injective (1 : ℤ))
  have hf_mem : MemLp (fun s : ℤ → Bool ↦ if s 0 then (1 : ℂ) else -1) ⊤ μ :=
    memLp_top_bernoulliSign μ
  have hp0 : ∀ j : Fin 2, MvPolynomial.eval 0 (p j) = 0 := fun j ↦ by
    fin_cases j <;> simp [p]
  have hp_ind :
      LinearIndependent ℚ (fun j : Fin 2 ↦ MvPolynomial.map (Int.castRingHom ℚ) (p j)) := by
    rw [Fintype.linearIndependent_iffₛ]
    intro a b hab j
    have hev (t : ℚ) :
        a 0 * t + a 1 * t ^ 2 = b 0 * t + b 1 * t ^ 2 := by
      have hcon := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ t)) hab
      simpa [p, Fin.sum_univ_two, MvPolynomial.eval_add, MvPolynomial.eval_sum] using hcon
    have h1 := hev 1
    have hm1 := hev (-1)
    have ha0 : a 0 = b 0 := by linarith
    have ha1 : a 1 = b 1 := by linarith
    fin_cases j <;> assumption
  have hnot_fol : ¬ Dynamics.IsFolnerSeq Φ := by
    intro hfol
    let g : Fin 1 → ℤ := fun _ ↦ (1 : ℤ)
    have ht := hfol.tendsto_symmDiff_sub g
    have hconst : (fun N : ℕ ↦
        (((Φ N ∆ (Φ N).image (· - g)).card : ℝ) / ((Φ N).card : ℝ))) = fun _ ↦ (2 : ℝ) := by
      ext N
      have hne : g ≠ (0 : Fin 1 → ℤ) := fun h ↦ by
        have h0 := congrFun h 0
        norm_num [g] at h0
      have himg : (Φ N).image (· - g) = {0} := by
        simp [Φ, g]
      have hsd : Φ N ∆ (Φ N).image (· - g) = {g, 0} := by
        rw [himg]
        ext y
        dsimp only [Φ, g] at hne ⊢
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        by_cases hy0 : y = 0
        · simp [hy0, hne.symm]
        · simp [hy0]
      rw [hsd, Finset.card_pair hne, Finset.card_singleton]
      norm_num
    rw [hconst] at ht
    have h20 : (2 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (2 : ℝ))) ht
    norm_num at h20
  have hcond : μ[fun s : ℤ → Bool ↦ if s 0 then (1 : ℂ) else -1 |
      kroneckerSigmaAlgebra inferInstance bernoulliIntShiftEquiv μ] =ᵐ[μ] 0 :=
    condExp_bernoulliSign_eq_zero
  have hnorm1 : ∀ N : ℕ, eLpNorm (fun x ↦ ((Φ N).card : ℂ)⁻¹ * ∑ n ∈ Φ N,
      ((∏ j : Fin 2, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) -
        ∏ j : Fin 2,
          μ[f j | kroneckerSigmaAlgebra inferInstance (T j) μ]
            (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x))) 2 μ = 1 := fun N ↦ by
    have hev1 : MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : ℤ)) (p 0) = 1 := by simp [p]
    have hev2 : MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : ℤ)) (p 1) = 1 := by simp [p]
    have hall : ∀ᵐ x ∂μ,
        μ[f 0 | kroneckerSigmaAlgebra inferInstance bernoulliIntShiftEquiv μ]
          ((bernoulliIntShiftEquiv.toEquiv ^ (1 : ℤ)) x) = 0 :=
      (measurePreserving_zpow_of_measurableEquiv hmp 1).quasiMeasurePreserving.ae_eq_comp hcond
    have hae_one : (fun x ↦ ((Φ N).card : ℂ)⁻¹ * ∑ n ∈ Φ N,
        ((∏ j : Fin 2, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) -
          ∏ j : Fin 2,
            μ[f j | kroneckerSigmaAlgebra inferInstance (T j) μ]
              (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x))) =ᵐ[μ]
        fun _ ↦ (1 : ℂ) := by
      filter_upwards [hall] with x hx
      have hsq : ∀ y : ℤ → Bool, f 0 y * f 1 y = 1 := fun y ↦ by
        cases h : y 0 <;> simp [f, h]
      simp only [Φ, Finset.card_singleton, Nat.cast_one, inv_one, one_mul, Finset.sum_singleton,
        Fin.prod_univ_two, hev1, hev2, T, hsq, hx, zero_mul, sub_zero]
    rw [eLpNorm_congr_ae hae_one, eLpNorm_const (1 : ℂ) two_ne_zero
      (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow, mul_one, eNorm_one]
  refine ⟨fun _ _ _ ↦ rfl, fun _ ↦ hmp, hp0, hp_ind, fun _ ↦ hf_mem, hnot_fol, hnorm1,
    fun ht ↦ ?_⟩
  have h10 : (1 : ℝ≥0∞) = 0 := tendsto_nhds_unique
    ((tendsto_const_nhds (x := (1 : ℝ≥0∞))).congr fun N ↦ (hnorm1 N).symm) ht
  norm_num at h10

end BaseCasesAndSharpness

end PaperLib.MeasureTheory

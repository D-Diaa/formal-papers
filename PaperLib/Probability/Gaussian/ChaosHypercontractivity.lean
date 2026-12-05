/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Gaussian.ChaosDecoupling
public import PaperLib.Probability.LogSobolev.Hypercontractivity
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Malliavin.IsonormalChaos.PolynomialHypercontractivity
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Symmetrization, Contraction, and Hypercontractivity for Multilinear Chaos

Gaussian sign-symmetry and contraction, Rademacher–Gaussian comparison, independent-copy
symmetrization, Latała's conditional Gaussian $L^p$ reduction, polynomial realizations and Mehler
eigenfunction identities, sharp Nelson–Borell $L^p \to L^q$ hypercontractivity ($1 < p \le q$),
reverse Hölder ($0 < p \le 2$) and $L^1 \to L^q$ ($q \ge 1$) moment comparisons, Borell's upper
tail bound, and the Paley–Zygmund lower tail bound for homogeneous order-$d$ multilinear Gaussian
chaos. All results are proved unconditionally under standard Lean axioms.

## Main definitions and results

* `PaperLib.ProbabilityTheory.multilinearChaosPoly`, `PaperLib.ProbabilityTheory.decoupledChaosPoly`
* `measurePreserving_signMul_pi_gaussianReal`, `identDistrib_multilinearChaos_signMul`,
  `integral_convex_multilinearChaos_contraction`, `rpow_integral_multilinearChaos_contraction`,
  `integral_convex_decoupledMultilinearChaos_contraction`,
  `rpow_integral_decoupledMultilinearChaos_contraction`
* `measurePreserving_rademacher_mul_abs_gaussianReal`,
  `rpow_integral_rademacher_le_multilinearChaos_gaussian`,
  `rpow_integral_rademacher_le_decoupledMultilinearChaos_gaussian`,
  `rpow_integral_multilinearChaos_symmetrization`,
  `rpow_integral_decoupledMultilinearChaos_symmetrization`,
  `integral_abs_decoupledMultilinearChaos_succ_rpow`
* `stdGaussianMehler_multilinearChaos`, `stdGaussianMehler_decoupledMultilinearChaos`,
  `rpow_integral_multilinearChaos_hypercontractivity`,
  `rpow_integral_decoupledMultilinearChaos_hypercontractivity`,
  `rpow_integral_multilinearChaos_le_sqrt_factorial_frob`,
  `rpow_integral_decoupledMultilinearChaos_le_frob`,
  `HasLaw.rpow_integral_multilinearChaos_hypercontractivity`
* `rpow_integral_multilinearChaos_l2_le_lp`, `rpow_integral_multilinearChaos_l2_le_l1`,
  `rpow_integral_decoupledMultilinearChaos_l2_le_lp`, `rpow_integral_multilinearChaos_lq_le_l1`,
  `rpow_integral_decoupledMultilinearChaos_lq_le_l1`, `measureReal_multilinearChaos_tail_le`,
  `measureReal_decoupledMultilinearChaos_tail_le`, `measureReal_multilinearChaos_paleyZygmund_ge`

## References

* E. Nelson, *The free Markoff field*, J. Funct. Anal. 12 (1973), 211–227,
  doi:10.1016/0022-1236(73)90025-6.
* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Springer (1991),
  doi:10.1007/978-3-642-20212-4.
* S. Janson, *Gaussian Hilbert Spaces*, Cambridge Tracts in Math. 129 (1997),
  doi:10.1017/cbo9780511526169.
* V. H. de la Peña and E. Giné, *Decoupling*, Springer (1999), doi:10.1007/978-1-4612-0537-1.
* R. Latała, *Estimates of Moments and Tails of Gaussian Chaoses*, Ann. Probab. 34(6) (2006),
  2315–2331, doi:10.1214/009117906000000421.
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 0. Internal Product-Measure and Gaussian Moment Infrastructure -/

section Infrastructure

private lemma integrable_finset_sum {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset κ) {f : κ → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset κ) {f : κ → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private def piProdEquivPi (d : ℕ) (ι : Type*) : (Fin d × ι → ℝ) ≃ᵐ (Fin d → ι → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : (_ : Fin d) × ι ↦ ℝ)
    (Equiv.sigmaEquivProd (Fin d) ι).symm).trans
    (MeasurableEquiv.piCurry fun (_ : Fin d) (_ : ι) ↦ ℝ)

private lemma measurePreserving_piProdEquivPi {d : ℕ} {ι : Type*} [Fintype ι]
    (μ : Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving (piProdEquivPi d ι) (Measure.pi fun _ : Fin d × ι ↦ μ)
      (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ μ) := by
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : (_ : Fin d) × ι ↦ ℝ)
      (Equiv.sigmaEquivProd (Fin d) ι).symm)
      (Measure.pi fun _ : Fin d × ι ↦ μ) (Measure.pi fun _ : (_ : Fin d) × ι ↦ μ) := by
    simpa using MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : (_ : Fin d) × ι ↦ μ) (Equiv.sigmaEquivProd (Fin d) ι).symm
  exact (TauCeti.measurePreserving_piCurry (X := fun (_ : Fin d) (_ : ι) ↦ ℝ) (fun _ _ ↦ μ)).comp h1

private def flattenDecoupled {d : ℕ} {ι : Type*} (a : (Fin d → ι) → ℝ) :
    (Fin d → Fin d × ι) → ℝ :=
  fun k ↦ if ∀ r : Fin d, (k r).1 = r then a (fun r ↦ (k r).2) else 0

private lemma isZeroDiagonal_flattenDecoupled {d : ℕ} {ι : Type*} (a : (Fin d → ι) → ℝ) :
    IsZeroDiagonal (flattenDecoupled a) :=
  (isZeroDiagonal_def _).mpr fun k hk ↦ by
    simp only [flattenDecoupled]; split_ifs with h
    · exfalso; exact hk fun r s hrs ↦ by
        have h1 := congrArg Prod.fst hrs; rw [h r, h s] at h1; exact h1
    · rfl

private lemma multilinearChaos_flattenDecoupled {d : ℕ} {ι : Type*} [Fintype ι]
    (a : (Fin d → ι) → ℝ) (x : Fin d × ι → ℝ) :
    multilinearChaos (flattenDecoupled a) x =
      decoupledMultilinearChaos a (piProdEquivPi d ι x) := by
  classical simp only [multilinearChaos_apply, decoupledMultilinearChaos_apply]
  let emb : (Fin d → ι) ↪ (Fin d → Fin d × ι) :=
    ⟨fun i r ↦ (r, i r), fun _ _ hij ↦ funext fun r ↦ congrArg Prod.snd (congrFun hij r)⟩
  rw [show ∑ i : Fin d → ι, a i * ∏ r : Fin d, piProdEquivPi d ι x r (i r) =
      ∑ k ∈ Finset.univ.map emb, flattenDecoupled a k * ∏ r : Fin d, x (k r) by
    rw [Finset.sum_map]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change a i * ∏ r : Fin d, x (r, i r) =
      (if ∀ r : Fin d, r = r then a i else 0) * ∏ r : Fin d, x (r, i r); simp]
  symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
  have hnot : ¬ ∀ r : Fin d, (k r).1 = r := fun h ↦ hk <| Finset.mem_map.mpr
    ⟨fun r ↦ (k r).2, Finset.mem_univ _, funext fun r ↦ Prod.ext (h r).symm rfl⟩
  simp [flattenDecoupled, hnot]

private lemma measurePreserving_pi_map₂ {κ : Type*} [Fintype κ]
    {μ₁ μ₂ ν : Measure ℝ} [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite ν]
    {F : κ → ℝ × ℝ → ℝ} (hF : ∀ k, MeasurePreserving (F k) (μ₁.prod μ₂) ν) :
    MeasurePreserving (fun p : (κ → ℝ) × (κ → ℝ) ↦ fun k ↦ F k (p.1 k, p.2 k))
      ((Measure.pi fun _ : κ ↦ μ₁).prod (Measure.pi fun _ : κ ↦ μ₂))
      (Measure.pi fun _ : κ ↦ ν) := by
  let μp : Fin 2 → Measure ℝ := ![μ₁, μ₂]
  have _ : ∀ r : Fin 2, SigmaFinite (μp r) := fun r ↦ by fin_cases r <;> simpa [μp]
  let eSig : ((_ : Fin 2) × κ) ≃ ((_ : κ) × Fin 2) :=
    ⟨fun p ↦ ⟨p.2, p.1⟩, fun p ↦ ⟨p.2, p.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h_swap_sig : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : (_ : κ) × Fin 2 ↦ ℝ) eSig)
      (Measure.pi fun p : (_ : Fin 2) × κ ↦ μp p.1)
      (Measure.pi fun p : (_ : κ) × Fin 2 ↦ μp p.2) := by
    simpa [eSig] using MeasureTheory.measurePreserving_piCongrLeft
      (fun p : (_ : κ) × Fin 2 ↦ μp p.2) eSig
  have h_swap : MeasurePreserving (fun (g : Fin 2 → κ → ℝ) (k : κ) (r : Fin 2) ↦ g r k)
      (Measure.pi fun r : Fin 2 ↦ Measure.pi fun _ : κ ↦ μp r)
      (Measure.pi fun _ : κ ↦ Measure.pi fun r : Fin 2 ↦ μp r) :=
    ((TauCeti.measurePreserving_piCurry (X := fun (_ : κ) (_ : Fin 2) ↦ ℝ)
      (fun _ r ↦ μp r)).comp h_swap_sig).comp
      (TauCeti.measurePreserving_piCurry (X := fun (_ : Fin 2) (_ : κ) ↦ ℝ) (fun r _ ↦ μp r)).symm
  convert ((MeasureTheory.measurePreserving_pi _ _ fun k ↦ (hF k).comp
      (by simpa [μp] using MeasureTheory.measurePreserving_piFinTwo (α := fun _ : Fin 2 ↦ ℝ) μp)
    ).comp h_swap).comp (by
      simpa [μp] using (MeasureTheory.measurePreserving_piFinTwo
        (fun r : Fin 2 ↦ Measure.pi fun _ : κ ↦ μp r)).symm) using 1
  funext p k; simp

private lemma memLp_eval_pi_gaussianReal {κ : Type*} [Fintype κ] (k : κ)
    {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp (fun g : κ → ℝ ↦ g k) p (Measure.pi fun _ : κ ↦ gaussianReal 0 1) := by
  lift p to ℝ≥0 using hp
  exact (ProbabilityTheory.memLp_id_gaussianReal p).comp_measurePreserving
    (MeasureTheory.measurePreserving_eval _ k)

private lemma memLp_finset_prod_of_all_finite {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : Finset κ) {f : κ → Ω → ℝ}
    (hf : ∀ r ∈ s, ∀ q : ℝ≥0∞, q ≠ ⊤ → MemLp (f r) q μ) :
    ∀ p : ℝ≥0∞, p ≠ ⊤ → MemLp (fun ω ↦ ∏ r ∈ s, f r ω) p μ := by
  classical induction s using Finset.induction with
  | empty => intro _ _; simpa using memLp_const (1 : ℝ)
  | @insert a s ha ih =>
    intro p hp
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)
    have hmul : MemLp (fun ω ↦ f a ω * ∏ r ∈ s, f r ω) p μ := by
      by_cases hp0 : p = 0
      · subst hp0; exact memLp_zero_iff_aestronglyMeasurable.mpr
          ((hfa 1 (by simp)).aestronglyMeasurable.mul (hfs 1 (by simp)).aestronglyMeasurable)
      · have h2p : (2 * p : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (by simp) hp
        have _ : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
          rw [← two_mul, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← mul_assoc,
            ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
        exact (hfa (2 * p) h2p).fun_mul (hfs (2 * p) h2p)
    simpa [Finset.prod_insert ha] using hmul

private lemma integrable_abs_rpow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ |f ω| ^ p) μ := by
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
    hf.integrable_norm_rpow (by positivity) (by simp)

private lemma convexOn_abs_rpow {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x| ^ p) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ (Real.rpow_le_rpow (abs_nonneg _)
    (show |a • x + b • y| ≤ a * |x| + b * |y| from (abs_add_le _ _).trans_eq <| by
      simp only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]) (by linarith)).trans <|
    by simpa [smul_eq_mul] using (convexOn_rpow hp).2 (abs_nonneg x) (abs_nonneg y) ha hb hab⟩

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {T : α → β} (hT : MeasurePreserving T μ ν)
    {f : β → ℝ} (hf : AEStronglyMeasurable f ν) : ∫ x, f (T x) ∂μ = ∫ y, f y ∂ν := by
  have h := integral_map hT.measurable.aemeasurable (by rwa [hT.map_eq])
  rw [hT.map_eq] at h; exact h.symm

private lemma integral_eval_pi_gaussianReal_comp {κ : Type*} [Fintype κ] (k : κ)
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ g : κ → ℝ, f (g k) ∂(Measure.pi fun _ : κ ↦ gaussianReal 0 1) =
      ∫ x : ℝ, f x ∂gaussianReal 0 1 :=
  integral_comp_measurePreserving
    (MeasureTheory.measurePreserving_eval (fun _ : κ ↦ gaussianReal 0 1) k) hf.aestronglyMeasurable

private lemma integral_prod_coord_gaussian {d : ℕ} {κ : Type*} [Fintype κ]
    {f : Fin d → κ} (hf : Function.Injective f) (φ : Fin d → ℝ → ℝ) (hφ : ∀ r, Measurable (φ r)) :
    ∫ g : κ → ℝ, (∏ r : Fin d, φ r (g (f r))) ∂(Measure.pi fun _ : κ ↦ gaussianReal 0 1) =
      ∏ r : Fin d, ∫ x : ℝ, φ r x ∂gaussianReal 0 1 := by
  have hind : iIndepFun (fun r (g : κ → ℝ) ↦ φ r (g (f r)))
      (Measure.pi fun _ : κ ↦ gaussianReal 0 1) :=
    ((iIndepFun_pi (μ := fun _ : κ ↦ gaussianReal 0 1) (X := fun _ (x : ℝ) ↦ x)
      fun _ ↦ aemeasurable_id).precomp hf).comp φ hφ
  rw [hind.integral_fun_prod_eq_prod_integral fun r ↦
    ((hφ r).comp (measurable_pi_apply (f r))).aestronglyMeasurable]
  exact Finset.prod_congr rfl fun r _ ↦ integral_eval_pi_gaussianReal_comp (f r) (hφ r)

private lemma integral_affine_gaussianReal (c b : ℝ) :
    ∫ x : ℝ, (c + b * x) ∂gaussianReal 0 1 = c := by
  have hint_id : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
  rw [integral_add (integrable_const _) (hint_id.const_mul _),
    integral_const, integral_const_mul, integral_id_gaussianReal]; simp

private lemma integral_convex_le_of_prod_mean {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {Φ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ Φ) (hcont : Continuous Φ)
    {F : Ω₁ × Ω₂ → ℝ} {G : Ω₁ → ℝ} (hF_int : ∀ x, Integrable (fun y ↦ F (x, y)) μ₂)
    (hmean : ∀ x, ∫ y, F (x, y) ∂μ₂ = G x)
    (hprod : Integrable (fun q : Ω₁ × Ω₂ ↦ Φ (F q)) (μ₁.prod μ₂))
    (hG : Integrable (fun x ↦ Φ (G x)) μ₁) :
    ∫ x, Φ (G x) ∂μ₁ ≤ ∫ q : Ω₁ × Ω₂, Φ (F q) ∂(μ₁.prod μ₂) :=
  (integral_mono_ae hG hprod.integral_prod_left <| by
    filter_upwards [hprod.prod_right_ae] with x hx
    rw [← hmean x]
    exact hconv.map_integral_le hcont.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ Set.mem_univ _) (hF_int x) hx).trans_eq (integral_prod _ hprod).symm

private lemma eLpNorm_toReal_eq_rpow_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal = (∫ ω, |f ω| ^ p ∂μ) ^ (1 / p) := by
  rw [MeasureTheory.eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable,
    MeasureTheory.eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow,
    MeasureTheory.integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
      (integrable_abs_rpow_of_memLp hp hf).aestronglyMeasurable]
  congr 2; exact lintegral_congr fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

end Infrastructure

/-! ### 1. Gaussian Sign-Symmetry and Contraction Principles -/

section Contraction
/-- Coordinatewise sign-flip `g ↦ (ε_j g_j)_j` with `|ε_j| = 1` preserves `γ_ι`. -/
theorem measurePreserving_signMul_pi_gaussianReal {ι : Type*} [Fintype ι] {ε : ι → ℝ}
    (hε : ∀ j, |ε j| = 1) :
    MeasurePreserving (fun (g : ι → ℝ) (j : ι) ↦ ε j * g j)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine MeasureTheory.measurePreserving_pi _ _ fun j ↦ ⟨measurable_const.mul measurable_id, ?_⟩
  rw [gaussianReal_map_const_mul, mul_zero]
  refine congrArg (gaussianReal 0) (NNReal.coe_injective ?_)
  push_cast; rw [mul_one, ← sq_abs, hε j, one_pow]

/-- Coordinatewise sign-flips preserve the Gaussian law of `S_d(a, g)` for every array `a`. -/
theorem identDistrib_multilinearChaos_signMul {d : ℕ} {ι : Type*} [Fintype ι]
    (a : (Fin d → ι) → ℝ) {ε : ι → ℝ} (hε : ∀ j, |ε j| = 1) :
    IdentDistrib (fun g : ι → ℝ ↦ multilinearChaos a (fun j ↦ ε j * g j)) (multilinearChaos a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hmp := measurePreserving_signMul_pi_gaussianReal hε
  refine ⟨((measurable_multilinearChaos a).comp hmp.measurable).aemeasurable,
    (measurable_multilinearChaos a).aemeasurable, ?_⟩
  rw [show (fun g : ι → ℝ ↦ multilinearChaos a (fun j ↦ ε j * g j)) =
      multilinearChaos a ∘ fun g j ↦ ε j * g j from rfl,
    ← Measure.map_map (measurable_multilinearChaos a) hmp.measurable, hmp.map_eq]

private lemma measurePreserving_gaussian_interp_1d {c : ℝ} (hc : |c| ≤ 1) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ c * p.1 + Real.sqrt (1 - c ^ 2) * p.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (gaussianReal 0 1) := by
  set γ₁ : Measure ℝ := gaussianReal 0 1
  have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith [abs_le.mp hc]
  let v₁ : ℝ≥0 := ⟨c ^ 2, sq_nonneg c⟩; let v₂ : ℝ≥0 := ⟨1 - c ^ 2, h1c⟩
  have hind : (fun p : ℝ × ℝ ↦ c * p.1) ⟂ᵢ[γ₁.prod γ₁]
      (fun p : ℝ × ℝ ↦ Real.sqrt (1 - c ^ 2) * p.2) :=
    indepFun_prod (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have hlaw1 : HasLaw (fun p : ℝ × ℝ ↦ c * p.1) (gaussianReal 0 v₁) (γ₁.prod γ₁) :=
    ⟨(measurable_const.mul measurable_fst).aemeasurable, by
      rw [show (fun p : ℝ × ℝ ↦ c * p.1) = (fun x : ℝ ↦ c * x) ∘ Prod.fst from rfl,
        ← Measure.map_map (f := Prod.fst) (g := fun x : ℝ ↦ c * x)
          (measurable_const.mul measurable_id) measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul, gaussianReal_map_const_mul, mul_zero,
        mul_one]; rfl⟩
  have hlaw2 : HasLaw (fun p : ℝ × ℝ ↦ Real.sqrt (1 - c ^ 2) * p.2) (gaussianReal 0 v₂)
      (γ₁.prod γ₁) := ⟨(measurable_const.mul measurable_snd).aemeasurable, by
    rw [show (fun p : ℝ × ℝ ↦ Real.sqrt (1 - c ^ 2) * p.2) =
        (fun x : ℝ ↦ Real.sqrt (1 - c ^ 2) * x) ∘ Prod.snd from rfl,
      ← Measure.map_map (f := Prod.snd) (g := fun x : ℝ ↦ Real.sqrt (1 - c ^ 2) * x)
        (measurable_const.mul measurable_id) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, gaussianReal_map_const_mul, mul_zero, mul_one]
    exact congrArg (gaussianReal 0) (NNReal.coe_injective (Real.sq_sqrt h1c))⟩
  refine ⟨(measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd), ?_⟩
  rw [show (fun p : ℝ × ℝ ↦ c * p.1 + Real.sqrt (1 - c ^ 2) * p.2) =
      (fun p : ℝ × ℝ ↦ c * p.1) + fun p : ℝ × ℝ ↦ Real.sqrt (1 - c ^ 2) * p.2 from rfl,
    gaussianReal_add_gaussianReal_of_indepFun hind hlaw1 hlaw2]
  exact congrArg₂ gaussianReal (by ring)
    (NNReal.coe_injective <| by change c ^ 2 + (1 - c ^ 2) = 1; ring)

/-- **Coupled Gaussian convex contraction** for zero-diagonal `a` and `|α j| ≤ 1`. -/
theorem integral_convex_multilinearChaos_contraction {d : ℕ} {ι : Type*} [Fintype ι]
    {a : (Fin d → ι) → ℝ} (hdiag : IsZeroDiagonal a) {α : ι → ℝ} (hα : ∀ j, |α j| ≤ 1)
    {Φ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ Φ) (hcont : Continuous Φ)
    (hint : Integrable (fun g : ι → ℝ ↦ Φ (multilinearChaos a g))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
    (hint_α : Integrable (fun g : ι → ℝ ↦ Φ (multilinearChaos a (fun j ↦ α j * g j)))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1)) :
    ∫ g : ι → ℝ, Φ (multilinearChaos a (fun j ↦ α j * g j))
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      ∫ g : ι → ℝ, Φ (multilinearChaos a g) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let β : ι → ℝ := fun j ↦ Real.sqrt (1 - (α j) ^ 2)
  let T : (ι → ℝ) × (ι → ℝ) → ι → ℝ := fun p j ↦ α j * p.1 j + β j * p.2 j
  have hT_mp : MeasurePreserving T (γ.prod γ) γ :=
    measurePreserving_pi_map₂ fun j ↦ measurePreserving_gaussian_interp_1d (hα j)
  have h_term : ∀ (g : ι → ℝ) (i : Fin d → ι),
      Integrable (fun g' : ι → ℝ ↦ a i * ∏ r : Fin d, T (g, g') (i r)) γ := fun g i ↦
    Integrable.const_mul ((memLp_finset_prod_of_all_finite Finset.univ (fun r _ q hq ↦ by
      have h1 : MemLp (fun _ : ι → ℝ ↦ α (i r) * g (i r)) q γ := memLp_const _
      have h2 : MemLp (fun g' : ι → ℝ ↦ β (i r) * g' (i r)) q γ :=
        (memLp_eval_pi_gaussianReal (i r) hq).const_mul (β (i r))
      exact h1.add h2) 1 (by simp)).integrable le_rfl) (a i)
  have h_mean : ∀ g : ι → ℝ, ∫ g' : ι → ℝ, multilinearChaos a (T (g, g')) ∂γ =
      multilinearChaos a (fun j ↦ α j * g j) := fun g ↦ by
    simp only [multilinearChaos_apply]; rw [integral_finset_sum Finset.univ fun i _ ↦ h_term g i]
    refine Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_const_mul]
      by_cases hi : Function.Injective i
      · rw [integral_prod_coord_gaussian hi (fun r x ↦ α (i r) * g (i r) + β (i r) * x)
          fun _ ↦ measurable_const.add (measurable_const.mul measurable_id)]
        simp_rw [integral_affine_gaussianReal]
      · rw [hdiag.apply_of_not_injective hi, zero_mul, zero_mul]
  exact (integral_convex_le_of_prod_mean hconv hcont (F := fun q ↦ multilinearChaos a (T q))
      (fun g ↦ by
        simp only [multilinearChaos_apply]; exact integrable_finset_sum _ fun i _ ↦ h_term g i)
      h_mean (hT_mp.integrable_comp_of_integrable hint) hint_α).trans_eq
    (integral_comp_measurePreserving hT_mp
      (hcont.comp (continuous_multilinearChaos a)).aestronglyMeasurable)

/-- **Coupled Gaussian $L^p$ contraction** (`p ≥ 1`) for zero-diagonal `a` and `|α j| ≤ 1`. -/
theorem rpow_integral_multilinearChaos_contraction {d : ℕ} {ι : Type*} [Fintype ι]
    {a : (Fin d → ι) → ℝ} (hdiag : IsZeroDiagonal a) {α : ι → ℝ} (hα : ∀ j, |α j| ≤ 1)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫ g : ι → ℝ, |multilinearChaos a (fun j ↦ α j * g j)| ^ p
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / p) ≤
      (∫ g : ι → ℝ, |multilinearChaos a g| ^ p
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hint_α : Integrable (fun g : ι → ℝ ↦ |multilinearChaos a (fun j ↦ α j * g j)| ^ p)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
    simp_rw [show ∀ g : ι → ℝ, multilinearChaos a (fun j ↦ α j * g j) =
        multilinearChaos (fun i ↦ a i * ∏ r : Fin d, α (i r)) g from fun g ↦ by
      simp only [multilinearChaos_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.prod_mul_distrib, mul_assoc]]
    exact integrable_abs_rpow_of_memLp hp0 (memLp_multilinearChaos_gaussian _ ENNReal.ofReal_ne_top)
  exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (integral_convex_multilinearChaos_contraction hdiag hα (convexOn_abs_rpow hp)
      (continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le)
      (integrable_abs_rpow_of_memLp hp0 (memLp_multilinearChaos_gaussian a ENNReal.ofReal_ne_top))
      hint_α) (by positivity)

/-- **Decoupled Gaussian convex contraction** for arbitrary `a` and `|α r j| ≤ 1`. -/
theorem integral_convex_decoupledMultilinearChaos_contraction {d : ℕ} {ι : Type*} [Fintype ι]
    (a : (Fin d → ι) → ℝ) {α : Fin d → ι → ℝ} (hα : ∀ r j, |α r j| ≤ 1)
    {Φ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ Φ) (hcont : Continuous Φ)
    (hint : Integrable (fun g : Fin d → ι → ℝ ↦ Φ (decoupledMultilinearChaos a g))
      (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1))
    (hint_α : Integrable
      (fun g : Fin d → ι → ℝ ↦ Φ (decoupledMultilinearChaos a (fun r j ↦ α r j * g r j)))
      (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1)) :
    ∫ g : Fin d → ι → ℝ, Φ (decoupledMultilinearChaos a (fun r j ↦ α r j * g r j))
        ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      ∫ g : Fin d → ι → ℝ, Φ (decoupledMultilinearChaos a g)
        ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hmp_e := measurePreserving_piProdEquivPi (d := d) (ι := ι) (gaussianReal 0 1)
  have hlhs : (fun x : Fin d × ι → ℝ ↦
        Φ (multilinearChaos (flattenDecoupled a) (fun p ↦ α p.1 p.2 * x p))) =
      fun x ↦ Φ (decoupledMultilinearChaos a (fun r j ↦ α r j * piProdEquivPi d ι x r j)) :=
    funext fun x ↦ congrArg Φ (multilinearChaos_flattenDecoupled a (fun p ↦ α p.1 p.2 * x p))
  have hrhs : (fun x : Fin d × ι → ℝ ↦ Φ (multilinearChaos (flattenDecoupled a) x)) =
      fun x ↦ Φ (decoupledMultilinearChaos a (piProdEquivPi d ι x)) :=
    funext fun x ↦ congrArg Φ (multilinearChaos_flattenDecoupled a x)
  have hcontr := integral_convex_multilinearChaos_contraction (isZeroDiagonal_flattenDecoupled a)
    (fun p ↦ hα p.1 p.2) hconv hcont
    (by rw [hrhs]; exact hmp_e.integrable_comp_of_integrable hint)
    (by rw [hlhs]; exact hmp_e.integrable_comp_of_integrable hint_α)
  rw [← hmp_e.integral_comp' (g := fun g ↦ Φ (decoupledMultilinearChaos a g)),
    ← hmp_e.integral_comp' (g := fun g ↦ Φ (decoupledMultilinearChaos a (fun r j ↦ α r j * g r j)))]
  rwa [hlhs, hrhs] at hcontr

/-- **Decoupled Gaussian $L^p$ contraction** (`p ≥ 1`) for arbitrary `a` and `|α r j| ≤ 1`. -/
theorem rpow_integral_decoupledMultilinearChaos_contraction {d : ℕ} {ι : Type*} [Fintype ι]
    (a : (Fin d → ι) → ℝ) {α : Fin d → ι → ℝ} (hα : ∀ r j, |α r j| ≤ 1)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫ g : Fin d → ι → ℝ, |decoupledMultilinearChaos a (fun r j ↦ α r j * g r j)| ^ p
        ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / p) ≤
      (∫ g : Fin d → ι → ℝ, |decoupledMultilinearChaos a g| ^ p
        ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hint_α : Integrable
      (fun g : Fin d → ι → ℝ ↦ |decoupledMultilinearChaos a (fun r j ↦ α r j * g r j)| ^ p)
      (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
    simp_rw [show ∀ g : Fin d → ι → ℝ, decoupledMultilinearChaos a (fun r j ↦ α r j * g r j) =
        decoupledMultilinearChaos (fun i ↦ a i * ∏ r : Fin d, α r (i r)) g from fun g ↦ by
      simp only [decoupledMultilinearChaos_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.prod_mul_distrib, mul_assoc]]
    exact integrable_abs_rpow_of_memLp hp0
      (memLp_decoupledMultilinearChaos_gaussian _ ENNReal.ofReal_ne_top)
  exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (integral_convex_decoupledMultilinearChaos_contraction a hα (convexOn_abs_rpow hp)
      (continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le)
      (integrable_abs_rpow_of_memLp hp0
        (memLp_decoupledMultilinearChaos_gaussian a ENNReal.ofReal_ne_top))
      hint_α) (by positivity)

end Contraction

/-! ### 2. Rademacher–Gaussian Comparison and Independent-Copy Symmetrization -/

section RademacherAndSymmetrization
/-- Polar factorization `(ε, x) ↦ ε * |x|` pushes `rademacherMeasure × N(0, 1)` to `N(0, 1)`. -/
theorem measurePreserving_rademacher_mul_abs_gaussianReal :
    MeasurePreserving (fun p : ℝ × ℝ ↦ p.1 * |p.2|)
      (TauCeti.Probability.rademacherMeasure.prod (gaussianReal 0 1)) (gaussianReal 0 1) := by
  set γ₁ : Measure ℝ := gaussianReal 0 1
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ p.1 * |p.2|) :=
    measurable_fst.mul (continuous_abs.measurable.comp measurable_snd)
  have h0 : γ₁ ({0} : Set ℝ) = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton 0)
  have hneg : ∀ t : Set ℝ, MeasurableSet t → γ₁ ((fun x : ℝ ↦ -x) ⁻¹' t) = γ₁ t := fun t ht ↦ by
    have h := gaussianReal_map_neg (μ := 0) (v := 1); rw [neg_zero] at h
    rw [← Measure.map_apply measurable_neg ht, h]
  have habs_pos : ∀ s : Set ℝ, MeasurableSet s → γ₁ {x : ℝ | |x| ∈ s} = 2 * γ₁ (s ∩ Ici 0) :=
    fun s hs ↦ by
      have hsplit : {x : ℝ | |x| ∈ s} = (s ∩ Ici 0) ∪ ((fun x : ℝ ↦ -x) ⁻¹' (s ∩ Ioi 0)) := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_Ici,
          Set.mem_preimage, Set.mem_Ioi, Left.neg_pos_iff]
        by_cases hx : 0 ≤ x
        · rw [abs_of_nonneg hx]
          exact ⟨fun h ↦ Or.inl ⟨h, hx⟩, fun h ↦ h.elim And.left fun h' ↦ by linarith⟩
        · push Not at hx; rw [abs_of_neg hx]
          exact ⟨fun h ↦ Or.inr ⟨h, hx⟩, fun h ↦ h.elim (fun h' ↦ by linarith) And.left⟩
      have hIoi : γ₁ (s ∩ Ioi 0) = γ₁ (s ∩ Ici 0) := le_antisymm
        (measure_mono (Set.inter_subset_inter_right s Set.Ioi_subset_Ici_self))
        ((measure_mono (show s ∩ Ici 0 ⊆ (s ∩ Ioi 0) ∪ {0} from fun x ⟨hxs, hx0⟩ ↦
          (lt_or_eq_of_le hx0).elim (fun h ↦ Or.inl ⟨hxs, h⟩) (fun h ↦ Or.inr h.symm))).trans
          ((measure_union_le _ _).trans (by rw [h0, add_zero])))
      rw [hsplit, measure_union (Set.disjoint_left.mpr fun x h1 h2 ↦ by
            simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage, Set.mem_Ioi] at h1 h2
            linarith) (measurable_neg (hs.inter measurableSet_Ioi)),
        hneg _ (hs.inter measurableSet_Ioi), hIoi, two_mul]
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, Measure.prod_apply (hmeas hs)]
  have hl_eq : ∫⁻ ε : ℝ, γ₁ (Prod.mk ε ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * |p.2|) ⁻¹' s))
        ∂TauCeti.Probability.rademacherMeasure =
      (1 / 2 : ℝ≥0∞) * γ₁ {x : ℝ | -|x| ∈ s} + (1 / 2 : ℝ≥0∞) * γ₁ {x : ℝ | |x| ∈ s} := by
    rw [TauCeti.Probability.rademacherMeasure_eq, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac, lintegral_dirac]; simp [Set.preimage, one_mul]
  have habs_neg : γ₁ {x : ℝ | -|x| ∈ s} = 2 * γ₁ (s ∩ Iio 0) := by
    have h2 : γ₁ (((fun x : ℝ ↦ -x) ⁻¹' s) ∩ Ici 0) = γ₁ (s ∩ Iic 0) := by
      rw [← hneg _ (hs.inter measurableSet_Iic)]; congr 1; ext x; simp
    have hIic : γ₁ (s ∩ Iic 0) = γ₁ (s ∩ Iio 0) := le_antisymm
      ((measure_mono (show s ∩ Iic 0 ⊆ (s ∩ Iio 0) ∪ {0} from fun x ⟨hxs, hx0⟩ ↦
        (lt_or_eq_of_le hx0).elim (fun h ↦ Or.inl ⟨hxs, h⟩) (fun h ↦ Or.inr h))).trans
        ((measure_union_le _ _).trans (by rw [h0, add_zero])))
      (measure_mono (Set.inter_subset_inter_right s Set.Iio_subset_Iic_self))
    simpa only [Set.mem_preimage, h2, hIic] using
      habs_pos ((fun x : ℝ ↦ -x) ⁻¹' s) (measurable_neg hs)
  have hhalf : (1 / 2 : ℝ≥0∞) * 2 = 1 := by rw [one_div, ENNReal.inv_mul_cancel (by simp) (by simp)]
  rw [hl_eq, habs_neg, habs_pos s hs, ← mul_assoc, ← mul_assoc, hhalf, one_mul, one_mul,
    ← measure_union (Set.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici] at h1 h2; linarith)
      (hs.inter measurableSet_Ici)]
  congr 1; ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici]
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun hx ↦ (lt_or_ge x 0).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩)⟩

private lemma integrable_of_continuous_pi_rademacher {κ : Type*} [Fintype κ]
    {f : (κ → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (Measure.pi fun _ : κ ↦ TauCeti.Probability.rademacherMeasure) := by
  set ρ : Measure (κ → ℝ) := Measure.pi fun _ : κ ↦ TauCeti.Probability.rademacherMeasure
  have hae_coord : ∀ k : κ, ∀ᵐ ε ∂ρ, ε k ∈ ({-1, 1} : Set ℝ) := fun k ↦
    (MeasureTheory.measurePreserving_eval (fun _ : κ ↦ TauCeti.Probability.rademacherMeasure)
      k).quasiMeasurePreserving.ae (by rw [ae_iff, TauCeti.Probability.rademacherMeasure_eq]; simp)
  have hae_box : ∀ᵐ ε ∂ρ, ε ∈ Set.pi Set.univ (fun _ : κ ↦ Set.Icc (-1 : ℝ) 1) := by
    filter_upwards [ae_all_iff.mpr hae_coord] with ε hε k _
    rcases hε k with h | h
    · norm_num [h]
    · simp only [Set.mem_singleton_iff] at h; norm_num [h]
  obtain ⟨C, hC⟩ := (isCompact_univ_pi fun _ : κ ↦ isCompact_Icc (a := (-1 : ℝ)) (b := 1)
    ).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (hae_box.mono fun ε hε ↦ hC ε hε)

/-- **Coupled Rademacher-to-Gaussian comparison** for zero-diagonal `a` and `p ≥ 1`. -/
theorem rpow_integral_rademacher_le_multilinearChaos_gaussian {d : ℕ} {ι : Type*} [Fintype ι]
    {a : (Fin d → ι) → ℝ} (hdiag : IsZeroDiagonal a) {p : ℝ} (hp : 1 ≤ p) :
    (2 / Real.pi) ^ ((d : ℝ) / 2) *
        (∫ ε : ι → ℝ, |multilinearChaos a ε| ^ p
          ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure)) ^ (1 / p) ≤
      (∫ g : ι → ℝ, |multilinearChaos a g| ^ p
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / p) := by
  set ρ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hp0 : 0 < p := by linarith
  have hconst_nn : 0 ≤ (2 / Real.pi) ^ ((d : ℝ) / 2) := by positivity
  let T : (ι → ℝ) × (ι → ℝ) → ι → ℝ := fun q j ↦ q.1 j * |q.2 j|
  have hT_mp : MeasurePreserving T (ρ.prod γ) γ :=
    measurePreserving_pi_map₂ fun _ ↦ measurePreserving_rademacher_mul_abs_gaussianReal
  have hcont_p : Continuous (fun x : ℝ ↦ |x| ^ p) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le
  have h_term : ∀ (ε : ι → ℝ) (i : Fin d → ι),
      Integrable (fun g : ι → ℝ ↦ a i * ∏ r : Fin d, T (ε, g) (i r)) γ := fun ε i ↦
    Integrable.const_mul ((memLp_finset_prod_of_all_finite Finset.univ (fun r _ q hq ↦
      (memLp_eval_pi_gaussianReal (i r) hq).abs.const_mul (ε (i r))) 1 (by simp)).integrable
      le_rfl) (a i)
  have h_mean : ∀ ε : ι → ℝ, ∫ g : ι → ℝ, multilinearChaos a (T (ε, g)) ∂γ =
      (2 / Real.pi) ^ ((d : ℝ) / 2) * multilinearChaos a ε := fun ε ↦ by
    simp only [multilinearChaos_apply, Finset.mul_sum]
    rw [integral_finset_sum Finset.univ fun i _ ↦ h_term ε i]
    refine Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_const_mul]
      by_cases hi : Function.Injective i
      · rw [integral_prod_coord_gaussian hi (fun r x ↦ ε (i r) * |x|)
          fun _ ↦ measurable_const.mul continuous_abs.measurable]
        simp_rw [integral_const_mul, TauCeti.Probability.integral_abs_gaussianReal 1,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [show Real.sqrt (2 * ((1 : ℝ≥0) : ℝ) / Real.pi) ^ d = (2 / Real.pi) ^ ((d : ℝ) / 2) by
          simp only [NNReal.coe_one, mul_one, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 / Real.pi)]; ring_nf]; ring
      · rw [hdiag.apply_of_not_injective hi]; ring
  have h_int_le : ((2 / Real.pi) ^ ((d : ℝ) / 2)) ^ p *
      ∫ ε : ι → ℝ, |multilinearChaos a ε| ^ p ∂ρ ≤ ∫ g : ι → ℝ, |multilinearChaos a g| ^ p ∂γ := by
    have h1 := integral_convex_le_of_prod_mean (convexOn_abs_rpow hp) hcont_p
      (F := fun q ↦ multilinearChaos a (T q))
      (fun ε ↦ by
        simp only [multilinearChaos_apply]; exact integrable_finset_sum _ fun i _ ↦ h_term ε i)
      h_mean (hT_mp.integrable_comp_of_integrable (integrable_abs_rpow_of_memLp hp0
        (memLp_multilinearChaos_gaussian a ENNReal.ofReal_ne_top)))
      (integrable_of_continuous_pi_rademacher
        (hcont_p.comp (continuous_const.mul (continuous_multilinearChaos a))))
    have h2 := integral_comp_measurePreserving hT_mp (f := fun g ↦ |multilinearChaos a g| ^ p)
      (hcont_p.comp (continuous_multilinearChaos a)).aestronglyMeasurable
    simpa only [abs_mul, abs_of_nonneg hconst_nn, Real.mul_rpow hconst_nn (abs_nonneg _),
      integral_const_mul] using h1.trans_eq h2
  have h_rpow := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hconst_nn p)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)) h_int_le
      (by positivity : (0 : ℝ) ≤ 1 / p)
  rwa [Real.mul_rpow (Real.rpow_nonneg hconst_nn p)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
    ← Real.rpow_mul hconst_nn, mul_one_div_cancel hp0.ne', Real.rpow_one] at h_rpow

/-- **Decoupled Rademacher-to-Gaussian comparison** for arbitrary `a` and `p ≥ 1`. -/
theorem rpow_integral_rademacher_le_decoupledMultilinearChaos_gaussian {d : ℕ} {ι : Type*}
    [Fintype ι] (a : (Fin d → ι) → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    (2 / Real.pi) ^ ((d : ℝ) / 2) *
        (∫ ε : Fin d → ι → ℝ, |decoupledMultilinearChaos a ε| ^ p
          ∂(Measure.pi fun _ : Fin d ↦
              Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure)) ^ (1 / p) ≤
      (∫ g : Fin d → ι → ℝ, |decoupledMultilinearChaos a g| ^ p
        ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / p) := by
  have hmp_ρ := measurePreserving_piProdEquivPi (d := d) (ι := ι)
    TauCeti.Probability.rademacherMeasure
  have hmp_γ := measurePreserving_piProdEquivPi (d := d) (ι := ι) (gaussianReal 0 1)
  rw [← hmp_ρ.integral_comp' (g := fun ε ↦ |decoupledMultilinearChaos a ε| ^ p),
    ← hmp_γ.integral_comp' (g := fun g ↦ |decoupledMultilinearChaos a g| ^ p)]
  simp_rw [← multilinearChaos_flattenDecoupled a]
  exact rpow_integral_rademacher_le_multilinearChaos_gaussian (isZeroDiagonal_flattenDecoupled a) hp

private lemma rpow_integral_symmetrization_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hZ : MemLp Z (ENNReal.ofReal p) μ) (hmean : ∫ ω, Z ω ∂μ = 0) :
    (∫ ω, |Z ω| ^ p ∂μ) ^ (1 / p) ≤
      (∫ q : Ω × Ω, |Z q.1 - Z q.2| ^ p ∂(μ.prod μ)) ^ (1 / p) ∧
    (∫ q : Ω × Ω, |Z q.1 - Z q.2| ^ p ∂(μ.prod μ)) ^ (1 / p) ≤
      2 * (∫ ω, |Z ω| ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hZ1 : Integrable Z μ := hZ.integrable (by simpa using ENNReal.ofReal_le_ofReal hp)
  have hdiff : MemLp (fun q : Ω × Ω ↦ Z q.1 - Z q.2) (ENNReal.ofReal p) (μ.prod μ) :=
    (hZ.comp_measurePreserving MeasureTheory.measurePreserving_fst).sub
      (hZ.comp_measurePreserving MeasureTheory.measurePreserving_snd)
  constructor
  · exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      (integral_convex_le_of_prod_mean (convexOn_abs_rpow hp)
        (continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le) (F := fun q ↦ Z q.1 - Z q.2)
        (fun ω ↦ (integrable_const (Z ω)).sub hZ1)
        (fun ω ↦ by
          dsimp only; rw [integral_sub (integrable_const _) hZ1, integral_const, hmean]; simp)
        (integrable_abs_rpow_of_memLp hp0 hdiff) (integrable_abs_rpow_of_memLp hp0 hZ))
      (by positivity)
  · have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
    have htri : eLpNorm (fun q : Ω × Ω ↦ Z q.1 - Z q.2) (ENNReal.ofReal p) (μ.prod μ) ≤
        2 * eLpNorm Z (ENNReal.ofReal p) μ := by
      rw [show (fun q : Ω × Ω ↦ Z q.1 - Z q.2) = (fun q ↦ Z q.1) + fun q ↦ -Z q.2 from
        funext fun _ ↦ sub_eq_add_neg _ _, two_mul]
      refine (eLpNorm_add_le hp1).trans_eq ?_
      rw [show (fun q : Ω × Ω ↦ -Z q.2) = -(fun q ↦ Z q.2) from rfl, eLpNorm_neg]
      exact congrArg₂ (· + ·)
        (eLpNorm_comp_measurePreserving hZ.aestronglyMeasurable MeasureTheory.measurePreserving_fst)
        (eLpNorm_comp_measurePreserving hZ.aestronglyMeasurable MeasureTheory.measurePreserving_snd)
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hZ.eLpNorm_ne_top) htri
    rw [eLpNorm_toReal_eq_rpow_integral hp0 hdiff, ENNReal.toReal_mul,
      eLpNorm_toReal_eq_rpow_integral hp0 hZ] at hto; simpa using hto

/-- **Independent-copy Gaussian symmetrization** for zero-diagonal coupled chaos (`d ≥ 1`,
`p ≥ 1`). -/
theorem rpow_integral_multilinearChaos_symmetrization {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 1 ≤ d) {a : (Fin d → ι) → ℝ} (hdiag : IsZeroDiagonal a) {p : ℝ} (hp : 1 ≤ p) :
    (∫ g : ι → ℝ, |multilinearChaos a g| ^ p
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / p) ≤
      (∫ q : (ι → ℝ) × (ι → ℝ), |multilinearChaos a q.1 - multilinearChaos a q.2| ^ p
        ∂((Measure.pi fun _ : ι ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : ι ↦ gaussianReal 0 1))) ^ (1 / p) ∧
    (∫ q : (ι → ℝ) × (ι → ℝ), |multilinearChaos a q.1 - multilinearChaos a q.2| ^ p
        ∂((Measure.pi fun _ : ι ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : ι ↦ gaussianReal 0 1))) ^ (1 / p) ≤
      2 * (∫ g : ι → ℝ, |multilinearChaos a g| ^ p
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / p) :=
  rpow_integral_symmetrization_of_integral_eq_zero hp
    (memLp_multilinearChaos_gaussian a ENNReal.ofReal_ne_top)
    (integral_multilinearChaos_gaussian_eq_zero hd hdiag)

/-- **Independent-copy Gaussian symmetrization** for decoupled chaos (`d ≥ 1`, `p ≥ 1`). -/
theorem rpow_integral_decoupledMultilinearChaos_symmetrization {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 1 ≤ d) (a : (Fin d → ι) → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    (∫ g : Fin d → ι → ℝ, |decoupledMultilinearChaos a g| ^ p
        ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / p) ≤
      (∫ q : (Fin d → ι → ℝ) × (Fin d → ι → ℝ),
          |decoupledMultilinearChaos a q.1 - decoupledMultilinearChaos a q.2| ^ p
        ∂((Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1))) ^ (1 / p) ∧
    (∫ q : (Fin d → ι → ℝ) × (Fin d → ι → ℝ),
          |decoupledMultilinearChaos a q.1 - decoupledMultilinearChaos a q.2| ^ p
        ∂((Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1))) ^ (1 / p) ≤
      2 * (∫ g : Fin d → ι → ℝ, |decoupledMultilinearChaos a g| ^ p
        ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / p) :=
  rpow_integral_symmetrization_of_integral_eq_zero hp
    (memLp_decoupledMultilinearChaos_gaussian a ENNReal.ofReal_ne_top)
    (integral_decoupledMultilinearChaos_gaussian_eq_zero hd a)

end RademacherAndSymmetrization

/-! ### 3. Latała's Conditional Gaussian $L^p$ Reduction Identity -/

section ConditionalReduction

private lemma hasLaw_finset_sum_gaussianReal {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : κ → Ω → ℝ} {v : κ → ℝ≥0}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ)
    (hlaw : ∀ k, HasLaw (X k) (gaussianReal 0 (v k)) μ) (s : Finset κ) :
    HasLaw (fun ω ↦ ∑ k ∈ s, X k ω) (gaussianReal 0 (∑ k ∈ s, v k)) μ := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨measurable_const.aemeasurable, by simp [gaussianReal_zero_var, Measure.map_const]⟩
  | @insert a s ha ih =>
    have hind : X a ⟂ᵢ[μ] (fun ω ↦ ∑ k ∈ s, X k ω) := by
      have hcomp := (hindep.indepFun_finset {a} s
        (Finset.disjoint_singleton_left.mpr ha) hmeas).comp
        (measurable_pi_apply (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset κ)))
        (Finset.measurable_sum Finset.univ fun (k : s) _ ↦ measurable_pi_apply k)
      rwa [show ((fun g : ({a} : Finset κ) → ℝ ↦ g ⟨a, Finset.mem_singleton_self a⟩) ∘
            fun ω (i : ({a} : Finset κ)) ↦ X i.1 ω) = X a from rfl,
          show ((fun g : s → ℝ ↦ ∑ k : s, g k) ∘ fun ω (i : s) ↦ X i.1 ω) =
            fun ω ↦ ∑ k ∈ s, X k ω from funext fun ω ↦ Finset.sum_attach s (fun k ↦ X k ω)] at
        hcomp
    refine ⟨(Finset.measurable_sum (insert a s) fun k _ ↦ hmeas k).aemeasurable, ?_⟩
    rw [show (fun ω ↦ ∑ k ∈ insert a s, X k ω) = X a + fun ω ↦ ∑ k ∈ s, X k ω from
      funext fun ω ↦ Finset.sum_insert ha, Finset.sum_insert ha]
    simpa [zero_add] using gaussianReal_add_gaussianReal_of_indepFun hind (hlaw a) ih

private lemma integral_abs_linear_form_gaussian_rpow {ι : Type*} [Fintype ι] (v : ι → ℝ)
    {p : ℝ} (hp : 0 < p) :
    ∫ g : ι → ℝ, |∑ j : ι, v j * g j| ^ p ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      (∫ x : ℝ, |x| ^ p ∂gaussianReal 0 1) * (∑ j : ι, (v j) ^ 2) ^ (p / 2) := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let var : ι → ℝ≥0 := fun j ↦ ⟨(v j) ^ 2, sq_nonneg (v j)⟩
  have hlaw_j : ∀ j : ι, HasLaw (fun g : ι → ℝ ↦ v j * g j) (gaussianReal 0 (var j)) γ :=
    fun j ↦ ⟨(measurable_const.mul (measurable_pi_apply j)).aemeasurable, by
      rw [show γ.map (fun g : ι → ℝ ↦ v j * g j) =
          (gaussianReal 0 1).map (fun x : ℝ ↦ v j * x) from by
        rw [← (MeasureTheory.measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) j).map_eq,
          Measure.map_map (f := fun g : ι → ℝ ↦ g j) (g := fun x : ℝ ↦ v j * x)
            (measurable_const.mul measurable_id) (measurable_pi_apply j)]; rfl,
        gaussianReal_map_const_mul, mul_zero, mul_one]; rfl⟩
  have hlaw_sum := hasLaw_finset_sum_gaussianReal
    (fun j ↦ measurable_const.mul (measurable_pi_apply j))
    ((iIndepFun_pi (μ := fun _ : ι ↦ gaussianReal 0 1) (X := fun _ (x : ℝ) ↦ x)
      fun _ ↦ aemeasurable_id).comp (fun j x ↦ v j * x)
      fun _ ↦ measurable_const.mul measurable_id) hlaw_j Finset.univ
  set s : ℝ := Real.sqrt (∑ j : ι, (v j) ^ 2)
  have hsum_nn : 0 ≤ ∑ j : ι, (v j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hlaw_scale : HasLaw (fun x : ℝ ↦ s * x) (gaussianReal 0 (∑ j : ι, var j))
      (gaussianReal 0 1) := ⟨(measurable_const.mul measurable_id).aemeasurable, by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    exact congrArg (gaussianReal 0) (NNReal.coe_injective <| by
      rw [NNReal.coe_sum]; exact Real.sq_sqrt hsum_nn)⟩
  have hcont_p : Continuous (fun y : ℝ ↦ |y| ^ p) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr hp.le
  calc ∫ g : ι → ℝ, |∑ j : ι, v j * g j| ^ p ∂γ
      = ∫ x : ℝ, |s * x| ^ p ∂gaussianReal 0 1 :=
        (hlaw_sum.integral_comp hcont_p.aestronglyMeasurable).trans
          (hlaw_scale.integral_comp hcont_p.aestronglyMeasurable).symm
    _ = ∫ x : ℝ, s ^ p * |x| ^ p ∂gaussianReal 0 1 := integral_congr_ae <| ae_of_all _ fun x ↦ by
        dsimp only; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _)]
    _ = (∫ x : ℝ, |x| ^ p ∂gaussianReal 0 1) * (∑ j : ι, (v j) ^ 2) ^ (p / 2) := by
        rw [integral_const_mul, mul_comm]; dsimp only [s]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hsum_nn]; ring_nf

/-- **Latała's conditional Gaussian $L^p$ reduction identity** (`p > 0`). -/
theorem integral_abs_decoupledMultilinearChaos_succ_rpow {d : ℕ} {ι : Type*} [Fintype ι]
    (a : (Fin (d + 1) → ι) → ℝ) {p : ℝ} (hp : 0 < p) :
    ∫ g : Fin (d + 1) → ι → ℝ, |decoupledMultilinearChaos a g| ^ p
        ∂(Measure.pi fun _ : Fin (d + 1) ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      (∫ x : ℝ, |x| ^ p ∂gaussianReal 0 1) *
        ∫ g' : Fin d → ι → ℝ,
          (∑ j : ι, (decoupledMultilinearChaos (fun i' : Fin d → ι ↦ a (Fin.cons j i')) g') ^ 2) ^
            (p / 2)
          ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  set γd : Measure (Fin d → ι → ℝ) := Measure.pi fun _ : Fin d ↦ γ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ι → ℝ) 0
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (d + 1) ↦ γ) (γ.prod γd) :=
    MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ γ) 0
  have hsplit : ∀ (g0 : ι → ℝ) (g' : Fin d → ι → ℝ),
      decoupledMultilinearChaos a (e.symm (g0, g')) =
        ∑ j : ι, decoupledMultilinearChaos (fun i' : Fin d → ι ↦ a (Fin.cons j i')) g' * g0 j := by
    intro g0 g'; simp only [decoupledMultilinearChaos_apply]
    let eIdx := (Fin.consEquiv fun _ : Fin (d + 1) ↦ ι).symm
    rw [Fintype.sum_equiv eIdx _ (fun q : ι × (Fin d → ι) ↦
        a (Fin.cons q.1 q.2) * (g0 q.1 * ∏ r : Fin d, g' r (q.2 r))) fun i ↦ by
      have hi : Fin.cons (eIdx i).1 (eIdx i).2 = i :=
        (Fin.consEquiv fun _ : Fin (d + 1) ↦ ι).apply_symm_apply i
      rw [hi, Fin.prod_univ_succ]; rfl, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_prod : Integrable
      (fun q : (ι → ℝ) × (Fin d → ι → ℝ) ↦ |decoupledMultilinearChaos a (e.symm q)| ^ p)
      (γ.prod γd) := hmp.symm.integrable_comp_of_integrable (integrable_abs_rpow_of_memLp hp
    (memLp_decoupledMultilinearChaos_gaussian a ENNReal.ofReal_ne_top))
  have hinner : ∀ g' : Fin d → ι → ℝ, ∫ g0 : ι → ℝ,
      |∑ j : ι, decoupledMultilinearChaos (fun i' : Fin d → ι ↦ a (Fin.cons j i')) g' * g0 j| ^ p
        ∂γ = (∫ x : ℝ, |x| ^ p ∂gaussianReal 0 1) *
          (∑ j : ι, (decoupledMultilinearChaos (fun i' : Fin d → ι ↦ a (Fin.cons j i')) g') ^ 2) ^
            (p / 2) := fun g' ↦ integral_abs_linear_form_gaussian_rpow
    (fun j ↦ decoupledMultilinearChaos (fun i' : Fin d → ι ↦ a (Fin.cons j i')) g') hp
  rw [← hmp.symm.integral_comp' (g := fun g ↦ |decoupledMultilinearChaos a g| ^ p),
    integral_prod_symm _ hint_prod]
  simp_rw [hsplit, hinner]; exact integral_const_mul _ _

end ConditionalReduction

/-! ### 4. Polynomial Realizations and Ornstein–Uhlenbeck (Mehler) Eigenfunctions -/

section PolynomialAndMehler
variable {d : ℕ} {ι : Type*} [Fintype ι]
/-- Multivariate polynomial realization `P_a = ∑ i, a(i) ∏ r, X_{i_r}` of coupled chaos. -/
noncomputable def multilinearChaosPoly (a : (Fin d → ι) → ℝ) : MvPolynomial ι ℝ :=
  ∑ i : Fin d → ι, MvPolynomial.C (a i) * ∏ r : Fin d, MvPolynomial.X (i r)

/-- Defining formula for `PaperLib.ProbabilityTheory.multilinearChaosPoly`. -/
theorem multilinearChaosPoly_def (a : (Fin d → ι) → ℝ) :
    multilinearChaosPoly a =
      ∑ i : Fin d → ι, MvPolynomial.C (a i) * ∏ r : Fin d, MvPolynomial.X (i r) := by rfl

/-- Pointwise evaluation of `multilinearChaosPoly a` recovers `multilinearChaos a`. -/
@[simp, grind =] theorem eval_multilinearChaosPoly (a : (Fin d → ι) → ℝ) (g : ι → ℝ) :
    MvPolynomial.eval g (multilinearChaosPoly a) = multilinearChaos a g := by
  simp [multilinearChaosPoly_def, multilinearChaos_apply, map_sum, map_mul, map_prod]

/-- Multivariate polynomial realization `P̃_a = ∑ i, a(i) ∏ r, X_{(r, i_r)}` of decoupled chaos. -/
noncomputable def decoupledChaosPoly (a : (Fin d → ι) → ℝ) : MvPolynomial (Fin d × ι) ℝ :=
  ∑ i : Fin d → ι, MvPolynomial.C (a i) * ∏ r : Fin d, MvPolynomial.X (r, i r)

/-- Defining formula for `PaperLib.ProbabilityTheory.decoupledChaosPoly`. -/
theorem decoupledChaosPoly_def (a : (Fin d → ι) → ℝ) :
    decoupledChaosPoly a =
      ∑ i : Fin d → ι, MvPolynomial.C (a i) * ∏ r : Fin d, MvPolynomial.X (r, i r) := by rfl

/-- Pointwise evaluation of `decoupledChaosPoly a` recovers `decoupledMultilinearChaos a`. -/
@[simp, grind =] theorem eval_decoupledChaosPoly (a : (Fin d → ι) → ℝ) (x : Fin d × ι → ℝ) :
    MvPolynomial.eval x (decoupledChaosPoly a) =
      decoupledMultilinearChaos a (fun r j ↦ x (r, j)) := by
  simp [decoupledChaosPoly_def, decoupledMultilinearChaos_apply, map_sum, map_mul, map_prod]

private lemma integrable_prod_shift_stdGaussian {κ : Type*} [Fintype κ] (f : Fin d → κ)
    (t : ℝ) (x : EuclideanSpace ℝ κ) :
    Integrable (fun y : EuclideanSpace ℝ κ ↦
        ∏ r : Fin d, (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y).ofLp (f r))
      (stdGaussian (EuclideanSpace ℝ κ)) := by
  have hmp : MeasurePreserving (WithLp.toLp 2 : (κ → ℝ) → EuclideanSpace ℝ κ)
      (Measure.pi fun _ : κ ↦ gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ κ)) :=
    ⟨WithLp.measurable_toLp 2 (κ → ℝ), map_pi_eq_stdGaussian⟩
  have hcomp : Integrable (fun g : κ → ℝ ↦ ∏ r : Fin d,
      (Real.exp (-t) * x.ofLp (f r) + Real.sqrt (1 - Real.exp (-2 * t)) * g (f r)))
      (Measure.pi fun _ : κ ↦ gaussianReal 0 1) :=
    (memLp_finset_prod_of_all_finite Finset.univ (fun r _ q hq ↦
      (memLp_const _).add ((memLp_eval_pi_gaussianReal (f r) hq).const_mul _)) 1
      (by simp)).integrable le_rfl
  rw [← hmp.map_eq]
  exact (integrable_map_measure (by fun_prop : Continuous (fun y : EuclideanSpace ℝ κ ↦
    ∏ r : Fin d, (Real.exp (-t) • x +
      Real.sqrt (1 - Real.exp (-2 * t)) • y).ofLp (f r))).aestronglyMeasurable
    hmp.measurable.aemeasurable).mpr hcomp

private lemma stdGaussianMehler_prod_injective {κ : Type*} [Fintype κ]
    {f : Fin d → κ} (hf : Function.Injective f) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ κ) :
    stdGaussianMehler t (fun z : EuclideanSpace ℝ κ ↦ ∏ r : Fin d, z.ofLp (f r)) x =
      Real.exp (-(d : ℝ) * t) * ∏ r : Fin d, x.ofLp (f r) := by
  classical
  let m : κ → ℕ := fun k ↦ if k ∈ Finset.univ.image f then 1 else 0
  have hsum : ∑ k : κ, m k = d := by simp [m, Finset.card_image_of_injective _ hf]
  have heval : ∀ z : κ → ℝ, MvPolynomial.eval z (mvHermite m) = ∏ r : Fin d, z (f r) := fun z ↦ by
    rw [eval_mvHermite]
    have hfactor : ∀ k : κ, Polynomial.aeval (z k) (Polynomial.hermite (m k)) =
        if k ∈ Finset.univ.image f then z k else 1 := fun k ↦ by
      dsimp only [m]; split_ifs <;> simp [Polynomial.hermite_zero]
    simp_rw [hfactor, Finset.prod_ite, Finset.prod_const_one, mul_one]
    rw [show Finset.univ.filter (fun k ↦ k ∈ Finset.univ.image f) = Finset.univ.image f by
        ext k; simp, Finset.prod_image fun r _ s _ hrs ↦ hf hrs]
  simpa only [heval, hsum] using stdGaussianMehler_eval_mvHermite ht m x

/-- **Mehler eigenfunction identity for coupled zero-diagonal chaos** (`0 ≤ t`). -/
theorem stdGaussianMehler_multilinearChaos {a : (Fin d → ι) → ℝ} (hdiag : IsZeroDiagonal a)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ ι) :
    stdGaussianMehler t (fun z : EuclideanSpace ℝ ι ↦ multilinearChaos a z.ofLp) x =
      Real.exp (-(d : ℝ) * t) * multilinearChaos a x.ofLp := by
  simp only [stdGaussianMehler_def, multilinearChaos_apply, Finset.mul_sum]
  rw [integral_finset_sum Finset.univ fun i _ ↦
    (integrable_prod_shift_stdGaussian i t x).const_mul (a i)]
  refine Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_const_mul]
    by_cases hi : Function.Injective i
    · have h := stdGaussianMehler_prod_injective hi ht x
      rw [stdGaussianMehler_def] at h; rw [h]; ring
    · rw [hdiag.apply_of_not_injective hi]; ring

/-- **Mehler eigenfunction identity for decoupled chaos** (`0 ≤ t`, arbitrary `a`). -/
theorem stdGaussianMehler_decoupledMultilinearChaos (a : (Fin d → ι) → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d × ι)) :
    stdGaussianMehler t
        (fun z : EuclideanSpace ℝ (Fin d × ι) ↦
          decoupledMultilinearChaos a (fun r j ↦ z.ofLp (r, j))) x =
      Real.exp (-(d : ℝ) * t) * decoupledMultilinearChaos a (fun r j ↦ x.ofLp (r, j)) := by
  simp only [stdGaussianMehler_def, decoupledMultilinearChaos_apply, Finset.mul_sum]
  rw [integral_finset_sum Finset.univ fun i _ ↦
    (integrable_prod_shift_stdGaussian (fun r ↦ (r, i r)) t x).const_mul (a i)]
  refine Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_const_mul]
    have h := stdGaussianMehler_prod_injective (f := fun r : Fin d ↦ (r, i r))
      (fun _ _ hrs ↦ congrArg Prod.fst hrs) ht x
    rw [stdGaussianMehler_def] at h; rw [h]; ring

end PolynomialAndMehler

/-! ### 5. Sharp Nelson–Borell Hypercontractivity (`1 < p ≤ q`) and Frobenius Bounds -/

section Hypercontractivity

private lemma rpow_integral_hypercontractivity_of_eigen {d : ℕ} {κ : Type*} [Fintype κ]
    (P : MvPolynomial κ ℝ) (hcontP : Continuous (fun g : κ → ℝ ↦ MvPolynomial.eval g P))
    (heig : ∀ {t : ℝ}, 0 ≤ t → ∀ x : EuclideanSpace ℝ κ,
      stdGaussianMehler t (fun z : EuclideanSpace ℝ κ ↦ MvPolynomial.eval z.ofLp P) x =
        Real.exp (-(d : ℝ) * t) * MvPolynomial.eval x.ofLp P)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    (∫ g : κ → ℝ, |MvPolynomial.eval g P| ^ q ∂(Measure.pi fun _ : κ ↦ gaussianReal 0 1)) ^
        (1 / q) ≤
      ((q - 1) / (p - 1)) ^ ((d : ℝ) / 2) *
        (∫ g : κ → ℝ, |MvPolynomial.eval g P| ^ p ∂(Measure.pi fun _ : κ ↦ gaussianReal 0 1)) ^
          (1 / p) := by
  have hp1 : 0 < p - 1 := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hq0 : 0 < q := by linarith
  set t : ℝ := (1 / 2 : ℝ) * Real.log ((q - 1) / (p - 1))
  have ht : 0 ≤ t :=
    mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hp1).mpr (by linarith)))
  have hexp_neg_t : Real.exp (-t) = Real.sqrt ((p - 1) / (q - 1)) := by
    rw [show -t = Real.log ((p - 1) / (q - 1)) * (1 / 2) by
        rw [show -t = (1 / 2 : ℝ) * -Real.log ((q - 1) / (p - 1)) by dsimp only [t]; ring,
          ← Real.log_inv, inv_div]; ring,
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hp1 hq1)]
  have hexp_dt : Real.exp ((d : ℝ) * t) = ((q - 1) / (p - 1)) ^ ((d : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos (div_pos hq1 hp1)]; congr 1; dsimp only [t]; ring
  have hnel := hypercontractivity_stdGaussian_mvPolynomial hp hpq ht hexp_neg_t.le P
  simp_rw [heig ht, abs_mul, abs_of_pos (Real.exp_pos _),
    Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _), integral_const_mul,
    Real.mul_rpow (Real.rpow_nonneg (Real.exp_pos _).le q)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q),
    ← Real.rpow_mul (Real.exp_pos _).le, mul_one_div_cancel hq0.ne', Real.rpow_one] at hnel
  have hstd := mul_le_mul_of_nonneg_left hnel (Real.exp_pos ((d : ℝ) * t)).le
  rw [← mul_assoc, ← Real.exp_add, show (d : ℝ) * t + -(d : ℝ) * t = 0 by ring, Real.exp_zero,
    one_mul, hexp_dt] at hstd
  have hmap : ∀ r : ℝ, 0 ≤ r →
      (∫ x : EuclideanSpace ℝ κ, |MvPolynomial.eval x.ofLp P| ^ r
        ∂stdGaussian (EuclideanSpace ℝ κ)) =
      ∫ g : κ → ℝ, |MvPolynomial.eval g P| ^ r ∂(Measure.pi fun _ : κ ↦ gaussianReal 0 1) :=
    fun r hr ↦ by
      rw [← map_pi_eq_stdGaussian (ι := κ)]
      exact integral_map (WithLp.measurable_toLp 2 (κ → ℝ)).aemeasurable
        ((hcontP.comp (EuclideanSpace.equiv κ ℝ).continuous).abs.rpow_const
          fun _ ↦ Or.inr hr).aestronglyMeasurable
  rwa [hmap q hq0.le, hmap p (by linarith)] at hstd
variable {d : ℕ} {ι : Type*} [Fintype ι]
/-- **Sharp Nelson–Borell hypercontractivity for coupled zero-diagonal Gaussian chaos**
(`1 < p ≤ q`). -/
theorem rpow_integral_multilinearChaos_hypercontractivity {a : (Fin d → ι) → ℝ}
    (hdiag : IsZeroDiagonal a) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    (∫ g : ι → ℝ, |multilinearChaos a g| ^ q
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / q) ≤
      ((q - 1) / (p - 1)) ^ ((d : ℝ) / 2) *
        (∫ g : ι → ℝ, |multilinearChaos a g| ^ p
          ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / p) := by
  simpa only [eval_multilinearChaosPoly] using
    rpow_integral_hypercontractivity_of_eigen (multilinearChaosPoly a)
      (by simpa only [eval_multilinearChaosPoly] using continuous_multilinearChaos a)
      (fun ht x ↦ by
        simpa only [eval_multilinearChaosPoly] using stdGaussianMehler_multilinearChaos hdiag ht x)
      hp hpq

/-- **Sharp Nelson–Borell hypercontractivity for decoupled Gaussian chaos** (`1 < p ≤ q`,
arbitrary `a`). -/
theorem rpow_integral_decoupledMultilinearChaos_hypercontractivity (a : (Fin d → ι) → ℝ)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    (∫ g : Fin d → ι → ℝ, |decoupledMultilinearChaos a g| ^ q
        ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / q) ≤
      ((q - 1) / (p - 1)) ^ ((d : ℝ) / 2) *
        (∫ g : Fin d → ι → ℝ, |decoupledMultilinearChaos a g| ^ p
          ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / p) := by
  have hmp := measurePreserving_piProdEquivPi (d := d) (ι := ι) (gaussianReal 0 1)
  rw [← hmp.integral_comp' (g := fun g ↦ |decoupledMultilinearChaos a g| ^ q),
    ← hmp.integral_comp' (g := fun g ↦ |decoupledMultilinearChaos a g| ^ p)]
  change (∫ x : Fin d × ι → ℝ, |decoupledMultilinearChaos a (fun r j ↦ x (r, j))| ^ q
      ∂(Measure.pi fun _ : Fin d × ι ↦ gaussianReal 0 1)) ^ (1 / q) ≤
    ((q - 1) / (p - 1)) ^ ((d : ℝ) / 2) *
      (∫ x : Fin d × ι → ℝ, |decoupledMultilinearChaos a (fun r j ↦ x (r, j))| ^ p
        ∂(Measure.pi fun _ : Fin d × ι ↦ gaussianReal 0 1)) ^ (1 / p)
  simpa only [eval_decoupledChaosPoly] using
    rpow_integral_hypercontractivity_of_eigen (decoupledChaosPoly a)
      (by
        have hcont : Continuous (fun x : Fin d × ι → ℝ ↦
            decoupledMultilinearChaos a (fun r j ↦ x (r, j))) :=
          (continuous_decoupledMultilinearChaos a).comp (by fun_prop)
        simpa only [eval_decoupledChaosPoly] using hcont)
      (fun ht x ↦ by
        simpa only [eval_decoupledChaosPoly] using
          stdGaussianMehler_decoupledMultilinearChaos a ht x) hp hpq

/-- **Frobenius $L^q$ bound for symmetric zero-diagonal coupled Gaussian chaos** (`q ≥ 2`). -/
theorem rpow_integral_multilinearChaos_le_sqrt_factorial_frob {a : (Fin d → ι) → ℝ}
    (hsym : IsSymmetricArray a) (hdiag : IsZeroDiagonal a) {q : ℝ} (hq : 2 ≤ q) :
    (∫ g : ι → ℝ, |multilinearChaos a g| ^ q
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / q) ≤
      (q - 1) ^ ((d : ℝ) / 2) * Real.sqrt (Nat.factorial d) *
        (∑ i : Fin d → ι, (a i) ^ 2) ^ (1 / (2 : ℝ)) := by
  have h := rpow_integral_multilinearChaos_hypercontractivity hdiag (p := 2) (by norm_num) hq
  simp_rw [Real.rpow_two, sq_abs, integral_sq_multilinearChaos_gaussian hsym hdiag] at h
  rw [show ((q - 1) / (2 - 1 : ℝ)) = q - 1 by norm_num,
    Real.mul_rpow (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    ← Real.sqrt_eq_rpow] at h
  simpa [mul_assoc] using h

/-- **Frobenius $L^q$ bound for decoupled Gaussian chaos** (`q ≥ 2`, arbitrary `a`). -/
theorem rpow_integral_decoupledMultilinearChaos_le_frob (a : (Fin d → ι) → ℝ) {q : ℝ}
    (hq : 2 ≤ q) :
    (∫ g : Fin d → ι → ℝ, |decoupledMultilinearChaos a g| ^ q
        ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / q) ≤
      (q - 1) ^ ((d : ℝ) / 2) * (∑ i : Fin d → ι, (a i) ^ 2) ^ (1 / (2 : ℝ)) := by
  have h := rpow_integral_decoupledMultilinearChaos_hypercontractivity a (p := 2) (by norm_num) hq
  simp_rw [Real.rpow_two, sq_abs, integral_sq_decoupledMultilinearChaos_gaussian a] at h
  rwa [show ((q - 1) / (2 - 1 : ℝ)) = q - 1 by norm_num] at h

/-- **Sharp Nelson–Borell hypercontractivity via `HasLaw`** on arbitrary probability spaces. -/
theorem HasLaw.rpow_integral_multilinearChaos_hypercontractivity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : Ω → ι → ℝ}
    (hg : HasLaw g (Measure.pi fun _ : ι ↦ gaussianReal 0 1) μ)
    {a : (Fin d → ι) → ℝ} (hdiag : IsZeroDiagonal a) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    (∫ ω, |multilinearChaos a (g ω)| ^ q ∂μ) ^ (1 / q) ≤
      ((q - 1) / (p - 1)) ^ ((d : ℝ) / 2) * (∫ ω, |multilinearChaos a (g ω)| ^ p ∂μ) ^ (1 / p) := by
  have hcont : ∀ r : ℝ, 0 ≤ r → Continuous (fun x : ι → ℝ ↦ |multilinearChaos a x| ^ r) :=
    fun r hr ↦ (continuous_multilinearChaos a).abs.rpow_const fun _ ↦ Or.inr hr
  rw [show (∫ ω, |multilinearChaos a (g ω)| ^ q ∂μ) = _ from
        hg.integral_comp (hcont q (by linarith)).aestronglyMeasurable,
    show (∫ ω, |multilinearChaos a (g ω)| ^ p ∂μ) = _ from
        hg.integral_comp (hcont p (by linarith)).aestronglyMeasurable]
  exact PaperLib.ProbabilityTheory.rpow_integral_multilinearChaos_hypercontractivity hdiag hp hpq

end Hypercontractivity

/-! ### 6. Reverse Hölder (`0 < p ≤ 2`), $L^1 \to L^q$, Borell Tail, and Paley–Zygmund -/

section MomentsAndTails

private lemma memLp_abs_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → ℝ}
    {r s : ℝ} (hr : 0 < r) (hZ : MemLp Z (ENNReal.ofReal (r * s)) μ) :
    MemLp (fun ω ↦ |Z ω| ^ r) (ENNReal.ofReal s) μ := by
  have h := (memLp_norm_rpow_iff (p := ENNReal.ofReal (r * s)) (q := ENNReal.ofReal r)
    hZ.aestronglyMeasurable (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).mpr hZ
  have hdiv : ENNReal.ofReal (r * s) / ENNReal.ofReal r = ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_div_of_pos hr, mul_div_cancel_left₀ s hr.ne']
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le, hdiv] using h

private lemma rpow_l2_le_lp_of_l4_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {Z : Ω → ℝ} (hZ : ∀ r : ℝ≥0∞, r ≠ ⊤ → MemLp Z r μ)
    (hl4 : (∫ ω, |Z ω| ^ (4 : ℝ) ∂μ) ^ (1 / (4 : ℝ)) ≤
      (3 : ℝ) ^ ((d : ℝ) / 2) * (∫ ω, |Z ω| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)))
    {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    (∫ ω, |Z ω| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤
      (3 : ℝ) ^ ((d : ℝ) * (2 / p - 1)) * (∫ ω, |Z ω| ^ p ∂μ) ^ (1 / p) := by
  rcases eq_or_lt_of_le hp2 with rfl | hp_lt
  · simp
  set I2 : ℝ := ∫ ω, |Z ω| ^ (2 : ℝ) ∂μ; set Ip : ℝ := ∫ ω, |Z ω| ^ p ∂μ
  set I4 : ℝ := ∫ ω, |Z ω| ^ (4 : ℝ) ∂μ
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ ↦ by positivity
  have hIp_nn : 0 ≤ Ip := integral_nonneg fun _ ↦ by positivity
  have hI4_nn : 0 ≤ I4 := integral_nonneg fun _ ↦ by positivity
  rcases eq_or_lt_of_le hI2_nn with hI2_zero | hI2_pos
  · rw [← hI2_zero, Real.zero_rpow (by norm_num)]; positivity
  set α : ℝ := 2 / (4 - p); set β : ℝ := (2 - p) / (4 - p)
  have h4p : 0 < 4 - p := by linarith
  have hα_pos : 0 < α := by positivity
  have hβ_pos : 0 < β := div_pos (by linarith) h4p
  have hconj : (1 / α).HolderConjugate (1 / β) := Real.holderConjugate_iff.mpr
    ⟨by rw [one_div, one_lt_inv_iff₀]; exact ⟨hα_pos, by dsimp [α]; rw [div_lt_one h4p]; linarith⟩,
     by simp only [one_div, inv_inv, α, β]; field_simp; ring⟩
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (ae_of_all _ fun _ ↦ by positivity) (ae_of_all _ fun _ ↦ by positivity)
    (memLp_abs_rpow (r := p * α) (s := 1 / α) (by positivity) (hZ _ ENNReal.ofReal_ne_top))
    (memLp_abs_rpow (r := 4 * β) (s := 1 / β) (by positivity) (hZ _ ENNReal.ofReal_ne_top))
  rw [show (fun ω ↦ |Z ω| ^ (p * α) * |Z ω| ^ (4 * β)) = fun ω ↦ |Z ω| ^ (2 : ℝ) from funext
      fun ω ↦ by
        rw [← Real.rpow_add' (abs_nonneg _) (by positivity)]
        congr 1; dsimp [α, β]; field_simp; ring,
    show (fun ω ↦ (|Z ω| ^ (p * α)) ^ (1 / α)) = fun ω ↦ |Z ω| ^ p from funext fun ω ↦ by
      rw [← Real.rpow_mul (abs_nonneg _), mul_assoc, mul_one_div_cancel hα_pos.ne', mul_one],
    show (fun ω ↦ (|Z ω| ^ (4 * β)) ^ (1 / β)) = fun ω ↦ |Z ω| ^ (4 : ℝ) from funext fun ω ↦ by
      rw [← Real.rpow_mul (abs_nonneg _), mul_assoc, mul_one_div_cancel hβ_pos.ne', mul_one],
    one_div_one_div, one_div_one_div] at hholder
  have hI4_pow : I4 ^ β ≤ (3 : ℝ) ^ (2 * (d : ℝ) * β) * I2 ^ (2 * β) := by
    have h4β := Real.rpow_le_rpow (Real.rpow_nonneg hI4_nn _) hl4 (by positivity : 0 ≤ 4 * β)
    rwa [← Real.rpow_mul hI4_nn, show (1 / (4 : ℝ)) * (4 * β) = β by ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul hI2_nn, show (d : ℝ) / 2 * (4 * β) = 2 * (d : ℝ) * β by ring,
      show (1 / (2 : ℝ)) * (4 * β) = 2 * β by ring] at h4β
  have hcomb : I2 ≤ ((3 : ℝ) ^ (2 * (d : ℝ) * β) * Ip ^ α) * I2 ^ (2 * β) :=
    hholder.trans ((mul_le_mul_of_nonneg_left hI4_pow (by positivity)).trans_eq (by ring))
  have hdiv : I2 ^ (p * α / 2) ≤ (3 : ℝ) ^ (2 * (d : ℝ) * β) * Ip ^ α := by
    have h1 := (div_le_iff₀ (Real.rpow_pos_of_pos hI2_pos (2 * β))).mpr hcomb
    rwa [show I2 / I2 ^ (2 * β) = I2 ^ (1 - 2 * β) by rw [Real.rpow_sub hI2_pos, Real.rpow_one],
      show (1 : ℝ) - 2 * β = p * α / 2 by dsimp only [α, β]; field_simp; ring] at h1
  have hfinal := Real.rpow_le_rpow (by positivity) hdiv (by positivity : 0 ≤ 1 / (p * α))
  rwa [← Real.rpow_mul hI2_nn, show p * α / 2 * (1 / (p * α)) = 1 / 2 by field_simp,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul hIp_nn, show α * (1 / (p * α)) = 1 / p by field_simp,
    show 2 * (d : ℝ) * β * (1 / (p * α)) = (d : ℝ) * (2 / p - 1) by dsimp [α, β]; field_simp]
    at hfinal

private lemma rpow_lq_le_l1_of_hypercontractivity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {Z : Ω → ℝ} (hZ : ∀ r : ℝ≥0∞, r ≠ ⊤ → MemLp Z r μ)
    (hhyp : ∀ {q : ℝ}, 2 ≤ q → (∫ ω, |Z ω| ^ q ∂μ) ^ (1 / q) ≤
      (q - 1) ^ ((d : ℝ) / 2) * (∫ ω, |Z ω| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)))
    {q : ℝ} (hq : 1 ≤ q) :
    (∫ ω, |Z ω| ^ q ∂μ) ^ (1 / q) ≤
      (3 : ℝ) ^ d * (max (q - 1) 1) ^ ((d : ℝ) / 2) * ∫ ω, |Z ω| ∂μ := by
  have hl2_l1 : (∫ ω, |Z ω| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤ (3 : ℝ) ^ d * ∫ ω, |Z ω| ∂μ := by
    have h4 := hhyp (q := 4) (by norm_num); rw [show (4 - 1 : ℝ) = 3 by norm_num] at h4
    have h := rpow_l2_le_lp_of_l4_bound hZ h4 (p := 1) (by norm_num) (by norm_num)
    rw [show (2 / 1 - 1 : ℝ) = 1 by norm_num, mul_one, Real.rpow_natCast, one_div_one,
      Real.rpow_one] at h; simpa only [Real.rpow_one] using h
  by_cases hq2 : 2 ≤ q
  · rw [max_eq_left (by linarith)]
    exact (hhyp hq2).trans ((mul_le_mul_of_nonneg_left hl2_l1 (by positivity)).trans_eq (by ring))
  · push Not at hq2
    have hmono : (∫ ω, |Z ω| ^ q ∂μ) ^ (1 / q) ≤ (∫ ω, |Z ω| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
      have hto := ENNReal.toReal_mono (hZ (ENNReal.ofReal 2) ENNReal.ofReal_ne_top).eLpNorm_ne_top
        (eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := Z) (ENNReal.ofReal_le_ofReal hq2.le))
      rwa [eLpNorm_toReal_eq_rpow_integral (by linarith) (hZ _ ENNReal.ofReal_ne_top),
        eLpNorm_toReal_eq_rpow_integral (by norm_num) (hZ _ ENNReal.ofReal_ne_top)] at hto
    have hmax_ge : (1 : ℝ) ≤ (max (q - 1) 1) ^ ((d : ℝ) / 2) :=
      Real.one_le_rpow (le_max_right _ _) (by positivity)
    have hl1_nn : 0 ≤ ∫ ω, |Z ω| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
    exact ((hmono.trans hl2_l1).trans_eq (by ring : (3 : ℝ) ^ d * _ = (3 : ℝ) ^ d * 1 * _)).trans
      (by gcongr)

private lemma measureReal_tail_le_of_hypercontractivity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} (hd : 1 ≤ d) {Z : Ω → ℝ}
    (hZ : ∀ r : ℝ≥0∞, r ≠ ⊤ → MemLp Z r μ)
    (hhyp : ∀ {q : ℝ}, 2 ≤ q → (∫ ω, |Z ω| ^ q ∂μ) ^ (1 / q) ≤
      (q - 1) ^ ((d : ℝ) / 2) * (∫ ω, |Z ω| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t * (∫ x, |Z x| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) < |Z ω|} ≤
      Real.exp 2 * Real.exp (-((t / Real.exp 1) ^ ((2 : ℝ) / d))) := by
  set σ : ℝ := (∫ x, |Z x| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
  have hI2_nn : 0 ≤ ∫ x, |Z x| ^ (2 : ℝ) ∂μ := integral_nonneg fun _ ↦ by positivity
  have hσ_nn : 0 ≤ σ := Real.rpow_nonneg hI2_nn _
  rcases eq_or_lt_of_le hσ_nn with hσ_zero | hσ_pos
  · have hI2_zero : ∫ x, |Z x| ^ (2 : ℝ) ∂μ = 0 := by
      rw [← show σ ^ (2 : ℝ) = ∫ x, |Z x| ^ (2 : ℝ) ∂μ by
        dsimp [σ]; rw [← Real.rpow_mul hI2_nn]; norm_num, ← hσ_zero, Real.zero_rpow (by norm_num)]
    have hae_zero := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
      (integrable_abs_rpow_of_memLp (p := 2) (by norm_num)
        (hZ _ ENNReal.ofReal_ne_top))).mp hI2_zero
    have hμ_zero : μ {ω | t * σ < |Z ω|} = 0 := by
      rw [← hσ_zero, mul_zero]; exact measure_mono_null (fun ω (hω : 0 < |Z ω|) ↦ by
        simp only [Pi.zero_apply]; exact (Real.rpow_pos_of_pos hω 2).ne') hae_zero
    rw [Measure.real, hμ_zero, ENNReal.toReal_zero]; positivity
  set q : ℝ := (t / Real.exp 1) ^ ((2 : ℝ) / d)
  by_cases hq2 : q < 2
  · calc μ.real {ω | t * σ < |Z ω|} ≤ 1 := measureReal_le_one
      _ = Real.exp 2 * Real.exp (-2) := by rw [← Real.exp_add]; norm_num
      _ ≤ Real.exp 2 * Real.exp (-q) := by gcongr
  · push Not at hq2
    have hq0 : 0 < q := by linarith
    have hq1_nn : 0 ≤ q - 1 := by linarith
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have ht_pos : 0 < t := lt_of_le_of_ne ht fun ht0 ↦ by
      have : q = 0 := by dsimp [q]; rw [← ht0, zero_div, Real.zero_rpow (by positivity)]
      linarith
    have htσ_pos : 0 < t * σ := mul_pos ht_pos hσ_pos
    have hprob_le : μ.real {ω | t * σ < |Z ω|} ≤ (∫ ω, |Z ω| ^ q ∂μ) / (t * σ) ^ q := by
      rw [le_div_iff₀' (Real.rpow_pos_of_pos htσ_pos q)]
      exact (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω ↦
        Real.rpow_le_rpow htσ_pos.le (Set.mem_ofPred.mp hω).le hq0.le) (by positivity)).trans
        (MeasureTheory.mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
          (integrable_abs_rpow_of_memLp hq0 (hZ _ ENNReal.ofReal_ne_top)) ((t * σ) ^ q))
    have hmom : ∫ ω, |Z ω| ^ q ∂μ ≤ ((q - 1) ^ ((d : ℝ) / 2) * σ) ^ q := by
      have h := Real.rpow_le_rpow (by positivity) (hhyp hq2) hq0.le
      rwa [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
        one_div_mul_cancel hq0.ne', Real.rpow_one] at h
    have hq_pow : q ^ ((d : ℝ) / 2) = t / Real.exp 1 := by
      dsimp only [q]; rw [← Real.rpow_mul (by positivity),
        show (2 : ℝ) / d * ((d : ℝ) / 2) = 1 by field_simp, Real.rpow_one]
    calc μ.real {ω | t * σ < |Z ω|}
        ≤ ((q - 1) ^ ((d : ℝ) / 2) * σ) ^ q / (t * σ) ^ q :=
          hprob_le.trans (div_le_div_of_nonneg_right hmom (by positivity))
      _ = ((q - 1) ^ ((d : ℝ) / 2) / t) ^ q := by
          rw [Real.mul_rpow (by positivity) hσ_pos.le, Real.mul_rpow ht_pos.le hσ_pos.le,
            mul_div_mul_right _ _ (Real.rpow_pos_of_pos hσ_pos q).ne',
            Real.div_rpow (by positivity) ht_pos.le]
      _ ≤ (q ^ ((d : ℝ) / 2) / t) ^ q := by gcongr; linarith
      _ = Real.exp (-q) := by
          rw [hq_pow, div_div_cancel_left₀ ht_pos.ne', ← Real.exp_neg, ← Real.exp_mul]; ring_nf
      _ ≤ Real.exp 2 * Real.exp (-q) := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (Real.one_le_exp (by norm_num)) (Real.exp_pos _).le

private lemma measureReal_paleyZygmund_ge_of_l4_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} {Z : Ω → ℝ}
    (hZ_meas : Measurable Z) (hZ : ∀ r : ℝ≥0∞, r ≠ ⊤ → MemLp Z r μ)
    (hl4 : (∫ ω, |Z ω| ^ (4 : ℝ) ∂μ) ^ (1 / (4 : ℝ)) ≤
      (3 : ℝ) ^ ((d : ℝ) / 2) * (∫ ω, |Z ω| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hσ : 0 < (∫ ω, |Z ω| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) :
    (1 - θ ^ 2) ^ 2 / (3 : ℝ) ^ (2 * d) ≤
      μ.real {ω | θ * (∫ x, |Z x| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤ |Z ω|} := by
  set σ : ℝ := (∫ x, |Z x| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
  set m : ℝ := ∫ x, |Z x| ^ (2 : ℝ) ∂μ; set A : Set Ω := {ω | θ * σ ≤ |Z ω|}
  have hm_nn : 0 ≤ m := integral_nonneg fun _ ↦ by positivity
  have hm_eq : σ ^ 2 = m := by
    dsimp only [σ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm_nn]; norm_num [m]
  have hm_pos : 0 < m := by rw [← hm_eq]; positivity
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hZ_meas)
  have hY_int := integrable_abs_rpow_of_memLp (p := 2) (by norm_num) (hZ _ ENNReal.ofReal_ne_top)
  have hsplit := integral_add_compl hA_meas hY_int
  have hAc_le : ∫ ω in Aᶜ, |Z ω| ^ (2 : ℝ) ∂μ ≤ θ ^ 2 * m := by
    calc ∫ ω in Aᶜ, |Z ω| ^ (2 : ℝ) ∂μ ≤ ∫ _ in Aᶜ, (θ ^ 2 * m) ∂μ :=
          setIntegral_mono_on hY_int.integrableOn (integrableOn_const (hs := measure_ne_top μ Aᶜ))
            hA_meas.compl fun ω hω ↦ by
              simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, A] at hω
              rw [Real.rpow_two, ← hm_eq, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hω.le 2
      _ = μ.real Aᶜ * (θ ^ 2 * m) := by simp [Measure.real]
      _ ≤ θ ^ 2 * m := by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right measureReal_le_one (mul_nonneg (sq_nonneg _) hm_nn)
  have hCS : ∫ ω in A, |Z ω| ^ (2 : ℝ) ∂μ ≤
      (∫ ω, |Z ω| ^ (4 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) * (μ.real A) ^ (1 / (2 : ℝ)) := by
    let ind : Ω → ℝ := A.indicator (fun _ ↦ 1)
    rw [← integral_indicator hA_meas, show A.indicator (fun ω ↦ |Z ω| ^ (2 : ℝ)) =
      fun ω ↦ |Z ω| ^ (2 : ℝ) * ind ω from funext fun ω ↦ by by_cases hω : ω ∈ A <;> simp [ind, hω]]
    have h := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (g := ind) (ae_of_all _ fun _ ↦ by positivity)
      (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      (memLp_abs_rpow (r := 2) (s := 2) (by norm_num) (hZ _ ENNReal.ofReal_ne_top))
      ((memLp_const (1 : ℝ)).indicator hA_meas.nullMeasurableSet)
    have hind_int : ∫ ω, ind ω ∂μ = μ.real A := integral_indicator_one hA_meas
    simpa only [show ∀ ω, (|Z ω| ^ (2 : ℝ)) ^ (2 : ℝ) = |Z ω| ^ (4 : ℝ) from fun ω ↦ by
        rw [← Real.rpow_mul (abs_nonneg _)]; norm_num,
      show ∀ ω, (ind ω) ^ (2 : ℝ) = ind ω from fun ω ↦ by by_cases hω : ω ∈ A <;> simp [ind, hω],
      hind_int] using h
  have hI4_nn : 0 ≤ ∫ ω, |Z ω| ^ (4 : ℝ) ∂μ := integral_nonneg fun _ ↦ by positivity
  have hsq := pow_le_pow_left₀ (mul_nonneg (by nlinarith : 0 ≤ 1 - θ ^ 2) hm_nn)
    ((by linarith : (1 - θ ^ 2) * m ≤ ∫ ω in A, |Z ω| ^ (2 : ℝ) ∂μ).trans hCS) 2
  rw [mul_pow, mul_pow,
    show ((∫ ω, |Z ω| ^ (4 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ 2 = ∫ ω, |Z ω| ^ (4 : ℝ) ∂μ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hI4_nn]; norm_num,
    show ((μ.real A) ^ (1 / (2 : ℝ))) ^ 2 = μ.real A by
      rw [← Real.rpow_natCast, ← Real.rpow_mul measureReal_nonneg]; norm_num] at hsq
  have hI4_le : ∫ ω, |Z ω| ^ (4 : ℝ) ∂μ ≤ (3 : ℝ) ^ (2 * d) * m ^ 2 := by
    have h4 := Real.rpow_le_rpow (by positivity) hl4 (by norm_num : (0 : ℝ) ≤ 4)
    rwa [← Real.rpow_mul hI4_nn, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hm_nn,
      show (1 / (4 : ℝ)) * 4 = 1 by norm_num, Real.rpow_one,
      show (1 / (2 : ℝ)) * 4 = 2 by norm_num, Real.rpow_two,
      show (d : ℝ) / 2 * 4 = ((2 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h4
  have hle := hsq.trans (mul_le_mul_of_nonneg_right hI4_le measureReal_nonneg)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ (2 * d))]
  exact le_of_mul_le_mul_right (by linarith : (1 - θ ^ 2) ^ 2 * m ^ 2 ≤
    (μ.real A * (3 : ℝ) ^ (2 * d)) * m ^ 2) (pow_pos hm_pos 2)
variable {d : ℕ} {ι : Type*} [Fintype ι]

private lemma multilinearChaos_l2_hyp {a : (Fin d → ι) → ℝ} (hdiag : IsZeroDiagonal a)
    {r : ℝ} (hr : 2 ≤ r) :
    (∫ g : ι → ℝ, |multilinearChaos a g| ^ r
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / r) ≤
      (r - 1) ^ ((d : ℝ) / 2) * (∫ g : ι → ℝ, |multilinearChaos a g| ^ (2 : ℝ)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / (2 : ℝ)) := by
  have h := rpow_integral_multilinearChaos_hypercontractivity hdiag (p := 2) (by norm_num) hr
  rwa [show (r - 1) / (2 - 1 : ℝ) = r - 1 by norm_num] at h

private lemma decoupledMultilinearChaos_l2_hyp (a : (Fin d → ι) → ℝ) {r : ℝ} (hr : 2 ≤ r) :
    (∫ g : Fin d → ι → ℝ, |decoupledMultilinearChaos a g| ^ r
        ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / r) ≤
      (r - 1) ^ ((d : ℝ) / 2) * (∫ g : Fin d → ι → ℝ, |decoupledMultilinearChaos a g| ^ (2 : ℝ)
        ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / (2 : ℝ)) := by
  have h := rpow_integral_decoupledMultilinearChaos_hypercontractivity a (p := 2) (by norm_num) hr
  rwa [show (r - 1) / (2 - 1 : ℝ) = r - 1 by norm_num] at h

/-- **Reverse Hölder $L^2$-to-$L^p$ comparison** (`0 < p ≤ 2`) for zero-diagonal coupled chaos. -/
theorem rpow_integral_multilinearChaos_l2_le_lp {a : (Fin d → ι) → ℝ}
    (hdiag : IsZeroDiagonal a) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    (∫ g : ι → ℝ, |multilinearChaos a g| ^ (2 : ℝ)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / (2 : ℝ)) ≤
      (3 : ℝ) ^ ((d : ℝ) * (2 / p - 1)) * (∫ g : ι → ℝ, |multilinearChaos a g| ^ p
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / p) := by
  have h4 := multilinearChaos_l2_hyp hdiag (r := 4) (by norm_num)
  rw [show (4 - 1 : ℝ) = 3 by norm_num] at h4
  exact rpow_l2_le_lp_of_l4_bound (fun _ hr ↦ memLp_multilinearChaos_gaussian a hr) h4 hp hp2

/-- **$L^2$-to-$L^1$ moment comparison** for coupled chaos: `‖S_d‖_2 ≤ 3^d ‖S_d‖_1`. -/
theorem rpow_integral_multilinearChaos_l2_le_l1 {a : (Fin d → ι) → ℝ} (hdiag : IsZeroDiagonal a) :
    (∫ g : ι → ℝ, |multilinearChaos a g| ^ (2 : ℝ)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / (2 : ℝ)) ≤
      (3 : ℝ) ^ d * ∫ g : ι → ℝ, |multilinearChaos a g|
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have h := rpow_integral_multilinearChaos_l2_le_lp hdiag (p := 1) (by norm_num) (by norm_num)
  rw [show (2 / 1 - 1 : ℝ) = 1 by norm_num, mul_one, Real.rpow_natCast, one_div_one,
    Real.rpow_one] at h
  simpa only [Real.rpow_one] using h

/-- **Reverse Hölder $L^2$-to-$L^p$ comparison** (`0 < p ≤ 2`) for decoupled chaos. -/
theorem rpow_integral_decoupledMultilinearChaos_l2_le_lp (a : (Fin d → ι) → ℝ)
    {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    (∫ g : Fin d → ι → ℝ, |decoupledMultilinearChaos a g| ^ (2 : ℝ)
        ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / (2 : ℝ)) ≤
      (3 : ℝ) ^ ((d : ℝ) * (2 / p - 1)) * (∫ g : Fin d → ι → ℝ, |decoupledMultilinearChaos a g| ^ p
        ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / p) := by
  have h4 := decoupledMultilinearChaos_l2_hyp a (r := 4) (by norm_num)
  rw [show (4 - 1 : ℝ) = 3 by norm_num] at h4
  exact rpow_l2_le_lp_of_l4_bound (fun _ hr ↦ memLp_decoupledMultilinearChaos_gaussian a hr)
    h4 hp hp2

/-- **$L^1$-to-$L^q$ comparison** (`q ≥ 1`) for zero-diagonal coupled Gaussian chaos. -/
theorem rpow_integral_multilinearChaos_lq_le_l1 {a : (Fin d → ι) → ℝ}
    (hdiag : IsZeroDiagonal a) {q : ℝ} (hq : 1 ≤ q) :
    (∫ g : ι → ℝ, |multilinearChaos a g| ^ q
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / q) ≤
      (3 : ℝ) ^ d * (max (q - 1) 1) ^ ((d : ℝ) / 2) *
        ∫ g : ι → ℝ, |multilinearChaos a g| ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  rpow_lq_le_l1_of_hypercontractivity (fun _ hr ↦ memLp_multilinearChaos_gaussian a hr)
    (fun hr ↦ multilinearChaos_l2_hyp hdiag hr) hq

/-- **$L^1$-to-$L^q$ comparison** (`q ≥ 1`) for decoupled Gaussian chaos (arbitrary `a`). -/
theorem rpow_integral_decoupledMultilinearChaos_lq_le_l1 (a : (Fin d → ι) → ℝ)
    {q : ℝ} (hq : 1 ≤ q) :
    (∫ g : Fin d → ι → ℝ, |decoupledMultilinearChaos a g| ^ q
        ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / q) ≤
      (3 : ℝ) ^ d * (max (q - 1) 1) ^ ((d : ℝ) / 2) *
        ∫ g : Fin d → ι → ℝ, |decoupledMultilinearChaos a g|
          ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  rpow_lq_le_l1_of_hypercontractivity (fun _ hr ↦ memLp_decoupledMultilinearChaos_gaussian a hr)
    (fun hr ↦ decoupledMultilinearChaos_l2_hyp a hr) hq

/-- **Borell stretched-exponential tail bound** (`d ≥ 1`, `t ≥ 0`) for coupled chaos. -/
theorem measureReal_multilinearChaos_tail_le (hd : 1 ≤ d) {a : (Fin d → ι) → ℝ}
    (hdiag : IsZeroDiagonal a) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real
        {g : ι → ℝ | t * (∫ x : ι → ℝ, |multilinearChaos a x| ^ (2 : ℝ)
          ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / (2 : ℝ)) < |multilinearChaos a g|} ≤
      Real.exp 2 * Real.exp (-((t / Real.exp 1) ^ ((2 : ℝ) / d))) :=
  measureReal_tail_le_of_hypercontractivity hd (fun _ hr ↦ memLp_multilinearChaos_gaussian a hr)
    (fun hr ↦ multilinearChaos_l2_hyp hdiag hr) ht

/-- **Borell stretched-exponential tail bound** (`d ≥ 1`, `t ≥ 0`) for decoupled chaos. -/
theorem measureReal_decoupledMultilinearChaos_tail_le (hd : 1 ≤ d) (a : (Fin d → ι) → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1).real
        {g : Fin d → ι → ℝ | t * (∫ x : Fin d → ι → ℝ, |decoupledMultilinearChaos a x| ^ (2 : ℝ)
          ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / (2 : ℝ)) <
          |decoupledMultilinearChaos a g|} ≤
      Real.exp 2 * Real.exp (-((t / Real.exp 1) ^ ((2 : ℝ) / d))) :=
  measureReal_tail_le_of_hypercontractivity hd
    (fun _ hr ↦ memLp_decoupledMultilinearChaos_gaussian a hr)
    (fun hr ↦ decoupledMultilinearChaos_l2_hyp a hr) ht

/-- **Paley–Zygmund lower tail bound** (`0 ≤ θ < 1`, `σ > 0`) for coupled zero-diagonal chaos. -/
theorem measureReal_multilinearChaos_paleyZygmund_ge {a : (Fin d → ι) → ℝ}
    (hdiag : IsZeroDiagonal a) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hσ : 0 < (∫ g : ι → ℝ, |multilinearChaos a g| ^ (2 : ℝ)
      ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / (2 : ℝ))) :
    (1 - θ ^ 2) ^ 2 / (3 : ℝ) ^ (2 * d) ≤
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real
        {g : ι → ℝ | θ * (∫ x : ι → ℝ, |multilinearChaos a x| ^ (2 : ℝ)
          ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / (2 : ℝ)) ≤
            |multilinearChaos a g|} := by
  have h4 := multilinearChaos_l2_hyp hdiag (r := 4) (by norm_num)
  rw [show (4 - 1 : ℝ) = 3 by norm_num] at h4
  exact measureReal_paleyZygmund_ge_of_l4_bound (measurable_multilinearChaos a)
    (fun _ hr ↦ memLp_multilinearChaos_gaussian a hr) h4 hθ0 hθ1 hσ

end MomentsAndTails

/-! ### 7. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma sum_fin2_fun_eq (f : (Fin 2 → Fin 2) → ℝ) :
    (∑ i : Fin 2 → Fin 2, f i) = f ![0, 0] + f ![0, 1] + (f ![1, 0] + f ![1, 1]) := by
  rw [Fintype.sum_equiv (piFinTwoEquiv fun _ ↦ Fin 2) _
    (fun p : Fin 2 × Fin 2 ↦ f ![p.1, p.2]) (fun i ↦ by congr 1; ext r; fin_cases r <;> rfl)]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma eq_of_not_injective_fin2 {i : Fin 2 → Fin 2} (hi : ¬ Function.Injective i) :
    i 0 = i 1 := by
  by_contra hne; exact hi fun r s hrs ↦ by fin_cases r <;> fin_cases s <;> simp_all

-- (a) Non-degenerate `d = 2, ι = Fin 2` symmetric zero-diagonal Gaussian chaos (`a 01 = a 10 = 1`).
example :
    let γ₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
    let ρ₂ : Measure (Fin 2 → ℝ) :=
      Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
    ∃ a : (Fin 2 → Fin 2) → ℝ, IsSymmetricArray a ∧ IsZeroDiagonal a ∧
      (∫ g, |multilinearChaos a g| ^ (2 : ℝ) ∂γ₂) ^ (1 / (2 : ℝ)) = 2 ∧
      (∫ g, |multilinearChaos a g| ^ (4 : ℝ) ∂γ₂) ^ (1 / (4 : ℝ)) ≤ 3 * 2 ∧
      (2 : ℝ) ≤ (3 : ℝ) ^ 2 * ∫ g, |multilinearChaos a g| ∂γ₂ ∧
      (2 / Real.pi) ^ ((2 : ℝ) / 2) *
        (∫ ε, |multilinearChaos a ε| ^ (2 : ℝ) ∂ρ₂) ^ (1 / (2 : ℝ)) ≤ 2 ∧
      γ₂.real {g | (2 : ℝ) * 2 < |multilinearChaos a g|} ≤
        Real.exp 2 * Real.exp (-(((2 : ℝ) / Real.exp 1) ^ ((2 : ℝ) / (2 : ℕ)))) ∧
      (1 - (1 / 2 : ℝ) ^ 2) ^ 2 / (3 : ℝ) ^ (2 * 2) ≤
        γ₂.real {g | (1 / 2 : ℝ) * 2 ≤ |multilinearChaos a g|} := by
  dsimp only; let a : (Fin 2 → Fin 2) → ℝ := fun i ↦ if i 0 ≠ i 1 then 1 else 0
  have hsym : IsSymmetricArray a := (isSymmetricArray_def a).mpr fun i σ ↦ by
    have h01 : σ 0 ≠ σ 1 := fun h ↦ by have := σ.injective h; norm_num at this
    have hne : (i (σ 0) ≠ i (σ 1)) ↔ (i 0 ≠ i 1) := by
      generalize h0 : σ 0 = u; generalize h1 : σ 1 = v; rw [h0, h1] at h01
      fin_cases u <;> fin_cases v <;> simp_all [ne_comm]
    simp only [a, Function.comp_apply, hne]
  have hdiag : IsZeroDiagonal a :=
    (isZeroDiagonal_def a).mpr fun i hi ↦ by simp [a, eq_of_not_injective_fin2 hi]
  have hsum : ∑ i : Fin 2 → Fin 2, (a i) ^ 2 = 2 := by rw [sum_fin2_fun_eq]; norm_num [a]
  have hσ : (∫ g : Fin 2 → ℝ, |multilinearChaos a g| ^ (2 : ℝ)
      ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)) ^ (1 / (2 : ℝ)) = 2 := by
    simp_rw [Real.rpow_two, sq_abs, integral_sq_multilinearChaos_gaussian hsym hdiag, hsum]
    rw [← Real.sqrt_eq_rpow]; norm_num [Nat.factorial]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨a, hsym, hdiag, hσ, ?_, ?_, ?_, ?_, ?_⟩
  · have h := rpow_integral_multilinearChaos_hypercontractivity hdiag (p := 2) (q := 4)
      (by norm_num) (by norm_num); rw [hσ] at h
    rwa [show ((4 - 1) / (2 - 1 : ℝ)) ^ (((2 : ℕ) : ℝ) / 2) = 3 by norm_num] at h
  · have h := rpow_integral_multilinearChaos_l2_le_l1 hdiag; rwa [hσ] at h
  · have h := rpow_integral_rademacher_le_multilinearChaos_gaussian hdiag (p := 2) (by norm_num)
    rwa [hσ] at h
  · have h := measureReal_multilinearChaos_tail_le (d := 2) (by norm_num) hdiag (t := 2)
      (by norm_num); rwa [hσ] at h
  · have h := measureReal_multilinearChaos_paleyZygmund_ge hdiag (θ := 1 / 2) (by norm_num)
      (by norm_num) (by rw [hσ]; norm_num); rwa [hσ] at h

-- (b) Sharpness of zero-diagonal for Mehler eigenfunction identity and Gaussian convex contraction.
example :
    let a : (Fin 2 → Fin 1) → ℝ := fun _ ↦ 1
    let γ₁ : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1
    ¬ IsZeroDiagonal a ∧
      stdGaussianMehler 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ multilinearChaos a z.ofLp) 0 ≠
        Real.exp (-(2 : ℝ) * 1) * multilinearChaos a (0 : EuclideanSpace ℝ (Fin 1)).ofLp ∧
      ∫ g, (-multilinearChaos a g) ∂γ₁ < ∫ g, (-multilinearChaos a (fun _ ↦ 0 * g 0)) ∂γ₁ := by
  dsimp only
  have hval : ∀ g : Fin 1 → ℝ, multilinearChaos (fun _ : Fin 2 → Fin 1 ↦ (1 : ℝ)) g = (g 0) ^ 2 :=
    fun g ↦ by simp [multilinearChaos_apply, Fin.prod_univ_two, sq]
  have hsq : ∫ g : Fin 1 → ℝ, (g 0) ^ 2 ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) = 1 := by
    rw [integral_eval_pi_gaussianReal_comp (0 : Fin 1) (f := fun x : ℝ ↦ x ^ 2)
      (measurable_id.pow_const 2)]
    have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    rw [variance_eq_integral aemeasurable_id] at hv; simpa [integral_id_gaussianReal] using hv
  refine ⟨fun h ↦ by
      have := h.apply_of_not_injective (i := fun _ ↦ 0) fun hinj ↦ by
        have : (0 : Fin 2) = 1 := hinj rfl; norm_num at this
      norm_num at this, ?_, ?_⟩
  · rw [stdGaussianMehler_def]; simp_rw [hval]
    rw [show (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 from rfl, zero_pow (by norm_num : 2 ≠ 0),
      mul_zero]
    have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1))
        (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
      ⟨WithLp.measurable_toLp 2 (Fin 1 → ℝ), map_pi_eq_stdGaussian⟩
    rw [← integral_comp_measurePreserving hmp (by fun_prop : Continuous (fun y :
      EuclideanSpace ℝ (Fin 1) ↦ ((Real.exp (-1) • (0 : EuclideanSpace ℝ (Fin 1)) +
        Real.sqrt (1 - Real.exp (-2 * 1)) • y).ofLp 0) ^ 2)).aestronglyMeasurable]
    have h1 : ∀ g : Fin 1 → ℝ, ((Real.exp (-1) • (0 : EuclideanSpace ℝ (Fin 1)) +
        Real.sqrt (1 - Real.exp (-2 * 1)) • WithLp.toLp 2 g).ofLp 0) ^ 2 =
          (1 - Real.exp (-2)) * (g 0) ^ 2 := fun g ↦ by
      simp only [smul_zero, zero_add, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [Real.sq_sqrt (by linarith [Real.exp_le_one_iff.mpr (by norm_num : (-2 * 1 : ℝ) ≤ 0)])]
      ring_nf
    simp_rw [h1, integral_const_mul, hsq, mul_one]
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
  · simp_rw [hval, zero_mul, zero_pow (by norm_num : 2 ≠ 0), neg_zero, integral_const,
      integral_neg, hsq]; norm_num

end Witnesses

end PaperLib.ProbabilityTheory

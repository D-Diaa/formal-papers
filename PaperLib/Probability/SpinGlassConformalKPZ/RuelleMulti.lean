module

public import PaperLib.Probability.SpinGlassConformalKPZ.RuelleCascade

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Vector-Valued Ruelle Probability Trees and Multi-Copy Cascade Factorization

Generalizes `RuelleState k B`, `ruelleTreeZ`, `cascadeExp`, and `ruelle_one_sub_exp_le` from 1D
Gaussian increments to `M`-dimensional vector Gaussian increments `z : Fin M → ℝ`, proves
exact product factorization of `cascadeVecExp` for separable `(2 * cosh) ⊗ exp` leaf functions,
and connects `RuelleVecState k B M` to `RuelleWeightState k B × (Fin M → RuelleGaussState k B)`.
-/

@[expose] public section

open MeasureTheory Filter Finset Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### Vector-leaf Ruelle states and measures -/

section RuelleVecDefs

/-- Recursive `k`-level Ruelle tree state space with `M`-dimensional standard Gaussian increments
at each node. -/
abbrev RuelleVecState : (k : ℕ) → (Fin k → ℕ) → ℕ → Type
  | 0, _, _ => Unit
  | k + 1, B, M => Fin (B 0) → ℝ × (Fin M → ℝ) × RuelleVecState k (B ∘ Fin.succ) M

instance instMeasurableSpaceRuelleVecState :
    ∀ {k : ℕ} (B : Fin k → ℕ) (M : ℕ), MeasurableSpace (RuelleVecState k B M)
  | 0, _, _ => inferInstanceAs (MeasurableSpace Unit)
  | _ + 1, B, M =>
    @MeasurableSpace.pi _ _ fun _ ↦
      @Prod.instMeasurableSpace _ _ _
        (@Prod.instMeasurableSpace _ _ _ (instMeasurableSpaceRuelleVecState (B ∘ Fin.succ) M))

/-- Canonical product probability measure on `RuelleVecState k B M`. -/
noncomputable def ruelleVecMeasure :
    (k : ℕ) → (B : Fin k → ℕ) → (M : ℕ) → Measure (RuelleVecState k B M)
  | 0, _, _ => Measure.dirac ()
  | k + 1, B, M =>
    Measure.pi fun _ : Fin (B 0) ↦
      unitIntervalMeasure.prod
        ((Measure.pi fun _ : Fin M ↦ gaussianReal 0 1).prod
          (ruelleVecMeasure k (B ∘ Fin.succ) M))

instance instIsProbabilityMeasureRuelleVecMeasure :
    ∀ (k : ℕ) (B : Fin k → ℕ) (M : ℕ), IsProbabilityMeasure (ruelleVecMeasure k B M)
  | 0, _, _ => Measure.dirac.isProbabilityMeasure
  | k + 1, B, M =>
    let γM : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ gaussianReal 0 1
    let μsub := ruelleVecMeasure k (B ∘ Fin.succ) M
    have hsub : IsProbabilityMeasure μsub := instIsProbabilityMeasureRuelleVecMeasure k _ M
    let μ₂ := γM.prod μsub
    have hμ₂ : IsProbabilityMeasure μ₂ := @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _
      (@Measure.pi.instIsProbabilityMeasure _ _ _ _ _ (fun _ ↦ inferInstance)) hsub
    let μ₀ := unitIntervalMeasure.prod μ₂
    have hμ₀ : IsProbabilityMeasure μ₀ :=
      @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _
        instIsProbabilityMeasureUnitIntervalMeasure hμ₂
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ (fun _ : Fin (B 0) ↦ μ₀) (fun _ ↦ hμ₀)

lemma integrable_const_ruelleVec {k M : ℕ} (B : Fin k → ℕ) (c : ℝ) :
    Integrable (fun _ : RuelleVecState k B M ↦ c) (ruelleVecMeasure k B M) :=
  integrable_const c

/-- Admissibility of a vector leaf function `G : (Fin M → ℝ) → ℝ` with uniform constants `(A, C)`.
-/
def AdmissibleVecLeaf {M : ℕ} (G : (Fin M → ℝ) → ℝ) (A : ℝ) (C : Fin M → ℝ) : Prop :=
  Continuous G ∧ (∀ j : Fin M, 0 ≤ C j) ∧
    ∀ x : Fin M → ℝ,
      Real.exp (-A - ∑ j : Fin M, C j * |x j|) ≤ G x ∧
        G x ≤ Real.exp (A + ∑ j : Fin M, C j * |x j|)

lemma admissibleVecLeaf_pos {M : ℕ} {G : (Fin M → ℝ) → ℝ} {A : ℝ} {C : Fin M → ℝ}
    (hG : AdmissibleVecLeaf G A C) (x : Fin M → ℝ) : 0 < G x :=
  lt_of_lt_of_le (Real.exp_pos _) (hG.2.2 x).1

lemma admissibleVecLeaf_abs_log_le {M : ℕ} {G : (Fin M → ℝ) → ℝ} {A : ℝ} {C : Fin M → ℝ}
    (hG : AdmissibleVecLeaf G A C) (x : Fin M → ℝ) :
    |Real.log (G x)| ≤ |A| + ∑ j : Fin M, C j * |x j| := by
  have hpos := admissibleVecLeaf_pos hG x
  have h1 := Real.log_le_log (Real.exp_pos _) (hG.2.2 x).1
  have h2 := Real.log_le_log hpos (hG.2.2 x).2
  rw [Real.log_exp] at h1 h2
  exact abs_le.mpr ⟨by linarith [le_abs_self A, h1], by linarith [le_abs_self A, h2]⟩

/-- A.e. regularity predicate on `RuelleVecState k B M`: all Pareto uniforms lie in `(0, 1)`. -/
def RuelleVecGood : {k M : ℕ} → {B : Fin k → ℕ} → RuelleVecState k B M → Prop
  | 0, _, _, _ => True
  | _ + 1, _, _, ω => ∀ i, (ω i).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ RuelleVecGood (ω i).2.2

lemma ae_ruelleVecGood : ∀ {k M : ℕ} (B : Fin k → ℕ),
    ∀ᵐ ω ∂(ruelleVecMeasure k B M), RuelleVecGood ω
  | 0, _, _ => ae_of_all _ fun _ ↦ trivial
  | _ + 1, M, B => by
      let γM : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ gaussianReal 0 1
      let μ₀ := unitIntervalMeasure.prod (γM.prod (ruelleVecMeasure _ (B ∘ Fin.succ) M))
      have h1 : ∀ᵐ p ∂μ₀, p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
      have h2 : ∀ᵐ p ∂μ₀, RuelleVecGood p.2.2 :=
        Measure.quasiMeasurePreserving_snd.ae
          (Measure.quasiMeasurePreserving_snd.ae (ae_ruelleVecGood (B ∘ Fin.succ)))
      have hcomp (i : Fin (B 0)) :
          ∀ᵐ ω ∂(ruelleVecMeasure (_ + 1) B M),
            (ω i).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ RuelleVecGood (ω i).2.2 :=
        (measurePreserving_eval (fun _ : Fin (B 0) ↦ μ₀) i).quasiMeasurePreserving.ae
          (h1.and h2)
      exact ae_all_iff.mpr hcomp

/-- Vector-leaf unnormalized Ruelle cascade partition function `Z`. -/
noncomputable def ruelleVecTreeZ :
    {k M : ℕ} → (m : Fin k → ℝ) → (a : Fin k → Fin M → ℝ) → (B : Fin k → ℕ) →
      ((Fin M → ℝ) → ℝ) → (Fin M → ℝ) → RuelleVecState k B M → ℝ
  | 0, _, _, _, _, G, x, _ => G x
  | _ + 1, _, m, a, B, G, x, ω =>
    ∑ i : Fin (B 0), paretoWeight (m 0) (B 0) (ω i).1 *
      ruelleVecTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
        (fun j ↦ x j + a 0 j * (ω i).2.1 j) (ω i).2.2

@[simp]
lemma ruelleVecTreeZ_zero {M : ℕ} (m : Fin 0 → ℝ) (a : Fin 0 → Fin M → ℝ) (B : Fin 0 → ℕ)
    (G : (Fin M → ℝ) → ℝ) (x : Fin M → ℝ) (ω : RuelleVecState 0 B M) :
    ruelleVecTreeZ m a B G x ω = G x := rfl

lemma measurable_ruelleVecTreeZ_pair :
    ∀ {k M : ℕ} (m : Fin k → ℝ) (a : Fin k → Fin M → ℝ) (B : Fin k → ℕ)
      {G : (Fin M → ℝ) → ℝ}, Continuous G →
      Measurable (fun p : (Fin M → ℝ) × RuelleVecState k B M ↦
        ruelleVecTreeZ m a B G p.1 p.2)
  | 0, _, _, _, _, _, hG => hG.measurable.comp measurable_fst
  | _ + 1, M, m, a, B, G, hG => by
      have hsub := measurable_ruelleVecTreeZ_pair
        (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) hG
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      have hw : Measurable (fun p : (Fin M → ℝ) × RuelleVecState (_ + 1) B M ↦
          paretoWeight (m 0) (B 0) (p.2 i).1) :=
        (measurable_const.mul (measurable_fst.comp
          ((measurable_pi_apply i).comp measurable_snd))).pow_const (-1 / m 0)
      have hx : Measurable (fun p : (Fin M → ℝ) × RuelleVecState (_ + 1) B M ↦
          fun j : Fin M ↦ p.1 j + a 0 j * (p.2 i).2.1 j) :=
        measurable_pi_iff.mpr fun j ↦
          ((measurable_pi_apply j).comp measurable_fst).add
            (measurable_const.mul ((measurable_pi_apply j).comp
              (measurable_fst.comp (measurable_snd.comp
                ((measurable_pi_apply i).comp measurable_snd)))))
      have hω' : Measurable (fun p : (Fin M → ℝ) × RuelleVecState (_ + 1) B M ↦
          (p.2 i).2.2) :=
        measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd))
      exact hw.mul (hsub.comp (hx.prodMk hω'))

lemma measurable_ruelleVecTreeZ {k M : ℕ} (m : Fin k → ℝ) (a : Fin k → Fin M → ℝ) (B : Fin k → ℕ)
    {G : (Fin M → ℝ) → ℝ} (hG : Continuous G) (x : Fin M → ℝ) :
    Measurable (fun ω : RuelleVecState k B M ↦ ruelleVecTreeZ m a B G x ω) :=
  (measurable_ruelleVecTreeZ_pair m a B hG).comp (measurable_const.prodMk measurable_id)

lemma ruelleVecTreeZ_pos_of_good :
    ∀ {k M : ℕ} (m : Fin k → ℝ) (a : Fin k → Fin M → ℝ) (B : Fin k → ℕ)
      {G : (Fin M → ℝ) → ℝ}, (∀ y, 0 < G y) → PosBranching B →
      ∀ (x : Fin M → ℝ) {ω : RuelleVecState k B M}, RuelleVecGood ω →
        0 < ruelleVecTreeZ m a B G x ω
  | 0, _, _, _, _, _, hG, _, x, _, _ => hG x
  | _ + 1, _, m, a, B, G, hG, hB, x, ω, hgood => by
      have hne : (Finset.univ : Finset (Fin (B 0))).Nonempty :=
        ⟨⟨0, hB 0⟩, Finset.mem_univ _⟩
      refine Finset.sum_pos (fun i _ ↦ ?_) hne
      exact mul_pos (paretoWeight_pos (hB 0) (hgood i).1.1)
        (ruelleVecTreeZ_pos_of_good _ _ _ hG (posBranching_succ hB) _ (hgood i).2)

lemma ae_ruelleVecTreeZ_pos {k M : ℕ} (m : Fin k → ℝ) (a : Fin k → Fin M → ℝ) (B : Fin k → ℕ)
    {G : (Fin M → ℝ) → ℝ} (hG : ∀ y, 0 < G y) (hB : PosBranching B) (x : Fin M → ℝ) :
    ∀ᵐ ω ∂(ruelleVecMeasure k B M), 0 < ruelleVecTreeZ m a B G x ω :=
  (ae_ruelleVecGood B).mono fun _ hω ↦ ruelleVecTreeZ_pos_of_good m a B hG hB x hω

/-- Deterministic recursive Parisi cascade functional `cascadeVecExp` for vector leaf `G`. -/
noncomputable def cascadeVecExp :
    {k M : ℕ} → (m : Fin k → ℝ) → (a : Fin k → Fin M → ℝ) →
      ((Fin M → ℝ) → ℝ) → (Fin M → ℝ) → ℝ
  | 0, _, _, _, G, x => G x
  | _ + 1, M, m, a, G, x =>
    (∫ z : Fin M → ℝ,
        (cascadeVecExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G
          (fun j ↦ x j + a 0 j * z j)) ^ (m 0)
      ∂(Measure.pi fun _ : Fin M ↦ gaussianReal 0 1)) ^ (1 / m 0)

@[simp]
lemma cascadeVecExp_zero {M : ℕ} (m : Fin 0 → ℝ) (a : Fin 0 → Fin M → ℝ)
    (G : (Fin M → ℝ) → ℝ) (x : Fin M → ℝ) : cascadeVecExp m a G x = G x := rfl

@[simp]
lemma cascadeVecExp_succ {k M : ℕ} (m : Fin (k + 1) → ℝ) (a : Fin (k + 1) → Fin M → ℝ)
    (G : (Fin M → ℝ) → ℝ) (x : Fin M → ℝ) :
    cascadeVecExp m a G x =
      (∫ z : Fin M → ℝ,
          (cascadeVecExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G
            (fun j ↦ x j + a 0 j * z j)) ^ (m 0)
        ∂(Measure.pi fun _ : Fin M ↦ gaussianReal 0 1)) ^ (1 / m 0) := rfl

end RuelleVecDefs

/-! ### Gaussian product integrability and admissibility of `cascadeVecExp` -/

section CascadeVecExp

lemma integrable_exp_abs_gaussianReal' (c : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (c * |z|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal |c|).add
    (integrable_exp_mul_gaussianReal (-|c|))).mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 : c * |z| ≤ |c| * |z| := mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg z)
  have h2 : Real.exp (|c| * |z|) ≤ Real.exp (|c| * z) + Real.exp (-|c| * z) := by
    rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hz]; linarith [Real.exp_pos (-|c| * z)]
    · rw [abs_of_neg hz, mul_neg, ← neg_mul]; linarith [Real.exp_pos (|c| * z)]
  exact (Real.exp_le_exp.mpr h1).trans h2

lemma integrable_exp_sum_abs_gaussianPi :
    ∀ {M : ℕ} (c : Fin M → ℝ),
      Integrable (fun z : Fin M → ℝ ↦ Real.exp (∑ j : Fin M, c j * |z j|))
        (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1)
  | 0, _ => by simp
  | M + 1, c => by
      let γ : Measure ℝ := gaussianReal 0 1
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) 0
      have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (M + 1) ↦ γ)
          (γ.prod (Measure.pi fun _ : Fin M ↦ γ)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ γ) 0
      have hsub : Integrable (fun zTail : Fin M → ℝ ↦
          Real.exp (∑ j : Fin M, c j.succ * |zTail j|))
          (Measure.pi fun _ : Fin M ↦ γ) :=
        integrable_exp_sum_abs_gaussianPi (fun j ↦ c j.succ)
      have hprod : Integrable (fun p : ℝ × (Fin M → ℝ) ↦
          Real.exp (c 0 * |p.1|) * Real.exp (∑ j : Fin M, c j.succ * |p.2 j|))
          (γ.prod (Measure.pi fun _ : Fin M ↦ γ)) :=
        (integrable_exp_abs_gaussianReal' (c 0)).mul_prod hsub
      rw [← hmp.integrable_comp_emb e.measurableEmbedding] at hprod
      refine hprod.congr (ae_of_all _ fun z ↦ ?_)
      simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_zero, Fin.sum_univ_succ, Real.exp_add]
      rfl

lemma integral_exp_pos_gaussianPi {M : ℕ} (f : (Fin M → ℝ) → ℝ) (hf_pos : ∀ z, 0 < f z)
    (hf_int : Integrable f (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1)) :
    0 < ∫ z : Fin M → ℝ, f z ∂(Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) := by
  let μ : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ gaussianReal 0 1
  by_contra hle
  push Not at hle
  have hzero : ∫ z : Fin M → ℝ, f z ∂μ = 0 :=
    le_antisymm hle (integral_nonneg fun z ↦ (hf_pos z).le)
  have hae : f =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun z ↦ (hf_pos z).le) hf_int).mp hzero
  obtain ⟨z, hz⟩ := hae.exists
  exact (hf_pos z).ne' hz

lemma admissibleVecLeaf_cascadeVecExp :
    ∀ {k M : ℕ} (m : Fin k → ℝ) (a : Fin k → Fin M → ℝ) (G : (Fin M → ℝ) → ℝ)
      {A : ℝ} {C : Fin M → ℝ},
      (∀ r : Fin k, 0 < m r ∧ m r ≤ 1) → AdmissibleVecLeaf G A C →
      ∃ A' : ℝ, AdmissibleVecLeaf (cascadeVecExp m a G) A' C
  | 0, _, _, _, _, A, _, _, hG => ⟨A, hG⟩
  | _ + 1, M, m, a, G, A, C, hm, hG => by
      let γM : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ gaussianReal 0 1
      have hm0 : 0 < m 0 := (hm 0).1
      obtain ⟨A_sub, hG_sub⟩ := admissibleVecLeaf_cascadeVecExp
        (fun r ↦ m r.succ) (fun r ↦ a r.succ) G (fun r ↦ hm r.succ) hG
      set φ := cascadeVecExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G
      have hφ_pos (y : Fin M → ℝ) : 0 < φ y := admissibleVecLeaf_pos hG_sub y
      have hupper (x z : Fin M → ℝ) :
          φ (fun j ↦ x j + a 0 j * z j) ^ m 0 ≤
            Real.exp (m 0 * A_sub + ∑ j : Fin M, (m 0 * C j) * |x j|) *
              Real.exp (∑ j : Fin M, (m 0 * C j * |a 0 j|) * |z j|) := by
        have h1 := Real.rpow_le_rpow (hφ_pos _).le
          (hG_sub.2.2 (fun j ↦ x j + a 0 j * z j)).2 hm0.le
        rw [← Real.exp_mul] at h1
        have htri (j : Fin M) : |x j + a 0 j * z j| ≤ |x j| + |a 0 j| * |z j| :=
          (abs_add_le _ _).trans (by rw [abs_mul])
        have hexp : (A_sub + ∑ j : Fin M, C j * |x j + a 0 j * z j|) * m 0 ≤
            (m 0 * A_sub + ∑ j : Fin M, (m 0 * C j) * |x j|) +
              ∑ j : Fin M, (m 0 * C j * |a 0 j|) * |z j| := by
          have hsum : ∑ j : Fin M, C j * |x j + a 0 j * z j| ≤
              (∑ j : Fin M, C j * |x j|) + ∑ j : Fin M, C j * (|a 0 j| * |z j|) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (htri j) (hG_sub.2.1 j)
          have hmul := mul_le_mul_of_nonneg_left hsum hm0.le
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum] at hmul
          have hrew0 : (A_sub + ∑ j : Fin M, C j * |x j + a 0 j * z j|) * m 0 =
              m 0 * A_sub + ∑ j : Fin M, m 0 * (C j * |x j + a 0 j * z j|) := by
            rw [add_mul, mul_comm A_sub (m 0), mul_comm _ (m 0), Finset.mul_sum]
          have hrew1 : ∑ j : Fin M, m 0 * (C j * |x j|) =
              ∑ j : Fin M, (m 0 * C j) * |x j| :=
            Finset.sum_congr rfl fun j _ ↦ by ring
          have hrew2 : ∑ j : Fin M, m 0 * (C j * (|a 0 j| * |z j|)) =
              ∑ j : Fin M, (m 0 * C j * |a 0 j|) * |z j| :=
            Finset.sum_congr rfl fun j _ ↦ by ring
          linarith
        exact h1.trans ((Real.exp_le_exp.mpr hexp).trans_eq (Real.exp_add _ _))
      have hint (x : Fin M → ℝ) :
          Integrable (fun z : Fin M → ℝ ↦ φ (fun j ↦ x j + a 0 j * z j) ^ m 0) γM := by
        have hc : Continuous (fun z : Fin M → ℝ ↦ φ (fun j ↦ x j + a 0 j * z j) ^ m 0) :=
          (hG_sub.1.comp (continuous_pi fun j ↦ continuous_const.add
            (continuous_const.mul (continuous_apply j)))).rpow_const
            fun z ↦ Or.inl (hφ_pos _).ne'
        refine ((integrable_exp_sum_abs_gaussianPi (fun j ↦ m 0 * C j * |a 0 j|)).const_mul
          (Real.exp (m 0 * A_sub + ∑ j : Fin M, (m 0 * C j) * |x j|))).mono'
          hc.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hφ_pos _) _)]
        exact hupper x z
      have hcont_inner : Continuous (fun x : Fin M → ℝ ↦
          ∫ z : Fin M → ℝ, φ (fun j ↦ x j + a 0 j * z j) ^ m 0 ∂γM) := by
        refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
        let bound : (Fin M → ℝ) → ℝ := fun z ↦
          Real.exp (m 0 * A_sub + ∑ j : Fin M, (m 0 * C j) * (|x₀ j| + 1)) *
            Real.exp (∑ j : Fin M, (m 0 * C j * |a 0 j|) * |z j|)
        refine continuousAt_of_dominated (bound := bound)
          (Eventually.of_forall fun x ↦ (hint x).aestronglyMeasurable) ?_
          ((integrable_exp_sum_abs_gaussianPi _).const_mul _) ?_
        · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
          refine ae_of_all _ fun z ↦ ?_
          have hxb (j : Fin M) : |x j| ≤ |x₀ j| + 1 := by
            have h1 : |x j - x₀ j| < 1 := by
              have hnd : ‖x j - x₀ j‖ ≤ dist x x₀ := by
                simpa [Real.norm_eq_abs, dist_eq_norm] using norm_le_pi_norm (x - x₀) j
              exact lt_of_le_of_lt hnd hx
            linarith [abs_sub_abs_le_abs_sub (x j) (x₀ j)]
          rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hφ_pos _) _)]
          refine (hupper x z).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
            (Real.exp_pos _).le)
          have hsum_le : ∑ j : Fin M, (m 0 * C j) * |x j| ≤
              ∑ j : Fin M, (m 0 * C j) * (|x₀ j| + 1) :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hxb j) (mul_nonneg hm0.le (hG_sub.2.1 j))
          linarith
        · filter_upwards with z
          exact ((hG_sub.1.comp (continuous_pi fun j ↦
            (continuous_apply j).add continuous_const)).rpow_const
            fun x ↦ Or.inl (hφ_pos _).ne').continuousAt
      have hinner_pos (x : Fin M → ℝ) :
          0 < ∫ z : Fin M → ℝ, φ (fun j ↦ x j + a 0 j * z j) ^ m 0 ∂γM :=
        integral_exp_pos_gaussianPi _ (fun z ↦ Real.rpow_pos_of_pos (hφ_pos _) _) (hint x)
      have hcont : Continuous (cascadeVecExp m a G) :=
        hcont_inner.rpow_const fun x ↦ Or.inl (hinner_pos x).ne'
      set I_up := ∫ z : Fin M → ℝ,
        Real.exp (∑ j : Fin M, (m 0 * C j * |a 0 j|) * |z j|) ∂γM
      set I_lo := ∫ z : Fin M → ℝ,
        Real.exp (∑ j : Fin M, (-(m 0 * C j * |a 0 j|)) * |z j|) ∂γM
      have hIup_pos : 0 < I_up := integral_exp_pos_gaussianPi _
        (fun _ ↦ Real.exp_pos _) (integrable_exp_sum_abs_gaussianPi _)
      have hIlo_pos : 0 < I_lo := integral_exp_pos_gaussianPi _
        (fun _ ↦ Real.exp_pos _) (integrable_exp_sum_abs_gaussianPi _)
      refine ⟨max (A_sub + Real.log I_up / m 0) (A_sub - Real.log I_lo / m 0), hcont, hG_sub.2.1,
        fun x ↦ ⟨?_, ?_⟩⟩
      · have hlow (z : Fin M → ℝ) :
            Real.exp (-m 0 * A_sub - ∑ j : Fin M, (m 0 * C j) * |x j|) *
              Real.exp (∑ j : Fin M, (-(m 0 * C j * |a 0 j|)) * |z j|) ≤
              φ (fun j ↦ x j + a 0 j * z j) ^ m 0 := by
          have h1 := Real.rpow_le_rpow (Real.exp_pos _).le
            (hG_sub.2.2 (fun j ↦ x j + a 0 j * z j)).1 hm0.le
          rw [← Real.exp_mul] at h1
          have htri (j : Fin M) : |x j + a 0 j * z j| ≤ |x j| + |a 0 j| * |z j| :=
            (abs_add_le _ _).trans (by rw [abs_mul])
          have hexp : (-m 0 * A_sub - ∑ j : Fin M, (m 0 * C j) * |x j|) +
              ∑ j : Fin M, (-(m 0 * C j * |a 0 j|)) * |z j| ≤
              (-A_sub - ∑ j : Fin M, C j * |x j + a 0 j * z j|) * m 0 := by
            have hsum : ∑ j : Fin M, C j * |x j + a 0 j * z j| ≤
                (∑ j : Fin M, C j * |x j|) + ∑ j : Fin M, C j * (|a 0 j| * |z j|) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [← mul_add]
              exact mul_le_mul_of_nonneg_left (htri j) (hG_sub.2.1 j)
            have hmul := mul_le_mul_of_nonneg_left hsum hm0.le
            rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum] at hmul
            have hrew0 : (-A_sub - ∑ j : Fin M, C j * |x j + a 0 j * z j|) * m 0 =
                -m 0 * A_sub - ∑ j : Fin M, m 0 * (C j * |x j + a 0 j * z j|) := by
              rw [sub_mul, neg_mul, mul_comm A_sub (m 0), mul_comm _ (m 0), Finset.mul_sum]
              rw [neg_mul]
            have hrew1 : ∑ j : Fin M, m 0 * (C j * |x j|) =
                ∑ j : Fin M, (m 0 * C j) * |x j| :=
              Finset.sum_congr rfl fun j _ ↦ by ring
            have hrew2 : ∑ j : Fin M, m 0 * (C j * (|a 0 j| * |z j|)) =
                ∑ j : Fin M, (m 0 * C j * |a 0 j|) * |z j| :=
              Finset.sum_congr rfl fun j _ ↦ by ring
            have hneg_sum : ∑ j : Fin M, (-(m 0 * C j * |a 0 j|)) * |z j| =
                -∑ j : Fin M, (m 0 * C j * |a 0 j|) * |z j| := by
              simp [neg_mul, Finset.sum_neg_distrib]
            linarith
          exact ((Real.exp_add _ _).symm.trans_le (Real.exp_le_exp.mpr hexp)).trans h1
        have hint_lo := integral_mono ((integrable_exp_sum_abs_gaussianPi _).const_mul _)
          (hint x) hlow
        rw [integral_const_mul] at hint_lo
        have hr := Real.rpow_le_rpow (mul_pos (Real.exp_pos _) hIlo_pos).le hint_lo
          (one_div_nonneg.mpr hm0.le)
        refine le_trans ?_ hr
        rw [Real.mul_rpow (Real.exp_pos _).le hIlo_pos.le, ← Real.exp_mul]
        conv_rhs => rw [← Real.exp_log hIlo_pos, ← Real.exp_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hsum_rew : (∑ j : Fin M, (m 0 * C j) * |x j|) * (1 / m 0) =
            ∑ j : Fin M, C j * |x j| := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          field_simp [hm0.ne']
        have h1 : (-m 0 * A_sub - ∑ j : Fin M, (m 0 * C j) * |x j|) * (1 / m 0) +
              Real.log I_lo * (1 / m 0) =
            -(A_sub - Real.log I_lo / m 0) - ∑ j : Fin M, C j * |x j| := by
          rw [sub_mul, hsum_rew]
          field_simp [hm0.ne']; ring
        rw [h1]
        linarith [le_max_right (A_sub + Real.log I_up / m 0) (A_sub - Real.log I_lo / m 0)]
      · have hint_hi := integral_mono (hint x)
          ((integrable_exp_sum_abs_gaussianPi _).const_mul _) (hupper x)
        rw [integral_const_mul] at hint_hi
        have hr := Real.rpow_le_rpow (hinner_pos x).le hint_hi (one_div_nonneg.mpr hm0.le)
        refine hr.trans ?_
        rw [Real.mul_rpow (Real.exp_pos _).le hIup_pos.le, ← Real.exp_mul]
        conv_lhs => rw [← Real.exp_log hIup_pos, ← Real.exp_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hsum_rew : (∑ j : Fin M, (m 0 * C j) * |x j|) * (1 / m 0) =
            ∑ j : Fin M, C j * |x j| := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          field_simp [hm0.ne']
        have h1 : (m 0 * A_sub + ∑ j : Fin M, (m 0 * C j) * |x j|) * (1 / m 0) +
              Real.log I_up * (1 / m 0) =
            (A_sub + Real.log I_up / m 0) + ∑ j : Fin M, C j * |x j| := by
          rw [add_mul, hsum_rew]
          field_simp [hm0.ne']; ring
        rw [h1]
        linarith [le_max_left (A_sub + Real.log I_up / m 0) (A_sub - Real.log I_lo / m 0)]

end CascadeVecExp

/-! ### Exact factorization of `cascadeVecExp` for separable `(2 * cosh) ⊗ exp` -/

section CascadeVecFactorization

private lemma integral_prod_two_cosh_exp {N : ℕ} (f : Fin N → ℝ → ℝ) (g : ℝ → ℝ) :
    (∫ z : Fin (N + 1) → ℝ,
        (∏ i : Fin N, f i (z (Fin.castSucc i))) * g (z (Fin.last N))
      ∂(Measure.pi fun _ : Fin (N + 1) ↦ gaussianReal 0 1)) =
      (∏ i : Fin N, ∫ z : ℝ, f i z ∂gaussianReal 0 1) *
        ∫ z : ℝ, g z ∂gaussianReal 0 1 := by
  let γ : Measure ℝ := gaussianReal 0 1
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) (Fin.last N)
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (N + 1) ↦ γ)
      (γ.prod (Measure.pi fun _ : Fin N ↦ γ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ γ) (Fin.last N)
  let hfun : ℝ × (Fin N → ℝ) → ℝ := fun p ↦ (∏ i : Fin N, f i (p.2 i)) * g p.1
  have hcomp : (fun z : Fin (N + 1) → ℝ ↦ hfun (e z)) =
      fun z : Fin (N + 1) → ℝ ↦
        (∏ i : Fin N, f i (z (Fin.castSucc i))) * g (z (Fin.last N)) := by
    ext z
    simp only [hfun, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
      Fin.removeNth_last]
    rfl
  rw [← hcomp, hmp.integral_comp']
  have hpi : (∫ p : Fin N → ℝ, ∏ i : Fin N, f i (p i)
      ∂(Measure.pi fun _ : Fin N ↦ γ)) =
      ∏ i : Fin N, ∫ z : ℝ, f i z ∂γ :=
    MeasureTheory.integral_fin_nat_prod_eq_prod f
  have hmul : ∫ p : ℝ × (Fin N → ℝ), g p.1 * (∏ i : Fin N, f i (p.2 i))
      ∂(γ.prod (Measure.pi fun _ : Fin N ↦ γ)) =
      (∫ z : ℝ, g z ∂γ) * ∫ p : Fin N → ℝ, ∏ i : Fin N, f i (p i)
        ∂(Measure.pi fun _ : Fin N ↦ γ) :=
    integral_prod_mul g (fun p : Fin N → ℝ ↦ ∏ i : Fin N, f i (p i))
  have hcomm : (fun p : ℝ × (Fin N → ℝ) ↦ hfun p) =
      fun p : ℝ × (Fin N → ℝ) ↦ g p.1 * ∏ i : Fin N, f i (p.2 i) := by
    ext p; dsimp only [hfun]; ring
  rw [hcomm, hmul, hpi, mul_comm]

private lemma finset_prod_rpow_aux {N : ℕ} (s : Finset (Fin N))
    (f : Fin N → ℝ) (r : ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

theorem cascadeVecExp_two_cosh_exp :
    ∀ {k N : ℕ} (m a b : Fin k → ℝ), (∀ r : Fin k, 0 < m r ∧ m r ≤ 1) →
      ∀ (x : Fin N → ℝ) (y : ℝ),
      cascadeVecExp m (fun r j ↦ Fin.lastCases (b r) (fun _ ↦ a r) j)
        (fun z ↦ (∏ i : Fin N, 2 * Real.cosh (z (Fin.castSucc i))) *
          Real.exp (z (Fin.last N)))
        (Fin.lastCases y x) =
        (∏ i : Fin N, cascadeExp m a (fun u ↦ 2 * Real.cosh u) (x i)) *
          cascadeExp m b Real.exp y
  | 0, N, _, _, _, _, x, y => by
      simp [cascadeVecExp_zero, cascadeExp_zero]
  | k + 1, N, m, a, b, hm, x, y => by
      have hm0 : 0 < m 0 := (hm 0).1
      let m' : Fin k → ℝ := fun r ↦ m r.succ
      let a' : Fin k → ℝ := fun r ↦ a r.succ
      let b' : Fin k → ℝ := fun r ↦ b r.succ
      have hm' : ∀ r : Fin k, 0 < m' r ∧ m' r ≤ 1 := fun r ↦ hm r.succ
      let inc : Fin (k + 1) → Fin (N + 1) → ℝ :=
        fun r j ↦ Fin.lastCases (b r) (fun _ ↦ a r) j
      let G : (Fin (N + 1) → ℝ) → ℝ :=
        fun z ↦ (∏ i : Fin N, 2 * Real.cosh (z (Fin.castSucc i))) *
          Real.exp (z (Fin.last N))
      let φ := cascadeExp m' a' (fun u ↦ 2 * Real.cosh u)
      let ψ := cascadeExp m' b' Real.exp
      have harg_eq (z : Fin (N + 1) → ℝ) :
          (fun j : Fin (N + 1) ↦ Fin.lastCases y x j + inc 0 j * z j) =
            Fin.lastCases (y + b 0 * z (Fin.last N))
              (fun i ↦ x i + a 0 * z (Fin.castSucc i)) := by
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [inc]
        · simp [inc]
      have hih (z : Fin (N + 1) → ℝ) :
          cascadeVecExp m' (fun r ↦ inc r.succ) G (fun j ↦ Fin.lastCases y x j + inc 0 j * z j) =
            (∏ i : Fin N, φ (x i + a 0 * z (Fin.castSucc i))) *
              ψ (y + b 0 * z (Fin.last N)) := by
        rw [harg_eq z]
        exact cascadeVecExp_two_cosh_exp m' a' b' hm'
          (fun i ↦ x i + a 0 * z (Fin.castSucc i)) (y + b 0 * z (Fin.last N))
      obtain ⟨Aφ, hφ_adm⟩ := admissibleLeaf_cascadeExp m' a' (fun u ↦ 2 * Real.cosh u) hm'
        admissibleLeaf_two_cosh
      obtain ⟨Aψ, hψ_adm⟩ := admissibleLeaf_cascadeExp m' b' Real.exp hm' admissibleLeaf_exp
      have hφ_pos (u : ℝ) : 0 < φ u := admissibleLeaf_pos hφ_adm u
      have hψ_pos (u : ℝ) : 0 < ψ u := admissibleLeaf_pos hψ_adm u
      have hrpow_fn :
          (fun z : Fin (N + 1) → ℝ ↦
              (cascadeVecExp m' (fun r ↦ inc r.succ) G
                (fun j ↦ Fin.lastCases y x j + inc 0 j * z j)) ^ (m 0)) =
            fun z : Fin (N + 1) → ℝ ↦
              (∏ i : Fin N, φ (x i + a 0 * z (Fin.castSucc i)) ^ (m 0)) *
                ψ (y + b 0 * z (Fin.last N)) ^ (m 0) := by
        ext z
        rw [hih z, Real.mul_rpow (Finset.prod_nonneg fun i _ ↦ (hφ_pos _).le) (hψ_pos _).le,
          finset_prod_rpow_aux Finset.univ _ _ fun i _ ↦ (hφ_pos _).le]
      rw [cascadeVecExp_succ]
      change (∫ z : Fin (N + 1) → ℝ,
          (cascadeVecExp m' (fun r ↦ inc r.succ) G
            (fun j ↦ Fin.lastCases y x j + inc 0 j * z j)) ^ (m 0)
          ∂(Measure.pi fun _ : Fin (N + 1) ↦ gaussianReal 0 1)) ^ (1 / m 0) = _
      rw [hrpow_fn, integral_prod_two_cosh_exp
        (fun i u ↦ φ (x i + a 0 * u) ^ m 0) (fun u ↦ ψ (y + b 0 * u) ^ m 0)]
      have hprod_nn : 0 ≤ ∏ i : Fin N, ∫ u : ℝ, φ (x i + a 0 * u) ^ (m 0) ∂gaussianReal 0 1 :=
        Finset.prod_nonneg fun i _ ↦ integral_nonneg fun u ↦ Real.rpow_nonneg (hφ_pos _).le _
      have hg_nn : 0 ≤ ∫ u : ℝ, ψ (y + b 0 * u) ^ (m 0) ∂gaussianReal 0 1 :=
        integral_nonneg fun u ↦ Real.rpow_nonneg (hψ_pos _).le _
      rw [Real.mul_rpow hprod_nn hg_nn, finset_prod_rpow_aux Finset.univ _ _
        (fun i _ ↦ integral_nonneg fun u ↦ Real.rpow_nonneg (hφ_pos _).le _)]
      rfl

end CascadeVecFactorization

/-! ### Log-partition integrability for fixed `B` -/

section VecLogIntegrable

private lemma abs_log_finset_sum_le' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i) :
    |Real.log (∑ i ∈ s, f i)| ≤ Real.log (s.card : ℝ) + ∑ i ∈ s, |Real.log (f i)| := by
  have ⟨i₀, hi₀⟩ := hs
  have hsum_pos : 0 < ∑ i ∈ s, f i := Finset.sum_pos hf hs
  have hlo : -|Real.log (f i₀)| ≤ Real.log (∑ i ∈ s, f i) := by
    have h1 := Real.log_le_log (hf i₀ hi₀)
      (Finset.single_le_sum (fun i hi ↦ (hf i hi).le) hi₀)
    linarith [neg_abs_le (Real.log (f i₀))]
  have hlo' : -(Real.log (s.card : ℝ) + ∑ i ∈ s, |Real.log (f i)|) ≤
      Real.log (∑ i ∈ s, f i) := by
    have hc : 0 ≤ Real.log (s.card : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hs.card_pos)
    have hsi : |Real.log (f i₀)| ≤ ∑ i ∈ s, |Real.log (f i)| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (Real.log (f j))) hi₀
    linarith
  set M := ∑ i ∈ s, |Real.log (f i)|
  have hhi_sum : ∑ i ∈ s, f i ≤ (s.card : ℝ) * Real.exp M := by
    calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, Real.exp M := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [← Real.exp_log (hf i hi)]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans
            (Finset.single_le_sum (fun j _ ↦ abs_nonneg (Real.log (f j))) hi))
      _ = (s.card : ℝ) * Real.exp M := by simp
  have hhi := Real.log_le_log hsum_pos hhi_sum
  rw [Real.log_mul (Nat.cast_pos.mpr hs.card_pos).ne' (Real.exp_ne_zero _), Real.log_exp] at hhi
  exact abs_le.mpr ⟨hlo', hhi⟩

private lemma integrable_abs_log_paretoWeight' (α : ℝ) {B : ℕ} (hB : 1 ≤ B) :
    Integrable (fun u : ℝ ↦ |Real.log (paretoWeight α B u)|) unitIntervalMeasure := by
  have hBp : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  have hlog : Integrable (fun u : ℝ ↦ Real.log u) unitIntervalMeasure := by
    have h1 : IntegrableOn (fun u : ℝ ↦ Real.log u) (Set.Ioc 0 1) volume := by
      simpa [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
        intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)
    exact h1.mono_set Set.Ioo_subset_Ioc_self
  have hcont : Integrable (fun u : ℝ ↦ |-1 / α * Real.log (B : ℝ) + -1 / α * Real.log u|)
      unitIntervalMeasure :=
    ((integrable_const _).add (hlog.const_mul _)).abs
  refine hcont.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
  simp only [paretoWeight_def]
  rw [Real.log_rpow (mul_pos hBp hu.1), Real.log_mul hBp.ne' hu.1.ne', mul_add]

private def ruelleVecLogSlope : ∀ {k M : ℕ}, (Fin k → ℕ) → (Fin M → ℝ) → (Fin M → ℝ)
  | 0, _, _, C => C
  | _ + 1, _, B, C => fun j ↦ (B 0 : ℝ) * ruelleVecLogSlope (B ∘ Fin.succ) C j

private lemma ruelleVecLogSlope_nonneg :
    ∀ {k M : ℕ} (B : Fin k → ℕ) {C : Fin M → ℝ},
      (∀ j, 0 ≤ C j) → ∀ j, 0 ≤ ruelleVecLogSlope B C j
  | 0, _, _, _, hC, j => hC j
  | _ + 1, _, B, _, hC, j =>
    mul_nonneg (Nat.cast_nonneg _) (ruelleVecLogSlope_nonneg (B ∘ Fin.succ) hC j)

private noncomputable def ruelleVecLogBound :
    {k M : ℕ} → (m : Fin k → ℝ) → (a : Fin k → Fin M → ℝ) → (B : Fin k → ℕ) →
      ℝ → (Fin M → ℝ) → RuelleVecState k B M → ℝ
  | 0, _, _, _, _, A, _, _ => |A|
  | _ + 1, M, m, a, B, A, C, ω =>
      Real.log (B 0 : ℝ) + ∑ i : Fin (B 0),
        (|Real.log (paretoWeight (m 0) (B 0) (ω i).1)| +
          (∑ j : Fin M, ruelleVecLogSlope (B ∘ Fin.succ) C j * |a 0 j| * |(ω i).2.1 j|) +
          ruelleVecLogBound (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) A C
            (ω i).2.2)

private lemma integrable_ruelleVecLogBound :
    ∀ {k M : ℕ} (m : Fin k → ℝ) (a : Fin k → Fin M → ℝ) (B : Fin k → ℕ)
      (A : ℝ) {C : Fin M → ℝ},
      (∀ j, 0 ≤ C j) → PosBranching B →
      Integrable (ruelleVecLogBound m a B A C) (ruelleVecMeasure k B M)
  | 0, _, _, _, B, A, _, _, _ => integrable_const_ruelleVec B |A|
  | _ + 1, M, m, a, B, A, C, hC, hB => by
      let γM : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ gaussianReal 0 1
      let μsub := ruelleVecMeasure _ (B ∘ Fin.succ) M
      let μ₀ := unitIntervalMeasure.prod (γM.prod μsub)
      have h1 : Integrable (fun p : ℝ × (Fin M → ℝ) × RuelleVecState _ (B ∘ Fin.succ) M ↦
          |Real.log (paretoWeight (m 0) (B 0) p.1)|) μ₀ :=
        (integrable_abs_log_paretoWeight' (m 0) (hB 0)).comp_fst _
      have h2_γM : Integrable (fun z : Fin M → ℝ ↦
          ∑ j : Fin M, ruelleVecLogSlope (B ∘ Fin.succ) C j * |a 0 j| * |z j|) γM := by
        refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
        have hcomp : Integrable (fun z : Fin M → ℝ ↦ |z j|) γM :=
          (measurePreserving_eval (fun _ : Fin M ↦ gaussianReal 0 1) j
            ).integrable_comp_of_integrable
            (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
        simpa [mul_assoc] using hcomp.const_mul
          (ruelleVecLogSlope (B ∘ Fin.succ) C j * |a 0 j|)
      have h2 : Integrable (fun p : ℝ × (Fin M → ℝ) × RuelleVecState _ (B ∘ Fin.succ) M ↦
          ∑ j : Fin M, ruelleVecLogSlope (B ∘ Fin.succ) C j * |a 0 j| * |p.2.1 j|) μ₀ :=
        (h2_γM.comp_fst _).comp_snd _
      have h3 : Integrable (fun p : ℝ × (Fin M → ℝ) × RuelleVecState _ (B ∘ Fin.succ) M ↦
          ruelleVecLogBound (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) A C
            p.2.2) μ₀ :=
        ((integrable_ruelleVecLogBound _ _ (B ∘ Fin.succ) A hC
          (posBranching_succ hB)).comp_snd _).comp_snd _
      have hchild : Integrable (fun p : ℝ × (Fin M → ℝ) × RuelleVecState _ (B ∘ Fin.succ) M ↦
          |Real.log (paretoWeight (m 0) (B 0) p.1)| +
            (∑ j : Fin M, ruelleVecLogSlope (B ∘ Fin.succ) C j * |a 0 j| * |p.2.1 j|) +
            ruelleVecLogBound (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) A C
              p.2.2) μ₀ :=
        (h1.add h2).add h3
      dsimp only [ruelleVecLogBound, ruelleVecMeasure]
      refine (integrable_const _).add (integrable_finsetSum Finset.univ fun i _ ↦ ?_)
      exact integrable_comp_eval (μ := fun _ : Fin (B 0) ↦ μ₀) hchild

private lemma abs_log_ruelleVecTreeZ_le :
    ∀ {k M : ℕ} (m : Fin k → ℝ) (a : Fin k → Fin M → ℝ) (B : Fin k → ℕ)
      {G : (Fin M → ℝ) → ℝ} {A : ℝ} {C : Fin M → ℝ},
      AdmissibleVecLeaf G A C → PosBranching B →
      ∀ (x : Fin M → ℝ) {ω : RuelleVecState k B M}, RuelleVecGood ω →
        |Real.log (ruelleVecTreeZ m a B G x ω)| ≤
          (∑ j : Fin M, ruelleVecLogSlope B C j * |x j|) +
            ruelleVecLogBound m a B A C ω
  | 0, _, _, _, _, _, _, _, hG, _, x, _, _ => by
      simpa [ruelleVecTreeZ, ruelleVecLogSlope, ruelleVecLogBound, add_comm] using
        admissibleVecLeaf_abs_log_le hG x
  | _ + 1, M, m, a, B, G, A, C, hG, hB, x, ω, hgood => by
      have hB0 : 0 < B 0 := hB 0
      have hne : (Finset.univ : Finset (Fin (B 0))).Nonempty :=
        ⟨⟨0, hB0⟩, Finset.mem_univ _⟩
      have hterm_pos (i : Fin (B 0)) (_ : i ∈ (Finset.univ : Finset (Fin (B 0)))) :
          0 < paretoWeight (m 0) (B 0) (ω i).1 *
            ruelleVecTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
              (fun j ↦ x j + a 0 j * (ω i).2.1 j) (ω i).2.2 :=
        mul_pos (paretoWeight_pos (hB 0) (hgood i).1.1)
          (ruelleVecTreeZ_pos_of_good _ _ _ (admissibleVecLeaf_pos hG)
            (posBranching_succ hB) _ (hgood i).2)
      have hlog := abs_log_finset_sum_le' Finset.univ hne hterm_pos
      simp only [Finset.card_univ, Fintype.card_fin] at hlog
      have ih_sum :
          ∑ i : Fin (B 0), |Real.log (paretoWeight (m 0) (B 0) (ω i).1 *
            ruelleVecTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
              (fun j ↦ x j + a 0 j * (ω i).2.1 j) (ω i).2.2)| ≤
            (∑ j : Fin M, ruelleVecLogSlope B C j * |x j|) +
              ∑ i : Fin (B 0),
                (|Real.log (paretoWeight (m 0) (B 0) (ω i).1)| +
                  (∑ j : Fin M, ruelleVecLogSlope (B ∘ Fin.succ) C j * |a 0 j| *
                    |(ω i).2.1 j|) +
                  ruelleVecLogBound (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) A C
                    (ω i).2.2) := by
        have hstep (i : Fin (B 0)) :
            |Real.log (paretoWeight (m 0) (B 0) (ω i).1 *
              ruelleVecTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
                (fun j ↦ x j + a 0 j * (ω i).2.1 j) (ω i).2.2)| ≤
              (∑ j : Fin M, ruelleVecLogSlope (B ∘ Fin.succ) C j * |x j|) +
              (|Real.log (paretoWeight (m 0) (B 0) (ω i).1)| +
                (∑ j : Fin M, ruelleVecLogSlope (B ∘ Fin.succ) C j * |a 0 j| *
                  |(ω i).2.1 j|) +
                ruelleVecLogBound (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) A C
                  (ω i).2.2) := by
          have hwpos := paretoWeight_pos (α := m 0) (hB 0) (hgood i).1.1
          have hzpos := ruelleVecTreeZ_pos_of_good (fun r ↦ m r.succ) (fun r ↦ a r.succ)
            (B ∘ Fin.succ) (admissibleVecLeaf_pos hG) (posBranching_succ hB)
            (fun j ↦ x j + a 0 j * (ω i).2.1 j) (hgood i).2
          rw [Real.log_mul hwpos.ne' hzpos.ne']
          have hsub := abs_log_ruelleVecTreeZ_le (fun r ↦ m r.succ) (fun r ↦ a r.succ)
            (B ∘ Fin.succ) hG (posBranching_succ hB)
            (fun j ↦ x j + a 0 j * (ω i).2.1 j) (hgood i).2
          have hsum_tri : ∑ j : Fin M, ruelleVecLogSlope (B ∘ Fin.succ) C j *
              |x j + a 0 j * (ω i).2.1 j| ≤
              (∑ j : Fin M, ruelleVecLogSlope (B ∘ Fin.succ) C j * |x j|) +
                ∑ j : Fin M, ruelleVecLogSlope (B ∘ Fin.succ) C j * |a 0 j| * |(ω i).2.1 j| := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have htri : |x j + a 0 j * (ω i).2.1 j| ≤ |x j| + |a 0 j| * |(ω i).2.1 j| :=
              (abs_add_le _ _).trans (by rw [abs_mul])
            have hmul := mul_le_mul_of_nonneg_left htri
              (ruelleVecLogSlope_nonneg (B ∘ Fin.succ) hG.2.1 j)
            linarith
          linarith [abs_add_le (Real.log (paretoWeight (m 0) (B 0) (ω i).1))
            (Real.log (ruelleVecTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
              (fun j ↦ x j + a 0 j * (ω i).2.1 j) (ω i).2.2))]
        calc ∑ i : Fin (B 0), _ ≤ ∑ i : Fin (B 0),
              ((∑ j : Fin M, ruelleVecLogSlope (B ∘ Fin.succ) C j * |x j|) +
                (|Real.log (paretoWeight (m 0) (B 0) (ω i).1)| +
                  (∑ j : Fin M, ruelleVecLogSlope (B ∘ Fin.succ) C j * |a 0 j| *
                    |(ω i).2.1 j|) +
                  ruelleVecLogBound (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) A C
                    (ω i).2.2)) := Finset.sum_le_sum fun i _ ↦ hstep i
          _ = (∑ j : Fin M, ruelleVecLogSlope B C j * |x j|) + ∑ i : Fin (B 0), _ := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              change (B 0 : ℝ) * (ruelleVecLogSlope (B ∘ Fin.succ) C j * |x j|) =
                ((B 0 : ℝ) * ruelleVecLogSlope (B ∘ Fin.succ) C j) * |x j|
              ring
      dsimp only [ruelleVecTreeZ, ruelleVecLogBound]
      linarith

theorem integrable_log_ruelleVecTreeZ {k M : ℕ} (m : Fin k → ℝ) (a : Fin k → Fin M → ℝ)
    (B : Fin k → ℕ) {G : (Fin M → ℝ) → ℝ} {A : ℝ} {C : Fin M → ℝ}
    (hG : AdmissibleVecLeaf G A C) (hB : PosBranching B) (x : Fin M → ℝ) :
    Integrable (fun ω ↦ Real.log (ruelleVecTreeZ m a B G x ω)) (ruelleVecMeasure k B M) := by
  have hmeas : Measurable (fun ω ↦ Real.log (ruelleVecTreeZ m a B G x ω)) :=
    Real.measurable_log.comp (measurable_ruelleVecTreeZ m a B hG.1 x)
  have hdom := (integrable_const (∑ j : Fin M, ruelleVecLogSlope B C j * |x j|)).add
    (integrable_ruelleVecLogBound m a B A hG.2.1 hB)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_ruelleVecGood B] with ω hω
  rw [Real.norm_eq_abs]
  exact abs_log_ruelleVecTreeZ_le m a B hG hB x hω

end VecLogIntegrable

/-! ### Splitting `RuelleVecState` into Pareto weights and leaf Gaussians -/

section VecStateSplit

/-- Extract Pareto weights from `RuelleVecState k B M`. -/
def vecStateWeight : ∀ {k M : ℕ} {B : Fin k → ℕ}, RuelleVecState k B M → RuelleWeightState k B
  | 0, _, _, _ => ()
  | _ + 1, _, _, ω => fun i ↦ ((ω i).1, vecStateWeight (ω i).2.2)

/-- Extract `M` independent `RuelleGaussState k B` trees from `RuelleVecState k B M`. -/
def vecStateGauss :
    ∀ {k M : ℕ} {B : Fin k → ℕ}, RuelleVecState k B M → (Fin M → RuelleGaussState k B)
  | 0, _, _, _ => fun _ ↦ ()
  | _ + 1, _, _, ω => fun j i ↦ ((ω i).2.1 j, vecStateGauss (ω i).2.2 j)

/-- Inverse recombination of `RuelleWeightState k B × (Fin M → RuelleGaussState k B)` into
`RuelleVecState k B M`. -/
def ruelleVecStateCombine :
    ∀ {k M : ℕ} {B : Fin k → ℕ},
      RuelleWeightState k B × (Fin M → RuelleGaussState k B) → RuelleVecState k B M
  | 0, _, _, _ => ()
  | _ + 1, _, _, ⟨ωW, ωG⟩ =>
    fun i ↦ ((ωW i).1, fun j ↦ (ωG j i).1, ruelleVecStateCombine ((ωW i).2, fun j ↦ (ωG j i).2))

@[simp]
lemma vecStateWeight_combine :
    ∀ {k M : ℕ} {B : Fin k → ℕ}
      (p : RuelleWeightState k B × (Fin M → RuelleGaussState k B)),
      vecStateWeight (ruelleVecStateCombine p) = p.1
  | 0, _, _, ⟨(), _⟩ => rfl
  | _ + 1, _, _, ⟨ωW, ωG⟩ => by
    funext i
    exact Prod.ext rfl (vecStateWeight_combine ((ωW i).2, fun j ↦ (ωG j i).2))

@[simp]
lemma vecStateGauss_combine :
    ∀ {k M : ℕ} {B : Fin k → ℕ}
      (p : RuelleWeightState k B × (Fin M → RuelleGaussState k B)),
      vecStateGauss (ruelleVecStateCombine p) = p.2
  | 0, _, _, _ => by funext j; rfl
  | _ + 1, _, _, ⟨ωW, ωG⟩ => by
    funext j i
    have ih := vecStateGauss_combine ((ωW i).2, fun j' ↦ (ωG j' i).2)
    exact Prod.ext rfl (congrFun ih j)

@[simp]
lemma ruelleVecStateCombine_split :
    ∀ {k M : ℕ} {B : Fin k → ℕ} (ω : RuelleVecState k B M),
      ruelleVecStateCombine (vecStateWeight ω, vecStateGauss ω) = ω
  | 0, _, _, () => rfl
  | _ + 1, _, _, ω => by
    funext i
    exact Prod.ext rfl (Prod.ext rfl (ruelleVecStateCombine_split (ω i).2.2))

lemma measurable_vecStateWeight :
    ∀ {k M : ℕ} (B : Fin k → ℕ), Measurable (vecStateWeight (k := k) (M := M) (B := B))
  | 0, _, _ => measurable_const
  | _ + 1, _, B =>
    measurable_pi_iff.mpr fun i ↦
      (measurable_fst.comp (measurable_pi_apply i)).prodMk
        ((measurable_vecStateWeight (B ∘ Fin.succ)).comp
          (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i))))

lemma measurable_vecStateGauss :
    ∀ {k M : ℕ} (B : Fin k → ℕ), Measurable (vecStateGauss (k := k) (M := M) (B := B))
  | 0, _, _ => measurable_const
  | _ + 1, _, B =>
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply j).comp (measurable_fst.comp
        (measurable_snd.comp (measurable_pi_apply i)))).prodMk
        ((measurable_pi_apply j).comp ((measurable_vecStateGauss (B ∘ Fin.succ)).comp
          (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i)))))

lemma measurable_ruelleVecStateCombine :
    ∀ {k M : ℕ} (B : Fin k → ℕ),
      Measurable (ruelleVecStateCombine (k := k) (M := M) (B := B))
  | 0, _, _ => measurable_const
  | _ + 1, _, B =>
    measurable_pi_iff.mpr fun i ↦
      (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
        ((measurable_pi_iff.mpr fun j ↦ measurable_fst.comp ((measurable_pi_apply i).comp
          ((measurable_pi_apply j).comp measurable_snd))).prodMk
          ((measurable_ruelleVecStateCombine (B ∘ Fin.succ)).comp
            ((measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
              (measurable_pi_iff.mpr fun j ↦ measurable_snd.comp ((measurable_pi_apply i).comp
                ((measurable_pi_apply j).comp measurable_snd))))))

/-- Measurable equivalence splitting `RuelleVecState k B M` into Pareto weights and `M`
independent Ruelle Gaussian trees. -/
def ruelleVecStateSplit (k : ℕ) (B : Fin k → ℕ) (M : ℕ) :
    RuelleVecState k B M ≃ᵐ RuelleWeightState k B × (Fin M → RuelleGaussState k B) where
  toFun ω := (vecStateWeight ω, vecStateGauss ω)
  invFun := ruelleVecStateCombine
  left_inv := ruelleVecStateCombine_split
  right_inv p := Prod.ext (vecStateWeight_combine p) (vecStateGauss_combine p)
  measurable_toFun := (measurable_vecStateWeight B).prodMk (measurable_vecStateGauss B)
  measurable_invFun := measurable_ruelleVecStateCombine B

private lemma measurePreserving_piSwapFin {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (B₀ : ℕ) :
    ∀ (M : ℕ),
      MeasurePreserving
        (show (Fin B₀ → Fin M → α) ≃ᵐ (Fin M → Fin B₀ → α) from
          { toFun f j i := f i j
            invFun g i j := g j i
            left_inv _ := rfl
            right_inv _ := rfl
            measurable_toFun := measurable_pi_iff.mpr fun j ↦
              measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply j).comp (measurable_pi_apply i)
            measurable_invFun := measurable_pi_iff.mpr fun i ↦
              measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply i).comp (measurable_pi_apply j) })
        (Measure.pi fun _ : Fin B₀ ↦ Measure.pi fun _ : Fin M ↦ μ)
        (Measure.pi fun _ : Fin M ↦ Measure.pi fun _ : Fin B₀ ↦ μ)
  | 0 => by
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    exact Measure.ext fun s _ ↦ by
      by_cases h : (fun (j : Fin 0) (_ : Fin B₀) ↦ j.elim0) ∈ s
      · have hs1 : s = Set.univ := Set.eq_univ_iff_forall.mpr fun g ↦ by
          convert h using 1
        subst hs1
        rw [MeasurableEquiv.map_apply, Set.preimage_univ, measure_univ, measure_univ]
      · have hs0 : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun g hg ↦ h (by
          convert hg using 1)
        subst hs0
        simp
  | M + 1 => by
    let eSucc : (Fin (M + 1) → α) ≃ᵐ α × (Fin M → α) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ α) 0
    have hmpSucc : MeasurePreserving eSucc (Measure.pi fun _ : Fin (M + 1) ↦ μ)
        (μ.prod (Measure.pi fun _ : Fin M ↦ μ)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ μ) 0
    have hpiSucc : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin B₀ ↦ eSucc)
        (Measure.pi fun _ : Fin B₀ ↦ Measure.pi fun _ : Fin (M + 1) ↦ μ)
        (Measure.pi fun _ : Fin B₀ ↦ μ.prod (Measure.pi fun _ : Fin M ↦ μ)) := by
      refine ⟨(MeasurableEquiv.piCongrRight fun _ : Fin B₀ ↦ eSucc).measurable, ?_⟩
      change Measure.map (fun (f : Fin B₀ → Fin (M + 1) → α) i ↦ eSucc (f i)) _ = _
      exact (Measure.pi_map_pi fun _ : Fin B₀ ↦ hmpSucc.measurable.aemeasurable).trans (by
        congr 1; funext _; exact hmpSucc.map_eq)
    have hsplit : MeasurePreserving
        (MeasurableEquiv.arrowProdEquivProdArrow α (Fin M → α) (Fin B₀))
        (Measure.pi fun _ : Fin B₀ ↦ μ.prod (Measure.pi fun _ : Fin M ↦ μ))
        ((Measure.pi fun _ : Fin B₀ ↦ μ).prod
          (Measure.pi fun _ : Fin B₀ ↦ Measure.pi fun _ : Fin M ↦ μ)) :=
      measurePreserving_arrowProdEquivProdArrow α (Fin M → α) (Fin B₀) _ _
    have ih := measurePreserving_piSwapFin μ B₀ M
    have hprod : MeasurePreserving
        ((MeasurableEquiv.refl (Fin B₀ → α)).prodCongr
          { toFun f j i := f i j
            invFun g i j := g j i
            left_inv _ := rfl
            right_inv _ := rfl
            measurable_toFun := measurable_pi_iff.mpr fun j ↦
              measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply j).comp (measurable_pi_apply i)
            measurable_invFun := measurable_pi_iff.mpr fun i ↦
              measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply i).comp (measurable_pi_apply j) })
        ((Measure.pi fun _ : Fin B₀ ↦ μ).prod
          (Measure.pi fun _ : Fin B₀ ↦ Measure.pi fun _ : Fin M ↦ μ))
        ((Measure.pi fun _ : Fin B₀ ↦ μ).prod
          (Measure.pi fun _ : Fin M ↦ Measure.pi fun _ : Fin B₀ ↦ μ)) :=
      (MeasurePreserving.id _).prod ih
    have hreasm : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ (Fin B₀ → α)) 0).symm
        ((Measure.pi fun _ : Fin B₀ ↦ μ).prod
          (Measure.pi fun _ : Fin M ↦ Measure.pi fun _ : Fin B₀ ↦ μ))
        (Measure.pi fun _ : Fin (M + 1) ↦ Measure.pi fun _ : Fin B₀ ↦ μ) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ Measure.pi fun _ : Fin B₀ ↦ μ)
        0).symm
    have hcomp := hreasm.comp ((hprod.comp (hsplit.comp hpiSucc)))
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    have heq_fun : (fun (f : Fin B₀ → Fin (M + 1) → α) j i ↦ f i j) =
        ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ (Fin B₀ → α)) 0).symm ∘
          ⇑((MeasurableEquiv.refl (Fin B₀ → α)).prodCongr
            { toFun := fun f j i ↦ f i j
              invFun := fun g i j ↦ g j i
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              measurable_toFun := measurable_pi_iff.mpr fun j ↦
                measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply j).comp (measurable_pi_apply i)
              measurable_invFun := measurable_pi_iff.mpr fun i ↦
                measurable_pi_iff.mpr fun j ↦
                  (measurable_pi_apply i).comp (measurable_pi_apply j) }) ∘
          ⇑(MeasurableEquiv.arrowProdEquivProdArrow α (Fin M → α) (Fin B₀)) ∘
          ⇑(MeasurableEquiv.piCongrRight fun _ : Fin B₀ ↦ eSucc) := by
      ext f j i
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩ <;> rfl
    change Measure.map (fun (f : Fin B₀ → Fin (M + 1) → α) j i ↦ f i j) _ = _
    rw [heq_fun]
    exact hcomp.map_eq

theorem measurePreserving_ruelleVecStateSplit :
    ∀ (k : ℕ) (B : Fin k → ℕ) (M : ℕ),
      MeasurePreserving (ruelleVecStateSplit k B M) (ruelleVecMeasure k B M)
        ((ruelleWeightMeasure k B).prod (Measure.pi fun _ : Fin M ↦ ruelleGaussMeasure k B))
  | 0, B, M => by
    refine ⟨(ruelleVecStateSplit 0 B M).measurable, ?_⟩
    exact Measure.ext fun s hs ↦ by
      rw [MeasurableEquiv.map_apply]
      change (Measure.dirac () : Measure (RuelleVecState 0 B M))
          (⇑(ruelleVecStateSplit 0 B M) ⁻¹' s) =
        ((Measure.dirac () : Measure (RuelleWeightState 0 B)).prod
          (Measure.pi fun _ : Fin M ↦ (Measure.dirac () : Measure (RuelleGaussState 0 B)))) s
      have hpi_dirac :
          (Measure.pi fun _ : Fin M ↦ (Measure.dirac () : Measure (RuelleGaussState 0 B))) =
            Measure.dirac (fun _ : Fin M ↦ ()) := by
        exact Measure.ext fun t ht ↦ by
          by_cases h0 : (fun _ : Fin M ↦ ()) ∈ t
          · have ht1 : t = Set.univ := Set.eq_univ_iff_forall.mpr fun g ↦ by
              convert h0 using 1
            subst ht1; simp
          · have ht0 : t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun g hg ↦ h0 (by
              convert hg using 1)
            subst ht0; simp
      rw [hpi_dirac, Measure.dirac_prod_dirac,
        Measure.dirac_apply' _ (hs.preimage (ruelleVecStateSplit 0 B M).measurable),
        Measure.dirac_apply' _ hs]
      rfl
  | k + 1, B, M => by
    have ih := measurePreserving_ruelleVecStateSplit k (B ∘ Fin.succ) M
    let μ₁ : Measure ℝ := unitIntervalMeasure
    let μ₂ : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ gaussianReal 0 1
    let μ₃ : Measure (RuelleWeightState k (B ∘ Fin.succ)) :=
      ruelleWeightMeasure k (B ∘ Fin.succ)
    let μ₄ : Measure (Fin M → RuelleGaussState k (B ∘ Fin.succ)) :=
      Measure.pi fun _ : Fin M ↦ ruelleGaussMeasure k (B ∘ Fin.succ)
    let μW₀ := μ₁.prod μ₃
    let μG₀ : Measure (Fin M → ℝ × RuelleGaussState k (B ∘ Fin.succ)) :=
      Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1).prod (ruelleGaussMeasure k (B ∘ Fin.succ))
    have hm1 : MeasurePreserving
        (fun x : ℝ × (Fin M → ℝ) × RuelleVecState k (B ∘ Fin.succ) M ↦
          (x.1, (x.2.1, ruelleVecStateSplit k (B ∘ Fin.succ) M x.2.2)))
        (μ₁.prod (μ₂.prod (ruelleVecMeasure k (B ∘ Fin.succ) M)))
        (μ₁.prod (μ₂.prod (μ₃.prod μ₄))) :=
      (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod ih)
    let e : (ℝ × (Fin M → ℝ) × (RuelleWeightState k (B ∘ Fin.succ) ×
          (Fin M → RuelleGaussState k (B ∘ Fin.succ)))) ≃ᵐ
        ((ℝ × RuelleWeightState k (B ∘ Fin.succ)) ×
          ((Fin M → ℝ) × (Fin M → RuelleGaussState k (B ∘ Fin.succ)))) :=
      { toFun y := ((y.1, y.2.2.1), (y.2.1, y.2.2.2))
        invFun z := (z.1.1, z.2.1, (z.1.2, z.2.2))
        left_inv y := by rcases y with ⟨a, b, c, d⟩; rfl
        right_inv z := by rcases z with ⟨⟨a, c⟩, ⟨b, d⟩⟩; rfl
        measurable_toFun :=
          (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
            ((measurable_fst.comp measurable_snd).prodMk
              (measurable_snd.comp (measurable_snd.comp measurable_snd)))
        measurable_invFun :=
          (measurable_fst.comp measurable_fst).prodMk
            ((measurable_fst.comp measurable_snd).prodMk
              ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))) }
    have hm2 : MeasurePreserving e (μ₁.prod (μ₂.prod (μ₃.prod μ₄)))
        (μW₀.prod (μ₂.prod μ₄)) := by
      classical
      refine ⟨e.measurable, ?_⟩
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      rw [MeasurableEquiv.map_apply]
      have hst : MeasurableSet (e ⁻¹' (s ×ˢ t)) := (hs.prod ht).preimage e.measurable
      rw [Measure.prod_apply hst]
      have hp1 (a : ℝ) : MeasurableSet (Prod.mk a ⁻¹' (e ⁻¹' (s ×ˢ t))) :=
        hst.preimage measurable_prodMk_left
      have hp2 (a : ℝ) (b : Fin M → ℝ) :
          MeasurableSet (Prod.mk b ⁻¹' (Prod.mk a ⁻¹' (e ⁻¹' (s ×ˢ t)))) :=
        (hp1 a).preimage measurable_prodMk_left
      have h_outer (a : ℝ) :
          (μ₂.prod (μ₃.prod μ₄)) (Prod.mk a ⁻¹' (e ⁻¹' (s ×ˢ t))) =
            μ₃ (Prod.mk a ⁻¹' s) * (μ₂.prod μ₄) t := by
        rw [Measure.prod_apply (hp1 a)]
        have h_inner (b : Fin M → ℝ) :
            (μ₃.prod μ₄) (Prod.mk b ⁻¹' (Prod.mk a ⁻¹' (e ⁻¹' (s ×ˢ t)))) =
              μ₃ (Prod.mk a ⁻¹' s) * μ₄ (Prod.mk b ⁻¹' t) := by
          rw [Measure.prod_apply (hp2 a b)]
          have hset (c : RuelleWeightState k (B ∘ Fin.succ)) :
              Prod.mk c ⁻¹' (Prod.mk b ⁻¹' (Prod.mk a ⁻¹' (e ⁻¹' (s ×ˢ t)))) =
                if (a, c) ∈ s then Prod.mk b ⁻¹' t else ∅ := by
            ext d
            by_cases hac : (a, c) ∈ s
            · simp only [Set.mem_preimage, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
                Set.mem_prod, e, hac, true_and, ↓reduceIte]
            · simp only [Set.mem_preimage, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
                Set.mem_prod, e, hac, false_and, ↓reduceIte, Set.mem_empty_iff_false]
          have hμset (c : RuelleWeightState k (B ∘ Fin.succ)) :
              μ₄ (if (a, c) ∈ s then Prod.mk b ⁻¹' t else ∅) =
                if (a, c) ∈ s then μ₄ (Prod.mk b ⁻¹' t) else 0 := by
            split_ifs <;> simp
          simp_rw [hset, hμset]
          have hmeas_c : MeasurableSet (Prod.mk a ⁻¹' s) := hs.preimage measurable_prodMk_left
          calc ∫⁻ c, (if (a, c) ∈ s then μ₄ (Prod.mk b ⁻¹' t) else 0) ∂μ₃
              = ∫⁻ c, (Prod.mk a ⁻¹' s).indicator
                  (fun _ ↦ μ₄ (Prod.mk b ⁻¹' t)) c ∂μ₃ := rfl
            _ = μ₃ (Prod.mk a ⁻¹' s) * μ₄ (Prod.mk b ⁻¹' t) := by
                rw [lintegral_indicator hmeas_c, lintegral_const,
                  Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, mul_comm]
        calc ∫⁻ b, (μ₃.prod μ₄)
              (Prod.mk b ⁻¹' (Prod.mk a ⁻¹' (e ⁻¹' (s ×ˢ t)))) ∂μ₂
            = ∫⁻ b, μ₃ (Prod.mk a ⁻¹' s) * μ₄ (Prod.mk b ⁻¹' t) ∂μ₂ := by
              congr 1; ext b; exact h_inner b
          _ = μ₃ (Prod.mk a ⁻¹' s) * (μ₂.prod μ₄) t := by
              rw [lintegral_const_mul _ (measurable_measure_prodMk_left ht)]
              congr 1
              exact (Measure.prod_apply ht).symm
      calc ∫⁻ a, (μ₂.prod (μ₃.prod μ₄))
            (Prod.mk a ⁻¹' (e ⁻¹' (s ×ˢ t))) ∂μ₁
          = ∫⁻ a, μ₃ (Prod.mk a ⁻¹' s) * (μ₂.prod μ₄) t ∂μ₁ := by
            congr 1; ext a; exact h_outer a
        _ = μW₀ s * (μ₂.prod μ₄) t := by
            rw [lintegral_mul_const _ (measurable_measure_prodMk_left hs)]
            congr 1
            exact (Measure.prod_apply hs).symm
    have hG_pair : MeasurePreserving
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ (RuelleGaussState k (B ∘ Fin.succ))
          (Fin M)).symm
        (μ₂.prod μ₄) μG₀ :=
      (measurePreserving_arrowProdEquivProdArrow ℝ (RuelleGaussState k (B ∘ Fin.succ))
        (Fin M) (fun _ ↦ gaussianReal 0 1)
        (fun _ ↦ ruelleGaussMeasure k (B ∘ Fin.succ))).symm
    have hm3 : MeasurePreserving ((MeasurableEquiv.refl _).prodCongr
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ (RuelleGaussState k (B ∘ Fin.succ))
          (Fin M)).symm)
        (μW₀.prod (μ₂.prod μ₄)) (μW₀.prod μG₀) :=
      (MeasurePreserving.id _).prod hG_pair
    let e₀ : (ℝ × (Fin M → ℝ) × RuelleVecState k (B ∘ Fin.succ) M) ≃ᵐ
        ((ℝ × RuelleWeightState k (B ∘ Fin.succ)) ×
          (Fin M → ℝ × RuelleGaussState k (B ∘ Fin.succ))) :=
      { toFun x := ((x.1, vecStateWeight x.2.2), fun j ↦ (x.2.1 j, vecStateGauss x.2.2 j))
        invFun p := (p.1.1, fun j ↦ (p.2 j).1,
          ruelleVecStateCombine (p.1.2, fun j ↦ (p.2 j).2))
        left_inv x := by
          rcases x with ⟨u, g, ω'⟩
          exact Prod.ext rfl (Prod.ext rfl (ruelleVecStateCombine_split ω'))
        right_inv p := by
          rcases p with ⟨⟨u, ωW⟩, ωG⟩
          refine Prod.ext (Prod.ext rfl ?_) ?_
          · exact vecStateWeight_combine (ωW, fun j ↦ (ωG j).2)
          · funext j
            have h1 := congrFun (vecStateGauss_combine (ωW, fun j' ↦ (ωG j').2)) j
            exact Prod.ext rfl h1
        measurable_toFun :=
          (measurable_fst.prodMk
            ((measurable_vecStateWeight (B ∘ Fin.succ)).comp
              (measurable_snd.comp measurable_snd))).prodMk
            (measurable_pi_iff.mpr fun j ↦
              ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)).prodMk
                ((measurable_pi_apply j).comp
                  ((measurable_vecStateGauss (B ∘ Fin.succ)).comp
                    (measurable_snd.comp measurable_snd))))
        measurable_invFun :=
          (measurable_fst.comp measurable_fst).prodMk
            ((measurable_pi_iff.mpr fun j ↦
              measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)).prodMk
              ((measurable_ruelleVecStateCombine (B ∘ Fin.succ)).comp
                ((measurable_snd.comp measurable_fst).prodMk
                  (measurable_pi_iff.mpr fun j ↦
                    measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd))))) }
    have hmp₀ : MeasurePreserving e₀
        (μ₁.prod (μ₂.prod (ruelleVecMeasure k (B ∘ Fin.succ) M))) (μW₀.prod μG₀) := by
      have hcomp := hm3.comp (hm2.comp hm1)
      refine ⟨e₀.measurable, ?_⟩
      have heq_fun : ⇑e₀ = ⇑((MeasurableEquiv.refl _).prodCongr
          (MeasurableEquiv.arrowProdEquivProdArrow ℝ (RuelleGaussState k (B ∘ Fin.succ))
            (Fin M)).symm) ∘ ⇑e ∘
          fun x : ℝ × (Fin M → ℝ) × RuelleVecState k (B ∘ Fin.succ) M ↦
            (x.1, (x.2.1, ruelleVecStateSplit k (B ∘ Fin.succ) M x.2.2)) := rfl
      rw [heq_fun]
      exact hcomp.map_eq
    have hpi : MeasurePreserving
        (MeasurableEquiv.piCongrRight fun _ : Fin (B 0) ↦ e₀)
        (ruelleVecMeasure (k + 1) B M)
        (Measure.pi fun _ : Fin (B 0) ↦ μW₀.prod μG₀) := by
      refine ⟨(MeasurableEquiv.piCongrRight fun _ : Fin (B 0) ↦ e₀).measurable, ?_⟩
      change Measure.map (fun ω i ↦ e₀ (ω i)) (Measure.pi fun _ ↦ _) = _
      exact (Measure.pi_map_pi fun _ : Fin (B 0) ↦ hmp₀.measurable.aemeasurable).trans (by
        congr 1; funext _; exact hmp₀.map_eq)
    have hsplit : MeasurePreserving
        (MeasurableEquiv.arrowProdEquivProdArrow
          (ℝ × RuelleWeightState k (B ∘ Fin.succ))
          (Fin M → ℝ × RuelleGaussState k (B ∘ Fin.succ)) (Fin (B 0)))
        (Measure.pi fun _ : Fin (B 0) ↦ μW₀.prod μG₀)
        ((Measure.pi fun _ : Fin (B 0) ↦ μW₀).prod (Measure.pi fun _ : Fin (B 0) ↦ μG₀)) :=
      measurePreserving_arrowProdEquivProdArrow _ _ (Fin (B 0)) (fun _ ↦ μW₀) (fun _ ↦ μG₀)
    let μG_leaf : Measure (ℝ × RuelleGaussState k (B ∘ Fin.succ)) :=
      (gaussianReal 0 1).prod (ruelleGaussMeasure k (B ∘ Fin.succ))
    have hswap := measurePreserving_piSwapFin μG_leaf (B 0) M
    have hprod : MeasurePreserving
        ((MeasurableEquiv.refl (RuelleWeightState (k + 1) B)).prodCongr
          { toFun f j i := f i j
            invFun g i j := g j i
            left_inv _ := rfl
            right_inv _ := rfl
            measurable_toFun := measurable_pi_iff.mpr fun j ↦
              measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply j).comp (measurable_pi_apply i)
            measurable_invFun := measurable_pi_iff.mpr fun i ↦
              measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply i).comp (measurable_pi_apply j) })
        ((Measure.pi fun _ : Fin (B 0) ↦ μW₀).prod
          (Measure.pi fun _ : Fin (B 0) ↦ Measure.pi fun _ : Fin M ↦ μG_leaf))
        ((Measure.pi fun _ : Fin (B 0) ↦ μW₀).prod
          (Measure.pi fun _ : Fin M ↦ Measure.pi fun _ : Fin (B 0) ↦ μG_leaf)) :=
      (MeasurePreserving.id _).prod hswap
    have hcomp := hprod.comp (hsplit.comp hpi)
    refine ⟨(ruelleVecStateSplit (k + 1) B M).measurable, ?_⟩
    have heq_fun : ⇑(ruelleVecStateSplit (k + 1) B M) =
        ⇑((MeasurableEquiv.refl (RuelleWeightState (k + 1) B)).prodCongr
          { toFun := fun (f : Fin (B 0) → Fin M → ℝ × RuelleGaussState k (B ∘ Fin.succ)) j i ↦
              f i j
            invFun := fun g i j ↦ g j i
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            measurable_toFun := measurable_pi_iff.mpr fun j ↦
              measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply j).comp (measurable_pi_apply i)
            measurable_invFun := measurable_pi_iff.mpr fun i ↦
              measurable_pi_iff.mpr fun j ↦
                (measurable_pi_apply i).comp (measurable_pi_apply j) }) ∘
        ⇑(MeasurableEquiv.arrowProdEquivProdArrow
          (ℝ × RuelleWeightState k (B ∘ Fin.succ))
          (Fin M → ℝ × RuelleGaussState k (B ∘ Fin.succ)) (Fin (B 0))) ∘
        ⇑(MeasurableEquiv.piCongrRight fun _ : Fin (B 0) ↦ e₀) := rfl
    rw [heq_fun]
    exact hcomp.map_eq

lemma measurePreserving_vecStateWeight (k : ℕ) (B : Fin k → ℕ) (M : ℕ) :
    MeasurePreserving (vecStateWeight (k := k) (M := M) (B := B))
      (ruelleVecMeasure k B M) (ruelleWeightMeasure k B) :=
  (measurePreserving_fst (μ := ruelleWeightMeasure k B)
    (ν := Measure.pi fun _ : Fin M ↦ ruelleGaussMeasure k B)).comp
    (measurePreserving_ruelleVecStateSplit k B M)

lemma measurePreserving_vecStateGauss (k : ℕ) (B : Fin k → ℕ) (M : ℕ) :
    MeasurePreserving (vecStateGauss (k := k) (M := M) (B := B))
      (ruelleVecMeasure k B M) (Measure.pi fun _ : Fin M ↦ ruelleGaussMeasure k B) :=
  (measurePreserving_snd (μ := ruelleWeightMeasure k B)
    (ν := Measure.pi fun _ : Fin M ↦ ruelleGaussMeasure k B)).comp
    (measurePreserving_ruelleVecStateSplit k B M)

theorem ruelleVecTreeZ_eq_sum_leafWeight :
    ∀ {k M : ℕ} (m : Fin k → ℝ) (a : Fin k → Fin M → ℝ) (B : Fin k → ℕ)
      (G : (Fin M → ℝ) → ℝ) (x : Fin M → ℝ) (ω : RuelleVecState k B M),
      ruelleVecTreeZ m a B G x ω =
        ∑ α : RuelleLeaf k B,
          leafWeight m B (vecStateWeight ω) α *
            G (fun j ↦ x j + leafField (fun r ↦ a r j) (vecStateGauss ω j) α)
  | 0, _, m, a, B, G, x, ω => by
    rw [ruelleVecTreeZ_zero]
    have h1 : ∀ α : RuelleLeaf 0 B,
        leafWeight m B (vecStateWeight ω) α *
          G (fun j ↦ x j + leafField (fun r ↦ a r j) (vecStateGauss ω j) α) = G x :=
      fun α ↦ by
        simp [leafWeight_zero]
    have hsum : (∑ α : RuelleLeaf 0 B,
        leafWeight m B (vecStateWeight ω) α *
          G (fun j ↦ x j + leafField (fun r ↦ a r j) (vecStateGauss ω j) α)) =
        ∑ _ : Unit, G x :=
      Finset.sum_congr rfl fun α _ ↦ h1 α
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
  | k + 1, M, m, a, B, G, x, ω => by
    change ∑ i : Fin (B 0), paretoWeight (m 0) (B 0) (ω i).1 *
        ruelleVecTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
          (fun j ↦ x j + a 0 j * (ω i).2.1 j) (ω i).2.2 = _
    have hsub (i : Fin (B 0)) :
        ruelleVecTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
          (fun j ↦ x j + a 0 j * (ω i).2.1 j) (ω i).2.2 =
          ∑ β : RuelleLeaf k (B ∘ Fin.succ),
            leafWeight (fun r ↦ m r.succ) (B ∘ Fin.succ) (vecStateWeight (ω i).2.2) β *
              G (fun j ↦ x j + a 0 j * (ω i).2.1 j +
                leafField (fun r ↦ a r.succ j) (vecStateGauss (ω i).2.2 j) β) :=
      ruelleVecTreeZ_eq_sum_leafWeight (fun r ↦ m r.succ) (fun r ↦ a r.succ)
        (B ∘ Fin.succ) G (fun j ↦ x j + a 0 j * (ω i).2.1 j) (ω i).2.2
    simp_rw [hsub, Finset.mul_sum]
    rw [show (∑ α : RuelleLeaf (k + 1) B,
          leafWeight m B (vecStateWeight ω) α *
            G (fun j ↦ x j + leafField (fun r ↦ a r j) (vecStateGauss ω j) α)) =
        ∑ i : Fin (B 0), ∑ β : RuelleLeaf k (B ∘ Fin.succ),
          leafWeight m B (vecStateWeight ω) (i, β) *
            G (fun j ↦ x j + leafField (fun r ↦ a r j) (vecStateGauss ω j) (i, β)) from
        Fintype.sum_prod_type _]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    have hw_eq : leafWeight m B (vecStateWeight ω) ((i, β) : RuelleLeaf (k + 1) B) =
        paretoWeight (m 0) (B 0) (ω i).1 *
          leafWeight (fun r ↦ m r.succ) (B ∘ Fin.succ) (vecStateWeight (ω i).2.2) β := rfl
    have harg : (fun j : Fin M ↦ x j + a 0 j * (ω i).2.1 j +
          leafField (fun r ↦ a r.succ j) (vecStateGauss (ω i).2.2 j) β) =
        fun j : Fin M ↦ x j +
          leafField (fun r ↦ a r j) (vecStateGauss ω j) ((i, β) : RuelleLeaf (k + 1) B) := by
      ext j
      have hf_eq := leafField_succ (k := k) (B := B) (fun r ↦ a r j) (vecStateGauss ω j) (i, β)
      change x j + a 0 j * (ω i).2.1 j +
          leafField (fun r ↦ a r.succ j) (vecStateGauss (ω i).2.2 j) β =
        x j + leafField (fun r ↦ a r j) (vecStateGauss ω j) (i, β)
      rw [hf_eq]
      change x j + a 0 j * (ω i).2.1 j +
          leafField (fun r ↦ a r.succ j) (vecStateGauss (ω i).2.2 j) β =
        x j + (a 0 j * (ω i).2.1 j +
          leafField (fun r ↦ a r.succ j) (vecStateGauss (ω i).2.2 j) β)
      ring
    rw [hw_eq, harg, mul_assoc]

lemma ruelleVecTreeZ_const_one {k M : ℕ} (m : Fin k → ℝ) (a : Fin k → Fin M → ℝ) (B : Fin k → ℕ)
    (x : Fin M → ℝ) (ω : RuelleVecState k B M) :
    ruelleVecTreeZ m a B (fun _ ↦ 1) x ω = ruelleTotalZ m B (vecStateWeight ω) := by
  rw [ruelleVecTreeZ_eq_sum_leafWeight]
  simp only [mul_one]
  rfl

end VecStateSplit

/-! ### Exponential integrability and product factorization for `ruelleVecTreeZ` -/

section VecExpIntegrable

lemma integrable_ruelleVec_exp_neg {k M : ℕ} (m : Fin k → ℝ) (a : Fin k → Fin M → ℝ)
    (B : Fin k → ℕ) {G : (Fin M → ℝ) → ℝ} (hG_cont : Continuous G) (hG_pos : ∀ y, 0 < G y)
    (hB : PosBranching B) (x : Fin M → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ Real.exp (-t * ruelleVecTreeZ m a B G x ω)) (ruelleVecMeasure k B M) := by
  refine Integrable.of_bound
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
      (measurable_ruelleVecTreeZ m a B hG_cont x)).aestronglyMeasurable 1 ?_
  filter_upwards [ae_ruelleVecTreeZ_pos m a B hG_pos hB x] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  nlinarith

lemma integrable_ruelleVec_exp_neg_child {k M : ℕ} (m : Fin (k + 1) → ℝ)
    (a : Fin (k + 1) → Fin M → ℝ) (B : Fin (k + 1) → ℕ) {G : (Fin M → ℝ) → ℝ}
    (hG_cont : Continuous G) (hG_pos : ∀ y, 0 < G y) (hB : PosBranching B)
    (x : Fin M → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : ℝ × (Fin M → ℝ) × RuelleVecState k (B ∘ Fin.succ) M ↦
        Real.exp (-t * paretoWeight (m 0) (B 0) p.1 *
          ruelleVecTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
            (fun j ↦ x j + a 0 j * p.2.1 j) p.2.2))
      (unitIntervalMeasure.prod ((Measure.pi fun _ : Fin M ↦ gaussianReal 0 1).prod
        (ruelleVecMeasure k (B ∘ Fin.succ) M))) := by
  let γM : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ gaussianReal 0 1
  let μ₀ := unitIntervalMeasure.prod (γM.prod (ruelleVecMeasure k (B ∘ Fin.succ) M))
  have hsub := measurable_ruelleVecTreeZ_pair (fun r ↦ m r.succ) (fun r ↦ a r.succ)
    (B ∘ Fin.succ) hG_cont
  have hw : Measurable (fun p : ℝ × (Fin M → ℝ) × RuelleVecState k (B ∘ Fin.succ) M ↦
      paretoWeight (m 0) (B 0) p.1) :=
    (measurable_const.mul measurable_fst).pow_const (-1 / m 0)
  have hx : Measurable (fun p : ℝ × (Fin M → ℝ) × RuelleVecState k (B ∘ Fin.succ) M ↦
      fun j : Fin M ↦ x j + a 0 j * p.2.1 j) :=
    measurable_pi_iff.mpr fun j ↦
      measurable_const.add
        (measurable_const.mul ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)))
  have harg : Measurable (fun p : ℝ × (Fin M → ℝ) × RuelleVecState k (B ∘ Fin.succ) M ↦
      (fun j : Fin M ↦ x j + a 0 j * p.2.1 j, p.2.2)) :=
    hx.prodMk (measurable_snd.comp measurable_snd)
  have hmeas : Measurable (fun p : ℝ × (Fin M → ℝ) × RuelleVecState k (B ∘ Fin.succ) M ↦
      Real.exp (-t * paretoWeight (m 0) (B 0) p.1 *
        ruelleVecTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
          (fun j ↦ x j + a 0 j * p.2.1 j) p.2.2)) :=
    Real.measurable_exp.comp ((measurable_const.mul hw).mul (hsub.comp harg))
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  have h1 : ∀ᵐ p ∂μ₀, p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have h2 : ∀ᵐ p ∂μ₀, RuelleVecGood p.2.2 :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (ae_ruelleVecGood (B ∘ Fin.succ)))
  filter_upwards [h1, h2] with p hp1 hp2
  have hw_pos : 0 < paretoWeight (m 0) (B 0) p.1 := paretoWeight_pos (hB 0) hp1.1
  have hz_pos : 0 < ruelleVecTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
      (fun j ↦ x j + a 0 j * p.2.1 j) p.2.2 :=
    ruelleVecTreeZ_pos_of_good _ _ _ hG_pos (posBranching_succ hB) _ hp2
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  nlinarith [mul_pos hw_pos hz_pos]

lemma ruelleVec_exp_neg_succ_prod_eq {k M : ℕ} (m : Fin (k + 1) → ℝ)
    (a : Fin (k + 1) → Fin M → ℝ) (B : Fin (k + 1) → ℕ)
    (G : (Fin M → ℝ) → ℝ) (x : Fin M → ℝ) (t : ℝ) :
    (∫ ω : RuelleVecState (k + 1) B M, Real.exp (-t * ruelleVecTreeZ m a B G x ω)
        ∂ruelleVecMeasure (k + 1) B M) =
      (∫ p : ℝ × (Fin M → ℝ) × RuelleVecState k (B ∘ Fin.succ) M,
          Real.exp (-t * paretoWeight (m 0) (B 0) p.1 *
            ruelleVecTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
              (fun j ↦ x j + a 0 j * p.2.1 j) p.2.2)
          ∂(unitIntervalMeasure.prod
            ((Measure.pi fun _ : Fin M ↦ gaussianReal 0 1).prod
              (ruelleVecMeasure k (B ∘ Fin.succ) M)))) ^ (B 0) := by
  let γM : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ gaussianReal 0 1
  let μ₀ : Measure (ℝ × (Fin M → ℝ) × RuelleVecState k (B ∘ Fin.succ) M) :=
    unitIntervalMeasure.prod (γM.prod (ruelleVecMeasure k (B ∘ Fin.succ) M))
  let f : (ℝ × (Fin M → ℝ) × RuelleVecState k (B ∘ Fin.succ) M) → ℝ := fun p ↦
    Real.exp (-t * paretoWeight (m 0) (B 0) p.1 *
      ruelleVecTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
        (fun j ↦ x j + a 0 j * p.2.1 j) p.2.2)
  have hrew : (fun ω : RuelleVecState (k + 1) B M ↦
        Real.exp (-t * ruelleVecTreeZ m a B G x ω)) =
      fun ω ↦ ∏ i : Fin (B 0), f (ω i) := by
    ext ω
    dsimp only [ruelleVecTreeZ, f]
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring_nf
  rw [hrew]
  change ∫ ω : Fin (B 0) → ℝ × (Fin M → ℝ) × RuelleVecState k (B ∘ Fin.succ) M,
      ∏ i, f (ω i) ∂(Measure.pi fun _ : Fin (B 0) ↦ μ₀) = (∫ p, f p ∂μ₀) ^ (B 0)
  rw [MeasureTheory.integral_fin_nat_prod_eq_prod (fun (_ : Fin (B 0)) ↦ f)]
  simp

lemma ruelleVec_exp_neg_succ_eq {k M : ℕ} (m : Fin (k + 1) → ℝ)
    (a : Fin (k + 1) → Fin M → ℝ) (B : Fin (k + 1) → ℕ)
    {G : (Fin M → ℝ) → ℝ} (hG_cont : Continuous G) (hG_pos : ∀ y, 0 < G y) (hB : PosBranching B)
    (x : Fin M → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω : RuelleVecState (k + 1) B M, Real.exp (-t * ruelleVecTreeZ m a B G x ω)
        ∂ruelleVecMeasure (k + 1) B M) =
      (∫ u : ℝ, ∫ z : Fin M → ℝ, ∫ ω' : RuelleVecState k (B ∘ Fin.succ) M,
          Real.exp (-t * paretoWeight (m 0) (B 0) u *
            ruelleVecTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
              (fun j ↦ x j + a 0 j * z j) ω')
          ∂ruelleVecMeasure k (B ∘ Fin.succ) M
          ∂(Measure.pi fun _ : Fin M ↦ gaussianReal 0 1)
          ∂unitIntervalMeasure) ^ (B 0) := by
  let γM : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ gaussianReal 0 1
  rw [ruelleVec_exp_neg_succ_prod_eq]
  congr 1
  have hf_int := integrable_ruelleVec_exp_neg_child m a B hG_cont hG_pos hB x ht
  rw [integral_prod _ hf_int]
  refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
  have hw_pos : 0 < paretoWeight (m 0) (B 0) u := paretoWeight_pos (hB 0) hu.1
  have hsub := measurable_ruelleVecTreeZ_pair (fun r ↦ m r.succ) (fun r ↦ a r.succ)
    (B ∘ Fin.succ) hG_cont
  have hx : Measurable (fun p : (Fin M → ℝ) × RuelleVecState k (B ∘ Fin.succ) M ↦
      fun j : Fin M ↦ x j + a 0 j * p.1 j) :=
    measurable_pi_iff.mpr fun j ↦
      measurable_const.add (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst))
  have harg : Measurable (fun p : (Fin M → ℝ) × RuelleVecState k (B ∘ Fin.succ) M ↦
      (fun j : Fin M ↦ x j + a 0 j * p.1 j, p.2)) :=
    hx.prodMk measurable_snd
  have hu_meas : Measurable (fun p : (Fin M → ℝ) × RuelleVecState k (B ∘ Fin.succ) M ↦
      Real.exp (-t * paretoWeight (m 0) (B 0) u *
        ruelleVecTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
          (fun j ↦ x j + a 0 j * p.1 j) p.2)) :=
    Real.measurable_exp.comp (measurable_const.mul (hsub.comp harg))
  have hu_int : Integrable (fun p : (Fin M → ℝ) × RuelleVecState k (B ∘ Fin.succ) M ↦
      Real.exp (-t * paretoWeight (m 0) (B 0) u *
        ruelleVecTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
          (fun j ↦ x j + a 0 j * p.1 j) p.2))
      (γM.prod (ruelleVecMeasure k (B ∘ Fin.succ) M)) := by
    refine Integrable.of_bound hu_meas.aestronglyMeasurable 1
      ((Measure.quasiMeasurePreserving_snd.ae (ae_ruelleVecGood (B ∘ Fin.succ))).mono
        fun p hp ↦ ?_)
    have hz := ruelleVecTreeZ_pos_of_good (fun r ↦ m r.succ) (fun r ↦ a r.succ)
      (B ∘ Fin.succ) hG_pos (posBranching_succ hB) (fun j ↦ x j + a 0 j * p.1 j) hp
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [mul_pos hw_pos hz]
  exact integral_prod _ hu_int

lemma integral_const_ruelleVec {k M : ℕ} (B : Fin k → ℕ) (c : ℝ) :
    ∫ _ : RuelleVecState k B M, c ∂ruelleVecMeasure k B M = c := by
  rw [integral_const, probReal_univ, one_smul]

end VecExpIntegrable

end ProbabilityTheory

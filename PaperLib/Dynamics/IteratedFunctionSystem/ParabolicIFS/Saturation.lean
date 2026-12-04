module

public import PaperLib.Dynamics.IteratedFunctionSystem.ParabolicIFS.MildDistortion
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import PaperLib.Dynamics.IntervalMap.AffineCantorSet
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Variational Saturation and Hyperbolic Subsystem Exhaustion for Parabolic IFSs

Variational dimension saturation and finite hyperbolic subsystem exhaustion for $C^1$ and $C^2$
parabolic iterated function systems on `[0, 1]`.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.pifsLyapunovIntegrand`, `PaperLib.Dynamics.pifsLyapunov`: pointwise and
  integrated symbolic Lyapunov exponent of a measure on `ℕ → ι`.
- `PaperLib.Dynamics.measureDimHOn`, `PaperLib.Dynamics.IsSaturated`: upper Hausdorff dimension of
  a Borel measure on `X` and variational dimension saturation.

## Main results

- `PaperLib.Dynamics.isSaturated_of_finite`, `PaperLib.Dynamics.isSaturated_fareyIFS`: variational
  dimension saturation for finite non-critical $C^2$ parabolic IFSs and the Farey system.
- `PaperLib.Dynamics.exists_hyperbolic_subsystem`: finite equal-length strictly hyperbolic
  pairwise-disjoint block subsystem exhaustion capturing Hausdorff dimension within any `ε > 0`.

## References

* R. D. Mauldin and M. Urbański, *Parabolic iterated function systems*, Ergodic Theory Dynam.
  Systems **20** (2000), no. 5, 1423–1447, doi:10.1017/S0143385700000778.
* R. D. Mauldin and M. Urbański, *Fractal Measures for Parabolic IFS*, Adv. Math. (2002),
  doi:10.1006/aima.2001.2049.
* R. D. Mauldin and M. Urbański, *Graph Directed Markov Systems: Geometry and Dynamics of Limit
  Sets*, Cambridge University Press, 2003, doi:10.1017/CBO9780511543050.
* P. Walters, *An Introduction to Ergodic Theory*, Springer GTM **79**, 1982,
  doi:10.1007/978-1-4612-5775-2.
-/

public section

open Set Filter Metric MeasureTheory
open scoped NNReal ENNReal Topology

namespace PaperLib.Dynamics

open _root_.Dynamics

section Definitions

variable {ι : Type*}

/-- Pointwise extended-nonnegative Lyapunov integrand `-log |deriv (φ (ω 0)) (π (σ ω))|` of an
interval IFS, taking value `⊤` at critical points where `deriv (φ (ω 0)) (π (σ ω)) = 0`. -/
noncomputable def pifsLyapunovIntegrand (φ : ι → ℝ → ℝ) (X : Set ℝ) (ω : ℕ → ι) : ℝ≥0∞ :=
  if deriv (φ (ω 0)) (pifsCodingMap φ X (seqShift ω)) = 0 then ⊤
  else ENNReal.ofReal (-Real.log |deriv (φ (ω 0)) (pifsCodingMap φ X (seqShift ω))|)

lemma pifsLyapunovIntegrand_def (φ : ι → ℝ → ℝ) (X : Set ℝ) :
    pifsLyapunovIntegrand φ X = fun ω ↦
      if deriv (φ (ω 0)) (pifsCodingMap φ X (seqShift ω)) = 0 then ⊤
      else ENNReal.ofReal (-Real.log |deriv (φ (ω 0)) (pifsCodingMap φ X (seqShift ω))|) := by
  rfl

@[grind =]
lemma pifsLyapunovIntegrand_apply (φ : ι → ℝ → ℝ) (X : Set ℝ) (ω : ℕ → ι) :
    pifsLyapunovIntegrand φ X ω =
      if deriv (φ (ω 0)) (pifsCodingMap φ X (seqShift ω)) = 0 then ⊤
      else ENNReal.ofReal (-Real.log |deriv (φ (ω 0)) (pifsCodingMap φ X (seqShift ω))|) := by
  rfl

/-- Symbolic Lyapunov exponent `∫⁻ ω, pifsLyapunovIntegrand φ X ω ∂ν` of a measure `ν` on
`ℕ → ι`. -/
noncomputable def pifsLyapunov [MeasurableSpace ι] (φ : ι → ℝ → ℝ) (X : Set ℝ)
    (ν : Measure (ℕ → ι)) : ℝ≥0∞ :=
  ∫⁻ ω, pifsLyapunovIntegrand φ X ω ∂ν

lemma pifsLyapunov_def [MeasurableSpace ι] (φ : ι → ℝ → ℝ) (X : Set ℝ) :
    pifsLyapunov φ X = fun ν ↦ ∫⁻ ω, pifsLyapunovIntegrand φ X ω ∂ν := by
  rfl

@[grind =]
lemma pifsLyapunov_apply [MeasurableSpace ι] (φ : ι → ℝ → ℝ) (X : Set ℝ)
    (ν : Measure (ℕ → ι)) :
    pifsLyapunov φ X ν = ∫⁻ ω, pifsLyapunovIntegrand φ X ω ∂ν := by
  rfl

/-- Upper Hausdorff dimension `⨅ (A ⊆ X) (_ : μ A = 1), dimH A` of a Borel measure `μ` on `X`.
When `μ` is a probability measure supported on `X`, this equals the infimum of Hausdorff dimensions
of full-measure subsets of `X`; if no subset `A ⊆ X` has `μ A = 1` (e.g., when `μ = 0` or
`μ X < 1`), the empty infimum evaluates to `⊤`. -/
noncomputable def measureDimHOn (X : Set ℝ) (μ : Measure ℝ) : ℝ≥0∞ :=
  ⨅ (A : Set ℝ) (_ : A ⊆ X) (_ : μ A = 1), dimH A

lemma measureDimHOn_def (X : Set ℝ) :
    measureDimHOn X = fun μ ↦ ⨅ (A : Set ℝ) (_ : A ⊆ X) (_ : μ A = 1), dimH A := by
  rfl

lemma measureDimHOn_apply (X : Set ℝ) (μ : Measure ℝ) :
    measureDimHOn X μ = ⨅ (A : Set ℝ) (_ : A ⊆ X) (_ : μ A = 1), dimH A := by
  rfl

/-- Variational dimension saturation: `dimH (pifsLimitSet φ X)` equals the supremum of
`measureDimHOn X (Measure.map (pifsCodingMap φ X) ν)` over shift-invariant ergodic probability
measures `ν` on `ℕ → ι` of finite Lyapunov exponent. Intended for measurable structures on `ι`
(such as discrete Borel spaces) making `pifsCodingMap φ X` measurable, since otherwise
`Measure.map (pifsCodingMap φ X) ν = 0` and `measureDimHOn X 0 = ⊤`. -/
def IsSaturated [MeasurableSpace ι] (φ : ι → ℝ → ℝ) (X : Set ℝ) : Prop :=
  dimH (pifsLimitSet φ X) =
    ⨆ (ν : Measure (ℕ → ι)) (_ : IsProbabilityMeasure ν)
      (_ : MeasurePreserving seqShift ν ν) (_ : Ergodic seqShift ν)
      (_ : pifsLyapunov φ X ν < ⊤),
      measureDimHOn X (Measure.map (pifsCodingMap φ X) ν)

lemma isSaturated_def [MeasurableSpace ι] (φ : ι → ℝ → ℝ) (X : Set ℝ) :
    IsSaturated φ X =
      (dimH (pifsLimitSet φ X) =
        ⨆ (ν : Measure (ℕ → ι)) (_ : IsProbabilityMeasure ν)
          (_ : MeasurePreserving seqShift ν ν) (_ : Ergodic seqShift ν)
          (_ : pifsLyapunov φ X ν < ⊤),
          measureDimHOn X (Measure.map (pifsCodingMap φ X) ν)) := by
  rfl

lemma isSaturated_iff [MeasurableSpace ι] {φ : ι → ℝ → ℝ} {X : Set ℝ} :
    IsSaturated φ X ↔
      dimH (pifsLimitSet φ X) =
        ⨆ (ν : Measure (ℕ → ι)) (_ : IsProbabilityMeasure ν)
          (_ : MeasurePreserving seqShift ν ν) (_ : Ergodic seqShift ν)
          (_ : pifsLyapunov φ X ν < ⊤),
          measureDimHOn X (Measure.map (pifsCodingMap φ X) ν) := by
  rfl

end Definitions

section BlockExtraction

private lemma wordConcatTuple_rpow_sum_gt {ι : Type*} {φ : ι → ℝ → ℝ}
    (h : IsParabolicIFS φ (Icc 0 1)) (hne0 : ∀ i : ι, ∀ x ∈ Icc 0 1, deriv (φ i) x ≠ 0)
    {C : ℝ} (hC : 1 ≤ C) {m : ℕ} (hm1 : 1 ≤ m) {F' : Finset (Word ι)}
    (hF'_jc : ∀ w ∈ F', JumpConcat φ m w)
    (hF'_disj : ∀ u ∈ F', ∀ v ∈ F', u ≠ v →
      Disjoint (ifsCell φ (Icc 0 1) u) (ifsCell φ (Icc 0 1) v))
    (hbd_jc : ∀ {k : ℕ} {w : Word ι}, 1 ≤ k → JumpConcat φ k w →
      ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |deriv (wordMap φ w) x| ≤ C * |deriv (wordMap φ w) y|)
    {s : ℝ} (hs0 : 0 < s) (hF'_sum : 2 * C ^ s < ∑ w ∈ F', diam (ifsCell φ (Icc 0 1) w) ^ s)
    {Q : ℕ} (hQ1 : 1 ≤ Q) :
    (2 : ℝ) ^ Q < ∑ f : Fin Q → ↥F',
      diam (ifsCell φ (Icc 0 1) (wordConcatTuple fun r ↦ (f r).1)) ^ s := by
  have hC_pos : 0 < C := by linarith
  have hprod_sum : (∏ _r : Fin Q, ∑ w ∈ F', diam (ifsCell φ (Icc 0 1) w) ^ s) =
      ∑ f : Fin Q → ↥F', ∏ r : Fin Q, diam (ifsCell φ (Icc 0 1) (f r).1) ^ s := by
    rw [← Finset.sum_attach (s := F') (f := fun w ↦ diam (ifsCell φ (Icc 0 1) w) ^ s)]
    exact Fintype.prod_sum fun (_ : Fin Q) (w : ↥F') ↦ diam (ifsCell φ (Icc 0 1) w.1) ^ s
  have hterm_ge : ∀ f : Fin Q → ↥F',
      (C ^ (-s)) ^ Q * (∏ r : Fin Q, diam (ifsCell φ (Icc 0 1) (f r).1) ^ s) ≤
        diam (ifsCell φ (Icc 0 1) (wordConcatTuple fun r ↦ (f r).1)) ^ s := fun f ↦ by
    have hp := (wordConcatTuple_properties h hne0 hC hm1 hF'_jc hF'_disj hbd_jc hQ1
      (fun r ↦ (f r).1) fun r ↦ (f r).2).2.1
    have hd_nn : ∀ r : Fin Q, 0 ≤ diam (ifsCell φ (Icc 0 1) (f r).1) := fun _ ↦ diam_nonneg
    have hprod_rpow : (∏ r : Fin Q, diam (ifsCell φ (Icc 0 1) (f r).1)) ^ s =
        ∏ r : Fin Q, diam (ifsCell φ (Icc 0 1) (f r).1) ^ s :=
      Finset.induction_on (Finset.univ : Finset (Fin Q)) (by simp) fun a S ha ih ↦ by
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hd_nn a) (Finset.prod_nonneg fun r _ ↦ hd_nn r), ih]
    have hrpow_eq : (C ^ (- (Q : ℝ)) * ∏ r : Fin Q, diam (ifsCell φ (Icc 0 1) (f r).1)) ^ s =
        (C ^ (-s)) ^ Q * ∏ r : Fin Q, diam (ifsCell φ (Icc 0 1) (f r).1) ^ s := by
      rw [Real.mul_rpow (Real.rpow_nonneg hC_pos.le _) (Finset.prod_nonneg fun r _ ↦ hd_nn r),
        hprod_rpow, ← Real.rpow_mul hC_pos.le,
        ← Real.rpow_natCast (C ^ (-s)) Q, ← Real.rpow_mul hC_pos.le]; congr 2; ring
    exact hrpow_eq ▸ Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg hC_pos.le _) (Finset.prod_nonneg fun r _ ↦ hd_nn r)) hp hs0.le
  have hbase_gt : 2 < C ^ (-s) * ∑ w ∈ F', diam (ifsCell φ (Icc 0 1) w) ^ s := by
    rw [Real.rpow_neg hC_pos.le]
    exact (lt_inv_mul_iff₀ (Real.rpow_pos_of_pos hC_pos s)).mpr (by linarith)
  calc (2 : ℝ) ^ Q < (C ^ (-s) * ∑ w ∈ F', diam (ifsCell φ (Icc 0 1) w) ^ s) ^ Q :=
        pow_lt_pow_left₀ hbase_gt zero_le_two (by omega)
    _ = (C ^ (-s)) ^ Q * ∏ _r : Fin Q, ∑ w ∈ F', diam (ifsCell φ (Icc 0 1) w) ^ s := by
        rw [mul_pow, Finset.prod_const, Finset.card_fin]
    _ = ∑ f : Fin Q → ↥F', (C ^ (-s)) ^ Q * ∏ r, diam (ifsCell φ (Icc 0 1) (f r).1) ^ s := by
        rw [hprod_sum, Finset.mul_sum]
    _ ≤ ∑ f : Fin Q → ↥F', diam (ifsCell φ (Icc 0 1) (wordConcatTuple fun r ↦ (f r).1)) ^ s :=
        Finset.sum_le_sum fun f _ ↦ hterm_ge f

private lemma exists_equalized_block_finset {ι : Type*} {φ : ι → ℝ → ℝ}
    (h : IsParabolicIFS φ (Icc 0 1)) (hd1 : pifsDistortion φ (Icc 0 1) 1 < ⊤)
    {C ρ : ℝ} (hC : 1 ≤ C) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hb_le : ∀ b, IsJumpWord φ b → ∀ x ∈ Icc 0 1, |deriv (wordMap φ b) x| ≤ ρ)
    (hbd_jc : ∀ {k : ℕ} {w : Word ι}, 1 ≤ k → JumpConcat φ k w →
      ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |deriv (wordMap φ w) x| ≤ C * |deriv (wordMap φ w) y|)
    {A : Set ℝ} (hA_sub : A ⊆ jumpLimitSet φ ∩ Icc 0 1)
    {s : ℝ} (hs0 : 0 < s) (hs_lt : ENNReal.ofReal s < dimH A) (M₀ : ℝ) :
    ∃ p₀ m₀ : ℕ, 2 ≤ p₀ ∧ 2 ≤ m₀ ∧ m₀ ≤ p₀ ∧ ∃ G : Finset (Word ι), 2 ≤ G.card ∧
      (∀ u ∈ G, u.length = p₀ ∧ JumpConcat φ m₀ u) ∧
      (∀ u ∈ G, ∀ v ∈ G, u ≠ v → Disjoint (ifsCell φ (Icc 0 1) u) (ifsCell φ (Icc 0 1) v)) ∧
      M₀ * C ^ s < ∑ u ∈ G, diam (ifsCell φ (Icc 0 1) u) ^ s := by
  classical
  obtain ⟨hne0, _⟩ := deriv_ne_zero_of_pifsDistortion_one_lt_top hd1
  obtain ⟨m, hm1, F', _, hF'_jc, hF'_disj, hF'_sum⟩ :=
    exists_disjoint_jumpConcat_finset h hd1 hC hρ0 hρ1 hb_le hbd_jc hA_sub hs0 hs_lt
  let L : ℕ := F'.sup List.length
  have hlen_le_L : ∀ w ∈ F', w.length ≤ L := fun w hw ↦ Finset.le_sup (f := List.length) hw
  obtain ⟨Q, hQ2, hQ_gt⟩ := pow_two_gt_mul_linear L (max (M₀ * C ^ s) 1)
  have hQ1 : 1 ≤ Q := by omega
  let T : Finset (Fin Q → ↥F') := Finset.univ
  have hword_len : ∀ f : Fin Q → ↥F',
      Q ≤ (wordConcatTuple fun r ↦ (f r).1).length ∧
        (wordConcatTuple fun r ↦ (f r).1).length ≤ Q * L := by
    have haux : ∀ k : ℕ, ∀ g : Fin k → ↥F',
        k ≤ (wordConcatTuple fun r ↦ (g r).1).length ∧
          (wordConcatTuple fun r ↦ (g r).1).length ≤ k * L := fun k ↦
      Nat.rec (fun _ ↦ by simp [wordConcatTuple_zero]) (fun k ih g ↦ by
        rw [wordConcatTuple_succ, List.length_append, Nat.succ_mul]
        have hih := ih (fun r ↦ g r.castSucc)
        have h1 : 1 ≤ (g (Fin.last k)).1.length :=
          hm1.trans (jumpConcat_length_ge (hF'_jc _ (g (Fin.last k)).2))
        have h2 : (g (Fin.last k)).1.length ≤ L := hlen_le_L _ (g (Fin.last k)).2
        omega) k
    exact haux Q
  have hsum_T : (2 : ℝ) ^ Q <
      ∑ f ∈ T, diam (ifsCell φ (Icc 0 1) (wordConcatTuple fun r ↦ (f r).1)) ^ s :=
    wordConcatTuple_rpow_sum_gt h hne0 hC hm1 hF'_jc hF'_disj hbd_jc hs0 hF'_sum hQ1
  let P_range : Finset ℕ := Finset.range (Q * L + 1)
  have hfiber_sum : ∑ f ∈ T, diam (ifsCell φ (Icc 0 1) (wordConcatTuple fun r ↦ (f r).1)) ^ s =
      ∑ p₀ ∈ P_range, ∑ f ∈ T.filter (fun f ↦ (wordConcatTuple fun r ↦ (f r).1).length = p₀),
        diam (ifsCell φ (Icc 0 1) (wordConcatTuple fun r ↦ (f r).1)) ^ s :=
    (Finset.sum_fiberwise_of_maps_to
      (fun f _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hword_len f).2)) _).symm
  obtain ⟨p₀, _, hp₀_gt⟩ : ∃ p₀ ∈ P_range, max (M₀ * C ^ s) 1 <
      ∑ f ∈ T.filter (fun f ↦ (wordConcatTuple fun r ↦ (f r).1).length = p₀),
        diam (ifsCell φ (Icc 0 1) (wordConcatTuple fun r ↦ (f r).1)) ^ s := by
    by_contra hall; push Not at hall
    have hle : ∑ p₀ ∈ P_range,
        ∑ f ∈ T.filter (fun f ↦ (wordConcatTuple fun r ↦ (f r).1).length = p₀),
          diam (ifsCell φ (Icc 0 1) (wordConcatTuple fun r ↦ (f r).1)) ^ s ≤
        ((Q * L + 1 : ℕ) : ℝ) * max (M₀ * C ^ s) 1 :=
      (Finset.sum_le_sum hall).trans_eq (by simp [P_range])
    linarith [hsum_T, hfiber_sum, hQ_gt]
  let T₀ := T.filter fun f ↦ (wordConcatTuple fun r ↦ (f r).1).length = p₀
  have hT₀_ne : T₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
    change T₀ = ∅ at hemp
    have hgt : max (M₀ * C ^ s) 1 <
        ∑ f ∈ T₀, diam (ifsCell φ (Icc 0 1) (wordConcatTuple fun r ↦ (f r).1)) ^ s := hp₀_gt
    rw [hemp, Finset.sum_empty] at hgt; linarith [le_max_right (M₀ * C ^ s) 1]
  obtain ⟨f₀, hf₀⟩ := hT₀_ne
  have hp₀_ge2 : 2 ≤ p₀ := by
    have h1 := (Finset.mem_filter.mp hf₀).2; have h2 := (hword_len f₀).1; omega
  have hm₀_ge2 : 2 ≤ Q * m := by nlinarith
  have hm₀_le_p₀ : Q * m ≤ p₀ := by
    have h1 := (Finset.mem_filter.mp hf₀).2
    have h2 := jumpConcat_length_ge (wordConcatTuple_properties h hne0 hC hm1 hF'_jc hF'_disj
      hbd_jc hQ1 (fun r ↦ (f₀ r).1) fun r ↦ (f₀ r).2).1
    omega
  have hinj_concat : ∀ f₁ ∈ T₀, ∀ f₂ ∈ T₀,
      (wordConcatTuple fun r ↦ (f₁ r).1) = (wordConcatTuple fun r ↦ (f₂ r).1) → f₁ = f₂ :=
    fun f₁ _ f₂ _ heq ↦ funext fun r ↦ Subtype.ext (congr_fun (wordConcatTuple_injective
      (fun u hu v hv hp ↦ jumpConcat_prefix_free m (hF'_jc u hu) (hF'_jc v hv) hp)
      (fun r ↦ (f₁ r).2) (fun r ↦ (f₂ r).2) heq) r)
  let G : Finset (Word ι) := T₀.image fun f ↦ wordConcatTuple fun r ↦ (f r).1
  have hG_sum : ∑ u ∈ G, diam (ifsCell φ (Icc 0 1) u) ^ s =
      ∑ f ∈ T₀, diam (ifsCell φ (Icc 0 1) (wordConcatTuple fun r ↦ (f r).1)) ^ s :=
    Finset.sum_image hinj_concat
  have hG_props : ∀ u ∈ G, u.length = p₀ ∧ JumpConcat φ (Q * m) u := fun u hu ↦ by
    obtain ⟨f, hfT₀, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨(Finset.mem_filter.mp hfT₀).2, (wordConcatTuple_properties h hne0 hC hm1 hF'_jc hF'_disj
      hbd_jc hQ1 (fun r ↦ (f r).1) fun r ↦ (f r).2).1⟩
  have hG_disj : ∀ u ∈ G, ∀ v ∈ G, u ≠ v →
      Disjoint (ifsCell φ (Icc 0 1) u) (ifsCell φ (Icc 0 1) v) := fun u hu v hv huv ↦ by
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hv
    exact (wordConcatTuple_properties h hne0 hC hm1 hF'_jc hF'_disj hbd_jc hQ1
      (fun r ↦ (f r).1) fun r ↦ (f r).2).2.2 (fun r ↦ (g r).1) (fun r ↦ (g r).2)
      fun hEq ↦ huv (congr_arg _ hEq)
  have hG_card : 2 ≤ G.card := by
    have h1_lt : 1 < ∑ u ∈ G, diam (ifsCell φ (Icc 0 1) u) ^ s :=
      hG_sum ▸ (le_max_right _ _).trans_lt hp₀_gt
    have hdiam_lt1 : ∀ u ∈ G, diam (ifsCell φ (Icc 0 1) u) ^ s < 1 := fun u hu ↦ by
      have hd_le : diam (ifsCell φ (Icc 0 1) u) ≤ ρ ^ (Q * m) := by
        refine diam_le_of_forall_dist_le (pow_nonneg hρ0.le _) fun a ha b hb ↦ ?_
        rcases (ifsCell_def φ (Icc 0 1) u ▸ ha) with ⟨x, hx, rfl⟩
        rcases (ifsCell_def φ (Icc 0 1) u ▸ hb) with ⟨y, hy, rfl⟩
        rw [Real.dist_eq]
        exact (abs_sub_image_le_of_abs_deriv_le (convex_Icc 0 1)
          (fun z hz ↦ (wordMap_differentiableAt_and_ne_zero h.toIsIntervalIFS hne0 u hz).1)
          (fun z hz ↦ jumpConcat_deriv_pow_le h.toIsIntervalIFS hρ0.le hb_le hne0
            (hG_props u hu).2 hz) hx hy).trans (mul_le_of_le_one_right (pow_nonneg hρ0.le _)
            (abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩))
      exact Real.rpow_lt_one diam_nonneg (hd_le.trans_lt (pow_lt_one₀ hρ0.le hρ1 (by omega))) hs0
    have hle_card : ∑ u ∈ G, diam (ifsCell φ (Icc 0 1) u) ^ s ≤ G.card :=
      (Finset.sum_le_sum fun u hu ↦ (hdiam_lt1 u hu).le).trans_eq (by simp)
    by_contra hlt2; have : (G.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : G.card ≤ 1)
    linarith
  exact ⟨p₀, Q * m, hp₀_ge2, hm₀_ge2, hm₀_le_p₀, G, hG_card, hG_props, hG_disj,
    by rw [hG_sum]; exact (le_max_left _ _).trans_lt hp₀_gt⟩

private def blockFlattenWord {ι : Type*} {W : Finset (Word ι)} : Word W → Word ι
  | [] => []
  | w :: u => w.1 ++ blockFlattenWord u

private lemma wordMap_blockSubsystem {ι : Type*} (φ : ι → ℝ → ℝ) {W : Finset (Word ι)}
    (U : Word W) :
    wordMap (fun w : W ↦ wordMap φ w.1) U = wordMap φ (blockFlattenWord U) := by
  induction U with
  | nil => simp [blockFlattenWord, wordMap_nil]
  | cons w U ih => rw [blockFlattenWord, wordMap_cons, wordMap_append, ih]

private def blockConcatSeq {ι : Type*} [Inhabited ι] (p : ℕ) {W : Finset (Word ι)}
    (Ω : ℕ → W) : ℕ → ι :=
  fun n ↦ ((Ω (n / p)).1)[n % p]?.getD default

private lemma seqShift_iterate_blockConcatSeq {ι : Type*} [Inhabited ι] {p : ℕ} (hp : 1 ≤ p)
    {W : Finset (Word ι)} (τ : ℕ → W) :
    seqShift^[p] (blockConcatSeq p τ) = blockConcatSeq p (seqShift τ) :=
  funext fun n ↦ by
    rw [seqShift_iterate]; dsimp [blockConcatSeq]
    rw [Nat.add_div_right n (by omega), Nat.add_mod_right n p]

private lemma seqRestrict_blockConcatSeq {ι : Type*} [Inhabited ι] {p : ℕ} (hp : 1 ≤ p)
    {W : Finset (Word ι)} (hW_len : ∀ w ∈ W, w.length = p) (Ω : ℕ → W) (k : ℕ) :
    seqRestrict (blockConcatSeq p Ω) (k * p) = blockFlattenWord (seqRestrict Ω k) := by
  have hfirst_p : ∀ τ : ℕ → W, seqRestrict (blockConcatSeq p τ) p = (τ 0).1 := fun τ ↦ by
    have hlen : (seqRestrict (blockConcatSeq p τ) p).length = (τ 0).1.length := by
      rw [length_seqRestrict, hW_len _ (τ 0).2]
    refine List.ext_getElem hlen fun r hr1 hr2 ↦ ?_
    have haux : ∀ (m : ℕ) (σ : ℕ → ι) (j : ℕ) (hj : j < m),
        (seqRestrict σ m)[j]'(by rw [length_seqRestrict]; exact hj) = σ j := fun m ↦
      Nat.rec (fun _ _ hj ↦ (Nat.not_lt_zero _ hj).elim) (fun m ihm σ j hj ↦ by
        cases j with
        | zero => simp
        | succ j => simpa using ihm (seqShift σ) j (Nat.lt_of_succ_lt_succ hj)) m
    have hrp : r < p := by rw [length_seqRestrict] at hr1; exact hr1
    rw [haux p _ r hrp]; dsimp [blockConcatSeq]
    rw [Nat.div_eq_of_lt hrp, Nat.mod_eq_of_lt hrp, List.getElem?_eq_getElem hr2]; rfl
  have hsplit : ∀ (a b : ℕ) (σ : ℕ → ι),
      seqRestrict σ (a + b) = seqRestrict σ a ++ seqRestrict (seqShift^[a] σ) b := fun a ↦
    Nat.rec (fun _ _ ↦ by simp) (fun a iha b σ ↦ by
      rw [Nat.succ_add, seqRestrict_succ, seqRestrict_succ, List.cons_append,
        Function.iterate_succ_apply, iha b (seqShift σ)]) a
  induction k generalizing Ω with
  | zero => simp [blockFlattenWord]
  | succ k ih =>
      rw [Nat.succ_mul, Nat.add_comm (k * p) p, hsplit p (k * p), hfirst_p Ω,
        seqShift_iterate_blockConcatSeq hp Ω, ih (seqShift Ω), seqRestrict_succ, blockFlattenWord]

private lemma pifsCodingMap_blockConcatSeq {ι : Type*} [Inhabited ι] {φ : ι → ℝ → ℝ}
    (h : IsParabolicIFS φ (Icc 0 1)) {p : ℕ} (hp : 1 ≤ p) {W : Finset (Word ι)}
    (hW_len : ∀ w ∈ W, w.length = p)
    (hψ : IsParabolicIFS (fun w : W ↦ wordMap φ w.1) (Icc 0 1)) (Ω : ℕ → W) :
    pifsCodingMap φ (Icc 0 1) (blockConcatSeq p Ω) =
      pifsCodingMap (fun w : W ↦ wordMap φ w.1) (Icc 0 1) Ω := by
  have hin : pifsCodingMap φ (Icc 0 1) (blockConcatSeq p Ω) ∈
      ⋂ k : ℕ, ifsCell (fun w : W ↦ wordMap φ w.1) (Icc 0 1) (seqRestrict Ω k) :=
    mem_iInter.mpr fun k ↦ by
      rw [ifsCell_def, wordMap_blockSubsystem, ← ifsCell_def,
        ← seqRestrict_blockConcatSeq hp hW_len]
      exact pifsCodingMap_mem_ifsCell h _ (k * p)
  rwa [iInter_ifsCell_eq_singleton hψ Ω, mem_singleton_iff] at hin

private lemma isParabolicIFS_blockSubsystem {ι : Type*} {φ : ι → ℝ → ℝ}
    (h : IsParabolicIFS φ (Icc 0 1)) {p : ℕ} (hp : 1 ≤ p) {W : Finset (Word ι)}
    (hW_card : 2 ≤ W.card) (hW_len : ∀ w ∈ W, w.length = p)
    (hW_jc : ∀ w ∈ W, ∃ m : ℕ, 1 ≤ m ∧ JumpConcat φ m w)
    (hW_disj : ∀ w ∈ W, ∀ η ∈ W, w ≠ η →
      Disjoint (ifsCell φ (Icc 0 1) w) (ifsCell φ (Icc 0 1) η))
    {C : ℝ} (hC : 1 ≤ C)
    (hbd_jc : ∀ {k : ℕ} {w : Word ι}, 1 ≤ k → JumpConcat φ k w →
      ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |deriv (wordMap φ w) x| ≤ C * |deriv (wordMap φ w) y|)
    {r : ℝ} (hr1 : r < 1)
    (hW_deriv : ∀ w ∈ W, ∀ x ∈ Icc 0 1, |deriv (wordMap φ w) x| ≤ r) :
    IsParabolicIFS (fun w : W ↦ wordMap φ w.1) (Icc 0 1) ∧
      (∀ w : W, ¬ IsParabolicIndex (fun u : W ↦ wordMap φ u.1) (Icc 0 1) w) ∧
      pifsLimitSet (fun w : W ↦ wordMap φ w.1) (Icc 0 1) ⊆ pifsLimitSet φ (Icc 0 1) := by
  classical
  let ψ : W → ℝ → ℝ := fun w ↦ wordMap φ w.1
  have _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
  have hno_eq1 : ∀ w : W, ∀ x ∈ Icc 0 1, |deriv (ψ w) x| ≠ 1 := fun w x hx ↦
    ((hW_deriv w.1 w.2 x hx).trans_lt hr1).ne
  have hflat_jc : ∀ U : Word W, U ≠ [] → ∃ k : ℕ, 1 ≤ k ∧ JumpConcat φ k (blockFlattenWord U) :=
    fun U ↦ List.recOn U (fun hne ↦ (hne rfl).elim) fun w U ih _ ↦ by
      obtain ⟨mw, hmw1, hjcw⟩ := hW_jc w.1 w.2
      cases U with
      | nil => exact ⟨mw, hmw1, by simpa [blockFlattenWord]⟩
      | cons u U' =>
          obtain ⟨mU, _, hjcU⟩ := ih (List.cons_ne_nil u U')
          exact ⟨mw + mU, by omega, jumpConcat_append hjcw hjcU⟩
  have hpifs : IsParabolicIFS ψ (Icc 0 1) :=
    { toIsIntervalIFS :=
        { countable_index := inferInstance, nontrivial_index := inferInstance,
          exists_endpoints := ⟨0, 1, zero_lt_one, rfl⟩,
          mapsTo_X := fun w ↦ h.wordMap_mapsTo_X w.1,
          contDiffOn_X := fun w ↦ h.wordMap_contDiffOn_X w.1 }
      osc := satisfiesIntervalOSC_iff.mpr fun u v huv ↦
        (hW_disj u.1 u.2 v.1 v.2 (Subtype.coe_ne_coe.mpr huv)).mono
          ((image_mono interior_subset).trans (by rw [ifsCell_def]))
          ((image_mono interior_subset).trans (by rw [ifsCell_def]))
      deriv_le_one := fun w x hx ↦ (hW_deriv w.1 w.2 x hx).trans hr1.le
      parabolic_finite := (Set.finite_empty).subset fun p hp ↦ (hno_eq1 p.1 p.2 hp.1 hp.2.2).elim
      unique_fixed_of_deriv_eq_one := fun w x hx h1 ↦ (hno_eq1 w x hx h1).elim
      bounded_distortion := ⟨C, by linarith, fun Ω n hn _ x hx y hy ↦ by
        have hne : seqRestrict Ω n ≠ [] := fun hemp ↦
          (by omega : n ≠ 0) (by simpa [length_seqRestrict] using congr_arg List.length hemp)
        obtain ⟨k, hk1, hjc⟩ := hflat_jc (seqRestrict Ω n) hne
        rw [wordMap_blockSubsystem]; exact hbd_jc hk1 hjc x hx y hy⟩ }
  refine ⟨hpifs, fun w hw ↦ let ⟨x₀, hx₀, _, hd⟩ := isParabolicIndex_iff.mp hw; hno_eq1 w x₀ hx₀ hd,
    fun x hx ↦ ?_⟩
  let _ : Inhabited ι := ⟨h.nontrivial_index.to_nonempty.some⟩
  obtain ⟨Ω, rfl⟩ := mem_pifsLimitSet_iff.mp hx
  rw [← pifsCodingMap_blockConcatSeq h hp hW_len hpifs Ω]
  exact mem_pifsLimitSet_iff.mpr ⟨_, rfl⟩

private lemma le_dimH_of_weighted_block_bernoulli {ι : Type*} {φ : ι → ℝ → ℝ}
    (h : IsParabolicIFS φ (Icc 0 1)) (hne0 : ∀ i : ι, ∀ x ∈ Icc 0 1, deriv (φ i) x ≠ 0)
    {p : ℕ} (hp : 1 ≤ p) {W : Finset (Word ι)}
    [TopologicalSpace W] [DiscreteTopology W] [MeasurableSpace W] [BorelSpace W]
    (hW_card : 2 ≤ W.card) (hW_len : ∀ w ∈ W, w.length = p)
    (hW_jc : ∀ w ∈ W, ∃ m : ℕ, 1 ≤ m ∧ JumpConcat φ m w)
    (hW_disj : ∀ w ∈ W, ∀ η ∈ W, w ≠ η →
      Disjoint (ifsCell φ (Icc 0 1) w) (ifsCell φ (Icc 0 1) η))
    {C : ℝ} (hC : 1 ≤ C)
    (hbd_jc : ∀ {k : ℕ} {w : Word ι}, 1 ≤ k → JumpConcat φ k w →
      ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |deriv (wordMap φ w) x| ≤ C * |deriv (wordMap φ w) y|)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hW_deriv : ∀ w ∈ W, ∀ x ∈ Icc 0 1, |deriv (wordMap φ w) x| ≤ r)
    {s : ℝ} (hs0 : 0 < s)
    (hW_sum : C ^ s < ∑ w ∈ W, diam (ifsCell φ (Icc 0 1) w) ^ s) :
    ∃ μ : Measure (ℕ → W), IsProbabilityMeasure μ ∧
      MeasurePreserving seqShift μ μ ∧ Ergodic seqShift μ ∧
      ∀ A : Set ℝ,
        (Measure.map (pifsCodingMap (fun w : W ↦ wordMap φ w.1) (Icc 0 1)) μ) A ≠ 0 →
          ENNReal.ofReal s ≤ dimH A := by
  classical
  have hψ_all := isParabolicIFS_blockSubsystem h hp hW_card hW_len hW_jc hW_disj hC hbd_jc hr1
    hW_deriv
  let ψ : W → ℝ → ℝ := fun w ↦ wordMap φ w.1
  have hψ : IsParabolicIFS ψ (Icc 0 1) := hψ_all.1
  have hC_pos : 0 < C := by linarith
  let Z : ℝ := ∑ w : W, diam (ifsCell φ (Icc 0 1) w.1) ^ s
  have hZ_eq : Z = ∑ w ∈ W, diam (ifsCell φ (Icc 0 1) w) ^ s :=
    Finset.sum_coe_sort W fun w ↦ diam (ifsCell φ (Icc 0 1) w) ^ s
  have hZ_gt : C ^ s < Z := hZ_eq ▸ hW_sum
  have hZ_pos : 0 < Z := (Real.rpow_pos_of_pos hC_pos s).trans hZ_gt
  have hpmf_sum : ∑ w : W, ENNReal.ofReal (diam (ifsCell φ (Icc 0 1) w.1) ^ s / Z) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦
      div_nonneg (Real.rpow_nonneg diam_nonneg s) hZ_pos.le,
      ← Finset.sum_div, div_self hZ_pos.ne', ENNReal.ofReal_one]
  let q : PMF W := PMF.ofFintype (fun w : W ↦
    ENNReal.ofReal (diam (ifsCell φ (Icc 0 1) w.1) ^ s / Z)) hpmf_sum
  let μ : Measure (ℕ → W) := Measure.infinitePi fun _ : ℕ ↦ q.toMeasure
  have hprob_μ : IsProbabilityMeasure μ := inferInstance
  have hshift_eq : seqShift (Sigma := W) = TauCeti.Probability.shift W :=
    funext fun Ω ↦ funext fun n ↦ (TauCeti.Probability.shift_apply Ω n).symm
  have herg_μ : Ergodic seqShift μ := by
    rw [hshift_eq]; exact Measure.ergodic_shift_infinitePi_const q.toMeasure
  have hmp_μ : MeasurePreserving seqShift μ μ := herg_μ.toMeasurePreserving
  let aW : W → ℝ := fun w ↦ (wordMap_endpoints_and_open_image h.toIsIntervalIFS hne0 w.1).choose
  let bW : W → ℝ := fun w ↦
    (wordMap_endpoints_and_open_image h.toIsIntervalIFS hne0 w.1).choose_spec.choose
  have habW : ∀ w : W, aW w < bW w ∧ ifsCell φ (Icc 0 1) w.1 = Icc (aW w) (bW w) := fun w ↦
    ⟨(wordMap_endpoints_and_open_image h.toIsIntervalIFS hne0 w.1).choose_spec.choose_spec.1,
     (wordMap_endpoints_and_open_image h.toIsIntervalIFS hne0 w.1).choose_spec.choose_spec.2.1⟩
  have hsepW : ∀ u v : W, u ≠ v → bW u < aW v ∨ bW v < aW u := fun u v huv ↦ by
    have hd := hW_disj u.1 u.2 v.1 v.2 (Subtype.coe_ne_coe.mpr huv)
    rw [(habW u).2, (habW v).2] at hd
    by_contra hnot; push Not at hnot
    let x : ℝ := max (aW u) (aW v)
    have hxu : x ∈ Icc (aW u) (bW u) := ⟨le_max_left _ _, max_le (habW u).1.le hnot.1⟩
    have hxv : x ∈ Icc (aW v) (bW v) := ⟨le_max_right _ _, max_le hnot.2 (habW v).1.le⟩
    exact disjoint_left.mp hd hxu hxv
  let Pairs : Finset (W × W) := Finset.univ.filter fun uv ↦ uv.1 ≠ uv.2
  have hPairs_ne : Pairs.Nonempty := by
    have hcard : 2 ≤ Fintype.card W := by simpa using hW_card
    have _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv⟩ := exists_pair_ne W
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
  let gap : W × W → ℝ := fun uv ↦ max (aW uv.1 - bW uv.2) (aW uv.2 - bW uv.1)
  have hgap_pos : ∀ uv ∈ Pairs, 0 < gap uv := fun uv huv ↦ by
    rcases hsepW uv.1 uv.2 (Finset.mem_filter.mp huv).2 with h1 | h2
    · exact lt_max_of_lt_right (sub_pos.mpr h1)
    · exact lt_max_of_lt_left (sub_pos.mpr h2)
  let δ₀ : ℝ := min (Pairs.inf' hPairs_ne gap) (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min ((Finset.lt_inf'_iff hPairs_ne).mpr hgap_pos) (by norm_num)
  have hδ₀_sep : ∀ u v : W, u ≠ v →
      ∀ x ∈ ifsCell φ (Icc 0 1) u.1, ∀ y ∈ ifsCell φ (Icc 0 1) v.1, δ₀ ≤ |x - y| :=
    fun u v huv x hxu y hyv ↦ by
      rw [(habW u).2] at hxu; rw [(habW v).2] at hyv
      have hle : δ₀ ≤ gap (u, v) := (min_le_left _ _).trans
        (Finset.inf'_le gap (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩))
      dsimp [gap] at hle
      rcases hsepW u v huv with h1 | h2
      · rw [max_eq_right (by linarith [hxu.1, hxu.2, hyv.1, hyv.2])] at hle
        rw [abs_of_nonpos (by linarith [hxu.2, hyv.1])]; linarith [hxu.2, hyv.1]
      · rw [max_eq_left (by linarith [hxu.1, hxu.2, hyv.1, hyv.2])] at hle
        rw [abs_of_nonneg (by linarith [hxu.1, hyv.2])]; linarith [hxu.1, hyv.2]
  have hψ_hne0 : ∀ w : W, ∀ x ∈ Icc 0 1, deriv (ψ w) x ≠ 0 := fun w x hx ↦
    (wordMap_differentiableAt_and_ne_zero h.toIsIntervalIFS hne0 w.1 hx).2
  have hψ_bd : ∀ U : Word W, ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1,
      |deriv (wordMap ψ U) x| ≤ C * |deriv (wordMap ψ U) y| := fun U x hx y hy ↦ by
    cases U with
    | nil => simp [wordMap_nil]; linarith
    | cons w U =>
        have hflat : ∀ V : Word W, V ≠ [] → ∃ k : ℕ, 1 ≤ k ∧ JumpConcat φ k (blockFlattenWord V) :=
          fun V ↦ List.recOn V (fun hne ↦ (hne rfl).elim) fun v V ih _ ↦ by
            obtain ⟨mv, hmv1, hjcv⟩ := hW_jc v.1 v.2
            cases V with
            | nil => exact ⟨mv, hmv1, by simpa [blockFlattenWord]⟩
            | cons v' V' =>
                obtain ⟨mV, _, hjcV⟩ := ih (List.cons_ne_nil v' V')
                exact ⟨mv + mV, by omega, jumpConcat_append hjcv hjcV⟩
        obtain ⟨k, hk1, hjc⟩ := hflat (w :: U) (List.cons_ne_nil w U)
        rw [wordMap_blockSubsystem]; exact hbd_jc hk1 hjc x hx y hy
  have hcyl_le : ∀ (Ω₀ : ℕ → W) (n : ℕ),
      μ (Set.pi (Finset.range n) fun k ↦ ({Ω₀ k} : Set W)) ≤
        ENNReal.ofReal (diam (ifsCell ψ (Icc 0 1) (seqRestrict Ω₀ n)) ^ s) := by
    intro Ω₀ n
    have hpi : μ (Set.pi (Finset.range n) fun k ↦ ({Ω₀ k} : Set W)) =
        ∏ k ∈ Finset.range n, ENNReal.ofReal (diam (ifsCell φ (Icc 0 1) (Ω₀ k).1) ^ s / Z) := by
      rw [Measure.infinitePi_pi _ fun k _ ↦ MeasurableSet.singleton (Ω₀ k)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]; simp [q]
    have hprod_real : ∀ m : ℕ, ∀ τ : ℕ → W,
        (∏ k ∈ Finset.range m, (diam (ifsCell φ (Icc 0 1) (τ k).1) ^ s / Z)) ≤
          diam (ifsCell ψ (Icc 0 1) (seqRestrict τ m)) ^ s := fun m ↦ by
      induction m with
      | zero =>
          intro τ
          rw [Finset.prod_range_zero, seqRestrict_zero, ifsCell_nil, Real.diam_Icc zero_le_one]
          simp
      | succ m ih =>
          intro τ
          have hstep_diam : C⁻¹ * diam (ifsCell φ (Icc 0 1) (τ 0).1) *
              diam (ifsCell ψ (Icc 0 1) (seqRestrict (seqShift τ) m)) ≤
                diam (ifsCell ψ (Icc 0 1) (seqRestrict τ (m + 1))) := by
            let U := seqRestrict (seqShift τ) m
            obtain ⟨aU, bU, habU, hcellU, _⟩ :=
              wordMap_endpoints_and_open_image hψ.toIsIntervalIFS hψ_hne0 U
            have hcell_sub : Icc aU bU ⊆ Icc 0 1 :=
              hcellU ▸ (hψ.wordMap_mapsTo_X U).image_subset
            have hdiamU : diam (ifsCell ψ (Icc 0 1) U) = bU - aU := by
              rw [hcellU, Real.diam_Icc habU.le]
            obtain ⟨mw, hmw1, hjcw⟩ := hW_jc (τ 0).1 (τ 0).2
            have hb_w : ∀ z ∈ Icc 0 1,
                C⁻¹ * diam (ifsCell φ (Icc 0 1) (τ 0).1) ≤ |deriv (ψ (τ 0)) z| := fun z hz ↦
              (inv_mul_le_iff₀ hC_pos).mpr
                ((diam_ifsCell_bounds_of_distortion h.toIsIntervalIFS hne0 hC (τ 0).1
                  (hbd_jc hmw1 hjcw)).2 z hz).2
            obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope (ψ (τ 0)) habU
              ((hψ.continuousOn_X (τ 0)).mono hcell_sub) fun z hz ↦
                (hψ.differentiableAt_X (τ 0)
                  (hcell_sub (Ioo_subset_Icc_self hz))).differentiableWithinAt
            have hξI : ξ ∈ Icc 0 1 := hcell_sub (Ioo_subset_Icc_self hξ)
            have hdiff_ge : C⁻¹ * diam (ifsCell φ (Icc 0 1) (τ 0).1) * (bU - aU) ≤
                |ψ (τ 0) bU - ψ (τ 0) aU| := by
              have hpos_ba : 0 < bU - aU := sub_pos.mpr habU
              have h1 := mul_le_mul_of_nonneg_right (hb_w ξ hξI) hpos_ba.le
              have h2 : |deriv (ψ (τ 0)) ξ| * (bU - aU) = |ψ (τ 0) bU - ψ (τ 0) aU| := by
                rw [hξ_eq, abs_div, abs_of_pos hpos_ba, div_mul_cancel₀ _ hpos_ba.ne']
              linarith
            have hmem_a : ψ (τ 0) aU ∈ ifsCell ψ (Icc 0 1) (seqRestrict τ (m + 1)) := by
              rw [seqRestrict_succ, ifsCell_cons]
              exact mem_image_of_mem _ (hcellU ▸ ⟨le_rfl, habU.le⟩)
            have hmem_b : ψ (τ 0) bU ∈ ifsCell ψ (Icc 0 1) (seqRestrict τ (m + 1)) := by
              rw [seqRestrict_succ, ifsCell_cons]
              exact mem_image_of_mem _ (hcellU ▸ ⟨habU.le, le_rfl⟩)
            rw [hdiamU]
            exact hdiff_ge.trans (by
              rw [← Real.dist_eq]
              exact dist_le_diam_of_mem (hψ.isCompact_ifsCell _).isBounded hmem_b hmem_a)
          rw [Finset.prod_range_succ']
          have hih := ih (seqShift τ)
          have hd0_nn : 0 ≤ diam (ifsCell φ (Icc 0 1) (τ 0).1) := diam_nonneg
          have hdm_nn : 0 ≤ diam (ifsCell ψ (Icc 0 1) (seqRestrict (seqShift τ) m)) := diam_nonneg
          have hcZ : diam (ifsCell φ (Icc 0 1) (τ 0).1) ^ s / Z ≤
              (C⁻¹ * diam (ifsCell φ (Icc 0 1) (τ 0).1)) ^ s := by
            rw [Real.mul_rpow (inv_nonneg.mpr hC_pos.le) hd0_nn, Real.inv_rpow hC_pos.le,
              div_eq_mul_inv, mul_comm _ (Z⁻¹)]
            exact mul_le_mul_of_nonneg_right
              ((inv_le_inv₀ hZ_pos (Real.rpow_pos_of_pos hC_pos s)).mpr hZ_gt.le)
              (Real.rpow_nonneg hd0_nn s)
          calc (∏ k ∈ Finset.range m, (diam (ifsCell φ (Icc 0 1) (τ (k + 1)).1) ^ s / Z)) *
                (diam (ifsCell φ (Icc 0 1) (τ 0).1) ^ s / Z)
              ≤ diam (ifsCell ψ (Icc 0 1) (seqRestrict (seqShift τ) m)) ^ s *
                  (C⁻¹ * diam (ifsCell φ (Icc 0 1) (τ 0).1)) ^ s :=
                mul_le_mul hih hcZ (by positivity) (Real.rpow_nonneg hdm_nn s)
            _ = (C⁻¹ * diam (ifsCell φ (Icc 0 1) (τ 0).1) *
                  diam (ifsCell ψ (Icc 0 1) (seqRestrict (seqShift τ) m))) ^ s := by
                rw [mul_comm, ← Real.mul_rpow (by positivity) hdm_nn]
            _ ≤ diam (ifsCell ψ (Icc 0 1) (seqRestrict τ (m + 1))) ^ s :=
                Real.rpow_le_rpow (by positivity) hstep_diam hs0.le
    rw [hpi]; clear hpi
    have hprod_ofReal : ∀ m : ℕ, (∏ k ∈ Finset.range m,
        ENNReal.ofReal (diam (ifsCell φ (Icc 0 1) (Ω₀ k).1) ^ s / Z)) =
          ENNReal.ofReal (∏ k ∈ Finset.range m,
            (diam (ifsCell φ (Icc 0 1) (Ω₀ k).1) ^ s / Z)) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ihm =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ, ihm,
            ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦
              div_nonneg (Real.rpow_nonneg diam_nonneg s) hZ_pos.le)]
    rw [hprod_ofReal n]
    exact ENNReal.ofReal_le_ofReal (hprod_real n Ω₀)
  have hsep_seq : ∀ (Ω₁ Ω₂ : ℕ → W) (n : ℕ),
      (∀ k < n, Ω₁ k = Ω₂ k) → Ω₁ n ≠ Ω₂ n →
        C⁻¹ * δ₀ * diam (ifsCell ψ (Icc 0 1) (seqRestrict Ω₁ n)) ≤
          dist (pifsCodingMap ψ (Icc 0 1) Ω₁) (pifsCodingMap ψ (Icc 0 1) Ω₂) := by
    intro Ω₁ Ω₂ n hpref hne_n
    let U : Word W := seqRestrict Ω₁ n
    have hpref_eq : seqRestrict Ω₁ n = seqRestrict Ω₂ n := by
      have haux : ∀ m (f g : ℕ → W), (∀ k < m, f k = g k) → seqRestrict f m = seqRestrict g m :=
        fun m ↦ Nat.rec (fun _ _ _ ↦ rfl) (fun m ih f g hfg ↦ by
          rw [seqRestrict_succ, seqRestrict_succ, hfg 0 m.zero_lt_succ]
          exact congr_arg _ (ih _ _ fun k hk ↦ hfg (k + 1) (Nat.succ_lt_succ hk))) m
      exact haux n Ω₁ Ω₂ hpref
    let x₁ := ψ (Ω₁ n) (pifsCodingMap ψ (Icc 0 1) (seqShift^[n + 1] Ω₁))
    let x₂ := ψ (Ω₂ n) (pifsCodingMap ψ (Icc 0 1) (seqShift^[n + 1] Ω₂))
    have hx₁_cell : x₁ ∈ ifsCell φ (Icc 0 1) (Ω₁ n).1 := by
      rw [ifsCell_def]; exact mem_image_of_mem _ (pifsCodingMap_mem_X hψ _)
    have hx₂_cell : x₂ ∈ ifsCell φ (Icc 0 1) (Ω₂ n).1 := by
      rw [ifsCell_def]; exact mem_image_of_mem _ (pifsCodingMap_mem_X hψ _)
    have hπ₁ : pifsCodingMap ψ (Icc 0 1) Ω₁ = wordMap ψ U x₁ := by
      have := pifsCodingMap_seqAppendWord hψ (seqRestrict Ω₁ (n + 1)) (seqShift^[n + 1] Ω₁)
      rw [seqAppendWord_seqRestrict_seqShift, seqRestrict_succ_append, wordMap_append,
        Function.comp_apply, wordMap_singleton] at this
      exact this
    have hπ₂ : pifsCodingMap ψ (Icc 0 1) Ω₂ = wordMap ψ U x₂ := by
      have := pifsCodingMap_seqAppendWord hψ (seqRestrict Ω₂ (n + 1)) (seqShift^[n + 1] Ω₂)
      rw [seqAppendWord_seqRestrict_seqShift, seqRestrict_succ_append, ← hpref_eq, wordMap_append,
        Function.comp_apply, wordMap_singleton] at this
      exact this
    have hx_sep : δ₀ ≤ |x₁ - x₂| := hδ₀_sep (Ω₁ n) (Ω₂ n) hne_n x₁ hx₁_cell x₂ hx₂_cell
    have hx₁I : x₁ ∈ Icc 0 1 := (hψ.mapsTo_X _) (pifsCodingMap_mem_X hψ _)
    have hx₂I : x₂ ∈ Icc 0 1 := (hψ.mapsTo_X _) (pifsCodingMap_mem_X hψ _)
    have hx_ne : x₁ ≠ x₂ := fun heq ↦ by rw [heq, sub_self, abs_zero] at hx_sep; linarith
    have hdU_ge : ∀ z ∈ Icc 0 1, C⁻¹ * diam (ifsCell ψ (Icc 0 1) U) ≤ |deriv (wordMap ψ U) z| :=
      fun z hz ↦ (inv_mul_le_iff₀ hC_pos).mpr
        ((diam_ifsCell_bounds_of_distortion hψ.toIsIntervalIFS hψ_hne0 hC U (hψ_bd U)).2 z hz).2
    have hval_ge : C⁻¹ * diam (ifsCell ψ (Icc 0 1) U) * |x₁ - x₂| ≤
        |wordMap ψ U x₁ - wordMap ψ U x₂| := by
      have hord : ∀ {p q : ℝ}, p ∈ Icc 0 1 → q ∈ Icc 0 1 → p < q →
          C⁻¹ * diam (ifsCell ψ (Icc 0 1) U) * (q - p) ≤ |wordMap ψ U q - wordMap ψ U p| :=
        fun {p q} hpI hqI hpq ↦ by
          obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope (wordMap ψ U) hpq
            ((hψ.wordMap_continuousOn_X U).mono (Icc_subset_Icc hpI.1 hqI.2)) fun z hz ↦
              (wordMap_differentiableAt_and_ne_zero hψ.toIsIntervalIFS hψ_hne0 U
                ⟨hpI.1.trans hz.1.le, hz.2.le.trans hqI.2⟩).1.differentiableWithinAt
          have hpos : 0 < q - p := sub_pos.mpr hpq
          have h1 := mul_le_mul_of_nonneg_right
            (hdU_ge ξ ⟨hpI.1.trans hξ.1.le, hξ.2.le.trans hqI.2⟩) hpos.le
          have h2 : |deriv (wordMap ψ U) ξ| * (q - p) = |wordMap ψ U q - wordMap ψ U p| := by
            rw [hξ_eq, abs_div, abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne']
          linarith
      rcases lt_or_gt_of_ne hx_ne with hlt | hlt
      · rw [abs_sub_comm x₁ x₂, abs_of_pos (sub_pos.mpr hlt), abs_sub_comm (wordMap ψ U x₁)]
        exact hord hx₁I hx₂I hlt
      · rw [abs_of_pos (sub_pos.mpr hlt)]; exact hord hx₂I hx₁I hlt
    rw [hπ₁, hπ₂, Real.dist_eq]
    calc C⁻¹ * δ₀ * diam (ifsCell ψ (Icc 0 1) U)
        = C⁻¹ * diam (ifsCell ψ (Icc 0 1) U) * δ₀ := by ring
      _ ≤ C⁻¹ * diam (ifsCell ψ (Icc 0 1) U) * |x₁ - x₂| :=
          mul_le_mul_of_nonneg_left hx_sep (by positivity)
      _ ≤ |wordMap ψ U x₁ - wordMap ψ U x₂| := hval_ge
  let M_const : ℝ := (C * δ₀⁻¹) ^ s + 1
  have hM_pos : 0 < M_const := by positivity
  let M_nn : ℝ≥0 := Real.toNNReal M_const
  have hM_nn_ne : M_nn ≠ 0 := fun h0 ↦ by have := Real.toNNReal_eq_zero.mp h0; linarith
  let ε₀ : ℝ := C⁻¹ * δ₀ / 2
  have hε₀_pos : 0 < ε₀ := by positivity
  refine ⟨μ, hprob_μ, hmp_μ, herg_μ, fun A hμA ↦ ?_⟩
  refine le_dimH_of_forall_ediam_le hs0.le (Measure.map (pifsCodingMap ψ (Icc 0 1)) μ) hμA
    hM_nn_ne (ENNReal.ofReal_pos.mpr hε₀_pos) fun U hU_diam ↦ ?_
  let V : Set ℝ := closure U
  have hle_V : (Measure.map (pifsCodingMap ψ (Icc 0 1)) μ) U ≤
      μ (pifsCodingMap ψ (Icc 0 1) ⁻¹' V) := by
    rw [← Measure.map_apply (continuous_pifsCodingMap hψ).measurable isClosed_closure.measurableSet]
    exact measure_mono subset_closure
  rcases eq_empty_or_nonempty (pifsCodingMap ψ (Icc 0 1) ⁻¹' V) with hemp | ⟨Ω₀, hΩ₀⟩
  · rw [hemp, measure_empty] at hle_V; exact hle_V.trans zero_le
  · rcases eq_zero_or_pos (ediam U) with hd0 | hd_pos
    · have hVd0 : ediam V = 0 := by rw [ediam_closure, hd0]
      have hsub_all : ∀ n : ℕ, pifsCodingMap ψ (Icc 0 1) ⁻¹' V ⊆
          Set.pi (Finset.range n) fun k ↦ ({Ω₀ k} : Set W) := fun n Ω hΩ k hk ↦ by
        rw [Finset.mem_coe, Finset.mem_range] at hk; by_contra hne_k
        have hex : ∃ j : ℕ, Ω₀ j ≠ Ω j := ⟨k, Ne.symm hne_k⟩
        let m := Nat.find hex
        have hdist_ge := hsep_seq Ω₀ Ω m
          (fun j hj ↦ by by_contra h1; exact Nat.find_min hex hj h1) (Nat.find_spec hex)
        have hdiam_pos_m : 0 < diam (ifsCell ψ (Icc 0 1) (seqRestrict Ω₀ m)) :=
          (diam_ifsCell_bounds_of_distortion hψ.toIsIntervalIFS hψ_hne0 hC _ (hψ_bd _)).1
        have hpos_dist : 0 < dist (pifsCodingMap ψ (Icc 0 1) Ω₀) (pifsCodingMap ψ (Icc 0 1) Ω) :=
          (mul_pos (mul_pos (inv_pos.mpr hC_pos) hδ₀_pos) hdiam_pos_m).trans_le hdist_ge
        have hed : edist (pifsCodingMap ψ (Icc 0 1) Ω₀) (pifsCodingMap ψ (Icc 0 1) Ω) ≤ ediam V :=
          edist_le_ediam_of_mem hΩ₀ hΩ
        rw [hVd0, nonpos_iff_eq_zero, edist_eq_zero, ← dist_eq_zero] at hed; linarith
      have hle_n : ∀ n : ℕ, (Measure.map (pifsCodingMap ψ (Icc 0 1)) μ) U ≤
          ENNReal.ofReal ((r ^ s) ^ n) := fun n ↦ by
        have hd_rn : diam (ifsCell ψ (Icc 0 1) (seqRestrict Ω₀ n)) ≤ r ^ n := by
          have hr_pow : ∀ (V' : Word W) (z : ℝ), z ∈ Icc 0 1 →
              |deriv (wordMap ψ V') z| ≤ r ^ V'.length := fun V' ↦
            List.recOn V' (fun _ _ ↦ by simp [wordMap_nil]) fun w V' ih z hz ↦ by
              rw [wordMap_cons, List.length_cons, pow_succ',
                deriv_comp z (hψ.differentiableAt_X w (hψ.wordMap_mapsTo_X V' hz))
                  (wordMap_differentiableAt_and_ne_zero hψ.toIsIntervalIFS hψ_hne0 V' hz).1,
                abs_mul]
              exact mul_le_mul (hW_deriv w.1 w.2 _ (hψ.wordMap_mapsTo_X V' hz))
                (ih z hz) (abs_nonneg _) hr0.le
          refine diam_le_of_forall_dist_le (pow_nonneg hr0.le n) fun x hx y hy ↦ ?_
          rcases (ifsCell_def ψ (Icc 0 1) _ ▸ hx) with ⟨a, ha, rfl⟩
          rcases (ifsCell_def ψ (Icc 0 1) _ ▸ hy) with ⟨b, hb, rfl⟩
          rw [Real.dist_eq]
          exact (abs_sub_image_le_of_abs_deriv_le (convex_Icc 0 1)
            (fun z hz ↦ (wordMap_differentiableAt_and_ne_zero hψ.toIsIntervalIFS hψ_hne0 _ hz).1)
            (fun z hz ↦ by
              have h1 := hr_pow (seqRestrict Ω₀ n) z hz; rwa [length_seqRestrict] at h1)
            ha hb).trans (mul_le_of_le_one_right (pow_nonneg hr0.le n)
              (abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩))
        have hrw : (r ^ n) ^ s = (r ^ s) ^ n := by
          rw [← Real.rpow_natCast r n, ← Real.rpow_mul hr0.le, mul_comm,
            Real.rpow_mul hr0.le, Real.rpow_natCast]
        exact hle_V.trans ((measure_mono (hsub_all n)).trans ((hcyl_le Ω₀ n).trans
          (ENNReal.ofReal_le_ofReal (hrw ▸ Real.rpow_le_rpow diam_nonneg hd_rn hs0.le))))
      have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((r ^ s) ^ n)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
          (Real.rpow_nonneg hr0.le s) (Real.rpow_lt_one hr0.le hr1 hs0))
      rw [nonpos_iff_eq_zero.mp (ge_of_tendsto htend (Filter.Eventually.of_forall hle_n))]
      exact zero_le
    · have hne_top : ediam U ≠ ⊤ := (hU_diam.trans_lt ENNReal.ofReal_lt_top).ne
      let u : ℝ := (ediam U).toReal
      have hu_pos : 0 < u := ENNReal.toReal_pos hd_pos.ne' hne_top
      have hu_le : u ≤ ε₀ := ENNReal.toReal_le_of_le_ofReal hε₀_pos.le hU_diam
      have htend_d : Tendsto (fun n : ℕ ↦ C⁻¹ * δ₀ *
          diam (ifsCell ψ (Icc 0 1) (seqRestrict Ω₀ n))) atTop (𝓝 0) := by
        simpa using (tendsto_diam_ifsCell_zero hψ Ω₀).const_mul (C⁻¹ * δ₀)
      have hex_n : ∃ k : ℕ, C⁻¹ * δ₀ * diam (ifsCell ψ (Icc 0 1) (seqRestrict Ω₀ k)) ≤ u :=
        ((htend_d.eventually (gt_mem_nhds hu_pos)).mp
          (Filter.Eventually.of_forall fun _ hlt ↦ hlt.le)).exists
      let k₀ : ℕ := Nat.find hex_n
      have hk₀_le : C⁻¹ * δ₀ * diam (ifsCell ψ (Icc 0 1) (seqRestrict Ω₀ k₀)) ≤ u :=
        Nat.find_spec hex_n
      have hk₀_pos : 1 ≤ k₀ := Nat.pos_of_ne_zero fun h0 ↦ by
        have hspec := hk₀_le
        rw [h0, seqRestrict_zero, ifsCell_nil, Real.diam_Icc zero_le_one] at hspec
        dsimp [ε₀] at hu_le; have : 0 < C⁻¹ * δ₀ := mul_pos (inv_pos.mpr hC_pos) hδ₀_pos; linarith
      let n : ℕ := k₀ - 1
      have hnk₀ : n + 1 = k₀ := Nat.sub_add_cancel hk₀_pos
      have hn_gt : u < C⁻¹ * δ₀ * diam (ifsCell ψ (Icc 0 1) (seqRestrict Ω₀ n)) := by
        by_contra hle; push Not at hle; exact Nat.find_min hex_n (by omega : n < k₀) hle
      have hsub_k₀ : pifsCodingMap ψ (Icc 0 1) ⁻¹' V ⊆
          Set.pi (Finset.range (n + 1)) fun j ↦ ({Ω₀ j} : Set W) := fun Ω hΩ j hj ↦ by
        rw [Finset.mem_coe, Finset.mem_range] at hj; by_contra hne_j
        have hex_d : ∃ i : ℕ, Ω₀ i ≠ Ω i := ⟨j, Ne.symm hne_j⟩
        let m := Nat.find hex_d
        have hm_lt : m ≤ n := by
          have : m < n + 1 := (Nat.find_min' hex_d (Ne.symm hne_j)).trans_lt hj; omega
        have hd_mono : diam (ifsCell ψ (Icc 0 1) (seqRestrict Ω₀ n)) ≤
            diam (ifsCell ψ (Icc 0 1) (seqRestrict Ω₀ m)) :=
          diam_mono (ifsCell_seqRestrict_antitone (fun w ↦ (hψ.mapsTo_X w).image_subset) Ω₀ hm_lt)
            (hψ.isCompact_ifsCell _).isBounded
        have hdist_ge := hsep_seq Ω₀ Ω m
          (fun i hi ↦ by by_contra h1; exact Nat.find_min hex_d hi h1) (Nat.find_spec hex_d)
        have hdist_le_u :
            dist (pifsCodingMap ψ (Icc 0 1) Ω₀) (pifsCodingMap ψ (Icc 0 1) Ω) ≤ u := by
          have hed : edist (pifsCodingMap ψ (Icc 0 1) Ω₀) (pifsCodingMap ψ (Icc 0 1) Ω) ≤ ediam U :=
            ediam_closure (s := U) ▸ edist_le_ediam_of_mem hΩ₀ hΩ
          rw [edist_dist] at hed; exact (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hed
        have h1 := mul_le_mul_of_nonneg_left hd_mono (by positivity : 0 ≤ C⁻¹ * δ₀)
        linarith
      have hdiam_le_u : diam (ifsCell ψ (Icc 0 1) (seqRestrict Ω₀ (n + 1))) ≤ (C * δ₀⁻¹) * u := by
        have hstep := hnk₀ ▸ hk₀_le
        have hinv : (C⁻¹ * δ₀)⁻¹ = C * δ₀⁻¹ := by rw [mul_inv_rev, inv_inv, mul_comm]
        rw [← hinv, mul_comm]
        exact (le_mul_inv_iff₀ (mul_pos (inv_pos.mpr hC_pos) hδ₀_pos)).mpr (by linarith)
      have hrpow_le : diam (ifsCell ψ (Icc 0 1) (seqRestrict Ω₀ (n + 1))) ^ s ≤ M_const * u ^ s :=
        calc diam (ifsCell ψ (Icc 0 1) (seqRestrict Ω₀ (n + 1))) ^ s
            ≤ ((C * δ₀⁻¹) * u) ^ s := Real.rpow_le_rpow diam_nonneg hdiam_le_u hs0.le
          _ = (C * δ₀⁻¹) ^ s * u ^ s := Real.mul_rpow (by positivity) hu_pos.le
          _ ≤ M_const * u ^ s :=
              mul_le_mul_of_nonneg_right (by dsimp [M_const]; linarith) (by positivity)
      have hcoe_M : (M_nn : ℝ≥0∞) = ENNReal.ofReal M_const := by
        rw [ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ hM_pos.le]
      calc (Measure.map (pifsCodingMap ψ (Icc 0 1)) μ) U
          ≤ μ (Set.pi (Finset.range (n + 1)) fun j ↦ ({Ω₀ j} : Set W)) :=
            hle_V.trans (measure_mono hsub_k₀)
        _ ≤ ENNReal.ofReal (diam (ifsCell ψ (Icc 0 1) (seqRestrict Ω₀ (n + 1))) ^ s) :=
            hcyl_le Ω₀ (n + 1)
        _ ≤ ENNReal.ofReal (M_const * u ^ s) := ENNReal.ofReal_le_ofReal hrpow_le
        _ = (M_nn : ℝ≥0∞) * ediam U ^ s := by
            rw [ENNReal.ofReal_mul hM_pos.le, hcoe_M, ← ENNReal.ofReal_rpow_of_pos hu_pos,
              ENNReal.ofReal_toReal hne_top]

end BlockExtraction

section SaturationTheorems

private lemma measurable_blockConcatSeq {ι : Type*} [MeasurableSpace ι] [Inhabited ι]
    (p : ℕ) {W : Finset (Word ι)} [MeasurableSpace W] [MeasurableSingletonClass W] :
    Measurable (blockConcatSeq p (W := W)) :=
  measurable_pi_iff.mpr fun n ↦
    (measurable_of_countable (fun w : W ↦ (w.1)[n % p]?.getD default)).comp
      (measurable_pi_apply (n / p))

private lemma measure_map_finset_sum {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (S : Finset ℕ) (m : ℕ → Measure α) :
    Measure.map f (∑ r ∈ S, m r) = ∑ r ∈ S, Measure.map f (m r) :=
  Finset.induction_on S (by simp) fun a S ha ih ↦ by
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add _ _ hf, ih]

private lemma finset_sum_measure_apply {α : Type*} [MeasurableSpace α]
    (S : Finset ℕ) (m : ℕ → Measure α) (A : Set α) :
    (∑ r ∈ S, m r) A = ∑ r ∈ S, m r A :=
  Finset.induction_on S (by simp) fun a S ha ih ↦ by
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma cesaro_block_measure {ι : Type*} [MeasurableSpace ι] [Inhabited ι]
    {p : ℕ} (hp : 1 ≤ p) {W : Finset (Word ι)}
    [MeasurableSpace W] [MeasurableSingletonClass W]
    {μ : Measure (ℕ → W)} (hprob_μ : IsProbabilityMeasure μ)
    (hmp_μ : MeasurePreserving seqShift μ μ) (herg_μ : Ergodic seqShift μ) :
    let μ₀ : Measure (ℕ → ι) := Measure.map (blockConcatSeq p) μ
    let ν : Measure (ℕ → ι) := (p : ℝ≥0∞)⁻¹ • ∑ r ∈ Finset.range p, Measure.map (seqShift^[r]) μ₀
    IsProbabilityMeasure ν ∧ MeasurePreserving seqShift ν ν ∧ Ergodic seqShift ν ∧
      ∀ (π : (ℕ → ι) → ℝ), Measurable π → ∀ A : Set ℝ,
        (Measure.map π ν) A = 1 → (Measure.map π μ₀) A ≠ 0 := by
  intro μ₀ ν
  have hm_concat : Measurable (blockConcatSeq p (W := W)) := measurable_blockConcatSeq p
  have hm_shift : Measurable (seqShift (Sigma := ι)) :=
    measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1)
  have hm_shift_W : Measurable (seqShift (Sigma := W)) :=
    measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1)
  have hprob_μ₀ : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.map_apply hm_concat MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hprob_r : ∀ r : ℕ, IsProbabilityMeasure (Measure.map (seqShift^[r]) μ₀) := fun r ↦
    ⟨by rw [Measure.map_apply (hm_shift.iterate r) MeasurableSet.univ, preimage_univ,
      @measure_univ _ _ _ hprob_μ₀]⟩
  have hp_ne0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp_ne_top : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  have hprob_ν : IsProbabilityMeasure ν := ⟨by
    rw [smul_apply, smul_eq_mul, finset_sum_measure_apply]
    have hsum : (∑ r ∈ Finset.range p, (Measure.map (seqShift^[r]) μ₀) univ) = p :=
      (Finset.sum_congr rfl fun r _ ↦ @measure_univ _ _ _ (hprob_r r)).trans (by simp)
    rw [hsum, ENNReal.inv_mul_cancel hp_ne0 hp_ne_top]⟩
  have hiter_p : Measure.map (seqShift^[p]) μ₀ = μ₀ := by
    dsimp [μ₀]; rw [Measure.map_map (hm_shift.iterate p) hm_concat]
    have hcomm : (seqShift (Sigma := ι))^[p] ∘ blockConcatSeq p (W := W) =
        blockConcatSeq p ∘ seqShift := funext fun Ω ↦ seqShift_iterate_blockConcatSeq hp Ω
    rw [hcomm, ← Measure.map_map hm_concat hm_shift_W, hmp_μ.map_eq]
  have hmp_ν : MeasurePreserving seqShift ν ν := ⟨hm_shift, by
    dsimp [ν]; rw [Measure.map_smul _ hm_shift.aemeasurable, measure_map_finset_sum hm_shift]
    congr 1
    rw [Finset.sum_congr rfl fun r _ ↦ by
      rw [Measure.map_map hm_shift (hm_shift.iterate r), ← Function.iterate_succ']]
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Function.iterate_zero, Measure.map_id,
      hiter_p, add_comm]⟩
  have herg_ν : Ergodic seqShift ν := Ergodic.of_preimage_eq hmp_ν fun B hB hinv ↦ by
    have hinv_r : ∀ r : ℕ, (seqShift^[r]) ⁻¹' B = B :=
      Nat.rec rfl fun r ih ↦ by rw [Function.iterate_succ', Set.preimage_comp, hinv, ih]
    have hνB : ν B = μ (blockConcatSeq p ⁻¹' B) := by
      dsimp [ν]; rw [smul_apply, smul_eq_mul, finset_sum_measure_apply,
        Finset.sum_congr rfl fun r _ ↦ by
          rw [Measure.map_apply (hm_shift.iterate r) hB, hinv_r r, Measure.map_apply hm_concat hB],
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel hp_ne0 hp_ne_top, one_mul]
    have hinv_W : seqShift ⁻¹' (blockConcatSeq p (W := W) ⁻¹' B) = blockConcatSeq p ⁻¹' B := by
      ext Ω; change blockConcatSeq p (seqShift Ω) ∈ B ↔ blockConcatSeq p Ω ∈ B
      rw [← seqShift_iterate_blockConcatSeq hp Ω]
      change Ω ∈ blockConcatSeq p ⁻¹' ((seqShift^[p]) ⁻¹' B) ↔ blockConcatSeq p Ω ∈ B
      rw [hinv_r p]; rfl
    rcases herg_μ.prob_eq_zero_or_one (hB.preimage hm_concat).nullMeasurableSet
      (ae_eq_set.mpr ⟨by rw [hinv_W, Set.sdiff_self, measure_empty],
        by rw [hinv_W, Set.sdiff_self, measure_empty]⟩) with h0 | h1
    · exact eventuallyEmptyOrUniv_iff'.mpr (Or.inl (ae_eq_empty.mpr (hνB.trans h0)))
    · refine eventuallyEmptyOrUniv_iff'.mpr (Or.inr ?_)
      have _ : IsProbabilityMeasure ν := hprob_ν
      rw [ae_eq_univ]; exact (prob_compl_eq_zero_iff hB).mpr (hνB.trans h1)
  refine ⟨hprob_ν, hmp_ν, herg_ν, fun π hπ A hA1 h0 ↦ ?_⟩
  have hmap_ν : Measure.map π ν =
      (p : ℝ≥0∞)⁻¹ • ∑ r ∈ Finset.range p, Measure.map π (Measure.map (seqShift^[r]) μ₀) := by
    dsimp [ν]; rw [Measure.map_smul _ hπ.aemeasurable, measure_map_finset_sum hπ]
  rw [hmap_ν, smul_apply, smul_eq_mul, finset_sum_measure_apply] at hA1
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
  rw [Finset.sum_range_succ', Function.iterate_zero, Measure.map_id, h0, add_zero] at hA1
  have hsum_le : (∑ r ∈ Finset.range k,
      (Measure.map π (Measure.map (seqShift^[r + 1]) μ₀)) A) ≤ k :=
    (Finset.sum_le_sum fun r _ ↦ by
      have hpr : IsProbabilityMeasure (Measure.map π (Measure.map (seqShift^[r + 1]) μ₀)) :=
        ⟨by rw [Measure.map_apply hπ MeasurableSet.univ, preimage_univ,
          @measure_univ _ _ _ (hprob_r (r + 1))]⟩
      exact (measure_mono (subset_univ A)).trans_eq (@measure_univ _ _ _ hpr)).trans_eq (by simp)
  have hmul_eq : (∑ r ∈ Finset.range k,
      (Measure.map π (Measure.map (seqShift^[r + 1]) μ₀)) A) = ((k + 1 : ℕ) : ℝ≥0∞) := by
    have h1 := congr_arg (((k + 1 : ℕ) : ℝ≥0∞) * ·) hA1; dsimp at h1
    rwa [← mul_assoc, ENNReal.mul_inv_cancel hp_ne0 hp_ne_top, one_mul, mul_one] at h1
  rw [hmul_eq] at hsum_le
  have hk_le : k + 1 ≤ k := by exact_mod_cast hsum_le
  omega

private lemma pifsLyapunov_lt_top_of_finite {ι : Type*} [MeasurableSpace ι] [Finite ι]
    {φ : ι → ℝ → ℝ} (h : IsParabolicIFS φ (Icc 0 1))
    (hne0 : ∀ i : ι, ∀ x ∈ Icc 0 1, deriv (φ i) x ≠ 0)
    (ν : Measure (ℕ → ι)) [IsProbabilityMeasure ν] :
    pifsLyapunov φ (Icc 0 1) ν < ⊤ := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  have _ : Nonempty ι := h.nontrivial_index.to_nonempty
  have hmin_i : ∀ i : ι, ∃ c > 0, ∀ x ∈ Icc 0 1, c ≤ |deriv (φ i) x| := fun i ↦ by
    have hcont : ContinuousOn (fun x ↦ |deriv (φ i) x|) (Icc 0 1) :=
      continuous_abs.comp_continuousOn (h.continuousOn_deriv_X i)
    obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hcont
    exact ⟨|deriv (φ i) x₀|, abs_pos.mpr (hne0 i x₀ hx₀), fun x hx ↦ hmin hx⟩
  let ci : ι → ℝ := fun i ↦ (hmin_i i).choose
  let c₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty ci
  have hc₀_pos : 0 < c₀ :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hmin_i i).choose_spec.1
  let B : ℝ≥0∞ := ENNReal.ofReal (-Real.log c₀)
  have hbound : ∀ ω : ℕ → ι, pifsLyapunovIntegrand φ (Icc 0 1) ω ≤ B := fun ω ↦ by
    have hx := pifsCodingMap_mem_X h (seqShift ω)
    rw [pifsLyapunovIntegrand_apply, ite_eq_right_iff.mpr fun h0 ↦ (hne0 (ω 0) _ hx h0).elim]
    have hle : c₀ ≤ |deriv (φ (ω 0)) (pifsCodingMap φ (Icc 0 1) (seqShift ω))| :=
      (Finset.inf'_le ci (Finset.mem_univ (ω 0))).trans ((hmin_i (ω 0)).choose_spec.2 _ hx)
    exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log hc₀_pos hle))
  rw [pifsLyapunov_apply]
  calc ∫⁻ ω, pifsLyapunovIntegrand φ (Icc 0 1) ω ∂ν
      ≤ ∫⁻ _ω, B ∂ν := lintegral_mono hbound
    _ = B := by rw [lintegral_const, measure_univ, mul_one]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Variational dimension saturation for finite $C^2$ parabolic iterated function systems on
`[0, 1]` with nonvanishing branch derivatives. -/
theorem isSaturated_of_finite {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [BorelSpace ι] [Finite ι] {φ : ι → ℝ → ℝ}
    (h : IsParabolicIFS φ (Icc 0 1))
    (hC2 : ∀ i : ι, ∃ U : Set ℝ, IsOpen U ∧ Icc 0 1 ⊆ U ∧ ContDiffOn ℝ 2 (φ i) U)
    (hne0 : ∀ i : ι, ∀ x ∈ Icc 0 1, deriv (φ i) x ≠ 0) :
    IsSaturated φ (Icc 0 1) := by
  classical
  have hd1 : pifsDistortion φ (Icc 0 1) 1 < ⊤ :=
    (hasMildDistortion_iff.mp (hasMildDistortion_of_finite h hC2 hne0)).1
  have hm_π : Measurable (pifsCodingMap φ (Icc 0 1)) :=
    (continuous_pifsCodingMap h).measurable
  let _ : Inhabited ι := ⟨h.nontrivial_index.to_nonempty.some⟩
  obtain ⟨ρ, hρ0, hρ1, hb_le⟩ := exists_jumpWord_contraction h hd1
  obtain ⟨C, hC, hbd_jc⟩ := jumpConcat_deriv_and_distortion h hd1
  have hle_rhs : ∀ {s : ℝ}, 0 < s → ENNReal.ofReal s < dimH (pifsLimitSet φ (Icc 0 1)) →
      ENNReal.ofReal s ≤
        ⨆ (ν : Measure (ℕ → ι)) (_ : IsProbabilityMeasure ν)
          (_ : MeasurePreserving seqShift ν ν) (_ : Ergodic seqShift ν)
          (_ : pifsLyapunov φ (Icc 0 1) ν < ⊤),
          measureDimHOn (Icc 0 1) (Measure.map (pifsCodingMap φ (Icc 0 1)) ν) :=
    fun {s} hs0 hs_lt ↦ by
      have hsub_jΛ : jumpLimitSet φ ∩ pifsLimitSet φ (Icc 0 1) ⊆ jumpLimitSet φ ∩ Icc 0 1 :=
        inter_subset_inter_right _ (pifsLimitSet_subset_X h)
      have hs_lt' : ENNReal.ofReal s < dimH (jumpLimitSet φ ∩ pifsLimitSet φ (Icc 0 1)) := by
        rwa [dimH_jumpLimitSet_inter_pifsLimitSet h]
      obtain ⟨p, m₀, hp2, hm₀2, _, W, hW_card, hW_props, hW_disj, hW_sum⟩ :=
        exists_equalized_block_finset h hd1 hC hρ0 hρ1 hb_le hbd_jc hsub_jΛ hs0 hs_lt' 1
      rw [one_mul] at hW_sum
      have hp1 : 1 ≤ p := by omega
      have hm₀1 : 1 ≤ m₀ := by omega
      let _ : TopologicalSpace W := ⊥
      have _ : DiscreteTopology W := ⟨rfl⟩
      let _ : MeasurableSpace W := borel W
      have _ : BorelSpace W := ⟨rfl⟩
      have hW_deriv : ∀ w ∈ W, ∀ x ∈ Icc 0 1, |deriv (wordMap φ w) x| ≤ ρ ^ m₀ := fun w hw _ hx ↦
        jumpConcat_deriv_pow_le h.toIsIntervalIFS hρ0.le hb_le hne0 (hW_props w hw).2 hx
      obtain ⟨μ, hprob_μ, hmp_μ, herg_μ, hdim_μ⟩ :=
        le_dimH_of_weighted_block_bernoulli h hne0 hp1 hW_card (fun w hw ↦ (hW_props w hw).1)
          (fun w hw ↦ ⟨m₀, hm₀1, (hW_props w hw).2⟩) hW_disj hC hbd_jc
          (pow_pos hρ0 m₀) (pow_lt_one₀ hρ0.le hρ1 (by omega)) hW_deriv hs0 hW_sum
      have hψ := (isParabolicIFS_blockSubsystem h hp1 hW_card (fun w hw ↦ (hW_props w hw).1)
        (fun w hw ↦ ⟨m₀, hm₀1, (hW_props w hw).2⟩) hW_disj hC hbd_jc
        (pow_lt_one₀ hρ0.le hρ1 (by omega)) hW_deriv).1
      obtain ⟨hprob_ν, hmp_ν, herg_ν, hA_ne0⟩ :=
        cesaro_block_measure (ι := ι) hp1 hprob_μ hmp_μ herg_μ
      let μ₀ : Measure (ℕ → ι) := Measure.map (blockConcatSeq p) μ
      let ν : Measure (ℕ → ι) := (p : ℝ≥0∞)⁻¹ • ∑ r ∈ Finset.range p, Measure.map (seqShift^[r]) μ₀
      have hlyap : pifsLyapunov φ (Icc 0 1) ν < ⊤ :=
        @pifsLyapunov_lt_top_of_finite _ _ _ _ h hne0 ν hprob_ν
      refine le_iSup_of_le ν (le_iSup_of_le hprob_ν (le_iSup_of_le hmp_ν
        (le_iSup_of_le herg_ν (le_iSup_of_le hlyap ?_))))
      rw [measureDimHOn_apply]
      refine le_iInf fun A ↦ le_iInf fun _ ↦ le_iInf fun hνA ↦ ?_
      have hμ₀A : (Measure.map (pifsCodingMap φ (Icc 0 1)) μ₀) A ≠ 0 := hA_ne0 _ hm_π A hνA
      have hmap_eq : Measure.map (pifsCodingMap φ (Icc 0 1)) μ₀ =
          Measure.map (pifsCodingMap (fun w : W ↦ wordMap φ w.1) (Icc 0 1)) μ := by
        dsimp [μ₀]; rw [Measure.map_map hm_π (measurable_blockConcatSeq p)]
        have hcomp : pifsCodingMap φ (Icc 0 1) ∘ blockConcatSeq p (W := W) =
            pifsCodingMap (fun w : W ↦ wordMap φ w.1) (Icc 0 1) :=
          funext fun Ω ↦ pifsCodingMap_blockConcatSeq h hp1 (fun w hw ↦ (hW_props w hw).1) hψ Ω
        rw [hcomp]
      rw [hmap_eq] at hμ₀A
      exact hdim_μ A hμ₀A
  rw [isSaturated_iff]
  refine le_antisymm ?_ ?_
  · rcases eq_zero_or_pos (dimH (pifsLimitSet φ (Icc 0 1))) with h0 | hpos
    · rw [h0]; exact zero_le
    · have hdim_ne_top : dimH (pifsLimitSet φ (Icc 0 1)) ≠ ⊤ :=
        ((dimH_le_one _).trans_lt ENNReal.one_lt_top).ne
      have hd_pos : 0 < (dimH (pifsLimitSet φ (Icc 0 1))).toReal :=
        ENNReal.toReal_pos hpos.ne' hdim_ne_top
      refine le_of_forall_lt fun z hz ↦ ?_
      rcases eq_zero_or_pos z with rfl | hz_pos
      · have hs0 : 0 < (dimH (pifsLimitSet φ (Icc 0 1))).toReal / 2 := half_pos hd_pos
        have hs_lt : ENNReal.ofReal ((dimH (pifsLimitSet φ (Icc 0 1))).toReal / 2) <
            dimH (pifsLimitSet φ (Icc 0 1)) :=
          (ENNReal.ofReal_lt_iff_lt_toReal hs0.le hdim_ne_top).mpr (half_lt_self hd_pos)
        exact (ENNReal.ofReal_pos.mpr hs0).trans_le (hle_rhs hs0 hs_lt)
      · have hz_ne_top : z ≠ ⊤ := (hz.trans_le (dimH_le_one _)).ne_top
        have hzt_lt : z.toReal < (dimH (pifsLimitSet φ (Icc 0 1))).toReal :=
          (ENNReal.toReal_lt_toReal hz_ne_top hdim_ne_top).mpr hz
        let s : ℝ := (z.toReal + (dimH (pifsLimitSet φ (Icc 0 1))).toReal) / 2
        have hs0 : 0 < s := by
          have := ENNReal.toReal_pos hz_pos.ne' hz_ne_top; dsimp [s]; linarith
        have hs_lt : ENNReal.ofReal s < dimH (pifsLimitSet φ (Icc 0 1)) :=
          (ENNReal.ofReal_lt_iff_lt_toReal hs0.le hdim_ne_top).mpr (by dsimp [s]; linarith)
        have hzs : z < ENNReal.ofReal s := by
          rw [← ENNReal.ofReal_toReal hz_ne_top]
          exact (ENNReal.ofReal_lt_ofReal_iff hs0).mpr (by dsimp [s]; linarith)
        exact hzs.trans_le (hle_rhs hs0 hs_lt)
  · refine iSup_le fun ν ↦ iSup_le fun hprob ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ ?_
    have hcompact_Λ : IsCompact (pifsLimitSet φ (Icc 0 1)) := by
      rw [pifsLimitSet_def]; exact isCompact_range (continuous_pifsCodingMap h)
    have hmap_Λ : (Measure.map (pifsCodingMap φ (Icc 0 1)) ν) (pifsLimitSet φ (Icc 0 1)) = 1 := by
      have hpre : pifsCodingMap φ (Icc 0 1) ⁻¹' pifsLimitSet φ (Icc 0 1) = univ :=
        eq_univ_iff_forall.mpr fun ω ↦ mem_pifsLimitSet_iff.mpr ⟨ω, rfl⟩
      rw [Measure.map_apply hm_π hcompact_Λ.isClosed.measurableSet, hpre]
      exact @measure_univ _ _ _ hprob
    rw [measureDimHOn_apply]
    exact iInf_le_of_le (pifsLimitSet φ (Icc 0 1))
      (iInf_le_of_le (pifsLimitSet_subset_X h) (iInf_le_of_le hmap_Λ le_rfl))

/-- Variational dimension saturation for the Farey parabolic IFS on `[0, 1]`. -/
theorem isSaturated_fareyIFS : IsSaturated fareyIFS (Icc 0 1) :=
  isSaturated_of_finite isParabolicIFS_fareyIFS fareyIFS_contDiffOn_two fareyIFS_deriv_ne_zero

/-- Finite hyperbolic subsystem exhaustion: every variationally saturated parabolic IFS on `[0, 1]`
with mild distortion and at least one non-parabolic index admits finite equal-length strictly
hyperbolic pairwise-disjoint block subsystems capturing Hausdorff dimension within `ε`. -/
theorem exists_hyperbolic_subsystem {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [BorelSpace ι] {φ : ι → ℝ → ℝ}
    (h : IsParabolicIFS φ (Icc 0 1))
    (hsat : IsSaturated φ (Icc 0 1)) (hmild : HasMildDistortion φ (Icc 0 1))
    (hnp : ∃ i : ι, ¬ IsParabolicIndex φ (Icc 0 1) i) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ, 2 ≤ p ∧ ∃ γ : ℝ, 0 < γ ∧ ∃ W : Finset (Word ι), 2 ≤ W.card ∧
      (∀ w ∈ W, w.length = p) ∧
      (∀ w ∈ W, ∀ η ∈ W, w ≠ η →
        Disjoint (ifsCell φ (Icc 0 1) w) (ifsCell φ (Icc 0 1) η)) ∧
      (∀ w ∈ W, ∀ hw : w ≠ [], ¬ IsParabolicIndex φ (Icc 0 1) (w.getLast hw)) ∧
      (∀ w ∈ W, ∀ x ∈ Icc 0 1, |deriv (wordMap φ w) x| < Real.exp (-γ * (p : ℝ))) ∧
      IsParabolicIFS (fun w : W ↦ wordMap φ w.1) (Icc 0 1) ∧
      (∀ w : W, ¬ IsParabolicIndex (fun u : W ↦ wordMap φ u.1) (Icc 0 1) w) ∧
      pifsLimitSet (fun w : W ↦ wordMap φ w.1) (Icc 0 1) ⊆ pifsLimitSet φ (Icc 0 1) ∧
      (dimH (pifsLimitSet φ (Icc 0 1))).toReal - ε <
        (dimH (pifsLimitSet (fun w : W ↦ wordMap φ w.1) (Icc 0 1))).toReal := by
  classical
  have _ : Countable ι := h.countable_index
  have _ : Nontrivial ι := h.nontrivial_index
  obtain ⟨hd1, hsublin⟩ := hasMildDistortion_iff.mp hmild
  obtain ⟨hne0, _⟩ := deriv_ne_zero_of_pifsDistortion_one_lt_top hd1
  obtain ⟨h₀, hh₀_np⟩ := hnp
  have hjw_h₀ : IsJumpWord φ [h₀] := isJumpWord_iff.mpr (Or.inl ⟨h₀, hh₀_np, rfl⟩)
  obtain ⟨ρ, hρ0, hρ1, hb_le⟩ := exists_jumpWord_contraction h hd1
  obtain ⟨C, hC, hbd_jc⟩ := jumpConcat_deriv_and_distortion h hd1
  have hC_pos : 0 < C := by linarith
  have hd_h₀_pos : 0 < diam (ifsCell φ (Icc 0 1) [h₀]) :=
    (diam_ifsCell_bounds_of_distortion h.toIsIntervalIFS hne0 hC [h₀]
      (hbd_jc le_rfl (JumpConcat.succ JumpConcat.zero hjw_h₀))).1
  have hlog_neg : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hjc_rep_h₀ : ∀ k : ℕ, JumpConcat φ k (List.replicate k h₀) :=
    Nat.rec JumpConcat.zero fun k ih ↦ List.replicate_succ' ▸ JumpConcat.succ ih hjw_h₀
  have hlast_rep_h₀ : ∀ (u : Word ι) (k : ℕ), 1 ≤ k →
      ∀ hw : u ++ List.replicate k h₀ ≠ [], (u ++ List.replicate k h₀).getLast hw = h₀ :=
    fun u k hk hw ↦ by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
      have hrep_eq : List.replicate (k' + 1) h₀ = List.replicate k' h₀ ++ [h₀] :=
        List.replicate_succ'
      simp only [hrep_eq, ← List.append_assoc,
        List.getLast_append_of_ne_nil _ (List.cons_ne_nil h₀ [])]
      rfl
  have hsub_app : ∀ u v : Word ι, ifsCell φ (Icc 0 1) (u ++ v) ⊆ ifsCell φ (Icc 0 1) u :=
    fun u v ↦ by
      rw [ifsCell_def, ifsCell_def, wordMap_append, image_comp]
      exact image_mono (h.wordMap_mapsTo_X v).image_subset
  have hderiv_from_dist : ∀ {p m : ℕ} {γ : ℝ}, 1 ≤ p → 0 < γ →
      (pifsDistortion φ (Icc 0 1) p).toReal / (p : ℝ) < γ →
      2 * γ * (p : ℝ) ≤ -(m : ℝ) * Real.log ρ →
      ∀ {w : Word ι}, w.length = p → JumpConcat φ m w →
      ∀ x ∈ Icc 0 1, |deriv (wordMap φ w) x| < Real.exp (-γ * (p : ℝ)) :=
    fun {p m γ} hp1 _ hdiv_lt hγ_le {w} hlen hjc x hx ↦ by
      have hp_pos : (0 : ℝ) < p := by positivity
      have hdist_p_lt_top : pifsDistortion φ (Icc 0 1) p < ⊤ :=
        (pifsDistortion_le_mul_one h.toIsIntervalIFS hd1 p).trans_lt
          (by rw [nsmul_eq_mul]; exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top p) hd1)
      have hdist_lt : (pifsDistortion φ (Icc 0 1) p).toReal < γ * (p : ℝ) :=
        (div_lt_iff₀ hp_pos).mp hdiv_lt
      obtain ⟨ξ, hξ, _⟩ := exists_deriv_eq_slope (wordMap φ w) zero_lt_one
        (h.wordMap_continuousOn_X w) fun z hz ↦
          (wordMap_differentiableAt_and_ne_zero h.toIsIntervalIFS hne0 w
            (Ioo_subset_Icc_self hz)).1.differentiableWithinAt
      have hξI : ξ ∈ Icc 0 1 := Ioo_subset_Icc_self hξ
      have hξ_le : |deriv (wordMap φ w) ξ| ≤ ρ ^ m :=
        jumpConcat_deriv_pow_le h.toIsIntervalIFS hρ0.le hb_le hne0 hjc hξI
      have hdx_pos : 0 < |deriv (wordMap φ w) x| :=
        abs_pos.mpr (wordMap_differentiableAt_and_ne_zero h.toIsIntervalIFS hne0 w hx).2
      have hdξ_pos : 0 < |deriv (wordMap φ w) ξ| :=
        abs_pos.mpr (wordMap_differentiableAt_and_ne_zero h.toIsIntervalIFS hne0 w hξI).2
      have hle_sup : pifsDistortionIntegrand φ w x ξ ≤ pifsDistortion φ (Icc 0 1) p := by
        rw [pifsDistortion_apply]
        exact le_iSup_of_le ⟨w, hlen⟩ (le_iSup_of_le ⟨x, hx⟩ (le_iSup_of_le ⟨ξ, hξI⟩ le_rfl))
      rw [pifsDistortionIntegrand_apply, ite_eq_right_iff.mpr fun h0 ↦
        (not_or.mpr ⟨abs_pos.mp hdx_pos, abs_pos.mp hdξ_pos⟩ h0).elim] at hle_sup
      have hlog_le : Real.log (|deriv (wordMap φ w) x| / |deriv (wordMap φ w) ξ|) ≤
          (pifsDistortion φ (Icc 0 1) p).toReal := by
        by_cases hnn : 0 ≤ Real.log (|deriv (wordMap φ w) x| / |deriv (wordMap φ w) ξ|)
        · exact (ENNReal.toReal_ofReal hnn) ▸ ENNReal.toReal_mono hdist_p_lt_top.ne hle_sup
        · linarith [ENNReal.toReal_nonneg (a := pifsDistortion φ (Icc 0 1) p)]
      have hratio_lt : |deriv (wordMap φ w) x| <
          Real.exp (γ * (p : ℝ)) * |deriv (wordMap φ w) ξ| :=
        (div_lt_iff₀ hdξ_pos).mp ((Real.log_lt_iff_lt_exp (div_pos hdx_pos hdξ_pos)).mp
          (hlog_le.trans_lt hdist_lt))
      have hexp_le : Real.exp (γ * (p : ℝ)) * ρ ^ m ≤ Real.exp (-γ * (p : ℝ)) := by
        rw [← Real.exp_log (pow_pos hρ0 m), Real.log_pow, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      exact hratio_lt.trans_le ((mul_le_mul_of_nonneg_left hξ_le (Real.exp_pos _).le).trans hexp_le)
  let sat_rhs : ℝ≥0∞ :=
    ⨆ (ν : Measure (ℕ → ι)) (_ : IsProbabilityMeasure ν)
      (_ : MeasurePreserving seqShift ν ν) (_ : Ergodic seqShift ν)
      (_ : pifsLyapunov φ (Icc 0 1) ν < ⊤),
      measureDimHOn (Icc 0 1) (Measure.map (pifsCodingMap φ (Icc 0 1)) ν)
  have hsat_eq : dimH (pifsLimitSet φ (Icc 0 1)) = sat_rhs := isSaturated_iff.mp hsat
  have hdim_ne_top : dimH (pifsLimitSet φ (Icc 0 1)) ≠ ⊤ :=
    ((dimH_le_one _).trans_lt ENNReal.one_lt_top).ne
  let d : ℝ := (dimH (pifsLimitSet φ (Icc 0 1))).toReal
  rcases eq_zero_or_pos (dimH (pifsLimitSet φ (Icc 0 1))) with hd_zero | hd_pos_enn
  · have hd0 : d = 0 := by dsimp [d]; rw [hd_zero]; simp
    obtain ⟨i₁, hi₁_ne⟩ := exists_ne h₀
    let u₁ : Word ι := [h₀, h₀, h₀]; let u₂ := [h₀, i₁, h₀]; let u₃ := [i₁, h₀, h₀]
    let F₀ : Finset (Word ι) := {u₁, u₂, u₃}
    have hu₁₂ : u₁ ≠ u₂ := fun h1 ↦ hi₁_ne.symm (by injection h1 with _ h2; injection h2)
    have hu₁₃ : u₁ ≠ u₃ := fun h1 ↦ hi₁_ne.symm (by injection h1)
    have hu₂₃ : u₂ ≠ u₃ := fun h1 ↦ hi₁_ne.symm (by injection h1)
    have hF₀_card : F₀.card = 3 := by
      dsimp [F₀]; rw [Finset.card_insert_of_notMem (by simp [hu₁₂, hu₁₃]),
        Finset.card_insert_of_notMem (by simp [hu₂₃]), Finset.card_singleton]
    have hF₀_mem : ∀ {u : Word ι}, u ∈ F₀ → u = u₁ ∨ u = u₂ ∨ u = u₃ := fun hu ↦ by
      simpa only [F₀, Finset.mem_insert, Finset.mem_singleton] using hu
    have hF₀_len : ∀ u ∈ F₀, u.length = 3 := fun u hu ↦ by
      rcases hF₀_mem hu with rfl | rfl | rfl <;> rfl
    have hF₀_jc : ∀ u ∈ F₀, ∃ m : ℕ, 2 ≤ m ∧ JumpConcat φ m u := fun u hu ↦ by
      have hj1 : JumpConcat φ 1 [h₀] := JumpConcat.succ JumpConcat.zero hjw_h₀
      rcases hF₀_mem hu with rfl | rfl | rfl
      · exact ⟨3, by omega, JumpConcat.succ (JumpConcat.succ hj1 hjw_h₀) hjw_h₀⟩
      · by_cases hi₁p : IsParabolicIndex φ (Icc 0 1) i₁
        · exact ⟨2, le_rfl, JumpConcat.succ hj1
            (isJumpWord_iff.mpr (Or.inr ⟨i₁, h₀, 1, le_rfl, hi₁p, hi₁_ne.symm, rfl⟩))⟩
        · exact ⟨3, by omega, JumpConcat.succ
            (JumpConcat.succ hj1 (isJumpWord_iff.mpr (Or.inl ⟨i₁, hi₁p, rfl⟩))) hjw_h₀⟩
      · by_cases hi₁p : IsParabolicIndex φ (Icc 0 1) i₁
        · exact ⟨2, le_rfl, JumpConcat.succ (JumpConcat.succ JumpConcat.zero
            (isJumpWord_iff.mpr (Or.inr ⟨i₁, h₀, 1, le_rfl, hi₁p, hi₁_ne.symm, rfl⟩))) hjw_h₀⟩
        · exact ⟨3, by omega, JumpConcat.succ (JumpConcat.succ (JumpConcat.succ JumpConcat.zero
            (isJumpWord_iff.mpr (Or.inl ⟨i₁, hi₁p, rfl⟩))) hjw_h₀) hjw_h₀⟩
    let a : Word ι → ℝ := fun w ↦ (wordMap_endpoints_and_open_image h.toIsIntervalIFS hne0 w).choose
    let b : Word ι → ℝ := fun w ↦
      (wordMap_endpoints_and_open_image h.toIsIntervalIFS hne0 w).choose_spec.choose
    have hab : ∀ w : Word ι, a w < b w ∧ ifsCell φ (Icc 0 1) w = Icc (a w) (b w) ∧
        wordMap φ w '' Ioo 0 1 = Ioo (a w) (b w) := fun w ↦
      (wordMap_endpoints_and_open_image h.toIsIntervalIFS hne0 w).choose_spec.choose_spec
    have hopen : ∀ u ∈ F₀, ∀ v ∈ F₀, u ≠ v → Disjoint (Ioo (a u) (b u)) (Ioo (a v) (b v)) :=
      fun u hu v hv huv ↦ by
        rw [← (hab u).2.2, ← (hab v).2.2]
        have hnp_eq : ∀ {x y : Word ι}, x.length = y.length → x <+: y → x = y :=
          fun {x y} hle ⟨t, ht⟩ ↦ by
            have hl := congr_arg List.length ht; rw [List.length_append, hle] at hl
            rwa [List.length_eq_zero_iff.mp (by omega : t.length = 0), List.append_nil] at ht
        exact disjoint_open_image_of_not_prefix h hne0
          (fun hp ↦ huv (hnp_eq ((hF₀_len u hu).trans (hF₀_len v hv).symm) hp))
          (fun hp ↦ huv (hnp_eq ((hF₀_len v hv).trans (hF₀_len u hu).symm) hp).symm)
    obtain ⟨w_min, hw_min, hmin_le⟩ := F₀.exists_min_image a ⟨u₁, by simp [F₀]⟩
    obtain ⟨w_max, hw_max, hmax_ge⟩ := F₀.exists_max_image a ⟨u₁, by simp [F₀]⟩
    obtain ⟨w_mid, hw_mid, hmid_min, hmid_max⟩ : ∃ w_mid ∈ F₀, w_mid ≠ w_min ∧ w_mid ≠ w_max := by
      by_contra hall; push Not at hall
      have hsub : F₀ ⊆ {w_min, w_max} := fun w hw ↦ by
        by_cases h1 : w = w_min
        · simp [h1]
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hall w hw h1))
      have hle2 : F₀.card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
    have hnon_overlap : ∀ {u v : Word ι}, u ∈ F₀ → v ∈ F₀ → u ≠ v → a u ≤ a v → b u ≤ a v :=
      fun {u v} hu hv huv hau ↦ by
        by_contra hlt; push Not at hlt
        have hlo : a v < min (b u) (b v) := lt_min hlt (hab v).1
        exact disjoint_left.mp (hopen u hu v hv huv)
          (show (a v + min (b u) (b v)) / 2 ∈ Ioo (a u) (b u) from
            ⟨by linarith, by linarith [min_le_left (b u) (b v)]⟩)
          (show (a v + min (b u) (b v)) / 2 ∈ Ioo (a v) (b v) from
            ⟨by linarith, by linarith [min_le_right (b u) (b v)]⟩)
    have hlt_strict : b w_min < a w_max :=
      ((hnon_overlap hw_min hw_mid hmid_min.symm (hmin_le w_mid hw_mid)).trans_lt
        (hab w_mid).1).trans_le (hnon_overlap hw_mid hw_max hmid_max (hmax_ge w_mid hw_mid))
    have hmin_ne_max : w_min ≠ w_max := fun heq ↦
      lt_irrefl _ ((hab w_max).1.trans (heq ▸ hlt_strict))
    have hdisj_pair : Disjoint (ifsCell φ (Icc 0 1) w_min) (ifsCell φ (Icc 0 1) w_max) := by
      rw [(hab w_min).2.1, (hab w_max).2.1]
      exact disjoint_left.mpr fun z hz1 hz2 ↦ by linarith [hz1.2, hz2.1]
    let γ : ℝ := -Real.log ρ / 4
    have hγ_pos : 0 < γ := by dsimp [γ]; linarith
    obtain ⟨P_dist, hP_dist⟩ := Metric.tendsto_atTop.mp hsublin γ hγ_pos
    let k : ℕ := max P_dist 1; let p : ℕ := 3 + k
    let W : Finset (Word ι) := {w_min ++ List.replicate k h₀, w_max ++ List.replicate k h₀}
    have hW_mem : ∀ {w : Word ι}, w ∈ W →
        w = w_min ++ List.replicate k h₀ ∨ w = w_max ++ List.replicate k h₀ := fun hw ↦ by
      simpa only [W, Finset.mem_insert, Finset.mem_singleton] using hw
    have hW_card : 2 ≤ W.card := by
      dsimp [W]; rw [Finset.card_pair fun heq ↦ hmin_ne_max (List.append_cancel_right heq)]
    have hW_len : ∀ w ∈ W, w.length = p := fun w hw ↦ by
      rcases hW_mem hw with rfl | rfl <;> rw [List.length_append, List.length_replicate]
      · rw [hF₀_len w_min hw_min]
      · rw [hF₀_len w_max hw_max]
    have hW_disj : ∀ w ∈ W, ∀ η ∈ W, w ≠ η →
        Disjoint (ifsCell φ (Icc 0 1) w) (ifsCell φ (Icc 0 1) η) := fun w hw η hη hne ↦ by
      rcases hW_mem hw with rfl | rfl <;> rcases hW_mem hη with rfl | rfl
      · exact (hne rfl).elim
      · exact hdisj_pair.mono (hsub_app _ _) (hsub_app _ _)
      · exact hdisj_pair.symm.mono (hsub_app _ _) (hsub_app _ _)
      · exact (hne rfl).elim
    have hW_jc : ∀ w ∈ W, ∃ m : ℕ, 2 + k ≤ m ∧ JumpConcat φ m w := fun w hw ↦ by
      rcases hW_mem hw with rfl | rfl
      · obtain ⟨m₁, hm₁, hjc₁⟩ := hF₀_jc w_min hw_min
        exact ⟨m₁ + k, by omega, jumpConcat_append hjc₁ (hjc_rep_h₀ k)⟩
      · obtain ⟨m₂, hm₂, hjc₂⟩ := hF₀_jc w_max hw_max
        exact ⟨m₂ + k, by omega, jumpConcat_append hjc₂ (hjc_rep_h₀ k)⟩
    have hdiv_lt : (pifsDistortion φ (Icc 0 1) p).toReal / (p : ℝ) < γ := by
      have hd := hP_dist p (by dsimp [p, k]; have := le_max_left P_dist 1; omega)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg
        (Nat.cast_nonneg p))] at hd
    have hW_deriv_lt : ∀ w ∈ W, ∀ x ∈ Icc 0 1,
        |deriv (wordMap φ w) x| < Real.exp (-γ * (p : ℝ)) := fun w hw x hx ↦ by
      obtain ⟨m, hm, hjcw⟩ := hW_jc w hw
      refine hderiv_from_dist (by dsimp [p, k]; omega) hγ_pos hdiv_lt ?_ (hW_len w hw) hjcw x hx
      have hpm : (2 : ℝ) * p ≤ 3 * m := by
        have hnat : 2 * p ≤ 3 * m := by dsimp [p, k] at *; have := le_max_right P_dist 1; omega
        exact_mod_cast hnat
      dsimp [γ]; nlinarith
    have hψ_all := isParabolicIFS_blockSubsystem h (by dsimp [p, k]; omega) hW_card hW_len
      (fun w hw ↦ let ⟨m, hm, hjc⟩ := hW_jc w hw; ⟨m, by omega, hjc⟩) hW_disj hC hbd_jc
      (Real.exp_lt_one_iff.mpr (by have hp_pos : (0 : ℝ) < p := by dsimp [p, k]; positivity
                                   nlinarith [hγ_pos]))
      (fun w hw x hx ↦ (hW_deriv_lt w hw x hx).le)
    refine ⟨p, by dsimp [p, k]; omega, γ, hγ_pos, W, hW_card, hW_len, hW_disj, ?_, hW_deriv_lt,
      hψ_all.1, hψ_all.2.1, hψ_all.2.2, ?_⟩
    · intro w hw hw_ne
      rcases hW_mem hw with rfl | rfl <;>
        rw [hlast_rep_h₀ _ k (le_max_right P_dist 1) hw_ne] <;> exact hh₀_np
    · change d - ε < _; rw [hd0, zero_sub]
      exact (neg_lt_zero.mpr hε).trans_le ENNReal.toReal_nonneg
  · have hd_pos : 0 < d := ENNReal.toReal_pos hd_pos_enn.ne' hdim_ne_top
    let s : ℝ := max (d - ε / 2) (d / 2)
    have hs0 : 0 < s := lt_max_of_lt_right (half_pos hd_pos)
    have hs_lt_d : s < d := max_lt (by linarith) (half_lt_self hd_pos)
    have hs_lt_sat : ENNReal.ofReal s < sat_rhs :=
      hsat_eq ▸ (ENNReal.ofReal_lt_iff_lt_toReal hs0.le hdim_ne_top).mpr hs_lt_d
    dsimp [sat_rhs] at hs_lt_sat
    rw [lt_iSup_iff] at hs_lt_sat; obtain ⟨ν, hν_gt⟩ := hs_lt_sat
    rw [lt_iSup_iff] at hν_gt; obtain ⟨hprob_ν, hν_gt⟩ := hν_gt
    have hm_π : Measurable (pifsCodingMap φ (Icc 0 1)) := (continuous_pifsCodingMap h).measurable
    let P_set : Set ι := {j : ι | IsParabolicIndex φ (Icc 0 1) j}
    have _ : Countable P_set := h.finite_parabolicIndex.countable.to_subtype
    let E : Set ℝ := ⋃ (u : Word ι) (j : P_set),
      {pifsCodingMap φ (Icc 0 1) (seqAppendWord u (fun _ ↦ j.1))}
    let A_jump : Set ℝ := jumpLimitSet φ ∩ Icc 0 1; let B₀ : Set ℝ := A_jump ∪ E
    have hB₀_sub : B₀ ⊆ Icc 0 1 := union_subset inter_subset_right
      (iUnion₂_subset fun _ _ ↦ singleton_subset_iff.mpr (pifsCodingMap_mem_X h _))
    have hB₀_meas : MeasurableSet B₀ := MeasurableSet.union
      (MeasurableSet.inter (by
        rw [jumpLimitSet_def]
        exact MeasurableSet.biInter (to_countable _) fun _ _ ↦
          MeasurableSet.iUnion fun w ↦ (h.isCompact_ifsCell w.1).isClosed.measurableSet)
        isClosed_Icc.measurableSet)
      (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.singleton _)
    have hΛ_sub_B₀ : pifsLimitSet φ (Icc 0 1) ⊆ B₀ := fun x hx ↦ by
      obtain ⟨ω, rfl⟩ := mem_pifsLimitSet_iff.mp hx
      rcases exists_jumpConcat_prefix_or_eventually_parabolic (φ := φ) ω with
        ⟨u, j, hj, rfl⟩ | hall
      · exact Or.inr (mem_iUnion₂.mpr ⟨u, ⟨j, hj⟩, rfl⟩)
      · refine Or.inl ⟨?_, pifsCodingMap_mem_X h ω⟩
        rw [jumpLimitSet_def]; refine mem_iInter₂.mpr fun m _ ↦ ?_
        obtain ⟨n, hn⟩ := hall m
        exact mem_iUnion.mpr ⟨⟨seqRestrict ω n, hn⟩, pifsCodingMap_mem_ifsCell h ω n⟩
    have hmap_B₀ : (Measure.map (pifsCodingMap φ (Icc 0 1)) ν) B₀ = 1 := by
      have hpre : pifsCodingMap φ (Icc 0 1) ⁻¹' B₀ = univ :=
        eq_univ_iff_forall.mpr fun ω ↦ hΛ_sub_B₀ (mem_pifsLimitSet_iff.mpr ⟨ω, rfl⟩)
      rw [Measure.map_apply hm_π hB₀_meas, hpre]; exact @measure_univ _ _ _ hprob_ν
    have hs_lt_B₀ : ENNReal.ofReal s < dimH B₀ := by
      refine hν_gt.trans_le (iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ ?_)
      rw [measureDimHOn_apply]
      exact iInf_le_of_le B₀ (iInf_le_of_le hB₀_sub (iInf_le_of_le hmap_B₀ le_rfl))
    have hE_cnt : E.Countable :=
      countable_iUnion fun _ ↦ countable_iUnion fun _ ↦ countable_singleton _
    have hs_lt_Ajump : ENNReal.ofReal s < dimH A_jump := by
      dsimp [B₀] at hs_lt_B₀; rwa [dimH_union, hE_cnt.dimH_zero, max_eq_left zero_le] at hs_lt_B₀
    let c_step : ℝ := C⁻¹ * diam (ifsCell φ (Icc 0 1) [h₀])
    have hc_step_pos : 0 < c_step := mul_pos (inv_pos.mpr hC_pos) hd_h₀_pos
    obtain ⟨p₁, m₁, hp₁2, hm₁2, _, G, hG_card, hG_props, hG_disj, hG_sum⟩ :=
      exists_equalized_block_finset h hd1 hC hρ0 hρ1 hb_le hbd_jc Subset.rfl hs0 hs_lt_Ajump
        (2 * c_step ^ (-s))
    let G₁ : Finset (Word ι) := G.image fun u ↦ u ++ [h₀]
    have hinj_app1 : ∀ u₁ ∈ G, ∀ u₂ ∈ G, u₁ ++ [h₀] = u₂ ++ [h₀] → u₁ = u₂ :=
      fun _ _ _ _ heq ↦ List.append_cancel_right heq
    have hG₁_card : 2 ≤ G₁.card := by dsimp [G₁]; rwa [Finset.card_image_of_injOn hinj_app1]
    have hG₁_props : ∀ v ∈ G₁, v.length = p₁ + 1 ∧ JumpConcat φ (m₁ + 1) v ∧
        ∀ hv : v ≠ [], v.getLast hv = h₀ := fun v hv ↦ by
      obtain ⟨u, huG, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨by rw [List.length_append, (hG_props u huG).1, List.length_singleton],
        JumpConcat.succ (hG_props u huG).2 hjw_h₀,
        fun _ ↦ List.getLast_append_of_ne_nil _ (List.cons_ne_nil h₀ [])⟩
    have hG₁_disj : ∀ u ∈ G₁, ∀ v ∈ G₁, u ≠ v →
        Disjoint (ifsCell φ (Icc 0 1) u) (ifsCell φ (Icc 0 1) v) := fun u hu v hv huv ↦ by
      obtain ⟨u₀, hu₀G, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v₀, hv₀G, rfl⟩ := Finset.mem_image.mp hv
      exact (hG_disj u₀ hu₀G v₀ hv₀G fun heq ↦ huv (heq ▸ rfl)).mono (hsub_app _ _) (hsub_app _ _)
    have hdiam_app1 : ∀ u ∈ G,
        c_step * diam (ifsCell φ (Icc 0 1) u) ≤ diam (ifsCell φ (Icc 0 1) (u ++ [h₀])) :=
      fun u huG ↦ by
        obtain ⟨a₀, b₀, hab₀, hcell₀, _⟩ :=
          wordMap_endpoints_and_open_image h.toIsIntervalIFS hne0 [h₀]
        have hsub₀ : Icc a₀ b₀ ⊆ Icc 0 1 := hcell₀ ▸ (h.wordMap_mapsTo_X [h₀]).image_subset
        have hdiam₀ : diam (ifsCell φ (Icc 0 1) [h₀]) = b₀ - a₀ := by
          rw [hcell₀, Real.diam_Icc hab₀.le]
        have hb_u : ∀ z ∈ Icc 0 1, C⁻¹ * diam (ifsCell φ (Icc 0 1) u) ≤ |deriv (wordMap φ u) z| :=
          fun z hz ↦ (inv_mul_le_iff₀ hC_pos).mpr ((diam_ifsCell_bounds_of_distortion
            h.toIsIntervalIFS hne0 hC u (hbd_jc (by omega) (hG_props u huG).2)).2 z hz).2
        obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope (wordMap φ u) hab₀
          ((h.wordMap_continuousOn_X u).mono hsub₀) fun z hz ↦
            (wordMap_differentiableAt_and_ne_zero h.toIsIntervalIFS hne0 u
              (hsub₀ (Ioo_subset_Icc_self hz))).1.differentiableWithinAt
        have hpos_ba : 0 < b₀ - a₀ := sub_pos.mpr hab₀
        have h1 := mul_le_mul_of_nonneg_right (hb_u ξ (hsub₀ (Ioo_subset_Icc_self hξ))) hpos_ba.le
        have h2 : |deriv (wordMap φ u) ξ| * (b₀ - a₀) = |wordMap φ u b₀ - wordMap φ u a₀| := by
          rw [hξ_eq, abs_div, abs_of_pos hpos_ba, div_mul_cancel₀ _ hpos_ba.ne']
        have hmem_a : wordMap φ u a₀ ∈ ifsCell φ (Icc 0 1) (u ++ [h₀]) := by
          rw [ifsCell_def, wordMap_append, image_comp]
          exact mem_image_of_mem _ (by rw [← ifsCell_def, hcell₀]; exact ⟨le_rfl, hab₀.le⟩)
        have hmem_b : wordMap φ u b₀ ∈ ifsCell φ (Icc 0 1) (u ++ [h₀]) := by
          rw [ifsCell_def, wordMap_append, image_comp]
          exact mem_image_of_mem _ (by rw [← ifsCell_def, hcell₀]; exact ⟨hab₀.le, le_rfl⟩)
        calc c_step * diam (ifsCell φ (Icc 0 1) u)
            = C⁻¹ * diam (ifsCell φ (Icc 0 1) u) * (b₀ - a₀) := by dsimp [c_step]; rw [hdiam₀]; ring
          _ ≤ |wordMap φ u b₀ - wordMap φ u a₀| := by linarith
          _ ≤ diam (ifsCell φ (Icc 0 1) (u ++ [h₀])) := by
              rw [← Real.dist_eq]
              exact dist_le_diam_of_mem (h.isCompact_ifsCell _).isBounded hmem_b hmem_a
    have hG₁_sum : 2 * C ^ s < ∑ v ∈ G₁, diam (ifsCell φ (Icc 0 1) v) ^ s := by
      rw [Finset.sum_image hinj_app1]
      have hle_sum : ∑ u ∈ G, (c_step * diam (ifsCell φ (Icc 0 1) u)) ^ s ≤
          ∑ u ∈ G, diam (ifsCell φ (Icc 0 1) (u ++ [h₀])) ^ s :=
        Finset.sum_le_sum fun u hu ↦
          Real.rpow_le_rpow (mul_nonneg hc_step_pos.le diam_nonneg) (hdiam_app1 u hu) hs0.le
      have hmul_sum : ∑ u ∈ G, (c_step * diam (ifsCell φ (Icc 0 1) u)) ^ s =
          c_step ^ s * ∑ u ∈ G, diam (ifsCell φ (Icc 0 1) u) ^ s := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ Real.mul_rpow hc_step_pos.le diam_nonneg
      calc 2 * C ^ s = c_step ^ s * (2 * c_step ^ (-s) * C ^ s) := by
            rw [show 2 * c_step ^ (-s) * C ^ s = c_step ^ (-s) * (2 * C ^ s) by ring,
              ← mul_assoc, ← Real.rpow_add hc_step_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        _ < c_step ^ s * ∑ u ∈ G, diam (ifsCell φ (Icc 0 1) u) ^ s :=
            mul_lt_mul_of_pos_left hG_sum (Real.rpow_pos_of_pos hc_step_pos s)
        _ ≤ ∑ u ∈ G, diam (ifsCell φ (Icc 0 1) (u ++ [h₀])) ^ s := hmul_sum ▸ hle_sum
    let γ : ℝ := -(((m₁ + 1 : ℕ) : ℝ) * Real.log ρ) / (2 * ((p₁ + 1 : ℕ) : ℝ))
    have hγ_pos : 0 < γ :=
      div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) hlog_neg)) (by positivity)
    obtain ⟨P_dist, hP_dist⟩ := Metric.tendsto_atTop.mp hsublin γ hγ_pos
    obtain ⟨R₀, hR₀2, hR₀_gt⟩ := pow_two_gt_mul_linear 0 (C ^ s)
    let R : ℕ := max P_dist R₀
    have hR2 : 2 ≤ R := hR₀2.trans (le_max_right P_dist R₀)
    have hR1 : 1 ≤ R := by omega
    let p : ℕ := R * (p₁ + 1); let m : ℕ := R * (m₁ + 1)
    have hp2 : 2 ≤ p := by dsimp [p]; nlinarith
    have hm₁1 : 1 ≤ m₁ + 1 := by omega
    let T_R : Finset (Fin R → ↥G₁) := Finset.univ
    have hinj_R : ∀ f₁ ∈ T_R, ∀ f₂ ∈ T_R,
        (wordConcatTuple fun r ↦ (f₁ r).1) = (wordConcatTuple fun r ↦ (f₂ r).1) → f₁ = f₂ :=
      fun f₁ _ f₂ _ heq ↦ by
        have hval := wordConcatTuple_injective
          (fun u hu v hv hp ↦ jumpConcat_prefix_free (m₁ + 1)
            (hG₁_props u hu).2.1 (hG₁_props v hv).2.1 hp)
          (fun r ↦ (f₁ r).2) (fun r ↦ (f₂ r).2) heq
        exact funext fun r ↦ Subtype.ext (congr_fun hval r)
    let W : Finset (Word ι) := T_R.image fun f ↦ wordConcatTuple fun r ↦ (f r).1
    have hW_card : 2 ≤ W.card := by
      dsimp [W, T_R]; rw [Finset.card_image_of_injOn hinj_R, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_coe]
      exact (show 2 ≤ 2 ^ 2 by norm_num).trans ((Nat.pow_le_pow_left hG₁_card 2).trans
        (Nat.pow_le_pow_right (by omega) hR2))
    have hlen_R : ∀ {k : ℕ} (g : Fin k → ↥G₁),
        (wordConcatTuple fun r ↦ (g r).1).length = k * (p₁ + 1) := by
      intro k; induction k with
      | zero => intro _; simp [wordConcatTuple_zero]
      | succ k ih =>
          intro g; rw [wordConcatTuple_succ, List.length_append, ih (fun r ↦ g r.castSucc),
            (hG₁_props _ (g (Fin.last k)).2).1, Nat.succ_mul]
    have hW_len : ∀ w ∈ W, w.length = p := fun w hw ↦ by
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hw; exact hlen_R f
    have hW_jc : ∀ w ∈ W, JumpConcat φ m w := fun w hw ↦ by
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hw
      exact (wordConcatTuple_properties h hne0 hC hm₁1 (fun v hv ↦ (hG₁_props v hv).2.1)
        hG₁_disj hbd_jc hR1 (fun r ↦ (f r).1) fun r ↦ (f r).2).1
    have hW_disj : ∀ u ∈ W, ∀ v ∈ W, u ≠ v →
        Disjoint (ifsCell φ (Icc 0 1) u) (ifsCell φ (Icc 0 1) v) := fun u hu v hv huv ↦ by
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hv
      exact (wordConcatTuple_properties h hne0 hC hm₁1 (fun x hx ↦ (hG₁_props x hx).2.1)
        hG₁_disj hbd_jc hR1 (fun r ↦ (f r).1) fun r ↦ (f r).2).2.2
        (fun r ↦ (g r).1) (fun r ↦ (g r).2) fun hEq ↦ huv (congr_arg _ hEq)
    have hlast_concat : ∀ {k : ℕ}, 1 ≤ k → ∀ (g : Fin k → ↥G₁)
        (hg : (wordConcatTuple fun r ↦ (g r).1) ≠ []),
        (wordConcatTuple fun r ↦ (g r).1).getLast hg = h₀ := fun {k} hk g hg ↦ by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
      have hne_last : (g (Fin.last k')).1 ≠ [] := fun hemp ↦ by
        have := (hG₁_props _ (g (Fin.last k')).2).1; rw [hemp, List.length_nil] at this; omega
      simp only [wordConcatTuple_succ, List.getLast_append_of_ne_nil _ hne_last]
      exact (hG₁_props _ (g (Fin.last k')).2).2.2 hne_last
    have hW_last : ∀ w ∈ W, ∀ hw : w ≠ [], ¬ IsParabolicIndex φ (Icc 0 1) (w.getLast hw) :=
      fun w hw hw_ne ↦ by
        obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hw
        rw [hlast_concat hR1 f hw_ne]; exact hh₀_np
    have hW_sum : C ^ s < ∑ w ∈ W, diam (ifsCell φ (Icc 0 1) w) ^ s := by
      rw [Finset.sum_image hinj_R]
      have hC_lt_2R : C ^ s < (2 : ℝ) ^ R := by
        simpa using hR₀_gt.trans_le (pow_le_pow_right₀ one_le_two (le_max_right P_dist R₀))
      exact hC_lt_2R.trans (wordConcatTuple_rpow_sum_gt h hne0 hC hm₁1
        (fun v hv ↦ (hG₁_props v hv).2.1) hG₁_disj hbd_jc hs0 hG₁_sum hR1)
    have hdiv_lt : (pifsDistortion φ (Icc 0 1) p).toReal / (p : ℝ) < γ := by
      have hd := hP_dist p ((le_max_left P_dist R₀).trans (Nat.le_mul_of_pos_right R (by omega)))
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg
        (Nat.cast_nonneg p))] at hd
    have hW_deriv_lt : ∀ w ∈ W, ∀ x ∈ Icc 0 1,
        |deriv (wordMap φ w) x| < Real.exp (-γ * (p : ℝ)) := fun w hw x hx ↦ by
      refine hderiv_from_dist (by omega) hγ_pos hdiv_lt ?_ (hW_len w hw) (hW_jc w hw) x hx
      dsimp [γ, p, m]; push_cast; field_simp; linarith
    have hm1 : 1 ≤ m := by dsimp [m]; nlinarith
    have hexp_lt1 : Real.exp (-γ * (p : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by have hp_pos : (0 : ℝ) < p := by positivity
                                  nlinarith [hγ_pos])
    have hψ_all := isParabolicIFS_blockSubsystem h (by omega) hW_card hW_len
      (fun w hw ↦ ⟨m, hm1, hW_jc w hw⟩) hW_disj hC hbd_jc hexp_lt1
      (fun w hw x hx ↦ (hW_deriv_lt w hw x hx).le)
    let _ : TopologicalSpace W := ⊥
    have _ : DiscreteTopology W := ⟨rfl⟩
    let _ : MeasurableSpace W := borel W
    have _ : BorelSpace W := ⟨rfl⟩
    obtain ⟨μ, hprob_μ, _, _, hdim_μ⟩ :=
      le_dimH_of_weighted_block_bernoulli h hne0 (by omega) hW_card hW_len
        (fun w hw ↦ ⟨m, hm1, hW_jc w hw⟩) hW_disj hC hbd_jc (Real.exp_pos _) hexp_lt1
        (fun w hw x hx ↦ (hW_deriv_lt w hw x hx).le) hs0 hW_sum
    let ψ : W → ℝ → ℝ := fun w ↦ wordMap φ w.1
    have hmap_Λψ : (Measure.map (pifsCodingMap ψ (Icc 0 1)) μ) (pifsLimitSet ψ (Icc 0 1)) ≠ 0 := by
      have hcomp_Λψ : IsCompact (pifsLimitSet ψ (Icc 0 1)) := by
        rw [pifsLimitSet_def]; exact isCompact_range (continuous_pifsCodingMap hψ_all.1)
      have hpre : pifsCodingMap ψ (Icc 0 1) ⁻¹' pifsLimitSet ψ (Icc 0 1) = univ :=
        eq_univ_iff_forall.mpr fun Ω ↦ mem_pifsLimitSet_iff.mpr ⟨Ω, rfl⟩
      rw [Measure.map_apply (continuous_pifsCodingMap hψ_all.1).measurable
        hcomp_Λψ.isClosed.measurableSet, hpre, @measure_univ _ _ _ hprob_μ]
      exact one_ne_zero
    have hs_le_ψ : s ≤ (dimH (pifsLimitSet ψ (Icc 0 1))).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal
        ((dimH_le_one _).trans_lt ENNReal.one_lt_top).ne).mp (hdim_μ _ hmap_Λψ)
    refine ⟨p, hp2, γ, hγ_pos, W, hW_card, hW_len, hW_disj, hW_last, hW_deriv_lt,
      hψ_all.1, hψ_all.2.1, hψ_all.2.2, ?_⟩
    change d - ε < (dimH (pifsLimitSet ψ (Icc 0 1))).toReal
    exact (lt_max_of_lt_left (by linarith) : d - ε < s).trans_le hs_le_ψ

end SaturationTheorems

end PaperLib.Dynamics

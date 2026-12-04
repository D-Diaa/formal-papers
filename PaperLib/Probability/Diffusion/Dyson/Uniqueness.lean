/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.Dyson.Labeling
public import PaperLib.Probability.PointProcess.ContinuumGibbs.ClusterExpansion

import PaperLib.Probability.PointProcess.ContinuumGibbs.DisagreementPercolation
import PaperLib.Probability.PointProcess.PoissonConfigMeasure
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Hadamard Bound, Janossy Reconstruction, and Moment Uniqueness of Sine$_2$ Point Fields

This module proves under standard Lean axioms that the $\theta$-scaled determinantal
$\mathrm{sine}_2$ point field predicate `PaperLib.ProbabilityTheory.IsSine2PointField θ μ` uniquely
determines the probability law `μ` on `ProbabilityTheory.PointConfig ℝ` for every scale parameter
`θ > 0`:

1. **Hadamard correlation bound**:
   `PaperLib.ProbabilityTheory.sineKernelScaledCorrelation_le_pow` bounds the $k$-point correlation
   density by `(θ * √2 / π) ^ k` from positive semidefiniteness of `sineKernelScaledMatrix`.
2. **Janossy window reconstruction**:
   `PaperLib.ProbabilityTheory.IsSine2PointField.measureReal_ncard_inter_window_eq_tsum` expresses
   `μ.real ({ω | (ω.pts ∩ Λ).ncard = m} ∩ PointConfig.window Λ ⁻¹' E)` on any bounded Borel
   window `Λ ⊆ ℝ` as an absolutely convergent alternating series of factorial-moment integrals.
3. **Uniqueness (`PaperLib.ProbabilityTheory.eq_of_isSine2PointField`)**:
   any two measures satisfying `IsSine2PointField θ` coincide on all bounded-window marginals and
   hence globally on `PointConfig ℝ`.

## Main declarations

* `PaperLib.ProbabilityTheory.sineKernelScaledCorrelation_le_pow`.
* `PaperLib.ProbabilityTheory.IsSine2PointField.measureReal_ncard_inter_window_eq_tsum`.
* `PaperLib.ProbabilityTheory.eq_of_isSine2PointField`.

## References

* A. Soshnikov, *Determinantal random point fields*, Russian Math. Surveys **55**(5) (2000),
  923–975, DOI: `10.1070/rm2000v055n05abeh000321`.
* F. J. Dyson, *A Brownian-motion model for the eigenvalues of a random matrix*, J. Math. Phys.
  **3**(6) (1962), 1191–1198, DOI: `10.1063/1.1703862`.
* G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2009), DOI: `10.1017/cbo9780511801334`.
* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*, Springer
  (2007), DOI: `10.1007/978-0-387-49835-5`.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Hadamard Upper Bound on Scaled Sine$_2$ Correlations -/

section HadamardBound

/-- **Hadamard correlation bound**: every `k`-point `θ`-scaled sine$_2$ correlation function
satisfies `sineKernelScaledCorrelation θ k x ≤ (θ * √2 / π) ^ k` whenever `0 ≤ θ`. -/
theorem sineKernelScaledCorrelation_le_pow {θ : ℝ} (hθ : 0 ≤ θ) (k : ℕ) (x : Fin k → ℝ) :
    sineKernelScaledCorrelation θ k x ≤ (θ * Real.sqrt 2 / Real.pi) ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [sineKernelScaledCorrelation_def]
  · have hle := (posSemidef_sineKernelScaledMatrix hθ k x).det_le_trace_div_card_pow
    have htr : (sineKernelScaledMatrix θ k x).trace =
        (k : ℝ) * (θ * Real.sqrt 2 / Real.pi) := by
      simp [Matrix.trace]
    rw [sineKernelScaledCorrelation_def]
    rw [htr, Fintype.card_fin, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hk)] at hle
    exact hle

end HadamardBound

/-! ### 2. Private Janossy Tuple-Peeling and Inclusion–Exclusion Helpers -/

section PrivateHelpers

private lemma norm_altFac_mul (k : ℕ) (x : ℝ) :
    ‖((-1 : ℝ) ^ k / (k.factorial : ℝ)) * x‖ = |x| / (k.factorial : ℝ) := by
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_nonneg (Nat.cast_nonneg _), one_div, inv_mul_eq_div]

private lemma enorm_altFac_mul_toReal_le (k : ℕ) (a : ℝ≥0∞) :
    ‖((-1 : ℝ) ^ k / (k.factorial : ℝ)) * a.toReal‖ₑ ≤ (k.factorial : ℝ≥0∞)⁻¹ * a := by
  rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs, norm_altFac_mul,
    abs_of_nonneg ENNReal.toReal_nonneg, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)), ENNReal.ofReal_natCast]
  exact mul_le_mul_right ENNReal.ofReal_toReal_le _

private lemma tsum_inv_factorial_mul_pow_ne_top {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    (∑' k : ℕ, (k.factorial : ℝ≥0∞)⁻¹ * c ^ k) ≠ ⊤ :=
  ne_top_of_le_ne_top (by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (Real.summable_pow_div_factorial c.toReal)]
    exact ENNReal.ofReal_ne_top) (tsum_le_tsum fun k ↦ le_of_eq <| by
      rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)),
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc,
        ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul])

private lemma tsum_distinctTuples_zero {S : Type*} (A : Set S)
    (f : distinctTuples 0 A → ℝ≥0∞) :
    (∑' u : distinctTuples 0 A, f u) = f ⟨Fin.elim0, by simp [distinctTuples_zero]⟩ :=
  tsum_eq_single _ fun _ hu ↦ False.elim (hu (Subtype.ext (funext fun i ↦ Fin.elim0 i)))

private lemma measurable_snoc_pair {α S : Type*} [MeasurableSpace α] [MeasurableSpace S] {m : ℕ}
    {u : α → Fin m → S} {v : α → S} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a : α ↦ Fin.snoc (α := fun _ ↦ S) (u a) (v a) :=
  Measurable.of_eval fun j ↦ Fin.eq_castSucc_or_eq_last j |>.elim
    (fun ⟨i, hi⟩ ↦ by
      subst hi; simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp hu)
    (fun hj ↦ by subst hj; simp only [Fin.snoc_last]; exact hv)

private lemma measurable_tsum_pts_prod_uniq (X : Type*) [MeasurableSpace X] {S : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S] {g : X × S → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun p : X × PointConfig S ↦ ∑' y : p.2.pts, g (p.1, y.1) := by
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne
    let A := disjointed fun k : ℕ ↦ Metric.closedBall x₀ (k : ℝ)
    have heq : (fun p : X × PointConfig S ↦ ∑' y : p.2.pts, g (p.1, y.1)) =
        fun p ↦ ∑' k : ℕ, ∑' y : ↑(p.2.pts ∩ A k), g (p.1, y.1) := funext fun ⟨a, ω⟩ ↦ by
      rw [tsum_subtype ω.pts (fun y ↦ g (a, y))]
      simp_rw [tsum_subtype (ω.pts ∩ A _) (fun y ↦ g (a, y))]; rw [tsum_comm]
      refine tsum_congr fun y ↦ ?_
      have ⟨k, hyk⟩ : ∃ k : ℕ, y ∈ A k := mem_iUnion.mp <| by
        rw [iUnion_disjointed]; exact mem_iUnion.mpr (exists_nat_ge (dist y x₀))
      rw [tsum_eq_single k fun n hn ↦ indicator_of_notMem (fun (h : y ∈ ω.pts ∩ A n) ↦
        Set.disjoint_left.mp (disjoint_disjointed (fun k : ℕ ↦ Metric.closedBall x₀ (k : ℝ)) hn)
          h.2 hyk) _]
      by_cases hyω : y ∈ ω.pts <;> simp [hyω, hyk]
    rw [heq]; exact Measurable.tsum fun k ↦ measurable_tsum_window_prod
      (Metric.isBounded_closedBall.subset (disjointed_subset _ k))
      (MeasurableSet.disjointed (fun _ ↦ measurableSet_closedBall) k) hg
  · have : IsEmpty S := not_nonempty_iff.mp hne
    convert (measurable_const : Measurable fun _ : X × PointConfig S ↦ (0 : ℝ≥0∞)) using 1
    ext ⟨_, _⟩; exact tsum_empty

private lemma measurable_tsum_distinctTuples_pts {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] (m : ℕ) :
    ∀ {k : ℕ} {F : (Fin k → S) × (Fin m → S) → ℝ≥0∞}, Measurable F →
      Measurable fun p : (Fin k → S) × PointConfig S ↦
        ∑' x : distinctTuples m p.2.pts, F (p.1, x.1) := by
  induction m with
  | zero =>
    intro k F hF
    convert hF.comp (measurable_fst.prodMk (measurable_const (a := Fin.elim0))) using 1
    ext ⟨a, ω⟩; simp [tsum_distinctTuples_zero]
  | succ m ih =>
    intro k F hF
    let F' : (Fin (k + 1) → S) × (Fin m → S) → ℝ≥0∞ :=
      fun q ↦ F (Fin.init q.1, Fin.snoc (α := fun _ ↦ S) q.2 (q.1 (Fin.last k)))
    have hF' : Measurable F' := hF.comp
      ((show Measurable fun q : (Fin (k + 1) → S) × (Fin m → S) ↦ Fin.init q.1 from
        Measurable.of_eval fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_fst).prodMk
        (measurable_snoc_pair measurable_snd ((measurable_pi_apply (Fin.last k)).comp
          measurable_fst)))
    let mapG : ((Fin k → S) × PointConfig S) × S → (Fin (k + 1) → S) × PointConfig S :=
      fun q ↦ (Fin.snoc (α := fun _ ↦ S) q.1.1 q.2, q.1.2.erasePt q.2)
    have hmapG : Measurable mapG :=
      (measurable_snoc_pair (measurable_fst.comp measurable_fst) measurable_snd).prodMk
        (measurable_erasePt_pair.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    have hG_eq : (fun q : ((Fin k → S) × PointConfig S) × S ↦
        ∑' x : distinctTuples m (q.1.2.erasePt q.2).pts,
          F (q.1.1, Fin.snoc (α := fun _ ↦ S) x.1 q.2)) =
        (fun r : (Fin (k + 1) → S) × PointConfig S ↦
          ∑' x : distinctTuples m r.2.pts, F' (r.1, x.1)) ∘ mapG := by
      ext ⟨⟨a, ω⟩, y⟩; refine tsum_congr fun x ↦ ?_
      dsimp only [F', mapG, Function.comp_apply]
      rw [show Fin.init (Fin.snoc (α := fun _ ↦ S) a y) = a from by ext i; simp [Fin.init],
        Fin.snoc_last]
    convert (measurable_tsum_pts_prod_uniq ((Fin k → S) × PointConfig S)
      (hG_eq ▸ (ih hF').comp hmapG)).comp (measurable_id.prodMk measurable_snd) using 1
    ext ⟨a, ω⟩; exact tsum_distinctTuples_succ_eq ω (fun z _ ↦ F (a, z))

private lemma measurable_tsum_distinctTuples_only {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] (m : ℕ) {g : (Fin m → S) → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun ω : PointConfig S ↦ ∑' x : distinctTuples m ω.pts, g x.1 :=
  (measurable_tsum_distinctTuples_pts m (k := 0) (hg.comp measurable_snd)).comp
    ((measurable_const (a := Fin.elim0)).prodMk measurable_id)

private lemma tsum_one_distinctTuples_eq_descFactorial {S : Type*} [Bornology S] :
    ∀ (k : ℕ) {B : Set S}, B.Finite →
      (∑' _ : distinctTuples k B, (1 : ℝ≥0∞)) = ((B.ncard.descFactorial k : ℕ) : ℝ≥0∞)
  | 0, _, _ => by rw [tsum_distinctTuples_zero]; simp
  | k + 1, B, hfin => by
    let ω : PointConfig S := ⟨B, IsLocallyFiniteSet.of_finite hfin⟩
    rw [show (∑' _ : distinctTuples (k + 1) B, (1 : ℝ≥0∞)) =
        ∑' _ : distinctTuples (k + 1) ω.pts, (1 : ℝ≥0∞) from rfl,
      tsum_distinctTuples_succ_eq (m := k) ω (fun _ _ ↦ (1 : ℝ≥0∞))]
    simp_rw [show ∀ y : ω.pts, (∑' _ : distinctTuples k (ω.erasePt y.1).pts, (1 : ℝ≥0∞)) =
        (((B.ncard - 1).descFactorial k : ℕ) : ℝ≥0∞) from fun y ↦ by
      rw [PointConfig.pts_erasePt, tsum_one_distinctTuples_eq_descFactorial k hfin.sdiff,
        Set.ncard_sdiff_singleton_of_mem y.2]]
    rw [show (∑' _ : ω.pts, (((B.ncard - 1).descFactorial k : ℕ) : ℝ≥0∞)) =
        (((B.ncard - 1).descFactorial k : ℕ) : ℝ≥0∞) * ∑' _ : B, (1 : ℝ≥0∞) by
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ ↦ (mul_one _).symm,
      ENNReal.tsum_set_one, ← hfin.cast_ncard_eq, ENat.toENNReal_coe, mul_comm, ← Nat.cast_mul]
    congr 1
    cases B.ncard with | zero => simp | succ n => exact (Nat.succ_descFactorial_succ n k).symm

private lemma tsum_const_distinctTuples {S : Type*} [Bornology S] {B : Set S} (hfin : B.Finite)
    (k : ℕ) (c : ℝ) : (∑' _ : distinctTuples k B, c) = (B.ncard.descFactorial k : ℝ) * c := by
  have := (finite_distinctTuples k hfin).to_subtype
  let _ := Fintype.ofFinite (distinctTuples k B)
  have hnat : Fintype.card (distinctTuples k B) = B.ncard.descFactorial k := by
    exact_mod_cast (by simpa [tsum_fintype] using tsum_one_distinctTuples_eq_descFactorial k hfin :
      (Fintype.card (distinctTuples k B) : ℝ≥0∞) = ((B.ncard.descFactorial k : ℕ) : ℝ≥0∞))
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hnat]

private lemma isEmpty_distinctTuples_of_card_lt {S : Type*} {m : ℕ} {A : Finset S}
    (hlt : A.card < m) : IsEmpty (distinctTuples m (A : Set S)) :=
  ⟨fun t ↦ by
    have ht := mem_distinctTuples_iff.mp t.2
    have hcard : Fintype.card (Fin m) ≤ Fintype.card A := by
      refine Fintype.card_le_of_injective (fun i ↦ ⟨t.1 i, ht.2 ⟨i, rfl⟩⟩) ?_
      intro i j hij
      exact ht.1 (congrArg Subtype.val hij)
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard
    omega⟩

private lemma indicator_ncard_eq_tsum_distinctTuples {S : Type*} [Bornology S] {Λ : Set S}
    (hΛb : IsBounded Λ) (m : ℕ) (G : PointConfig S → ℝ) (ω : PointConfig S) :
    ({η : PointConfig S | (η.pts ∩ Λ).ncard = m}.indicator (fun η ↦ G (η.window Λ)) ω) =
      (m.factorial : ℝ)⁻¹ * ∑' k : ℕ, ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
        ∑' w : distinctTuples (m + k) (ω.pts ∩ Λ),
          G (PointConfig.ofTuple (w.1 ∘ Fin.castAdd k)) := by
  classical
  let A : Set S := ω.pts ∩ Λ; have hfin : A.Finite := ω.finite_inter hΛb
  have hsplit (k : ℕ) :
      (∑' w : distinctTuples (m + k) A, G (PointConfig.ofTuple (w.1 ∘ Fin.castAdd k))) =
        ((A.ncard - m).descFactorial k : ℝ) *
          ∑' t : distinctTuples m A, G (PointConfig.ofTuple t.1) := by
    let e : distinctTuples (m + k) A ≃
        Σ t : distinctTuples m A, distinctTuples k (A \ range t.1) :=
      { toFun := fun w ↦ let hw := mem_distinctTuples_iff.mp w.2
          ⟨⟨w.1 ∘ Fin.castAdd k, mem_distinctTuples_iff.mpr
            ⟨hw.1.comp (Fin.castAdd_injective m k), fun _ ⟨i, hi⟩ ↦ hw.2 ⟨Fin.castAdd k i, hi⟩⟩⟩,
           ⟨w.1 ∘ Fin.natAdd m, mem_distinctTuples_iff.mpr ⟨hw.1.comp (Fin.natAdd_injective k m),
            fun _ ⟨j, hj⟩ ↦ ⟨hw.2 ⟨Fin.natAdd m j, hj⟩, fun ⟨i, hi⟩ ↦ by
              have hval := congrArg Fin.val (hw.1 (hi.trans hj.symm))
              simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; omega⟩⟩⟩⟩
        invFun := fun ⟨t, u⟩ ↦ ⟨Fin.append t.1 u.1, by
          have ht := mem_distinctTuples_iff.mp t.2; have hu := mem_distinctTuples_iff.mp u.2
          refine mem_distinctTuples_iff.mpr ⟨fun a b ↦ Fin.addCases
            (fun i ↦ Fin.addCases (fun i' h ↦ congrArg _ (ht.1 (by simpa using h)))
              (fun j' h ↦ ((hu.2 ⟨j', rfl⟩).2 ⟨i, by simpa using h⟩).elim) b)
            (fun j ↦ Fin.addCases (fun i' h ↦ ((hu.2 ⟨j, rfl⟩).2 ⟨i', by simpa using h.symm⟩).elim)
              (fun j' h ↦ congrArg _ (hu.1 (by simpa using h))) b) a,
            by rintro _ ⟨a, rfl⟩; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
               · rw [Fin.append_left]; exact ht.2 ⟨i, rfl⟩
               · rw [Fin.append_right]; exact (hu.2 ⟨j, rfl⟩).1⟩⟩
        left_inv := fun w ↦ Subtype.ext (funext fun a ↦
          Fin.addCases (Fin.append_left _ _) (Fin.append_right _ _) a)
        right_inv := fun ⟨t, u⟩ ↦ Sigma.ext (Subtype.ext (funext fun i ↦ Fin.append_left t.1 u.1 i))
          ((Subtype.heq_iff_coe_eq (fun _ ↦ by
            dsimp only; rw [show Fin.append t.1 u.1 ∘ Fin.castAdd k = t.1 from
              funext fun i ↦ Fin.append_left t.1 u.1 i])).mpr
            (funext fun j ↦ Fin.append_right t.1 u.1 j)) }
    have := (finite_distinctTuples (m + k) hfin).to_subtype
    have : Finite (Σ t : distinctTuples m A, distinctTuples k (A \ range t.1)) :=
      Finite.of_equiv _ e
    rw [← e.symm.tsum_eq, Summable.tsum_sigma' (fun t ↦ by
      have : Finite (distinctTuples k (A \ range t.1)) :=
        (finite_distinctTuples k (hfin.subset sdiff_subset)).to_subtype
      exact Summable.of_finite) Summable.of_finite]
    simp_rw [show ∀ (t : distinctTuples m A) (u : distinctTuples k (A \ range t.1)),
        G (PointConfig.ofTuple ((e.symm ⟨t, u⟩).1 ∘ Fin.castAdd k)) =
          G (PointConfig.ofTuple t.1) from fun t u ↦ by
        congr 2; ext i; exact Fin.append_left t.1 u.1 i,
      tsum_const_distinctTuples (hfin.subset sdiff_subset),
      show ∀ t : distinctTuples m A, (A \ range t.1).ncard = A.ncard - m from fun t ↦ by
        have ht := mem_distinctTuples_iff.mp t.2
        rw [Set.ncard_sdiff ht.2 (Set.finite_range t.1), ← image_univ,
          Set.ncard_image_of_injective univ ht.1, Set.ncard_univ, Nat.card_fin], tsum_mul_left]
  change _ = (m.factorial : ℝ)⁻¹ * ∑' k : ℕ, ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
    ∑' w : distinctTuples (m + k) A, G (PointConfig.ofTuple (w.1 ∘ Fin.castAdd k))
  simp_rw [hsplit, ← mul_assoc]; rw [tsum_mul_right]
  have hsum_r (r : ℕ) : (∑' k : ℕ, ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * (r.descFactorial k : ℝ)) =
      if r = 0 then (1 : ℝ) else 0 := by
    rw [tsum_eq_sum (s := Finset.range (r + 1)) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk; rw [Nat.descFactorial_eq_zero_iff_lt.mpr hk]; simp]
    simp_rw [show ∀ k : ℕ, ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * (r.descFactorial k : ℝ) =
        (-1 : ℝ) ^ k * (r.choose k : ℝ) from fun k ↦ by
      rw [show (r.descFactorial k : ℝ) = (k.factorial : ℝ) * (r.choose k : ℝ) by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose r k]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]]
    rw [show ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k * (r.choose k : ℝ) = ((-1 : ℝ) + 1) ^ r by
      rw [add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one], neg_add_cancel]
    cases r <;> simp
  rw [hsum_r]; by_cases hcm : A.ncard = m
  · rw [indicator_of_mem (show ω ∈ {η : PointConfig S | (η.pts ∩ Λ).ncard = m} from hcm)]
    simp only [show A.ncard - m = 0 by omega, ↓reduceIte, one_mul]
    simp_rw [show ∀ t : distinctTuples m A, PointConfig.ofTuple t.1 = ω.window Λ from fun t ↦
      let ht := mem_distinctTuples_iff.mp t.2; PointConfig.ext <| by
        rw [PointConfig.pts_ofTuple, PointConfig.pts_window]
        exact Set.eq_of_subset_of_ncard_le ht.2 (by
          rw [hcm, ← image_univ, Set.ncard_image_of_injective univ ht.1, Set.ncard_univ,
            Nat.card_fin]) hfin]
    rw [tsum_const_distinctTuples hfin, hcm, Nat.descFactorial_self, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_mul]
  · rw [indicator_of_notMem (show ω ∉ {η : PointConfig S | (η.pts ∩ Λ).ncard = m} from hcm)]
    by_cases hlt : A.ncard < m
    · have : IsEmpty (distinctTuples m A) := hfin.coe_toFinset ▸ isEmpty_distinctTuples_of_card_lt
        (by rwa [← Set.ncard_coe_finset, hfin.coe_toFinset])
      simp [tsum_empty]
    · simp [show A.ncard - m ≠ 0 by omega]

end PrivateHelpers

/-! ### 3. Janossy Window Reconstruction and Uniqueness of Sine$_2$ Point Fields -/

section Sine2Uniqueness

/-- **Janossy window reconstruction**: for any `θ`-scaled sine$_2$ point field `μ`, bounded
Borel window `Λ ⊆ ℝ`, particle count `m : ℕ`, and measurable event `E : Set (PointConfig ℝ)`,
the probability `μ.real ({ω | (ω.pts ∩ Λ).ncard = m} ∩ PointConfig.window Λ ⁻¹' E)` equals
the convergent alternating series of `sineKernelScaledCorrelation θ (m + k)` integrals over
`Λ^{m + k}`. -/
theorem IsSine2PointField.measureReal_ncard_inter_window_eq_tsum {θ : ℝ}
    {μ : Measure (PointConfig ℝ)} (hμ : IsSine2PointField θ μ)
    {Λ : Set ℝ} (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ)
    (m : ℕ) {E : Set (PointConfig ℝ)} (hE : MeasurableSet E) :
    μ.real ({ω : PointConfig ℝ | (ω.pts ∩ Λ).ncard = m} ∩ PointConfig.window Λ ⁻¹' E) =
      (m.factorial : ℝ)⁻¹ * ∑' k : ℕ, ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
        (∫⁻ w : Fin (m + k) → ℝ,
          (Set.univ.pi fun _ : Fin (m + k) ↦ Λ).indicator
            (fun w ↦ E.indicator (1 : PointConfig ℝ → ℝ≥0∞)
              (PointConfig.ofTuple (w ∘ Fin.castAdd k))) w *
            ENNReal.ofReal (sineKernelScaledCorrelation θ (m + k) w)).toReal := by
  have := hμ.isProbabilityMeasure
  let A_set : Set (PointConfig ℝ) :=
    {ω : PointConfig ℝ | (ω.pts ∩ Λ).ncard = m} ∩ PointConfig.window Λ ⁻¹' E
  rw [← integral_indicator_one (s := A_set) ((measurableSet_eq_fun
      (measurable_ncard_inter_of_isBounded hΛb hΛm) measurable_const).inter
      (measurable_window_of_measurableSet hΛm hE))]
  simp_rw [show ∀ ω, A_set.indicator (1 : PointConfig ℝ → ℝ) ω =
      {η : PointConfig ℝ | (η.pts ∩ Λ).ncard = m}.indicator
        (fun η ↦ E.indicator (1 : PointConfig ℝ → ℝ) (η.window Λ)) ω from fun ω ↦ by
      by_cases h1 : (ω.pts ∩ Λ).ncard = m <;> by_cases h2 : ω.window Λ ∈ E <;> simp [A_set, h1, h2],
    indicator_ncard_eq_tsum_distinctTuples hΛb m (E.indicator (1 : PointConfig ℝ → ℝ))]
  rw [integral_const_mul]; congr 1
  let g_enn (k : ℕ) : (Fin (m + k) → ℝ) → ℝ≥0∞ := (Set.univ.pi fun _ : Fin (m + k) ↦ Λ).indicator
    (fun w ↦ E.indicator (1 : PointConfig ℝ → ℝ≥0∞) (PointConfig.ofTuple (w ∘ Fin.castAdd k)))
  have hg_m (k : ℕ) : Measurable (g_enn k) :=
    ((measurable_one.indicator hE).comp ((measurable_ofTuple m).comp
      (Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castAdd k i)))).indicator
      (MeasurableSet.univ_pi fun _ ↦ hΛm)
  let S_enn (k : ℕ) (ω : PointConfig ℝ) : ℝ≥0∞ := ∑' w : distinctTuples (m + k) ω.pts, g_enn k w.1
  have hS_m (k : ℕ) : Measurable (S_enn k) := measurable_tsum_distinctTuples_only (m + k) (hg_m k)
  have hS_sub (k : ℕ) (ω : PointConfig ℝ) : S_enn k ω =
      ∑' w : distinctTuples (m + k) (ω.pts ∩ Λ),
        E.indicator (1 : PointConfig ℝ → ℝ≥0∞) (PointConfig.ofTuple (w.1 ∘ Fin.castAdd k)) := by
    dsimp only [S_enn]; rw [tsum_subtype _ (g_enn k),
      tsum_subtype (distinctTuples (m + k) (ω.pts ∩ Λ))
        (fun w ↦ E.indicator (1 : PointConfig ℝ → ℝ≥0∞) (PointConfig.ofTuple (w ∘ Fin.castAdd k)))]
    refine tsum_congr fun w ↦ ?_
    by_cases hw1 : w ∈ distinctTuples (m + k) ω.pts
    · by_cases hw2 : w ∈ Set.univ.pi fun _ : Fin (m + k) ↦ Λ
      · have hw3 : w ∈ distinctTuples (m + k) (ω.pts ∩ Λ) := mem_distinctTuples_iff.mpr
          ⟨(mem_distinctTuples_iff.mp hw1).1, by
            rintro _ ⟨i, rfl⟩; exact ⟨(mem_distinctTuples_iff.mp hw1).2 ⟨i, rfl⟩, hw2 i trivial⟩⟩
        simp [g_enn, hw1, hw2, hw3]
      · simp [g_enn, hw1, hw2, show w ∉ distinctTuples (m + k) (ω.pts ∩ Λ) from
          fun h ↦ hw2 fun i _ ↦ ((mem_distinctTuples_iff.mp h).2 ⟨i, rfl⟩).2]
    · simp [hw1, show w ∉ distinctTuples (m + k) (ω.pts ∩ Λ) from
        fun h ↦ hw1 (distinctTuples_mono (m + k) inter_subset_left h)]
  simp_rw [show ∀ k ω, (∑' w : distinctTuples (m + k) (ω.pts ∩ Λ),
      E.indicator (1 : PointConfig ℝ → ℝ) (PointConfig.ofTuple (w.1 ∘ Fin.castAdd k))) =
      (S_enn k ω).toReal from fun k ω ↦ by
    rw [hS_sub k ω]; have := (finite_distinctTuples (m + k) (ω.finite_inter hΛb)).to_subtype
    let _ := Fintype.ofFinite (distinctTuples (m + k) (ω.pts ∩ Λ))
    rw [tsum_fintype, tsum_fintype, ENNReal.toReal_sum fun w _ ↦ by
      by_cases h : PointConfig.ofTuple (w.1 ∘ Fin.castAdd k) ∈ E <;> simp [h]]
    exact Finset.sum_congr rfl fun w _ ↦ by
      by_cases h : PointConfig.ofTuple (w.1 ∘ Fin.castAdd k) ∈ E <;> simp [h]]
  let term (k : ℕ) (ω : PointConfig ℝ) : ℝ :=
    ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * (S_enn k ω).toReal
  have hterm_m (k : ℕ) : Measurable (term k) :=
    measurable_const.mul (ENNReal.measurable_toReal.comp (hS_m k))
  let z : ℝ≥0 := ⟨θ * Real.sqrt 2 / Real.pi, by have := hμ.theta_pos; positivity⟩
  have hz_coe : (z : ℝ) = θ * Real.sqrt 2 / Real.pi := rfl
  have hvol_ne : (volume Λ : ℝ≥0∞) ≠ ⊤ := by
    obtain ⟨r, hr⟩ := hΛb.subset_closedBall (0 : ℝ)
    exact ((measure_mono hr).trans_lt (isCompact_closedBall (0 : ℝ) r).measure_lt_top).ne
  have hzΛ : (z : ℝ≥0∞) * volume Λ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hvol_ne
  have hsum_ne : (∑' k : ℕ, ∫⁻ ω, ‖term k ω‖ₑ ∂μ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := m) hzΛ)
      (tsum_inv_factorial_mul_pow_ne_top hzΛ)) ?_
    rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun k ↦
      ((lintegral_mono fun ω ↦ enorm_altFac_mul_toReal_le k (S_enn k ω)).trans <| by
        rw [lintegral_const_mul _ (hS_m k),
          show ((z : ℝ≥0∞) * volume Λ) ^ m *
              ((k.factorial : ℝ≥0∞)⁻¹ * ((z : ℝ≥0∞) * volume Λ) ^ k) =
            (k.factorial : ℝ≥0∞)⁻¹ * ((z : ℝ≥0∞) * volume Λ) ^ (m + k) by rw [pow_add]; ring]
        gcongr
        rw [show ∫⁻ ω, S_enn k ω ∂μ =
            ∫⁻ w : Fin (m + k) → ℝ, g_enn k w *
              ENNReal.ofReal (sineKernelScaledCorrelation θ (m + k) w) from
          hμ.2.2.2.2.2 (m + k) (hg_m k)]
        have hle_int : ∫⁻ w : Fin (m + k) → ℝ, g_enn k w *
            ENNReal.ofReal (sineKernelScaledCorrelation θ (m + k) w) ≤
            ∫⁻ w : Fin (m + k) → ℝ,
              (Set.univ.pi fun _ : Fin (m + k) ↦ Λ).indicator 1 w * (z : ℝ≥0∞) ^ (m + k) := by
          refine lintegral_mono fun w ↦ mul_le_mul' ?_ ?_
          · by_cases hw : w ∈ Set.univ.pi fun _ : Fin (m + k) ↦ Λ
            · simp only [g_enn, indicator_of_mem hw, Pi.one_apply]
              by_cases hE' : PointConfig.ofTuple (w ∘ Fin.castAdd k) ∈ E <;> simp [hE']
            · simp [g_enn, hw]
          · refine (ENNReal.ofReal_le_ofReal
              (sineKernelScaledCorrelation_le_pow hμ.theta_pos.le (m + k) w)).trans_eq ?_
            rw [← hz_coe, ENNReal.ofReal_pow z.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        refine hle_int.trans_eq ?_
        rw [lintegral_mul_const _
            (measurable_one.indicator (MeasurableSet.univ_pi fun _ ↦ hΛm)),
          lintegral_indicator_one (MeasurableSet.univ_pi fun _ ↦ hΛm), volume_pi_pi,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm,
          ← mul_pow])
  change ∫ ω, ∑' k : ℕ, term k ω ∂μ = _
  rw [integral_tsum (fun k ↦ (hterm_m k).aestronglyMeasurable) hsum_ne]
  refine tsum_congr fun k ↦ ?_; dsimp only [term]
  rw [integral_const_mul, integral_toReal (hS_m k).aemeasurable (ae_of_all _ fun ω ↦ hS_sub k ω ▸
      (tsum_le_tsum (g := fun _ ↦ (1 : ℝ≥0∞)) fun w ↦ by
        by_cases hE' : PointConfig.ofTuple (w.1 ∘ Fin.castAdd k) ∈ E <;> simp [hE']).trans_lt (by
          rw [tsum_one_distinctTuples_eq_descFactorial (m + k) (ω.finite_inter hΛb)]
          exact ENNReal.natCast_lt_top _)),
    hμ.2.2.2.2.2 (m + k) (hg_m k)]

/-- **Uniqueness of the `θ`-scaled $\mathrm{sine}_2$ point field**: any two probability measures
`μ₁, μ₂` on `PointConfig ℝ` satisfying `IsSine2PointField θ` are equal. -/
theorem eq_of_isSine2PointField {θ : ℝ} {μ₁ μ₂ : Measure (PointConfig ℝ)}
    (hμ₁ : IsSine2PointField θ μ₁) (hμ₂ : IsSine2PointField θ μ₂) :
    μ₁ = μ₂ := by
  have := hμ₁.isProbabilityMeasure
  have := hμ₂.isProbabilityMeasure
  refine eq_of_forall_map_window_eq fun Λ hΛb hΛm ↦ Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply (measurable_window_of_measurableSet hΛm) hE,
    Measure.map_apply (measurable_window_of_measurableSet hΛm) hE]
  let N (m : ℕ) : Set (PointConfig ℝ) :=
    {ω : PointConfig ℝ | (ω.pts ∩ Λ).ncard = m} ∩ PointConfig.window Λ ⁻¹' E
  have hNm (m : ℕ) : MeasurableSet (N m) :=
    (measurableSet_eq_fun (measurable_ncard_inter_of_isBounded hΛb hΛm) measurable_const).inter
      (measurable_window_of_measurableSet hΛm hE)
  have hNdisj : Pairwise (Disjoint on N) := fun _ _ hne ↦
    disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  rw [show PointConfig.window Λ ⁻¹' E = ⋃ m : ℕ, N m by
      ext ω; exact ⟨fun h ↦ mem_iUnion.mpr ⟨_, rfl, h⟩,
        fun h ↦ let ⟨_, _, h⟩ := mem_iUnion.mp h; h⟩,
    measure_iUnion hNdisj hNm, measure_iUnion hNdisj hNm]
  refine tsum_congr fun m ↦ (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ (N m))
    (measure_ne_top μ₂ (N m))).mp ?_
  change μ₁.real (N m) = μ₂.real (N m)
  rw [hμ₁.measureReal_ncard_inter_window_eq_tsum hΛb hΛm m hE,
    hμ₂.measureReal_ncard_inter_window_eq_tsum hΛb hΛm m hE]

end Sine2Uniqueness

end PaperLib.ProbabilityTheory

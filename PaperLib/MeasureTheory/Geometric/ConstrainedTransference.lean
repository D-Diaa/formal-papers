/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import PaperLib.MeasureTheory.Geometric.ConstrainedLinearForms

import PaperLib.MeasureTheory.Geometric.LinearFormsTransference
import PaperLib.MeasureTheory.Geometric.MassTransferenceTree

/-!
# Mass Transference Principle for Constrained Systems of Linear Forms

This module formalizes, under standard Lean axioms, the Mass Transference Principle on
`[0, 1]^{nm}` for constrained linear-form `limsup` sets `MeasureTheory.linFormConstrainedLimsupSet`
parameterized by an integer-pair constraint `P : (Fin m → ℤ) → (Fin n → ℤ) → Prop`, a linear
transformation `Φ : Matrix (Fin m) (Fin m) ℝ`, and an inhomogeneous shift `y : Fin m → ℝ`:

* Weighted Cantor-tree ball branching across multi-round Vitali plane grids in the divergent-ratio
  regime (`f(t) / t^{nm} → ∞` as `t → 0⁺`).
* Divergent-ratio generalized Hausdorff Mass Transference Principle showing
  `gaugeHausdorffMeasure f W = ⊤ = gaugeHausdorffMeasure f (Set.Icc 0 1)`.
* Lebesgue scaling invariance for constrained linear-form `limsup` sets via local doubling density.
* Unified monotonic-ratio Mass Transference Principle covering both monotone and antitone ratios
  `t ↦ f(t) / t^{nm}` on `(0, ∞)`.
* Concrete positive and negative gauge-Hausdorff witnesses.

## Main results

* `MeasureTheory.exists_weightedBallBranching_linFormConstrainedLimsupSet`: weighted Cantor-tree
  ball-branching across multi-round constrained Vitali families.
* `MeasureTheory.gaugeHausdorffMeasure_linFormConstrainedLimsupSet_eq_top_of_tendsto_div_atTop`,
  `MeasureTheory.gaugeHausdorffMeasure_linFormConstrainedLimsupSet_eq_of_tendsto_div_atTop`:
  divergent-ratio Mass Transference Principle for constrained systems of linear forms.
* `MeasureTheory.volume_linFormConstrainedLimsupSet_eq_one_of_le_mul`: Lebesgue scaling invariance
  under linear radius contraction.
* `MeasureTheory.gaugeHausdorffMeasure_linFormConstrainedLimsupSet_eq_of_monotoneOn_or_antitoneOn`:
  unified monotonic-ratio Mass Transference Principle for constrained linear forms.
* `MeasureTheory.gaugeHausdorffMeasure_linFormConstrainedLimsupSet_witness_top`,
  `MeasureTheory.gaugeHausdorffMeasure_linFormConstrainedLimsupSet_witness_false`: explicit
  positive and negative gauge-Hausdorff witnesses.

## References

* D. Allen and V. Beresnevich, *A mass transference principle for systems of linear forms and its
  applications*, Compositio Mathematica (2018). DOI: `10.1112/s0010437x18007121`.
* V. V. Beresnevich and S. L. Velani, *A Mass Transference Principle and the Duffin–Schaeffer
  conjecture for Hausdorff measures*, Annals of Mathematics (2006).
  DOI: `10.4007/annals.2006.164.971`.
* B. Wang and J. Wu, *Mass transference principle from rectangles to rectangles in Diophantine
  approximation*, Mathematische Annalen (2021). DOI: `10.1007/s00208-021-02187-6`.
* A. Fan, J. Schmeling, and S. Troubetzkoy, *A multifractal mass transference principle for Gibbs
  measures with applications to dynamical Diophantine approximation*, Proceedings of the London
  Mathematical Society (2013). DOI: `10.1112/plms/pdt005`.

## Tags

mass transference principle, systems of linear forms, constrained linear forms,
generalized Hausdorff measure, dimension function, Vitali covering, Cantor tree
-/

public section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

private abbrev CMat (n m : ℕ) := Fin n × Fin m → ℝ

/-! ### Weighted Cantor-Tree Branching Across Multi-Round Vitali Families -/

section ConstrainedTreeBranching

private noncomputable def cBallConst (n m : ℕ) : ℝ :=
  (2 : ℝ) ^ (m * (n - 1)) + 2 * (8 : ℝ) ^ (n * m) / constrainedVitaliConst n m

private lemma one_le_cBallConst {n m : ℕ} (hn : 1 ≤ n) : 1 ≤ cBallConst n m := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m * (n - 1)) := one_le_pow₀ (by norm_num)
  have h2 : 0 ≤ 2 * (8 : ℝ) ^ (n * m) / constrainedVitaliConst n m :=
    div_nonneg (by positivity) (constrainedVitaliConst_pos hn).le
  dsimp only [cBallConst]; linarith

private lemma rounds_big_card_le_one {n m T : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} {P : (Fin m → ℤ) → (Fin n → ℤ) → Prop} {Φ : Matrix (Fin m) (Fin m) ℝ}
    {y : Fin m → ℝ} {r : ℕ → ℝ} {c' z₀ : CMat n m} {r_L' ρ : ℝ} {Q_min : ℕ}
    {rounds : ℕ → Finset (ConstrainedVitaliBall n m)}
    (hrounds : IsConstrainedVitaliRoundFamily f P Φ y r c' r_L' Q_min r_L' T rounds)
    (pts_hit : (_ : ℕ) × ConstrainedVitaliBall n m → Finset (CMat n m))
    (hpts_sub : ∀ ub, pts_hit ub ⊆ ub.2.pts)
    (hpts_hit : ∀ ub, ∀ z ∈ pts_hit ub, (closedBall z ub.2.ρc ∩ ball z₀ ρ).Nonempty)
    (hrad_ρ : ∀ ub ∈ (Finset.range T).sigma rounds, (pts_hit ub).Nonempty → ub.2.ρc ≤ ρ) :
    (((Finset.range T).sigma rounds).filter fun ub ↦ (pts_hit ub).Nonempty ∧ ρ < ub.2.δg).card ≤
      1 := by
  classical
  let B_big := ((Finset.range T).sigma rounds).filter fun ub ↦ (pts_hit ub).Nonempty ∧ ρ < ub.2.δg
  have hpair : ∀ ub₁ ub₂, ub₁ ∈ B_big → ub₂ ∈ B_big → ub₁.1 ≤ ub₂.1 → ub₁ = ub₂ := by
    rintro ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ hub₁ hub₂ hle_u; by_contra hne
    obtain ⟨hb₁_all, ⟨z₁, hz₁⟩, hbig₁⟩ := Finset.mem_filter.mp hub₁
    obtain ⟨hb₂_all, ⟨z₂, hz₂⟩, hbig₂⟩ := Finset.mem_filter.mp hub₂
    obtain ⟨hu₁, hb₁_r⟩ := Finset.mem_sigma.mp hb₁_all; rw [Finset.mem_range] at hu₁
    obtain ⟨hu₂, hb₂_r⟩ := Finset.mem_sigma.mp hb₂_all; rw [Finset.mem_range] at hu₂
    have hρ₁ := hrad_ρ ⟨u₁, b₁⟩ hb₁_all ⟨z₁, hz₁⟩
    have hρ₂ := hrad_ρ ⟨u₂, b₂⟩ hb₂_all ⟨z₂, hz₂⟩
    have hz₁_p := hpts_sub ⟨u₁, b₁⟩ hz₁; have hz₂_p := hpts_sub ⟨u₂, b₂⟩ hz₂
    obtain ⟨v₁, hv₁B, hv₁V⟩ := hpts_hit ⟨u₁, b₁⟩ z₁ hz₁
    obtain ⟨v₂, hv₂B, hv₂V⟩ := hpts_hit ⟨u₂, b₂⟩ z₂ hz₂
    have hok₁ := hrounds.ball_resonant u₁ hu₁ b₁ hb₁_r
    have hok₂ := hrounds.ball_resonant u₂ hu₂ b₂ hb₂_r
    have hdz₁ : dist z₁ b₁.w ≤ b₁.δg / 2 := mem_closedBall.mp (hok₁.pts_mem z₁ hz₁_p).1
    have hdz₂ : dist z₂ b₂.w ≤ b₂.δg / 2 := mem_closedBall.mp (hok₂.pts_mem z₂ hz₂_p).1
    have hd1 : dist z₁ z₀ < b₁.ρc + ρ := (dist_triangle z₁ v₁ z₀).trans_lt (add_lt_add_of_le_of_lt
      (by simpa [dist_comm] using mem_closedBall.mp hv₁B) (mem_ball.mp hv₁V))
    have hd2 : dist z₀ z₂ < ρ + b₂.ρc := (dist_triangle z₀ v₂ z₂).trans_lt (add_lt_add_of_lt_of_le
      (by simpa [dist_comm] using mem_ball.mp hv₂V) (mem_closedBall.mp hv₂B))
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hρc1 : b₁.ρc ≤ b₁.δg / 14 := by nlinarith [hok₁.ρc_le_δg, hok₁.ρc_pos]
    have hρc2 : b₂.ρc ≤ b₂.δg / 14 := by nlinarith [hok₂.ρc_le_δg, hok₂.ρc_pos]
    change u₁ ≤ u₂ at hle_u; change ρ < b₁.δg at hbig₁; change ρ < b₂.δg at hbig₂
    rcases hle_u.lt_or_eq with hlt_u | rfl
    · have hz₁_in : z₁ ∈ closedBall b₂.w (4 * b₂.δg) := mem_closedBall.mpr <| by
        linarith [dist_triangle z₁ z₀ b₂.w, dist_triangle z₀ z₂ b₂.w]
      exact (hok₂.closed_ball_subset hz₁_in).2
        (mem_constrainedRoundExcl_iff.mpr
          ⟨u₁, hlt_u, b₁, hb₁_r, z₁, hz₁_p, mem_closedBall_self (by linarith [hok₁.ρc_pos])⟩)
    · have hdisj_b :=
        hrounds.pairwise_disjoint u₁ hu₁ hb₁_r hb₂_r fun hb ↦ hne (congrArg (Sigma.mk u₁) hb)
      dsimp only [Function.onFun] at hdisj_b
      have hdist_w : dist b₁.w b₂.w < 4 * max b₁.δg b₂.δg := by
        have hm1 := le_max_left b₁.δg b₂.δg; have hm2 := le_max_right b₁.δg b₂.δg
        linarith [dist_triangle b₁.w z₁ b₂.w, dist_triangle z₁ z₀ b₂.w,
          dist_triangle z₀ z₂ b₂.w, dist_comm b₁.w z₁]
      rcases le_total b₁.δg b₂.δg with hle | hge
      · exact disjoint_left.mp hdisj_b (mem_closedBall_self (by linarith [hok₁.δg_pos]))
          (mem_closedBall.mpr (by simpa [max_eq_right hle] using hdist_w.le))
      · exact disjoint_left.mp hdisj_b
          (mem_closedBall.mpr (by rw [dist_comm]; simpa [max_eq_left hge] using hdist_w.le))
          (mem_closedBall_self (by linarith [hok₂.δg_pos]))
  exact Finset.card_le_one.mpr fun ub₁ hub₁ ub₂ hub₂ ↦ (le_total ub₁.1 ub₂.1).elim
    (hpair ub₁ ub₂ hub₁ hub₂) fun hge ↦ (hpair ub₂ ub₁ hub₂ hub₁ hge).symm

private lemma rounds_big_small_bound {n m T : ℕ} (hn : 1 ≤ n)
    {f g : ℝ → ℝ} (hf : IsDimensionFunction f) (hg : IsDimensionFunction g)
    (hg_eq : ∀ t : ℝ, 0 < t → g t = t ^ (-((m * (n - 1) : ℕ) : ℝ)) * f t)
    {P : (Fin m → ℤ) → (Fin n → ℤ) → Prop} {Φ : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ}
    {r : ℕ → ℝ} {c' z₀ : CMat n m} {r_L' ρ : ℝ} (hρ : 0 < ρ) {Q_min : ℕ}
    {rounds : ℕ → Finset (ConstrainedVitaliBall n m)}
    (hrounds : IsConstrainedVitaliRoundFamily f P Φ y r c' r_L' Q_min r_L' T rounds)
    (pts_hit : (_ : ℕ) × ConstrainedVitaliBall n m → Finset (CMat n m))
    (hpts_sub : ∀ ub, pts_hit ub ⊆ ub.2.pts)
    (hpts_hit : ∀ ub, ∀ z ∈ pts_hit ub, (closedBall z ub.2.ρc ∩ ball z₀ ρ).Nonempty)
    (hrad_ρ : ∀ ub ∈ (Finset.range T).sigma rounds, (pts_hit ub).Nonempty → ub.2.ρc ≤ ρ) :
    ∑ ub ∈ (Finset.range T).sigma rounds, ((pts_hit ub).card : ℝ) * f ub.2.ρc ≤
      (2 : ℝ) ^ (m * (n - 1)) * f ρ + (T : ℝ) * ((2 : ℝ) ^ (n * m) * ρ ^ (n * m)) := by
  classical
  let B_all := (Finset.range T).sigma rounds
  let w_hit (ub : (_ : ℕ) × ConstrainedVitaliBall n m) : ℝ := ((pts_hit ub).card : ℝ) * f ub.2.ρc
  let B_big := B_all.filter fun ub ↦ (pts_hit ub).Nonempty ∧ ρ < ub.2.δg
  let B_sm := B_all.filter fun ub ↦ (pts_hit ub).Nonempty ∧ ub.2.δg ≤ ρ
  have hsplit_B : ∑ ub ∈ B_all, w_hit ub = ∑ ub ∈ B_big, w_hit ub + ∑ ub ∈ B_sm, w_hit ub := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ h1.not_ge h2)]
    refine (Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) fun ub hub hnot ↦ ?_).symm
    by_cases hne : (pts_hit ub).Nonempty
    · exact (lt_or_ge ρ ub.2.δg).elim
        (fun h ↦ absurd (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hub, hne, h⟩)) hnot)
        (fun h ↦ absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hub, hne, h⟩)) hnot)
    · simp [w_hit, Finset.not_nonempty_iff_eq_empty.mp hne]
  have hbig_card := rounds_big_card_le_one hn hrounds pts_hit hpts_sub hpts_hit hrad_ρ
  have hbig_le : ∑ ub ∈ B_big, w_hit ub ≤ (2 : ℝ) ^ (m * (n - 1)) * f ρ := by
    refine (Finset.sum_le_card_nsmul B_big w_hit ((2 : ℝ) ^ (m * (n - 1)) * f ρ)
      fun ub hub ↦ ?_).trans ?_
    · obtain ⟨hb_all, hne_ub, _⟩ := Finset.mem_filter.mp hub
      obtain ⟨hu, hb_r⟩ := Finset.mem_sigma.mp hb_all; rw [Finset.mem_range] at hu
      have hbok := hrounds.ball_resonant ub.1 hu ub.2 hb_r
      have hρc_le := hrad_ρ ub hb_all hne_ub
      have hcard := hbok.pts_card_meet_le z₀ ρ (pts_hit ub) hρc_le (hpts_sub ub) (hpts_hit ub)
      have hg_mono := hg.monotoneOn (mem_Ioi.mpr hbok.ρc_pos) (mem_Ioi.mpr hρ) hρc_le
      have hp : ub.2.ρc ^ (m * (n - 1)) ≠ 0 := (pow_pos hbok.ρc_pos _).ne'
      calc w_hit ub
          ≤ (2 * ρ / ub.2.ρc) ^ (m * (n - 1)) * (ub.2.ρc ^ (m * (n - 1)) * g ub.2.ρc) := by
            rw [← eq_pow_mul_of_rpow_neg_natCast hbok.ρc_pos (hg_eq _ hbok.ρc_pos)]
            exact mul_le_mul_of_nonneg_right hcard (hf.pos hbok.ρc_pos).le
        _ = (2 : ℝ) ^ (m * (n - 1)) * (ρ ^ (m * (n - 1)) * g ub.2.ρc) := by
            rw [div_pow, mul_pow]; field_simp [hp]
        _ ≤ (2 : ℝ) ^ (m * (n - 1)) * (ρ ^ (m * (n - 1)) * g ρ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_mono (pow_pos hρ _).le)
              (by positivity)
        _ = (2 : ℝ) ^ (m * (n - 1)) * f ρ := by
            rw [← eq_pow_mul_of_rpow_neg_natCast hρ (hg_eq _ hρ)]
    · rw [nsmul_eq_mul]; exact mul_le_of_le_one_left
        (mul_nonneg (by positivity) (hf.pos hρ).le) (by exact_mod_cast hbig_card)
  have hsm_le : ∑ ub ∈ B_sm, w_hit ub ≤ (T : ℝ) * ((2 : ℝ) ^ (n * m) * ρ ^ (n * m)) := by
    let S_u (u : ℕ) := (rounds u).filter fun b ↦ (pts_hit ⟨u, b⟩).Nonempty ∧ b.δg ≤ ρ
    have heq : B_sm = (Finset.range T).sigma S_u := by
      ext ⟨u, b⟩; simp [B_sm, B_all, S_u, Finset.mem_sigma, and_assoc]
    rw [heq, Finset.sum_sigma]
    have hround_sm : ∀ u ∈ Finset.range T, ∑ b ∈ S_u u, w_hit ⟨u, b⟩ ≤
        (2 : ℝ) ^ (n * m) * ρ ^ (n * m) := fun u hu ↦ by
      have huT := Finset.mem_range.mp hu
      have h1 : ∑ b ∈ S_u u, w_hit ⟨u, b⟩ ≤ ∑ b ∈ S_u u, b.δg ^ (n * m) :=
        Finset.sum_le_sum fun b hb ↦ by
          have hbok := hrounds.ball_resonant u huT b (Finset.mem_of_mem_filter b hb)
          have hcl : ((pts_hit ⟨u, b⟩).card : ℝ) ≤ b.pts.card := by
            exact_mod_cast Finset.card_le_card (hpts_sub ⟨u, b⟩)
          exact (mul_le_mul_of_nonneg_right hcl (hf.pos hbok.ρc_pos).le).trans hbok.pts_weight_le
      have hsum8 : ∑ b ∈ S_u u, (2 * (4 * b.δg)) ^ (n * m) ≤ (16 * ρ) ^ (n * m) :=
        sum_pow_le_of_pairwiseDisjoint_closedBall (U := closedBall z₀ (8 * ρ))
          (fun b hb ↦ by
            linarith [(hrounds.ball_resonant u huT b (Finset.mem_of_mem_filter b hb)).δg_pos])
          ((hrounds.pairwise_disjoint u huT).subset
            (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
          (fun b hb x hx ↦ by
            obtain ⟨hb_r, hne_ub, hδg_le⟩ := Finset.mem_filter.mp hb
            have hρc_le := hrad_ρ ⟨u, b⟩ (Finset.mem_sigma.mpr ⟨hu, hb_r⟩) hne_ub
            obtain ⟨z, hz⟩ := hne_ub; have hz_p := hpts_sub ⟨u, b⟩ hz
            obtain ⟨v, hvB, hvV⟩ := hpts_hit ⟨u, b⟩ z hz
            have hdz := mem_closedBall.mp ((hrounds.ball_resonant u huT b hb_r).pts_mem z hz_p).1
            rw [mem_closedBall] at hx hvB ⊢; rw [mem_ball] at hvV; change dist v z ≤ b.ρc at hvB
            linarith [dist_triangle x b.w z₀, dist_triangle b.w z z₀,
              dist_triangle z v z₀, dist_comm b.w z, dist_comm z v])
          (by
            rw [volume_closedBall_linFormMatrix z₀ (by positivity),
              show 2 * (8 * ρ) = 16 * ρ by ring])
          (by positivity)
      have h8 : (8 : ℝ) ^ (n * m) * ∑ b ∈ S_u u, b.δg ^ (n * m) ≤
          (8 : ℝ) ^ (n * m) * ((2 : ℝ) ^ (n * m) * ρ ^ (n * m)) := by
        rw [Finset.mul_sum]
        refine (Finset.sum_congr rfl fun b _ ↦ by
          rw [← mul_pow, show (8 : ℝ) * b.δg = 2 * (4 * b.δg) by ring]).trans_le ?_
        exact hsum8.trans_eq (by rw [show (16 * ρ : ℝ) = 8 * (2 * ρ) by ring, mul_pow, mul_pow])
      exact h1.trans (le_of_mul_le_mul_left h8 (by positivity))
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hround_sm
  rw [hsplit_B]; linarith

private noncomputable def mkChildTuple {n m : ℕ} (f : ℝ → ℝ) (S_tot w : ℝ)
    (p : (_ : (_ : ℕ) × ConstrainedVitaliBall n m) × CMat n m) : CMat n m × ℝ × ℝ :=
  (p.2, p.1.2.ρc, f p.1.2.ρc / S_tot * w)

@[simp]
private lemma mkChildTuple_fst {n m : ℕ} (f : ℝ → ℝ) (S_tot w : ℝ)
    (p : (_ : (_ : ℕ) × ConstrainedVitaliBall n m) × CMat n m) :
    (mkChildTuple f S_tot w p).1 = p.2 := rfl

@[simp]
private lemma mkChildTuple_snd_fst {n m : ℕ} (f : ℝ → ℝ) (S_tot w : ℝ)
    (p : (_ : (_ : ℕ) × ConstrainedVitaliBall n m) × CMat n m) :
    (mkChildTuple f S_tot w p).2.1 = p.1.2.ρc := rfl

@[simp]
private lemma mkChildTuple_snd_snd {n m : ℕ} (f : ℝ → ℝ) (S_tot w : ℝ)
    (p : (_ : (_ : ℕ) × ConstrainedVitaliBall n m) × CMat n m) :
    (mkChildTuple f S_tot w p).2.2 = f p.1.2.ρc / S_tot * w := rfl

private lemma map_snd_snd_mkChildTuple_sum {n m : ℕ} (f : ℝ → ℝ) (S_tot w : ℝ)
    (L : List ((_ : (_ : ℕ) × ConstrainedVitaliBall n m) × CMat n m)) :
    ((L.map (mkChildTuple f S_tot w)).map fun ch ↦ ch.2.2).sum =
      (L.map fun p ↦ f p.1.2.ρc).sum * (w / S_tot) := by
  rw [List.map_map, ← List.sum_map_mul_right]
  congr 1; exact List.map_congr_left fun p _ ↦ by simp only [Function.comp_apply,
    mkChildTuple_snd_snd, div_mul_eq_mul_div, mul_div_assoc]

private lemma rounds_idx_disjoint {n m T : ℕ} {f : ℝ → ℝ}
    {P : (Fin m → ℤ) → (Fin n → ℤ) → Prop} {Φ : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ}
    {r : ℕ → ℝ} {c' : CMat n m} {r_L' : ℝ} {Q_min : ℕ}
    {rounds : ℕ → Finset (ConstrainedVitaliBall n m)}
    (hrounds : IsConstrainedVitaliRoundFamily f P Φ y r c' r_L' Q_min r_L' T rounds) :
    (((Finset.range T).sigma rounds).sigma fun ub ↦ ub.2.pts :
      Set ((_ : (_ : ℕ) × ConstrainedVitaliBall n m) × CMat n m)).PairwiseDisjoint
      (fun p ↦ closedBall p.2 (3 * p.1.2.ρc)) := by
  intro p₁ hp₁ p₂ hp₂ hne; dsimp only [Function.onFun]
  obtain ⟨hp₁B, hz₁⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hp₁)
  obtain ⟨hu₁, hb₁⟩ := Finset.mem_sigma.mp hp₁B; rw [Finset.mem_range] at hu₁
  obtain ⟨hp₂B, hz₂⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hp₂)
  obtain ⟨hu₂, hb₂⟩ := Finset.mem_sigma.mp hp₂B; rw [Finset.mem_range] at hu₂
  have hok₁ := hrounds.ball_resonant p₁.1.1 hu₁ p₁.1.2 hb₁
  have hok₂ := hrounds.ball_resonant p₂.1.1 hu₂ p₂.1.2 hb₂
  rcases lt_trichotomy p₁.1.1 p₂.1.1 with hlt | heq_u | hgt
  · refine disjoint_left.mpr fun x hx₁ hx₂ ↦
      (hok₂.closed_ball_subset ((hok₂.pts_mem p₂.2 hz₂).2.1 hx₂)).2 ?_
    exact mem_constrainedRoundExcl_iff.mpr ⟨p₁.1.1, hlt, p₁.1.2, hb₁, p₁.2, hz₁, hx₁⟩
  · by_cases heq_b : p₁.1.2 = p₂.1.2
    · have hne_z : p₁.2 ≠ p₂.2 := fun hz ↦
        hne (Sigma.ext (Sigma.ext heq_u (heq_of_eq heq_b)) (heq_of_eq hz))
      have hd := hok₁.pts_disjoint hz₁ (heq_b ▸ hz₂) hne_z
      dsimp only [Function.onFun] at hd; rwa [← heq_b]
    · exact (hrounds.pairwise_disjoint p₁.1.1 hu₁ hb₁ (heq_u ▸ hb₂) heq_b).mono
        (hok₁.pts_mem p₁.2 hz₁).2.1 (hok₂.pts_mem p₂.2 hz₂).2.1
  · refine disjoint_left.mpr fun x hx₁ hx₂ ↦
      (hok₁.closed_ball_subset ((hok₁.pts_mem p₁.2 hz₁).2.1 hx₁)).2 ?_
    exact mem_constrainedRoundExcl_iff.mpr ⟨p₂.1.1, hgt, p₂.1.2, hb₂, p₂.2, hz₂, hx₂⟩

private lemma rounds_children_hit_bound {n m T : ℕ} (hn : 1 ≤ n)
    {f g : ℝ → ℝ} (hf : IsDimensionFunction f) (hg : IsDimensionFunction g)
    (hg_eq : ∀ t : ℝ, 0 < t → g t = t ^ (-((m * (n - 1) : ℕ) : ℝ)) * f t)
    (hanti : AntitoneOn (fun t : ℝ ↦ f t / t ^ ((n * m : ℕ) : ℝ)) (Ioi 0))
    {P : (Fin m → ℤ) → (Fin n → ℤ) → Prop} {Φ : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ}
    {r : ℕ → ℝ} {c' z₀ : CMat n m} {r_L ρ w A S_tot : ℝ} {Q_min : ℕ}
    (hr_L : 0 < r_L) (hρ : 0 < ρ) (hρ_lt : ρ < r_L) (hw : 0 < w) (hS_pos : 0 < S_tot)
    (hratio_A : w / S_tot ≤ A)
    (hT_ub : (T : ℝ) ≤
      2 * (4 : ℝ) ^ (n * m) * (f r_L / r_L ^ (n * m)) / constrainedVitaliConst n m)
    {rounds : ℕ → Finset (ConstrainedVitaliBall n m)}
    (hrounds : IsConstrainedVitaliRoundFamily f P Φ y r c' (r_L / 4) Q_min (r_L / 4) T rounds)
    {L_idx : List ((_ : (_ : ℕ) × ConstrainedVitaliBall n m) × CMat n m)} (hL_nd : L_idx.Nodup)
    (hL_mem : ∀ p, p ∈ L_idx ↔ p ∈ (((Finset.range T).sigma rounds).sigma fun ub ↦ ub.2.pts))
    {S : List (CMat n m × ℝ × ℝ)} (hS_sub : S.Sublist (L_idx.map (mkChildTuple f S_tot w)))
    (hS_len : 2 ≤ S.length)
    (hS_meet : ∀ ch ∈ S, (closedBall ch.1 ch.2.1 ∩ ball z₀ ρ).Nonempty) :
    (S.map fun ch ↦ ch.2.2).sum ≤ A * cBallConst n m * f ρ := by
  classical
  -- Step 1: Pull back `S` to a duplicate-free index sublist `L'` inside the hitting set `P_hit`.
  have hc_pos : 0 < constrainedVitaliConst n m := constrainedVitaliConst_pos hn
  have hdisj_Idx := rounds_idx_disjoint hrounds
  obtain ⟨L', hL'_sub, rfl⟩ := List.sublist_map_iff.mp hS_sub
  have hL'_nd : L'.Nodup := hL_nd.sublist hL'_sub
  have hL'_len : 2 ≤ L'.length := by simpa using hS_len
  let Idx := ((Finset.range T).sigma rounds).sigma fun ub ↦ ub.2.pts
  let P_hit := Idx.filter fun p ↦ (closedBall p.2 p.1.2.ρc ∩ ball z₀ ρ).Nonempty
  have hL'_sub_P : L'.toFinset ⊆ P_hit := fun p hp ↦ by
    have hpL' := List.mem_toFinset.mp hp
    have hpI : p ∈ Idx := (hL_mem p).mp (hL'_sub.subset hpL')
    have hm_p := hS_meet (mkChildTuple f S_tot w p)
      (List.mem_map_of_mem (f := mkChildTuple f S_tot w) hpL')
    exact Finset.mem_filter.mpr ⟨hpI, by simpa using hm_p⟩
  have hcard2 : 2 ≤ P_hit.card :=
    (hL'_len.trans_eq (List.toFinset_card_of_nodup hL'_nd).symm).trans
      (Finset.card_le_card hL'_sub_P)
  -- Step 2: Halo disjointness across `|P_hit| ≥ 2` forces every hitting child radius `ρc ≤ ρ`.
  have hrad_le_ρ : ∀ p ∈ P_hit, p.1.2.ρc ≤ ρ := fun p hp ↦ by
    by_contra hgt; push Not at hgt
    obtain ⟨hpI, v, hvB, hvV⟩ := Finset.mem_filter.mp hp
    obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < P_hit.card)
    obtain ⟨q, hqP, hqp⟩ : ∃ q ∈ P_hit, q ≠ p := (em (p₁ = p)).elim
      (fun h1 ↦ ⟨p₂, hp₂, fun h2 ↦ hp₁₂ (h1.trans h2.symm)⟩) fun h1 ↦ ⟨p₁, hp₁, h1⟩
    obtain ⟨hqI, xq, hxqB, hxqV⟩ := Finset.mem_filter.mp hqP
    obtain ⟨hqB, _⟩ := Finset.mem_sigma.mp hqI
    obtain ⟨huq, hbq⟩ := Finset.mem_sigma.mp hqB; rw [Finset.mem_range] at huq
    have hrq := (hrounds.ball_resonant q.1.1 huq q.1.2 hbq).ρc_pos
    have hx_in : xq ∈ closedBall p.2 (3 * p.1.2.ρc) := mem_closedBall.mpr <| by
      rw [mem_ball] at hvV hxqV; rw [mem_closedBall] at hvB
      linarith [dist_triangle xq z₀ p.2, dist_triangle z₀ v p.2, dist_comm z₀ v]
    have hd := hdisj_Idx hpI hqI hqp.symm; dsimp only [Function.onFun] at hd
    exact disjoint_left.mp hd hx_in (closedBall_subset_closedBall (by linarith) hxqB)
  -- Step 3: Bound the child-weight sum via `P_hit` and the big/small Vitali ball decomposition.
  have hS_le_Phit : ((L'.map (mkChildTuple f S_tot w)).map fun ch ↦ ch.2.2).sum ≤
      (w / S_tot) * ∑ p ∈ P_hit, f p.1.2.ρc := by
    rw [map_snd_snd_mkChildTuple_sum, ← List.sum_toFinset _ hL'_nd, mul_comm]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hL'_sub_P ?_)
      (div_pos hw hS_pos).le
    intro p hp _
    obtain ⟨hpB, _⟩ := Finset.mem_sigma.mp (Finset.mem_of_mem_filter p hp)
    obtain ⟨hu, hb⟩ := Finset.mem_sigma.mp hpB; rw [Finset.mem_range] at hu
    exact (hf.pos (hrounds.ball_resonant p.1.1 hu p.1.2 hb).ρc_pos).le
  let pts_hit (ub : (_ : ℕ) × ConstrainedVitaliBall n m) :=
    ub.2.pts.filter fun z ↦ (closedBall z ub.2.ρc ∩ ball z₀ ρ).Nonempty
  have hPhit_eq : ∑ p ∈ P_hit, f p.1.2.ρc =
      ∑ ub ∈ (Finset.range T).sigma rounds, ((pts_hit ub).card : ℝ) * f ub.2.ρc := by
    have heq : P_hit = ((Finset.range T).sigma rounds).sigma pts_hit := by
      ext ⟨ub, z⟩; simp [P_hit, Idx, pts_hit, Finset.mem_sigma, and_assoc]
    rw [heq, Finset.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_const, nsmul_eq_mul]
  have hPhit_ub : ∑ p ∈ P_hit, f p.1.2.ρc ≤ cBallConst n m * f ρ := by
    have h1 := rounds_big_small_bound hn hf hg hg_eq hρ hrounds pts_hit
      (fun _ ↦ Finset.filter_subset _ _) (fun _ _ hz ↦ (Finset.mem_filter.mp hz).2)
      fun ub hub ⟨z, hz⟩ ↦ hrad_le_ρ ⟨ub, z⟩ (Finset.mem_filter.mpr
        ⟨Finset.mem_sigma.mpr ⟨hub, (Finset.mem_filter.mp hz).1⟩, (Finset.mem_filter.mp hz).2⟩)
    have hanti_step : (f r_L / r_L ^ (n * m)) * ρ ^ (n * m) ≤ f ρ := by
      have h := hanti (mem_Ioi.mpr hρ) (mem_Ioi.mpr hr_L) hρ_lt.le
      simp only [Real.rpow_natCast] at h
      simpa [div_mul_cancel₀ _ (pow_pos hρ _).ne'] using
        mul_le_mul_of_nonneg_right h (pow_pos hρ (n * m)).le
    have hsm_bound : (T : ℝ) * ((2 : ℝ) ^ (n * m) * ρ ^ (n * m)) ≤
        (2 * (8 : ℝ) ^ (n * m) / constrainedVitaliConst n m) * f ρ :=
      calc (T : ℝ) * ((2 : ℝ) ^ (n * m) * ρ ^ (n * m))
          ≤ (2 * (4 : ℝ) ^ (n * m) * (f r_L / r_L ^ (n * m)) / constrainedVitaliConst n m) *
              ((2 : ℝ) ^ (n * m) * ρ ^ (n * m)) := mul_le_mul_of_nonneg_right hT_ub (by positivity)
        _ = (2 * (8 : ℝ) ^ (n * m) / constrainedVitaliConst n m) *
              ((f r_L / r_L ^ (n * m)) * ρ ^ (n * m)) := by
            rw [show (8 : ℝ) ^ (n * m) = (4 : ℝ) ^ (n * m) * (2 : ℝ) ^ (n * m) by
              rw [← mul_pow]; norm_num]; ring
        _ ≤ (2 * (8 : ℝ) ^ (n * m) / constrainedVitaliConst n m) * f ρ :=
            mul_le_mul_of_nonneg_left hanti_step (div_nonneg (by positivity) hc_pos.le)
    have hcb : (2 : ℝ) ^ (m * (n - 1)) * f ρ +
        (2 * (8 : ℝ) ^ (n * m) / constrainedVitaliConst n m) * f ρ = cBallConst n m * f ρ := by
      dsimp only [cBallConst]; ring
    exact hPhit_eq.trans_le (h1.trans ((add_le_add_right hsm_bound _).trans_eq hcb))
  have hcBf_nn : 0 ≤ cBallConst n m * f ρ :=
    (mul_pos (zero_lt_one.trans_le (one_le_cBallConst hn)) (hf.pos hρ)).le
  refine hS_le_Phit.trans ((mul_le_mul_of_nonneg_left hPhit_ub (div_pos hw hS_pos).le).trans ?_)
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hratio_A hcBf_nn

private lemma rounds_children_branch {n m T : ℕ} (hn : 1 ≤ n)
    {f g : ℝ → ℝ} (hf : IsDimensionFunction f) (hg : IsDimensionFunction g)
    (hg_eq : ∀ t : ℝ, 0 < t → g t = t ^ (-((m * (n - 1) : ℕ) : ℝ)) * f t)
    (hanti : AntitoneOn (fun t : ℝ ↦ f t / t ^ ((n * m : ℕ) : ℝ)) (Ioi 0))
    {P : (Fin m → ℤ) → (Fin n → ℤ) → Prop} {Φ : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ}
    {r : ℕ → ℝ} {c_L c' : CMat n m} {r_L w A : ℝ} {Q_min : ℕ}
    (hc'_Icc : closedBall c' (r_L / 4) ⊆ Icc 0 1)
    (hc'_sub : closedBall c' (r_L / 4) ⊆ closedBall c_L (r_L / 2))
    (hr_L : 0 < r_L) (hw : 0 < w) (hA : 0 < A) (hw_le : w ≤ A * f r_L) (hT : 1 ≤ T)
    (hT_lb : f r_L ≤ (T : ℝ) * (constrainedVitaliConst n m * (r_L / 4) ^ (n * m)))
    (hT_ub : (T : ℝ) ≤
      2 * (4 : ℝ) ^ (n * m) * (f r_L / r_L ^ (n * m)) / constrainedVitaliConst n m)
    {rounds : ℕ → Finset (ConstrainedVitaliBall n m)}
    (hrounds : IsConstrainedVitaliRoundFamily f P Φ y r c' (r_L / 4) Q_min (r_L / 4) T rounds) :
    ∃ children : List (CMat n m × ℝ × ℝ), children ≠ [] ∧
      (∀ ch ∈ children, ch.1 ∈ Icc 0 1 ∧ 0 < ch.2.1 ∧ ch.2.1 ≤ r_L / 4 ∧
        0 < ch.2.2 ∧ ch.2.2 ≤ A * f ch.2.1 ∧ closedBall ch.1 ch.2.1 ⊆ closedBall c_L r_L ∧
        closedBall ch.1 ch.2.1 ⊆ ⋃ (q : Fin n → ℤ) (_ : max 1 Q_min ≤ linFormSupNorm q),
          linFormConstrainedResonantSet n m P Φ y q (r (linFormSupNorm q))) ∧
      (children.map fun ch ↦ ch.2.2).sum = w ∧
      (∀ (z₀ : CMat n m) (ρ : ℝ) (S : List (CMat n m × ℝ × ℝ)),
        0 < ρ → ρ < r_L → S.Sublist children → 2 ≤ S.length →
        (∀ ch ∈ S, (closedBall ch.1 ch.2.1 ∩ ball z₀ ρ).Nonempty) →
        (S.map fun ch ↦ ch.2.2).sum ≤ A * cBallConst n m * f ρ) := by
  classical
  -- Step 1: Aggregate total raw weight `S_tot ≥ f r_L` and enumerate all child indices `L_idx`.
  have hc_pos : 0 < constrainedVitaliConst n m := constrainedVitaliConst_pos hn
  let B_all := (Finset.range T).sigma rounds
  let Idx := B_all.sigma fun ub ↦ ub.2.pts
  let S_tot : ℝ := ∑ ub ∈ B_all, (ub.2.pts.card : ℝ) * f ub.2.ρc
  have hS_eq_sum : ∑ p ∈ Idx, f p.1.2.ρc = S_tot := by
    dsimp only [Idx, S_tot]; rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_const, nsmul_eq_mul]
  have hS_ge : f r_L ≤ S_tot := hT_lb.trans <| by
    dsimp only [S_tot, B_all]; rw [Finset.sum_sigma]
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum fun u hu ↦ hrounds.sum_weight_ge u (Finset.mem_range.mp hu)
  have hS_pos : 0 < S_tot := (hf.pos hr_L).trans_le hS_ge
  have hratio_A : w / S_tot ≤ A :=
    (div_le_iff₀ hS_pos).mpr (hw_le.trans (mul_le_mul_of_nonneg_left hS_ge hA.le))
  obtain ⟨L_idx, hL_nd, hL_mem, hL_sum⟩ :
      ∃ L : List ((_ : (_ : ℕ) × ConstrainedVitaliBall n m) × CMat n m),
        L.Nodup ∧ (∀ p, p ∈ L ↔ p ∈ Idx) ∧ (L.map fun p ↦ f p.1.2.ρc).sum = S_tot :=
    ⟨Idx.toList, Idx.nodup_toList, fun _ ↦ Finset.mem_toList,
      (List.sum_toFinset _ Idx.nodup_toList).symm.trans
        (by rw [Finset.toList_toFinset]; exact hS_eq_sum)⟩
  -- Step 2: Verify nonemptiness, child invariants, weight conservation, and ball-hit bounds.
  refine ⟨L_idx.map (mkChildTuple f S_tot w), ?_, ?_, ?_, ?_⟩
  · have hpos_sum := (mul_pos hc_pos (pow_pos (by positivity : 0 < r_L / 4) _)).trans_le
      (hrounds.sum_weight_ge 0 hT)
    obtain ⟨b₀, hb₀⟩ : (rounds 0).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦ by
      rw [he, Finset.sum_empty] at hpos_sum; linarith
    obtain ⟨z₀, hz₀⟩ := (hrounds.ball_resonant 0 hT b₀ hb₀).pts_nonempty
    have hmem0 : ⟨⟨0, b₀⟩, z₀⟩ ∈ L_idx := (hL_mem _).mpr
      (Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hT, hb₀⟩, hz₀⟩)
    exact List.ne_nil_of_mem (List.mem_map_of_mem hmem0)
  · intro ch hch; rcases List.mem_map.mp hch with ⟨p, hpL, rfl⟩
    obtain ⟨hpB, hz⟩ := Finset.mem_sigma.mp ((hL_mem p).mp hpL)
    obtain ⟨hu, hb⟩ := Finset.mem_sigma.mp hpB; rw [Finset.mem_range] at hu
    have hbok := hrounds.ball_resonant p.1.1 hu p.1.2 hb
    obtain ⟨-, hsub3, hres⟩ := hbok.pts_mem p.2 hz
    have hsub_c' : closedBall p.2 p.1.2.ρc ⊆ closedBall c' (r_L / 4) :=
      ((closedBall_subset_closedBall (by linarith [hbok.ρc_pos])).trans hsub3).trans
        (hbok.closed_ball_subset.trans (sdiff_subset.trans (ball_subset_closedBall.trans
          (closedBall_subset_closedBall (by linarith)))))
    have hρc_le : p.1.2.ρc ≤ r_L / 4 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact (by nlinarith [hbok.ρc_le_δg, hbok.ρc_pos] : p.1.2.ρc ≤ p.1.2.δg).trans hbok.δg_le
    simp only [mkChildTuple_fst, mkChildTuple_snd_fst, mkChildTuple_snd_snd]
    refine ⟨hc'_Icc (hsub_c' (mem_closedBall_self hbok.ρc_pos.le)), hbok.ρc_pos, hρc_le,
      mul_pos (div_pos (hf.pos hbok.ρc_pos) hS_pos) hw, ?_,
      hsub_c'.trans (hc'_sub.trans (closedBall_subset_closedBall (by linarith))),
      hres.trans (subset_iUnion₂_of_subset p.1.2.q hbok.sup_norm_ge Subset.rfl)⟩
    rw [show f p.1.2.ρc / S_tot * w = (w / S_tot) * f p.1.2.ρc by ring]
    exact mul_le_mul_of_nonneg_right hratio_A (hf.pos hbok.ρc_pos).le
  · rw [map_snd_snd_mkChildTuple_sum, hL_sum, mul_div_cancel₀ _ hS_pos.ne']
  · intro z₀ ρ S hρ hρ_lt hS_sub hS_len hS_meet
    exact rounds_children_hit_bound hn hf hg hg_eq hanti hr_L hρ hρ_lt hw hS_pos hratio_A hT_ub
      hrounds hL_nd hL_mem hS_sub hS_len hS_meet

/-- Weighted Cantor-tree ball-branching property for constrained linear forms in the divergent-ratio
regime: there exist constants `C_ball ≥ 1` and `ρmax > 0` such that every parent closed ball
`closedBall c_L r_L` centered in `[0, 1]^{nm}` with `0 < r_L ≤ ρmax` and weight `0 < w ≤ A * f r_L`
admits a nonempty finite child family inside constrained resonant shells `|q|_∞ ≥ max 1 Q_min`
conserving weight `w` and obeying the cross-scale ball-intersection bound `A * C_ball * f ρ`. -/
theorem exists_weightedBallBranching_linFormConstrainedLimsupSet {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) {f : ℝ → ℝ} (hf : IsDimensionFunction f)
    (hg : IsDimensionFunction (fun t : ℝ ↦ t ^ (-((m * (n - 1) : ℕ) : ℝ)) * f t))
    (hanti : AntitoneOn (fun t : ℝ ↦ f t / t ^ ((n * m : ℕ) : ℝ)) (Set.Ioi 0))
    (hdiv : Filter.Tendsto (fun t : ℝ ↦ f t / t ^ ((n * m : ℕ) : ℝ)) (𝓝[>] 0) Filter.atTop)
    (P : (Fin m → ℤ) → (Fin n → ℤ) → Prop) (Φ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    {r : ℕ → ℝ} (hr : ∀ q : ℕ, 0 ≤ r q)
    (hr_tend : Filter.Tendsto (fun q : ℕ ↦ r q / (q : ℝ)) Filter.atTop (𝓝 0))
    (hfull : volume (linFormConstrainedLimsupSet n m P Φ y fun q ↦
      if r q = 0 then 0 else
        (q : ℝ) * ((r q / q) ^ (-((m * (n - 1) : ℕ) : ℝ)) * f (r q / q)) ^ ((1 : ℝ) / m)) = 1) :
    ∃ C_ball ≥ (1 : ℝ), ∃ ρmax > 0, ∀ (c_L : Fin n × Fin m → ℝ) (r_L w : ℝ) (Q_min : ℕ),
      c_L ∈ Set.Icc 0 1 → 0 < r_L → r_L ≤ ρmax → 0 < w → ∀ {A : ℝ}, 0 < A → w ≤ A * f r_L →
      ∃ children : List ((Fin n × Fin m → ℝ) × ℝ × ℝ), children ≠ [] ∧
        (∀ ch ∈ children, ch.1 ∈ Set.Icc 0 1 ∧ 0 < ch.2.1 ∧ ch.2.1 ≤ r_L / 4 ∧
          0 < ch.2.2 ∧ ch.2.2 ≤ A * f ch.2.1 ∧
          Metric.closedBall ch.1 ch.2.1 ⊆ Metric.closedBall c_L r_L ∧
          Metric.closedBall ch.1 ch.2.1 ⊆ ⋃ (q : Fin n → ℤ) (_ : max 1 Q_min ≤ linFormSupNorm q),
            linFormConstrainedResonantSet n m P Φ y q (r (linFormSupNorm q))) ∧
        (children.map fun ch ↦ ch.2.2).sum = w ∧
        (∀ (z₀ : Fin n × Fin m → ℝ) (ρ : ℝ) (S : List ((Fin n × Fin m → ℝ) × ℝ × ℝ)),
          0 < ρ → ρ < r_L → S.Sublist children → 2 ≤ S.length →
          (∀ ch ∈ S, (Metric.closedBall ch.1 ch.2.1 ∩ Metric.ball z₀ ρ).Nonempty) →
          (S.map fun ch ↦ ch.2.2).sum ≤ A * C_ball * f ρ) := by
  have hc_pos : 0 < constrainedVitaliConst n m := constrainedVitaliConst_pos hn
  obtain ⟨r_div, hr_div, hdiv_big⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (hdiv.eventually (eventually_ge_atTop (constrainedVitaliConst n m / (4 : ℝ) ^ (n * m)))))
  refine ⟨cBallConst n m, one_le_cBallConst hn, min 1 (r_div / 2),
    lt_min zero_lt_one (half_pos hr_div),
    fun c_L r_L w Q_min hc_L hr_L hr_le hw {A} hA hw_le ↦ ?_⟩
  obtain ⟨c', hc'_Icc, hc'_sub⟩ :=
    exists_shifted_ball_subset_Icc hc_L hr_L (hr_le.trans (min_le_left _ _))
  let X_ratio := (4 : ℝ) ^ (n * m) * (f r_L / r_L ^ (n * m)) / constrainedVitaliConst n m
  have hX_ge1 : 1 ≤ X_ratio := by
    have h1 : constrainedVitaliConst n m / (4 : ℝ) ^ (n * m) ≤ f r_L / r_L ^ ((n * m : ℕ) : ℝ) :=
      hdiv_big
        (by rw [Real.dist_eq, sub_zero, abs_of_pos hr_L]; linarith [hr_le.trans (min_le_right _ _)])
        (mem_Ioi.mpr hr_L)
    simp only [Real.rpow_natCast] at h1; dsimp only [X_ratio]; rw [le_div_iff₀ hc_pos]
    simpa [mul_div_cancel₀ _ (by positivity : (4 : ℝ) ^ (n * m) ≠ 0)] using
      mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ (n * m))
  let T : ℕ := Nat.ceil X_ratio; have hT : 1 ≤ T := Nat.ceil_pos.mpr (by linarith)
  have hT_lb : f r_L ≤ (T : ℝ) * (constrainedVitaliConst n m * (r_L / 4) ^ (n * m)) := by
    have heq : X_ratio * (constrainedVitaliConst n m * (r_L / 4) ^ (n * m)) = f r_L := by
      dsimp only [X_ratio]; rw [div_pow]
      field_simp [hc_pos.ne', (pow_pos hr_L _).ne', (by positivity : (4 : ℝ) ^ (n * m) ≠ 0)]
    exact heq ▸ mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  have hT_ub : (T : ℝ) ≤
      2 * (4 : ℝ) ^ (n * m) * (f r_L / r_L ^ (n * m)) / constrainedVitaliConst n m :=
    (by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ X_ratio)] : (T : ℝ) ≤ 2 * X_ratio).trans_eq
      (by dsimp only [X_ratio]; ring)
  obtain ⟨rounds, hrounds⟩ := exists_constrainedVitaliRoundFamily hn hm hf hg (fun _ _ ↦ rfl)
    hanti hdiv hr hr_tend hfull (by positivity : 0 < r_L / 4) hc'_Icc Q_min
    (by positivity : 0 < r_L / 4) T hT
  exact rounds_children_branch hn hf hg (fun _ _ ↦ rfl) hanti hc'_Icc hc'_sub hr_L hw hA hw_le
    hT hT_lb hT_ub hrounds

end ConstrainedTreeBranching

/-! ### Divergent-Ratio Mass Transference, Scaling Invariance, Unified MTP, and Witnesses -/

section ConstrainedMainTheorems

private lemma isDoublingDimensionFunction_of_antitoneOn_div_pow {d : ℕ} (hd : 1 ≤ d)
    {f : ℝ → ℝ} (hf : IsDimensionFunction f)
    (hanti : AntitoneOn (fun t : ℝ ↦ f t / t ^ (d : ℝ)) (Ioi 0)) :
    IsDoublingDimensionFunction f := by
  refine ⟨hf, (2 : ℝ) ^ d,
    (by norm_num : (1 : ℝ) < (2 : ℝ) ^ 1).trans_le (pow_le_pow_right₀ (by norm_num) hd),
    1, zero_lt_one, fun t ht _ ↦ ?_⟩
  have h2t : 0 < 2 * t := by positivity
  have ha := hanti (mem_Ioi.mpr ht) (mem_Ioi.mpr h2t) (by linarith)
  simp only [Real.rpow_natCast] at ha
  have hm' := mul_le_mul_of_nonneg_right ha (pow_pos h2t d).le
  rw [div_mul_cancel₀ _ (pow_pos h2t _).ne', mul_pow, div_mul_eq_mul_div, ← mul_assoc,
    mul_div_cancel_right₀ _ (pow_pos ht _).ne'] at hm'
  linarith

/-- **Mass Transference Principle for Constrained Systems of Linear Forms (divergent-ratio
regime)**: if `1 ≤ n`, `1 ≤ m`, `f` and `g(t) = t^{-m(n-1)} f(t)` are dimension functions with
`t ↦ f(t) / t^{nm}` antitone and diverging to `+∞` as `t → 0⁺`, `r q ≥ 0` with `r q / q → 0`, and
the transformed constrained linear-form `limsup` set has Lebesgue measure `1` on `[0, 1]^{nm}`,
then `gaugeHausdorffMeasure f` of the constrained linear-form `limsup` set is `⊤`. -/
theorem gaugeHausdorffMeasure_linFormConstrainedLimsupSet_eq_top_of_tendsto_div_atTop {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) {f : ℝ → ℝ} (hf : IsDimensionFunction f)
    (hg : IsDimensionFunction (fun t : ℝ ↦ t ^ (-((m * (n - 1) : ℕ) : ℝ)) * f t))
    (hanti : AntitoneOn (fun t : ℝ ↦ f t / t ^ ((n * m : ℕ) : ℝ)) (Set.Ioi 0))
    (hdiv : Filter.Tendsto (fun t : ℝ ↦ f t / t ^ ((n * m : ℕ) : ℝ)) (𝓝[>] 0) Filter.atTop)
    (P : (Fin m → ℤ) → (Fin n → ℤ) → Prop) (Φ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    {r : ℕ → ℝ} (hr : ∀ q : ℕ, 0 ≤ r q)
    (hr_tend : Filter.Tendsto (fun q : ℕ ↦ r q / (q : ℝ)) Filter.atTop (𝓝 0))
    (hfull : volume (linFormConstrainedLimsupSet n m P Φ y fun q ↦
      if r q = 0 then 0 else
        (q : ℝ) * ((r q / q) ^ (-((m * (n - 1) : ℕ) : ℝ)) * f (r q / q)) ^ ((1 : ℝ) / m)) = 1) :
    gaugeHausdorffMeasure f (linFormConstrainedLimsupSet n m P Φ y r) = ⊤ := by
  classical
  -- Step 1: Establish doubling of `f` and extract weighted ball-branching constants.
  have hf_doub : IsDoublingDimensionFunction f :=
    isDoublingDimensionFunction_of_antitoneOn_div_pow (Nat.mul_le_mul hn hm) hf hanti
  obtain ⟨Cf, hCf, r_f, hr_f, hf_scale⟩ := hf_doub.scale_le (k := 4) (by norm_num)
  obtain ⟨C_ball, hcBall_ge1, ρmax, hρmax, hbranch⟩ :=
    exists_weightedBallBranching_linFormConstrainedLimsupSet hn hm hf hg hanti hdiv P Φ y hr
      hr_tend hfull
  let K : Set (CMat n m) := Icc 0 1; let W := linFormConstrainedLimsupSet n m P Φ y r
  -- Step 2: Show every finite threshold `M > 0` lies below `gaugeHausdorffMeasure f W`.
  have hge_all : ∀ M : ℝ, 0 < M → ENNReal.ofReal M ≤ gaugeHausdorffMeasure f W := fun M hM ↦ by
    let K_target : ℝ := 2 * M * C_ball * Cf * (8 : ℝ) ^ (n * m)
    obtain ⟨δ_d, hδ_d, hdiv_big⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hdiv.eventually (eventually_ge_atTop K_target)))
    let ρ : ℝ := min (1 / 8) (min ρmax (min r_f (δ_d / 2)))
    have hρ_pos : 0 < ρ := lt_min (by norm_num) (lt_min hρmax (lt_min hr_f (half_pos hδ_d)))
    have hρ_18 : ρ ≤ 1 / 8 := min_le_left _ _
    have hρ_max : ρ ≤ ρmax := (min_le_right _ _).trans (min_le_left _ _)
    have hρ_rf : ρ ≤ r_f := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hρ_δ : ρ ≤ δ_d / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hrat_big : K_target ≤ f ρ / ρ ^ (n * m) := by
      rw [← Real.rpow_natCast ρ (n * m)]
      exact hdiv_big
        (by rw [Real.dist_eq, sub_zero, abs_of_pos hρ_pos]; linarith) (mem_Ioi.mpr hρ_pos)
    let Kg : ℕ := Nat.floor (1 / (4 * ρ))
    have hKg_lb : 1 / (8 * ρ) ≤ (Kg : ℝ) := by
      have h1 : 1 ≤ 1 / (8 * ρ) := (one_le_div (by positivity)).mpr (by linarith)
      linarith [sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one (1 / (4 * ρ))),
        show (1 / (4 * ρ) : ℝ) = 2 * (1 / (8 * ρ)) by ring]
    let center (a : Fin n × Fin m → Fin Kg) : CMat n m := fun idx ↦ (4 * (a idx : ℝ) + 2) * ρ
    have hball_Icc : ∀ a, closedBall (center a) ρ ⊆ K := fun a x hx ↦ by
      have hxi := (dist_pi_le_iff hρ_pos.le).mp (mem_closedBall.mp hx)
      have hKg_ub : (Kg : ℝ) * (4 * ρ) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans_eq
          (div_mul_cancel₀ 1 (by positivity))
      refine ⟨fun idx ↦ ?_, fun idx ↦ ?_⟩ <;> simp only [Pi.zero_apply, Pi.one_apply]
      · have hd := (abs_le.mp (by simpa [Real.dist_eq] using hxi idx)).1
        have : (0 : ℝ) ≤ a idx := Nat.cast_nonneg _; dsimp only [center] at hd; nlinarith
      · have hd := (abs_le.mp (by simpa [Real.dist_eq] using hxi idx)).2
        have : ((a idx : ℕ) + 1 : ℝ) ≤ Kg := by exact_mod_cast (a idx).isLt
        dsimp only [center] at hd; nlinarith
    have hdisj_grid : (((Finset.univ : Finset (Fin n × Fin m → Fin Kg)) : Set _)).PairwiseDisjoint
        (fun a ↦ closedBall (center a) ρ ∩ K ∩ W) := fun a₁ _ a₂ _ hne ↦ by
      obtain ⟨idx, hidx⟩ := Function.ne_iff.mp hne
      refine disjoint_left.mpr fun x ⟨⟨hx₁, _⟩, _⟩ ⟨⟨hx₂, _⟩, _⟩ ↦ ?_
      have h1 := abs_le.mp (by simpa [Real.dist_eq] using
        (dist_pi_le_iff hρ_pos.le).mp (mem_closedBall.mp hx₁) idx)
      have h2 := abs_le.mp (by simpa [Real.dist_eq] using
        (dist_pi_le_iff hρ_pos.le).mp (mem_closedBall.mp hx₂) idx)
      rcases Nat.lt_or_gt_of_ne (fun h ↦ hidx (Fin.ext h)) with hlt | hgt
      · have : ((a₁ idx : ℕ) + 1 : ℝ) ≤ a₂ idx := by exact_mod_cast hlt
        dsimp only [center] at h1 h2; nlinarith
      · have : ((a₂ idx : ℕ) + 1 : ℝ) ≤ a₁ idx := by exact_mod_cast hgt
        dsimp only [center] at h1 h2; nlinarith
    have hpiece : ∀ a : Fin n × Fin m → Fin Kg, ENNReal.ofReal (f ρ / (C_ball * Cf)) ≤
        gaugeHausdorffMeasure f (closedBall (center a) ρ ∩ K ∩ W) := fun a ↦
      le_gaugeHausdorffMeasure_of_weightedBallBranching hf_doub hCf hf_scale
        (hball_Icc a (mem_closedBall_self hρ_pos.le)) hρ_pos hρ_rf hcBall_ge1
        (isCompact_Icc.inter_right isClosed_closedBall)
        fun c_L r_L w Q_min hc_L hr_L hr_le hw hw_le ↦
          hbranch c_L r_L w Q_min hc_L hr_L (hr_le.trans hρ_max) hw
            (inv_pos.mpr (hf.pos hρ_pos)) hw_le
    have hM_le : M ≤ (Kg : ℝ) ^ (n * m) * (f ρ / (C_ball * Cf)) := by
      have hCb : 0 < C_ball := zero_lt_one.trans_le hcBall_ge1
      have h8 : (8 : ℝ) ^ (n * m) ≠ 0 := by positivity
      have hρp : ρ ^ (n * m) ≠ 0 := (pow_pos hρ_pos _).ne'
      calc M ≤ (1 / ((8 : ℝ) ^ (n * m) * C_ball * Cf)) * K_target := by
            dsimp only [K_target]
            rw [show (1 / ((8 : ℝ) ^ (n * m) * C_ball * Cf)) *
              (2 * M * C_ball * Cf * (8 : ℝ) ^ (n * m)) = 2 * M by
              field_simp [h8, hCb.ne', hCf.ne']]; linarith
        _ ≤ (1 / ((8 : ℝ) ^ (n * m) * C_ball * Cf)) * (f ρ / ρ ^ (n * m)) := by gcongr
        _ = (1 / (8 * ρ)) ^ (n * m) * (f ρ / (C_ball * Cf)) := by
            rw [div_pow, mul_pow, one_pow]; field_simp [h8, hρp, hCb.ne', hCf.ne']
        _ ≤ (Kg : ℝ) ^ (n * m) * (f ρ / (C_ball * Cf)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hKg_lb _)
              (div_pos (hf.pos hρ_pos) (mul_pos hCb hCf)).le
    have hcard_grid : ((Finset.univ : Finset (Fin n × Fin m → Fin Kg)).card : ℝ) =
        (Kg : ℝ) ^ (n * m) := by simp [Finset.card_univ, Fintype.card_prod, Nat.cast_pow]
    calc ENNReal.ofReal M
        ≤ ENNReal.ofReal (((Finset.univ : Finset (Fin n × Fin m → Fin Kg)).card : ℝ) *
            (f ρ / (C_ball * Cf))) := ENNReal.ofReal_le_ofReal (hcard_grid ▸ hM_le)
      _ = ∑ _a : Fin n × Fin m → Fin Kg, ENNReal.ofReal (f ρ / (C_ball * Cf)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ∑ a : Fin n × Fin m → Fin Kg,
            gaugeHausdorffMeasure f (closedBall (center a) ρ ∩ K ∩ W) :=
          Finset.sum_le_sum fun a _ ↦ hpiece a
      _ = gaugeHausdorffMeasure f (⋃ a ∈ (Finset.univ : Finset (Fin n × Fin m → Fin Kg)),
            closedBall (center a) ρ ∩ K ∩ W) := (measure_biUnion_finset hdisj_grid fun _ _ ↦
              (measurableSet_closedBall.inter measurableSet_Icc).inter
                (measurableSet_linFormConstrainedLimsupSet n m P Φ y r)).symm
      _ ≤ gaugeHausdorffMeasure f W := measure_mono (iUnion₂_subset fun _ _ ↦ inter_subset_right)
  -- Step 3: Conclude `gaugeHausdorffMeasure f W = ⊤`.
  by_contra hne
  have hreal := (ENNReal.ofReal_le_iff_le_toReal hne).mp
    (hge_all ((gaugeHausdorffMeasure f W).toReal + 1) (by positivity))
  linarith [ENNReal.toReal_nonneg (a := gaugeHausdorffMeasure f W)]

/-- Full-measure corollary of
`gaugeHausdorffMeasure_linFormConstrainedLimsupSet_eq_top_of_tendsto_div_atTop` equating
`gaugeHausdorffMeasure f W` with `gaugeHausdorffMeasure f (Set.Icc 0 1) = ⊤`. -/
theorem gaugeHausdorffMeasure_linFormConstrainedLimsupSet_eq_of_tendsto_div_atTop {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) {f : ℝ → ℝ} (hf : IsDimensionFunction f)
    (hg : IsDimensionFunction (fun t : ℝ ↦ t ^ (-((m * (n - 1) : ℕ) : ℝ)) * f t))
    (hanti : AntitoneOn (fun t : ℝ ↦ f t / t ^ ((n * m : ℕ) : ℝ)) (Set.Ioi 0))
    (hdiv : Filter.Tendsto (fun t : ℝ ↦ f t / t ^ ((n * m : ℕ) : ℝ)) (𝓝[>] 0) Filter.atTop)
    (P : (Fin m → ℤ) → (Fin n → ℤ) → Prop) (Φ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    {r : ℕ → ℝ} (hr : ∀ q : ℕ, 0 ≤ r q)
    (hr_tend : Filter.Tendsto (fun q : ℕ ↦ r q / (q : ℝ)) Filter.atTop (𝓝 0))
    (hfull : volume (linFormConstrainedLimsupSet n m P Φ y fun q ↦
      if r q = 0 then 0 else
        (q : ℝ) * ((r q / q) ^ (-((m * (n - 1) : ℕ) : ℝ)) * f (r q / q)) ^ ((1 : ℝ) / m)) = 1) :
    gaugeHausdorffMeasure f (linFormConstrainedLimsupSet n m P Φ y r) =
      gaugeHausdorffMeasure f (Set.Icc (0 : Fin n × Fin m → ℝ) 1) :=
  le_antisymm (measure_mono (linFormConstrainedLimsupSet_subset_Icc n m P Φ y r))
    ((gaugeHausdorffMeasure_linFormConstrainedLimsupSet_eq_top_of_tendsto_div_atTop
      hn hm hf hg hanti hdiv P Φ y hr hr_tend hfull) ▸ le_top)

/-- **Lebesgue scaling invariance for constrained linear-form `limsup` sets**: if `1 ≤ n`, `1 ≤ m`,
`0 < κ ≤ 1`, `r₁ q ≥ 0` with `r₁ q / q → 0`, `κ * r₁ Q ≤ r₂ Q` for all `Q ≥ Q₀`, and the
`r₁`-constrained `limsup` set has full Lebesgue measure `1` on `[0, 1]^{nm}`, then so does the
`r₂`-constrained `limsup` set. -/
theorem volume_linFormConstrainedLimsupSet_eq_one_of_le_mul {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (P : (Fin m → ℤ) → (Fin n → ℤ) → Prop) (Φ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    {r₁ r₂ : ℕ → ℝ} (hr₁ : ∀ q : ℕ, 0 ≤ r₁ q)
    (hr₁_tend : Filter.Tendsto (fun q : ℕ ↦ r₁ q / (q : ℝ)) Filter.atTop (𝓝 0))
    {κ : ℝ} (hκ_pos : 0 < κ) (hκ_le : κ ≤ 1) {Q₀ : ℕ} (hle : ∀ Q : ℕ, Q₀ ≤ Q → κ * r₁ Q ≤ r₂ Q)
    (hfull : volume (linFormConstrainedLimsupSet n m P Φ y r₁) = 1) :
    volume (linFormConstrainedLimsupSet n m P Φ y r₂) = 1 := by
  classical
  -- Step 1: Restrict volume to `[0, 1]^{nm}` and set up tail resonant unions `E_tail`.
  let K : Set (CMat n m) := Icc 0 1; let μ : Measure (CMat n m) := volume.restrict K
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, K, volume_Icc_zero_one]⟩
  have hKc : μ Kᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  let δ₁ (Q : ℕ) : ℝ := r₁ Q / Q
  obtain ⟨Q_half, hQ_half⟩ := eventually_atTop.mp
    (hr₁_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let E_tail (Q_min : ℕ) : Set (CMat n m) :=
    ⋃ (q : Fin n → ℤ) (_ : max 1 Q_min ≤ linFormSupNorm q),
      linFormConstrainedResonantSet n m P Φ y q (r₂ (linFormSupNorm q))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let c_dens : ℝ := (1 / 2 : ℝ) * (κ / (320 * (n : ℝ))) ^ (n * m)
  -- Step 2: Prove each tail union `E_tail Q_min` has full measure via uniform local density.
  have htail_one : ∀ Q_min : ℕ, μ (E_tail Q_min) = 1 := fun Q_min ↦ by
    have hE_meas : MeasurableSet (E_tail Q_min) := MeasurableSet.biUnion (to_countable _) fun q _ ↦
      measurableSet_linFormConstrainedResonantSet n m P Φ y q (r₂ (linFormSupNorm q))
    refine measure_eq_one_of_forall_pos_density_of_measurableSet (μ := μ) hKc
      isLocallyDoublingOn_volume_pi_Icc hE_meas (c := c_dens) (by positivity) fun x₀ hx₀ ↦
      ⟨1, zero_lt_one, fun ρ hρ hρ_le ↦ ?_⟩
    obtain ⟨c', hc'_Icc, hc'_sub⟩ := exists_shifted_ball_subset_Icc hx₀ hρ hρ_le
    let U := ball c' (ρ / 8)
    have hU_sub : U ⊆ ball x₀ ρ := fun z hz ↦ closedBall_subset_ball (by linarith)
      (hc'_sub (ball_subset_closedBall (ball_subset_ball (by linarith) hz)))
    have hU_Icc : U ⊆ K := fun z hz ↦
      hc'_Icc (ball_subset_closedBall (ball_subset_ball (by linarith) hz))
    have hV_lt : ENNReal.ofReal ((1 / 2 : ℝ) * (ρ / 4) ^ (n * m)) < volume U := by
      rw [volume_ball_linFormMatrix c' (by positivity), show 2 * (ρ / 8) = ρ / 4 by ring]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (by linarith [show (0 : ℝ) < (ρ / 4) ^ (n * m) by positivity])
    obtain ⟨G, hG_mem, hG_disj, hG_sum⟩ := exists_finset_linFormConstrainedVitali hn hm hr₁
      (δ_rad := δ₁) (fun _ _ _ ↦ rfl) hfull isOpen_ball hU_Icc
      (Q_cut := max (max (max 1 Q_min) Q₀) Q_half)
      ((le_max_left 1 Q_min).trans ((le_max_left _ Q₀).trans (le_max_left _ Q_half)))
      (R_ub := 1 / 2) hV_lt (fun Q hQ _ ↦ (hQ_half Q ((le_max_right _ Q_half).trans hQ)).le)
      (fun ε hε ↦ by
        obtain ⟨Qε, hQε⟩ := eventually_atTop.mp (hr₁_tend.eventually (gt_mem_nhds hε))
        exact ⟨Qε, fun Q hQ _ ↦ (hQε Q hQ).le⟩)
    let rad_sub (idx : LinFormVitaliIdx n m) : ℝ := κ / (2 * n) * δ₁ (linFormSupNorm idx.1)
    have hsub_le_4 : ∀ idx ∈ G, rad_sub idx ≤ 4 * δ₁ (linFormSupNorm idx.1) := fun idx hidx ↦ by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact mul_le_mul_of_nonneg_right
        ((div_le_one_of_le₀ (by linarith) (by positivity)).trans (by norm_num))
        (hG_mem idx hidx).2.2.1.le
    have hsub_in : ∀ idx ∈ G,
        closedBall idx.2.2 (rad_sub idx) ⊆ (E_tail Q_min ∩ ball x₀ ρ) ∩ K := by
      intro idx hidx; obtain ⟨hqc, hr1p, _, hP, hw_eq, hwU⟩ := hG_mem idx hidx
      have hsub_U := (closedBall_subset_closedBall (hsub_le_4 idx hidx)).trans hwU
      let Q := linFormSupNorm idx.1
      have hQ_min : max 1 Q_min ≤ Q := (le_max_left _ Q₀).trans ((le_max_left _ Q_half).trans hqc)
      have hQ₀ : Q₀ ≤ Q := (le_max_right _ Q₀).trans ((le_max_left _ Q_half).trans hqc)
      have hQ1 : 1 ≤ Q := (le_max_left 1 Q_min).trans hQ_min
      have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ1
      have hbd : (n : ℝ) * Q * rad_sub idx < r₂ Q := by
        rw [show (n : ℝ) * Q * rad_sub idx = (κ / 2) * r₁ Q by
          change (n : ℝ) * Q * (κ / (2 * n) * (r₁ Q / Q)) = (κ / 2) * r₁ Q
          field_simp [hn_pos.ne', hQpos.ne']]; linarith [hle Q hQ₀, mul_pos hκ_pos hr1p]
      have hres := closedBall_subset_linFormConstrainedResonantSet rfl hP hw_eq
        (by dsimp only [rad_sub]; positivity) hbd (hsub_U.trans hU_Icc)
      exact fun z hz ↦
        ⟨⟨mem_iUnion₂.mpr ⟨idx.1, hQ_min, hres hz⟩, hU_sub (hsub_U hz)⟩, hU_Icc (hsub_U hz)⟩
    have hμ_ub : μ (ball x₀ ρ) ≤ ENNReal.ofReal ((2 * ρ) ^ (n * m)) := by
      rw [Measure.restrict_apply isOpen_ball.measurableSet]
      exact (measure_mono inter_subset_left).trans_eq (volume_ball_linFormMatrix x₀ hρ)
    have hsum_sub : c_dens * (2 * ρ) ^ (n * m) ≤ ∑ idx ∈ G, (2 * rad_sub idx) ^ (n * m) := by
      have heq_c : c_dens * (2 * ρ) ^ (n * m) =
          (κ / (40 * (n : ℝ))) ^ (n * m) * ((1 / 2 : ℝ) * (ρ / 4) ^ (n * m)) := by
        dsimp only [c_dens]; rw [mul_assoc, ← mul_pow, mul_left_comm _ (1 / 2 : ℝ), ← mul_pow]
        congr 2; field_simp [hn_pos.ne']; ring
      rw [heq_c]; refine (mul_le_mul_of_nonneg_left hG_sum (by positivity)).trans_eq ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [← mul_pow]; congr 1; dsimp only [rad_sub]; field_simp [hn_pos.ne']
    calc ENNReal.ofReal c_dens * μ (ball x₀ ρ)
        ≤ ENNReal.ofReal c_dens * ENNReal.ofReal ((2 * ρ) ^ (n * m)) := by gcongr
      _ = ENNReal.ofReal (c_dens * (2 * ρ) ^ (n * m)) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (∑ idx ∈ G, (2 * rad_sub idx) ^ (n * m)) :=
          ENNReal.ofReal_le_ofReal hsum_sub
      _ = ∑ idx ∈ G, volume (closedBall idx.2.2 (rad_sub idx)) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun idx hi ↦ by
            have := (hG_mem idx hi).2.2.1; dsimp only [rad_sub]; positivity]
          exact Finset.sum_congr rfl fun idx hi ↦ (volume_closedBall_linFormMatrix _ (by
            have := (hG_mem idx hi).2.2.1; dsimp only [rad_sub]; positivity)).symm
      _ = volume (⋃ idx ∈ G, closedBall idx.2.2 (rad_sub idx)) :=
          (measure_biUnion_finset
            (fun a ha b hb hab ↦ (hG_disj ha hb hab).mono
              (closedBall_subset_closedBall (hsub_le_4 a ha))
              (closedBall_subset_closedBall (hsub_le_4 b hb)))
            fun _ _ ↦ measurableSet_closedBall).symm
      _ ≤ μ (E_tail Q_min ∩ ball x₀ ρ) := by
          rw [Measure.restrict_apply (hE_meas.inter isOpen_ball.measurableSet)]
          exact measure_mono (iUnion₂_subset hsub_in)
  -- Step 3: Intersect countably many full-measure tails and drop the `[0, 1]^{nm}` restriction.
  have hμ_W₂ : μ (linFormConstrainedLimsupSet n m P Φ y r₂) = 1 :=
    (prob_compl_eq_zero_iff (measurableSet_linFormConstrainedLimsupSet n m P Φ y r₂)).mp <| by
      rw [linFormConstrainedLimsupSet_def, compl_iInter]
      exact measure_iUnion_null_iff.mpr fun Q_min ↦
        (prob_compl_eq_zero_iff (MeasurableSet.biUnion (to_countable _) fun q _ ↦
          measurableSet_linFormConstrainedResonantSet n m P Φ y q (r₂ (linFormSupNorm q)))).mpr
          (htail_one Q_min)
  rwa [Measure.restrict_apply (measurableSet_linFormConstrainedLimsupSet n m P Φ y r₂),
    inter_eq_self_of_subset_left (linFormConstrainedLimsupSet_subset_Icc n m P Φ y r₂)] at hμ_W₂

private lemma volume_linFormConstrainedLimsupSet_eq_one_of_f_le_mul {n m : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) {f : ℝ → ℝ} (hf : IsDimensionFunction f) {C : ℝ} (hC : 0 < C)
    (hf_le : ∀ t : ℝ, 0 < t → t ≤ 1 → f t ≤ C * t ^ ((n * m : ℕ) : ℝ))
    (P : (Fin m → ℤ) → (Fin n → ℤ) → Prop) (Φ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    {r : ℕ → ℝ} (hr : ∀ q : ℕ, 0 ≤ r q)
    (hr_tend : Tendsto (fun q : ℕ ↦ r q / (q : ℝ)) atTop (𝓝 0))
    (hfull : volume (linFormConstrainedLimsupSet n m P Φ y fun q ↦
      if r q = 0 then 0 else
        (q : ℝ) * ((r q / q) ^ (-((m * (n - 1) : ℕ) : ℝ)) * f (r q / q)) ^ ((1 : ℝ) / m)) = 1) :
    volume (linFormConstrainedLimsupSet n m P Φ y r) = 1 := by
  let g (t : ℝ) : ℝ := t ^ (-((m * (n - 1) : ℕ) : ℝ)) * f t
  let rTrans (q : ℕ) : ℝ := if r q = 0 then 0 else (q : ℝ) * (g (r q / q)) ^ ((1 : ℝ) / m)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hrT_nn : ∀ q : ℕ, 0 ≤ rTrans q := fun q ↦ by
    dsimp only [rTrans]; split_ifs with h0; · exact le_rfl
    rcases Nat.eq_zero_or_pos q with rfl | hq; · simp
    have hqp : (0 : ℝ) < q := by exact_mod_cast hq
    have hδp : 0 < r q / q := div_pos ((hr q).lt_of_ne' h0) hqp
    exact (mul_pos hqp
      (Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hδp _) (hf.pos hδp)) _)).le
  obtain ⟨Q₁, hQ₁⟩ := eventually_atTop.mp (hr_tend.eventually (gt_mem_nhds zero_lt_one))
  have hrT_ub : ∀ Q : ℕ, max 1 Q₁ ≤ Q → rTrans Q ≤ C ^ ((1 : ℝ) / m) * r Q := fun Q hQ ↦ by
    by_cases hr0 : r Q = 0; · simp [rTrans, hr0]
    have hQp : (0 : ℝ) < Q := by exact_mod_cast (le_max_left 1 Q₁).trans hQ
    let δ_rad := r Q / Q; have hδ_pos : 0 < δ_rad := div_pos ((hr Q).lt_of_ne' hr0) hQp
    have hg_le : g δ_rad ≤ C * δ_rad ^ m := by
      have hexp : -((m * (n - 1) : ℕ) : ℝ) + ((n * m : ℕ) : ℝ) = (m : ℝ) := by
        have h1 : ((m * (n - 1) : ℕ) : ℝ) + (m : ℝ) = ((n * m : ℕ) : ℝ) := by
          exact_mod_cast show m * (n - 1) + m = n * m by
            rw [show m * (n - 1) + m = m * (n - 1 + 1) by ring, Nat.sub_add_cancel hn, mul_comm]
        linarith
      exact (mul_le_mul_of_nonneg_left
          (hf_le δ_rad hδ_pos (hQ₁ Q ((le_max_right 1 Q₁).trans hQ)).le)
          (Real.rpow_pos_of_pos hδ_pos _).le).trans_eq
        (by rw [mul_left_comm, ← Real.rpow_add hδ_pos, hexp, Real.rpow_natCast])
    have hgp : 0 < g δ_rad := mul_pos (Real.rpow_pos_of_pos hδ_pos _) (hf.pos hδ_pos)
    dsimp only [rTrans]; simp only [hr0, ↓reduceIte]
    have hpow := Real.rpow_le_rpow hgp.le hg_le (by positivity : (0 : ℝ) ≤ 1 / m)
    rw [Real.mul_rpow hC.le (pow_nonneg hδ_pos.le m), ← Real.rpow_natCast δ_rad m,
      ← Real.rpow_mul hδ_pos.le, mul_one_div_cancel hm_pos.ne', Real.rpow_one] at hpow
    exact (mul_le_mul_of_nonneg_left hpow hQp.le).trans_eq
      (by dsimp only [δ_rad]; field_simp [hQp.ne'])
  have hrT_tend : Tendsto (fun q : ℕ ↦ rTrans q / (q : ℝ)) atTop (𝓝 0) :=
    squeeze_zero_norm' (a := fun q : ℕ ↦ C ^ ((1 : ℝ) / m) * (r q / (q : ℝ)))
      (by filter_upwards [eventually_ge_atTop (max 1 Q₁)] with q hq
          have hqp : (0 : ℝ) < q := by exact_mod_cast (le_max_left 1 Q₁).trans hq
          rw [Real.norm_of_nonneg (div_nonneg (hrT_nn q) hqp.le), ← mul_div_assoc]
          exact div_le_div_of_nonneg_right (hrT_ub q hq) hqp.le)
      (by simpa using hr_tend.const_mul (C ^ ((1 : ℝ) / m)))
  let κ : ℝ := min 1 (C ^ (-(1 : ℝ) / m))
  have hκ_pos : 0 < κ := lt_min zero_lt_one (Real.rpow_pos_of_pos hC _)
  refine volume_linFormConstrainedLimsupSet_eq_one_of_le_mul hn hm P Φ y hrT_nn hrT_tend
    hκ_pos (min_le_left _ _) (Q₀ := max 1 Q₁) (fun Q hQ ↦ ?_) hfull
  have hκ_C : κ * C ^ ((1 : ℝ) / m) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_pos_of_pos hC _).le).trans_eq
      (by rw [← Real.rpow_add hC, neg_div, neg_add_cancel, Real.rpow_zero])
  exact (mul_le_mul_of_nonneg_left (hrT_ub Q hQ) hκ_pos.le).trans
    (by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right hκ_C (hr Q)).trans_eq (one_mul _))

/-- **Mass Transference Principle for Constrained Systems of Linear Forms (unified monotonic-ratio
theorem)**: let `1 ≤ n`, `1 ≤ m`, let `f` and `g(t) = t^{-m(n-1)} f(t)` be dimension functions with
`t ↦ f(t) / t^{nm}` either monotone or antitone on `(0, ∞)`, and let `r : ℕ → ℝ` satisfy `r q ≥ 0`
and `r q / q → 0`. If the transformed constrained linear-form `limsup` set has Lebesgue measure `1`
on `[0, 1]^{nm}`, then the original constrained linear-form `limsup` set satisfies
`gaugeHausdorffMeasure f W = gaugeHausdorffMeasure f (Set.Icc 0 1)`. -/
theorem gaugeHausdorffMeasure_linFormConstrainedLimsupSet_eq_of_monotoneOn_or_antitoneOn {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) {f : ℝ → ℝ} (hf : IsDimensionFunction f)
    (hg : IsDimensionFunction (fun t : ℝ ↦ t ^ (-((m * (n - 1) : ℕ) : ℝ)) * f t))
    (hmono_or_anti : MonotoneOn (fun t : ℝ ↦ f t / t ^ ((n * m : ℕ) : ℝ)) (Set.Ioi 0) ∨
      AntitoneOn (fun t : ℝ ↦ f t / t ^ ((n * m : ℕ) : ℝ)) (Set.Ioi 0))
    (P : (Fin m → ℤ) → (Fin n → ℤ) → Prop) (Φ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    {r : ℕ → ℝ} (hr : ∀ q : ℕ, 0 ≤ r q)
    (hr_tend : Filter.Tendsto (fun q : ℕ ↦ r q / (q : ℝ)) Filter.atTop (𝓝 0))
    (hfull : volume (linFormConstrainedLimsupSet n m P Φ y fun q ↦
      if r q = 0 then 0 else
        (q : ℝ) * ((r q / q) ^ (-((m * (n - 1) : ℕ) : ℝ)) * f (r q / q)) ^ ((1 : ℝ) / m)) = 1) :
    gaugeHausdorffMeasure f (linFormConstrainedLimsupSet n m P Φ y r) =
      gaugeHausdorffMeasure f (Set.Icc (0 : Fin n × Fin m → ℝ) 1) := by
  let s : ℝ := ((n * m : ℕ) : ℝ); have hs_pos : 0 < s := Nat.cast_pos.mpr (Nat.mul_pos hn hm)
  let h_dim : ℝ → ℝ := fun t ↦ t ^ s
  have hh_dim : IsDimensionFunction h_dim := isDimensionFunction_rpow hs_pos
  have hh_eq_vol : (gaugeHausdorffMeasure h_dim : Measure (CMat n m)) = volume := by
    rw [gaugeHausdorffMeasure_rpow hs_pos,
      show s = (Fintype.card (Fin n × Fin m) : ℝ) by simp [s, Fintype.card_prod, Fintype.card_fin],
      hausdorffMeasure_pi_real]
  let W := linFormConstrainedLimsupSet n m P Φ y r
  have hWK : W ⊆ Icc 0 1 := linFormConstrainedLimsupSet_subset_Icc n m P Φ y r
  rcases hmono_or_anti with hmono | hanti
  · -- Case 1: `t ↦ f(t) / t^{nm}` is monotone on `(0, ∞)`.
    have hf_le : ∀ t : ℝ, 0 < t → t ≤ 1 → f t ≤ f 1 * t ^ s := fun t ht htle ↦ by
      have h1 : f t / t ^ s ≤ f 1 / (1 : ℝ) ^ s :=
        hmono (mem_Ioi.mpr ht) (mem_Ioi.mpr zero_lt_one) htle
      rw [Real.one_rpow, div_one] at h1; exact (div_le_iff₀ (Real.rpow_pos_of_pos ht _)).mp h1
    have hvol_W := volume_linFormConstrainedLimsupSet_eq_one_of_f_le_mul hn hm hf
      (hf.pos zero_lt_one) hf_le P Φ y hr hr_tend hfull
    refine gaugeHausdorffMeasure_eq_of_diff_eq_zero_of_monotoneOn_div hf hh_dim hmono hWK ?_
    rw [hh_eq_vol, measure_sdiff hWK
      (measurableSet_linFormConstrainedLimsupSet n m P Φ y r).nullMeasurableSet
      (by rw [hvol_W]; exact ENNReal.one_ne_top), volume_Icc_zero_one, hvol_W, tsub_self]
  · by_cases hbdd : BddAbove ((fun t : ℝ ↦ f t / t ^ s) '' Ioi 0)
    · -- Case 2a: `t ↦ f(t) / t^{nm}` is antitone and bounded above (finite positive limit `L`).
      let S := (fun t : ℝ ↦ f t / t ^ s) '' Ioi 0; let L : ℝ := sSup S
      have hSne : S.Nonempty := ⟨f 1 / 1 ^ s, 1, zero_lt_one, rfl⟩
      have hL_pos : 0 < L := (div_pos (hf.pos zero_lt_one)
        (Real.rpow_pos_of_pos zero_lt_one s)).trans_le (le_csSup hbdd ⟨1, zero_lt_one, rfl⟩)
      have htend : Tendsto (fun t : ℝ ↦ f t / h_dim t) (𝓝[>] 0) (𝓝 L) :=
        tendsto_order.mpr ⟨fun a ha ↦ by
          obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hr₀_gt⟩ := (lt_csSup_iff hbdd hSne).mp ha
          filter_upwards [Ioo_mem_nhdsGT hr₀] with t ht using
            hr₀_gt.trans_le (hanti ht.1 hr₀ ht.2.le),
        fun b hb ↦ by
          filter_upwards [self_mem_nhdsWithin] with t ht using
            (le_csSup hbdd ⟨t, ht, rfl⟩).trans_lt hb⟩
      have hvol_W := volume_linFormConstrainedLimsupSet_eq_one_of_f_le_mul hn hm hf hL_pos
        (fun t ht _ ↦ (div_le_iff₀ (Real.rpow_pos_of_pos ht s)).mp (le_csSup hbdd ⟨t, ht, rfl⟩))
        P Φ y hr hr_tend hfull
      have hsmul : (gaugeHausdorffMeasure f : Measure (CMat n m)) = ENNReal.ofReal L • volume := by
        rw [← hh_eq_vol]; exact gaugeHausdorffMeasure_eq_smul_of_tendsto_div hL_pos
          (by filter_upwards [self_mem_nhdsWithin] with t ht using hh_dim.pos ht) htend
      rw [hsmul, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hvol_W, volume_Icc_zero_one]
    · -- Case 2b: `t ↦ f(t) / t^{nm}` is antitone and unbounded above (divergent-ratio regime).
      exact gaugeHausdorffMeasure_linFormConstrainedLimsupSet_eq_of_tendsto_div_atTop
        hn hm hf hg hanti (tendsto_atTop.mpr fun B ↦ by
          obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hr₀_gt⟩ := not_bddAbove_iff.mp hbdd B
          filter_upwards [Ioo_mem_nhdsGT hr₀] with t ht using
            hr₀_gt.le.trans (hanti ht.1 hr₀ ht.2.le))
        P Φ y hr hr_tend hfull

/-- Positive concrete witness for constrained linear forms: with `P := fun _ _ ↦ True`, `Φ = 1`,
`r q = 1 / q`, and intermediate exponent `s = m(n - 1) + m / 2`, the constrained linear-form
`limsup` set has infinite `gaugeHausdorffMeasure (fun t ↦ t ^ s)`. -/
theorem gaugeHausdorffMeasure_linFormConstrainedLimsupSet_witness_top {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (y : Fin m → ℝ) :
    gaugeHausdorffMeasure (fun t : ℝ ↦ t ^ (((m * (n - 1) : ℕ) : ℝ) + (m : ℝ) / 2))
      (linFormConstrainedLimsupSet n m (fun _ _ ↦ True) 1 y fun q ↦ 1 / (q : ℝ)) = ⊤ := by
  rw [linFormConstrainedLimsupSet_true_one_eq_linFormLimsupSet hm]
  exact gaugeHausdorffMeasure_linFormLimsupSet_explicit_witness_top hn hm _

/-- Negative concrete witness for constrained linear forms: with `P := fun _ _ ↦ False`, the
constrained linear-form `limsup` set is empty and therefore has `gaugeHausdorffMeasure f` equal
to `0`. -/
theorem gaugeHausdorffMeasure_linFormConstrainedLimsupSet_witness_false (n m : ℕ) (f : ℝ → ℝ)
    (Φ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (r : ℕ → ℝ) :
    gaugeHausdorffMeasure f (linFormConstrainedLimsupSet n m (fun _ _ ↦ False) Φ y r) = 0 := by
  rw [linFormConstrainedLimsupSet_false_eq_empty, measure_empty]

end ConstrainedMainTheorems

end MeasureTheory

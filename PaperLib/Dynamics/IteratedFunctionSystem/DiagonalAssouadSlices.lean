/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.IteratedFunctionSystem.DiagonalSelfAffine
public import PaperLib.Topology.MetricSpace.AssouadDimension

import PaperLib.Topology.MetricSpace.WeakTangent

/-!
# Separation Conditions and Assouad Slice Dimension Bounds for Planar Diagonal Systems

This module formalizes the planar Rectangular Open Set Condition (`Dynamics.SatisfiesROSC`), the
horizontal one-dimensional Open Set Condition (`Dynamics.SatisfiesHorizOSC`), their hierarchy, the
Anttila--B\'ar\'any--K\"aenm\"aki slice-dimension upper bound on the Assouad dimension of a
diagonal self-affine attractor via weak tangents, and concrete separation witnesses on $[0, 1]^2$,
all under standard Lean axioms.

## Main definitions

- `Dynamics.SatisfiesROSC`: the Rectangular Open Set Condition on $[0, 1]^2$.
- `Dynamics.SatisfiesHorizOSC`: the horizontal one-dimensional Open Set Condition on $[0, 1]$.

## Main results

- `Dynamics.SatisfiesHorizOSC.satisfiesROSC`: horizontal OSC together with vertical
  $[0, 1]$-invariance implies the planar ROSC.
- `Dynamics.assouadDim_fiber_eq_assouadDim_horizontalSlice`: Assouad dimension of vertical fibers
  equals Assouad dimension of horizontal slices.
- `Dynamics.assouadDim_diagAffineAttractor_le`: Anttila--B\'ar\'any--K\"aenm\"aki slice upper
  bound $\dim_{\mathrm{A}}(\Lambda) \le \max\bigl(\dim_{\mathrm{H}}(\Lambda),\, 1 + \sup_y
  \dim_{\mathrm{H}}(\Lambda_y)\bigr)$.
- `Dynamics.satisfiesROSC_quadrantIFS`, `Dynamics.not_satisfiesHorizOSC_quadrantIFS`,
  `Dynamics.satisfiesHorizOSC_twoBranchCantorCarpet`: separation hierarchy and non-vacuity
  witnesses.

## References

- Anttila, R., B\'ar\'any, B., and K\"aenm\"aki, A., *Slices of the Takagi function*,
  *Ergodic Theory Dynam. Systems* (2023), 1–38, Proposition 3.1.
- Mackay, J. M. and Tyson, J. T., *Conformal Dimension: Theory and Application*, University
  Lecture Series 54, American Mathematical Society, Providence, RI, 2010, Chapter 6,
  doi:10.1090/ulect/054.
-/

public section

namespace Dynamics

open Bornology Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Private Euclidean and Cut-Word Helpers -/

section Helpers

variable {ι : Type*}

private lemma norm_euclid2_sq_das (x y : ℝ) : ‖euclid2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_euclid2_le_add_abs_das (x y : ℝ) : ‖euclid2 x y‖ ≤ |x| + |y| := by
  have hsq : ‖euclid2 x y‖ ^ 2 ≤ (|x| + |y|) ^ 2 := by
    rw [norm_euclid2_sq_das]
    nlinarith [abs_nonneg x, abs_nonneg y, sq_abs x, sq_abs y]
  nlinarith [norm_nonneg (euclid2 x y), abs_nonneg x, abs_nonneg y]

private lemma abs_coord_le_norm_das (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |z i| ≤ ‖z‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i

private lemma abs_sub_coord_le_dist_das (z w : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |z i - w i| ≤ dist z w := by
  rw [dist_eq_norm]; exact abs_coord_le_norm_das (z - w) i

private lemma wordMap_append_singleton_das {X : Type*} (f : ι → X → X) (w : Word ι) (i : ι)
    (x : X) : wordMap f (w ++ [i]) x = wordMap f w (f i x) := by
  rw [wordMap_append, Function.comp_apply, wordMap_singleton]

private lemma wordProd_append_singleton_das (r : ι → ℝ) (w : Word ι) (i : ι) :
    wordProd r (w ++ [i]) = wordProd r w * r i := by
  rw [wordProd_append, wordProd_singleton]

private lemma abs_wordProd_eq_das (r : ι → ℝ) (w : Word ι) :
    |wordProd r w| = wordProd (fun i ↦ |r i|) w := by
  induction w with | nil => simp | cons _ _ ih => rw [wordProd_cons, wordProd_cons, abs_mul, ih]

private lemma abs_wordProd_pos_das {r : ι → ℝ} (hr : ∀ i, 0 < |r i|) (w : Word ι) :
    0 < |wordProd r w| := by
  rw [abs_wordProd_eq_das]
  induction w with | nil => simp | cons i _ ih => exact mul_pos (hr i) ih

private lemma abs_wordProd_le_pow_das {r : ι → ℝ} {q : ℝ} (hq : 0 ≤ q) (hr : ∀ i, |r i| ≤ q) :
    ∀ w : Word ι, |wordProd r w| ≤ q ^ w.length
  | [] => by simp
  | i :: u => by
    rw [wordProd_cons, abs_mul, List.length_cons, pow_succ']
    exact mul_le_mul (hr i) (abs_wordProd_le_pow_das hq hr u) (abs_nonneg _) hq

private noncomputable def cutWordsDas [Fintype ι] (P : Word ι → Bool) : ℕ → Finset (Word ι)
  | 0 => {[]}
  | n + 1 => by
      classical
      exact (cutWordsDas P n).biUnion fun w ↦
        if P w then {w} else Finset.univ.image fun i ↦ w ++ [i]

private lemma subset_iUnion_cutWordsDas {X : Type*} [Fintype ι] (P : Word ι → Bool)
    {f : ι → X → X} {K : Set X} (hK : (⋃ i : ι, f i '' K) = K) :
    ∀ n : ℕ, K ⊆ ⋃ w ∈ cutWordsDas P n, wordMap f w '' K
  | 0 => fun x hx ↦ by simp [cutWordsDas, hx]
  | n + 1 => fun x hx ↦ by
      classical
      rcases mem_iUnion₂.mp (subset_iUnion_cutWordsDas P hK n hx) with ⟨w, hw, y, hyK, rfl⟩
      simp only [cutWordsDas, mem_iUnion, exists_prop]; by_cases hPw : P w = true
      · exact ⟨w, Finset.mem_biUnion.mpr ⟨w, hw, by simp [hPw]⟩, mem_image_of_mem _ hyK⟩
      · rcases mem_iUnion.mp (hK.symm ▸ hyK) with ⟨i, z, hzK, rfl⟩
        exact ⟨w ++ [i], Finset.mem_biUnion.mpr ⟨w, hw, by simp [hPw]⟩,
          z, hzK, wordMap_append_singleton_das f w i z⟩

private lemma cutWordsDas_scale_bounds [Fintype ι] {Φ : Word ι → ℝ} {q_min q_max δ : ℝ}
    (hq0 : 0 < q_min) (hΦ0 : Φ [] = 1)
    (hΦ_step : ∀ (w : Word ι) (i : ι), q_min * Φ w ≤ Φ (w ++ [i]))
    (hΦ_len : ∀ w : Word ι, Φ w ≤ q_max ^ w.length) (hδ1 : δ < 1) {N : ℕ}
    (hN : q_max ^ N ≤ δ) :
    ∀ w ∈ cutWordsDas (fun v ↦ decide (Φ v ≤ δ)) N, δ * q_min < Φ w ∧ Φ w ≤ δ := by
  classical
  set P : Word ι → Bool := fun v ↦ decide (Φ v ≤ δ)
  have hinv : ∀ n : ℕ, ∀ w ∈ cutWordsDas P n,
      (δ * q_min < Φ w ∧ Φ w ≤ δ) ∨ (δ < Φ w ∧ w.length = n) := fun n ↦ by
    induction n with
    | zero =>
      intro w hw; simp only [cutWordsDas, Finset.mem_singleton] at hw; subst hw
      exact Or.inr ⟨hΦ0 ▸ hδ1, rfl⟩
    | succ n ih =>
      intro u hu
      simp only [cutWordsDas, Finset.mem_biUnion] at hu
      rcases hu with ⟨w, hw, hstep⟩
      by_cases hPw : Φ w ≤ δ
      · simp only [P, decide_eq_true_eq.mpr hPw, ↓reduceIte, Finset.mem_singleton] at hstep
        subst hstep; exact (ih u hw).elim Or.inl fun h2 ↦ (not_lt_of_ge hPw h2.1).elim
      · simp only [P, decide_eq_false hPw, Bool.false_eq_true, ↓reduceIte, Finset.mem_image,
          Finset.mem_univ, true_and] at hstep
        rcases hstep with ⟨i, rfl⟩
        refine (ih w hw).elim (fun h1 ↦ (hPw h1.2).elim) fun h2 ↦ ?_
        by_cases hle : Φ (w ++ [i]) ≤ δ
        · exact Or.inl ⟨by nlinarith [h2.1, hΦ_step w i], hle⟩
        · exact Or.inr ⟨lt_of_not_ge hle, by simp [h2.2]⟩
  exact fun w hw ↦
    (hinv N w hw).elim id fun ⟨_, hlen⟩ ↦ by linarith [(hΦ_len w).trans (hlen ▸ hN)]

end Helpers

/-! ### Rectangular OSC, Horizontal OSC, and Assouad Slice Upper Bound -/

section AssouadSliceBound

variable {ι : Type*}

/-- Vertical fibers of a planar set have the same Assouad dimension as its horizontal slices. -/
theorem assouadDim_fiber_eq_assouadDim_horizontalSlice (Λ : Set (EuclideanSpace ℝ (Fin 2)))
    (y : ℝ) : assouadDim {z ∈ Λ | z 1 = y} = assouadDim (horizontalSlice Λ y) := by
  rw [← image_euclid2_horizontalSlice]
  exact (((biLipschitzOnWith_univ.mpr (isometry_euclid2_left y).biLipschitzWith).mono
    (subset_univ _))).assouadDim_image

/-- Rectangular Open Set Condition (ROSC) on $[0, 1]^2$: every branch maps $[0, 1]^2$ into
$[0, 1]^2$ and the branch images of $(0, 1)^2$ are pairwise disjoint. -/
@[expose] def SatisfiesROSC (α β tx ty : ι → ℝ) : Prop :=
  (∀ i, Set.MapsTo (diagAffineIFS α β tx ty i)
    (euclid2Equiv.symm '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (euclid2Equiv.symm '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1))) ∧
  Pairwise fun i j ↦ Disjoint
    (diagAffineIFS α β tx ty i '' (euclid2Equiv.symm '' (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1)))
    (diagAffineIFS α β tx ty j '' (euclid2Equiv.symm '' (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1)))

/-- Definitional unfolding of `Dynamics.SatisfiesROSC`. -/
lemma satisfiesROSC_def (α β tx ty : ι → ℝ) : SatisfiesROSC α β tx ty =
    ((∀ i, Set.MapsTo (diagAffineIFS α β tx ty i)
      (euclid2Equiv.symm '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
      (euclid2Equiv.symm '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1))) ∧
    Pairwise fun i j ↦ Disjoint
      (diagAffineIFS α β tx ty i '' (euclid2Equiv.symm '' (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1)))
      (diagAffineIFS α β tx ty j '' (euclid2Equiv.symm '' (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1)))) := rfl

/-- Characterization of `Dynamics.SatisfiesROSC` by $[0, 1]^2$-invariance and open disjointness. -/
@[simp, grind =] theorem satisfiesROSC_iff {α β tx ty : ι → ℝ} : SatisfiesROSC α β tx ty ↔
    (∀ i, Set.MapsTo (diagAffineIFS α β tx ty i)
      (euclid2Equiv.symm '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
      (euclid2Equiv.symm '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1))) ∧
    Pairwise fun i j ↦ Disjoint
      (diagAffineIFS α β tx ty i '' (euclid2Equiv.symm '' (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1)))
      (diagAffineIFS α β tx ty j '' (euclid2Equiv.symm '' (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1))) :=
  Iff.rfl

/-- Horizontal one-dimensional Open Set Condition on $[0, 1]$: every horizontal branch maps
$[0, 1]$ into $[0, 1]$ and the branch images of $(0, 1)$ are pairwise disjoint. -/
@[expose] def SatisfiesHorizOSC (α tx : ι → ℝ) : Prop :=
  (∀ i, Set.MapsTo (affineSimIFS α tx i) (Set.Icc 0 1) (Set.Icc 0 1)) ∧
  Pairwise fun i j ↦ Disjoint (affineSimIFS α tx i '' Set.Ioo 0 1)
    (affineSimIFS α tx j '' Set.Ioo 0 1)

/-- Definitional unfolding of `Dynamics.SatisfiesHorizOSC`. -/
lemma satisfiesHorizOSC_def (α tx : ι → ℝ) : SatisfiesHorizOSC α tx =
    ((∀ i, Set.MapsTo (affineSimIFS α tx i) (Set.Icc 0 1) (Set.Icc 0 1)) ∧
    Pairwise fun i j ↦ Disjoint (affineSimIFS α tx i '' Set.Ioo 0 1)
      (affineSimIFS α tx j '' Set.Ioo 0 1)) := rfl

/-- Characterization of `Dynamics.SatisfiesHorizOSC` by $[0, 1]$-invariance and open
disjointness. -/
@[simp, grind =] theorem satisfiesHorizOSC_iff {α tx : ι → ℝ} : SatisfiesHorizOSC α tx ↔
    (∀ i, Set.MapsTo (affineSimIFS α tx i) (Set.Icc 0 1) (Set.Icc 0 1)) ∧
    Pairwise fun i j ↦ Disjoint (affineSimIFS α tx i '' Set.Ioo 0 1)
      (affineSimIFS α tx j '' Set.Ioo 0 1) := Iff.rfl

/-- Horizontal OSC together with vertical $[0, 1]$-invariance implies the planar ROSC. -/
theorem SatisfiesHorizOSC.satisfiesROSC {α β tx ty : ι → ℝ} (hhosc : SatisfiesHorizOSC α tx)
    (hβmap : ∀ i, Set.MapsTo (affineSimIFS β ty i) (Set.Icc 0 1) (Set.Icc 0 1)) :
    SatisfiesROSC α β tx ty := by
  refine ⟨?_, fun i j hij ↦ Set.disjoint_left.mpr ?_⟩
  · rintro i _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨(affineSimIFS α tx i x, affineSimIFS β ty i y), ⟨hhosc.1 i hx, hβmap i hy⟩,
      by simp [diagAffineIFS_eq_euclid2_affineSimIFS]⟩
  · rintro _ ⟨_, ⟨⟨x₁, _⟩, ⟨hx₁, _⟩, rfl⟩, rfl⟩ ⟨_, ⟨⟨x₂, _⟩, ⟨hx₂, _⟩, rfl⟩, heq⟩
    have h0 : affineSimIFS α tx i x₁ = affineSimIFS α tx j x₂ := by
      simpa [diagAffineIFS_zero_eq_affineSimIFS] using
        congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq.symm
    exact Set.disjoint_left.mp (hhosc.2 hij)
      (mem_image_of_mem _ hx₁) (h0 ▸ mem_image_of_mem _ hx₂)

private lemma mapsTo_Ioo_of_mapsTo_Icc {a b : ℝ} (ha : 0 < |a|)
    (hm : Set.MapsTo (fun x ↦ a * x + b) (Set.Icc 0 1) (Set.Icc 0 1)) :
    Set.MapsTo (fun x ↦ a * x + b) (Set.Ioo 0 1) (Set.Ioo 0 1) := fun x ⟨_, _⟩ ↦ by
  have h0 := hm ⟨le_rfl, zero_le_one⟩; have h1 := hm ⟨zero_le_one, le_rfl⟩
  simp only [Set.mem_Icc, mul_zero, zero_add, mul_one] at h0 h1
  rcases lt_or_gt_of_ne (abs_pos.mp ha) with hlt | hgt <;>
    exact ⟨by dsimp; nlinarith, by dsimp; nlinarith⟩

private lemma pairwiseDisjoint_cutWordsDas_horizOSC [Fintype ι] {α tx : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hhosc : SatisfiesHorizOSC α tx) (P : Word ι → Bool) :
    ∀ n : ℕ, (cutWordsDas P n : Set (Word ι)).PairwiseDisjoint
      (fun w ↦ wordMap (affineSimIFS α tx) w '' Set.Ioo 0 1)
  | 0 => by simp [cutWordsDas]
  | n + 1 => by
      classical
      have hinj : ∀ w : Word ι, Function.Injective (wordMap (affineSimIFS α tx) w) :=
        fun w x₁ x₂ heq ↦ by
          rw [wordMap_affineSimIFS α tx w x₁, wordMap_affineSimIFS α tx w x₂] at heq
          exact mul_left_cancel₀ (abs_pos.mp (abs_wordProd_pos_das hα0 w)) (by linarith)
      let step : Word ι → Finset (Word ι) :=
        fun w ↦ if P w then {w} else Finset.univ.image fun i ↦ w ++ [i]
      have hsub : ∀ w : Word ι, ∀ u ∈ step w, wordMap (affineSimIFS α tx) u '' Set.Ioo 0 1 ⊆
          wordMap (affineSimIFS α tx) w '' Set.Ioo 0 1 := fun w u hu ↦ by
        dsimp [step] at hu; split_ifs at hu with hPw
        · simp only [Finset.mem_singleton] at hu; subst hu; exact Subset.rfl
        · rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; rintro _ ⟨x, hx, rfl⟩
          rw [wordMap_append_singleton_das]
          exact mem_image_of_mem _ (mapsTo_Ioo_of_mapsTo_Icc (hα0 i) (hhosc.1 i) hx)
      intro u₁ hu₁ u₂ hu₂ hne
      simp only [cutWordsDas, Finset.mem_coe, Finset.mem_biUnion] at hu₁ hu₂
      rcases hu₁ with ⟨w₁, hw₁, hs₁⟩; rcases hu₂ with ⟨w₂, hw₂, hs₂⟩; by_cases hw : w₁ = w₂
      · subst hw; split_ifs at hs₁ hs₂ with hPw
        · simp only [Finset.mem_singleton] at hs₁ hs₂; exact (hne (hs₁.trans hs₂.symm)).elim
        · rcases Finset.mem_image.mp hs₁ with ⟨i₁, _, rfl⟩
          rcases Finset.mem_image.mp hs₂ with ⟨i₂, _, rfl⟩
          have himg : ∀ j : ι, wordMap (affineSimIFS α tx) (w₁ ++ [j]) '' Set.Ioo 0 1 =
              wordMap (affineSimIFS α tx) w₁ '' (affineSimIFS α tx j '' Set.Ioo 0 1) :=
            fun j ↦ by ext z; simp [wordMap_append_singleton_das]
          change Disjoint (wordMap (affineSimIFS α tx) (w₁ ++ [i₁]) '' Set.Ioo 0 1)
            (wordMap (affineSimIFS α tx) (w₁ ++ [i₂]) '' Set.Ioo 0 1)
          rw [himg i₁, himg i₂]
          exact Set.disjoint_image_of_injective (hinj w₁) (hhosc.2 fun h ↦ hne (h ▸ rfl))
      · exact (pairwiseDisjoint_cutWordsDas_horizOSC hα0 hhosc P n hw₁ hw₂ hw).mono
          (hsub w₁ u₁ hs₁) (hsub w₂ u₂ hs₂)

private lemma mem_unitSquare_of_mem_diagAffineAttractor [Finite ι] [Nonempty ι]
    {α β tx ty : ι → ℝ} (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hαmap : ∀ i, Set.MapsTo (affineSimIFS α tx i) (Set.Icc 0 1) (Set.Icc 0 1))
    (hβmap : ∀ i, Set.MapsTo (affineSimIFS β ty i) (Set.Icc 0 1) (Set.Icc 0 1))
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ diagAffineAttractor α β tx ty) :
    z 0 ∈ Set.Icc 0 1 ∧ z 1 ∈ Set.Icc 0 1 := diagAffineAttractor_subset_of_mapsTo hα0 hα1 hβ0 hβ1
  ((isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
    (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))
  ⟨euclid2 0 0, ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩⟩
  (fun i _ ⟨hw0, hw1⟩ ↦ ⟨by simpa [diagAffineIFS_zero_eq_affineSimIFS] using hαmap i hw0,
     by simpa [diagAffineIFS_one_eq_affineSimIFS] using hβmap i hw1⟩) hz

private lemma bdd_seq_subseq {m : ℕ} {u : ℕ → Fin m → ℝ} {M : ℝ} (hM : ∀ k j, |u k j| ≤ M) :
    ∃ (c : Fin m → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ j, Tendsto (fun n ↦ u (φ n) j) atTop (𝓝 (c j)) := by
  obtain ⟨c, -, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi fun _ : Fin m ↦ isCompact_Icc (a := -M) (b := M)).isSeqCompact
      fun k j _ ↦ abs_le.mp (hM k j)
  exact ⟨c, φ, hφ, fun j ↦ ((continuous_apply j).tendsto c).comp hlim⟩

private lemma unbdd_seq_subseq {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (hbdd : ¬ BddAbove (Set.range u)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop atTop := by
  have hstep : ∀ (N : ℕ) (B : ℝ), ∃ k > N, B < u k := fun N B ↦ by
    obtain ⟨_, ⟨k, rfl⟩, hy⟩ := not_bddAbove_iff.mp hbdd
      (max B ((Finset.range (N + 1)).sup' (Finset.nonempty_range_iff.mpr (by omega)) u))
    refine ⟨k, ?_, (le_max_left _ _).trans_lt hy⟩; by_contra hle
    have hk : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    linarith [(Finset.le_sup' (s := Finset.range (N + 1)) u hk).trans (le_max_right B _)]
  let φ : ℕ → ℕ := Nat.rec (hstep 0 0).choose fun m prev ↦ (hstep prev ((m : ℝ) + 1)).choose
  refine ⟨φ, strictMono_nat_of_lt_succ fun n ↦ (hstep (φ n) ((n : ℝ) + 1)).choose_spec.1,
    tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop⟩
  cases n with
  | zero => simpa using hu (φ 0)
  | succ m => exact le_trans (by push_cast; linarith) ((hstep (φ m) ((m : ℝ) + 1)).choose_spec.2).le

private lemma subset_closed_of_hausdorff_and_uniform {E : Type*} [MetricSpace E]
    {F S : Set E} (hS : IsClosed S) {A_n : ℕ → Set E} {g_n : ℕ → E → E} {Λ : Set E}
    (hsub_n : ∀ n, A_n n ⊆ g_n n '' Λ)
    (hhaus : Tendsto (fun n ↦ hausdorffEDist F (A_n n)) atTop (𝓝 0))
    {g : E → E} (hg : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Λ, dist (g_n n x) (g x) < ε)
    (hGS : g '' Λ ⊆ S) : F ⊆ S := by
  intro z hzF; rw [← hS.closure_eq, Metric.mem_closure_iff]; intro ε hε
  have hε2 : (0 : ℝ) < ε / 2 := half_pos hε; obtain ⟨n, hn1, hn2⟩ :=
    ((hhaus.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε2))).and (hg (ε / 2) hε2)).exists
  obtain ⟨u, huA, hzu⟩ := exists_edist_lt_of_hausdorffEDist_lt hzF hn1
  have hdist1 : dist z u < ε / 2 := (ENNReal.ofReal_lt_ofReal_iff hε2).mp (edist_dist z u ▸ hzu)
  rcases hsub_n n huA with ⟨x, hxΛ, rfl⟩
  exact ⟨g x, hGS (mem_image_of_mem g hxΛ),
    (dist_triangle z (g_n n x) (g x)).trans_lt (by linarith [hn2 x hxΛ])⟩

private lemma dimH_le_of_hausdorff_and_bdd_params {F Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ_cpt : IsCompact Λ) (hΛ_unit : ∀ z ∈ Λ, |z 0| ≤ 1 ∧ |z 1| ≤ 1)
    {a dx b dy : ℕ → ℝ} {M : ℝ} (ha : ∀ k, |a k| ≤ M) (hdx : ∀ k, |dx k| ≤ M)
    (hb : ∀ k, |b k| ≤ M) (hdy : ∀ k, |dy k| ≤ M) {A_seq : ℕ → Set (EuclideanSpace ℝ (Fin 2))}
    (hsub : ∀ k, A_seq k ⊆ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      euclid2 (a k * z 0 + dx k) (b k * z 1 + dy k)) '' Λ)
    (hlim : Tendsto (fun k ↦ hausdorffEDist F (A_seq k)) atTop (𝓝 0)) : dimH F ≤ dimH Λ := by
  obtain ⟨c, ξ, hξ, hc_lim⟩ := bdd_seq_subseq (u := fun k ↦ ![a k, dx k, b k, dy k]) fun k j ↦ by
    fin_cases j; exacts [ha k, hdx k, hb k, hdy k]
  let g_s := diagAffineIFS (fun _ : Unit ↦ c 0) (fun _ ↦ c 2) (fun _ ↦ c 1) (fun _ ↦ c 3) ()
  have hlip := lipschitzWith_diagAffineIFS
    (fun _ : Unit ↦ c 0) (fun _ ↦ c 2) (fun _ ↦ c 1) (fun _ ↦ c 3) ()
  have hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ Λ,
      dist (euclid2 (a (ξ n) * z 0 + dx (ξ n)) (b (ξ n) * z 1 + dy (ξ n))) (g_s z) < ε := by
    intro ε hε; have hε4 : 0 < ε / 4 := by positivity
    filter_upwards [(Metric.tendsto_nhds.mp (hc_lim 0)) (ε / 4) hε4,
      (Metric.tendsto_nhds.mp (hc_lim 1)) (ε / 4) hε4,
      (Metric.tendsto_nhds.mp (hc_lim 2)) (ε / 4) hε4,
      (Metric.tendsto_nhds.mp (hc_lim 3)) (ε / 4) hε4] with n han hdxn hbn hdyn z hzΛ
    rw [Real.dist_eq] at han hdxn hbn hdyn; obtain ⟨hz0, hz1⟩ := hΛ_unit z hzΛ
    rw [dist_eq_norm, show euclid2 (a (ξ n) * z 0 + dx (ξ n)) (b (ξ n) * z 1 + dy (ξ n)) - g_s z =
      euclid2 ((a (ξ n) - c 0) * z 0 + (dx (ξ n) - c 1))
        ((b (ξ n) - c 2) * z 1 + (dy (ξ n) - c 3)) by ext i; fin_cases i <;> simp [g_s] <;> ring]
    refine (norm_euclid2_le_add_abs_das _ _).trans_lt ?_
    have hbd : ∀ d e x : ℝ, |d| < ε / 4 → |e| < ε / 4 → |x| ≤ 1 → |d * x + e| < ε / 2 :=
      fun d e x hd he hx ↦ (abs_add_le _ _).trans_lt <| by
        rw [abs_mul]; nlinarith [mul_le_of_le_one_right (abs_nonneg d) hx]
    linarith [hbd _ _ _ (by simpa using han) (by simpa using hdxn) hz0,
      hbd _ _ _ (by simpa using hbn) (by simpa using hdyn) hz1]
  exact (dimH_mono (subset_closed_of_hausdorff_and_uniform
    (hΛ_cpt.image hlip.continuous).isClosed (fun n ↦ hsub (ξ n))
    (hlim.comp hξ.tendsto_atTop) hunif Subset.rfl)).trans (hlip.dimH_image_le Λ)

private lemma abs_sub_neg_div_le {b dy z : ℝ} (hb : b ≠ 0) (h : |b * z + dy| ≤ 1) :
    |z - -dy / b| ≤ |b|⁻¹ := by
  rw [show z - -dy / b = (b * z + dy) / b by field_simp [hb]; ring, abs_div, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (abs_nonneg _)) h

private lemma abs_shift_le_of_mul_add {a x d M : ℝ} (ha : |a| ≤ M) (hx : |x| ≤ 1)
    (haxd : |a * x + d| ≤ 1) : |d| ≤ 1 + M := by
  have hax : |a * x| ≤ M :=
    (abs_mul a x).trans_le ((mul_le_of_le_one_right (abs_nonneg a) hx).trans ha)
  rw [abs_le] at haxd hax ⊢; constructor <;> linarith

private lemma dimH_limit_piece_le [Finite ι] [Nonempty ι] {α β tx ty : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1) (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hhosc : SatisfiesHorizOSC α tx)
    (hβmap : ∀ i, Set.MapsTo (affineSimIFS β ty i) (Set.Icc 0 1) (Set.Icc 0 1))
    {E_lim : Set (EuclideanSpace ℝ (Fin 2))}
    (hE_B1 : E_lim ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {a dx b dy : ℕ → ℝ} (ha_bds : ∀ k, |a k| ≤ 2) (hb_pos : ∀ k, 0 < |b k|)
    {A_seq : ℕ → Set (EuclideanSpace ℝ (Fin 2))} (hA_ne : ∀ k, (A_seq k).Nonempty)
    (hA_sub : ∀ k, A_seq k ⊆ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      euclid2 (a k * z 0 + dx k) (b k * z 1 + dy k)) '' diagAffineAttractor α β tx ty ∩
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hlim : Tendsto (fun k ↦ hausdorffEDist E_lim (A_seq k)) atTop (𝓝 0)) :
    dimH E_lim ≤ max (dimH (diagAffineAttractor α β tx ty))
      (1 + ⨆ y : ℝ, dimH (horizontalSlice (diagAffineAttractor α β tx ty) y)) := by
  -- Step 1: Bound horizontal shifts `dx k` using `Λ ⊆ [0, 1]^2` and `B(0, 1)`.
  set Λ := diagAffineAttractor α β tx ty
  have hΛ_cpt := isCompact_diagAffineAttractor (tx := tx) (ty := ty) hα0 hα1 hβ0 hβ1
  have hΛ_abs : ∀ z ∈ Λ, |z 0| ≤ 1 ∧ |z 1| ≤ 1 := fun z hz ↦ by
    obtain ⟨h0, h1⟩ := mem_unitSquare_of_mem_diagAffineAttractor hα0 hα1 hβ0 hβ1 hhosc.1 hβmap hz
    exact ⟨abs_le.mpr ⟨by linarith [h0.1], h0.2⟩, abs_le.mpr ⟨by linarith [h1.1], h1.2⟩⟩
  have hdx_bdd : ∀ k, |dx k| ≤ 3 := fun k ↦ by
    obtain ⟨_, ⟨⟨z, hzΛ, rfl⟩, huB⟩⟩ := (hA_ne k).imp fun u hu ↦ hA_sub k hu
    exact (abs_shift_le_of_mul_add (ha_bds k) (hΛ_abs z hzΛ).1
      ((abs_coord_le_norm_das _ 0).trans (mem_closedBall_zero_iff.mp huB))).trans_eq (by norm_num)
  by_cases hbdd : BddAbove (Set.range fun k ↦ |b k|)
  -- Step 2: When `(|b k|)` is bounded, `(|dy k|)` is bounded and `dimH E_lim ≤ dimH Λ`.
  · obtain ⟨B₀, hB₀⟩ := hbdd; let M : ℝ := 3 + max B₀ 0
    have hb_M : ∀ k, |b k| ≤ max B₀ 0 := fun k ↦ (hB₀ (mem_range_self k)).trans (le_max_left _ _)
    have hdy_M : ∀ k, |dy k| ≤ M := fun k ↦ by
      obtain ⟨_, ⟨⟨z, hzΛ, rfl⟩, huB⟩⟩ := (hA_ne k).imp fun u hu ↦ hA_sub k hu
      refine (abs_shift_le_of_mul_add (hb_M k) (hΛ_abs z hzΛ).2
        ((abs_coord_le_norm_das _ 1).trans (mem_closedBall_zero_iff.mp huB))).trans ?_
      dsimp [M]; linarith
    exact (dimH_le_of_hausdorff_and_bdd_params hΛ_cpt hΛ_abs (M := M)
      (fun k ↦ (ha_bds k).trans (by dsimp [M]; linarith [le_max_right B₀ 0]))
      (fun k ↦ (hdx_bdd k).trans (by dsimp [M]; linarith [le_max_right B₀ 0]))
      (fun k ↦ (hb_M k).trans (by dsimp [M]; linarith)) hdy_M
      (fun k ↦ (hA_sub k).trans inter_subset_left) hlim).trans (le_max_left _ _)
  -- Step 3: When `(|b k|)` is unbounded, pass to `|b (ξ n)| → ∞` and extract limit parameters.
  · obtain ⟨η, hη, hb_inf⟩ := unbdd_seq_subseq (fun k ↦ abs_nonneg (b k)) hbdd
    let y_seq : ℕ → ℝ := fun m ↦ -dy (η m) / b (η m)
    have hy_bdd_ev : ∀ᶠ m in atTop, |y_seq m| ≤ 2 := by
      filter_upwards [hb_inf.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with m hm1
      obtain ⟨_, ⟨⟨z, hzΛ, rfl⟩, huB⟩⟩ := (hA_ne (η m)).imp fun u hu ↦ hA_sub (η m) hu
      have hdiff := abs_sub_neg_div_le (abs_pos.mp (hb_pos (η m)))
        ((abs_coord_le_norm_das _ 1).trans (mem_closedBall_zero_iff.mp huB))
      have h1 : |b (η m)|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
      have hz1 := (hΛ_abs z hzΛ).2; rw [abs_le] at hz1 hdiff ⊢; constructor <;> linarith
    obtain ⟨M₀, hM₀⟩ := hy_bdd_ev.exists_forall_of_atTop
    obtain ⟨p_s, φ, hφ, hp_lim⟩ := bdd_seq_subseq (M := 3)
      (u := fun m ↦ ![a (η (m + M₀)), dx (η (m + M₀)), y_seq (m + M₀)]) fun m j ↦ by
        fin_cases j
        · exact (ha_bds _).trans (by norm_num)
        · exact hdx_bdd _
        · exact (hM₀ _ (by omega)).trans (by norm_num)
    let ξ : ℕ → ℕ := fun n ↦ η (φ n + M₀)
    have hξ_mono : StrictMono ξ := hη.comp fun x y hxy ↦ Nat.add_lt_add_right (hφ hxy) M₀
    have hinv_b : Tendsto (fun n ↦ |b (ξ n)|⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hb_inf.comp ((tendsto_add_atTop_nat M₀).comp hφ.tendsto_atTop))
    have hlim_ξ : Tendsto (fun n ↦ hausdorffEDist E_lim (A_seq (ξ n))) atTop (𝓝 0) :=
      hlim.comp hξ_mono.tendsto_atTop
    -- Step 4: Embed `E_lim` into an affine image of `Λ_{p_s 2} × [-1, 1]` and apply Tricot.
    have hsub_prod : euclid2Equiv '' E_lim ⊆
        ((fun x : ℝ ↦ p_s 0 * x + p_s 1) '' horizontalSlice Λ (p_s 2)) ×ˢ Set.Icc (-1) 1 := by
      rintro _ ⟨u, huE, rfl⟩; refine ⟨?_, abs_le.mp <|
        (abs_coord_le_norm_das u 1).trans (mem_closedBall_zero_iff.mp (hE_B1 huE))⟩
      have hex : ∀ m : ℕ, ∃ n ≥ m, ∃ z ∈ Λ,
          dist u (euclid2 (a (ξ n) * z 0 + dx (ξ n)) (b (ξ n) * z 1 + dy (ξ n))) <
            1 / ((m : ℝ) + 1) ∧ |b (ξ n) * z 1 + dy (ξ n)| ≤ 1 := fun m ↦ by
        have hr_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        obtain ⟨n, _, hnH⟩ := ((eventually_ge_atTop m).and
          (hlim_ξ.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hr_pos)))).exists
        obtain ⟨v, hvA, huv⟩ := exists_edist_lt_of_hausdorffEDist_lt huE hnH
        have hv_n : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp (hA_sub (ξ n) hvA).2
        rcases (hA_sub (ξ n) hvA).1 with ⟨z, hzΛ, rfl⟩
        exact ⟨n, ‹_›, z, hzΛ, (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp (edist_dist u _ ▸ huv),
          (abs_coord_le_norm_das _ 1).trans hv_n⟩
      choose κ hκ_ge z_seq hz_Λ hz_dist hz_b1 using hex
      obtain ⟨z_star, hz_star_Λ, τ, hτ_mono, hz_conv⟩ := hΛ_cpt.isSeqCompact hz_Λ
      have hκτ : Tendsto (fun k ↦ κ (τ k)) atTop atTop :=
        (tendsto_atTop_mono hκ_ge tendsto_id).comp hτ_mono.tendsto_atTop
      have hz1_lim : Tendsto (fun k ↦ (z_seq (τ k)) 1) atTop (𝓝 (p_s 2)) := by
        have hdiff_zero : Tendsto (fun k ↦
            (z_seq (τ k)) 1 - y_seq (φ (κ (τ k)) + M₀)) atTop (𝓝 0) :=
          squeeze_zero_norm (fun k ↦ by
            rw [Real.norm_eq_abs]
            exact abs_sub_neg_div_le (abs_pos.mp (hb_pos (ξ (κ (τ k))))) (hz_b1 (τ k)))
            (hinv_b.comp hκτ)
        simpa using hdiff_zero.add ((hp_lim 2).comp hκτ)
      have hz_star_1 : z_star 1 = p_s 2 := tendsto_nhds_unique
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.tendsto _).comp hz_conv) hz1_lim
      have hx_lim1 : Tendsto (fun k ↦
          a (ξ (κ (τ k))) * (z_seq (τ k)) 0 + dx (ξ (κ (τ k)))) atTop (𝓝 (u 0)) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        have h1div : Tendsto (fun k : ℕ ↦ 1 / (((τ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hτ_mono.tendsto_atTop
        filter_upwards [h1div.eventually (gt_mem_nhds hε)] with k hk
        rw [Real.dist_eq, abs_sub_comm]
        exact (abs_sub_coord_le_dist_das u _ 0).trans_lt ((hz_dist (τ k)).trans hk)
      have hx_lim2 : Tendsto (fun k ↦ a (ξ (κ (τ k))) * (z_seq (τ k)) 0 + dx (ξ (κ (τ k)))) atTop
          (𝓝 (p_s 0 * z_star 0 + p_s 1)) := (((hp_lim 0).comp hκτ).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.tendsto _).comp hz_conv)).add
        ((hp_lim 1).comp hκτ)
      refine ⟨z_star 0, ?_, (tendsto_nhds_unique hx_lim1 hx_lim2).symm⟩
      rw [mem_horizontalSlice_iff, ← hz_star_1, euclid2_eta]; exact hz_star_Λ
    obtain ⟨_, _, hbi⟩ := biLipschitzWith_euclid2Equiv
    have hlip_aff : LipschitzWith (Real.toNNReal |p_s 0|) (fun x : ℝ ↦ p_s 0 * x + p_s 1) :=
      LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
        rw [Real.coe_toNNReal _ (abs_nonneg _), Real.dist_eq, Real.dist_eq,
          show p_s 0 * x₁ + p_s 1 - (p_s 0 * x₂ + p_s 1) = p_s 0 * (x₁ - x₂) by ring, abs_mul]
    calc dimH E_lim = dimH (euclid2Equiv '' E_lim) :=
          ((biLipschitzWith_iff.mp hbi).1.le_dimH_image E_lim).antisymm
            ((biLipschitzWith_iff.mp hbi).2.dimH_image_le E_lim)
      _ ≤ dimH (((fun x : ℝ ↦ p_s 0 * x + p_s 1) '' horizontalSlice Λ (p_s 2)) ×ˢ
            Set.Icc (-1 : ℝ) 1) := dimH_mono hsub_prod
      _ ≤ dimH ((fun x : ℝ ↦ p_s 0 * x + p_s 1) '' horizontalSlice Λ (p_s 2)) + 1 :=
          Metric.dimH_prod_Icc_le _ (-1) 1
      _ ≤ dimH (horizontalSlice Λ (p_s 2)) + 1 := add_le_add (hlip_aff.dimH_image_le _) le_rfl
      _ ≤ 1 + ⨆ y : ℝ, dimH (horizontalSlice Λ y) := by
          rw [add_comm]; exact add_le_add le_rfl (le_iSup (fun y ↦ dimH (horizontalSlice Λ y)) _)
      _ ≤ max (dimH Λ) (1 + ⨆ y : ℝ, dimH (horizontalSlice Λ y)) := le_max_right _ _

private lemma volume_affine_image_Ioo {a d : ℝ} (ha : a ≠ 0) :
    MeasurableSet ((fun x : ℝ ↦ a * x + d) '' Set.Ioo 0 1) ∧
      volume ((fun x : ℝ ↦ a * x + d) '' Set.Ioo 0 1) = ENNReal.ofReal |a| := by
  have himg : (fun x : ℝ ↦ a * x + d) '' Set.Ioo 0 1 = Set.Ioo (min d (a + d)) (max d (a + d)) := by
    ext y; simp only [mem_image, mem_Ioo]; rcases lt_or_gt_of_ne ha with hlt | hgt
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      refine ⟨fun ⟨x, ⟨_, _⟩, h⟩ ↦ h ▸ ⟨by nlinarith, by nlinarith⟩, fun ⟨_, _⟩ ↦
        ⟨(d - y) / (-a), ⟨div_pos (by linarith) (by linarith),
          (div_lt_one (by linarith)).mpr (by linarith)⟩, by field_simp [ha]; ring⟩⟩
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      refine ⟨fun ⟨x, ⟨_, _⟩, h⟩ ↦ h ▸ ⟨by nlinarith, by nlinarith⟩, fun ⟨_, _⟩ ↦
        ⟨(y - d) / a, ⟨div_pos (by linarith) hgt, (div_lt_one hgt).mpr (by linarith)⟩,
          by field_simp [ha]; ring⟩⟩
  rw [himg, Real.volume_Ioo]; refine ⟨measurableSet_Ioo, congrArg ENNReal.ofReal ?_⟩
  rcases lt_or_gt_of_ne ha with hlt | hgt <;>
    [rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_neg hlt];
     rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_pos hgt]] <;> ring

private lemma card_active_cutWordsDas_le [Fintype ι] {α tx : ι → ℝ} (hα0 : ∀ i, 0 < |α i|)
    (hhosc : SatisfiesHorizOSC α tx) {α_min r x₀ : ℝ} (hα_min : 0 < α_min) (hr : 0 < r)
    {P : Word ι → Bool} {N : ℕ} {S : Finset (Word ι)} (hSM : S ⊆ cutWordsDas P N)
    (hbds : ∀ w ∈ S, 2 * r * α_min ≤ |wordProd α w| ∧ |wordProd α w| ≤ 2 * r)
    (hhit : ∀ w ∈ S, ∃ x ∈ Set.Icc (0 : ℝ) 1, |wordMap (affineSimIFS α tx) w x - x₀| ≤ r) :
    S.card ≤ ⌊3 / α_min⌋₊ + 1 := by
  let I : Word ι → Set ℝ := fun w ↦ wordMap (affineSimIFS α tx) w '' Set.Ioo 0 1
  have hdisj :=
    (pairwiseDisjoint_cutWordsDas_horizOSC hα0 hhosc P N).subset (Finset.coe_subset.mpr hSM)
  have hvol : ∀ w ∈ S, MeasurableSet (I w) ∧ volume (I w) = ENNReal.ofReal |wordProd α w| :=
    fun w hw ↦ by
      dsimp [I]; rw [funext (wordMap_affineSimIFS α tx w)]
      exact volume_affine_image_Ioo (abs_pos.mp (lt_of_lt_of_le (by positivity) (hbds w hw).1))
  have hsub_Icc : (⋃ w ∈ S, I w) ⊆ Set.Icc (x₀ - 3 * r) (x₀ + 3 * r) := by
    intro y hy; rcases mem_iUnion₂.mp hy with ⟨w, hwS, x, ⟨_, _⟩, rfl⟩
    obtain ⟨x₁, ⟨_, _⟩, hdx₁⟩ := hhit w hwS
    have hstep : |wordMap (affineSimIFS α tx) w x - wordMap (affineSimIFS α tx) w x₁| ≤ 2 * r := by
      have hd := dist_wordMap_affineSimIFS α tx w x x₁; rw [Real.dist_eq, Real.dist_eq] at hd
      exact hd ▸ (mul_le_of_le_one_right (abs_nonneg _)
        (abs_le.mpr ⟨by linarith, by linarith⟩)).trans (hbds w hwS).2
    rw [abs_le] at hdx₁ hstep; exact ⟨by linarith, by linarith⟩
  have hmeas_le : (∑ w ∈ S, ENNReal.ofReal |wordProd α w|) ≤ ENNReal.ofReal (6 * r) := by
    calc ∑ w ∈ S, ENNReal.ofReal |wordProd α w| = ∑ w ∈ S, volume (I w) :=
          Finset.sum_congr rfl fun w hw ↦ ((hvol w hw).2).symm
      _ = volume (⋃ w ∈ S, I w) := (measure_biUnion_finset hdisj fun w hw ↦ (hvol w hw).1).symm
      _ ≤ volume (Set.Icc (x₀ - 3 * r) (x₀ + 3 * r)) := measure_mono hsub_Icc
      _ = ENNReal.ofReal (6 * r) := by rw [Real.volume_Icc]; exact congrArg ENNReal.ofReal (by ring)
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _] at hmeas_le
  have hcard_mul : (2 * r) * ((S.card : ℝ) * α_min) ≤ (2 * r) * 3 := by
    have h1 := (Finset.sum_le_sum fun w hw ↦ (hbds w hw).1).trans
      ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmeas_le)
    rw [Finset.sum_const, nsmul_eq_mul] at h1; linarith
  have hlt : (S.card : ℝ) < ((⌊3 / α_min⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [(le_div_iff₀ hα_min).mpr (le_of_mul_le_mul_left hcard_mul (by positivity)),
      Nat.lt_floor_add_one (3 / α_min)]
  exact (Nat.cast_lt.mp hlt).le

/-- **Anttila--B\'ar\'any--K\"aenm\"aki slice-dimension upper bound**: for any finite nonempty
contracting planar diagonal affine IFS satisfying the horizontal 1D Open Set Condition on $[0, 1]$
and vertical $[0, 1]$-invariance,
$$\dim_{\mathrm{A}}(\Lambda) \le \max\!\Bigl(\dim_{\mathrm{H}}(\Lambda),\;
  1 + \sup_{y \in \mathbb{R}} \dim_{\mathrm{H}}(\Lambda_y)\Bigr).$$ -/
theorem assouadDim_diagAffineAttractor_le [Finite ι] [Nonempty ι] {α β tx ty : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1) (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hhosc : SatisfiesHorizOSC α tx)
    (hβmap : ∀ i, Set.MapsTo (affineSimIFS β ty i) (Set.Icc 0 1) (Set.Icc 0 1)) :
    assouadDim (diagAffineAttractor α β tx ty) ≤ max (dimH (diagAffineAttractor α β tx ty))
      (1 + ⨆ y : ℝ, dimH (horizontalSlice (diagAffineAttractor α β tx ty) y)) := by
  -- Step 1: Reduce to bounding `dimH F` for every nonempty weak tangent `F` of `Λ`.
  classical
  cases nonempty_fintype ι; set Λ := diagAffineAttractor α β tx ty
  have hΛ_cpt := isCompact_diagAffineAttractor (tx := tx) (ty := ty) hα0 hα1 hβ0 hβ1
  have hΛ_unit : ∀ z ∈ Λ, z 0 ∈ Set.Icc 0 1 ∧ z 1 ∈ Set.Icc 0 1 := fun z hz ↦
    mem_unitSquare_of_mem_diagAffineAttractor hα0 hα1 hβ0 hβ1 hhosc.1 hβmap hz
  have hΛ_abs : ∀ z ∈ Λ, |z 0| ≤ 1 ∧ |z 1| ≤ 1 := fun z hz ↦
    ⟨abs_le.mpr ⟨by linarith [(hΛ_unit z hz).1.1], (hΛ_unit z hz).1.2⟩,
     abs_le.mpr ⟨by linarith [(hΛ_unit z hz).2.1], (hΛ_unit z hz).2.2⟩⟩
  rw [assouadDim_eq_iSup_dimH_nonempty_weakTangent hΛ_cpt (diagAffineAttractor_nonempty α β tx ty)]
  refine iSup₂_le fun F ⟨⟨x_F, hx_F⟩, hF_wt⟩ ↦ ?_
  rcases isWeakTangent_iff.mp hF_wt with ⟨_, _, _, T₀, hT₀_hom, hT₀_lim⟩
  let B₁ : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
  obtain ⟨K₀, hK₀⟩ := (hT₀_lim.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
  let T₁ := fun k ↦ T₀ (k + K₀)
  have hT₁_lim : Tendsto (fun k ↦ hausdorffEDist F (T₁ k '' Λ ∩ B₁)) atTop (𝓝 0) :=
    hT₀_lim.comp (tendsto_add_atTop_nat K₀)
  have hT₁_ne : ∀ k, (T₁ k '' Λ ∩ B₁).Nonempty := fun k ↦
    let ⟨u, hu, _⟩ := exists_edist_lt_of_hausdorffEDist_lt hx_F (hK₀ (k + K₀) (by omega)); ⟨u, hu⟩
  choose c₁ hc₁_with using fun k ↦ isHomothety_iff.mp (hT₀_hom (k + K₀))
  choose hc₁_pos v₁ hT₁_eq using fun k ↦ isHomothetyWith_iff.mp (hc₁_with k)
  by_cases hbdd_c : BddAbove (Set.range c₁)
  -- Step 2: Case `(c₁ k)` bounded: pass to a limit affine map and bound `dimH F ≤ dimH Λ`.
  · obtain ⟨C₀, hC₀⟩ := hbdd_c; let C : ℝ := max C₀ 0; let M : ℝ := 1 + C
    have hc_C : ∀ k, |c₁ k| ≤ C := fun k ↦
      (abs_of_pos (hc₁_pos k)).symm ▸ (hC₀ (mem_range_self k)).trans (le_max_left _ _)
    have hv_M : ∀ (k : ℕ) (i : Fin 2), |(v₁ k) i| ≤ M := fun k i ↦ by
      obtain ⟨_, ⟨z, hzΛ, rfl⟩, huB⟩ := hT₁_ne k
      refine abs_shift_le_of_mul_add (hc_C k) (by
        fin_cases i; exacts [(hΛ_abs z hzΛ).1, (hΛ_abs z hzΛ).2]) ?_
      rw [show c₁ k * z i + (v₁ k) i = (T₁ k z) i by simp [T₁, hT₁_eq k z]]
      exact (abs_coord_le_norm_das _ i).trans (mem_closedBall_zero_iff.mp huB)
    refine (dimH_le_of_hausdorff_and_bdd_params hΛ_cpt hΛ_abs (M := M)
      (a := c₁) (dx := fun k ↦ (v₁ k) 0) (b := c₁) (dy := fun k ↦ (v₁ k) 1)
      (A_seq := fun k ↦ T₁ k '' Λ ∩ B₁) (fun k ↦ (hc_C k).trans (by dsimp [M]; linarith))
      (fun k ↦ hv_M k 0) (fun k ↦ (hc_C k).trans (by dsimp [M]; linarith)) (fun k ↦ hv_M k 1)
      (fun k u hu ↦ by
        rcases hu.1 with ⟨z, hzΛ, rfl⟩
        exact ⟨z, hzΛ, by ext i; fin_cases i <;> simp [T₁, hT₁_eq k z]⟩)
      hT₁_lim).trans (le_max_left _ _)
  -- Step 3: Case `(c₁ k)` unbounded: pass to `c k > 2` and build horizontal stopping cuts.
  · obtain ⟨φ₀, hφ₀, hc_inf⟩ := unbdd_seq_subseq (fun k ↦ (hc₁_pos k).le) hbdd_c
    obtain ⟨K₁, hK₁⟩ :=
      (hc_inf.eventually (Filter.eventually_gt_atTop (2 : ℝ))).exists_forall_of_atTop
    let idx : ℕ → ℕ := fun k ↦ φ₀ (k + K₁)
    have hidx : StrictMono idx := hφ₀.comp fun a b hab ↦ Nat.add_lt_add_right hab K₁
    let c := fun k ↦ c₁ (idx k); let v := fun k ↦ v₁ (idx k); let T := fun k ↦ T₁ (idx k)
    have hc_gt2 : ∀ k, 2 < c k := fun k ↦ hK₁ (k + K₁) (by omega)
    have hc_pos : ∀ k, 0 < c k := fun k ↦ zero_lt_two.trans (hc_gt2 k)
    have hT_eq : ∀ k z, T k z = c k • z + v k := fun k z ↦ hT₁_eq (idx k) z
    have hT_lim : Tendsto (fun k ↦ hausdorffEDist F (T k '' Λ ∩ B₁)) atTop (𝓝 0) :=
      hT₁_lim.comp hidx.tendsto_atTop
    let α_min : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ |α i|
    let α_max : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |α i|
    have hα_min_pos : 0 < α_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hα0 i
    have hα_max_lt : α_max < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hα1 i
    have hα_max_nn : 0 ≤ α_max := (abs_nonneg (α (Classical.arbitrary ι))).trans
      (Finset.le_sup' (fun j ↦ |α j|) (Finset.mem_univ _))
    let r : ℕ → ℝ := fun k ↦ (c k)⁻¹; let δ : ℕ → ℝ := fun k ↦ 2 * r k
    have hr_pos : ∀ k, 0 < r k := fun k ↦ inv_pos.mpr (hc_pos k)
    have hδ_lt1 : ∀ k, δ k < 1 := fun k ↦ by
      dsimp [δ, r]; rw [mul_inv_lt_iff₀ (hc_pos k), one_mul]; exact hc_gt2 k
    choose N hN using fun k ↦ exists_pow_lt_of_lt_one (mul_pos two_pos (hr_pos k)) hα_max_lt
    let P_cut : ℕ → Word ι → Bool := fun k w ↦ decide (|wordProd α w| ≤ δ k)
    let M : ℕ → Finset (Word ι) := fun k ↦ cutWordsDas (P_cut k) (N k)
    have hM_bds : ∀ k, ∀ w ∈ M k, δ k * α_min < |wordProd α w| ∧ |wordProd α w| ≤ δ k := fun k ↦
      cutWordsDas_scale_bounds hα_min_pos (by simp) (fun w i ↦ by
        rw [wordProd_append_singleton_das, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ i)) (abs_nonneg _))
        (abs_wordProd_le_pow_das hα_max_nn
          fun i ↦ Finset.le_sup' (fun j ↦ |α j|) (Finset.mem_univ i))
        (hδ_lt1 k) (hN k).le
    let piece := fun k (w : Word ι) ↦ T k '' (wordMap (diagAffineIFS α β tx ty) w '' Λ) ∩ B₁
    have hΛ_eq_M : ∀ k, Λ = ⋃ w ∈ M k, wordMap (diagAffineIFS α β tx ty) w '' Λ := fun k ↦
      Subset.antisymm (subset_iUnion_cutWordsDas (P_cut k)
        (iUnion_image_diagAffineAttractor hα0 hα1 hβ0 hβ1) (N k)) (iUnion₂_subset fun w _ ↦ by
          rintro _ ⟨_, ⟨ω, rfl⟩, rfl⟩
          exact ⟨seqAppendWord w ω, diagAffineCodingMap_seqAppendWord hα0 hα1 hβ0 hβ1 w ω⟩)
    let S : ℕ → Finset (Word ι) := fun k ↦ (M k).filter fun w ↦ (piece k w).Nonempty
    have hunion_S : ∀ k, T k '' Λ ∩ B₁ = ⋃ w ∈ S k, piece k w := fun k ↦ by
      ext u; simp only [S, piece, Finset.mem_filter, mem_iUnion, exists_prop]; constructor
      · rintro ⟨⟨z, hzΛ, rfl⟩, huB⟩; rw [hΛ_eq_M k] at hzΛ
        rcases mem_iUnion₂.mp hzΛ with ⟨w, hwM, hzw⟩
        exact ⟨w, ⟨hwM, ⟨T k z, mem_image_of_mem _ hzw, huB⟩⟩, mem_image_of_mem _ hzw, huB⟩
      · rintro ⟨w, ⟨hwM, _⟩, ⟨y, hy, rfl⟩, huB⟩
        exact ⟨⟨y, (hΛ_eq_M k).symm ▸ mem_iUnion₂.mpr ⟨w, hwM, hy⟩, rfl⟩, huB⟩
    have hS_ne : ∀ k, (S k).Nonempty := fun k ↦ by
      obtain ⟨u, hu⟩ := hT₁_ne (idx k); rw [hunion_S k] at hu
      rcases mem_iUnion₂.mp hu with ⟨w, hwS, _⟩; exact ⟨w, hwS⟩
    -- Step 4: Bound active pieces by `m₀`, index into slots, and extract limit pieces `E_piece`.
    let m₀ : ℕ := ⌊3 / α_min⌋₊ + 1
    have hS_card : ∀ k, (S k).card ≤ m₀ := fun k ↦ by
      refine card_active_cutWordsDas_le hα0 hhosc hα_min_pos (hr_pos k) (x₀ := -(v k 0) * r k)
        (Finset.filter_subset _ _) (fun w hw ↦ ⟨(hM_bds k w (Finset.mem_filter.mp hw).1).1.le,
          (hM_bds k w (Finset.mem_filter.mp hw).1).2⟩) (fun w hw ↦ ?_)
      obtain ⟨u, ⟨_, ⟨z, hzΛ, rfl⟩, rfl⟩, huB⟩ := (Finset.mem_filter.mp hw).2
      refine ⟨z 0, (hΛ_unit z hzΛ).1, ?_⟩
      have hu0 : |c k * wordMap (affineSimIFS α tx) w (z 0) + v k 0| ≤ 1 := by
        rw [show c k * wordMap (affineSimIFS α tx) w (z 0) + v k 0 =
          (T k (wordMap (diagAffineIFS α β tx ty) w z)) 0 by simp [hT_eq k]]
        exact (abs_coord_le_norm_das _ 0).trans (mem_closedBall_zero_iff.mp huB)
      rw [show wordMap (affineSimIFS α tx) w (z 0) - -(v k 0) * r k =
        (c k * wordMap (affineSimIFS α tx) w (z 0) + v k 0) * r k by
          dsimp [r]; field_simp [(hc_pos k).ne']; ring, abs_mul, abs_of_pos (hr_pos k)]
      simpa using mul_le_mul_of_nonneg_right hu0 (hr_pos k).le
    let slot : ∀ k : ℕ, Fin m₀ → {w : Word ι // w ∈ S k} := fun k j ↦
      if hj : j.1 < Fintype.card {w : Word ι // w ∈ S k} then
        (Fintype.equivFin {w : Word ι // w ∈ S k}).symm ⟨j.1, hj⟩
      else ⟨(hS_ne k).choose, (hS_ne k).choose_spec⟩
    have hslot_surj : ∀ (k : ℕ) (w : {w : Word ι // w ∈ S k}), ∃ j : Fin m₀, slot k j = w :=
      fun k w ↦ by
        let idx_w := Fintype.equivFin {w : Word ι // w ∈ S k} w
        refine ⟨⟨idx_w.1, idx_w.2.trans_le ((Fintype.card_coe (S k)).trans_le (hS_card k))⟩, ?_⟩
        dsimp only [slot]; split_ifs with h
        · exact Equiv.symm_apply_apply _ w
        · exact (h idx_w.2).elim
    have hB1_cpt : CompactSpace ↥B₁ :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    let L : ℕ → Fin m₀ → TopologicalSpace.NonemptyCompacts ↥B₁ := fun k j ↦
      ⟨⟨Subtype.val ⁻¹' (piece k (slot k j).1), by
        have hcw : Continuous (wordMap (diagAffineIFS α β tx ty) (slot k j).1) := by
          induction (slot k j).1 with
          | nil => exact continuous_id
          | cons i _ ih => exact (lipschitzWith_diagAffineIFS α β tx ty i).continuous.comp ih
        exact ((((hΛ_cpt.image hcw).image (hT₀_hom (idx k + K₀)).continuous).isClosed.inter
          isClosed_closedBall).preimage continuous_subtype_val).isCompact⟩,
       let ⟨u₀, hu₀⟩ := (Finset.mem_filter.mp (slot k j).2).2; ⟨⟨u₀, hu₀.2⟩, hu₀⟩⟩
    have hL_img : ∀ k j, Subtype.val '' (L k j : Set ↥B₁) = piece k (slot k j).1 := fun k j ↦ by
      change Subtype.val '' (Subtype.val ⁻¹' (piece k (slot k j).1)) = _
      rw [Subtype.image_preimage_coe]; exact inter_eq_right.mpr inter_subset_right
    obtain ⟨F_pieces, -, ψ, hψ_mono, hψ_lim⟩ := isCompact_univ.isSeqCompact fun k ↦ mem_univ (L k)
    let E_piece : Fin m₀ → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun j ↦ Subtype.val '' (F_pieces j : Set ↥B₁)
    have hE_lim : ∀ j : Fin m₀,
        Tendsto (fun n ↦ hausdorffEDist (E_piece j) (piece (ψ n) (slot (ψ n) j).1)) atTop (𝓝 0) :=
      fun j ↦ ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦
        ((EMetric.tendsto_nhds.mp (((continuous_apply j).tendsto _).comp hψ_lim)) ε hε).mono
          fun n hn ↦ by
            rw [← hL_img (ψ n) j, hausdorffEDist_image isometry_subtype_coe, hausdorffEDist_comm]
            exact hn.le
    -- Step 5: Cover `F` by `⋃ j, E_piece j` and bound each piece via `dimH_limit_piece_le`.
    have hF_sub_union : F ⊆ ⋃ j : Fin m₀, E_piece j := by
      have hcl_U : IsClosed (⋃ j : Fin m₀, E_piece j) := isClosed_iUnion_of_finite fun j ↦
        ((F_pieces j).isCompact.image continuous_subtype_val).isClosed
      intro x hxF; rw [← hcl_U.closure_eq, Metric.mem_closure_iff]; intro ε hε
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
      have hev_all : ∀ᶠ n in atTop, ∀ j : Fin m₀,
          hausdorffEDist (piece (ψ n) (slot (ψ n) j).1) (E_piece j) < ENNReal.ofReal (ε / 2) :=
        Filter.eventually_all.mpr fun j ↦
          ((hE_lim j).eventually (gt_mem_nhds hpos)).mono fun _ hn ↦ by rwa [hausdorffEDist_comm]
      obtain ⟨n, hn1, hn2⟩ :=
        (((hT_lim.comp hψ_mono.tendsto_atTop).eventually (gt_mem_nhds hpos)).and hev_all).exists
      obtain ⟨u, huT, hxu⟩ := exists_edist_lt_of_hausdorffEDist_lt hxF hn1
      rw [hunion_S (ψ n)] at huT; rcases mem_iUnion₂.mp huT with ⟨w, hwS, huw⟩
      obtain ⟨j, hj_eq⟩ := hslot_surj (ψ n) ⟨w, hwS⟩
      have huw' : u ∈ piece (ψ n) (slot (ψ n) j).1 := by rwa [congrArg Subtype.val hj_eq]
      obtain ⟨y, hyE, huy⟩ := exists_edist_lt_of_hausdorffEDist_lt huw' (hn2 j)
      have hd1 : dist x u < ε / 2 :=
        (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mp (edist_dist x u ▸ hxu)
      have hd2 : dist u y < ε / 2 :=
        (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mp (edist_dist u y ▸ huy)
      exact ⟨y, mem_iUnion.mpr ⟨j, hyE⟩, (dist_triangle x u y).trans_lt (by linarith)⟩
    have hpiece_dim : ∀ j : Fin m₀, dimH (E_piece j) ≤
        max (dimH Λ) (1 + ⨆ y : ℝ, dimH (horizontalSlice Λ y)) := fun j ↦ by
      let w_n : ℕ → Word ι := fun n ↦ (slot (ψ n) j).1
      let a_n : ℕ → ℝ := fun n ↦ c (ψ n) * wordProd α (w_n n)
      let dx_n : ℕ → ℝ := fun n ↦ c (ψ n) * wordMap (affineSimIFS α tx) (w_n n) 0 + (v (ψ n)) 0
      let b_n : ℕ → ℝ := fun n ↦ c (ψ n) * wordProd β (w_n n)
      let dy_n : ℕ → ℝ := fun n ↦ c (ψ n) * wordMap (affineSimIFS β ty) (w_n n) 0 + (v (ψ n)) 1
      refine dimH_limit_piece_le hα0 hα1 hβ0 hβ1 hhosc hβmap (Subtype.coe_image_subset _ _)
        (a := a_n) (dx := dx_n) (b := b_n) (dy := dy_n) (fun n ↦ ?_) (fun n ↦ ?_)
        (fun n ↦ (Finset.mem_filter.mp (slot (ψ n) j).2).2) (fun n u hu ↦ ⟨?_, hu.2⟩) (hE_lim j)
      · have hb := (hM_bds (ψ n) (w_n n) (Finset.mem_filter.mp (slot (ψ n) j).2).1).2
        dsimp [a_n]; rw [abs_mul, abs_of_pos (hc_pos (ψ n))]
        exact (mul_le_mul_of_nonneg_left hb (hc_pos (ψ n)).le).trans_eq <| by
          dsimp [δ, r]; field_simp [(hc_pos (ψ n)).ne']
      · dsimp [b_n]; rw [abs_mul, abs_of_pos (hc_pos (ψ n))]
        exact mul_pos (hc_pos (ψ n)) (abs_wordProd_pos_das hβ0 (w_n n))
      · rcases hu.1 with ⟨_, ⟨z, hzΛ, rfl⟩, rfl⟩; refine ⟨z, hzΛ, ?_⟩
        rw [hT_eq (ψ n), wordMap_diagAffineIFS, wordMap_affineSimIFS α tx (w_n n) (z 0),
          wordMap_affineSimIFS β ty (w_n n) (z 1)]
        ext i; fin_cases i <;> simp [a_n, dx_n, b_n, dy_n] <;> ring
    exact (dimH_mono hF_sub_union).trans <|
      (dimH_iUnion (fun j : Fin m₀ ↦ E_piece j)).trans_le (iSup_le hpiece_dim)

end AssouadSliceBound

/-! ### Concrete Separation Witnesses -/

section Witnesses

private lemma forall_fin2_das {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i :=
  fun i ↦ by fin_cases i; exacts [h0, h1]

private lemma aff_half_mapsTo {t : ℝ} (ht : t = 0 ∨ t = 1 / 2) :
    Set.MapsTo (fun x ↦ (1 / 2 : ℝ) * x + t) (Set.Icc 0 1) (Set.Icc 0 1) := by
  rcases ht with rfl | rfl <;> exact fun x ⟨_, _⟩ ↦ ⟨by dsimp; linarith, by dsimp; linarith⟩

private lemma aff_half_ne {t₁ t₂ x₁ x₂ : ℝ} (ht₁ : t₁ = 0 ∨ t₁ = 1 / 2)
    (ht₂ : t₂ = 0 ∨ t₂ = 1 / 2) (hne : t₁ ≠ t₂) (hx₁ : x₁ ∈ Set.Ioo 0 1) (hx₂ : x₂ ∈ Set.Ioo 0 1) :
    (1 / 2 : ℝ) * x₁ + t₁ ≠ (1 / 2 : ℝ) * x₂ + t₂ := by
  rcases hx₁ with ⟨_, _⟩; rcases hx₂ with ⟨_, _⟩
  rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;>
    first | exact (hne rfl).elim | exact fun h ↦ by linarith

/-- The standard four-quadrant IFS on $[0, 1]^2$ with contraction $1 / 2$ satisfies the planar
Rectangular Open Set Condition (`Dynamics.SatisfiesROSC`). -/
theorem satisfiesROSC_quadrantIFS : SatisfiesROSC (fun _ : Fin 4 ↦ (1 / 2 : ℝ))
    (fun _ ↦ (1 / 2 : ℝ)) ![0, 1 / 2, 0, 1 / 2] ![0, 0, 1 / 2, 1 / 2] := by
  let tx : Fin 4 → ℝ := ![0, 1 / 2, 0, 1 / 2]; let ty : Fin 4 → ℝ := ![0, 0, 1 / 2, 1 / 2]
  have htx : ∀ i, tx i = 0 ∨ tx i = 1 / 2 := fun i ↦ by fin_cases i <;> simp [tx]
  have hty : ∀ i, ty i = 0 ∨ ty i = 1 / 2 := fun i ↦ by fin_cases i <;> simp [ty]
  have hsep : ∀ i j, i ≠ j → tx i ≠ tx j ∨ ty i ≠ ty j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [tx, ty] at hij ⊢
  refine ⟨fun i z hz ↦ ?_, fun i j hij ↦ Set.disjoint_left.mpr ?_⟩
  · rcases hz with ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨((1 / 2 : ℝ) * x + tx i, (1 / 2 : ℝ) * y + ty i), ⟨aff_half_mapsTo (htx i) hx,
      aff_half_mapsTo (hty i) hy⟩, by simp [diagAffineIFS_apply, tx, ty]⟩
  · rintro _ ⟨_, ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, rfl⟩, rfl⟩ ⟨_, ⟨⟨x₂, y₂⟩, ⟨hx₂, hy₂⟩, rfl⟩, heq⟩
    have h0 : (1 / 2 : ℝ) * x₂ + tx j = (1 / 2 : ℝ) * x₁ + tx i := by
      simpa [tx] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
    have h1 : (1 / 2 : ℝ) * y₂ + ty j = (1 / 2 : ℝ) * y₁ + ty i := by
      simpa [ty] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq
    exact (hsep i j hij).elim (fun hx ↦ aff_half_ne (htx i) (htx j) hx hx₁ hx₂ h0.symm)
      (fun hy ↦ aff_half_ne (hty i) (hty j) hy hy₁ hy₂ h1.symm)

/-- The four-quadrant IFS fails `Dynamics.SatisfiesHorizOSC`, showing `SatisfiesROSC` is strictly
weaker than `SatisfiesHorizOSC`. -/
theorem not_satisfiesHorizOSC_quadrantIFS :
    ¬ SatisfiesHorizOSC (fun _ : Fin 4 ↦ (1 / 2 : ℝ)) ![0, 1 / 2, 0, 1 / 2] := fun hhosc ↦
  (Set.disjoint_left.mp (hhosc.2 (by decide : (0 : Fin 4) ≠ 2)))
    (⟨(1 / 2 : ℝ), by norm_num, by simp [affineSimIFS_apply]; norm_num⟩ :
      (1 / 4 : ℝ) ∈
        affineSimIFS (fun _ : Fin 4 ↦ (1 / 2 : ℝ)) ![0, 1 / 2, 0, 1 / 2] 0 '' Set.Ioo 0 1)
    ⟨(1 / 2 : ℝ), by norm_num, by simp [affineSimIFS_apply]; norm_num⟩

/-- Non-vacuity witness for `Dynamics.assouadDim_diagAffineAttractor_le`: the two-branch
Cantor--interval carpet jointly satisfies `SatisfiesHorizOSC` and vertical $[0, 1]$-invariance. -/
theorem satisfiesHorizOSC_twoBranchCantorCarpet :
    SatisfiesHorizOSC (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) ![0, 2 / 3] ∧
      ∀ i : Fin 2, Set.MapsTo (affineSimIFS (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ![0, 1 / 2] i)
        (Set.Icc 0 1) (Set.Icc 0 1) := by
  have hm : ∀ (a : ℝ) (t : Fin 2 → ℝ), 0 ≤ a → t 0 = 0 → a + t 1 ≤ 1 → 0 ≤ t 1 →
      ∀ i : Fin 2, Set.MapsTo (affineSimIFS (fun _ ↦ a) t i) (Set.Icc 0 1) (Set.Icc 0 1) :=
    fun a t ha ht0 ht1 ht10 ↦ forall_fin2_das
      (fun x ⟨_, _⟩ ↦ by rw [affineSimIFS_apply, ht0]; constructor <;> nlinarith)
      (fun x ⟨_, _⟩ ↦ by rw [affineSimIFS_apply]; constructor <;> nlinarith)
  refine ⟨⟨hm (1 / 3) ![0, 2 / 3] (by norm_num) rfl (by norm_num) (by norm_num),
    forall_fin2_das (forall_fin2_das (fun h ↦ (h rfl).elim) fun _ ↦ Set.disjoint_left.mpr <| by
        rintro _ ⟨_, ⟨_, _⟩, rfl⟩ ⟨_, ⟨_, _⟩, heq⟩; simp [affineSimIFS_apply] at heq; linarith)
      (forall_fin2_das (fun _ ↦ Set.disjoint_left.mpr <| by
        rintro _ ⟨_, ⟨_, _⟩, rfl⟩ ⟨_, ⟨_, _⟩, heq⟩; simp [affineSimIFS_apply] at heq; linarith)
        fun h ↦ (h rfl).elim)⟩,
    hm (1 / 2) ![0, 1 / 2] (by norm_num) rfl (by norm_num) (by norm_num)⟩

end Witnesses

end Dynamics

end
